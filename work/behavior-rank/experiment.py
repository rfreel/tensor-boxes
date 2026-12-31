"""Run via bash run.sh from this folder. Each reference uses all its states."""

import json
from dataclasses import replace
from itertools import product
from operator import xor
from random import Random

from full import simulate
from models import compile_tree, wave
from symbolic import Box, leaves
from zwicky import I, S, compose, rows

from agreement import agreement, rank_q
from machine import Machine
from observable import from_box, minimize, minimize_box
from verify_code import verify, verify_box

BASE = "0ad524d0c240827d7caaf194cd5524c626216758"


def check(condition, reason):
    if not condition:
        raise AssertionError(reason)


def compare(outputs, edges, *partitions):
    matrix = agreement(outputs, edges)
    r = rank_q(matrix)
    for labels in partitions:
        check(len(labels) == len(matrix) and len(set(labels)) == r, "class count")
        for i, a in enumerate(labels):
            for j, b in enumerate(labels):
                check(matrix[i][j] == (a == b), ("kernel", i, j))
    return r


def original():
    b = Box((2, 3))
    sensor = b.tensors([tuple(r.values()) for r in rows], compose)
    domain = list(product(range(2), range(3)))
    tensors = [
        compose(*[tuple(r.values())[i] for r, i in zip(rows, x, strict=True)])
        for x in domain
    ]
    check(tensors == [b.at(sensor, x) for x in domain], "tensor construction")
    results = {}
    for name, view in [
        ("tensor", lambda t: t),
        ("output_rank", lambda t: rank_q([t.data[:2], t.data[2:]])),
        ("output_score", lambda t: max(1, rank_q([t.data[:2], t.data[2:]]))),
    ]:
        root = b.lift(view, sensor)
        outputs = [view(t) for t in tensors]
        for reset in (False, True):
            actions = [(b.x[0], b.const(0))] if reset else []
            edges = [[domain.index((x, 0))] if reset else [] for x, _ in domain]
            q = b.solve(root, actions)
            labels = [b.at(q.classifier, x) for x in domain]
            results[name + ("_reset" if reset else "_static")] = compare(
                outputs, edges, labels
            )
            if reset and name == "tensor":
                check(
                    tensors[2] == tensors[5]
                    and tensors[0] == I
                    and tensors[3] == S
                    and I != S,
                    "reset witness",
                )
                check(labels[2] != labels[5], "invalid merge")
    check(list(results.values()) == [5, 6, 3, 3, 2, 2], "lossy controls")
    return results


def recursive(depth):
    spec = wave(depth)
    dims, outputs, edges = simulate(spec)
    tree = compile_tree(spec)
    states = list(product(*(range(n) for n in dims)))
    labels = [tree.encode(x) for x in states]
    compact = [tree.encode(x, compact=True) for x in states]
    for i, label in enumerate(labels):
        check(tuple(outputs[i]) == tree.q.outputs[label].data, "wave readout")
        for a, t in enumerate(edges[i]):
            check(tree.step(label, a) == labels[t], "wave transition")
    rank = compare(outputs, edges, labels, compact)
    check(rank == 4, "wave class count")
    return len(states), rank


def diagrams(m):
    box = Box((2,) * m.n)

    def bit(mask):
        root = box.const(mask >> m.n)
        for i, x in enumerate(box.x):
            if (mask >> i) & 1:
                root = box.lift(xor, root, x)
        return root

    return box, tuple(map(bit, m.output)), tuple(tuple(map(bit, a)) for a in m.actions)


def small(m):
    box, out, actions = diagrams(m)
    source, c = minimize_box(box, out, actions)
    check(source == m, "diagram roundtrip")
    joint = box.lift(lambda *ys: sum(y << j for j, y in enumerate(ys)), *out)
    q = box.solve(joint, actions)
    states = range(1 << m.n)
    outputs = [m.read(x) for x in states]
    edges = [[m.step(x, a) for a in range(len(actions))] for x in states]
    labels = [c.encode(x) for x in states]
    symbolic = [
        box.at(q.classifier, tuple((x >> i) & 1 for i in range(m.n))) for x in states
    ]
    for x, l in enumerate(labels):
        check(outputs[x] == c.machine.read(l) == q.outputs[symbolic[x]], "readout")
        for a, y in enumerate(edges[x]):
            check(
                c.machine.step(l, a) == labels[y]
                and q.transitions[symbolic[x]][a] == symbolic[y],
                "transition",
            )
    for l in range(1 << c.machine.n):
        check(c.encode(c.realize(l)) == l, "section")
    r = compare(outputs, edges, labels, symbolic)
    check(r == 1 << c.machine.n, "rank versus width")
    return c.machine.n


def corpus():
    rng = Random(int(BASE, 16))
    results = []
    for n in range(1, 7):
        for _ in range(8):
            p = rng.randint(1, 3)
            commands = rng.randint(0, 3)

            def draw(count, width=n):
                return tuple(rng.randrange(2 << width) for _ in range(count))

            m = Machine(n, draw(p), tuple(draw(n) for _ in range(commands)))
            results.append(small(m))
    return results


def large(name, expected):
    n = 120

    def setup():
        b = Box((2,) * n, limit=20000)
        if name == "tensor":
            raw = b.tensors(
                [(I, S) if i % 3 == 0 else (I, I) for i in range(n)], compose
            )
            check(set(leaves(raw)) == {I, S}, "recoding not lossless")
            sensor = b.lift(lambda t: int(t == S), raw)
        else:
            raw = sensor = {
                "pair": lambda: b.lift(xor, b.x[0], b.x[60]),
                "one": lambda: b.x[0],
                "constant": lambda: b.const(1),
            }[name]()
        return b, raw, sensor, (b.x[1:] + b.x[:1],)

    b, raw, sensor, actions = setup()
    source, c = minimize_box(b, (sensor,), actions)
    k = c.machine.n
    # Bind the Python rows to the mathematical rotations in Behavior.lean.
    support = {"tensor": range(0, n, 3), "pair": (0, 60), "one": (0,), "constant": ()}[
        name
    ]
    expected_rows = tuple(sum(1 << (j + i) for j in support) for i in range(k))
    check(c.rows == expected_rows, "concrete encoder")
    check(source.output == ((expected_rows[0] if k else 1 << n),), "raw sensor")
    check(
        source.actions == (tuple(1 << ((i + 1) % n) for i in range(n)),), "raw rotation"
    )
    check(expected == k, "unexpected minimum")
    check(
        c.machine.actions[0] == tuple(1 << ((i + 1) % k) for i in range(k)),
        "coded rotation",
    )
    check(c.machine.output == (1,), "first bit or constant one")
    result = {
        "bits": k,
        "classes": 1 << k,
        "max_probe_length": max((len(p[0]) for p in c.probes), default=None),
        "source_mask": source.output[0],
    }
    b, raw, sensor, actions = setup()
    if name == "tensor":
        rank = b.lift(lambda t: rank_q([t.data[:2], t.data[2:]]), raw)
        check(len(b.solve(rank, actions).outputs) == 1, "lossy rank control")
        b, raw, sensor, actions = setup()
    try:
        q = b.solve(raw, actions)
    except MemoryError as e:
        if str(e) != "node budget exceeded, quotient unknown" or len(b.unique) != 20000:
            raise
        result["reference_nodes"] = len(b.unique)
        result["reference"] = "UNKNOWN at node cap"
    else:
        check(len(q.outputs) == 1 << k, "reference class count")
        result["reference_nodes"] = len(b.unique)
        # Match the whole classifier, including every successor and output.
        labels = []
        for mask in c.rows:
            label = b.const(0)
            for i, x in enumerate(b.x):
                if mask >> i & 1:
                    label = b.lift(xor, label, x)
            labels.append(label)
        links = set(
            leaves(
                b.lift(
                    lambda s, *bs: (s, sum(b << i for i, b in enumerate(bs))),
                    q.classifier,
                    *labels,
                )
            )
        )
        mapping = dict(links)
        check(
            len(links) == len(mapping) == len(set(mapping.values())) == 1 << k,
            "classifier bijection",
        )
        for s, l in links:
            y = c.machine.read(l)
            check(
                q.outputs[s] == ((I, S)[y] if name == "tensor" else y), "large readout"
            )
            check(
                mapping[q.transitions[s][0]] == c.machine.step(l, 0), "large successor"
            )
        result["reference"] = q.history

    return result


def controls():
    # c observes b after action 0 and a after action 1 followed by action 0.
    m = Machine(3, (4, 12, 8), ((1, 2, 10), (2, 1, 4)))
    check(m.step(m.step(1, 0), 1) != m.step(m.step(1, 1), 0), "noncommuting control")
    check(small(m) == 3, "full width")
    c = minimize(m)
    verify(m, c)
    results = []

    def reject(name, trial):
        try:
            trial()
        except ValueError:
            results.append(name)
        else:
            raise AssertionError("accepted " + name)

    def forged(**kw):
        verify(m, replace(c, **kw))

    t = c.machine
    reject(
        "readout bias",
        lambda: forged(machine=replace(t, output=(t.output[0] ^ 8, *t.output[1:]))),
    )
    reject(
        "transition bias",
        lambda: forged(
            machine=replace(
                t, actions=((t.actions[0][0] ^ 8, *t.actions[0][1:]), t.actions[1])
            )
        ),
    )
    reject("basis", lambda: forged(rows=c.rows[::-1]))
    reject("section", lambda: forged(section=(0,) * 3))
    reject(
        "word order", lambda: forged(probes=tuple((w[::-1], i) for w, i in c.probes))
    )
    reject("negative index", lambda: forged(probes=(((), -1), *c.probes[1:])))
    reject("bool", lambda: forged(section=(True, *c.section[1:])))
    reject(
        "extra command",
        lambda: forged(machine=replace(t, actions=t.actions + t.actions[:1])),
    )
    reject("wrong width", lambda: forged(source_width=4))
    reject("noncanonical mask", lambda: forged(rows=(8, *c.rows[1:])))
    # A valid but non-minimal identity representation must fail on hidden bits.
    h = Machine(3, (4,), m.actions[:1])
    identity = replace(
        c, rows=(1, 2, 4), section=(1, 2, 4), machine=h, probes=(((), 0),) * 3
    )
    reject("unnecessary state", lambda: verify(h, identity))
    b = Box((2, 2))
    nonlinear = b.lift(lambda x, y: x & y, *b.x)
    zero = Machine(2, (0,), ())
    reject("AND interpolation", lambda: from_box(b, (nonlinear,), ()))
    reject("AND certificate", lambda: verify_box(b, (nonlinear,), (), zero))
    reject("masked", lambda: from_box(b, b.x, (), valid=b.const(True)))
    reject("foreign", lambda: from_box(b, Box((2, 2)).x, ()))
    reject("bool leaf", lambda: from_box(b, (b.const(False),), ()))
    reject("nonbinary", lambda: from_box(b, (b.const(2),), ()))
    reject("nonlinear transition", lambda: minimize_box(b, b.x, ((nonlinear, b.x[1]),)))
    reject("wrong binding", lambda: verify_box(b, b.x, (), Machine(2, (2, 1), ())))
    reject("wrong source", lambda: verify(replace(m, output=(2, 12, 8)), c))
    reject(
        "masked checker",
        lambda: verify_box(b, b.x, (), Machine(2, (1, 2), ()), valid=b.const(True)),
    )
    reject("nonbinary domain", lambda: minimize_box(Box((3,)), (), ()))
    # A final word can expose a difference even if every shorter probe agrees.
    full = Machine(6, (1,), ((2, 4, 8, 16, 32, 1),))
    fc = minimize(full)
    verify(full, fc)
    reject(
        "truncated last probe",
        lambda: verify(full, replace(fc, probes=fc.probes[:-1] + (fc.probes[-2],))),
    )
    verify(m, c)
    return results


if __name__ == "__main__":
    print(
        json.dumps(
            {
                "original": original(),
                "waves": [recursive(d) for d in range(3)],
                "seeded": corpus(),
                "controls": controls(),
                "rotation": {
                    name: large(name, k)
                    for name, k in [
                        ("tensor", 3),
                        ("pair", 60),
                        ("one", 120),
                        ("constant", 0),
                    ]
                },
            },
            indent=2,
        )
    )
