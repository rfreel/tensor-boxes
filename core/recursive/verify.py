"""Run from the extracted directory. No assertions depend on Python debug mode."""

import hashlib
import json
import random
import subprocess
import sys
from collections import Counter
from dataclasses import replace
from itertools import product
from math import prod
from pathlib import Path

from models import compile_tree, wave
from regions import contextualize, join, leaf
from symbolic import Box
from zwicky import D, I, S, V


def check(condition, reason):
    if not condition:
        raise AssertionError(reason)


def sample(r, k):
    # Every generated tree is kept, including trivial and incompressible cases.
    pool = [
        [1, 0, 0, 1],
        [0, 1, 1, 0],
        [0, 0, 0, 0],
        [1, 0, 0, 0],
        [0, 1, -1, 0],
        [1, 1, 0, 1],
    ]
    count = 2 + k % 4

    def tree(n):
        if n == 1:
            size = r.randint(2, 3 if count == 5 else 4)
            return {
                "values": [
                    r.choice(pool[:2] if k % 5 == 0 else pool) for _ in range(size)
                ],
                "moves": [r.choices(range(size), k=size) for _ in range(2)],
            }
        cut = r.randrange(1, n)
        return {
            "left": tree(cut),
            "right": tree(n - cut),
            "wire": r.choices(range(4), k=8),
            "sensor": r.choice(["matrix", "matrix", "left", "bit"]),
        }

    return tree(count)


def same_partition(ids, truth):
    check(len(ids) == len(truth), "domain")
    check(
        len(set(zip(ids, truth))) == len(set(ids)) == len(set(truth)),
        "different partition",
    )


def verify(root, ref):
    counts = Counter()
    dims, _, _, full = ref[""]

    def visit(k, path, start):
        sizes, values, edges, truth = ref[path]
        states = list(product(*(range(s) for s in sizes)))
        ids = [k.encode(x) for x in states]
        same_partition(ids, truth)
        check(
            set(ids) == set(range(len(k.q.outputs)))
            and len(k.q.transitions) == len(k.q.outputs),
            "coverage",
        )
        for i, c in enumerate(ids):
            check(
                k.q.outputs[c].ports == (V, D)
                and list(k.q.outputs[c].data) == list(values[i]),
                "observation",
            )
            check(k.q.transitions[c] == tuple(ids[j] for j in edges[i]), "edge")
        n = len(ids)
        before = prod(dims[:start])
        after = prod(dims[start + k.width :])
        check(before * n * after == len(full), "region placement")
        # Fix exterior on each side of the raw contiguous subtree.
        signatures = [
            tuple(
                full[(l * n + i) * after + r]
                for l in range(before)
                for r in range(after)
            )
            for i in range(n)
        ]
        compressed = [k.encode(x, True) for x in states]
        same_partition(compressed, signatures)
        check(compressed == [k.context[i] for i in ids], "compact composition")
        if not path:
            check(compressed == ids, "root label")
            counts.update(
                worlds=1,
                root_states=n,
                root_classes=len(set(ids)),
                root_pairs=n * (n - 1) // 2,
                root_edges=2 * n,
                smaller=int(len(set(ids)) < n),
                delayed=int(len(k.q.history) > 1),
            )
        counts.update(
            regions=1,
            states=n,
            pairs=n * (n - 1) // 2,
            edges=2 * n,
            open_classes=len(set(ids)),
            context_classes=len(set(compressed)),
            tightened=int(len(set(compressed)) < len(set(ids))),
            internal=int(bool(k.children)),
        )
        if k.children:
            a, b = k.children
            visit(a, path + "L", start)
            visit(b, path + "R", start + a.width)

    visit(root, "", 0)
    check(counts["regions"] == len(ref), "missing region")
    return counts


def large(oracle, rng):
    root = compile_tree(wave(7))
    totals = Counter()

    def prove(k):
        # Maps (visible, delayed) packed as 2v+h to this region's discovered ID.
        if not k.children:
            ids = [k.encode((j,)) for j in range(4)]
        else:
            left, right = map(prove, k.children)
            ids = [None] * 4
            for i, j in product(range(4), repeat=2):
                v = k.box.at(k.q.classifier, (left[i], right[j]))
                check(ids[i ^ j] in (None, v), "parity composition")
                ids[i ^ j] = v
                check(
                    k.join_table[k.children[0].context[left[i]]][
                        k.children[1].context[right[j]]
                    ]
                    == k.context[v],
                    "parity compact",
                )
                totals.update(joins=1)
        check(
            set(ids) == set(range(4)) and len(k.q.outputs) == len(set(k.context)) == 4,
            "four classes",
        )
        for i, c in enumerate(ids):
            check(
                k.q.outputs[c].data == ((0, 1, 1, 0) if i >= 2 else (1, 0, 0, 1)),
                "sensor",
            )
            for a in range(2):
                check(
                    k.step(c, a) == ids[2 * (i % 2) + ((i // 2) ^ a)], "parity update"
                )
                totals.update(edges=1)
        totals.update(regions=1)
        return ids

    prove(root)
    initial = rng.choices(range(4), k=root.width)
    actions = rng.choices(range(2), k=1024)
    history = oracle({"tree": wave(7), "initial": initial, "actions": actions})
    label = root.encode(initial, True)
    for a, (output, raw) in zip(actions, history, strict=True):
        check(list(root.q.outputs[label].data) == output, "trace sensor")
        label = root.step(label, a)
        check(label == root.encode(raw, True), "trace successor")
    print("large raw trace steps", len(history))
    print("inductive", root.width, 4**root.width, root.q.history, dict(totals))


def negative(oracle):
    spec = wave(2)
    ref = oracle(spec)
    verify(compile_tree(spec), ref)

    def corrupt(which):
        t = compile_tree(spec)
        if which == 0:
            t.q = replace(t.q, transitions=tuple(row[::-1] for row in t.q.transitions))
        if which == 1:
            t.q = replace(t.q, outputs=t.q.outputs[::-1])
        if which == 2:
            t.children[0].context = (0, 0, 0, 0)
        if which == 3:
            t.join_table = t.join_table[::-1]
        if which == 4:
            # Preserve every prediction while storing the whole child pair.
            l, r = t.children
            b = t.box
            pairs = list(product(range(4), repeat=2))
            old = [b.at(t.q.classifier, x) for x in pairs]

            def target(i, j, a):
                v = l.q.outputs[i].data[0] ^ r.q.outputs[j].data[0]
                return 4 * l.step(i, a ^ v) + r.step(j, v)

            t.q = replace(
                t.q,
                classifier=b.lift(lambda i, j: 4 * i + j, *b.x),
                outputs=tuple(t.q.outputs[i] for i in old),
                transitions=tuple(
                    tuple(target(i, j, a) for a in (0, 1)) for i, j in pairs
                ),
            )
            for i in range(16):
                for a in range(2):
                    check(
                        old[t.step(i, a)]
                        == ref[""][3][ref[""][2][16 * (i // 4) + i % 4][a]],
                        "mutation construction",
                    )
            contextualize(t)
        return t

    for which in range(5):
        candidate = corrupt(which)
        try:
            verify(candidate, ref)
        except AssertionError as e:
            print("mutant rejected", which, str(e))
        else:
            raise RuntimeError("mutation survived")

    def bit():
        b = Box([2])
        return leaf(b, b.row(0, [I, S]), [(b.x[0],), (b.row(0, [1, 0]),)])

    for route in [lambda a, l, r: (-1, 0), lambda a, l, r: (1, 0)]:
        try:
            join(bit(), bit(), 1, lambda l, r: l, route, lambda l, r: l == r)
        except ValueError:
            continue
        raise RuntimeError("invalid action survived")
    masked = contextualize(
        join(
            bit(), bit(), 1, lambda l, r: l, lambda a, l, r: (0, 0), lambda l, r: l == I
        )
    )
    for x in product(range(2), repeat=2):
        check(masked.encode(x) == masked.encode(x, True) == (-1 if x[0] else 0), "mask")
    print("invalid route, noninvariant mask and valid mask checked")


def run(seed):
    rng = random.Random(seed)
    specs = [sample(rng, i) for i in range(256)]
    print(
        "seed", seed, "sha256", hashlib.sha256(json.dumps(specs).encode()).hexdigest()
    )
    with subprocess.Popen(
        [sys.executable, "-I", str(Path(__file__).with_name("full.py"))],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        text=True,
    ) as p:

        def oracle(s):
            print(json.dumps(s), file=p.stdin, flush=True)
            return json.loads(p.stdout.readline())

        try:
            negative(oracle)
            large(oracle, rng)
            totals = Counter()
            for i, s in enumerate(specs):
                t = compile_tree(s)
                m = verify(t, oracle(s))
                print(i, json.dumps(m, sort_keys=True))
                totals.update(m)
            print("TOTAL", json.dumps(totals, sort_keys=True))
        finally:
            p.stdin.close()
        check(p.wait() == 0, "reference process")


if __name__ == "__main__":
    run(int(sys.argv[1]))
