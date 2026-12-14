"""Independent explicit oracle. No solver routines used for matrix or pair semantics."""

import hashlib
import json
import random
import sys
from collections import Counter, deque
from dataclasses import replace
from itertools import combinations, product

from demo import main
from symbolic import Box
from zwicky import D, Tensor, V, compose


def require(x):
    if not x:
        raise AssertionError("audit failed")


def generate(r, k):
    sizes = [r.choice([2, 2, 3]) for _ in range(r.randint(2, 5))]
    pool = [
        (1, 0, 0, 1),
        (0, 1, 1, 0),
        (1, 0, 0, 0),
        (0, 0, 0, 0),
        (0, 1, -1, 0),
        (1, 1, 0, 1),
    ]
    rows = [
        [r.choice(pool[:2] if k % 4 == 0 else pool) for _ in range(s)] for s in sizes
    ]
    masked = k % 3 == 1
    forbidden = (r.randrange(sizes[0]), r.randrange(sizes[1])) if masked else None
    acts = []
    for _ in range(k % 4):
        a = []
        for i, s in enumerate(sizes):
            u, v = r.choices(range(len(sizes)), k=2)
            a.append(
                None
                if masked and i < 2
                else (u, v, [r.randrange(s) for _ in range(sizes[u] * sizes[v])])
            )
        acts.append(a)
    return sizes, rows, forbidden, acts


def build(case):
    sizes, rows, forbidden, acts = case
    b = Box(sizes)
    obs = b.tensors([[Tensor((V, D), m) for m in row] for row in rows], compose)
    valid = b.lift(lambda i, j: (i, j) != forbidden, b.x[0], b.x[1])

    def component(i, item):
        if item is None:
            return b.x[i]
        u, v, t = item
        return b.lift(lambda a, c: t[a * sizes[v] + c], b.x[u], b.x[v])

    actions = [[component(i, item) for i, item in enumerate(a)] for a in acts]
    return b, b.solve(obs, actions, valid)


def explicit(case):
    sizes, rows, forbidden, acts = case
    out = {}
    transitions = {}
    for x in product(*map(range, sizes)):
        if x[:2] == forbidden:
            continue
        a, b, c, d = 1, 0, 0, 1
        for i, j in enumerate(x):
            e, f, g, h = rows[i][j]
            a, b, c, d = e * a + f * c, e * b + f * d, g * a + h * c, g * b + h * d
        out[x] = (a, b, c, d)
        targets = []
        for action in acts:
            y = list(x)
            for i, rule in enumerate(action):
                if rule is not None:
                    u, v, values = rule
                    table = [
                        values[j : j + sizes[v]]
                        for j in range(0, len(values), sizes[v])
                    ]
                    y[i] = table[x[u]][x[v]]
            targets.append(tuple(y))
        transitions[x] = targets
    return out, transitions


def audit(case, b, q):
    out, trans = explicit(case)
    keys = list(out)
    ids = {x: b.at(q.classifier, x) for x in product(*map(range, case[0]))}
    require(all(ids[x] == -1 for x in ids if x not in out))
    require({ids[x] for x in keys} == set(range(len(q.outputs))))
    require(len(q.outputs) == len(q.transitions))
    for x, i in enumerate(keys):
        require(q.outputs[ids[i]].data == out[i] and q.outputs[ids[i]].ports == (V, D))
        require(q.transitions[ids[i]] == tuple(ids[t] for t in trans[i]))
    # Reverse reachability from unequal outputs in the unordered product automaton.
    number = {x: i for i, x in enumerate(keys)}
    nexts = [[number[y] for y in trans[x]] for x in keys]
    reverse = {}
    different = set()
    for i, j in combinations(range(len(keys)), 2):
        if out[keys[i]] != out[keys[j]]:
            different.add((i, j))
        else:
            for a, c in zip(nexts[i], nexts[j], strict=True):
                if a != c:
                    reverse.setdefault((min(a, c), max(a, c)), []).append((i, j))
    queue = deque(different)
    while queue:
        for p in reverse.get(queue.popleft(), ()):
            if p not in different:
                different.add(p)
                queue.append(p)
    for i, j in combinations(range(len(keys)), 2):
        require((ids[keys[i]] != ids[keys[j]]) == ((i, j) in different))
    n = len(keys)
    return n, n * (n - 1) // 2, len(different), n * len(case[3])


def large(b, q):
    # Count all prefixes by (decision node, independent parity triple).
    frontier = Counter({(q.classifier, 0): 1})
    for i in range(120):
        after = Counter()
        for (t, p), count in frontier.items():
            require(t.level >= i)
            for j in (0, 1):
                after[t.edges[j] if t.level == i else t, p ^ (j << (i % 3))] += count
        frontier = after
    labels = {p: t.value for (t, p) in frontier}
    require(
        len(frontier)
        == len(labels)
        == len(set(labels.values()))
        == len(q.outputs)
        == len(q.transitions)
        == 8
    )
    for (t, p), count in frontier.items():
        require(count == 2**117 and not t.edges)
        require(q.outputs[t.value].data == ((0, 1, 1, 0) if p & 1 else (1, 0, 0, 1)))
        require(q.transitions[t.value] == (labels[(p >> 1) | ((p & 1) << 2)],))
    print(
        "parity proof checked",
        sum(frontier.values()),
        "per class",
        min(frontier.values()),
    )


def negative():
    eye = (1, 0, 0, 1)
    swap = (0, 1, 1, 0)
    case = ([2, 2], [[eye, swap], [eye, eye]], None, [[(1, 1, [0, 0, 0, 1]), None]])
    b, q = build(case)
    audit(case, b, q)
    require(q.history == (2, 4))
    static = build((*case[:3], []))
    c, r = static
    # Stable refinement with redundant states, and a static-only false merge.
    fine = replace(q, transitions=((),) * 4)
    bad = [
        ((*case[:3], []), b, fine),
        (case, c, replace(r, transitions=((0,), (1,)))),
        (case, b, replace(q, transitions=q.transitions[::-1])),
        (case, b, replace(q, outputs=q.outputs[::-1])),
    ]
    for args in bad:
        try:
            audit(*args)
        except AssertionError:
            continue
        raise RuntimeError("mutant survived")
    for a in (b.const(2), b.const(1), c.x[0]):
        try:
            b.solve(b.x[0], [(a, b.x[1])], b.row(0, [True, False]))
        except ValueError:
            continue
        raise RuntimeError("invalid action accepted")
    require(b.solve(b.x[0], valid=b.const(False)).outputs == ())
    print("four mutants rejected, invalid inputs and empty domain checked")


def run(seed):
    negative()
    large(*main())
    r = random.Random(seed)
    cases = [generate(r, k) for k in range(256)]
    print(
        "seed",
        seed,
        "case digest",
        hashlib.sha256(json.dumps(cases).encode()).hexdigest(),
    )
    totals = Counter()
    records = []
    for k, case in enumerate(cases):
        b, q = build(case)
        n, p, d, e = audit(case, b, q)
        totals.update(
            cases=1,
            states=n,
            pairs=p,
            distinct=d,
            equivalent=p - d,
            edges=e,
            masked=int(case[2] is not None),
            dynamic=int(bool(case[3])),
            refined=int(len(q.history) > 1),
            compressed=int(n > len(q.outputs)),
        )
        records.append([k, n, q.history, p, d, e])
    print(dict(totals), "max strict rounds", max(len(x[2]) - 1 for x in records))
    print(json.dumps(records))


if __name__ == "__main__":
    run(int(sys.argv[1]))
