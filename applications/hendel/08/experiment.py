"""Finite-word measurement, infinite run discovery and independent raw tests."""

import hashlib
import random
import sys
from time import perf_counter
from typing import NamedTuple

from symbolic import Box


def require(ok):
    if not ok:
        raise AssertionError("mismatch")


def automaton(m):
    # Reading the next bit appends exactly one possible new window.
    b = Box([2, m])
    parity, tail = b.x
    zero = (parity, b.const(0))
    one = (
        b.lift(lambda p, t: p ^ int(t == m - 1), parity, tail),
        b.lift(lambda t: min(t + 1, m - 1), tail),
    )
    result = b.solve(parity, [zero, one])
    return result, b.at(result.classifier, (0, 0))


class Block(NamedTuple):
    # all-zero length if positive, otherwise zero
    empty: int
    front: int
    back: int
    inside: frozenset


def letter(v):
    return Block(1 - v, 1 - v, 1 - v, frozenset())


def merge(a, b):
    mid = a.inside | b.inside
    if not a.empty and not b.empty and a.back + b.front:
        mid = mid | {a.back + b.front}
    return Block(
        a.empty + b.empty if a.empty and b.empty else 0,
        a.front + b.front if a.empty else a.front,
        a.back + b.back if b.empty else b.back,
        mid,
    )


def finite(machine, d):
    q, start = machine
    vec = tuple(map(letter, q.outputs))
    counts = q.outputs
    for _ in range(d):
        vec = tuple(merge(vec[i], vec[j]) for i, j in q.transitions)
        counts = tuple(counts[i] + counts[j] for i, j in q.transitions)
    return vec[start], counts[start]


def discover(machine):
    q, start = machine
    vec = tuple(map(letter, q.outputs))
    seen = {}
    lengths = set()
    while vec not in seen:
        seen[vec] = len(seen)
        root = vec[start]
        lengths.update(root.inside)
        if not root.empty and root.front:
            lengths.add(root.front)
        vec = tuple(merge(vec[i], vec[j]) for i, j in q.transitions)
    return lengths, seen[vec], len(seen) - seen[vec]


def direct(m, d):
    # String matching with overlapping windows. No DFA or diagram.
    pattern = "1" * m

    def value(n):
        w = bin(n)[2:]
        return str(sum(w.startswith(pattern, i) for i in range(len(w))) % 2)

    word = "".join(map(value, range(1 << d)))
    parts = word.split("1")
    return (
        Block(
            len(word) if len(parts) == 1 else 0,
            len(parts[0]),
            len(parts[-1]),
            frozenset(len(x) for x in parts[1:-1] if x),
        ),
        word.count("1"),
    )


def listed(m):
    return (
        {1 << m, 1 << (m - 1), (1 << (m - 1)) + 1}
        | {1 << i for i in range(m - 1)}
        | {(1 << m) - (1 << i) for i in range(m - 1)}
    )


def test(seed):
    rng = random.Random(seed)
    cases = [(rng.randrange(2, 13), rng.randrange(1, 16)) for _ in range(100)]
    print("seed", seed, "case SHA256", hashlib.sha256(repr(cases).encode()).hexdigest())
    total = 0
    for m, d in cases:
        require(finite(automaton(m), d) == direct(m, d))
        total += 1 << d
    print("direct matches", len(cases), "raw symbols", total)
    # Benchmark a known Rudin-Shapiro sum over a huge prefix.
    t = perf_counter()
    machine = automaton(2)
    d = 4096
    b, n = finite(machine, d)
    imbalance = (1 << d) - 2 * n
    require(imbalance == 1 << (d // 2))
    print(
        "m=2 depth",
        d,
        "states",
        len(machine[0].outputs),
        "merges",
        len(machine[0].outputs) * d,
        "imbalance exponent",
        imbalance.bit_length() - 1,
        "seconds",
        perf_counter() - t,
        "closed runs",
        sorted(b.inside | {b.front}),
    )
    t = perf_counter()
    for m in range(3, 65):
        machine = automaton(m)
        got, start, period = discover(machine)
        require(len(machine[0].outputs) == 2 * m)
        require(got == listed(m))
        print(
            m,
            "states",
            len(machine[0].outputs),
            "cycle",
            start,
            period,
            "distinct",
            len(got),
        )
    print("infinite checks seconds", perf_counter() - t)
    # Negative control drops the run straddling a join.
    x = merge(letter(1), letter(0))
    y = merge(letter(0), letter(1))
    require(merge(x, y).inside == {2} and x.inside | y.inside != merge(x, y).inside)
    print("lost boundary rejected")


if __name__ == "__main__":
    test(int(sys.argv[1]))
