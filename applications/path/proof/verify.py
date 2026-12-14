"""Standalone integer certificate. Python 3.10+, no dependencies."""

import json
from itertools import pairwise, product
from math import prod
from pathlib import Path


def require(b):
    if not b:
        raise ValueError("certificate failed")


def det(a):
    if not a:
        return 1
    return sum(
        (-1) ** i * x * det([r[:i] + r[i + 1 :] for r in a[1:]])
        for i, x in enumerate(a[0])
    )


def mul(a, b):
    cols = list(zip(*b))
    return [[sum(x * y for x, y in zip(row, col)) for col in cols] for row in a]


def gram(a):
    return mul(a, list(zip(*a)))


def lower(a):
    # Newton identities for characteristic polynomial of integer Gram matrix
    n = len(a)
    t = sum(a[i][i] for i in range(n))
    b = a
    c = [1]
    traces = []
    for k in range(1, n + 1):
        traces.append(sum(b[i][i] for i in range(n)))
        v = -sum(x * y for x, y in zip(c, reversed(traces)))
        require(v % k == 0)
        c.append(v // k)
        b = mul(b, a)
    D = 1 << 32

    def above(q):
        # sign variations of det((x+q*t)I-D*a), all roots real
        s = [1]
        for i in range(1, n + 1):
            s = [x + q * t * y for x, y in zip(s + [c[i] * D**i], [0] + s)]
        signs = [x > 0 for x in s if x]
        return sum(x != y for x, y in pairwise(signs))

    h = 0
    for k in range(n):
        l, r = 0, D
        while r - l > 1:
            m = (r + l) // 2
            if above(m) > k:
                l = m
            else:
                r = m
        # p >= l/D and -log2 p >= -log2(r/D)
        N = 4096
        h += l * (32 * N - ((r**N - 1).bit_length()))
    return h * 10**6 // (D * N)


def check(ms):
    require(
        len(ms) == 4
        and all(
            len(m) == 4
            and all(len(row) == 4 and all(type(x) is int for x in row) for row in m)
            and det(m) != 0
            for m in ms
        )
    )
    terms = {0: 11, 15: 11, 3: 9, 12: 9, 5: 2, 10: 2}
    w = []
    for rows in product(*ms):
        w.append(
            sum(
                x
                * y
                * prod(
                    row[2 * ((a >> i) & 1) + ((b >> i) & 1)]
                    for row, i in zip(rows, [3, 2, 1, 0])
                )
                for a, x in terms.items()
                for b, y in terms.items()
            )
        )
    require(sum(x * x for x in w) > 0)
    bounds = []
    for n in [64, 16, 4]:
        a = [w[j : j + n] for j in range(0, 256, n)]
        bounds.append(lower(gram(list(zip(*a)) if n == 4 else a)))
    # h(1/51)< 7/50 via exact powers. S <= 1+h(2/103).
    require(2 * 51 < 103 and 51 ** (51 * 50) < 2 ** (7 * 51) * 50 ** (50 * 50))
    require(sum(bounds) > 6624000)
    return bounds


if __name__ == "__main__":
    ms = json.loads(Path(__file__).with_name("filters.json").read_text())
    print("lower bounds in millionths of a bit", check(ms))
    I = [[int(i == j) for i in range(4)] for j in range(4)]
    for bad in [[I] * 4, [I, I, I, [[0] * 4] * 4], ms[::-1][:2] + ms[2:]]:
        try:
            check(bad)
        except ValueError:
            continue
        raise RuntimeError("mutant accepted")
    print("three negative controls rejected")
