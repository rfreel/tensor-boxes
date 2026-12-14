"""Independent instance producer. Emits polynomial tensors, properties and ambient negative witnesses.
None of the property files is mounted by the synthesizer.
"""

import json
import random
from pathlib import Path

import sympy as s

a, b, c, k, u, v = s.symbols("a b c k u v")
X = s.symbols("x0:5")
Y = s.symbols("y0:5")


def make(r):
    def nonzero():
        return r.choice([-2, -1, 1, 2])

    def encode(name, leaf, step1, step2, fuse, goal, bad):
        # Unimodular change of coordinates, including the free parameter.
        # All coordinates are still integral and there is an exact inverse.
        n = len(leaf)
        x = X[:n]
        y = Y[:n]
        perm = list(range(n))
        r.shuffle(perm)
        p = s.eye(n)[perm, :]
        for _ in range(2):
            i, j = r.sample(range(n), 2)
            p[i, :] += r.choice([-1, 1]) * p[j, :]
        t = s.zeros(n, 1)
        t[r.randrange(n)] = r.choice([-1, 1]) * k
        t[r.randrange(n)] += nonzero()

        def enc(vec):
            return list(p * s.Matrix(list(vec)) + t)

        def dec(vec):
            return list(p.inv() * (s.Matrix(vec) - t))

        subs = dict(zip(x + y, dec(x) + dec(y), strict=True))

        def fmt(expr):
            return str(s.expand(expr))

        def apply(vec):
            return [fmt(e.xreplace(subs)) for e in enc(vec)]

        law = {
            "leaf": apply(leaf),
            "first": apply(step1),
            "second": apply(step2),
            "fork": apply(fuse),
        }
        return name, law, fmt(s.sympify(goal).xreplace(subs)), list(map(fmt, enc(bad)))

    # Arbitrary products with an intermediate bilinear contraction.
    def rank():
        x = s.Matrix(2, 2, X[:4])
        y = s.Matrix(2, 2, Y[:4])
        d = s.Matrix(2, 2, [nonzero() for _ in range(4)])
        left = s.Matrix([[1, u], [0, 1]])
        right = s.Matrix([[1, 0], [v, 1]])
        return encode(
            "rank_one",
            [a, b, c * a, c * b],
            left * x * right,
            right * x * left,
            x * d * y,
            x.det(),
            [1, 0, 0, 1],
        )

    # Norm in a quadratic algebra, including the split and singular cases.
    def norm():
        q = nonzero() * k + nonzero()
        x, y, z = X[:3]

        def combine(A, B, C):
            return [x * A + q * y * B, x * B + y * A, z * C]

        return encode(
            "quadratic_norm",
            [a, 0, a * a],
            combine(1, u, 1 - q * u**2),
            combine(v, 1, v**2 - q),
            combine(*Y[:3]),
            x * x - q * y * y - z,
            [0, 0, 1],
        )

    # An independent random binary cubic with a mixed cocycle.
    def cubic():
        coeff = [nonzero() for _ in range(4)]

        def F(x, y):
            return sum(d * x**i * y ** (3 - i) for i, d in enumerate(coeff))

        x, y, z = X[:3]

        def add(a, b, c):
            return [x + a, y + b, z + c + F(x + a, y + b) - F(x, y) - F(a, b)]

        return encode(
            "cubic_cocycle",
            [a, 0, F(a, 0)],
            add(u, v, F(u, v)),
            [-x, -y, -z],
            add(*Y[:3]),
            z - F(x, y),
            [0, 0, 1],
        )

    # The projected discriminant does not determine the first moments.
    def moments():
        x, y, h, j, l = X

        def shift(i, t):
            return [
                x + i,
                y + t,
                h + 2 * i * x + i * i,
                j + i * y + t * x + i * t,
                l + 2 * t * y + t * t,
            ]

        w = nonzero()
        r1, r2, r3, r4, r5 = Y
        return encode(
            "moments",
            [a, b, a**2, a * b, b**2],
            shift(u, v),
            [x + w * y, y, h + 2 * w * j + w * w * l, j + w * l, l],
            [
                x + r1,
                y + r2,
                h + r3 + 2 * x * r1,
                j + r4 + x * r2 + y * r1,
                l + r5 + 2 * y * r2,
            ],
            h * l - j * j,
            [0, 0, 1, 0, 1],
        )

    # Coupled tensor channels have a visible component and a latent component.
    def channels():
        x, y, z, w = X[:4]
        i, j, h, l = Y[:4]
        d = nonzero()

        def m(a, b, c, e):
            return [a * c + d * b * e, a * e + b * c]

        return encode(
            "coupled_channels",
            [a, b, a, b],
            [y, x + u * y, w, z + u * w],
            [x + v * y, y, z + v * w, w],
            m(x, y, i, j) + m(z, w, h, l),
            x - z,
            [1, 0, 0, 0],
        )

    cases = [f() for f in [rank, norm, cubic, moments, channels]]
    r.shuffle(cases)
    return cases


if __name__ == "__main__":
    cases = make(random.Random(int(Path("seed.txt").read_text())))
    for name, data in zip(
        ["families", "laws", "goals", "outside"], zip(*cases, strict=True), strict=True
    ):
        Path(name + ".json").write_text(json.dumps(data, indent=2) + "\n")
