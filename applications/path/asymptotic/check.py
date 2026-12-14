"""Pair identities and entropy ceilings, plus a zero-probability negative control."""

from itertools import combinations, product

from flint import arb, ctx
from sympy import Matrix, eye, zeros
from sympy import kronecker_product as kron

ctx.prec = 256
T = {0: 11, 15: 11, 3: 9, 12: 9, 5: 2, 10: 2}


def entry(bits):
    return T.get(int("".join(map(str, bits)), 2), 0)


def log2(x):
    return arb(x).log() / arb(2).log()


for pair in combinations(range(4), 2):
    name = "".join("ALMT"[i] for i in pair)
    rest = [i for i in range(4) if i not in pair]
    f = zeros(4)
    for s in product(range(2), repeat=4):
        f[2 * s[pair[0]] + s[pair[1]], 2 * s[rest[0]] + s[rest[1]]] = entry(s)
    r = f * f.T
    assert r.trace() == 412
    c, m, a, ceil = {
        "AL": (99, 1, 153, 2474),
        "MT": (99, 1, 153, 2474),
        "AM": (22, 2, 335, 2290),
        "LT": (22, 2, 335, 2290),
        "AT": (-18, 2, 339, 2284),
        "LM": (-18, 2, 339, 2284),
    }[name]
    v = Matrix([1, 0, 0, 1] if c > 0 else [0, 1, -1, 0])
    assert r == (103 - c) * eye(4) + 2 * c * v * v.T
    if c < 0:
        j = Matrix([[0, 1], [-1, 0]])
        assert kron(eye(2), j) * v == Matrix([1, 0, 0, 1])
    t = arb(a) / 1000
    k = arb(103) * m / (103 - abs(c))
    b = log2(100**t + 3) - t * log2(103)
    s = (b + 2 * k * t) / (1 - t + k * t)
    value = arb(2) ** ((2 + s) / 3)
    assert value < arb(ceil) / 1000
    print(name, "entropy ceiling", s.str(14), "F ceiling", value.str(14))
cost = log2(103 / (4 * arb(10).sqrt()))
print("necessary log2 condition product rate", (cost / 2).str(16))
assert cost / 2 > arb("1.51276823")

# Fix first three bits to 011. All pairs possible, all three forbidden.
for pair in combinations(range(3), 2):
    assert (
        sum(
            entry(s) ** 2
            for s in product(range(2), repeat=4)
            if all(s[i] == (0, 1, 1)[i] for i in pair)
        )
        > 0
    )
assert all(entry((0, 1, 1, z)) == 0 for z in range(2))
# Tilt M toward 0. Only 0101 then survives.
assert [entry((0, 1, 0, z)) for z in range(2)] == [0, 2]
print("three-way zero and perturbation verified")
# Three independent EPR extractions for a GHZ star
for target in [1, 2, 3]:
    e = Matrix(
        2,
        2,
        lambda i, j, target=target: entry(
            tuple(
                i if k == 0 else j if k == target else int(target == 3 and k == 2)
                for k in range(4)
            )
        ),
    )
    print("star edge", target, e.det())
    assert e.det() != 0
