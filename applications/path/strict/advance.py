"""Exact cut identities, certified numerical bounds and mutation checks."""

from fractions import Fraction as F
from itertools import product

from flint import arb, ctx
from sympy import Matrix, eye

ctx.prec = 160
base = {0: 11, 3: 9, 5: 2, 10: 2, 12: 9, 15: 11}


def flatten(order, t):
    m = Matrix.zeros(4)
    for z in product(range(2), repeat=4):
        i, j, k, l = [z[a] for a in order]
        m[2 * i + j, 2 * k + l] = t.get(
            sum(v << i for i, v in enumerate(reversed(z))), 0
        )
    return m


v = Matrix([1, 0, 0, 1])


def check(t):
    assert flatten([0, 1, 2, 3], t) == 2 * eye(4) + 9 * v * v.T
    assert flatten([0, 2, 1, 3], t) == 9 * eye(4) + 2 * v * v.T
    assert flatten([0, 3, 1, 2], t).eigenvals() == {7: 1, 11: 3}


check(base)
for k, value in base.items():
    try:
        check(base | {k: value + 1})
    except AssertionError:
        continue
    raise ValueError("mutation survived")
print("three exact flattenings and six mutations checked")


def log2(x):
    return arb(x).log() / arb(2).log()


for name, low, high, alpha in [("AM", 9, 13, F(1, 8)), ("AT", 7, 11, F(1, 100))]:
    a = arb(alpha.numerator) / alpha.denominator
    r = log2(arb(412) / (low**2))
    e = (log2(100**a + 3) - a * log2(103) + a * r) / (1 - a)
    print(
        name,
        "exact shared-vector success exponent",
        r.str(14),
        "middle entropy ceiling",
        e.str(14),
    )
    print("alignment decay rate", log2(arb(high) / low).str(14))
    if name == "AM":
        assert e < arb("1.959")
print("required AT intersection-rate sum", log2(16 * arb(10).sqrt() / 49).str(14))
print("one-copy Lean bound", (arb(2) * (arb(21) / 480).exp()).str(15))
print("two-copy Lean floor", (arb(88).log() / 3).exp().str(15))
