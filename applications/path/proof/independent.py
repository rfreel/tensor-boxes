"""Second check via Kronecker matrices and rigorous complex ball enclosures."""

import json
from pathlib import Path

from flint import arb, arb_mat, ctx, fmpz_mat
from sympy import Matrix, eye
from sympy import kronecker_product as kron

ctx.prec = 768
a, b, c, d = [
    Matrix(m) for m in json.loads(Path(__file__).with_name("filters.json").read_text())
]
for m in (a, b, c, d):
    assert m.det() != 0
v = Matrix([1, 0, 0, 1])
g = 2 * eye(4) + 9 * v * v.T
p = [
    8 * (i // 2) + 4 * (j // 2) + 2 * (i % 2) + j % 2
    for i in range(4)
    for j in range(4)
]
x = kron(a, b) * kron(g, g).extract(p, p) * kron(c, d).T


def entropy(x):
    r = x * x.T
    lam = arb_mat(fmpz_mat([[int(z) for z in row] for row in r.tolist()])).eig(
        algorithm="rump"
    )
    vals = [z.real / arb(int(r.trace())) for z in lam]
    if not all(t > 0 for t in vals):
        raise ValueError
    return -sum(t * t.log() for t in vals) / arb(2).log()


h = [entropy(x.reshape(4, 64)), entropy(x), entropy(x.reshape(64, 4).T)]
print([s.str(19) for s in h])
F = (sum(h) * arb(2).log() / 3).exp()
print(F.str(19), F.sqrt().str(19))
if not F > arb("4.62126"):
    raise ValueError
