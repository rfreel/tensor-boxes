"""Algebraic checks, rational threshold comparisons, numerical stress tests."""

import secrets

import numpy as np
from sympy import Matrix, eye, symbols
from sympy import Rational as R
from sympy import kronecker_product as kron

a, b, c, d = symbols("a b c d")
u = Matrix([[a, b], [c, d]])
j = Matrix([[0, 1], [-1, 0]])
assert u.T * j * u == u.det() * j
J = kron(j, j)
v = Matrix([1, 0, 0, 1])
g = eye(4) + R(9, 2) * v * v.T
assert J * g * J == g and J * J == eye(4)
assert (g - g.inv()).rank() == 1 and g.det() == 10 and (g.T * g).trace() == 103
assert 2**157 * 1000**150 < 2066**150
assert 2**828 * 100**375 > 462**375
assert 2066**2 < 4620000
assert R(4 * 283, 81) < R(2409, 1000) ** 3
seed = secrets.randbits(64)
print("audit seed", seed)
rng = np.random.default_rng(seed)
for _ in range(128):
    m = rng.normal(size=(4, 2, 2)) + 1j * rng.normal(size=(4, 2, 2))
    m /= np.sqrt(np.linalg.det(m))[:, None, None]
    x = np.kron(*m[:2]) @ np.array(g, dtype=float) @ np.kron(*m[2:]).T
    s = np.linalg.svd(x, compute_uv=False)
    assert s[2] <= 1 + 1e-8 and s @ s >= 103 - 1e-8
for n in range(1, 4):
    w = np.array(2 * g, dtype=float)
    for _ in range(n - 1):
        w = np.kron(w, np.array(2 * g, dtype=float))
    for _ in range(12):
        l, r = rng.normal(size=(2, *w.shape))
        x = l @ w @ r.T
        y = abs(l) @ w @ abs(r).T
        assert np.linalg.norm(x, "nuc") ** 2 <= (283 / 81) ** n * np.linalg.norm(y) ** 2
print("symbolic checks, rational comparisons and stress tests passed")
