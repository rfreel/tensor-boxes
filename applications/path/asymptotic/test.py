"""Numerical stress test of branch selection, not a proof."""

import secrets
from itertools import product

import numpy as np

seed = secrets.randbits(64)
print("seed", seed)
rng = np.random.default_rng(seed)
g = (2 * np.eye(4) + 9 * np.outer(np.eye(2).flatten(), np.eye(2).flatten())).reshape(
    [2] * 4
)


def entropy(x):
    s = np.linalg.svd(x.reshape(round(x.size**0.5), -1), compute_uv=False) ** 2
    p = s[s > 0] / s.sum()
    return -p @ np.log2(p)


def act(x, ms):
    for i, m in enumerate(ms):
        x = np.moveaxis(np.tensordot(m, x, axes=(1, i)), 0, i)
    return x


w = np.einsum("abcd,efgh->aebfcgdh", g, g).reshape([4] * 4)
for _ in range(24):
    ms = rng.normal(size=(4, 2, 2)) + 1j * rng.normal(size=(4, 2, 2))
    y = act(g, ms)
    norm = np.linalg.norm(y) ** 2
    assert (
        sum(np.linalg.norm(z) ** 2 * entropy(z) for z in (y.real, y.imag)) / norm
        >= entropy(y) - 1 - 1e-10
    )
    u, s, v = np.linalg.svd(ms)
    d = [np.kron(a, a) for a in s]
    x = act(w, [np.kron(a, a) for a in v])
    z = act(x, [np.diag(a) for a in d])
    assert abs(entropy(z) - 2 * entropy(y)) < 1e-10
    for sites in (2, 4):
        avg = total = cost = 0
        for choices in product(([0], [1, 2], [3]), repeat=sites):
            ix = np.ix_(*(choices + (list(range(4)),) * (4 - sites)))
            if sites == 2:
                b = act(x, [np.eye(4), np.eye(4), np.diag(d[2]), np.diag(d[3])])[ix]
            else:
                b = x[ix]
            a = z[ix]
            p = (np.linalg.norm(a) / np.linalg.norm(z)) ** 2
            assert np.allclose(b / np.linalg.norm(b), a / np.linalg.norm(a))
            total += p
            h = (
                np.linalg.svd(a.reshape(a.shape[0] * a.shape[1], -1), compute_uv=False)
                ** 2
            )
            h = h[h > 0] / h.sum()
            avg -= p * (h @ np.log2(h))
            cost -= p * np.log2(p)
        assert abs(total - 1) < 1e-9 and avg + cost + 1e-9 >= entropy(z)
print("24 random complex trials passed")
