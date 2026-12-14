import sys

import numpy as np
from scipy.optimize import minimize

rng = np.random.default_rng(int(sys.argv[1]))
v = np.eye(2).ravel()
g = (2 * np.eye(4) + 9 * np.outer(v, v)).reshape([2] * 4)
t = np.einsum("abcd,efgh->aebfcgdh", g, g).reshape([4] * 4)


def act(x, m, i):
    return np.moveaxis(np.tensordot(m, x, axes=(1, i)), 0, i)


def fun(x):
    ms = x.reshape(4, 4, 4)
    h = [t]
    for i, m in enumerate(ms):
        h.append(act(h[-1], m, i))
    p = h[-1]
    n = np.linalg.norm(p)
    p = p / n
    z = 0
    grad = np.zeros_like(p)
    ent = []
    for k in [4, 16, 64]:
        u, s, v = np.linalg.svd(p.reshape(k, -1), full_matrices=False)
        l = np.log2(s * s + 1e-100)
        e = -(s * s) @ l
        z += e
        ent.append(e)
        grad += ((u * (s * (l + e))) @ v).reshape(p.shape)
    grad *= 2 / n
    out = []
    for i in reversed(range(4)):
        out.append(
            np.moveaxis(grad, i, 0).reshape(4, -1)
            @ np.moveaxis(h[i], i, 0).reshape(4, -1).T
        )
        grad = act(grad, ms[i].T, i)
    return -z, np.array(out[::-1]).ravel()


for j in range(10):
    r = minimize(
        fun,
        rng.normal(size=64),
        jac=True,
        method="L-BFGS-B",
        options={"maxiter": 1200, "ftol": 1e-13},
    )
    print(j, -r.fun, 2 ** (-r.fun / 3), r.nit, flush=True)
    np.save(f"w{sys.argv[1]}_{j}", r.x)
