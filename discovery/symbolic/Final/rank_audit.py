"""Independent upper bound via symbolic pullback of degree-d monomials on
universal constructor inputs. No evaluation at sampled or concrete states."""

import itertools
from independent import Z, load, parse, plus, times, var, norm


def rank(cols):
    # Fraction-free column elimination. Pivots are polynomial monomials.
    piv = {}
    for p in cols:
        while p:
            m = max(p)
            if m not in piv:
                piv[m] = norm(p)
                break
            q = piv[m]
            p = norm(plus({a: v * q[m] for a, v in p.items()}, q, -p[m]))
    return len(piv)


def image(row, sub):
    return {"x" + str(i): parse(expr, sub) for i, expr in enumerate(row)}


def features(n, d):
    return [
        j
        for l in range(d + 1)
        for j in itertools.combinations_with_replacement(
            ["k"] + ["x" + str(i) for i in range(n)], l
        )
    ]


def upper(m, d):
    leaf = image(m["leaf"], {})
    # These two symbolic constructors bound every possible semantic invariant.
    # No fork, iteration or fixed point is needed for this independent bound.
    parametrizations = [leaf, image(m["first"], leaf), image(m["second"], leaf)]
    cols = []
    for exps in features(len(leaf), d):
        p = {}
        for i, t in enumerate(parametrizations):
            q = {Z: 1}
            for v in exps:
                q = times(q, t.get(v, var(v)))
            p.update({(i,) + a: b for a, b in q.items()})
        cols.append(p)
    return len(cols) - rank(cols)


def check():
    for name, m, c in zip(load("families"), load("laws"), load("certs"), strict=True):
        d = c["degree"]
        bounds = [upper(m, j) for j in range(1, d + 1)]
        basis = [parse(p, {}) for p in c["basis"]]
        lower = rank(basis)
        assert all(max(map(sum, b)) <= d for b in basis)
        assert lower == len(basis) and lower <= bounds[-1]
        print(
            name,
            "dimensions at most",
            bounds,
            "basis rank",
            lower,
            "tight",
            bounds[-1] == lower,
            "no lower degree",
            not any(bounds[:-1]),
        )


if __name__ == "__main__":
    check()
