"""Exact, target-blind ideal refinement. Only coefficient matrices, no state oracle."""

import itertools as it
import json
from math import gcd, lcm
from pathlib import Path

import sympy as sp

K, A, B, C, U, V = sp.symbols("k a b c u v")


def primitive(v):
    d = lcm(*(int(t.q) for t in v))
    z = [int(i * d) for i in v]
    f = gcd(*z)
    if not f:
        raise ValueError("zero basis vector")
    if next(i for i in z if i) < 0:
        f = -f
    return [x // f for x in z]


def nullpolys(basis, columns):
    rows = {}
    for j, col in enumerate(columns):
        for i, c in col.items():
            rows.setdefault(i, {})[j] = c
    if not rows:
        return basis
    mat = sp.MutableSparseMatrix(
        len(rows),
        len(basis),
        {(i, j): v for i, row in enumerate(rows.values()) for j, v in row.items()},
    )
    return [
        sp.expand(sum(a * b for a, b in zip(primitive(v), basis, strict=True) if a))
        for v in mat.nullspace()
    ]


def laws(case, d):
    n = len(case["leaf"])
    xs = sp.symbols(f"x0:{n}")
    ys = sp.symbols(f"y0:{n}")
    names = {str(x): x for x in (*xs, *ys, K, A, B, C, U, V)}

    def expr(s):
        return sp.sympify(s, locals=names)

    transitions = {
        tag: dict(zip(xs, map(expr, case[tag]), strict=True))
        for tag in ["leaf", "first", "second", "fork"]
    }
    basis = [
        sp.prod(p) if p else sp.Integer(1)
        for j in range(d + 1)
        for p in it.combinations_with_replacement((*xs, K), j)
    ]

    # Coefficient constraints for every independent leaf parameter.
    def base(p):
        return sp.Poly(
            p.xreplace(transitions["leaf"]), K, A, B, C, domain=sp.QQ
        ).as_dict()

    new = nullpolys(basis, [base(p) for p in basis])
    dims = [len(basis), len(new)]
    while new:
        basis = new
        gens = (*xs, *ys, K, U, V)
        right = dict(zip(xs, ys, strict=True))
        unary = sp.groebner(basis, *gens, domain=sp.QQ, order="grevlex")
        binary = sp.groebner(
            basis + [p.xreplace(right) for p in basis],
            *gens,
            domain=sp.QQ,
            order="grevlex",
        )

        def col(p, unary=unary, binary=binary, gens=gens):
            out = {}
            for tag, ideal in [("first", unary), ("second", unary), ("fork", binary)]:
                pulled = p.xreplace(transitions[tag])
                rem = ideal.reduce(pulled)[1]
                for mon, c in sp.Poly(rem, *gens, domain=sp.QQ).as_dict().items():
                    out[tag, mon] = c
            return out

        new = nullpolys(basis, [col(p) for p in basis])
        dims.append(len(new))
        if len(new) == len(basis):
            break
    return new, dims


def solve(case):
    track = []
    for d in range(1, 4):
        eqs, dims = laws(case, d)
        track.append(dims)
        if eqs:
            # Select a sparse generating subset by exact ideal containment.
            xs = sp.symbols(f"x0:{len(case['leaf'])}")
            kept = []
            for p in sorted(
                eqs, key=lambda x: (len(sp.Add.make_args(x)), len(str(x)), str(x))
            ):
                if (
                    not kept
                    or sp.groebner(kept, *xs, K, domain=sp.QQ, order="grevlex").reduce(
                        p
                    )[1]
                    != 0
                ):
                    kept.append(p)
            return {
                "degree": d,
                "dimensions": track,
                "polys": list(map(str, kept)),
                "basis": list(map(str, eqs)),
            }
    return {"degree": None, "dimensions": track, "polys": [], "basis": []}


if __name__ == "__main__":
    cases = json.loads(Path("laws.json").read_text())
    certs = []
    for i, case in enumerate(cases):
        certs.append(solve(case))
        print(i, certs[-1]["dimensions"], certs[-1]["polys"], flush=True)
    Path("certs.json").write_text(json.dumps(certs, indent=2) + "\n")
