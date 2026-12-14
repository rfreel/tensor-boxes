"""Two symbolic constructors. No trace or state input. All returned claims require checking."""

import json
import sys
from math import gcd, lcm
from pathlib import Path

import sympy as S


def learn(b, k, budget=360):
    # For the multiplicative coordinate, pullback sends X^d to b^d X^d.
    # Generate coefficient rings from prime factors of its defect, then
    # contract the output with each cyclic component. Keep irredundant hits.
    seen = set()
    parts = []
    for d in range(1, budget + 1):
        if budget % d:
            continue
        # Only small factors. Do not treat composite remainders as primes.
        for p in sorted(S.factorint(b**d - 1, limit=1500)):
            if p in seen or p > 1000000 or p >= k * b + 1 or not S.isprime(p):
                continue
            seen.add(p)
            if pow(b, d, p) != 1 or any(pow(b, i, p) == 1 for i in range(1, d)):
                continue
            if gcd(k, p) > 1:
                continue
            try:
                r = int(S.discrete_log(p, (-pow(k, -1, p)) % p, b))
            except ValueError:
                continue
            parts.append((int(p), d, r % d))
    # Combine via phase masks. These index exponents, not tensor values.
    left = set(range(budget))
    chosen = []
    for p, d, r in parts:
        mask = set(range(r, budget, d))
        if left & mask:
            chosen.append((p, d, r))
            left -= mask
        if not left:
            break
    L = lcm(*(d for _, d, _ in chosen))
    return dict(b=b, k=k, L=L, channels=chosen, gaps=sorted(i for i in left if i < L))


def poly(law):
    # Infer relations by eliminating all leaf parameters. No candidate monomials.
    # Close each region under both child ideals and its serial pullback.
    k, a, b, c, u, v = S.symbols("k a b c u v")
    n = len(law["base"])
    x = S.symbols(f"x0:{n}")
    y = S.symbols(f"y0:{n}")
    env = {str(z): z for z in (k, a, b, c, u, v) + x + y}

    def parse(field):
        return [S.sympify(t, locals=env) for t in law[field]]

    leaf, step, fork = map(parse, ["base", "step", "fork"])
    assert n == len(step) == len(fork)

    def sub(f, t):
        return S.expand(f.xreplace(dict(zip(x, t))))

    def gb(fs, vs):
        return S.groebner(fs, *vs, order="lex", domain=S.QQ)

    seed = gb([i - j for i, j in zip(x, leaf)], (a, b, c) + x + (k,))
    cand = [
        p.as_expr().as_numer_denom()[0]
        for p in seed.polys
        if not p.as_expr().has(a, b, c)
    ]
    trace = []
    while cand:
        trace.append(list(map(str, cand)))
        pair = gb(cand + [sub(f, y) for f in cand], x + y + (k, u, v))
        keep = [
            f for f in cand if all(pair.reduce(sub(f, t))[1] == 0 for t in (step, fork))
        ]
        if keep == cand:
            break
        cand = keep

    def lean(f):
        return S.sstr(f).replace("**", " ^ ").replace("*", " * ")

    return dict(
        rules=[lean(f) for f in cand],
        degree=max([S.Poly(f, *x, k).total_degree() for f in cand], default=None),
        trace=trace,
    )


def solve(rows):
    return [learn(b, t) for b, k, j in rows for t in (k, j)]


if __name__ == "__main__":
    inp = json.loads(Path(sys.argv[1]).read_text())
    data = (
        solve(inp)
        if isinstance(inp, list)
        else {key: poly(law) for key, law in inp.items()}
    )
    print(json.dumps(data, indent=2))
