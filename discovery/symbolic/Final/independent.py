"""Independent exact arithmetic checker. Pure Python sparse integer polynomials.
No SymPy, no Lean evaluation, no numerical substitutions."""

import ast
import json
import math
from pathlib import Path

keys = (
    ["x" + str(i) for i in range(5)] + ["y" + str(i) for i in range(5)] + list("kuvabc")
)
Z = (0,) * len(keys)


def plus(p, q, s=1):
    r = p.copy()
    for m, c in q.items():
        r[m] = r.get(m, 0) + s * c
        if not r[m]:
            del r[m]
    return r


def times(p, q):
    r = {}
    for m, c in p.items():
        for n, d in q.items():
            a = tuple(map(int.__add__, m, n))
            r[a] = r.get(a, 0) + c * d
    return {m: c for m, c in r.items() if c}


def var(k):
    return {tuple(int(v == k) for v in keys): 1}


def parse(s, sub):
    def rec(t):
        if isinstance(t, ast.Name):
            if t.id not in keys:
                raise ValueError(t.id)
            return sub.get(t.id, var(t.id))
        if isinstance(t, ast.Constant):
            return {Z: t.value} if t.value else {}
        if isinstance(t, ast.UnaryOp) and isinstance(t.op, ast.USub):
            return plus({}, rec(t.operand), -1)
        if isinstance(t, ast.BinOp):
            x = rec(t.left)
            if isinstance(t.op, ast.Pow):
                out = {Z: 1}
                for _ in range(t.right.value):
                    out = times(out, x)
                return out
            y = rec(t.right)
            if isinstance(t.op, ast.Mult):
                return times(x, y)
            if isinstance(t.op, ast.Add):
                return plus(x, y)
            if isinstance(t.op, ast.Sub):
                return plus(x, y, -1)
        raise ValueError(t)

    return rec(ast.parse(s, mode="eval").body)


def diff(m, n):
    return tuple(map(int.__sub__, m, n))


def norm(p):
    if not p:
        return p
    d = math.gcd(*p.values()) * (1 if p[max(p)] > 0 else -1)
    return {k: v // d for k, v in p.items()}


def reduce_poly(p, base):
    # Lexicographic order. Eliminate leading terms with pseudo-division.
    while p:
        m = max(p)
        for q in base:
            n = max(q)
            e = diff(m, n)
            if min(e) >= 0:
                p = norm(plus(times(p, {Z: q[n]}), times(q, {e: p[m]}), -1))
                break
        else:
            return p
    return p


def complete(ps):
    base = []
    todo = ps.copy()
    while todo:
        p = norm(reduce_poly(todo.pop(), base))
        if not p:
            continue
        m = max(p)
        for q in base:
            n = max(q)
            common = tuple(map(max, m, n))
            if sum(common) == sum(m) + sum(n):
                continue
            todo.append(
                plus(
                    times(p, {diff(common, m): q[n]}),
                    times(q, {diff(common, n): p[m]}),
                    -1,
                )
            )
        base.append(p)
    return base


def load(q):
    return json.loads(Path(q + ".json").read_text())


def audit():
    for i, (name, m, g, cs, bad) in enumerate(
        zip(
            *(load(q) for q in ("families", "laws", "goals", "certs", "outside")),
            strict=True,
        )
    ):
        inv = cs["polys"]
        n = len(m["leaf"])

        def bind(xs):
            return {"x" + str(j): parse(p, {}) for j, p in enumerate(xs)}

        rename = {"x" + str(j): var("y" + str(j)) for j in range(n)}
        left = [parse(p, {}) for p in inv]
        right = [parse(p, rename) for p in inv]
        one = complete(left)
        if any(reduce_poly(parse(p, {}), one) for p in cs["basis"]):
            raise ValueError("basis reduction")
        both = complete(left + right)
        if not inv or any(not p for p in left):
            raise ValueError("empty")
        if reduce_poly(parse(g, {}), one):
            raise ValueError("target")
        if not parse(g, bind(bad)):
            raise ValueError("tautology")
        if not reduce_poly(parse(g, {}), []):
            raise ValueError("zero goal")
        for tag in ["leaf", "first", "second", "fork"]:
            ideal = {"leaf": [], "first": one, "second": one, "fork": both}[tag]
            sub = bind(m[tag])
            for p in inv:
                rem = reduce_poly(parse(p, sub), ideal)
                if rem:
                    raise ValueError((name, tag, len(rem)))
        # Independently distinguish dropped auxiliary hypotheses.
        lost = sum(
            bool(reduce_poly(parse(g, {}), complete(left[:j] + left[j + 1 :])))
            for j in range(len(left))
        )
        print(
            i,
            name,
            "degree",
            max(sum(e) for p in left for e in p),
            "equations",
            len(inv),
            "terms",
            sum(map(len, left)),
            "goal outside ideal after single deletion",
            lost,
            flush=True,
        )


if __name__ == "__main__":
    audit()
