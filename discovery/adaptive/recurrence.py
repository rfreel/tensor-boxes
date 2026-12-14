"""Backward closure on recursive unary cells. Each input is a vector initial
condition, polynomial updates, and ONE requested equality. No state sampling."""

import json
from pathlib import Path

import sympy as S


def close(problem, fuel=24):
    n = len(problem["init"])
    x = S.symbols(f"x0:{n}")
    env = {str(v): v for v in x}
    parse = lambda t: S.sympify(t, locals=env)
    g = parse(problem["goal"])
    act = dict(zip(x, map(parse, problem["step"])))
    init = dict(zip(x, map(parse, problem["init"])))
    basis = []
    for i in range(fuel):
        if g.xreplace(init).expand() != 0:
            return None
        basis.append(g)
        h = g.xreplace(act).expand()
        rem = S.groebner(basis, *x, domain=S.QQ).reduce(h)[1]
        if rem == 0:
            return basis
        g = rem.as_numer_denom()[0].expand()
    return None


def write(problems):
    src = "import Std\nset_option maxHeartbeats 4000000\nset_option maxRecDepth 8000\n"
    for name, p in problems.items():
        basis = close(p)
        if not basis:
            print(name, "UNKNOWN")
            continue
        n = len(p["init"])

        def fmt(s):
            s = str(s).replace("**", " ^ ").replace("*", " * ")
            for i in reversed(range(n)):
                s = s.replace(
                    "x" + str(i), "x" + ".2" * i + (".1" if i < n - 1 else "")
                )
            return s

        print(name, list(map(str, basis)))
        src += f"""namespace {name}
abbrev St := {" × ".join(["Int"] * n)}
def act (x : St) : St := ({", ".join(map(fmt, p["step"]))})
def seq : Nat → St
 | 0 => ({", ".join(map(fmt, p["init"]))})
 | n+1 => act (seq n)
def inv (x : St) : Prop := {" ∧ ".join(fmt(g) + " = 0" for g in basis)}
def target (x : St) : Prop := {fmt(p["goal"])} = 0
theorem inductiveInv (n : Nat) : inv (seq n) := by
 induction n with
 | zero => unfold inv; decide +kernel
 | succ n ih => rw [seq]; simp only [inv,act] at *; grind
theorem result (n : Nat) : target (seq n) := by
 have h := inductiveInv n
 simp only [inv,target] at *
 grind
#print axioms result
end {name}
"""
    Path("Rec.lean").write_text(src)


if __name__ == "__main__":
    write(json.loads(Path("rec.json").read_text()))
