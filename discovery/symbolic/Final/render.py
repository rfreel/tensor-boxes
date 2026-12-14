"""Small AST translation for integer polynomial terms. No Lean code accepted."""

import ast
import json
import sys
from pathlib import Path


def proj(x, j, n):
    return x + ".2" * j + (".1" if j < n - 1 else "")


def term(text, n, external=""):
    def walk(t):
        if isinstance(t, ast.Constant) and type(t.value) is int:
            return str(t.value)
        if isinstance(t, ast.Name):
            if t.id in ["k", *external]:
                return t.id
            for v in "xy":
                for j in range(n):
                    if t.id == v + str(j):
                        return proj(v, j, n)
        if isinstance(t, ast.UnaryOp) and isinstance(t.op, ast.USub):
            return "(-" + walk(t.operand) + ")"
        if isinstance(t, ast.BinOp):
            op = {ast.Add: "+", ast.Sub: "-", ast.Mult: "*", ast.Pow: "^"}[type(t.op)]
            if op == "^" and not (
                isinstance(t.right, ast.Constant)
                and type(t.right.value) is int
                and t.right.value >= 0
            ):
                raise ValueError("exponent")
            return "(" + walk(t.left) + " " + op + " " + walk(t.right) + ")"
        raise ValueError(ast.dump(t))

    return walk(ast.parse(text, mode="eval").body)


def read(name):
    return json.loads(Path(name + ".json").read_text())


def compile_laws():
    src = "import Syntax\nopen Box\nset_option linter.unusedVariables false\n"
    for i, m in enumerate(read("laws")):
        n = len(m["leaf"])

        def row(f, ext="", m=m, n=n):
            if len(m[f]) != n:
                raise ValueError("arity")
            return "(" + ", ".join(term(e, n, ext) for e in m[f]) + ")"

        tp = " × ".join(["Int"] * n)
        src += f"""namespace T{i}
abbrev St := {tp}
def box : Law St where
  base k a b c := {row("leaf", "abc")}
  step k x tag u v := if tag then {row("first", "uv")} else {row("second", "uv")}
  fuse k x y := {row("fork")}
end T{i}
"""
    Path("Inputs.lean").write_text(src)


def targets():
    src = "import Inputs\nset_option linter.unusedVariables false\n"
    for i, (m, g) in enumerate(zip(read("laws"), read("goals"), strict=True)):
        src += f"def T{i}.goal (k : Int) (x : T{i}.St) : Prop := {term(g, len(m['leaf']))} = 0\n"
        miss = read("outside")[i]
        rhs = ", ".join(term(z, len(m["leaf"])) for z in miss)
        src += f"def T{i}.outside (k : Int) : T{i}.St := ({rhs})\n"
    Path("Goals.lean").write_text(src)


def emit():
    defs = "import Inputs\nset_option linter.unusedVariables false\n"
    src = "import Kernel\nimport Guesses\nopen Box\nset_option maxHeartbeats 8000000\nset_option maxRecDepth 8000\n"
    for i, (m, c) in enumerate(zip(read("laws"), read("certs"), strict=True)):
        n = len(m["leaf"])
        if not c["polys"]:
            raise ValueError(f"UNKNOWN {i}")
        law = " ∧\n  ".join(term(p, n) + " = 0" for p in c["polys"])
        defs += f"def T{i}.inv (k : Int) (x : T{i}.St) : Prop :=\n  {law}\n"
        src += f"""namespace T{i}
theorem stable : Closed box inv := by
  constructor
  · intro k a b c
    simp only [box, inv]
    grind
  · intro k x tag u v h
    cases tag <;> simp only [box, inv, Bool.false_eq_true, ↓reduceIte] at * <;> grind
  · intro k x y h j
    simp only [box, inv] at *
    grind
theorem discovered : Holds box inv := sound box inv stable
theorem infinite (k : Int) :
    Function.Injective (fun a : Int => eval box k (.leaf a 0 0)) := by
  intro a b h
  simp only [eval,box,Prod.mk.injEq] at h
  grind
end T{i}
"""
    Path("Guesses.lean").write_text(defs)
    Path("Invariants.lean").write_text(src)


def finish():
    src = "import Goals\nimport Invariants\nopen Box\nset_option maxHeartbeats 8000000\nset_option maxRecDepth 8000\n"
    for i, _ in enumerate(read("laws")):
        src += f"""namespace T{i}
theorem proper (k : Int) : ¬ goal k (outside k) := by
  simp only [goal,outside]
  grind
theorem consequence (k : Int) (x : St) (h : inv k x) : goal k x := by
  simp only [goal,inv] at *
  grind
theorem claim (k : Int) (t : Term) : goal k (eval box k t) :=
  consequence _ _ (discovered k t)
theorem forever (k : Int) (t : Term) (f : Nat → Bool × Int × Int) (n : Nat) :
    goal k (repeatStep box k (eval box k t) f n) :=
  consequence _ _ (arbitraryTime _ _ stable k t f n)
end T{i}
"""
    Path("Answers.lean").write_text(src)


if __name__ == "__main__":
    {"inputs": compile_laws, "goals": targets, "emit": emit, "finish": finish}[
        sys.argv[1]
    ]()
