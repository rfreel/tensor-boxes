import json
from pathlib import Path

from engine import poly, solve

read = lambda f: json.loads(Path(f).read_text())
rows = read("draw.json")
cs = solve(rows)
Path("certs.json").write_text(json.dumps(cs, indent=2))
spec = "import Spec\nopen Learn Box\nset_option linter.unusedVariables false\n"
header = "import Learned\nopen Learn Box\nset_option maxRecDepth 10000\nset_option maxHeartbeats 10000000\n"
ans = "import Sound\n" + header
chal = header
names = []


def claim(name, statement, proof):
    global ans, chal
    names.append(name)
    t = f"theorem {name} {statement} := "
    ans += t + proof + "\n"
    chal += t + "by sorry\n"


for name, law in read("laws.json").items():
    q = poly(law)
    if not q["rules"]:
        continue
    n = len(law["base"])

    def expr(text):
        for a in ["x", "y"]:
            for i in reversed(range(n)):
                text = text.replace(
                    a + str(i), a + ".2" * i + (".1" if i < n - 1 else "")
                )
        return text.replace("**", " ^ ")

    def tup(f):
        return "(" + ", ".join(map(expr, law[f])) + ")"

    spec += f"""namespace {name}
abbrev St := {" × ".join(["Int"] * n)}
def box : Law St where
 base k a b c := {tup("base")}
 step k x tag u v := {tup("step")}
 fuse k x y := {tup("fork")}
def inv (k : Int) (x : St) : Prop := {" ∧ ".join(expr(f) + " = 0" for f in q["rules"])}
end {name}
"""
    claim(
        name + ".valid",
        f": Holds {name}.box {name}.inv",
        f"""by
 apply Box.sound
 constructor <;> simp only [{name}.box,{name}.inv] <;> intros <;> grind""",
    )
for item in cs:
    b, k, L = [item[x] for x in ("b", "k", "L")]
    name = f"B{b}K{k}"
    lit = "[" + ", ".join(f"⟨{p},{d}⟩" for p, d, _ in item["channels"]) + "]"
    spec += f"def {name}.cs : List Ch := {lit}\n"
    params = f"{b} {k} {L} {name}.cs"
    claim(name + ".ok", ": OK " + params, "by decide +kernel")
    claim(
        name + ".degree",
        f"(c : Ch) (h : c ∈ {name}.cs) : {b}^c.d % c.p = 1 ∧ ∀ i, 0 < i → {b}^i % c.p = 1 → c.d ≤ i",
        f"minimal ({name}.ok.2.2.2 c h)",
    )
    claim(
        name + ".tree",
        f"(c : Ch) (h : c ∈ {name}.cs) (t : E) : tensor {b} t ^ c.d % c.p = 1",
        f"channel ({name}.ok.2.2.2 c h) t",
    )
    if not item["gaps"]:
        claim(name + ".upper", f": bad {b} {k}", f"cover {name}.ok (by decide +kernel)")
    elif item["channels"]:
        claim(
            name + ".partialResult",
            f"(n : Nat) (hn : 1 ≤ n) (h : safe {params} (n%{L}) = true) : ¬ prime (term {b} {k} n)",
            f"exclude {name}.ok n hn h",
        )
        claim(
            name + ".needed",
            f"(n : Nat) (hn : 1 ≤ n) (pr : prime (term {b} {k} n)) : n%{L} ∈ {item['gaps']}",
            f"obstruction {name}.ok _ (by decide +kernel) n hn pr",
        )
        r = item["channels"][0][2]
        claim(
            name + ".nonempty",
            f": safe {params} {r} = true ∧ {r} < {L}",
            "by decide +kernel",
        )
for m, s in [
    ("Learned", spec),
    ("Answers", ans),
    ("Challenge", chal),
    ("Audit", "import Answers\n" + "".join("#print axioms " + n + "\n" for n in names)),
]:
    Path(m + ".lean").write_text(s)
Path("comparator.json").write_text(
    json.dumps(
        dict(
            challenge_module="Challenge",
            solution_module="Answers",
            theorem_names=names,
            definition_names=[],
            permitted_axioms=["propext", "Quot.sound", "Classical.choice"],
        ),
        indent=2,
    )
)
full = "import Answers\nopen Learn\nset_option maxRecDepth 8000\n"
for b, k, j in rows:
    row = next(c for c in cs if c["b"] == b and c["k"] == j)
    gap = min((i or row["L"] for i in row["gaps"]), default=1)
    # One prime witness proposed per j by eliminating periodic composite phases.
    # Fail closed at the cost limit. A missing witness is encoded by 0.
    ns = [0]
    import math

    for a in range(1, min(k, 10001)):
        if a * b + 1 >= 15000:
            break
        g = math.gcd(a + 1, b - 1)
        candidates = set(range(1, 13))
        for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
            if g % p == 0:
                continue
            candidates -= {
                i
                for i in candidates
                if (a * pow(b, i, p) + 1) % p == 0 and a * b**i + 1 > p * g
            }
        i = min(candidates, default=0)
        ns.append(i if (a * b**i + 1) // g < 15000 else 0)
    full += f"""example : ¬ bad {b} {j} := by
 apply witness (n:={gap if j * b**gap + 1 < 15000 else 0}) <;> decide +kernel
example : leastK {b} {k} := by
 apply assemble (by decide)
 · exact B{b}K{k}.upper
 · apply finiteLower {ns}
   decide +kernel
"""
Path("Full.lean").write_text(full)
