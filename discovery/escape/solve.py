import json, sys, math
from pathlib import Path
import sympy as S
from engine import learn


def read(p):
    return json.loads(Path(p).read_text())


def grow(b, k):
    # Pull back the observed k*X+1 under X -> X^(1+d*q).
    # For a geometric exponent shift the multiplier X^d must act as
    # identity in the quotient. Infer the least such d by exact division.
    result = learn(b, k)
    if not result["gaps"]:
        return result
    x = S.Symbol("x")
    f = S.Poly(k * x + 1, x, domain=S.QQ)
    trial = []
    for d in range(1, 9):
        r = S.Poly(x**d - 1, x, domain=S.QQ).rem(f)
        trial.append(str(r.as_expr()))
        if not r:
            break
    result["remainders"] = trial
    if r or b % 2 or b < 2:
        return result
    result["stride"] = d
    result["grammar"] = f"n=a*(1+{d}*q), a,q>0; divisor={b}^a+1"
    # Recurse inside the base. A matching factor in the base exponent
    # makes the same rule applicable even to all the remaining indices.
    for e in range(1 + d, b.bit_length() + 1, d):
        c, exact = S.integer_nthroot(b, e)
        if exact and c > 1:
            result["root"] = [int(c), e]
            break
    return result


out = []
src = "import Spec\nopen Learn\n"
head = "import Learned\nopen Learn\nset_option maxRecDepth 12000\nset_option maxHeartbeats 10000000\n"
answer = "import Escape\n" + head
challenge = head
names = []


def emit(name, stmt, proof):
    global answer, challenge
    names.append(name)
    line = "theorem " + name + " " + stmt + " := "
    answer += line + proof + "\n"
    challenge += line + "by sorry\n"


emit(
    "stride",
    " : ∃ d, periodSearch 8 = some d ∧ validStride d ∧ ∀ i, 0<i → validStride i → d ≤ i",
    "searchCertified",
)
emit(
    "nonperiodic",
    "(L N : Nat) (h : 0<L) : ¬PeriodicAfter (Dynamic 2) L N",
    "notPeriodic L N h",
)
emit("escapeAll", "(b : Nat) (h : 1<b) (e : 2 ∣ b) : Separates b 2", "beyond b h e")
emit(
    "finiteFailure",
    "(b : Nat) (h : 1<b) (e : 2 ∣ b) (ps : List Nat) (N : Nat) : ∃ n, N<n ∧ Dynamic 2 n ∧ ¬prime (b^n+1) ∧ ∀ p ∈ ps, 1<p → ¬p ∣ b^n+1",
    "noFinite b h e ps N",
)
emit("exponents", "(n : Nat) (h : 0<n) : Dynamic 2 n ↔ ¬Power n", "exactClass n h")
emit(
    "tensorRule",
    "(b : Nat) (hb : 1<b) (t : E) (ht : 0<weight t) (q : Nat) (hq : 0<q) : Proper b (weight t*(1+2*q)) (tensor b t+1)",
    "tensorFactor b hb t ht q hq",
)
for file in sys.argv[1:]:
    for b, k, j in read(file):
        row = []
        for a in (k, j):
            tag = f"B{b}K{a}"
            c = grow(b, a)
            row.append(c)
            if math.gcd(a + 1, b - 1) != 1:
                continue
            L = c["L"]
            lit = "[" + ", ".join(f"⟨{p},{d}⟩" for p, d, _ in c["channels"]) + "]"
            src += f"def {tag}.cs : List Ch := {lit}\n"
            emit(tag + ".ok", f": OK {b} {a} {L} {tag}.cs", "by decide +kernel")
            if not c["gaps"]:
                emit(
                    tag + ".fixed",
                    f": bad {b} {a}",
                    f"cover {tag}.ok (by decide +kernel)",
                )
            else:
                emit(
                    tag + ".necessary",
                    f"(n : Nat) (hn : 0<n) (p : prime (term {b} {a} n)) : n%{L} ∈ {c['gaps']}",
                    f"obstruction {tag}.ok _ (by decide +kernel) n hn p",
                )
            if "stride" not in c:
                continue
            d = c["stride"]
            assert a == 1
            emit(
                tag + ".strict",
                f": Separates {b} {d}",
                f"beyond {b} (by decide) (by decide)",
            )
            emit(
                tag + ".factor",
                f"(u q : Nat) (hu : 0<u) (hq : 0<q) : Proper {b} (u*(1+{d}*q)) ({b}^u+1)",
                "moving (by decide) hu hq",
            )
            emit(
                tag + ".needed",
                f"(n : Nat) (hn : 0<n) (p : prime ({b}^n+1)) : Power n",
                "neededPower (by decide) hn p",
            )
            if k > 1:
                emit(
                    tag + ".residual",
                    f"(h : leastK {b} {k}) : ∃ s : Nat, prime ({b}^(2^s)+1)",
                    "Learn.residual (by decide) (by decide) (by decide) h",
                )
            if "root" in c:
                u, e = c["root"]
                q = (e - 1) // d
                emit(
                    tag + ".nested",
                    f": bad {b} 1",
                    f"rootBad (c:={u}) (q:={q}) (by decide) (by decide) (by decide) (by decide)",
                )
                emit(
                    tag + ".refute",
                    f": ¬leastK {b} {k}",
                    f"fun h => h.2.2 1 (by decide) (by decide) {tag}.nested",
                )
        out.append(dict(source=file, row=row))
Path("certs.json").write_text(json.dumps(out, indent=2))
for name, s in [
    ("Learned", src),
    ("Challenge", challenge),
    ("Answers", answer),
    (
        "Audit",
        "import Answers\n" + "".join("#print axioms " + name + "\n" for name in names),
    ),
]:
    Path(name + ".lean").write_text(s)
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
