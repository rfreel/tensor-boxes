import json
from pathlib import Path

names = ["Box." + t for t in ["sound", "arbitraryTime", "least", "maximal"]]
src = Path("core.txt").read_text()
for i, _ in enumerate(json.loads(Path("laws.json").read_text())):
    names.extend(
        f"T{i}.{x}"
        for x in [
            "stable",
            "discovered",
            "infinite",
            "proper",
            "consequence",
            "claim",
            "forever",
        ]
    )
    src += f"""namespace T{i}
theorem stable : Closed box inv := by sorry
theorem discovered : Holds box inv := by sorry
theorem infinite (k : Int) :
    Function.Injective (fun a : Int => eval box k (.leaf a 0 0)) := by sorry
theorem proper (k : Int) : ¬ goal k (outside k) := by sorry
theorem consequence (k : Int) (x : St) (h : inv k x) : goal k x := by sorry
theorem claim (k : Int) (t : Term) : goal k (eval box k t) := by sorry
theorem forever (k : Int) (t : Term) (f : Nat → Bool × Int × Int) (n : Nat) :
    goal k (repeatStep box k (eval box k t) f n) := by sorry
end T{i}
"""
Path("Challenge.lean").write_text(src)
Path("comparator.json").write_text(
    json.dumps(
        {
            "challenge_module": "Challenge",
            "solution_module": "Answers",
            "theorem_names": names,
            "definition_names": [],
            "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        },
        indent=2,
    )
)
Path("Audit.lean").write_text(
    "import Answers\n" + "".join("#print axioms " + t + "\n" for t in names)
)
