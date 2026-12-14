from pathlib import Path

p = Path("src")
out = (p / "Gate.lean").read_text() + "\n" + (p / "Five.lean").read_text()
for name, side in [("Positive", "prove"), ("Negative", "refute")]:
    raw = (p / (name + ".txt")).read_text()
    source = (p / (name + ".lean")).read_text()
    decl, prop = raw.split("theorem target : ")
    if not source.startswith(decl.rstrip() + "\nend Runs"):
        raise ValueError("definition changed")
    goal = prop.split(" := by sorry")[0]
    out += (
        f"\nnamespace {name}\n"
        + source
        + f"\ntheorem cert : Gate.Certificate ({goal}) .{side} := ⟨Runs.target⟩\nend {name}\n".replace(
            "theorem cert", "open Runs\ntheorem cert"
        )
    )
for i, b, m in [(101, 2, 3), (103, 2, 5), (106, 3, 4), (107, 3, 5), (111, 4, 5)]:
    out += f"""
theorem cert{i} : Gate.Certificate (∀ n p : Nat, 0 < p → ∃ i : Nat, i ≤ p ∧
    Lift.digits {b} (by decide) (n+i) % {m} ≠ Lift.digits {b} (by decide) (n+i+p) % {m}) .prove := by
  constructor
  change ∀ n p : Nat, 0 < p → ∃ i : Nat, i ≤ p ∧
    Lift.digits {b} (by decide) (n+i) % {m} ≠ Lift.digits {b} (by decide) (n+i+p) % {m}
  intro n p hp
  apply Classical.byContradiction
  intro h
  apply Case{i}.published_{b}_{m} n p hp
  intro j hj
  exact Classical.byContradiction (fun ne => h ⟨j,hj,ne⟩)
"""
Path("Bundle.lean").write_text(out)
