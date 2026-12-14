from pathlib import Path
import json,subprocess,sys
def link(name,b,m):
    return f"""import {name}
open Joint Lift
theorem published_{b}_{m} (start period : Nat) (pos : 0 < period) :
    ¬ ∀ j : Nat, j ≤ period →
      digits {b} (by decide) (start+j) % {m} =
      digits {b} (by decide) (start+j+period) % {m} := by
  have d := digital base D (w 0) (by decide +kernel) rule (by decide +kernel)
  intro eq
  apply clean start period pos
  intro j le
  apply Fin.ext
  rw [d,d]
  exact eq j le
#print axioms published_{b}_{m}
"""
for i,b,m in [(101,2,3),(103,2,5),(106,3,4),(107,3,5),(111,4,5)]:
    Path(f'A{i}.lean').write_text(link('T'+str(i),b,m))
