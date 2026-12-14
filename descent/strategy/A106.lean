import T106
open Joint Lift
theorem published_3_4 (start period : Nat) (pos : 0 < period) :
    ¬ ∀ j : Nat, j ≤ period →
      digits 3 (by decide) (start+j) % 4 =
      digits 3 (by decide) (start+j+period) % 4 := by
  have d := digital base D (w 0) (by decide +kernel) rule (by decide +kernel)
  intro eq
  apply clean start period pos
  intro j le
  apply Fin.ext
  rw [d,d]
  exact eq j le
#print axioms published_3_4
