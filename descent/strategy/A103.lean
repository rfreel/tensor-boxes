import T103
open Joint Lift
theorem published_2_5 (start period : Nat) (pos : 0 < period) :
    ¬ ∀ j : Nat, j ≤ period →
      digits 2 (by decide) (start+j) % 5 =
      digits 2 (by decide) (start+j+period) % 5 := by
  have d := digital base D (w 0) (by decide +kernel) rule (by decide +kernel)
  intro eq
  apply clean start period pos
  intro j le
  apply Fin.ext
  rw [d,d]
  exact eq j le
#print axioms published_2_5
