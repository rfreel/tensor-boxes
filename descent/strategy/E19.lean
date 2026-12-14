import Lift
open Joint Lift
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
abbrev A := Fin 8
theorem base : 1 < 4 := by decide
def D (i : Nat) (x : A) : A := [[0, 1, 1, 7, 0, 6, 6, 7], [1, 0, 0, 6, 1, 7, 7, 6], [2, 4, 4, 5, 2, 3, 3, 5], [3, 5, 6, 0, 7, 1, 2, 4]][i]![x.val]!
def view (x : A) : Nat := [0, 1, 2, 1, 3, 0, 3, 2][x.val]!
def w := build base (0 : A) (fun (_ : Unit) i => D i.val) (fun _ => ())
theorem refutation : Overlap (fun j => view (w 0 j)) 30 1 := by
  have H : ∀ i : Fin 2, view (w 0 (30+i.val)) = view (w 0 (30+i.val+1)) := by decide +kernel
  intro i hi
  exact H ⟨i,by omega⟩
#print axioms refutation
