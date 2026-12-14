import Lift
open Joint Lift
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
abbrev A := Fin 6
theorem base : 1 < 2 := by decide
def D (i : Nat) (x : A) : A := [[0, 2, 3, 0, 5, 3], [1, 1, 4, 1, 4, 4]][i]![x.val]!
def view (x : A) : Nat := [0, 1, 0, 1, 0, 1][x.val]!
def w := build base (0 : A) (fun (_ : Unit) i => D i.val) (fun _ => ())
theorem refutation : Overlap (fun j => view (w 0 j)) 14 2 := by
  have H : ∀ i : Fin 3, view (w 0 (14+i.val)) = view (w 0 (14+i.val+2)) := by decide +kernel
  intro i hi
  exact H ⟨i,by omega⟩
#print axioms refutation
