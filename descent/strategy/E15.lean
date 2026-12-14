import Lift
open Joint Lift
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
abbrev A := Fin 8
theorem base : 1 < 2 := by decide
def D (i : Nat) (x : A) : A := [[0, 2, 4, 6, 4, 6, 0, 2], [1, 3, 5, 7, 5, 7, 1, 3]][i]![x.val]!
def view (x : A) : Nat := [0, 0, 1, 2, 0, 1, 1, 2][x.val]!
def w := build base (0 : A) (fun (_ : Unit) i => D i.val) (fun _ => ())
theorem refutation : Overlap (fun j => view (w 0 j)) 2 4 := by
  have H : ∀ i : Fin 5, view (w 0 (2+i.val)) = view (w 0 (2+i.val+4)) := by decide +kernel
  intro i hi
  exact H ⟨i,by omega⟩
#print axioms refutation
