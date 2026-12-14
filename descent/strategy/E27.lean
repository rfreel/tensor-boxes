import Lift
open Joint Lift
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
abbrev A := Fin 2
theorem base : 1 < 3 := by decide
def D (i : Nat) (x : A) : A := [[0, 0], [0, 1], [1, 1]][i]![x.val]!
def view (x : A) : Nat := [0, 1][x.val]!
def w := build base (0 : A) (fun (_ : Unit) i => D i.val) (fun _ => ())
theorem refutation : Overlap (fun j => view (w 0 j)) 0 3 := by
  have H : ∀ i : Fin 4, view (w 0 (0+i.val)) = view (w 0 (0+i.val+3)) := by decide +kernel
  intro i hi
  exact H ⟨i,by omega⟩
#print axioms refutation
