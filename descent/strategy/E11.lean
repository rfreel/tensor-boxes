import Lift
open Joint Lift
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
abbrev A := Fin 4
theorem base : 1 < 2 := by decide
def D (i : Nat) (x : A) : A := [[0, 2, 1, 3], [1, 1, 3, 3]][i]![x.val]!
def view (x : A) : Nat := [1, 1, 0, 0][x.val]!
def w := build base (0 : A) (fun (_ : Unit) i => D i.val) (fun _ => ())
theorem refutation : Overlap (fun j => view (w 0 j)) 20 1 := by
  have H : ∀ i : Fin 2, view (w 0 (20+i.val)) = view (w 0 (20+i.val+1)) := by decide +kernel
  intro i hi
  exact H ⟨i,by omega⟩
#print axioms refutation
