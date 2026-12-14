import Lift
open Joint Lift
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
abbrev A := Fin 5
theorem base : 1 < 4 := by decide
def D (i : Nat) (x : A) : A := [[0, 1, 2, 3, 4], [1, 2, 3, 4, 0], [2, 3, 4, 0, 1], [3, 4, 0, 1, 2]][i]![x.val]!
def view (x : A) : Nat := [0, 1, 2, 3, 4][x.val]!
def w := build base (0 : A) (fun (_ : Unit) i => D i.val) (fun _ => ())
def G (i : Nat) (x : A) : A := [[0, 1, 2, 3, 4], [1, 2, 3, 4, 0], [2, 3, 4, 0, 1], [3, 4, 0, 1, 2]][i]![x.val]!
def good (i : Nat) : Bool := [true, true, true, false][i]!
def nextA (x : A) : A := [1, 2, 3, 4, 0][x.val]!
def delay (i : Nat) : Nat := [3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 7, 6, 5, 4][i]!
theorem rule : law 4 D (w 0) := stationary base D 0 (by decide +kernel)
theorem clean (n p : Nat) (hp : 0<p) : ¬ Overlap (w 0) n p := by
  have f : pull 4 G (w 0) :=
    liftRadix D G _ base (by decide) rule (by decide +kernel) (by decide +kernel)
  have cancel : ∀ i : Fin 4, ∀ x y : A, G i.val x=G i.val y → x=y := by decide +kernel
  refine minimal _ (fun n p => 0*n+1*p) ?_ n p hp
  intro n p pos ov
  have res : p%4=0 := by
    by_cases z : p%4=0
    · exact z
    have mask : ∀ t : Fin 4, t.val≠0 → ∀ i : Fin 4, good i.val=true ∨ good ((i.val+t.val)%4)=true := by decide +kernel
    exact False.elim (exclude G (w 0) (by decide) f nextA good 4 delay
      (by decide +kernel) (by decide +kernel) (by decide +kernel) n p pos ov
      (mask ⟨p%4,by omega⟩ z))
  let x := (1*n+0*p+0)/4
  let y := (0*n+1*p+0)/4
  refine ⟨x,y,by dsimp [y]; omega,?_,by dsimp [x,y]; omega⟩
  intro j hj
  dsimp [y] at hj
  let u := 4*j+0
  have t := ov u (by dsimp [u]; omega)
  let i := (n+u)%4
  have hi : i<4 := by dsimp [i]; omega
  have left : 4*(x+j)+i=n+u := by dsimp [x,i,u]; omega
  have right : 4*(x+j+y)+i=n+u+p := by dsimp [x,y,i,u]; omega
  apply cancel ⟨i,hi⟩
  change G i _ = G i _
  rw [← f _ _ hi,← f _ _ hi,left,right]
  exact t

theorem observed (n p : Nat) (hp : 0<p) : ¬ Overlap (fun j => view (w 0 j)) n p := by
  have c : ∀ x y, view x=view y → x=y := by decide +kernel
  intro e
  exact clean n p hp (fun j hj => c _ _ (e j hj))
#print axioms observed
