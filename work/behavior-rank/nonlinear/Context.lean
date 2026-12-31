import Discovery
set_option autoImplicit false
namespace BehaviorRank.Nonlinear
variable {A O P X : Type} (m : Z.Machine A O)

-- The ATG observation map factors exactly through the proposed code iff
-- the code's fibers preserve all contexts. Extra distinctions are allowed.
theorem factors (base : m.S) (q : m.S → X) :
    (∃ view : X → List A → O, ∀ x w, view (q x) w = Z.trace m x w) ↔
    ∀ x y, q x = q y → Z.Same m x y := by
  classical
  constructor
  · rintro ⟨v,ok⟩ x y e w
    rw [← ok, ← ok, e]
  · intro h
    let choose (b : X) := if e : ∃ x, q x = b then Classical.choose e else base
    refine ⟨fun b => Z.trace m (choose b), fun x => h _ _ ?_⟩
    have hx : ∃ y, q y = q x := ⟨x,rfl⟩
    simp only [choose, dite_eq_left hx]
    exact Classical.choose_spec hx

-- Combining sensors intersects the two indistinguishability relations.
def sensor (f : m.S → P) : Z.Machine A P := ⟨m.S,f,m.step⟩
def joint (f : m.S → P) := sensor m (fun x => (m.showAt x,f x))

theorem meet (f : m.S → P) (x y : m.S) :
    Z.Same (joint m f) x y ↔ Z.Same m x y ∧ Z.Same (sensor m f) x y := by
  have pair (z : m.S) (w : List A) : Z.trace (joint m f) z w =
      (Z.trace m z w, Z.trace (sensor m f) z w) := by
    induction w generalizing z with
    | nil => rfl
    | cons a w ih => exact ih (m.step z a)
  constructor
  · intro h
    have e (w) := (pair x w).symm.trans ((h w).trans (pair y w))
    exact ⟨fun w => congrArg Prod.fst (e w), fun w => congrArg Prod.snd (e w)⟩
  · rintro ⟨h,g⟩ w
    rw [pair, pair, h w, g w]

-- Exact boundary for a candidate XOR-linear code, regardless of dynamics.
open Affine
theorem xorBoundary {n k : Nat} (beh : Bits n → X) (q : Bits n → Bits k) (lin : Lin q) :
    (∀ x y, q x = q y ↔ beh x = beh y) ↔
      (∀ x y, beh x = beh y ↔ beh (add x y) = beh zero) ∧
      ∀ z, q z = zero ↔ beh z = beh zero := by
  have diff (x y) : q x = q y ↔ q (add x y) = zero := by
    rw [lin]
    constructor
    · intro e; rw [e, selfZero]
    · intro e
      rw [← cancel (q x) (q y), e]
      funext i
      simp [add,zero]
  constructor
  · intro h
    have t (z) := h z zero
    simp only [lin.atZero] at t
    exact ⟨fun x y => (h x y).symm.trans ((diff x y).trans (t _)),t⟩
  · rintro ⟨transl,ker⟩ x y
    exact (diff x y).trans ((ker _).trans (transl x y).symm)

def three : Z.Machine Unit (Fin 3) where
  S := Fin 4
  showAt x := if x.val < 2 then 0 else if x.val = 2 then 1 else 2
  step x _ := x

local instance : DecidableEq three.S := inferInstanceAs (DecidableEq (Fin 4))

theorem threeWidth : Online three 2 ∧ ¬Cost three 1 := by
  let states : List three.S := List.finRange 4
  have hs : ∀ x : three.S, x ∈ states := by
    change ∀ x : Fin 4, x ∈ List.finRange 4
    simp
  have ha : ∀ u : Unit, u ∈ [()] := by simp
  have w : width three states [()] = 2 := by unfold states; decide +kernel
  rw [onlineSharp three states [()] hs ha (0 : Fin 4),
      sharp three states [()] hs ha (0 : Fin 4), w]
  decide

theorem nonlinear :
    (∀ x y : Bool, (x && y) = false ↔ (x,y) ≠ (true,true)) ∧
    (¬ ∃ q : Bits 2 → Bits 1, Lin q ∧ ∀ x y, q x = q y ↔
      (x 0 && x 1) = (y 0 && y 1)) := by
  constructor
  · decide
  · rintro ⟨q,l,h⟩
    have e := ((xorBoundary (fun x : Bits 2 => x 0 && x 1) q l).mp h).1 (unit 0) (unit 1)
    exact Bool.noConfusion (show true = false from e.mp rfl)
end BehaviorRank.Nonlinear
