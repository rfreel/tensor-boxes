import Syntax
namespace Box
variable {S : Type}

theorem sound (m : Law S) (p : Int → S → Prop) (c : Closed m p) : Holds m p := by
  intro k t
  induction t with
  | leaf a b d => exact c.base k a b d
  | act tag u v t ih => exact c.step k _ tag u v ih
  | fork x y ix iy => exact c.fuse _ _ _ ix iy

theorem arbitraryTime (m : Law S) (p : Int → S → Prop) (c : Closed m p)
    (k : Int) (t : Term) (input : Nat → Bool × Int × Int) (n : Nat) :
    p k (repeatStep m k (eval m k t) input n) := by
  induction n with
  | zero => exact sound _ _ c k t
  | succ n ih => exact c.step k _ _ _ _ ih

theorem least (m : Law S) (p : Int → S → Prop) :
    Holds m p ↔ ∃ q, Closed m q ∧ ∀ k x, q k x → p k x := by
  constructor
  · intro h
    refine ⟨realized m,⟨?_,?_,?_⟩,?_⟩
    · exact fun _ a b c => ⟨.leaf a b c,rfl⟩
    · rintro k x tag u v ⟨t,rfl⟩
      exact ⟨.act tag u v t,rfl⟩
    · rintro k x y ⟨a,rfl⟩ ⟨b,rfl⟩
      exact ⟨.fork a b,rfl⟩
    · rintro k x ⟨a,rfl⟩
      exact h _ _
  · rintro ⟨q,c,imp⟩ k t
    exact imp _ _ (sound m q c k t)

theorem maximal {V : Type} (step : (V → Prop) → V → Prop) (start : V → Prop)
    (mono : ∀ a b : V → Prop, (∀ x, a x → b x) → ∀ x, step a x → step b x)
    (q : V → Prop) (init : ∀ x, q x → start x) (ind : ∀ x, q x → step q x)
    (n : Nat) : ∀ x, q x → refine step start n x := by
  induction n with
  | zero => exact init
  | succ n ih => exact fun x h => ⟨ih x h, mono _ _ ih _ (ind _ h)⟩
end Box
