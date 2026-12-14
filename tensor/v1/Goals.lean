import Bundle
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace Objectives

-- Targets are types. Defining one does not supply its proof.
def NonOverlap (b m : Nat) (hb : 1 < b) : Prop :=
  ∀ n p : Nat, 0 < p → ∃ i : Nat, i ≤ p ∧
    Lift.digits b hb (n+i) % m ≠ Lift.digits b hb (n+i+p) % m

def A : Prop := ∀ b m : Nat, ∀ hb : 1 < b, 1 < m →
  (NonOverlap b m hb ↔ b ≤ m)

-- Semantic interface for B. Instantiate only with an independently frozen
-- affine machine. A complexity proof is a separate obligation.
def B {X Q U Y : Type} (encode : X → Q) (observe : X → List U → Y)
    (readout : Q → List U → Y) : Prop :=
  (∀ x w, readout (encode x) w = observe x w) ∧
  (∀ q, ∃ x, encode x = q) ∧
  (∀ x y, encode x = encode y ↔ ∀ w, observe x w = observe y w)

-- A reusable lower bound. An exact alternative cannot merge distinct codes.
theorem separates {X Q U Y R : Type} {enc : X → Q} {obs : X → List U → Y}
    {run : Q → List U → Y} (h : B enc obs run)
    (alt : X → R) (view : R → List U → Y)
    (exactAlt : ∀ x w, view (alt x) w = obs x w)
    (x y : X) (he : alt x = alt y) : enc x = enc y := by
  apply (h.2.2 x y).mpr
  intro w
  rw [← exactAlt x w, ← exactAlt y w, he]

-- C is relative to a fixed syntax, semantics and bounded search.
def C {Task Witness : Type} (valid : Task → Witness → Prop)
    (claim : Task → Prop) (search : Task → Nat → Option Witness) : Prop :=
  (∀ t fuel w, search t fuel = some w → valid t w ∧ claim t) ∧
  (∀ t, (∃ w, valid t w) → ∃ fuel w, search t fuel = some w)

def composite (n : Nat) : Prop := ∃ a b : Nat, 1 < a ∧ 1 < b ∧ n = a*b
def covered (k : Nat) : Prop :=
  ∀ n : Nat, 1 ≤ n → composite ((k*104^n+1) / Nat.gcd (k+1) 103)
def D : Prop := covered 4 ∧ ∀ k : Nat, 1 ≤ k → k < 4 → ¬ covered k

-- E uses Gate.acceptedSound. Parameterized interfaces B and C are not
-- permission for the solver to choose its own model or empty grammar.
#print axioms separates
end Objectives
