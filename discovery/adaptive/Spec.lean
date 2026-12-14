import Syntax
namespace Learn
inductive E where
 | unit
 | tick (t : E)
 | mul (l r : E)
def weight : E → Nat
 | .unit => 0
 | .tick t => weight t + 1
 | .mul l r => weight l + weight r
def tensor (b : Nat) : E → Nat
 | .unit => 1
 | .tick t => tensor b t * b
 | .mul l r => tensor b l * tensor b r

def prime (m : Nat) := 2 ≤ m ∧ ∀ p : Nat, p ∣ m → p = 1 ∨ p = m
def term (b k n : Nat) := (k*b^n+1) / Nat.gcd (k+1) (b-1)
def bad (b k : Nat) := ∀ n : Nat, 1 ≤ n → ¬ prime (term b k n)
def leastK (b k : Nat) := 0 < k ∧ bad b k ∧ ∀ j, 0 < j → j < k → ¬ bad b j

-- A channel learns a positive character degree and its forbidden phases.
structure Ch where
 p : Nat
 d : Nat
 deriving Repr
def fits (b : Nat) (c : Ch) :=
  1 < c.p ∧ 0 < c.d ∧ b^c.d % c.p = 1 ∧
    ∀ i ∈ List.range c.d, i ≠ 0 → b^i % c.p ≠ 1
def hit (b k r : Nat) (c : Ch) : Bool :=
  decide (1 < c.p ∧ c.p < k*b+1 ∧ (k*b^r+1)%c.p = 0)
def safe (b k L : Nat) (cs : List Ch) (r : Nat) : Bool :=
 cs.any fun c => decide (c.d ∣ L) && hit b k r c
def OK (b k L : Nat) (cs : List Ch) : Prop :=
  0 < L ∧ 1 < b ∧ Nat.gcd (k+1) (b-1) = 1 ∧
  ∀ c ∈ cs, fits b c
instance (b : Nat) (c : Ch) : Decidable (fits b c) := by unfold fits; infer_instance
instance (b k L : Nat) (cs : List Ch) : Decidable (OK b k L cs) := by unfold OK; infer_instance
end Learn
namespace Learn
def checkPrime (m : Nat) := decide (2 ≤ m) &&
  (List.range m).all (fun j => decide (j ≤ 1 ∨ ¬j ∣ m))
end Learn
