set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace Gate

inductive Side where
  | prove
  | refute
  deriving DecidableEq

def Meaning (P : Prop) : Side → Prop
  | .prove => P
  | .refute => ¬ P

-- A certificate contains evidence indexed by both the proposition and polarity.
structure Certificate (P : Prop) (s : Side) : Prop where
  checked : Meaning P s

theorem sound {P : Prop} {s : Side} (c : Certificate P s) :
    Meaning P s := by sorry

theorem exclusive {P : Prop} (yes : Certificate P .prove)
    (no : Certificate P .refute) : False := by sorry

inductive Check where
  | frozen | isolated | comparator1 | comparator2
  | leanDefault | paranoid | lean4lean | nanoda | conLeche | conRon
  | trueKilled | axiomKilled | axiomAudit | independent | custody
  deriving DecidableEq

def required := [Check.frozen, .isolated, .comparator1, .comparator2,
  .leanDefault, .paranoid, .lean4lean, .nanoda, .conLeche, .conRon,
  .trueKilled, .axiomKilled, .axiomAudit, .independent, .custody]

def eligible (passed : Check → Bool) : Bool := required.all passed

theorem mandatory (passed : Check → Bool) (ok : eligible passed = true)
    (k : Check) : passed k = true := by sorry

theorem failClosed (passed : Check → Bool) (k : Check)
    (missing : passed k = false) : eligible passed = false := by sorry

theorem feasible : eligible (fun _ => true) = true := by sorry

structure Accepted (P : Prop) (s : Side) (passed : Check → Bool) : Prop where
  evidence : Certificate P s
  audit : eligible passed = true

theorem acceptedSound {P : Prop} {s : Side} {passed : Check → Bool}
    (a : Accepted P s passed) : Meaning P s ∧ ∀ k, passed k = true := by sorry

-- No claim about an empirical score enters Accepted.
def advance (bad : Nat) (newFloor oldFloor newMean oldMean : Nat) : Bool :=
  decide (bad = 0 ∧ oldFloor ≤ newFloor ∧ oldMean < newMean)

theorem noRegression {b f g m n : Nat} (ok : advance b f g m n = true) :
    b = 0 ∧ g ≤ f ∧ n < m := by sorry
end Gate

namespace Lift
variable {A : Type}
def times (g : A → A) (x : A) : Nat → A
  | 0 => x
  | k+1 => g (times g x k)
def digits (b : Nat) (h : 1<b) (n : Nat) : Nat :=
  if n=0 then 0 else digits b h (n/b)+n%b
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) h

end Lift
namespace Positive
-- A switch toggles at time zero and every m ticks afterwards.
namespace Runs
def pulse (m : Nat) : Nat → Bool
  | 0 => false
  | n+1 => if n % m = 0 then !(pulse m n) else pulse m n

end Runs
open Runs
theorem cert : Gate.Certificate (∀ m : Nat, 3 ≤ m → ∀ n : Nat,
    pulse m (n+m) = !(pulse m n)) .prove := by sorry
end Positive
namespace Negative
-- A deliberately false regression challenge. The switch fails at large widths.
namespace Runs
def pulse (m : Nat) : Nat → Bool
  | 0 => false
  | n+1 => if m < 8 ∧ n % m = 0 then !(pulse m n) else pulse m n

end Runs
open Runs
theorem cert : Gate.Certificate (∀ m : Nat, 3 ≤ m → ∀ n : Nat,
    pulse m (n+m) = !(pulse m n)) .refute := by sorry
end Negative
theorem cert101 : Gate.Certificate (∀ n p : Nat, 0 < p → ∃ i : Nat, i ≤ p ∧ Lift.digits 2 (by decide) (n+i) % 3 ≠ Lift.digits 2 (by decide) (n+i+p) % 3) .prove := by sorry
theorem cert103 : Gate.Certificate (∀ n p : Nat, 0 < p → ∃ i : Nat, i ≤ p ∧ Lift.digits 2 (by decide) (n+i) % 5 ≠ Lift.digits 2 (by decide) (n+i+p) % 5) .prove := by sorry
theorem cert106 : Gate.Certificate (∀ n p : Nat, 0 < p → ∃ i : Nat, i ≤ p ∧ Lift.digits 3 (by decide) (n+i) % 4 ≠ Lift.digits 3 (by decide) (n+i+p) % 4) .prove := by sorry
theorem cert107 : Gate.Certificate (∀ n p : Nat, 0 < p → ∃ i : Nat, i ≤ p ∧ Lift.digits 3 (by decide) (n+i) % 5 ≠ Lift.digits 3 (by decide) (n+i+p) % 5) .prove := by sorry
theorem cert111 : Gate.Certificate (∀ n p : Nat, 0 < p → ∃ i : Nat, i ≤ p ∧ Lift.digits 4 (by decide) (n+i) % 5 ≠ Lift.digits 4 (by decide) (n+i+p) % 5) .prove := by sorry
