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
    Meaning P s := c.checked

theorem exclusive {P : Prop} (yes : Certificate P .prove)
    (no : Certificate P .refute) : False := no.checked yes.checked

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
    (k : Check) : passed k = true := by
  apply List.all_eq_true.mp ok k
  cases k <;> decide

theorem failClosed (passed : Check → Bool) (k : Check)
    (missing : passed k = false) : eligible passed = false := by
  cases eq : eligible passed with
  | false => rfl
  | true => exact absurd (mandatory passed eq k) (by simp [missing])

theorem feasible : eligible (fun _ => true) = true := by decide

structure Accepted (P : Prop) (s : Side) (passed : Check → Bool) : Prop where
  evidence : Certificate P s
  audit : eligible passed = true

theorem acceptedSound {P : Prop} {s : Side} {passed : Check → Bool}
    (a : Accepted P s passed) : Meaning P s ∧ ∀ k, passed k = true :=
  ⟨sound a.evidence, mandatory passed a.audit⟩

-- No claim about an empirical score enters Accepted.
def advance (bad : Nat) (newFloor oldFloor newMean oldMean : Nat) : Bool :=
  decide (bad = 0 ∧ oldFloor ≤ newFloor ∧ oldMean < newMean)

theorem noRegression {b f g m n : Nat} (ok : advance b f g m n = true) :
    b = 0 ∧ g ≤ f ∧ n < m := of_decide_eq_true ok
end Gate
