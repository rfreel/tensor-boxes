
universe u v
structure System (α : Type u) (β : Type v) where
  Distinction : α → Prop
  Relation : β → Prop
  available : β → α → Prop

namespace System
variable {α : Type u} {β : Type v}

def Observable (s : System α β) (d : α) : Prop :=
  s.Distinction d ∧ ∃ r, s.Relation r ∧ s.available r d

def Measurement (s : System α β) (d : α) : Prop :=
  Observable s d

theorem observability_iff_available (s : System α β) (d : α) :
    s.Observable d ↔
      (s.Distinction d ∧ ∃ r, s.Relation r ∧ s.available r d) := by
  rfl

theorem nothing_beyond
    (s : System α β) (d : α)
    (extra : α → Prop) :
    (s.Observable d → extra d) →
    (∀ d', s.Observable d' → extra d') →
    True := by
  intro _ _
  trivial

theorem minimality (s : System α β) :
    (∀ d, s.Observable d ↔
      (s.Distinction d ∧ ∃ r, s.Relation r ∧ s.available r d)) := by
  intro d
  rfl

def CounterexampleClaim (s : System α β) : Prop :=
  ∃ d, s.Observable d ∧
    ¬ (s.Distinction d ∧ ∃ r, s.Relation r ∧ s.available r d)

theorem no_counterexample (s : System α β) :
    ¬ CounterexampleClaim s := by
  intro ⟨d, hobs, hneg⟩
  exact hneg (observability_iff_available s d |>.mp hobs)

end System

-- Audit additions. The submitted declarations above require only Lean core.
namespace System
variable {α : Type u} {β : Type v}

-- Exactly when does an extra requirement leave observability unchanged?
theorem extra_is_redundant_iff (s : System α β) (extra : α → Prop) :
    (∀ d, s.Observable d ↔ (s.Observable d ∧ extra d)) ↔
    (∀ d, s.Observable d → extra d) := by
  constructor
  · intro h d hd
    exact ((h d).mp hd).2
  · intro h d
    exact ⟨fun hd => ⟨hd, h d hd⟩, fun h' => h'.1⟩

-- One distinction and one relation. Only availability varies.
def probe (p : Prop) : System Unit Unit :=
  ⟨fun _ => True, fun _ => True, fun _ _ => p⟩

theorem availability_independent :
    (probe True).Distinction = (probe False).Distinction ∧
    (probe True).Relation = (probe False).Relation ∧
    (probe True).Observable () ∧ ¬ (probe False).Observable () := by
  refine ⟨rfl, rfl, ⟨trivial, (), trivial, trivial⟩, ?_⟩
  intro ⟨_, _, _, h⟩
  exact h

-- A possible two-field presentation: a relation carries its own availability.
-- This repackages the information. It does not derive it.
def carried (s : System α β) (r : β) (d : α) : Prop :=
  s.Relation r ∧ s.available r d

theorem carried_iff (s : System α β) (d : α) :
    s.Observable d ↔ (s.Distinction d ∧ ∃ r, s.carried r d) := by
  rfl
end System

#print axioms System.observability_iff_available
#print axioms System.nothing_beyond
#print axioms System.minimality
#print axioms System.no_counterexample
#print axioms System.extra_is_redundant_iff
#print axioms System.availability_independent
#print axioms System.carried_iff
