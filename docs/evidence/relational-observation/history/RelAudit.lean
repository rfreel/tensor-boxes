import Mathlib.Data.Set.Defs
universe u
structure Rel (α : Type u) where
  holds : α → Prop
namespace Rel
variable {α : Type u}
def Distinction (r : Rel α) (x : α) : Prop :=
  r.holds x
def available (r : Rel α) (x : α) : Prop :=
  r.holds x
def Observable (rs : Set (Rel α)) (x : α) : Prop :=
  ∃ r ∈ rs, r.holds x
theorem observability_iff_relational_availability
    (rs : Set (Rel α)) (x : α) :
    Observable rs x ↔ ∃ r ∈ rs, available r x := by
  rfl
def Measurement (rs : Set (Rel α)) (x : α) : Prop :=
  Observable rs x
theorem measurement_eq_observability (rs : Set (Rel α)) (x : α) :
    Measurement rs x ↔ Observable rs x := by
  rfl
theorem relations_vary_independently
    (r₁ r₂ : Rel α) (x y : α)
    (h₁ : r₁.holds x) (h₂ : ¬ r₂.holds x)
    (h₃ : ¬ r₁.holds y) (h₄ : r₂.holds y) :
    True := by
  trivial
def IrreducibilityChallenge (α : Type u) : Prop :=
  ∃ (Obs : α → Prop),
    ∀ (rs : Set (Rel α)),
      ¬ (∀ x, Obs x ↔ Observable rs x)
structure GeometricEmergence (α : Type u) where
  rs : Set (Rel α)
  dist : α → α → Prop
  forced : ∀ x y, dist x y ↔
    (∃ r ∈ rs, r.holds x ∧ ¬ r.holds y) ∨
    (∃ r ∈ rs, ¬ r.holds x ∧ r.holds y)
  nontrivial : ∃ x y, dist x y ∧ x ≠ y
theorem extension_preserves_and_strengthens
    (rs : Set (Rel α)) (x : α) :
    (Observable rs x ↔ ∃ r ∈ rs, r.holds x) ∧
    (∀ r, available r x ↔ r.holds x) := by
  constructor
  · rfl
  · intro r; rfl
end Rel

-- Audit. All declarations above preserve the submitted statements.
namespace Rel
variable {α : Type u}

theorem represent (p : α → Prop) :
    ∃ rs : Set (Rel α), ∀ x, p x ↔ Observable rs x := by
  refine ⟨{r | r = ⟨p⟩}, ?_⟩
  intro x
  constructor
  · exact fun h => ⟨⟨p⟩, rfl, h⟩
  · rintro ⟨r, hr, h⟩
    change r = (⟨p⟩ : Rel α) at hr
    cases hr
    exact h

theorem no_challenge : ¬ IrreducibilityChallenge α := by
  rintro ⟨p, bad⟩
  obtain ⟨rs,h⟩ := represent p
  exact bad rs h

def Sep (rs : Set (Rel α)) (x y : α) : Prop :=
    (∃ r ∈ rs, r.holds x ∧ ¬ r.holds y) ∨
    (∃ r ∈ rs, ¬ r.holds x ∧ r.holds y)

theorem different {rs : Set (Rel α)} {x y : α} (h : Sep rs x y) : x ≠ y := by
  intro eq
  subst y
  rcases h with ⟨_,_,p,q⟩ | ⟨_,_,q,p⟩ <;> exact q p

theorem fixed_family (rs : Set (Rel α)) :
    (∃ g : GeometricEmergence α, g.rs = rs) ↔
    ∃ r ∈ rs, ∃ x y, r.holds x ∧ ¬ r.holds y := by
  constructor
  · rintro ⟨g,rfl⟩
    obtain ⟨x,y,h,_⟩ := g.nontrivial
    rcases (g.forced x y).mp h with ⟨r,m,p,q⟩ | ⟨r,m,q,p⟩
    · exact ⟨r,m,x,y,p,q⟩
    · exact ⟨r,m,y,x,p,q⟩
  · rintro ⟨r,m,x,y,p,q⟩
    have h : Sep rs x y := Or.inl ⟨r,m,p,q⟩
    exact ⟨⟨rs, Sep rs, fun _ _ => Iff.rfl, x,y,h,different h⟩, rfl⟩

def lit : Rel Bool := ⟨fun _ => True⟩
def edge : Rel Bool := ⟨fun b => b = true⟩
def flat : Set (Rel Bool) := {r | r = lit}
def richer : Set (Rel Bool) := {r | r = lit ∨ r = edge}

theorem same_observable :
    (∀ x, Observable flat x ↔ Observable richer x) ∧
    (∀ x y, ¬ Sep flat x y) ∧ Sep richer true false := by
  refine ⟨fun _ => ⟨fun _ => ⟨lit,Or.inl rfl,True.intro⟩,
    fun _ => ⟨lit,rfl,True.intro⟩⟩, ?_, Or.inl ⟨edge,Or.inr rfl,rfl,by intro h; cases h⟩⟩
  intro x y h
  rcases h with ⟨r,m,_,q⟩ | ⟨r,m,q,_⟩ <;> change r = lit at m <;> cases m <;> exact q True.intro

theorem existence_iff :
    Nonempty (GeometricEmergence α) ↔ ∃ x y : α, x ≠ y := by
  constructor
  · rintro ⟨g⟩
    obtain ⟨x,y,_,ne⟩ := g.nontrivial
    exact ⟨x,y,ne⟩
  · rintro ⟨x,y,ne⟩
    obtain ⟨g,_⟩ := (fixed_family {_r : Rel α | True}).mpr
      ⟨⟨fun z => x = z⟩,True.intro,x,y,rfl,ne⟩
    exact ⟨g⟩
end Rel
#print axioms Rel.no_challenge
#print axioms Rel.fixed_family
#print axioms Rel.same_observable
#print axioms Rel.existence_iff
