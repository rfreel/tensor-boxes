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

def Measurement (rs : Set (Rel α)) (x : α) := Observable rs x
def neg (r : Rel α) : Rel α := ⟨fun x => ¬ r.holds x⟩
def ClosedNeg (rs : Set (Rel α)) := ∀ r ∈ rs, neg r ∈ rs
def LEM (rs : Set (Rel α)) := ∀ r ∈ rs, ∀ x, r.holds x ∨ ¬ r.holds x
def Yoneda (rs : Set (Rel α)) :=
  ∀ x y, (∀ r ∈ rs, r.holds x ↔ r.holds y) → x = y
def Foundation (r : Rel (α × α)) :=
  ∀ s : Set α, (∃ x, x ∈ s) → ∃ x ∈ s, ∀ y ∈ s, ¬ r.holds (y,x)
def full (α : Type u) : Set (Rel α) := {_r | True}
theorem full_closed : ClosedNeg (full α) := fun _ _ => True.intro
theorem logic_equivalence :
    (∀ rs : Set (Rel Unit), ClosedNeg rs → LEM rs) ↔
    (∀ p : Prop, p ∨ ¬ p) := by
  constructor
  · exact fun h p => h (full Unit) full_closed ⟨fun _ => p⟩ True.intro ()
  · exact fun h _ _ r _ x => h (r.holds x)

-- A single selector versus selection depending on a relation
def inhabitedFamily (rs : Set (Rel α)) := ∀ r ∈ rs, ∃ x, r.holds x
def AC (rs : Set (Rel α)) :=
  inhabitedFamily rs →
    ∃ s : Rel α, ∀ r ∈ rs, ∃ x, (s.holds x ∧ r.holds x) ∧
      ∀ y, (s.holds y ∧ r.holds y) → y = x
def indexed (rs : Set (Rel α)) :=
  inhabitedFamily rs → ∃ f : {r // r ∈ rs} → α, ∀ r : {r // r ∈ rs}, r.val.holds (f r)
theorem indexed_choice (rs : Set (Rel α)) : indexed rs := by
  intro h
  exact ⟨fun r => Classical.choose (h r.val r.property),
    fun r => Classical.choose_spec (h r.val r.property)⟩
def single (x : α) : Rel α := ⟨fun y => y = x⟩
def allPoints (α : Type u) : Rel α := ⟨fun _ => True⟩
def three : Set (Rel Bool) :=
  {r | r = single false ∨ r = single true ∨ r = allPoints Bool}
theorem no_shared_selector : ¬ AC three := by
  intro h
  have hi : inhabitedFamily three := by
    intro r m
    change r = single false ∨ r = single true ∨ r = allPoints Bool at m
    rcases m with h1|h2|h3
    · exact h1.symm ▸ (show ∃ x, (single false).holds x from ⟨false,rfl⟩)
    · exact h2.symm ▸ (show ∃ x, (single true).holds x from ⟨true,rfl⟩)
    · exact h3.symm ▸ (show ∃ x, (allPoints Bool).holds x from ⟨true,True.intro⟩)
  obtain ⟨s,H⟩ := h hi
  obtain ⟨a,⟨ha,ea⟩,_⟩ := H (single false) (Or.inl rfl)
  obtain ⟨b,⟨hb,eb⟩,_⟩ := H (single true) (Or.inr (Or.inl rfl))
  obtain ⟨c,_,uniq⟩ := H (allPoints Bool) (Or.inr (Or.inr rfl))
  have eq : false = true := Eq.trans (Eq.symm (show a = false from ea))
    ((uniq a ⟨ha,True.intro⟩).trans ((uniq b ⟨hb,True.intro⟩).symm.trans eb))
  cases eq

-- A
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
-- B: closure under arbitrary unions, intersections and complements
def joinR (f : Set (Rel α)) : Rel α := ⟨Observable f⟩
def meetR (f : Set (Rel α)) : Rel α := ⟨fun x => ∀ r ∈ f, r.holds x⟩
def Closed (rs : Set (Rel α)) := ClosedNeg rs ∧
  ∀ f : Set (Rel α), (∀ r ∈ f, r ∈ rs) → joinR f ∈ rs ∧ meetR f ∈ rs
def uniform (α : Type u) : Set (Rel α) :=
  {r | ∀ x y, r.holds x ↔ r.holds y}
theorem uniform_closed : Closed (uniform α) := by
  constructor
  · intro r m x y
    exact not_congr (m x y)
  · intro f h
    constructor
    · intro x y
      constructor
      · rintro ⟨r,m,p⟩
        exact ⟨r,m,(h r m x y).mp p⟩
      · rintro ⟨r,m,p⟩
        exact ⟨r,m,(h r m y x).mp p⟩
    · intro x y
      exact ⟨fun a r m => (h r m x y).mp (a r m),
        fun a r m => (h r m y x).mp (a r m)⟩
theorem complete_closed : Closed (full α) :=
  ⟨full_closed, fun _ _ => ⟨True.intro,True.intro⟩⟩
-- C
def Identifiable (rs : Set (Rel α)) (x : α) :=
  Observable rs x ∧ ∀ y, (∀ r ∈ rs, r.holds x ↔ r.holds y) → x = y
theorem gap (x : Bool) :
    Observable (uniform Bool) x ∧ ¬ Identifiable (uniform Bool) x ∧
    Identifiable (full Bool) x := by
  refine ⟨⟨allPoints Bool, fun _ _ => Iff.rfl, True.intro⟩, ?_, ?_⟩
  · intro h
    have bad := h.2 (!x) (fun _ m => m x (!x))
    cases x <;> cases bad
  · exact ⟨⟨single x, True.intro,rfl⟩,
      fun _ h => Eq.symm ((h (single x) True.intro).mp rfl)⟩
end Rel
#print axioms Rel.logic_equivalence
#print axioms Rel.indexed_choice
#print axioms Rel.no_shared_selector
#print axioms Rel.uniform_closed
#print axioms Rel.gap

namespace Rel
variable {α : Type u}
def subrelations (r : Rel α) : Rel (Rel α) :=
  ⟨fun s => ∀ x, s.holds x → r.holds x⟩
theorem collapse (rs : Set (Rel α)) (hc : ClosedNeg rs)
    (hl : LEM rs) (hne : ∃ r, r ∈ rs) (x : α) : Observable rs x := by
  obtain ⟨r,m⟩ := hne
  exact (hl r m x).elim (fun h => ⟨r,m,h⟩) (fun h => ⟨neg r,hc r m,h⟩)
theorem foundation_not_automatic : ¬ Foundation (allPoints (Unit × Unit)) := by
  intro h
  obtain ⟨x,m,p⟩ := h {_z | True} ⟨(),True.intro⟩
  exact p x m True.intro
theorem full_yoneda : Yoneda (full α) :=
  fun x _ h => Eq.symm ((h (single x) True.intro).mp rfl)
theorem classical_all (rs : Set (Rel α)) : LEM rs :=
  fun r _ x => Classical.em (r.holds x)
end Rel
#print axioms Rel.collapse
#print axioms Rel.classical_all
#print axioms Rel.represent
#print axioms Rel.foundation_not_automatic

namespace Rel
variable {α : Type u} (rs : Set (Rel α))
def Below (x y : α) := ∀ r ∈ rs, r.holds x → r.holds y
def Same (x y : α) := ∀ r ∈ rs, r.holds x ↔ r.holds y
theorem below_refl (x : α) : Below rs x x := fun _ _ a => a
theorem below_trans {x y z : α} (h : Below rs x y) (k : Below rs y z) :
    Below rs x z := fun r m a => k r m (h r m a)
theorem same_equiv : Equivalence (Same rs) :=
  ⟨fun _ _ _ => Iff.rfl, fun h r m => (h r m).symm,
   fun h k r m => (h r m).trans (k r m)⟩
theorem antisym_iff :
    (∀ x y, Below rs x y → Below rs y x → x = y) ↔ Yoneda rs :=
  ⟨fun h x y e => h x y (fun r m => (e r m).mp) (fun r m => (e r m).mpr),
   fun h x y a b => h x y (fun r m => ⟨a r m,b r m⟩)⟩
theorem neg_closure_collapses (c : ClosedNeg rs) (l : LEM rs) (x y : α) :
    Below rs x y ↔ Same rs x y := by
  refine ⟨fun h r m => ⟨h r m, ?_⟩,fun h r m => (h r m).mp⟩
  intro hy
  exact (l r m x).elim id (fun hn => False.elim (h (neg r) (c r m) hn hy))
theorem empty_no (x : α) : ¬ Observable {_r | False} x := by
  rintro ⟨_,h,_⟩
  exact h
theorem inclusion_reverses (ts : Set (Rel α)) (h : ∀ r ∈ rs, r ∈ ts)
    (x y : α) (k : Below ts x y) : Below rs x y := fun r m => k r (h r m)
end Rel
#print axioms Rel.same_equiv
#print axioms Rel.antisym_iff
#print axioms Rel.neg_closure_collapses
#print axioms Rel.inclusion_reverses
