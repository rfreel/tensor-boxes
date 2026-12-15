import Mathlib.Data.Set.Defs
/-!
# Relational geometry with stratified evaluation
Lean 4.36.0, Mathlib.Data.Set.Defs. Run with lake env lean RelationalGeometry.lean.

Claim                               | Construction or condition
Observable, Measurement             | Defined for all families. Empty gives no witness.
Profile equivalence, preorder       | Universal. Only evaluation and logic needed.
Antisymmetry on points              | Equivalent to separation (named Yoneda here).
Partial order on classes            | Universal using the quotient machinery.
Topology from tests                 | Least topology, preserves profile order.
Proper nonempty open                | Equivalent to a splitting test given local LEM.
LEM from complement closure         | Would already imply unrestricted LEM.
Choice                              | Indexed selector needed. SharedSelector can fail.
Foundation                          | Additional condition on a binary predicate.
Higher order tests                  | Allowed at the next level.
Unrestricted Russell comprehension  | Impossible by no_russell.

Limits: implication, quantification, types and predicates come from Lean.
Algebra, numeric metrics, probability, infinity and general category theory
are not claimed to follow from a bare family. No maximality claim.
-/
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
def SharedSelector (rs : Set (Rel α)) :=
  inhabitedFamily rs →
    ∃ s : Rel α, ∀ r ∈ rs, ∃ x, (s.holds x ∧ r.holds x) ∧
      ∀ y, (s.holds y ∧ r.holds y) → y = x
def AC (rs : Set (Rel α)) :=
  inhabitedFamily rs → ∃ f : {r // r ∈ rs} → α, ∀ r : {r // r ∈ rs}, r.val.holds (f r)
def single (x : α) : Rel α := ⟨fun y => y = x⟩
def allPoints (α : Type u) : Rel α := ⟨fun _ => True⟩
def three : Set (Rel Bool) :=
  {r | r = single false ∨ r = single true ∨ r = allPoints Bool}
theorem no_shared_selector : ¬ SharedSelector three := by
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
end Rel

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

namespace Rel
variable {α : Type u} (rs : Set (Rel α))

theorem availability (r : Rel α) (x : α) : available r x ↔ r.holds x := Iff.rfl
theorem observable_iff (x : α) : Observable rs x ↔ ∃ r ∈ rs, available r x := Iff.rfl
theorem measurement_iff (x : α) : Measurement rs x ↔ Observable rs x := Iff.rfl

-- A topology on predicates. These are the topology axioms written directly.
structure Top (U : Rel α → Prop) : Prop where
  whole : U (allPoints α)
  inter : ∀ a b, U a → U b → U ⟨fun x => a.holds x ∧ b.holds x⟩
  union : ∀ f : Set (Rel α), (∀ a ∈ f, U a) → U (joinR f)
  congr : ∀ a b, (∀ x, a.holds x ↔ b.holds x) → U a → U b

-- Intersect all topologies containing the given tests.
def OpenR (a : Rel α) : Prop :=
  ∀ U : Rel α → Prop, Top U → (∀ r ∈ rs, U r) → U a

theorem generator (r : Rel α) (m : r ∈ rs) : OpenR rs r :=
  fun _ _ h => h r m

theorem generated : Top (OpenR rs) where
  whole := fun _ t _ => t.whole
  inter a b ha hb := fun U t h => t.inter a b (ha U t h) (hb U t h)
  union f hf := fun U t h => t.union f (fun a m => hf a m U t h)
  congr a b e ha := fun U t h => t.congr a b e (ha U t h)

theorem least (U : Rel α → Prop) (t : Top U) (h : ∀ r ∈ rs, U r)
    (a : Rel α) (m : OpenR rs a) : U a := m U t h

def Up (a : Rel α) := ∀ x y, Below rs x y → a.holds x → a.holds y
theorem upper_top : Top (Up rs) where
  whole := fun _ _ _ _ => True.intro
  inter _ _ ha hb := fun x y h z => ⟨ha x y h z.1, hb x y h z.2⟩
  union _ hf := by
    rintro x y h ⟨a,m,p⟩
    exact ⟨a,m,hf a m x y h p⟩
  congr _ _ e ha := fun x y h z => (e y).mp (ha x y h ((e x).mpr z))

theorem upward (a : Rel α) (m : OpenR rs a) : Up rs a :=
  m _ (upper_top rs) (fun r mr _ _ h => h r mr)

-- Closing under topology preserves the full implication order.
def opens : Set (Rel α) := {a | OpenR rs a}
theorem order_preserved (x y : α) :
    Below (opens rs) x y ↔ Below rs x y :=
  ⟨fun h r m => h r (generator rs r m),
    fun h a m => upward rs a m x y h⟩

def splits (a : Rel α) := ∃ x y, a.holds x ∧ ¬ a.holds y
theorem nontrivial_iff (dec : LEM rs) :
    (∃ a, OpenR rs a ∧ splits a) ↔ ∃ a ∈ rs, splits a := by
  constructor
  · rintro ⟨a,ha,x,y,hx,hy⟩
    exact ha (fun b => b.holds x → b.holds y ∨ ∃ r ∈ rs, splits r)
      { whole := fun _ => Or.inl True.intro
        inter := by
          intro b c hb hc z
          exact (hb z.1).elim (fun p => (hc z.2).elim
            (fun q => Or.inl ⟨p,q⟩) Or.inr) Or.inr
        union := by
          rintro f hf ⟨r,m,p⟩
          exact (hf r m p).elim (fun q => Or.inl ⟨r,m,q⟩) Or.inr
        congr := fun _ _ e k p => (k ((e x).mpr p)).elim
          (fun q => Or.inl ((e y).mp q)) Or.inr }
      (fun r m p => by
        exact (dec r m y).elim Or.inl (fun n => Or.inr ⟨r,m,x,y,p,n⟩))
      hx |>.elim (fun p => (hy p).elim) id
  · rintro ⟨a,m,h⟩
    exact ⟨a,generator rs a m,h⟩
end Rel

namespace Rel
variable {α : Type u} (rs : Set (Rel α))

-- Without any decidability: no strict separation is created from a uniform family.
theorem preserves_agreement (x y : α) :
    Same (opens rs) x y ↔ Same rs x y := by
  constructor
  · exact fun h r m => h r (generator rs r m)
  · intro h r m
    exact ⟨upward rs r m x y (fun a k => (h a k).mp),
      upward rs r m y x (fun a k => (h a k).mpr)⟩

-- Compare profiles up to agreement. Equality of classes is the only quotient step.
def classes : Setoid α := ⟨Same rs, same_equiv rs⟩
abbrev Point := Quotient (classes rs)
def point (x : α) : Point rs := Quotient.mk (classes rs) x
def precedes (a b : Point rs) : Prop :=
  ∀ x y, point rs x = a → point rs y = b → Below rs x y
theorem on_points (x y : α) : precedes rs (point rs x) (point rs y) ↔ Below rs x y := by
  constructor
  · exact fun h => h x y rfl rfl
  · intro h u v eu ev r m p
    have a : Same rs u x := Quotient.exact eu
    have b : Same rs v y := Quotient.exact ev
    exact (b r m).mpr (h r m ((a r m).mp p))
theorem class_order :
    (∀ a, precedes rs a a) ∧
    (∀ a b c, precedes rs a b → precedes rs b c → precedes rs a c) ∧
    (∀ a b, precedes rs a b → precedes rs b a → a = b) := by
  refine ⟨?_,?_,?_⟩
  · intro a
    refine Quotient.inductionOn a (fun x => ?_)
    exact (on_points rs x x).mpr (below_refl rs x)
  · intro a b c h k x z ex ez
    obtain ⟨y,ey⟩ := Quotient.exists_rep b
    exact below_trans rs (h x y ex ey) (k y z ey ez)
  · intro a b h k
    obtain ⟨x,ex⟩ := Quotient.exists_rep a
    obtain ⟨y,ey⟩ := Quotient.exists_rep b
    have s : Same rs x y := fun r m =>
      ⟨h x y ex ey r m,k y x ey ex r m⟩
    exact ex.symm.trans ((Quotient.sound (s := classes rs) (a := x) (b := y) s).trans ey)

-- An ordinary indexed choice function can be supplied as data.
theorem choose_given (pick : {r // r ∈ rs} → α)
    (ok : ∀ r : {r // r ∈ rs}, r.val.holds (pick r)) : AC rs :=
  fun _ => ⟨pick,ok⟩
end Rel

-- Stratified language. The derived level n+1 consists of predicates on level n.
namespace Guard
def Level (α : Type u) : Nat → Type u
  | 0 => α
  | n+1 => Rel (Level α n)
variable {α : Type u} {n : Nat}
def eval (r : Level α (n+1)) (x : Level α n) : Prop :=
  Rel.holds (α := Level α n) r x
def reenter (p : Level α n → Prop) : Level α (n+1) :=
  (⟨p⟩ : Rel (Level α n))
theorem eval_reenter (p : Level α n → Prop) (x : Level α n) :
    eval (α := α) (n := n) (reenter (α := α) (n := n) p) x ↔ p x := Iff.rfl

-- Example: a relation about relations can test observability at a chosen point.
def testsAt (x : α) : Level α 2 :=
  reenter (α := α) (n := 1) (fun r => eval (α := α) (n := 0) r x)
theorem reflected (x : α) (r : Rel α) :
    eval (α := α) (n := 1) (testsAt x) r ↔ r.holds x := Iff.rfl
theorem strict (k : Nat) : k+1 ≠ k := Nat.succ_ne_self k

-- Even with a user-supplied same-level membership relation, the Russell predicate
-- cannot be represented as a row of that very relation.
theorem no_russell (mem : α → α → Prop) :
    ¬ ∃ r, ∀ x, mem x r ↔ ¬ mem x x := by
  rintro ⟨r,h⟩
  have nmem : ¬ mem r r := fun p => (h r).mp p p
  exact nmem ((h r).mpr nmem)
end Guard
#print axioms Guard.no_russell
#print axioms Guard.reflected
#print axioms Rel.generated
#print axioms Rel.order_preserved
#print axioms Rel.nontrivial_iff
#print axioms Rel.class_order

namespace Rel
variable {α : Type u}
-- A perspective is a family of tests. This is a derived three-place relation.
def Seen (rs : Set (Rel α)) (r : Rel α) (x : α) := r ∈ rs ∧ r.holds x
theorem seen_iff (rs : Set (Rel α)) (x : α) :
    Observable rs x ↔ ∃ r, Seen rs r x := Iff.rfl
theorem perspective_matters :
    Seen (full Bool) (single true) true ∧
    ¬ Seen (uniform Bool) (single true) true ∧
    Observable (uniform Bool) true := by
  refine ⟨⟨True.intro,rfl⟩,?_,(gap true).1⟩
  intro h
  have e : false = true := (h.1 true false).mp h.2
  cases e

-- Predicate on predicates encodes precisely the family membership test.
def asTest (rs : Set (Rel α)) : Rel (Rel α) := ⟨fun r => r ∈ rs⟩
theorem two_evaluations (rs : Set (Rel α)) (r : Rel α) (x : α) :
    Seen rs r x ↔ (asTest rs).holds r ∧ r.holds x := Iff.rfl
end Rel
#print axioms Rel.perspective_matters
#print axioms Rel.two_evaluations

-- Regression check: self-application must fail, ordinary evaluation must work.
example {α : Type u} (r : Guard.Level α 1) (x : Guard.Level α 0) : Prop := by
  fail_if_success exact Guard.eval (α := α) (n := 0) r r
  exact Guard.eval (α := α) (n := 0) r x

namespace Audit
variable {α : Type u}
def pack (rs : Set (Rel α)) : Rel (Rel α × α) :=
  ⟨fun z => Rel.Seen rs z.1 z.2⟩
theorem packed (rs : Set (Rel α)) (r : Rel α) (x : α) :
    (pack rs).holds (r,x) ↔ Rel.Seen rs r x := Iff.rfl
-- Packing the entire input is lossless. Packing only the positive answers
-- can erase the membership of a test that is always false.
def never (α : Type u) : Rel α := ⟨fun _ => False⟩
def noneR (α : Type u) : Set (Rel α) := {_r | False}
def oneR (α : Type u) : Set (Rel α) := {r | r = never α}
theorem missing_test :
    never α ∈ oneR α ∧ never α ∉ noneR α ∧
    ∀ z, (pack (oneR α)).holds z ↔ (pack (noneR α)).holds z := by
  refine ⟨rfl,fun h => h,?_⟩
  rintro ⟨r,x⟩
  constructor
  · rintro ⟨m,p⟩
    change r = never α at m
    cases m
    exact False.elim p
  · exact fun h => False.elim h.1

-- Encoding a relation via a point permits positive self-membership.
def decode (b : Bool) : Rel Bool := Rel.single b
theorem coded_self (b : Bool) : (decode b).holds b := rfl
-- A decoder always misses its own negative diagonal, even constructively.
theorem missed (f : α → Rel α) :
    ∃ p : Rel α, ∀ a, ¬ (∀ x, (f a).holds x ↔ p.holds x) := by
  refine ⟨⟨fun x => ¬ (f x).holds x⟩,?_⟩
  intro a h
  have nh : ¬ (f a).holds a := fun t => (h a).mp t t
  exact nh ((h a).mpr nh)
end Audit
#print axioms Audit.missing_test
#print axioms Audit.missed
#print axioms Audit.coded_self

namespace Audit
variable {α : Type u}
-- Retain availability separately from a positive result.
def record (rs : Set (Rel α)) : Rel (Rel α × Option α) :=
  ⟨fun z => match z.2 with
    | none => z.1 ∈ rs
    | some x => Rel.Seen rs z.1 x⟩
theorem recover (rs : Set (Rel α)) (r : Rel α) :
    ((record rs).holds (r,none) ↔ r ∈ rs) ∧
    ∀ x, (record rs).holds (r,some x) ↔ Rel.Seen rs r x :=
  ⟨Iff.rfl,fun _ => Iff.rfl⟩
end Audit
#print axioms Audit.recover

/- Re-entry: distinguish access to a test from access to its verdict.
   The extra datum is a relation, not an extra truth value.
   Completed means a conclusive, correct evaluation in this perspective.
   An attempt that fails to return a verdict does not count. -/
namespace Status
variable {α : Type u} (rs : Set (Rel α)) (done : Rel (Rel α × α)) (r : Rel α) (x : α)
def Unavailable := r ∉ rs
def Pending := r ∈ rs ∧ ¬ done.holds (r,x)
def Negative := r ∈ rs ∧ done.holds (r,x) ∧ ¬ r.holds x
def Positive := r ∈ rs ∧ done.holds (r,x) ∧ r.holds x

-- Old data fixes semantic falsity whenever access is given.
theorem old_false_iff :
    (r ∈ rs ∧ ¬ r.holds x) ↔
    ((Audit.record rs).holds (r,none) ∧ ¬ (Audit.record rs).holds (r,some x)) :=
  ⟨fun h => ⟨h.1, fun k => h.2 k.2⟩, fun h => ⟨h.1, fun p => h.2 ⟨h.1,p⟩⟩⟩

-- A single relational record can also carry access and completion.
-- none asks whether this test is available; some x asks for a completed verdict.
def logR : Rel (Rel α × Option α) :=
  ⟨fun z => match z.2 with
    | none => z.1 ∈ rs
    | some y => z.1 ∈ rs ∧ done.holds (z.1,y)⟩
theorem recover :
    (Unavailable rs r ↔ ¬ (logR rs done).holds (r,none)) ∧
    (Pending rs done r x ↔ (logR rs done).holds (r,none) ∧
      ¬ (logR rs done).holds (r,some x)) ∧
    (Negative rs done r x ↔ (logR rs done).holds (r,some x) ∧ ¬ r.holds x) ∧
    (Positive rs done r x ↔ (logR rs done).holds (r,some x) ∧ r.holds x) := by
  exact ⟨Iff.rfl, ⟨fun h => ⟨h.1,fun k => h.2 k.2⟩,
    fun h => ⟨h.1,fun p => h.2 ⟨h.1,p⟩⟩⟩,
    ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩,fun h => ⟨h.1.1,h.1.2,h.2⟩⟩,
    ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩,fun h => ⟨h.1.1,h.1.2,h.2⟩⟩⟩

theorem exclusive :
    (Unavailable rs r → ¬ Pending rs done r x) ∧
    (Unavailable rs r → ¬ Negative rs done r x) ∧
    (Unavailable rs r → ¬ Positive rs done r x) ∧
    (Pending rs done r x → ¬ Negative rs done r x) ∧
    (Pending rs done r x → ¬ Positive rs done r x) ∧
    (Negative rs done r x → ¬ Positive rs done r x) :=
  ⟨fun a b => a b.1,fun a b => a b.1,fun a b => a b.1,
    fun a b => a.2 b.2.1,fun a b => a.2 b.2.1,fun a b => a.2.2 b.2.2⟩

theorem exhaustive (access : r ∈ rs ∨ r ∉ rs)
    (finish : r ∈ rs → done.holds (r,x) ∨ ¬ done.holds (r,x))
    (verdict : r ∈ rs → done.holds (r,x) → r.holds x ∨ ¬ r.holds x) :
    Unavailable rs r ∨ Pending rs done r x ∨ Negative rs done r x ∨ Positive rs done r x := by
  rcases access with a|a
  · rcases finish a with b|b
    · rcases verdict a b with c|c
      · exact .inr (.inr (.inr ⟨a,b,c⟩))
      · exact .inr (.inr (.inl ⟨a,b,c⟩))
    · exact .inr (.inl ⟨a,b⟩)
  · exact .inl a

-- Same family, same point, same test, same old record. Two possible histories.
theorem witness :
    Unavailable (Audit.noneR Unit) (Audit.never Unit) ∧
    Pending (Rel.full Unit) (Audit.never _) (Audit.never Unit) () ∧
    Negative (Rel.full Unit) (Rel.allPoints _) (Audit.never Unit) () ∧
    Positive (Rel.full Unit) (Rel.allPoints _) (Rel.allPoints Unit) () :=
  ⟨fun h => h, ⟨True.intro,fun h => h⟩, ⟨True.intro,True.intro,fun h => h⟩,
    ⟨True.intro,True.intro,True.intro⟩⟩

theorem no_old_decoder :
    ¬ ∃ f : Rel (Rel Unit × Option Unit) → Rel Unit → Unit → Prop,
      ∀ (p : Set (Rel Unit)) (d : Rel (Rel Unit × Unit)) (t : Rel Unit) (y : Unit),
        f (Audit.record p) t y ↔ Pending p d t y := by
  rintro ⟨f,h⟩
  have a := (h _ _ _ _).mpr witness.2.1
  have b := (h (Rel.full Unit) (Rel.allPoints _) (Audit.never Unit) ()).mp a
  exact b.2 True.intro
end Status
#print axioms Status.old_false_iff
#print axioms Status.recover
#print axioms Status.exclusive
#print axioms Status.exhaustive
#print axioms Status.witness
#print axioms Status.no_old_decoder

-- Alternative: infer an external query q using exactly the existing family.
-- Available evidence means at least one positive test, per original Observable.
-- This differs from direct membership of the target test.
namespace Inference
variable {α : Type u} (rs : Set (Rel α)) (q : Rel α) (x : α)
def NoSignal := ¬ Rel.Observable rs x
def Refuted := Rel.Observable rs x ∧ ∀ y, Rel.Same rs x y → ¬ q.holds y
def Established := Rel.Observable rs x ∧ ∀ y, Rel.Same rs x y → q.holds y
def Unresolved := Rel.Observable rs x ∧
  (∃ y, Rel.Same rs x y ∧ q.holds y) ∧ (∃ z, Rel.Same rs x z ∧ ¬ q.holds z)
theorem direct_resolves (h : q ∈ rs) : ¬ Unresolved rs q x := by
  rintro ⟨_,⟨y,a,p⟩,⟨z,b,n⟩⟩
  exact n ((b q h).mp ((a q h).mpr p))
theorem refinement :
    NoSignal (Audit.noneR Bool) false ∧
    Unresolved (Rel.uniform Bool) (Rel.single true) false ∧
    Refuted (Rel.full Bool) (Rel.single true) false ∧
    (∀ r ∈ Rel.uniform Bool, r ∈ Rel.full Bool) := by
  refine ⟨?_,⟨(Rel.gap false).1,⟨true,fun _ m => m false true,rfl⟩,
    ⟨false,fun _ _ => Iff.rfl,?_⟩⟩,⟨(Rel.gap false).2.2.1,?_⟩,fun _ _ => True.intro⟩
  · rintro ⟨_,h,_⟩
    exact h
  · intro e
    cases e
  · intro y h p
    have e : false = true := (h (Rel.single true) True.intro).mpr p
    cases e
theorem cannot_create (ts : Set (Rel α)) (sub : ∀ r ∈ rs, r ∈ ts)
    (obs : Rel.Observable rs x) (h : Unresolved ts q x) : Unresolved rs q x := by
  obtain ⟨_,⟨y,a,p⟩,⟨z,b,n⟩⟩ := h
  exact ⟨obs,⟨y,fun r m => a r (sub r m),p⟩,⟨z,fun r m => b r (sub r m),n⟩⟩
end Inference
#print axioms Inference.direct_resolves
#print axioms Inference.refinement
#print axioms Inference.cannot_create

/- Query-free refinement. The observer has tests R and optionally actions act.
   Deterministic actions may be applied repeatedly from the same initial state
   in separate experiments. No access to state names is assumed by the tests.
   Same is equality of complete test profiles, not a computable decision.
   A witness of distinct states is external unless supplied to the observer. -/
namespace Reentry
universe v
variable {X : Type u} {A : Type v} (R : Set (Rel X))
def Gap (x : X) := Rel.Observable R x ∧ ∃ y z, Rel.Same R x y ∧ Rel.Same R x z ∧ y ≠ z
def Factors (p : Rel X) := ∀ x y, Rel.Same R x y → (p.holds x ↔ p.holds y)
theorem no_static_split (p : Rel X) (h : Factors R p) (x : X) :
    ¬ Inference.Unresolved R p x := by
  rintro ⟨_,⟨y,a,p1⟩,⟨z,b,p2⟩⟩
  exact p2 ((h x z b).mp ((h x y a).mpr p1))

-- An external observer with equality can exhibit a question without assuming q.
theorem gap_iff (x : X) : Gap R x ↔ ∃ q, Inference.Unresolved R q x := by
  constructor
  · rintro ⟨o,y,z,s,t,n⟩
    exact ⟨Rel.single y,o,⟨y,s,rfl⟩,⟨z,t,fun e => n (Eq.symm e)⟩⟩
  · rintro ⟨q,o,⟨y,s,p⟩,⟨z,t,n⟩⟩
    exact ⟨o,y,z,s,t,fun e => n (e ▸ p)⟩
variable (act : A → X → X)
def run : List A → X → X
  | [], x => x
  | a :: w, x => run w (act a x)
def Probe (w : List A) (r : Rel X) : Rel X := ⟨fun x => r.holds (run act w x)⟩
def Future : Set (Rel X) := {p | ∃ w : List A, ∃ r ∈ R, p = Probe act w r}
def Agree (x y : X) := ∀ w : List A, Rel.Same R (run act w x) (run act w y)
theorem exact_profile (x y : X) :
    Rel.Same (Future R act) x y ↔ Agree R act x y := by
  constructor
  · exact fun h w r m => h (Probe act w r) ⟨w,r,m,rfl⟩
  · intro h p hp
    change ∃ w : List A, ∃ r ∈ R, p = Probe act w r at hp
    obtain ⟨w,r,m,rfl⟩ := hp
    exact h w r m
theorem stable {x y : X} (h : Agree R act x y) (a : A) :
    Agree R act (act a x) (act a y) := fun w => h (a::w)
theorem largest (E : X → X → Prop)
    (obs : ∀ x y, E x y → Rel.Same R x y)
    (step : ∀ x y, E x y → ∀ a, E (act a x) (act a y))
    (x y : X) (h : E x y) : Agree R act x y := by
  intro w
  induction w generalizing x y with
  | nil => exact obs x y h
  | cons a w ih => exact ih _ _ (step x y h a)
def Readable (q : Rel X) := Factors (Future R act) q
theorem all_questions :
    (∀ q, Readable R act q) ↔ (∀ x y, Agree R act x y → x = y) := by
  constructor
  · intro h x y e
    exact Eq.symm ((h (Rel.single x) x y ((exact_profile R act x y).mpr e)).mp rfl)
  · intro h q x y s
    have eq := h x y ((exact_profile R act x y).mp s)
    cases eq
    exact Iff.rfl
end Reentry

namespace Reentry
variable {X : Type u} {A : Type v} (R : Set (Rel X)) (act : A → X → X)
-- Even access to every finite experiment can leave a pair inseparable.
theorem static_case (x y : X) (h : Rel.Same R x y) :
    Agree R (fun (_ : Unit) z => z) x y :=
  largest R _ (Rel.Same R) (fun _ _ e => e) (fun _ _ e _ => e) x y h

-- The relation "this experiment separates these states" has no q parameter.
def Split (x y : X) (w : List A) (r : Rel X) :=
  r ∈ R ∧ ((r.holds (run act w x) ∧ ¬ r.holds (run act w y)) ∨
    (r.holds (run act w y) ∧ ¬ r.holds (run act w x)))
theorem splits_break_agreement {x y : X} {w : List A} {r : Rel X}
    (s : Split R act x y w r) : ¬ Agree R act x y := by
  intro h
  have e := h w r s.1
  exact s.2.elim (fun z => z.2 (e.mp z.1)) (fun z => z.2 (e.mpr z.1))

-- One binary test and the same three possible states under two action laws.
inductive State where | a | b | c
open State
def sensor : Rel State := ⟨fun s => s ≠ c⟩
def tests : Set (Rel State) := {r | r = sensor}
def turn (_ : Unit) : State → State | a => b | b => c | c => a
theorem initial : Rel.Same tests a b := by
  intro r hr
  change r = sensor at hr
  cases hr
  exact ⟨fun _ e => (by cases e), fun _ e => (by cases e)⟩
theorem initial_gap : Gap tests a :=
  ⟨⟨sensor,rfl,fun e => (by cases e)⟩,a,b,fun _ _ => Iff.rfl,initial,fun e => (by cases e)⟩
theorem turn_works : Split tests turn a b [()] sensor :=
  ⟨rfl,Or.inl ⟨fun e => (by cases e), fun n => n rfl⟩⟩
theorem wait_fails : Agree tests (fun (_ : Unit) z => z) a b :=
  static_case tests a b initial
theorem no_wait_probe (w : List Unit) (r : Rel State) :
    ¬ Split tests (fun (_ : Unit) z => z) a b w r :=
  fun s => splits_break_agreement tests _ s wait_fails

-- No action structure is passed to a selector based only on present profiles.
-- Any test invariant under those profiles gives identical answers at a,b.
theorem static_limit (p : Rel State) (h : Factors tests p) :
    p.holds a ↔ p.holds b := h a b initial
theorem turn_complete : ∀ q, Readable tests turn q := by
  apply (all_questions tests turn).mpr
  intro x y h
  have e : (x ≠ c) ↔ (y ≠ c) := h [] sensor rfl
  have f : (turn () x ≠ c) ↔ (turn () y ≠ c) := h [()] sensor rfl
  cases x <;> cases y <;> simp [turn] at e f ⊢
end Reentry
#print axioms Reentry.gap_iff
#print axioms Reentry.no_static_split
#print axioms Reentry.exact_profile
#print axioms Reentry.largest
#print axioms Reentry.all_questions
#print axioms Reentry.turn_works
#print axioms Reentry.no_wait_probe
#print axioms Reentry.turn_complete
