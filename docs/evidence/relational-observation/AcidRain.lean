import Mathlib.Logic.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Order.CompleteLattice.Basic

/- Lean and mathlib v4.19.0.
   The core declarations are unchanged. Use lake env lean AcidRain.lean.
   Data are predicates. Law packages below are propositions about those data.
   A construction on a new carrier is distinct from a law on a supplied family.
   "optional" means an extra condition or choice of data. -/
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

end Rel

namespace Rel
universe v w z
variable {α : Type u} {β : Type v} {γ : Type w} {δ : Type z}

-- Extensional graphs are the only representation of extra data we need.
abbrev Arrow (X : Type u) (Y : Type v) := Rel (X × Y)
def graph (f : α → β) : Arrow α β := ⟨fun p => f p.1 = p.2⟩
def IdR (X : Type u) : Arrow X X := graph id
def converse (f : Arrow α β) : Arrow β α := ⟨fun p => f.holds (p.2,p.1)⟩
def comp (f : Arrow α β) (g : Arrow β γ) : Arrow α γ :=
  ⟨fun p => ∃ b, f.holds (p.1,b) ∧ g.holds (b,p.2)⟩
def pull (f : Arrow α β) (p : Rel β) : Rel α :=
  ⟨fun a => ∃ b, f.holds (a,b) ∧ p.holds b⟩
def incl (a b : Rel α) := ∀ x, a.holds x → b.holds x
theorem ext {a b : Rel α} (h : ∀ x, a.holds x ↔ b.holds x) : a = b := by
  cases a; cases b
  congr
  exact funext fun x => propext (h x)
theorem assoc (f : Arrow α β) (g : Arrow β γ) (k : Arrow γ δ) :
    comp (comp f g) k = comp f (comp g k) := by
  apply ext; intro p; constructor
  · rintro ⟨c,⟨b,i,j⟩,l⟩; exact ⟨b,i,c,j,l⟩
  · rintro ⟨b,i,c,j,l⟩; exact ⟨c,⟨b,i,j⟩,l⟩
theorem left_id (f : Arrow α β) : comp (IdR α) f = f := by
  apply ext; rintro ⟨x,y⟩; constructor
  · rintro ⟨t,h,k⟩; change x = t at h; cases h; exact k
  · exact fun h => ⟨x,rfl,h⟩
theorem right_id (f : Arrow α β) : comp f (IdR β) = f := by
  apply ext; rintro ⟨x,y⟩; constructor
  · rintro ⟨t,h,k⟩; change t = y at k; cases k; exact h
  · exact fun h => ⟨y,h,rfl⟩
theorem transport (f : Arrow α β) (g : Arrow β γ) (p : Rel γ) :
    pull (comp f g) p = pull f (pull g p) := by
  apply ext; intro x; constructor
  · rintro ⟨c,⟨b,i,j⟩,l⟩; exact ⟨b,i,c,j,l⟩
  · rintro ⟨b,i,c,j,l⟩; exact ⟨c,⟨b,i,j⟩,l⟩

-- Least fixed point of "identity or one further step". No path oracle.
def reach (e : Arrow α α) : Arrow α α :=
  ⟨fun p => ∀ s : Rel α, s.holds p.1 →
    (∀ x y, s.holds x → e.holds (x,y) → s.holds y) → s.holds p.2⟩
theorem stay (e : Arrow α α) (x : α) : (reach e).holds (x,x) := fun _ h _ => h
theorem advance {e : Arrow α α} {x y z : α} (p : (reach e).holds (x,y))
    (q : e.holds (y,z)) : (reach e).holds (x,z) :=
  fun s h k => k y z (p s h k) q
theorem chain {e : Arrow α α} {x y z : α} (p : (reach e).holds (x,y))
    (q : (reach e).holds (y,z)) : (reach e).holds (x,z) :=
  fun s h k => q s (p s h k) k
theorem reach_least (e t : Arrow α α) (init : incl (IdR α) t)
    (step : incl (comp t e) t) : incl (reach e) t := by
  rintro ⟨x,y⟩ h
  exact h ⟨fun z => t.holds (x,z)⟩ (init (x,x) rfl)
    (fun a b u v => step (x,b) ⟨a,u,v⟩)

def bot (α : Type u) : Rel α := ⟨fun _ => False⟩
def meet (a b : Rel α) : Rel α := ⟨fun x => a.holds x ∧ b.holds x⟩
def join (a b : Rel α) : Rel α := ⟨fun x => a.holds x ∨ b.holds x⟩
def neg (r : Rel α) : Rel α := ⟨fun x => ¬ r.holds x⟩
-- optional
def ClosedNeg (rs : Set (Rel α)) := ∀ r ∈ rs, neg r ∈ rs
-- optional
def LEM (rs : Set (Rel α)) := ∀ r ∈ rs, ∀ x, r.holds x ∨ ¬ r.holds x
-- optional
def Yoneda (rs : Set (Rel α)) :=
  ∀ x y, (∀ r ∈ rs, r.holds x ↔ r.holds y) → x = y
-- optional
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
-- optional
def inhabitedFamily (rs : Set (Rel α)) := ∀ r ∈ rs, ∃ x, r.holds x
-- optional
def SharedSelector (rs : Set (Rel α)) :=
  inhabitedFamily rs →
    ∃ s : Rel α, ∀ r ∈ rs, ∃ x, (s.holds x ∧ r.holds x) ∧
      ∀ y, (s.holds y ∧ r.holds y) → y = x
-- optional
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

def joinR (f : Set (Rel α)) : Rel α := ⟨Observable f⟩
def meetR (f : Set (Rel α)) : Rel α := ⟨fun x => ∀ r ∈ f, r.holds x⟩
-- optional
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
-- optional for a supplied family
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

namespace Rel
variable {X : Type u} (R : Set (Rel X))
-- Closure by induction over all stable families. No decidability hidden in negation.
-- optional
structure BooleanClosed (S : Set (Rel X)) : Prop where
  zero : bot X ∈ S
  one : allPoints X ∈ S
  compl : ClosedNeg S
  both : ∀ p ∈ S, ∀ q ∈ S, meet p q ∈ S
  either : ∀ p ∈ S, ∀ q ∈ S, join p q ∈ S

def boolHull : Set (Rel X) :=
  {p | ∀ S : Set (Rel X), BooleanClosed S → (∀ q ∈ R, q ∈ S) → p ∈ S}
theorem hull_seed (p : Rel X) (hp : p ∈ R) : p ∈ boolHull R := fun _ _ e => e p hp
theorem hull_closed : BooleanClosed (boolHull R) where
  zero _ b _ := b.zero
  one _ b _ := b.one
  compl p hp s b e := b.compl p (hp s b e)
  both p hp q hq s b e := b.both p (hp s b e) q (hq s b e)
  either p hp q hq s b e := b.either p (hp s b e) q (hq s b e)
theorem hull_least (S : Set (Rel X)) (b : BooleanClosed S)
    (e : ∀ q ∈ R, q ∈ S) (p : Rel X) (hp : p ∈ boolHull R) : p ∈ S := hp S b e
theorem hull_idem (p : Rel X) : p ∈ boolHull (boolHull R) ↔ p ∈ boolHull R :=
  ⟨fun h => h _ (hull_closed R) (fun _ a => a), hull_seed _ _⟩
theorem hull_agreement (x y : X) : Same (boolHull R) x y ↔ Same R x y := by
  constructor
  · exact fun h p hp => h p (hull_seed R p hp)
  · intro h p hp
    exact hp {q | q.holds x ↔ q.holds y}
      { zero := Iff.rfl, one := Iff.rfl
        compl := fun _ a => not_congr a
        both := fun _ a _ b => and_congr a b
        either := fun _ a _ b => or_congr a b } h
theorem hull_lem (d : LEM R) : LEM (boolHull R) := by
  intro p hp x
  refine hp {q | q.holds x ∨ ¬ q.holds x} ?_ (fun r m => d r m x)
  refine ⟨.inr (fun h => h), .inl True.intro, ?_, ?_, ?_⟩
  · intro r a
    exact a.elim (fun h => .inr (fun n => n h)) Or.inl
  · intro r a s b
    exact a.elim (fun h => b.elim (fun k => .inl ⟨h,k⟩)
      (fun n => .inr (fun z => n z.2))) (fun n => .inr (fun z => n z.1))
  · intro r a s b
    exact a.elim (fun h => .inl (.inl h)) (fun n =>
      b.elim (fun k => .inl (.inr k)) (fun m => .inr (fun z => z.elim n m)))
-- In Lean, LEM holds even for nonclosed families. The implication below
-- explicitly separates the logical input from negation closure.
-- optional classical discharge. Closure alone is insufficient as logic_equivalence shows.
theorem classical_LEM : LEM R := fun r _ x => Classical.em (r.holds x)
theorem not_boolean : ¬ BooleanClosed ({_p | False} : Set (Rel Unit)) :=
  fun h => h.zero
theorem not_top : ¬ Top (fun _ : Rel Unit => False) := fun h => h.whole
theorem not_separating : ¬ Yoneda (uniform Bool) := by
  intro h
  have e := h true false (fun _ m => m true false)
  cases e

-- Every invariant predicate descends uniquely, without choosing representatives.
def desc (p : Rel X) : Rel (Point R) :=
  ⟨fun a => ∃ x, point R x = a ∧ p.holds x⟩
theorem descent (p : Rel X) :
    (∀ x y, Same R x y → (p.holds x ↔ p.holds y)) ↔
    ∃ q : Rel (Point R), (∀ x, q.holds (point R x) ↔ p.holds x) ∧
      ∀ t : Rel (Point R), (∀ x, t.holds (point R x) ↔ p.holds x) → t = q := by
  constructor
  · intro h
    have e : ∀ x, (desc R p).holds (point R x) ↔ p.holds x := by
      intro x; constructor
      · rintro ⟨y,ey,py⟩; exact (h y x (Quotient.exact ey)).mp py
      · exact fun hx => ⟨x,rfl,hx⟩
    refine ⟨_,e,fun t ht => ext ?_⟩
    intro a
    exact Quotient.inductionOn a (fun x => (ht x).trans (e x).symm)
  · rintro ⟨q,e,_⟩ x y h
    have k : point R x = point R y := Quotient.sound (s := classes R) (a := x) (b := y) h
    exact (e x).symm.trans ((show q.holds (point R x) ↔ q.holds (point R y) by rw [k]).trans (e y))

-- optional classical selection has a graph. No global unindexed selector is required.
theorem choice_from_Lean : AC R := by
  intro h
  exact ⟨fun r => Classical.choose (h r.val r.property),
    fun r => Classical.choose_spec (h r.val r.property)⟩
-- optional
def Picks (g : Arrow (Rel X) X) :=
  ∀ r ∈ R, ∃ x, g.holds (r,x) ∧ r.holds x ∧ ∀ y, g.holds (r,y) → y = x
theorem selection_graph (f : {r // r ∈ R} → X)
    (ok : ∀ r : {r // r ∈ R}, r.val.holds (f r)) : ∃ g, Picks R g := by
  refine ⟨⟨fun z => ∃ m : z.1 ∈ R, f ⟨z.1,m⟩ = z.2⟩,?_⟩
  intro r m
  refine ⟨_,⟨m,rfl⟩,ok ⟨r,m⟩,?_⟩
  rintro y ⟨_,e⟩; exact e.symm

theorem empty_foundation : Foundation (bot (X × X)) := by
  rintro s ⟨x,m⟩; exact ⟨x,m,fun _ _ h => h⟩
-- optional: existence of a pointed injective, non-surjective successor graph.
def Infinity (T : Type u) : Prop :=
  ∃ (s : Arrow T T) (z : T), (∀ x, ∃ y, s.holds (x,y)) ∧
    (∀ x y w, s.holds (x,y) → s.holds (x,w) → y = w) ∧
    (∀ x y w, s.holds (x,w) → s.holds (y,w) → x = y) ∧ ∀ x, ¬ s.holds (x,z)
theorem infinity_nat : Infinity Nat :=
  ⟨graph Nat.succ,0,fun x => ⟨x+1,rfl⟩,fun _ _ _ a b => Eq.trans (Eq.symm a) b,
   fun _ _ _ a b => Nat.succ.inj (Eq.trans a (Eq.symm b)),Nat.succ_ne_zero⟩
theorem finite_counter : ¬ Infinity Unit := by
  rintro ⟨s,z,h,_,_,n⟩
  obtain ⟨y,k⟩ := h z
  exact n z k
end Rel

namespace Rel
variable {X : Type u}
abbrev Op (X : Type u) := Rel (X × X × X)
def op (f : X → X → X) : Op X := ⟨fun p => f p.1 p.2.1 = p.2.2⟩

-- optional: laws on a supplied ternary graph. Identity and inverse use graph entries.
structure MonoidLaw (m : Op X) (e : X) : Prop where
  total : ∀ x y, ∃ z, m.holds (x,y,z)
  unique : ∀ x y z w, m.holds (x,y,z) → m.holds (x,y,w) → z = w
  unitL : ∀ x, m.holds (e,x,x)
  unitR : ∀ x, m.holds (x,e,x)
  associative : ∀ x y z a b c d, m.holds (x,y,a) → m.holds (y,z,b) →
    m.holds (a,z,c) → m.holds (x,b,d) → c = d
-- optional
structure GroupLaw (m : Op X) (e : X) : Prop extends MonoidLaw m e where
  inverse : ∀ x, ∃ y, m.holds (x,y,e) ∧ m.holds (y,x,e)

theorem from_mul (f : X → X → X) (e : X) (l : ∀ x, f e x = x)
    (r : ∀ x, f x e = x) (a : ∀ x y z, f (f x y) z = f x (f y z)) :
    MonoidLaw (op f) e where
  total x y := ⟨f x y,rfl⟩
  unique _ _ _ _ p q := Eq.trans (Eq.symm p) q
  unitL := l
  unitR := r
  associative := by
    intro x y z i j k w hi hj hk hw
    change f x y = i at hi
    change f y z = j at hj
    cases hi; cases hj
    exact Eq.trans (Eq.symm hk) ((a x y z).trans hw)

-- Every carrier gives a monoid on its endorelations.
theorem composition_monoid (T : Type u) :
    MonoidLaw (op (@comp T T T)) (IdR T) :=
  from_mul _ _ left_id right_id assoc

theorem no_empty_law (e : X) : ¬ MonoidLaw (bot (X × X × X)) e :=
  fun h => h.unitL e

theorem addition_monoid : MonoidLaw (op Nat.add) 0 :=
  from_mul _ _ Nat.zero_add Nat.add_zero Nat.add_assoc
theorem addition_not_group : ¬ GroupLaw (op Nat.add) 0 := by
  intro h
  obtain ⟨y,k,_⟩ := h.inverse 1
  change 1 + y = 0 at k
  omega

-- optional: commutative unital ring. The two universal distributive
-- equations coincide by commutativity.
-- optional
def Commutes (m : Op X) := ∀ x y z, m.holds (x,y,z) → m.holds (y,x,z)
-- optional
def Distributes (p m : Op X) :=
  ∀ x y z s u v w, p.holds (y,z,s) → m.holds (x,y,u) → m.holds (x,z,v) →
    p.holds (u,v,w) → m.holds (x,s,w)
-- optional
structure RingLaw (p m : Op X) (z e : X) : Prop where
  add : GroupLaw p z
  plus_comm : Commutes p
  mul : MonoidLaw m e
  mul_comm : Commutes m
  dist : Distributes p m
-- optional
structure FieldLaw (p m : Op X) (z e : X) : Prop extends RingLaw p m z e where
  distinct : z ≠ e
  inv : ∀ x, x ≠ z → ∃ y, m.holds (x,y,e)

def plus2 : Op Bool := op (fun x y => xor x y)
def times2 : Op Bool := op (fun x y => x && y)
theorem bit_group : GroupLaw plus2 false := by
  refine ⟨from_mul (fun x y => xor x y) false ?_ ?_ ?_,?_⟩
  · intro x; cases x <;> rfl
  · intro x; cases x <;> rfl
  · intro x y z; cases x <;> cases y <;> cases z <;> rfl
  · intro x; exact ⟨x, by cases x <;> constructor <;> rfl⟩

theorem distributes_of (f g : X → X → X)
    (h : ∀ x y z, g x (f y z) = f (g x y) (g x z)) : Distributes (op f) (op g) := by
  intro x y z s u v w p q r k
  change f y z = s at p
  change g x y = u at q
  change g x z = v at r
  cases p; cases q; cases r
  exact (h x y z).trans k
theorem bit_field : FieldLaw plus2 times2 false true := by
  refine ⟨⟨bit_group,?_,from_mul (fun x y => x && y) true ?_ ?_ ?_,?_,
    distributes_of (fun x y => xor x y) (fun x y => x && y) ?_⟩,?_,?_⟩
  · intro x y z h; cases x <;> cases y <;> exact h
  · intro x; cases x <;> rfl
  · intro x; cases x <;> rfl
  · intro x y z; cases x <;> cases y <;> cases z <;> rfl
  · intro x y z h; cases x <;> cases y <;> exact h
  · intro x y z; cases x <;> cases y <;> cases z <;> rfl
  · intro h; cases h
  · intro x h; cases x
    · exact False.elim (h rfl)
    · exact ⟨true,rfl⟩
theorem unit_no_field (p m : Op Unit) (z e : Unit) : ¬ FieldLaw p m z e :=
  fun h => h.distinct rfl
theorem bad_ring (p : Op Bool) : ¬ RingLaw p (bot _) false true :=
  fun h => no_empty_law true h.mul
end Rel

namespace Rel
variable {X : Type u}
-- Numeric values are graphed. Nat and arithmetic are supplied by Lean.
noncomputable def bit (p : Prop) : Nat := by
  classical
  exact if p then 1 else 0
theorem bit_yes {p : Prop} (h : p) : bit p = 1 := by simp [bit,h]
theorem bit_no {p : Prop} (h : ¬ p) : bit p = 0 := by simp [bit,h]
-- optional: a finite list gives every occurrence one unit of weight.
noncomputable def count (L : List (Rel X)) (x : X) : Nat :=
  match L with
  | [] => 0
  | r :: t => bit (r.holds x) + count t x
noncomputable def value (L : List (Rel X)) : Arrow X Nat := graph (count L)
theorem count_join (L K : List (Rel X)) (x : X) :
    count (L ++ K) x = count L x + count K x := by
  induction L with
  | nil => exact (Nat.zero_add _).symm
  | cons a l ih => simp only [List.cons_append,count,ih,Nat.add_assoc]
def separates (p : Rel X) : Rel (X × X) :=
  ⟨fun z => ¬ (p.holds z.1 ↔ p.holds z.2)⟩
noncomputable def cost (L : List (Rel X)) (x y : X) :=
  count (L.map separates) (x,y)
noncomputable def distance (L : List (Rel X)) : Arrow (X × X) Nat :=
  graph (fun p => cost L p.1 p.2)
def family (L : List (Rel X)) : Set (Rel X) := {p | p ∈ L}
theorem cost_cons (p : Rel X) (L : List (Rel X)) (x y : X) :
    cost (p::L) x y = bit (¬ (p.holds x ↔ p.holds y)) + cost L x y := rfl
theorem cost_zero (L : List (Rel X)) (x y : X) :
    cost L x y = 0 ↔ Same (family L) x y := by
  induction L with
  | nil =>
    constructor
    · intro _ r m; change r ∈ ([] : List (Rel X)) at m; cases m
    · intro _; rfl
  | cons p l ih =>
    rw [cost_cons]
    constructor
    · intro h
      have a : p.holds x ↔ p.holds y := by
        apply Classical.byContradiction; intro n
        rw [bit_yes n] at h
        omega
      intro r m
      change r ∈ p::l at m
      rcases List.mem_cons.mp m with e | k
      · cases e; exact a
      · exact ih.mp (by omega) r k
    · intro h
      have a := h p (List.Mem.head _)
      have k := ih.mpr (fun r m => h r (List.Mem.tail _ m))
      rw [bit_no (fun n => n a),k]
theorem cost_symm (L : List (Rel X)) (x y : X) : cost L x y = cost L y x := by
  induction L with
  | nil => rfl
  | cons p l ih =>
    rw [cost_cons,cost_cons,ih,iff_comm (a := p.holds x)]
theorem bit_triangle (a b c : Prop) :
    bit (¬ (a ↔ c)) ≤ bit (¬ (a ↔ b)) + bit (¬ (b ↔ c)) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> simp [bit,ha,hb,hc]
theorem cost_triangle (L : List (Rel X)) (x y z : X) :
    cost L x z ≤ cost L x y + cost L y z := by
  induction L with
  | nil => exact Nat.le_refl 0
  | cons p l ih =>
    rw [cost_cons,cost_cons,cost_cons]
    have := bit_triangle (p.holds x) (p.holds y) (p.holds z)
    omega
-- optional: metric as a total single-valued graph with natural-valued distances.
def MetricLaw (D : Arrow (X × X) Nat) :=
  ∃ d : X → X → Nat, D = graph (fun p => d p.1 p.2) ∧
    (∀ x y, d x y = 0 ↔ x = y) ∧ (∀ x y, d x y = d y x) ∧
    ∀ x y z, d x z ≤ d x y + d y z
theorem metric_iff (L : List (Rel X)) :
    MetricLaw (distance L) ↔ Yoneda (family L) := by
  constructor
  · rintro ⟨d,e,h,_,_⟩ x y a
    have k : (distance L).holds ((x,y),0) := (cost_zero L x y).mpr a
    rw [e] at k
    exact (h x y).mp k
  · intro h
    refine ⟨cost L,rfl,?_,cost_symm L,cost_triangle L⟩
    intro x y
    exact (cost_zero L x y).trans ⟨h x y,fun e => by cases e; exact fun _ _ => Iff.rfl⟩
theorem no_metric_empty_list : ¬ MetricLaw (distance ([] : List (Rel Bool))) := by
  intro h
  have e := (metric_iff _).mp h true false ((cost_zero _ _ _).mp rfl)
  cases e
theorem bit_metric : MetricLaw (distance [single true]) := by
  apply (metric_iff _).mpr
  intro x y h
  have e : (x = true ↔ y = true) := h (single true) (List.Mem.head _)
  cases x <;> cases y <;> simp_all

-- Quotient distance is independent of representatives.
theorem cost_congr (L : List (Rel X)) {a b c d : X}
    (h : Same (family L) a c) (k : Same (family L) b d) :
    cost L a b = cost L c d := by
  have p := (cost_zero L a c).mpr h
  have q := (cost_zero L b d).mpr k
  have i := cost_symm L a c
  have j := cost_symm L b d
  have t := cost_triangle L a c b
  have u := cost_triangle L c d b
  have v := cost_triangle L c a d
  have w := cost_triangle L a b d
  omega
noncomputable def qcost (L : List (Rel X)) :
    Point (family L) → Point (family L) → Nat :=
  Quotient.lift₂ (cost L) (fun _ _ _ _ h k => cost_congr L h k)
theorem quotient_metric (L : List (Rel X)) :
    MetricLaw (graph (fun p : Point (family L) × Point (family L) => qcost L p.1 p.2)) := by
  refine ⟨qcost L,rfl,?_,?_,?_⟩
  · intro a b
    refine Quotient.inductionOn₂ a b (fun x y => ?_)
    exact (cost_zero L x y).trans ⟨fun h => Quotient.sound h,fun e => Quotient.exact e⟩
  · intro a b; exact Quotient.inductionOn₂ a b (cost_symm L)
  · intro a b c
    obtain ⟨x,rfl⟩ := Quotient.exists_rep a
    obtain ⟨y,rfl⟩ := Quotient.exists_rep b
    obtain ⟨z,rfl⟩ := Quotient.exists_rep c
    exact cost_triangle L x y z
end Rel

namespace Rel
noncomputable section
variable {X : Type u}
def unionN (f : Nat → Rel X) : Rel X := ⟨fun x => ∃ i, (f i).holds x⟩
def disjoint (a b : Rel X) := ∀ x, a.holds x → ¬ b.holds x
-- optional
def apart (f : Nat → Rel X) := ∀ i j, i ≠ j → disjoint (f i) (f j)
-- optional: event predicates.
structure SigmaLaw (S : Set (Rel X)) : Prop where
  base : BooleanClosed S
  unions : ∀ f : Nat → Rel X, (∀ n, f n ∈ S) → unionN f ∈ S
theorem sigma_full : SigmaLaw (full X) :=
  ⟨⟨True.intro, True.intro, fun _ _ => True.intro, fun _ _ _ _ => True.intro,
    fun _ _ _ _ => True.intro⟩, fun _ _ => True.intro⟩
theorem not_sigma : ¬ SigmaLaw ({_p | False} : Set (Rel Unit)) :=
  fun h => not_boolean h.base

-- Partial sums on nonnegative real numbers. The sum is their least upper bound.
def partialSum (a : Nat → ℝ) : Nat → ℝ
  | 0 => 0
  | n+1 => partialSum a n + a n
-- optional
def Series (a : Nat → ℝ) (b : ℝ) : Prop :=
  (∀ n, partialSum a n ≤ b) ∧ (∀ c : ℝ, (∀ n, partialSum a n ≤ c) → b ≤ c)
-- optional
def IsMass (S : Set (Rel X)) (m : Rel X → ℝ) :=
  m (bot X) = 0 ∧ m (allPoints X) = 1 ∧
  (∀ p ∈ S, 0 ≤ m p) ∧
  ∀ f : Nat → Rel X, (∀ n, f n ∈ S) → apart f →
    Series (fun i => m (f i)) (m (unionN f))
-- optional: only values on S are specified by the graph.
def Probability (S : Set (Rel X)) (M : Arrow (Rel X) ℝ) :=
  SigmaLaw S ∧ ∃ m : Rel X → ℝ, IsMass S m ∧
    ∀ p t, M.holds (p,t) ↔ p ∈ S ∧ m p = t
def massGraph (S : Set (Rel X)) (m : Rel X → ℝ) : Arrow (Rel X) ℝ :=
  ⟨fun z => z.1 ∈ S ∧ m z.1 = z.2⟩
theorem mass_graph (S : Set (Rel X)) (m : Rel X → ℝ) (s : SigmaLaw S)
    (h : IsMass S m) : Probability S (massGraph S m) :=
  ⟨s,m,h,fun _ _ => Iff.rfl⟩
theorem mass_unique {S : Set (Rel X)} {M : Arrow (Rel X) ℝ} (h : Probability S M)
    (p : Rel X) (a b : ℝ) (u : M.holds (p,a)) (v : M.holds (p,b)) : a = b := by
  obtain ⟨_,_,_,k⟩ := h
  exact ((k p a).mp u).2.symm.trans ((k p b).mp v).2
theorem mass_exists {S : Set (Rel X)} {M : Arrow (Rel X) ℝ} (h : Probability S M)
    (p : Rel X) (a : p ∈ S) : ∃ t, M.holds (p,t) := by
  obtain ⟨_,m,_,k⟩ := h
  exact ⟨m p,(k p _).mpr ⟨a,rfl⟩⟩
theorem no_empty_mass (S : Set (Rel X)) : ¬ Probability S (bot _) := by
  intro h
  obtain ⟨_,w⟩ := mass_exists h _ h.1.base.one
  exact w

open Classical in
def atom (x : X) (w : ℝ) (p : Rel X) : ℝ := if p.holds x then w else 0
theorem atom_prefix (x : X) (w : ℝ) (f : Nat → Rel X) (h : apart f) (n : Nat) :
    partialSum (fun i => atom x w (f i)) n =
    atom x w ⟨fun y => ∃ i, i < n ∧ (f i).holds y⟩ := by
  classical
  induction n with
  | zero => simp [partialSum,atom]
  | succ n ih =>
    rw [partialSum,ih]
    by_cases k : (f n).holds x
    · have no : ¬ ∃ i, i < n ∧ (f i).holds x := by
        rintro ⟨i,l,m⟩
        exact h i n (Nat.ne_of_lt l) x m k
      have yes : ∃ i, i < n+1 ∧ (f i).holds x := ⟨n,Nat.lt_succ_self n,k⟩
      simp only [atom,if_neg no,if_pos yes,if_pos k,zero_add]
    · have e : (∃ i, i < n+1 ∧ (f i).holds x) ↔ ∃ i, i < n ∧ (f i).holds x := by
        constructor
        · rintro ⟨i,l,m⟩
          have ne : i ≠ n := fun eq => k (eq ▸ m)
          exact ⟨i,by omega,m⟩
        · rintro ⟨i,l,m⟩; exact ⟨i,by omega,m⟩
      simp only [atom,e,if_neg k,add_zero]
      split <;> simp_all

theorem atom_bound (x : X) {w : ℝ} (hw : 0 ≤ w) (f : Nat → Rel X)
    (h : apart f) (n : Nat) :
    partialSum (fun i => atom x w (f i)) n ≤ atom x w (unionN f) := by
  rw [atom_prefix x w f h]
  by_cases k : ∃ i, i < n ∧ (f i).holds x
  · obtain ⟨i,hi,m⟩ := k
    have s : ∃ j, j < n ∧ (f j).holds x := by exact ⟨i,hi,m⟩
    have t : ∃ j, (f j).holds x := ⟨i,m⟩
    simp only [atom,unionN,if_pos s,if_pos t,le_refl]
  · simp only [atom,if_neg k]
    split <;> simp [hw]

theorem atom_eventually (x : X) (w : ℝ) (f : Nat → Rel X) (h : apart f) :
    ∃ N, ∀ n ≥ N, partialSum (fun i => atom x w (f i)) n = atom x w (unionN f) := by
  by_cases k : ∃ i, (f i).holds x
  · obtain ⟨i,m⟩ := k
    refine ⟨i+1,?_⟩
    intro n hn
    have s : ∃ j, j < n ∧ (f j).holds x := ⟨i,by omega,m⟩
    have t : ∃ j, (f j).holds x := ⟨i,m⟩
    rw [atom_prefix x w f h]
    simp only [atom,unionN,if_pos s,if_pos t]
  · refine ⟨0,?_⟩
    intro n _
    have s : ¬ ∃ j, j < n ∧ (f j).holds x := by
      rintro ⟨i,_,m⟩; exact k ⟨i,m⟩
    rw [atom_prefix x w f h]
    simp only [atom,unionN,if_neg s,if_neg k]

theorem sum_add (a b : Nat → ℝ) (n : Nat) :
    partialSum (fun i => a i + b i) n = partialSum a n + partialSum b n := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih => rw [partialSum,ih,partialSum,partialSum,add_add_add_comm]

def mixture (x y : X) (a b : ℝ) (p : Rel X) := atom x a p + atom y b p
theorem atomic_mass (S : Set (Rel X)) (x y : X) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (one : a + b = 1) : IsMass S (mixture x y a b) := by
  refine ⟨by simp [mixture,bot,atom], by simp [mixture,allPoints,atom,one], ?_, ?_⟩
  · intro p _
    unfold mixture
    apply add_nonneg
    · unfold atom; split <;> simp [ha]
    · unfold atom; split <;> simp [hb]
  · intro f _ hf
    unfold mixture
    constructor
    · intro n
      rw [sum_add (fun i => atom x a (f i)) (fun i => atom y b (f i))]
      exact add_le_add (atom_bound x ha f hf n) (atom_bound y hb f hf n)
    · intro c hc
      obtain ⟨m,hm⟩ := atom_eventually x a f hf
      obtain ⟨n,hn⟩ := atom_eventually y b f hf
      have k := hc (m+n)
      rw [sum_add (fun i => atom x a (f i)) (fun i => atom y b (f i)),
        hm _ (by omega),hn _ (by omega)] at k
      exact k

-- optional: independence of two events, and conditional mass with a positive denominator.
def Independent (M : Arrow (Rel X) ℝ) (p q : Rel X) :=
  ∃ a b, M.holds (p,a) ∧ M.holds (q,b) ∧ M.holds (meet p q,a*b)
-- optional
def condition (M : Arrow (Rel X) ℝ) : Arrow (Rel X × Rel X) ℝ :=
  ⟨fun z => ∃ b, M.holds (z.1.2,b) ∧ 0 < b ∧ M.holds (meet z.1.1 z.1.2,z.2*b)⟩
theorem independent_whole {S : Set (Rel X)} {M : Arrow (Rel X) ℝ}
    (h : Probability S M) (p : Rel X) (hp : p ∈ S) : Independent M p (allPoints X) := by
  obtain ⟨s,m,k,e⟩ := h
  have eq : meet p (allPoints X) = p := ext (fun _ => ⟨And.left,fun a => ⟨a,True.intro⟩⟩)
  refine ⟨m p,1,(e _ _).mpr ⟨hp,rfl⟩,(e _ _).mpr ⟨s.base.one,k.2.1⟩,?_⟩
  rw [eq,mul_one]; exact (e _ _).mpr ⟨hp,rfl⟩
theorem self_independent {S : Set (Rel X)} {M : Arrow (Rel X) ℝ}
    (h : Probability S M) (p : Rel X) (a : ℝ) (m : M.holds (p,a)) :
    Independent M p p ↔ a = 0 ∨ a = 1 := by
  have eq : meet p p = p := ext (fun _ => ⟨And.left,fun b => ⟨b,b⟩⟩)
  constructor
  · rintro ⟨b,c,hb,hc,k⟩
    rw [eq, mass_unique h p b a hb m,mass_unique h p c a hc m] at k
    have e := mass_unique h p (a*a) a k m
    have d : a * (a - 1) = 0 := by rw [mul_sub,mul_one,e,sub_self]
    exact (mul_eq_zero.mp d).imp_right sub_eq_zero.mp
  · intro k
    refine ⟨a,a,m,m,?_⟩
    rw [eq]
    rcases k with rfl|rfl <;> simpa using m
end
end Rel

namespace Rel
noncomputable section
def coin : Arrow (Rel Bool) ℝ :=
  massGraph (full Bool) (mixture true false (1/2) (1/2))
theorem coin_probability : Probability (full Bool) coin :=
  mass_graph _ _ sigma_full (atomic_mass _ true false
    (div_nonneg zero_le_one zero_le_two) (div_nonneg zero_le_one zero_le_two)
    (add_halves (1 : ℝ)))
theorem heads : coin.holds (single true,1/2) := by
  refine ⟨True.intro,?_⟩
  simp [mixture,atom,single]
theorem dependent : ¬ Independent coin (single true) (single true) := by
  rw [self_independent coin_probability _ _ heads]
  have h : (0:ℝ) < 1/2 := div_pos zero_lt_one zero_lt_two
  have k : (1:ℝ)/2 < 1 := half_lt_self zero_lt_one
  exact fun a => a.elim (ne_of_gt h) (ne_of_lt k)

theorem conditional_unique {X : Type u} {S : Set (Rel X)} {M : Arrow (Rel X) ℝ}
    (h : Probability S M) (p q : Rel X) (u v : ℝ)
    (k : (condition M).holds ((p,q),u)) (l : (condition M).holds ((p,q),v)) : u = v := by
  obtain ⟨a,m,ha,t⟩ := k
  obtain ⟨b,n,_,s⟩ := l
  have eq := mass_unique h q a b m n
  cases eq
  exact mul_right_cancel₀ (ne_of_gt ha) (mass_unique h (meet p q) (u*a) (v*a) t s)

theorem conditional_exists {X : Type u} {S : Set (Rel X)} {M : Arrow (Rel X) ℝ}
    (_h : Probability S M) (p q : Rel X) (a b : ℝ)
    (m : M.holds (meet p q,a)) (n : M.holds (q,b)) (hb : 0 < b) :
    (condition M).holds ((p,q),a/b) := by
  refine ⟨b,n,hb,?_⟩
  change M.holds (meet p q,a / b * b)
  rw [div_mul_cancel₀ _ (ne_of_gt hb)]
  exact m
end
end Rel

namespace Rel
universe v
variable {X : Type u} {K : Type v}

-- optional scalar multiplication and vector addition with the indicated graphs.
structure VectorLaw (plus times : Op K) (k0 k1 : K) (add : Op X) (zero : X)
    (sm : Rel (K × X × X)) : Prop where
  scalars : FieldLaw plus times k0 k1
  vectors : GroupLaw add zero
  abelian : Commutes add
  total : ∀ a x, ∃ y, sm.holds (a,x,y)
  unique : ∀ a x y z, sm.holds (a,x,y) → sm.holds (a,x,z) → y = z
  unit : ∀ x, sm.holds (k1,x,x)
  product : ∀ a b x c y z, times.holds (a,b,c) → sm.holds (b,x,y) →
    sm.holds (a,y,z) → sm.holds (c,x,z)
  overVectors : ∀ a x y s u v t, add.holds (x,y,s) → sm.holds (a,x,u) →
    sm.holds (a,y,v) → add.holds (u,v,t) → sm.holds (a,s,t)
  overScalars : ∀ a b x c u v t, plus.holds (a,b,c) → sm.holds (a,x,u) →
    sm.holds (b,x,v) → add.holds (u,v,t) → sm.holds (c,x,t)

theorem field_as_space {p m : Op K} {z e : K} (f : FieldLaw p m z e) :
    VectorLaw p m z e p z m := by
  refine ⟨f,f.add,f.plus_comm,f.mul.total,f.mul.unique,f.mul.unitL,?_,f.dist,?_⟩
  · intro a b x c y w ab bx ay
    obtain ⟨t,ct⟩ := f.mul.total c x
    have h := f.mul.associative a b x c y t w ab bx ct ay
    cases h; exact ct
  · intro a b x c u v t h k l w
    exact f.mul_comm x c t (f.dist x a b c u v t h
      (f.mul_comm a x u k) (f.mul_comm b x v l) w)
theorem no_scalar_action : ¬ VectorLaw plus2 times2 false true plus2 false (bot _) :=
  fun h => h.unit true

-- Determination, transport and composition on profiles.
def profile (R : Set (Rel X)) (x : X) : Rel (Rel X) := ⟨fun r => r ∈ R ∧ r.holds x⟩
theorem profile_eq (R : Set (Rel X)) (x y : X) :
    profile R x = profile R y ↔ Same R x y := by
  constructor
  · intro h r m
    have a : (profile R x).holds r ↔ (profile R y).holds r := by rw [h]
    exact ⟨fun k => (a.mp ⟨m,k⟩).2, fun k => (a.mpr ⟨m,k⟩).2⟩
  · intro h
    exact ext (fun r => ⟨fun k => ⟨k.1,(h r k.1).mp k.2⟩,
      fun k => ⟨k.1,(h r k.1).mpr k.2⟩⟩)
theorem separates_iff_injective (R : Set (Rel X)) :
    Yoneda R ↔ Function.Injective (profile R) :=
  ⟨fun h x y e => h x y ((profile_eq R x y).mp e),
    fun h x y s => h ((profile_eq R x y).mpr s)⟩
def arrows (R : Set (Rel X)) : Arrow X X := ⟨fun p => Below R p.1 p.2⟩
-- A thin category has a proposition for each hom, so parallel proofs agree.
theorem thin (R : Set (Rel X)) :
    incl (IdR X) (arrows R) ∧ comp (arrows R) (arrows R) = arrows R := by
  constructor
  · rintro ⟨x,y⟩ e; change x = y at e; cases e; exact below_refl R x
  · apply ext; rintro ⟨x,y⟩; constructor
    · rintro ⟨z,k,l⟩; exact below_trans R (x:=x) (y:=z) (z:=y) k l
    · exact fun h => ⟨x,below_refl R x,h⟩
theorem top_idem (R : Set (Rel X)) (p : Rel X) :
    OpenR (opens R) p ↔ OpenR R p :=
  ⟨fun h => h _ (generated R) (fun _ m => m), generator (opens R) p⟩
theorem hull_changes_order :
    ∃ (R : Set (Rel Bool)) (x y : Bool), Below R x y ∧ ¬ Below (boolHull R) x y := by
  let R : Set (Rel Bool) := {p | p = single true}
  refine ⟨R,false,true,?_,?_⟩
  · intro p m h
    change p = single true at m
    cases m; cases h
  · intro h
    have mem : single true ∈ R := rfl
    have n := h _ ((hull_closed R).compl _ (hull_seed R _ mem)) (fun e => by cases e)
    exact n rfl

-- A least family generated by observations and binary relations via inverse images.
-- optional transition data are themselves predicates on pairs.
-- optional
def stableUnder (E : Set (Arrow X X)) (S : Set (Rel X)) :=
  ∀ e ∈ E, ∀ p ∈ S, pull e p ∈ S
def probes (R : Set (Rel X)) (E : Set (Arrow X X)) : Set (Rel X) :=
  {p | ∀ S : Set (Rel X), (∀ r ∈ R, r ∈ S) → stableUnder E S → p ∈ S}
theorem probe_seed (R : Set (Rel X)) (E : Set (Arrow X X)) :
    ∀ p ∈ R, p ∈ probes R E := fun p m _ h _ => h p m
theorem probe_step (R : Set (Rel X)) (E : Set (Arrow X X)) :
    stableUnder E (probes R E) := fun e he p hp S h k => k e he p (hp S h k)
theorem probe_least (R : Set (Rel X)) (E : Set (Arrow X X)) (S : Set (Rel X))
    (h : ∀ r ∈ R, r ∈ S) (k : stableUnder E S) :
    ∀ p ∈ probes R E, p ∈ S := fun _ m => m S h k

-- Intrinsically generated arrows from profile implication.
-- Pulling back any original test along the reverse implication order fixes it.
theorem back_on_test (R : Set (Rel X)) (p : Rel X) (m : p ∈ R) :
    pull (converse (arrows R)) p = p := by
  apply ext; intro x; constructor
  · rintro ⟨y,h,k⟩
    exact h p m k
  · exact fun k => ⟨x,below_refl R x,k⟩

-- All arrows invariant in their input under the present profile.
-- optional
def respects (R : Set (Rel X)) (e : Arrow X X) :=
  ∀ x y, Same R x y → ∀ z, e.holds (x,z) ↔ e.holds (y,z)
theorem no_new_split (R : Set (Rel X)) (E : Set (Arrow X X))
    (h : ∀ e ∈ E, respects R e) (x y : X) :
    Same (probes R E) x y ↔ Same R x y := by
  constructor
  · exact fun a r m => a r (probe_seed R E r m)
  · intro a p m
    refine m {r | r.holds x ↔ r.holds y} a ?_
    intro e he q _
    constructor
    · rintro ⟨z,b,c⟩; exact ⟨z,(h e he x y a z).mp b,c⟩
    · rintro ⟨z,b,c⟩; exact ⟨z,(h e he x y a z).mpr b,c⟩
end Rel

namespace Rel
variable {X : Type u}

-- The requested LEM implication is classical, even on the one-point carrier.
theorem lem_of_closed (R : Set (Rel X)) (_h : ClosedNeg R) : LEM R := classical_LEM R
theorem lem_without_closure :
    ∃ R : Set (Rel Unit), LEM R ∧ ¬ ClosedNeg R := by
  let R : Set (Rel Unit) := {p | p = allPoints Unit}
  refine ⟨R,?_,?_⟩
  · intro r m x
    change r = allPoints Unit at m
    cases m
    exact .inl True.intro
  · intro k
    have m : allPoints Unit ∈ R := rfl
    have e : neg (allPoints Unit) = allPoints Unit := k _ m
    have n : (neg (allPoints Unit)).holds () := e.symm ▸
      (show (allPoints Unit).holds () from True.intro)
    exact n True.intro

-- Failure of a law for arbitrary supplied binary predicates.
theorem nonreflexive :
    ¬ (∀ x : Unit, (bot (Unit × Unit)).holds (x,x)) := fun h => h ()
theorem nonantisymmetric :
    ¬ (∀ x y : Bool, Below (uniform Bool) x y → Below (uniform Bool) y x → x = y) :=
  fun h => not_separating ((antisym_iff _).mp h)

-- Continuity relative to the generated topologies.
-- For graphs, preimages preserve the topology operations.
universe v
variable {Y : Type v}
def inverseImage (f : X → Y) (p : Rel Y) : Rel X := ⟨fun x => p.holds (f x)⟩
theorem pull_graph (f : X → Y) (p : Rel Y) :
    pull (graph f) p = inverseImage f p := by
  apply ext; intro x; constructor
  · rintro ⟨y,e,m⟩; change f x = y at e; cases e; exact m
  · exact fun h => ⟨f x,rfl,h⟩
-- optional
def ContinuousR (R : Set (Rel X)) (S : Set (Rel Y)) (f : X → Y) :=
  ∀ p, OpenR S p → OpenR R (inverseImage f p)
theorem continuity_iff (R : Set (Rel X)) (S : Set (Rel Y)) (f : X → Y) :
    ContinuousR R S f ↔ ∀ p ∈ S, OpenR R (inverseImage f p) := by
  constructor
  · exact fun k p m => k p (generator S p m)
  · intro h p hp
    refine hp (fun t => OpenR R (inverseImage f t)) ?_ h
    have g := generated R
    refine ⟨g.whole,fun _ _ ha hb => g.inter _ _ ha hb,?_,
      fun a b e => g.congr _ _ (fun x => e (f x))⟩
    intro T k
    let F : Set (Rel X) := {b | ∃ a ∈ T, b = inverseImage f a}
    apply g.congr (joinR F)
    · intro x
      constructor
      · rintro ⟨b,m,u⟩
        change ∃ a ∈ T, b = inverseImage f a at m
        obtain ⟨a,ha,rfl⟩ := m
        exact ⟨a,ha,u⟩
      · rintro ⟨a,m,u⟩; exact ⟨inverseImage f a,⟨a,m,rfl⟩,u⟩
    · apply g.union
      intro b m
      change ∃ a ∈ T, b = inverseImage f a at m
      obtain ⟨a,ha,rfl⟩ := m
      exact k a ha
theorem discontinuous :
    ¬ ContinuousR (uniform Bool) (full Bool) id := by
  intro c
  have o := (continuity_iff _ _ _).mp c (single true) True.intro
  have f : (true : Bool) = false := Eq.symm
    (show false = true from upward _ _ o true false (fun _ m => (m true false).mp) rfl)
  cases f

-- The same list support can generate different numeric scales.
theorem scale_not_forced (r : Rel X) (x y : X) (h : ¬ (r.holds x ↔ r.holds y)) :
    family [r] = family [r,r] ∧ cost [r] x y = 1 ∧ cost [r,r] x y = 2 := by
  constructor
  · apply Set.ext
    intro p
    change p ∈ [r] ↔ p ∈ [r,r]
    simp
  · rw [cost_cons,cost_cons,cost_cons,bit_yes h]
    exact ⟨rfl,rfl⟩

-- Quantification over predicates supplies a least inductive closure.
-- This computation uses Lean's natural numbers, not an internal proof of infinity.
theorem nat_path (n : Nat) : (reach (graph Nat.succ)).holds (0,n) := by
  induction n with
  | zero => exact stay _ _
  | succ k ih => exact advance ih rfl

-- Query-free consistency limit. A family of rows indexed by X misses a predicate.
theorem missed_row (f : X → Rel X) :
    ∃ p : Rel X, ∀ t, ¬ (∀ x, (f t).holds x ↔ p.holds x) := by
  refine ⟨⟨fun x => ¬ (f x).holds x⟩,?_⟩
  intro t h
  have n : ¬ (f t).holds t := fun k => (h t).mp k k
  exact n ((h t).mpr n)

-- Relative outer bound for ANY specified collection of typed rules on a
-- fixed carrier. A rule relates its whole set of premises to a conclusion.
-- A tagged sum can hold several sorts. No enumeration of predicates is assumed.
abbrev Rules (T : Type u) := Arrow (Set (Rel T)) (Rel T)
-- optional on a supplied family
def Admits (F : Rules X) (S : Set (Rel X)) :=
  ∀ H p, F.holds (H,p) → (∀ q ∈ H, q ∈ S) → p ∈ S
def saturation (F : Rules X) (S : Set (Rel X)) : Set (Rel X) :=
  {p | ∀ T : Set (Rel X), (∀ q ∈ S, q ∈ T) → Admits F T → p ∈ T}
theorem saturation_seed (F : Rules X) (S : Set (Rel X)) :
    ∀ p ∈ S, p ∈ saturation F S := fun p m _ e _ => e p m
theorem saturation_closed (F : Rules X) (S : Set (Rel X)) :
    Admits F (saturation F S) :=
  fun H p k h T e c => c H p k (fun q m => h q m T e c)
theorem saturation_idem (F : Rules X) (S : Set (Rel X)) (p : Rel X) :
    p ∈ saturation F (saturation F S) ↔ p ∈ saturation F S :=
  ⟨fun h => h _ (fun _ a => a) (saturation_closed F S), saturation_seed _ _ _⟩
theorem countermodel_iff (F : Rules X) (S : Set (Rel X)) (p : Rel X) :
    p ∉ saturation F S ↔
    ∃ T : Set (Rel X), (∀ q ∈ S, q ∈ T) ∧ Admits F T ∧ p ∉ T :=
  ⟨fun h => ⟨_,saturation_seed F S,saturation_closed F S,h⟩, by
    rintro ⟨T,e,c,n⟩ k
    exact n (k T e c)⟩
theorem extension_criterion (F G : Rules X) (S : Set (Rel X)) :
    Admits G (saturation F S) → (∀ p ∈ saturation G S, p ∈ saturation F S) :=
  fun h _ k => k _ (saturation_seed F S) h

-- A finite witness that a change of rules can add consequences while
-- keeping the vocabulary fixed.
theorem rules_matter :
    ∃ (F G : Rules Unit) (S : Set (Rel Unit)) (p : Rel Unit),
      p ∉ saturation F S ∧ p ∈ saturation G S := by
  let S : Set (Rel Unit) := {_r | False}
  refine ⟨bot _,allPoints _,S,allPoints Unit,?_,?_⟩
  · intro h
    exact h S (fun _ a => a) (fun _ _ k _ => False.elim k)
  · intro T e h
    exact h S _ True.intro e

-- Three unfilled specifications. No instances, axioms, or proof placeholders.
-- A. Arbitrary families are allowed, including singletons. This specification
-- is stronger than failure of generation from a *fixed* starting family.
def IrreducibilityChallenge (T : Type u) : Prop :=
  ∃ P : T → Prop, ∀ S : Set (Rel T), ¬ (∀ x, P x ↔ Observable S x)

-- B. Definitional equality concerns syntax. Use a semantic obstruction instead:
-- a split is visible and no single generator reproduces the entire topology.
-- optional
def GeometricEmergence (T : Type u) : Prop :=
  ∃ S : Set (Rel T), Closed S ∧
    (∃ p, OpenR S p ∧ ∃ x y, p.holds x ∧ ¬ p.holds y) ∧
    ∀ r : Rel T, ¬ (∀ p, OpenR S p ↔ OpenR {s | s = r} p)

-- C. Require compatibility with relabelings, strictness and a positive witness.
-- optional
def MeasurementStrictlyStronger (T : Type u) : Prop :=
  ∃ M : Rel (Set (Rel T) × T),
    (∀ S x, M.holds (S,x) → Observable S x) ∧
    (∃ S x, Observable S x ∧ ¬ M.holds (S,x)) ∧
    (∃ S x, M.holds (S,x)) ∧
    ∀ (f : T → T) (g : T → T), (∀ x, f (g x) = x) → (∀ x, g (f x) = x) →
      ∀ S : Set (Rel T), ∀ x,
        M.holds (S,x) ↔ M.holds ({r | inverseImage f r ∈ S}, f x)
end Rel

-- Reject direct self-application while retaining evaluation one level down.
example {X : Type u} (r : Guard.Level X 1) (x : Guard.Level X 0) : Prop := by
  fail_if_success exact Guard.eval (α := X) (n := 0) r r
  exact Guard.eval (α := X) (n := 0) r x

/-! ## I. Re-entry on the two sides of a single incidence table
A row is an object, a column a possible test. Common quantifies over ALL
selected rows. Existential overlap only needs ONE witness. These do different jobs.
No enumeration of rows or observations is needed for the closure theorems. -/
namespace Polarity
open Rel
universe v
variable {X : Type u} {Y : Type v} (I : Arrow X Y)
def common (a : Rel X) : Rel Y := ⟨fun y => ∀ x, a.holds x → I.holds (x,y)⟩
def close (a : Rel X) : Rel X := common (converse I) (common I a)
theorem reverse_reverse : converse (converse I) = I := rfl
theorem galois (a : Rel X) (b : Rel Y) :
    incl a (common (converse I) b) ↔ incl b (common I a) :=
  ⟨fun h y hy x hx => h x hx y hy,fun h x hx y hy => h y hy x hx⟩
theorem antitone {a b : Rel X} (h : incl a b) :
    incl (common I b) (common I a) := fun _ p x q => p x (h x q)
theorem extensive (a : Rel X) : incl a (close I a) :=
  fun x hx _ h => h x hx
theorem monotone {a b : Rel X} (h : incl a b) : incl (close I a) (close I b) :=
  antitone (converse I) (antitone I h)
theorem triple (a : Rel X) : common I (close I a) = common I a :=
  Rel.ext fun y => ⟨antitone I (extensive I a) y, extensive (converse I) (common I a) y⟩
theorem idem (a : Rel X) : close I (close I a) = close I a :=
  congrArg (common (converse I)) (triple I a)
theorem least {a b : Rel X} (h : incl a b) (hb : close I b = b) : incl (close I a) b :=
  fun x k => (show (close I b).holds x from monotone I h x k) |>
    fun p => (congrArg (fun t => t.holds x) hb).mp p
theorem same_closure (a b : Rel X) :
    close I a = close I b ↔ common I a = common I b :=
  ⟨fun h => (triple I a).symm.trans ((congrArg (common I) h).trans (triple I b)),
   fun h => congrArg (common (converse I)) h⟩

-- All fixed extents, including the empty meet and the empty join.
def Concept := {a : Rel X // close I a = a}
def extent (c : Concept I) := c.val
def intent (c : Concept I) := common I c.val
def generate (a : Rel X) : Concept I := ⟨close I a,idem I a⟩
def dual (c : Concept I) : Concept (converse I) :=
  ⟨intent I c,triple I c.val⟩
theorem dual_twice (c : Concept I) : dual (converse I) (dual I c) = c :=
  Subtype.ext c.property
theorem dual_order (c d : Concept I) :
    incl c.val d.val ↔ incl (intent I d) (intent I c) := by
  constructor
  · exact antitone I
  · intro h
    have t : incl (close I c.val) (close I d.val) := antitone (converse I) h
    rwa [c.property,d.property] at t
def intersection (K : Set (Concept I)) : Rel X := ⟨fun x => ∀ c ∈ K, c.val.holds x⟩
def collect (K : Set (Concept I)) : Rel X := ⟨fun x => ∃ c ∈ K, c.val.holds x⟩
theorem intersection_fixed (K : Set (Concept I)) :
    close I (intersection I K) = intersection I K := by
  apply Rel.ext
  intro x
  exact ⟨fun k c m => least I (a := intersection I K) (fun _ h => h c m) c.property x k,
    extensive I _ x⟩
def infimum (K : Set (Concept I)) : Concept I := ⟨_,intersection_fixed I K⟩
def supremum (K : Set (Concept I)) : Concept I := generate I (collect I K)
theorem meet_law (K : Set (Concept I)) (c : Concept I) :
    incl c.val (infimum I K).val ↔ ∀ b ∈ K, incl c.val b.val :=
  ⟨fun h b m x k => h x k b m,fun h x k b m => h b m x k⟩
theorem join_law (K : Set (Concept I)) (c : Concept I) :
    incl (supremum I K).val c.val ↔ ∀ b ∈ K, incl b.val c.val := by
  constructor
  · exact fun h b m x k => h x (extensive I (collect I K) x ⟨b,m,k⟩)
  · intro h
    apply least I _ c.property
    rintro x ⟨b,m,k⟩
    exact h b m x k

-- Actual Mathlib complete lattice. Keep it local to avoid global instances.
def support (c : Concept I) : Set X := {x | c.val.holds x}
def conceptOrder : PartialOrder (Concept I) :=
  PartialOrder.lift (support I) (by
    intro a b e
    apply Subtype.ext
    exact Rel.ext fun x => show x ∈ support I a ↔ x ∈ support I b by rw [e])
noncomputable def conceptLattice : CompleteLattice (Concept I) := by
  letI : PartialOrder (Concept I) := conceptOrder I
  letI : InfSet (Concept I) := ⟨infimum I⟩
  apply completeLatticeOfInf
  intro K
  exact ⟨fun c m x h => h c m,fun c h x m d hd => h hd m⟩

-- Recover every original incidence from the order of two generated concepts.
def object (x : X) := generate I (single x)
def column (y : Y) : Rel X := ⟨fun x => I.holds (x,y)⟩
theorem column_fixed (y : Y) : close I (column I y) = column I y :=
  Rel.ext fun x => ⟨fun h => h y (fun _ k => k),extensive I _ x⟩
def feature (y : Y) : Concept I := ⟨column I y,column_fixed I y⟩
theorem object_le (x : X) (c : Concept I) :
    incl (object I x).val c.val ↔ c.val.holds x := by
  constructor
  · exact fun h => h x (extensive I (single x) x rfl)
  · intro hx
    refine least I ?_ c.property
    intro z e
    change z = x at e; cases e; exact hx
theorem recover (x : X) (y : Y) :
    I.holds (x,y) ↔ incl (object I x).val (feature I y).val :=
  (object_le I x (feature I y)).symm
theorem join_dense (c : Concept I) :
    supremum I {d | ∃ x, c.val.holds x ∧ d = object I x} = c := by
  let K : Set (Concept I) := {d | ∃ x, c.val.holds x ∧ d = object I x}
  have h : incl (supremum I K).val c.val := by
    apply (join_law I K c).mpr
    rintro _ ⟨x,hx,rfl⟩
    exact (object_le I x c).mpr hx
  apply Subtype.ext
  exact Rel.ext fun x => ⟨h x,fun hx => (object_le I x (supremum I K)).mp
    ((join_law I K (supremum I K)).mp (fun _ a => a) _ ⟨x,hx,rfl⟩)⟩
theorem meet_dense (c : Concept I) :
    infimum I {d | ∃ y, (intent I c).holds y ∧ d = feature I y} = c := by
  apply Subtype.ext; apply Rel.ext; intro x
  constructor
  · intro h
    have e : (close I c.val).holds x := fun y m => h _ ⟨y,m,rfl⟩
    rwa [c.property] at e
  · rintro hx _ ⟨y,m,rfl⟩
    exact m x hx
end Polarity

/-! ## II. Can closure generate its own rules?
The two constructions below are inverse at the level of consequences.
They need not reconstruct the particular presentation of the rules. -/
namespace Return
open Rel Polarity
universe v
variable {X : Type u} {Y : Type v}

-- optional law on a transformation of predicates
structure ClosureLaw (C : Rel X → Rel X) : Prop where
  extensive : ∀ a, incl a (C a)
  monotone : ∀ a b, incl a b → incl (C a) (C b)
  idem : ∀ a, C (C a) = C a

theorem incidence_law (I : Arrow X Y) : ClosureLaw (close I) :=
  ⟨extensive I,fun _ _ => monotone I,idem I⟩

-- Build a table from the fixed predicates themselves.
def fixedTable (C : Rel X → Rel X) : Arrow X {a : Rel X // C a = a} :=
  ⟨fun p => p.2.val.holds p.1⟩
theorem representation {C : Rel X → Rel X} (h : ClosureLaw C) (a : Rel X) :
    close (fixedTable C) a = C a := by
  apply Rel.ext; intro x; constructor
  · exact fun k => k ⟨C a,h.idem a⟩ (h.extensive a)
  · intro k b m
    have step := h.monotone a b.val m x k
    rwa [b.property] at step

-- Put the earlier rule system under observation. Columns are closed theories.
def theoryTable (F : Rules X) : Arrow (Rel X) {S : Set (Rel X) // Admits F S} :=
  ⟨fun p => p.1 ∈ p.2.val⟩
def asFamily (a : Rel (Rel X)) : Set (Rel X) := {x | a.holds x}
def asPredicate (S : Set (Rel X)) : Rel (Rel X) := ⟨fun x => x ∈ S⟩
theorem rule_to_table (F : Rules X) (S : Set (Rel X)) (p : Rel X) :
    (close (theoryTable F) (asPredicate S)).holds p ↔ p ∈ saturation F S :=
  ⟨fun h T e c => h ⟨T,c⟩ e,fun h t k => h _ k t.property⟩

-- Turn all implications valid in a table into rules. Move to a single
-- indicator on the existing carrier, with no new identifier for each row.
def valid (I : Arrow X Y) : Arrow (Rel X) X :=
  ⟨fun p => (close I p.1).holds p.2⟩
def models (I : Arrow X Y) (b : Rel X) :=
  ∀ a x, (valid I).holds (a,x) → incl a b → b.holds x
theorem models_iff (I : Arrow X Y) (b : Rel X) :
    models I b ↔ close I b = b := by
  constructor
  · exact fun h => Rel.ext (fun x => ⟨fun k => h b x k (fun _ z => z),extensive I b x⟩)
  · exact fun h _ _ k e => least I e h _ k

def extract (I : Arrow (Rel X) Y) : Rules X :=
  ⟨fun p => (valid I).holds (asPredicate p.1,p.2)⟩
theorem table_to_rule (I : Arrow (Rel X) Y) (S : Set (Rel X)) (p : Rel X) :
    p ∈ saturation (extract I) S ↔ (close I (asPredicate S)).holds p := by
  constructor
  · intro h
    exact h (asFamily (close I (asPredicate S))) (extensive I (asPredicate S))
      (fun H q m e => Polarity.least I (a:=asPredicate H) (b:=close I (asPredicate S)) (fun r z => e r z) (idem I (asPredicate S)) q m)
  · exact fun k _ e c => c S p k e
theorem round_trip (F : Rules X) (S : Set (Rel X)) :
    saturation (extract (theoryTable F)) S = saturation F S :=
  Set.ext fun p => (table_to_rule _ _ p).trans (rule_to_table _ _ p)
theorem round_models (F : Rules X) (T : Set (Rel X)) :
    Admits (extract (theoryTable F)) T ↔ Admits F T := by
  constructor
  · intro h H p r e
    apply h H p _ e
    exact (rule_to_table F H p).mpr (fun _ k c => c H p r k)
  · intro h H p r e
    exact (rule_to_table F H p).mp r T e h
theorem round_not_syntax :
    extract (theoryTable (bot _ : Rules Unit)) ≠ (bot _ : Rules Unit) := by
  intro h
  let t := allPoints Unit
  have k : (extract (theoryTable (bot _ : Rules Unit))).holds (full Unit,t) :=
    (rule_to_table _ _ t).mpr (saturation_seed _ _ _ True.intro)
  rw [h] at k
  exact k

-- Add tests by precomposition on columns. Even duplicate tests are allowed.
def restrictTests (I : Arrow X Y) {W : Type*} (f : W → Y) : Arrow X W :=
  ⟨fun p => I.holds (p.1,f p.2)⟩
theorem refinement (I : Arrow X Y) {W : Type*} (f : W → Y) (a : Rel X) :
    incl (close I a) (close (restrictTests I f) a) :=
  fun _ h w k => h (f w) k
theorem duplicate_invariant (I : Arrow X Y) {W : Type*} (f : W → Y)
    (onto : Function.Surjective f) (a : Rel X) :
    close (restrictTests I f) a = close I a := by
  apply Rel.ext; intro x
  refine ⟨?_,refinement I f a x⟩
  intro h y k
  obtain ⟨w,rfl⟩ := onto y
  exact h w k

-- Negative space: a missing incidence is exactly the witness to non-entailment.
def obstruction (I : Arrow X Y) (a : Rel X) (x : X) : Rel Y :=
  ⟨fun y => (common I a).holds y ∧ ¬ I.holds (x,y)⟩
theorem excludes (I : Arrow X Y) (a : Rel X) (x : X) (y : Y)
    (h : (obstruction I a x).holds y) : ¬ (close I a).holds x :=
  fun k => h.2 (k y h.1)
theorem absent_iff (I : Arrow X Y) (a : Rel X) (x : X) :
    ¬ (close I a).holds x ↔ ∃ y, (obstruction I a x).holds y := by
  constructor
  · intro n
    apply Classical.byContradiction
    exact fun k => n (fun y m => Classical.byContradiction (fun b => k ⟨y,m,b⟩))
  · rintro ⟨y,h⟩; exact excludes I a x y h
end Return

/-! ## III. What can two pairwise contractions forget?
Rows are the six edges of a tetrahedron. Columns are its four vertices.
The two tables record incidence and non-incidence. All labels stay fixed.
The counting convention is optional. It is explicit in the contractions. -/
namespace Shadow
open Rel Polarity
abbrev Row := Fin 6
abbrev Col := Fin 4
def touches (i : Row) (j : Col) : Bool :=
  match i.val with
  | 0 => j == 0 || j == 1
  | 1 => j == 0 || j == 2
  | 2 => j == 0 || j == 3
  | 3 => j == 1 || j == 2
  | 4 => j == 1 || j == 3
  | _ => j == 2 || j == 3
def table (b : Bool) : Arrow Row Col := ⟨fun p => touches p.1 p.2 = b⟩
def bit (b : Bool) (i : Row) (j : Col) : Nat := if touches i j = b then 1 else 0
theorem faithful (b : Bool) (i : Row) (j : Col) :
    bit b i j = 1 ↔ (table b).holds (i,j) := by
  change bit b i j = 1 ↔ touches i j = b
  simp [bit]
def sum4 (f : Col → Nat) := f 0 + f 1 + f 2 + f 3
def sum6 (f : Row → Nat) := f 0 + f 1 + f 2 + f 3 + f 4 + f 5
def rows (b : Bool) (i k : Row) := sum4 fun j => bit b i j * bit b k j
def cols (b : Bool) (j k : Col) := sum6 fun i => bit b i j * bit b i k
def moment (b : Bool) (i k l : Row) :=
  sum4 fun j => bit b i j * bit b k j * bit b l j
theorem row_agreement : rows true = rows false := by
  have h : ∀ i k : Fin 6, rows true i k = rows false i k := by decide
  exact funext fun i => funext (h i)
theorem col_agreement : cols true = cols false := by
  have h : ∀ j k : Fin 4, cols true j k = cols false j k := by decide
  exact funext fun j => funext (h j)
theorem third_order : moment true 0 1 2 = 1 ∧ moment false 0 1 2 = 0 := by decide
def tri : Rel Row := ⟨fun i => i = 0 ∨ i = 1 ∨ i = 2⟩
theorem has_center : (common (table true) tri).holds 0 := by
  rintro i (rfl|rfl|rfl) <;> rfl
theorem no_center (j : Col) : ¬ (common (table false) tri).holds j := by
  have h : ∀ k : Fin 4, ¬ (touches 0 k = false ∧ touches 1 k = false ∧
      touches 2 k = false) := by decide
  exact fun m => h j ⟨m 0 (.inl rfl),m 1 (.inr (.inl rfl)),m 2 (.inr (.inr rfl))⟩
theorem consequence_diff :
    ¬ (close (table true) tri).holds 3 ∧ (close (table false) tri).holds 3 := by
  constructor
  · intro h
    have k : false = true := h 0 has_center
    cases k
  · exact fun j h => False.elim (no_center j h)
abbrev Decoder := (Row → Row → Nat) → (Col → Col → Nat) → Prop
theorem undecodable (P : Bool → Prop) (d : P true ↔ ¬ P false) :
    ¬ ∃ f : Decoder, ∀ b, f (rows b) (cols b) ↔ P b := by
  rintro ⟨f,h⟩
  have e := h true
  rw [row_agreement,col_agreement] at e
  have k := (h false).symm.trans (e.trans d)
  have n : ¬ P false := fun t => k.mp t t
  exact n (k.mpr n)
theorem no_common_decoder :
    ¬ ∃ f : Decoder, ∀ b, f (rows b) (cols b) ↔ ∃ j, (common (table b) tri).holds j :=
  undecodable _ ⟨fun _ ⟨j,h⟩ => no_center j h,fun _ => ⟨0,has_center⟩⟩
theorem no_closure_decoder :
    ¬ ∃ f : Decoder, ∀ b, f (rows b) (cols b) ↔ (close (table b) tri).holds 3 :=
  undecodable _ ⟨fun h => False.elim (consequence_diff.1 h),
    fun n => False.elim (n consequence_diff.2)⟩
end Shadow

/-! ## IV. A failure at every positive arity
The columns are bit assignments of one parity. Each table uses the same
row labels. On a proper set of rows we can match entire restricted columns
bijectively, including every negative entry and all multiplicities.
The matching can depend on the omitted row. No single global matching works. -/
namespace Parity
open Rel Polarity
variable {n : Nat}
def parity : (k : Nat) → (Fin k → Bool) → Bool
  | 0, _ => false
  | n+1, f => xor (f 0) (parity n (fun i => f i.succ))
def flip (i : Fin n) (f : Fin n → Bool) (j : Fin n) := if j = i then !(f j) else f j
theorem twice (i : Fin n) (f : Fin n → Bool) : flip i (flip i f) = f := by
  funext j
  by_cases e : j = i <;> simp [flip,e]
theorem switches (i : Fin n) (f : Fin n → Bool) :
    parity n (flip i f) = !(parity n f) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      have e : (fun j : Fin n => flip 0 f j.succ) = fun j => f j.succ := by
        funext j; simp [flip, Fin.succ_ne_zero]
      rw [parity,parity,e]
      have h : flip 0 f 0 = !(f 0) := by simp [flip]
      rw [h]
      exact (show ∀ a b : Bool, xor (!a) b = !(xor a b) by decide) _ _
    | succ i =>
      have e : (fun j : Fin n => flip i.succ f j.succ) = flip i (fun j => f j.succ) := by
        funext j; simp [flip]
      have h : flip i.succ f 0 = f 0 := by simp [flip, Ne.symm (Fin.succ_ne_zero i)]
      rw [parity,parity,h,e,ih]
      exact (show ∀ a b : Bool, xor a (!b) = !(xor a b) by decide) _ _

abbrev Tests (k : Nat) (b : Bool) := {f : Fin k → Bool // parity k f = b}
def incidence (k : Nat) (b : Bool) : Arrow (Fin k) (Tests k b) :=
  ⟨fun p => p.2.val p.1 = true⟩
def matching (i : Fin n) (b : Bool) : Tests n b ≃ Tests n (!b) where
  toFun f := ⟨flip i f.val, by rw [switches,f.property]⟩
  invFun f := ⟨flip i f.val, by rw [switches,f.property,Bool.not_not]⟩
  left_inv f := Subtype.ext (twice i f.val)
  right_inv f := Subtype.ext (twice i f.val)
theorem proper (a : Rel (Fin n)) (i : Fin n) (gap : ¬ a.holds i) (b : Bool) :
    ∀ j, a.holds j → ∀ t : Tests n b,
      (incidence n b).holds (j,t) ↔ (incidence n (!b)).holds (j,matching i b t) := by
  intro j hj t
  have h : j ≠ i := fun e => gap (e ▸ hj)
  change t.val j = true ↔ flip i t.val j = true
  simp [flip,h]
def witnesses (a : Rel (Fin n)) (b : Bool) :=
  {t : Tests n b // (common (incidence n b) a).holds t}
def equal_counts (a : Rel (Fin n)) (i : Fin n) (gap : ¬ a.holds i) (b : Bool) :
    witnesses a b ≃ witnesses a (!b) where
  toFun t := ⟨matching i b t.val,fun j hj => (proper a i gap b j hj _).mp (t.property j hj)⟩
  invFun t := ⟨(matching i b).symm t.val,by
    intro j hj
    apply (proper a i gap b j hj _).mpr
    rw [Equiv.apply_symm_apply]
    exact t.property j hj⟩
  left_inv t := Subtype.ext ((matching i b).symm_apply_apply t.val)
  right_inv t := Subtype.ext ((matching i b).apply_symm_apply t.val)
def allBit (k : Nat) := parity k (fun _ => true)
theorem whole (k : Nat) (b : Bool) :
    (∃ t, (common (incidence k b) (allPoints (Fin k))).holds t) ↔ b = allBit k := by
  constructor
  · rintro ⟨t,h⟩
    have e : t.val = fun _ => true := funext fun j => h j True.intro
    exact t.property.symm.trans (congrArg (parity k) e)
  · rintro rfl
    exact ⟨⟨fun _ => true,rfl⟩,fun _ _ => rfl⟩
theorem no_global_match (k : Nat) :
    ¬ ∃ f : Tests k (allBit k) → Tests k (!(allBit k)),
      ∀ i t, (incidence k (allBit k)).holds (i,t) →
        (incidence k (!(allBit k))).holds (i,f t) := by
  rintro ⟨f,h⟩
  obtain ⟨t,m⟩ := (whole k (allBit k)).mpr rfl
  exact (Bool.not_eq_self _).mp ((whole k _).mp ⟨f t,fun i hi => h i t (m i hi)⟩)
end Parity

/-! ## V. The cost of changing the correspondence
A local match pairs columns within a view. If views cover every row and
use a common correspondence, all entries are recovered. When a restricted
column has only one possible continuation, overlap itself forces agreement. -/
namespace Views
open Rel Polarity
universe v w z
variable {X : Type u} {Y : Type v} {Z : Type w} {K : Type z}
variable (I : Arrow X Y) (J : Arrow X Z) (V : K → Rel X)
-- optional
def Covers := ∀ x, ∃ k, (V k).holds x
-- optional
def Matches (f : K → Y → Z) :=
  ∀ k x, (V k).holds x → ∀ y, I.holds (x,y) ↔ J.holds (x,f k y)
-- optional
def Resolves := ∀ k l a b, (∀ x, (V k).holds x → (V l).holds x →
  (J.holds (x,a) ↔ J.holds (x,b))) → a = b
theorem agree (h : Resolves J V) {f : K → Y → Z} (m : Matches I J V f) :
    ∀ k l y, f k y = f l y :=
  fun k l y => h k l _ _ fun x a b => (m k x a y).symm.trans (m l x b y)
theorem glue (c : Covers V) {f : K → Y → Z} (m : Matches I J V f)
    (h : ∀ k l y, f k y = f l y) (k : K) :
    ∀ x y, I.holds (x,y) ↔ J.holds (x,f k y) := by
  intro x y
  obtain ⟨l,p⟩ := c x
  rw [h k l y]
  exact m l x p y
theorem recover_closure (c : Covers V) (h : Resolves J V)
    {f : K → Y → Z} (m : Matches I J V f) (k : K)
    (onto : Function.Surjective (f k)) : close I = close J := by
  have e : I = Return.restrictTests J (f k) :=
    Rel.ext fun p => glue I J V c m (agree I J V h m) k p.1 p.2
  rw [e]
  exact funext (Return.duplicate_invariant J (f k) onto)
-- The obstruction also appears as a pair of tests the overlap cannot separate.
theorem ambiguity {f : K → Y → Z} (m : Matches I J V f) (k l : K) (y : Y)
    (d : f k y ≠ f l y) :
    ∃ a b, a ≠ b ∧ ∀ x, (V k).holds x → (V l).holds x →
      (J.holds (x,a) ↔ J.holds (x,b)) :=
  ⟨_,_,d,fun x p q => (m k x p y).symm.trans (m l x q y)⟩

open Parity
def skipRow {n : Nat} (i : Fin n) : Rel (Fin n) := ⟨fun j => j ≠ i⟩
theorem omit_covers (n : Nat) : Covers (@skipRow (n+2)) := by
  intro i
  by_cases h : i = 0
  · refine ⟨⟨1,by omega⟩,?_⟩
    subst i
    exact fun e => Nat.zero_ne_one (congrArg Fin.val e)
  · exact ⟨0,h⟩
theorem omit_matches (n : Nat) (b : Bool) :
    Matches (incidence n b) (incidence n (!b)) skipRow (fun i => matching i b) :=
  fun i => proper (skipRow i) i (fun h => h rfl) b
theorem forced_conflict (n : Nat) :
    ¬ ∀ k l : Fin (n+2), ∀ y, matching k (allBit (n+2)) y = matching l (allBit (n+2)) y := by
  intro a
  have g := glue _ _ _ (omit_covers n) (omit_matches _ (allBit (n+2))) a 0
  exact no_global_match _ ⟨_,fun i t => (g i t).mp⟩
end Views

/-! ## VI. An observer inside the carrier
A state can be both a source and a target of an interaction, including itself.
E specifies which interactions may be followed. Pull asks whether SOME
successor passes a test. We allow arbitrary meets, not just finite formulas.
This is an expressivity statement, with no promise of finite execution. -/
namespace Observer
open Rel Polarity
variable {X : Type u} (S : Set (Rel X))
def signatureAt (x : X) := meetR {p | p ∈ S ∧ p.holds x}
theorem signature_mem (c : Closed S) (x : X) : signatureAt S x ∈ S :=
  (c.2 _ (fun _ h => h.1)).2
theorem reads (c : Closed S) (x y : X) :
    (signatureAt S x).holds y ↔ Same S x y := by
  rw [← neg_closure_collapses S c.1 (classical_LEM S)]
  exact ⟨fun h p m k => h p ⟨m,k⟩,fun h p k => h p k.1 k.2⟩
def spread (a : Rel X) : Rel X := ⟨fun y => ∃ x, a.holds x ∧ Same S x y⟩
theorem spread_mem (c : Closed S) (a : Rel X) : spread S a ∈ S := by
  let F : Set (Rel X) := {p | ∃ x, a.holds x ∧ p = signatureAt S x}
  have e : spread S a = joinR F := by
    apply Rel.ext; intro y; constructor
    · rintro ⟨x,h,k⟩
      exact ⟨_,⟨x,h,rfl⟩,(reads S c x y).mpr k⟩
    · rintro ⟨p,⟨x,h,rfl⟩,k⟩
      exact ⟨x,h,(reads S c x y).mp k⟩
  rw [e]
  refine (c.2 F ?_).1
  rintro _ ⟨x,_,rfl⟩
  exact signature_mem S c x
def evaluation : Arrow X {p // p ∈ S} := ⟨fun q => q.2.val.holds q.1⟩
theorem closure_as_spread (c : Closed S) (a : Rel X) :
    close (evaluation S) a = spread S a := by
  apply Rel.ext; intro y; constructor
  · exact fun h => h ⟨_,spread_mem S c a⟩ (fun x k => ⟨x,k,(same_equiv S).refl x⟩)
  · rintro ⟨x,k,e⟩ p hp
    exact (e p.val p.property).mp (hp x k)
theorem expressive (c : Closed S) (a : Rel X) :
    a ∈ S ↔ ∀ x y, Same S x y → (a.holds x ↔ a.holds y) := by
  refine ⟨fun m _ _ e => e a m,?_⟩
  intro h
  have e : a = spread S a := by
    apply Rel.ext; intro x
    refine ⟨fun k => ⟨x,k,(same_equiv S).refl x⟩,?_⟩
    rintro ⟨y,k,b⟩
    exact (h y x b).mp k
  rw [e]; exact spread_mem S c a

variable (R : Set (Rel X)) (E : Set (Arrow X X))
-- optional. Keep the interaction family explicit.
def Stable (T : Set (Rel X)) := ∀ e ∈ E, ∀ p ∈ T, pull e p ∈ T
def modal : Set (Rel X) :=
  {p | ∀ T : Set (Rel X), (∀ q ∈ R, q ∈ T) → Closed T → Stable E T → p ∈ T}
theorem seed (p : Rel X) (m : p ∈ R) : p ∈ modal R E := fun _ h _ _ => h _ m
theorem stable : Stable E (modal R E) :=
  fun e he p hp T i c k => k e he p (hp T i c k)
theorem closed : Closed (modal R E) := by
  constructor
  · exact fun p hp T i c k => c.1 p (hp T i c k)
  · intro F h
    exact ⟨fun T i c k => (c.2 F (fun p m => h p m T i c k)).1,
      fun T i c k => (c.2 F (fun p m => h p m T i c k)).2⟩
theorem reset : modal (modal R E) E = modal R E :=
  Set.ext fun p => ⟨fun h => h _ (fun _ m => m) (closed R E) (stable R E),seed _ _ p⟩
theorem refines (x y : X) (h : Same (modal R E) x y) : Same R x y :=
  fun p m => h p (seed R E p m)

-- optional. B need only be symmetric. The greatest such relation is an equivalence.
def Follows (B : X → X → Prop) (x y : X) :=
  ∀ e ∈ E, ∀ z, e.holds (x,z) → ∃ w, e.holds (y,w) ∧ B z w
def Bisim (B : X → X → Prop) :=
  (∀ x y, B x y → B y x) ∧ ∀ x y, B x y → Same R x y ∧ Follows E B x y
theorem follows (x y : X) (h : Same (modal R E) x y) :
    Follows E (Same (modal R E)) x y := by
  intro e he z hz
  have c := closed R E
  have m := stable R E e he _ (signature_mem _ c z)
  obtain ⟨w,k,a⟩ := (h _ m).mp ⟨z,hz,(reads _ c z z).mpr ((same_equiv _).refl z)⟩
  exact ⟨w,k,(reads _ c z w).mp a⟩
theorem sound : Bisim R E (Same (modal R E)) :=
  ⟨fun _ _ => (same_equiv _).symm,fun x y h => ⟨refines R E x y h,follows R E x y h⟩⟩

def invariantTests (B : X → X → Prop) : Set (Rel X) :=
  {p | ∀ x y, B x y → (p.holds x ↔ p.holds y)}
theorem invariant_closed (B : X → X → Prop) : Closed (invariantTests B) := by
  constructor
  · exact fun p m x y h => not_congr (m x y h)
  · intro F f
    constructor
    · intro x y h
      constructor
      · rintro ⟨p,m,k⟩; exact ⟨p,m,(f p m x y h).mp k⟩
      · rintro ⟨p,m,k⟩; exact ⟨p,m,(f p m x y h).mpr k⟩
    · exact fun x y h => ⟨fun a p m => (f p m x y h).mp (a p m),
        fun a p m => (f p m x y h).mpr (a p m)⟩
theorem invariant_stable {B : X → X → Prop} (b : Bisim R E B) :
    Stable E (invariantTests B) := by
  intro e he p hp x y h
  constructor
  · rintro ⟨z,k,t⟩
    obtain ⟨w,l,d⟩ := (b.2 x y h).2 e he z k
    exact ⟨w,l,(hp z w d).mp t⟩
  · rintro ⟨w,k,t⟩
    obtain ⟨z,l,d⟩ := (b.2 y x (b.1 x y h)).2 e he w k
    exact ⟨z,l,(hp w z d).mp t⟩
theorem greatest {B : X → X → Prop} (b : Bisim R E B) (x y : X) (h : B x y) :
    Same (modal R E) x y := by
  intro p m
  exact m (invariantTests B) (fun q hq a d k => (b.2 a d k).1 q hq)
    (invariant_closed B) (invariant_stable R E b) x y h
theorem exact_limit (x y : X) :
    Same (modal R E) x y ↔ ∃ B, Bisim R E B ∧ B x y :=
  ⟨fun h => ⟨_,sound R E,h⟩,fun ⟨_,b,h⟩ => greatest R E b x y h⟩
theorem no_change_iff :
    (∀ x y, Same R x y → Same (modal R E) x y) ↔ Bisim R E (Same R) := by
  refine ⟨?_,fun h => greatest R E h⟩
  intro a
  refine ⟨fun _ _ => (same_equiv R).symm,?_⟩
  intro x y h
  refine ⟨h,?_⟩
  intro e he z hz
  obtain ⟨w,k,m⟩ := follows R E x y (a x y h) e he z hz
  exact ⟨w,k,refines R E z w m⟩
theorem observer_closure (a : Rel X) (y : X) :
    (close (evaluation (modal R E)) a).holds y ↔
      ∃ x, a.holds x ∧ ∃ B, Bisim R E B ∧ B x y := by
  rw [closure_as_spread _ (closed R E)]
  exact exists_congr fun x => and_congr Iff.rfl (exact_limit R E x y)
end Observer

/-! ## VII. No point labels. One relationship. What can re-entry notice?
Start with no tests. At each stage keep the old ones, allow one more
interaction, then close under Boolean operations and arbitrary combinations.
On the predecessor chain even finite tests recover the exact depth. On a
total graph these same operations cannot even identify a self-loop. -/
namespace Depth
open Rel Observer
variable {X : Type u}
def emptyTests (T : Type u) : Set (Rel T) := {_p | False}
def only (e : Arrow X X) : Set (Arrow X X) := {r | r = e}
def level (e : Arrow X X) : Nat → Set (Rel X)
  | 0 => uniform X
  | n+1 => modal {p | p ∈ level e n ∨ ∃ q ∈ level e n, p = pull e q} (emptyTests _)
theorem retain (e : Arrow X X) (n : Nat) (p : Rel X) (m : p ∈ level e n) :
    p ∈ level e (n+1) := by
  rw [level]; exact seed _ _ _ (.inl m)
theorem step (e : Arrow X X) (n : Nat) (p : Rel X) (m : p ∈ level e n) :
    pull e p ∈ level e (n+1) := by
  rw [level]; exact seed _ _ _ (.inr ⟨_,m,rfl⟩)
theorem included (e : Arrow X X) (n : Nat) (p : Rel X) (m : p ∈ level e n) :
    p ∈ modal (emptyTests X) (only e) := by
  induction n generalizing p with
  | zero =>
    apply (expressive _ (closed _ _) _).mpr
    rw [level] at m
    exact fun x y _ => m x y
  | succ n ih =>
    rw [level] at m
    refine m _ ?_ (closed _ _) (fun _ h => False.elim h)
    rintro q (k|⟨r,k,rfl⟩)
    · exact ih q k
    · exact stable _ (only e) e rfl _ (ih r k)
def down : Arrow Nat Nat := ⟨fun p => p.1 = p.2 + 1⟩
def pathTest (e : Arrow X X) : Nat → Rel X
  | 0 => allPoints _
  | n+1 => pull e (pathTest e n)
theorem path_mem (e : Arrow X X) (n : Nat) : pathTest e n ∈ level e n := by
  induction n with
  | zero => rw [level,pathTest]; exact fun _ _ => Iff.rfl
  | succ n ih => exact step e n _ ih
theorem reads_depth (n x : Nat) : (pathTest down n).holds x ↔ n ≤ x := by
  induction n generalizing x with
  | zero => exact ⟨fun _ => Nat.zero_le x,fun _ => True.intro⟩
  | succ n ih =>
    constructor
    · rintro ⟨y,k,h⟩
      change x = y + 1 at k
      rw [k]; exact Nat.succ_le_succ ((ih y).mp h)
    · intro h
      exact ⟨x-1,show x = x-1+1 by omega,(ih _).mpr (by omega)⟩
theorem finite_limit (n x y : Nat) (a : n ≤ x) (b : n ≤ y) :
    Same (level down n) x y := by
  induction n generalizing x y with
  | zero => rw [level]; exact fun _ h => h _ _
  | succ n ih =>
    rw [level]
    have t : ∀ p : Rel Nat, (p ∈ level down n ∨ ∃ q ∈ level down n, p = pull down q) →
        (p.holds x ↔ p.holds y) := by
      rintro p (k|⟨q,k,rfl⟩)
      · exact ih x y (by omega) (by omega) p k
      · constructor
        · rintro ⟨u,e,h⟩
          change x = u+1 at e
          exact ⟨y-1,show y = y-1+1 by omega,(ih u (y-1) (by omega) (by omega) q k).mp h⟩
        · rintro ⟨u,e,h⟩
          change y = u+1 at e
          exact ⟨x-1,show x = x-1+1 by omega,(ih u (x-1) (by omega) (by omega) q k).mp h⟩
    intro p hp
    let B : Nat → Nat → Prop := fun i j => i = x ∧ j = y
    exact hp (invariantTests B) (by
      rintro q m i j ⟨rfl,rfl⟩
      exact t q m) (invariant_closed _) (fun _ h => False.elim h) x y ⟨rfl,rfl⟩
theorem exact_scale (n x y : Nat) :
    Same (level down n) x y ↔ min x n = min y n := by
  constructor
  · intro h
    have keep : ∀ k : Nat, k ≤ n → pathTest down k ∈ level down n := by
      intro k a
      clear h
      induction a with
      | refl => exact path_mem _ _
      | step _ ih => exact retain _ _ _ ih
    have cut : ∀ k, k ≤ n → (k ≤ x ↔ k ≤ y) :=
      fun k hk => (reads_depth k x).symm.trans ((h _ (keep _ hk)).trans (reads_depth k y))
    have a := cut (min x n) (by omega)
    have b := cut (min y n) (by omega)
    omega
  · intro h
    by_cases e : x = y
    · subst y; exact (same_equiv _).refl _
    · exact finite_limit n x y (by omega) (by omega)
theorem delayed (n : Nat) :
    Same (level down n) n (n+1) ∧ ¬ Same (level down (n+1)) n (n+1) :=
  ⟨finite_limit _ _ _ (by omega) (by omega),fun h => by
    have k := (exact_scale _ _ _).mp h
    omega⟩
theorem determines : Yoneda (modal (emptyTests Nat) (only down)) := by
  intro x y h
  have e : ∀ k, k ≤ x ↔ k ≤ y := fun k =>
    (reads_depth k x).symm.trans ((h _ (included down k _ (path_mem _ _))).trans (reads_depth k y))
  exact Nat.le_antisymm ((e x).mp (Nat.le_refl _)) ((e y).mpr (Nat.le_refl _))

-- optional condition on the supplied connection
theorem serial (e : Arrow X X) (s : ∀ x, ∃ y, e.holds (x,y)) (x y : X) :
    Same (modal (emptyTests X) (only e)) x y := by
  refine greatest _ _ (B := fun _ _ => True) ?_ _ _ True.intro
  refine ⟨fun _ _ _ => True.intro,fun _ b _ => ⟨fun _ h => False.elim h,?_⟩⟩
  intro r m _ _
  change r = e at m; subst r
  obtain ⟨w,k⟩ := s b
  exact ⟨w,k,True.intro⟩
def loop : Arrow Bool Bool := ⟨fun p => p.2 = true⟩
def self (e : Arrow X X) : Rel X := ⟨fun x => e.holds (x,x)⟩
theorem blind_spot :
    (self loop).holds true ∧ ¬ (self loop).holds false ∧
      self loop ∉ modal (emptyTests Bool) (only loop) := by
  have h := serial loop (fun _ => ⟨true,rfl⟩) true false
  exact ⟨rfl,fun k => Bool.false_ne_true k,fun m => Bool.false_ne_true ((h _ m).mp rfl)⟩
theorem reverse_reveals :
    ¬ Same (modal (emptyTests Bool) {r | r = loop ∨ r = converse loop}) true false := by
  intro h
  let E : Set (Arrow Bool Bool) := {r | r = loop ∨ r = converse loop}
  have top : allPoints Bool ∈ modal (emptyTests Bool) E :=
    (expressive _ (closed _ _) _).mpr (fun _ _ _ => Iff.rfl)
  have test := stable _ E (converse loop) (.inr rfl) _ top
  obtain ⟨_,k,_⟩ := (h _ test).mp ⟨true,rfl,True.intro⟩
  exact Bool.false_ne_true k
end Depth

/-! ## VIII. Geometry from finite re-entry
At scale n the balls are the classes of states that agree through n steps.
Giving each level unit weight is optional. Changing the weights need not
change the partitions. No positions, angles or lengths enter level. -/
namespace Scale
open Rel Depth Observer
variable {X : Type u} (e : Arrow X X)
theorem coarser (n : Nat) {x y : X} (h : Same (level e (n+1)) x y) :
    Same (level e n) x y := fun p m => h p (retain e n p m)
def ball (n : Nat) (x : X) : Rel X := ⟨Same (level e n) x⟩
theorem nested (n : Nat) (x : X) : incl (ball e (n+1) x) (ball e n x) :=
  fun _ h => coarser e n h
theorem common_center (n : Nat) (x y z : X) (a : (ball e n x).holds z)
    (b : (ball e n y).holds z) : ball e n x = ball e n y := by
  have E := same_equiv (level e n)
  have k := E.trans a (E.symm b)
  exact Rel.ext fun _ => ⟨E.trans (E.symm k),E.trans k⟩

-- optional numeric readout. Count the scales at which the pair is split.
noncomputable def gap : Nat → X → X → Nat
  | 0, _, _ => 0
  | n+1, x, y => gap n x y + bit (¬ Same (level e (n+1)) x y)
theorem zero (n : Nat) (x y : X) : gap e n x y = 0 ↔ Same (level e n) x y := by
  induction n with
  | zero =>
    rw [level,gap]
    exact ⟨fun _ _ h => h x y,fun _ => rfl⟩
  | succ n ih =>
    rw [gap]
    constructor
    · intro h
      apply Classical.byContradiction
      intro k
      rw [bit_yes k] at h
      omega
    · intro h
      rw [ih.mpr (coarser e n h),bit_no (fun k => k h)]
theorem symmetric (n : Nat) (x y : X) : gap e n x y = gap e n y x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have E := same_equiv (level e (n+1))
    have h : Same (level e (n+1)) x y ↔ Same (level e (n+1)) y x :=
      ⟨E.symm,E.symm⟩
    rw [gap,gap,ih,h]
theorem ultra (n : Nat) (x y z : X) :
    gap e n x z ≤ max (gap e n x y) (gap e n y z) := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    by_cases a : Same (level e (n+1)) x y
    · rw [(zero e _ x y).mpr a,gap,gap]
      have E := same_equiv (level e (n+1))
      have p : Same (level e (n+1)) x z ↔ Same (level e (n+1)) y z :=
        ⟨E.trans (E.symm a),E.trans a⟩
      rw [p]
      have := (zero e _ x y).mpr (coarser e _ a)
      omega
    by_cases b : Same (level e (n+1)) y z
    · rw [(zero e _ y z).mpr b,gap,gap]
      have E := same_equiv (level e (n+1))
      have p : Same (level e (n+1)) x z ↔ Same (level e (n+1)) x y :=
        ⟨fun h => E.trans h (E.symm b),fun h => E.trans h b⟩
      rw [p]
      have := (zero e _ y z).mpr (coarser e _ b)
      omega
    rw [gap,gap,gap,bit_yes a,bit_yes b]
    by_cases c : Same (level e (n+1)) x z
    · rw [bit_no (fun k => k c)]; omega
    · rw [bit_yes c]; omega
theorem threshold (n k : Nat) (x y : X) (le : k ≤ n) :
    gap e n x y ≤ n-k ↔ Same (level e k) x y := by
  induction le with
  | refl => rw [Nat.sub_self,Nat.le_zero]; exact zero e k x y
  | @step m le ih =>
    rw [gap]
    by_cases h : Same (level e (m+1)) x y
    · rw [bit_no (fun z => z h), (zero e _ x y).mpr (coarser e _ h)]
      exact ⟨fun _ => ih.mp (by rw [(zero e _ x y).mpr (coarser e _ h)]; omega),
        fun _ => Nat.zero_le _⟩
    · rw [bit_yes h,← ih]
      change k ≤ m at le
      omega
theorem dimensionless (n k : Nat) (x : X) (le : k ≤ n) :
    ball e k x = ⟨fun y => gap e n x y ≤ n-k⟩ :=
  Rel.ext fun y => (threshold e n k x y le).symm
theorem graph_metric (n : Nat) :
    MetricLaw (graph (fun p : X × X => gap e n p.1 p.2)) ↔ Yoneda (level e n) := by
  constructor
  · rintro ⟨d,h,a,_,_⟩ x y m
    have b : (graph (fun p : X × X => gap e n p.1 p.2)).holds ((x,y),0) :=
      (zero e _ x y).mpr m
    rw [h] at b
    exact (a x y).mp b
  · intro h
    exact ⟨gap e n,rfl,fun x y => (zero e n x y).trans
      ⟨h x y,fun t => by cases t; exact (same_equiv _).refl _⟩,
      symmetric e n,fun x y z => by have := ultra e n x y z; omega⟩
end Scale

/-! ## IX. Relabeling and forgetting
Any permutation that preserves every entry of the interaction graph gives
a bisimulation when we start with no labels. Conversely, two states can
agree forever even if no such relabeling relates them. -/
namespace Symmetry
open Rel Depth Observer Polarity
variable {X : Type u} (e : Arrow X X)
-- optional
def Preserves (f : X ≃ X) := ∀ x y, e.holds (x,y) ↔ e.holds (f x,f y)
theorem invisible (f : X ≃ X) (h : Preserves e f) (x : X) :
    Same (modal (emptyTests X) (only e)) x (f x) := by
  let B := fun a b => f a = b ∨ f b = a
  refine greatest _ _ (B := B) ?_ _ _ (.inl rfl)
  refine ⟨fun _ _ k => Or.symm k,fun a b k => ⟨fun _ m => False.elim m,?_⟩⟩
  intro r m z hz
  change r = e at m; subst r
  rcases k with k|k
  · subst b; exact ⟨f z,(h _ _).mp hz,.inl rfl⟩
  · subst a
    obtain ⟨w,rfl⟩ := f.surjective z
    exact ⟨w,(h _ _).mpr hz,.inr rfl⟩
theorem stricter :
    Same (modal (emptyTests Bool) (only loop)) true false ∧
    ¬ ∃ f, Preserves loop f ∧ f true = false := by
  refine ⟨serial loop (fun _ => ⟨true,rfl⟩) _ _,?_⟩
  rintro ⟨f,m,d⟩
  have k := (m true true).mp rfl
  rw [d] at k
  exact Bool.false_ne_true k

-- Even the full closure operator, with its rows labeled, can forget a column name.
def diagonal : Arrow Bool Bool := IdR Bool
def swapped := Return.restrictTests diagonal Bool.not
theorem same_operator : close swapped = close diagonal :=
  funext (Return.duplicate_invariant diagonal Bool.not
    (fun b => ⟨!b,Bool.not_not b⟩))
theorem cannot_recover_label :
    ¬ ∃ D : (Rel Bool → Rel Bool) → Arrow Bool Bool,
      ∀ I : Arrow Bool Bool, D (close I) = I := by
  rintro ⟨D,h⟩
  have k := h swapped
  rw [same_operator,h] at k
  have m : diagonal.holds (true,true) := rfl
  rw [k] at m
  exact Bool.false_ne_true (Eq.symm (show true = false from m))
end Symmetry

/-! ## X. Joint observations and future behavior.
This section is independent of Beal's conjecture. The original Measurement
is existential. A complete record instead requires every reported test.
Sensor graphs may be partial or many-valued. -/
namespace Joint
open Rel
universe v w
variable {X : Type u} {I : Type v} {O : Type w}
variable (M : I → Arrow X O) (o : I → O)
def fiber (i : I) : Rel X := ⟨fun x => (M i).holds (x,o i)⟩
def tests : Set (Rel X) := {p | ∃ i, p = fiber M o i}
def admissible := meetR (tests M o)
theorem intersection (x : X) :
    (admissible M o).holds x ↔ ∀ i, (M i).holds (x,o i) := by
  refine ⟨fun h i => h _ ⟨i,rfl⟩,?_⟩
  rintro h _ ⟨i,rfl⟩
  exact h i
theorem inverse_images (f : I → X → O) (x : X) :
    (admissible (fun i => graph (f i)) o).holds x ↔ ∀ i, f i x = o i :=
  intersection _ _ _
theorem each_restricts (i : I) : incl (admissible M o) (fiber M o i) :=
  fun x h => (intersection M o x).mp h i
theorem shared_witness :
    (∃ x, (admissible M o).holds x) → ∀ i, ∃ x, (M i).holds (x,o i) :=
  fun ⟨x,h⟩ i => ⟨x,(intersection M o x).mp h i⟩
-- A single copied sensor. Both separate ranges are full, yet unequal
-- simultaneous readings are impossible. Independent coordinates allow them.
def copySensor (_i : Bool) : Arrow Bool Bool := graph id
def freeSensor (i : Bool) : Arrow (Bool → Bool) Bool := graph (fun x => x i)
theorem same_ranges (i b : Bool) :
    (∃ x, (copySensor i).holds (x,b)) ∧ (∃ y, (freeSensor i).holds (y,b)) :=
  ⟨⟨b,rfl⟩,⟨fun _ => b,rfl⟩⟩
theorem different_joint :
    (∃ y, (admissible freeSensor id).holds y) ∧ ¬ ∃ x, (admissible copySensor id).holds x := by
  refine ⟨⟨id,(intersection _ _ _).mpr (fun _ => rfl)⟩,?_⟩
  rintro ⟨x,h⟩
  have k : ∀ i : Bool, x = i := (intersection _ _ _).mp h
  exact Bool.false_ne_true ((k false).symm.trans (k true))
-- For any number of independent coordinates, one reading per coordinate
-- reduces a space of assignments to one, without enumerating assignments.
theorem pin (a x : I → O) :
    (admissible (fun i => graph (fun t : I → O => t i)) a).holds x ↔ x = a :=
  (inverse_images a (fun i t => t i) x).trans ⟨funext,fun e i => congrFun e i⟩
theorem strict_each (i j : I) (d : j ≠ i) (a : I → Bool) :
    ∃ x : I → Bool, x i = a i ∧
      ¬ (admissible (fun k => graph (fun t : I → Bool => t k)) a).holds x := by
  classical
  let x := fun k => if k = j then !(a k) else a k
  refine ⟨x,by simp [x,Ne.symm d],fun h => ?_⟩
  have k := congrFun ((pin a x).mp h) j
  simp [x] at k
end Joint

/-! ## XI. Exact reduction for deterministic input histories.
A transition function represents a total deterministic graph, an optional
constraint. All actions may be repeated. Equality of outcomes here means
agreement on the supplied tests, including after the empty history. -/
namespace Future
open Rel
universe v w
variable {X : Type u} {A : Type v} {C : Type w}
variable (R : Set (Rel X)) (T : A → X → X)
def run : List A → X → X
  | [], x => x
  | a::w, x => run w (T a x)
def probes : Set (Rel X) :=
  {p | ∃ w : List A, ∃ r ∈ R, p = pull (graph (run T w)) r}
def agree (x y : X) := ∀ w : List A, Same R (run T w x) (run T w y)
theorem eval (w : List A) (r : Rel X) (x : X) :
    (pull (graph (run T w)) r).holds x ↔ r.holds (run T w x) := by
  constructor
  · rintro ⟨y,h,k⟩
    change run T w x = y at h
    rw [h]; exact k
  · exact fun h => ⟨run T w x,rfl,h⟩
theorem profile (x y : X) : Same (probes R T) x y ↔ agree R T x y := by
  constructor
  · intro h w r m
    exact (eval T w r x).symm.trans ((h _ ⟨w,r,m,rfl⟩).trans (eval T w r y))
  · rintro h _ ⟨w,r,m,rfl⟩
    exact (eval T w r x).trans ((h w r m).trans (eval T w r y).symm)
theorem next {x y : X} (h : agree R T x y) (a : A) :
    agree R T (T a x) (T a y) := fun w => h (a::w)
abbrev Code := Point (probes R T)
def encode := point (probes R T)
theorem exact_merge (x y : X) : encode R T x = encode R T y ↔ agree R T x y :=
  ⟨fun e => (profile R T x y).mp (Quotient.exact e),
   fun h => Quotient.sound ((profile R T x y).mpr h)⟩
def update (a : A) : Code R T → Code R T :=
  Quotient.lift (fun x => encode R T (T a x)) (fun x y h =>
    (exact_merge R T _ _).mpr (next R T ((profile R T x y).mp h) a))
theorem commute (w : List A) (x : X) :
    run (update R T) w (encode R T x) = encode R T (run T w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => exact ih (T a x)
def readout (r : Rel X) : Rel (Code R T) := desc (probes R T) r
theorem replay (w : List A) (r : Rel X) (m : r ∈ R) (x : X) :
    (readout R T r).holds (run (update R T) w (encode R T x)) ↔ r.holds (run T w x) := by
  rw [commute]
  constructor
  · rintro ⟨z,h,k⟩
    exact (((exact_merge R T z _).mp h) [] r m).mp k
  · exact fun k => ⟨_,rfl,k⟩
-- Local exactness on the admissible set. No invariance of that set is assumed.
def safe (D : Rel X) (c : X → C) :=
  ∀ x y, D.holds x → D.holds y → c x = c y → agree R T x y
theorem factor (D : Rel X) (c : X → C) :
    safe R T D c ↔ ∃ f : {z : C // ∃ x, D.holds x ∧ c x = z} → Code R T,
      ∀ x (h : D.holds x), f ⟨c x,x,h,rfl⟩ = encode R T x := by
  constructor
  · intro s
    refine ⟨fun z => encode R T (Classical.choose z.property),?_⟩
    intro x h
    let z : {z : C // ∃ y, D.holds y ∧ c y = z} := ⟨c x,x,h,rfl⟩
    have k := Classical.choose_spec z.property
    exact (exact_merge R T _ _).mpr (s _ x k.1 h k.2)
  · rintro ⟨f,k⟩ x y hx hy e
    apply (exact_merge R T x y).mp
    rw [← k x hx,← k y hy]
    exact congrArg f (Subtype.ext e)
theorem one_code (D : Rel X) :
    safe R T D (fun _ => ()) ↔ ∀ x y, D.holds x → D.holds y → agree R T x y :=
  ⟨fun h x y a b => h x y a b rfl,fun h x y a b _ => h x y a b⟩
end Future

/-! ## XII. Hold the data fixed and change the dynamics.
The first two bits are measured, the third is hidden. -/
namespace Experiment
open Rel Joint Future
abbrev State := Bool × Bool × Bool
def sensors (i : Bool) : Arrow State Bool :=
  graph (fun x => if i then x.2.1 else x.1)
def D := admissible sensors (fun _ => false)
def visible : Rel State := ⟨fun x => x.1 = true⟩
def R : Set (Rel State) := {p | p = visible}
def stayStill (_ : Unit) (x : State) := x
def expose (_ : Unit) (x : State) : State := (x.2.2,x.2.1,x.1)
theorem data (x : State) : D.holds x ↔ x.1 = false ∧ x.2.1 = false := by
  rw [D,intersection]
  constructor
  · exact fun h => ⟨h false,h true⟩
  · intro h i; cases i
    · exact h.1
    · exact h.2
theorem current (x y : State) (a : D.holds x) (b : D.holds y) : Same R x y := by
  intro p m
  change p = visible at m
  subst p
  change x.1 = true ↔ y.1 = true
  rw [((data x).mp a).1,((data y).mp b).1]
theorem stationary (w : List Unit) (x : State) : run stayStill w x = x := by
  induction w with
  | nil => rfl
  | cons a w ih => exact ih
theorem can_merge : safe R stayStill D (fun _ => ()) := by
  intro x y a b _ w
  rw [stationary,stationary]
  exact current x y a b
theorem must_keep {C : Type} (c : State → C) (h : safe R expose D c)
    (x y : State) (a : D.holds x) (b : D.holds y) (e : c x = c y) : x = y := by
  have k : x.2.2 = true ↔ y.2.2 = true := h x y a b e [()] visible rfl
  have u := (data x).mp a
  have v := (data y).mp b
  refine Prod.ext (u.1.trans v.1.symm) (Prod.ext (u.2.trans v.2.symm) ?_)
  cases p : x.2.2 <;> cases q : y.2.2 <;> simp_all
theorem cannot_merge : ¬ safe R expose D (fun _ => ()) := by
  intro h
  have k := must_keep _ h (false,false,true) (false,false,false)
    ((data _).mpr ⟨rfl,rfl⟩) ((data _).mpr ⟨rfl,rfl⟩) rfl
  cases k
end Experiment

/-! ## XIII. Re-enter an interaction table.
Each state is also a possible input. The rule T is the functional presentation
of a single ternary relation op T. The initial probe is a typed feedback test.
This is one interpretation of relevance, not a uniquely selected objective.
The general search below accepts any Boolean readout for comparison. -/
namespace Discovery
open Rel Future
variable {X : Type u}
def feedback (m : Op X) : Rel X := ⟨fun x => m.holds (x,x,x)⟩
def tests (m : Op X) : Set (Rel X) := {r | r = feedback m}
def readSelf [DecidableEq X] (T : X → X → X) (x : X) : Bool := decide (T x x = x)
theorem reads [DecidableEq X] (T : X → X → X) (x : X) :
    readSelf T x = true ↔ (feedback (op T)).holds x := decide_eq_true_iff
theorem table_unique (T U : X → X → X) (e : op T = op U) : T = U := by
  funext a x
  have h : (op T).holds (a,x,T a x) := rfl
  rw [e] at h
  exact Eq.symm h

variable (T : X → X → X) (b : X → Bool)
def splitAt (x y : X) (w : List X) :=
  b (run T w x) ≠ b (run T w y)
def quiet (x y : X) := ∀ w, ¬ splitAt T b x y w
theorem feedback_exact [DecidableEq X] (x y : X) :
    quiet T (readSelf T) x y ↔ agree (tests (op T)) T x y := by
  constructor
  · intro h w r m
    change r = feedback (op T) at m
    subst r
    exact (reads T _).symm.trans ((Bool.eq_iff_iff.mp
      (Classical.byContradiction (h w))).trans (reads T _))
  · intro h w k
    exact k (Bool.eq_iff_iff.mpr ((reads T _).trans
      ((h w _ rfl).trans (reads T _).symm)))
theorem uniform_blind (c : Bool) (x y : X) : quiet T (fun _ => c) x y :=
  fun _ d => d rfl

-- Relevance of a first interaction, possibly visible only through a continuation.
def relevant (x y : X) : Rel X :=
  ⟨fun a => ∃ w, splitAt T b x y (a::w)⟩
theorem reenter (x y a : X) :
    (relevant T b x y).holds a ↔ ∃ w, splitAt T b (T a x) (T a y) w := Iff.rfl
theorem unfold_quiet (x y : X) :
    quiet T b x y ↔ b x = b y ∧ ∀ a, quiet T b (T a x) (T a y) := by
  constructor
  · exact fun h => ⟨Classical.byContradiction (h []),fun a w => h (a::w)⟩
  · rintro ⟨h,k⟩ (_|⟨a,w⟩)
    · exact fun d => d h
    · exact k a w

-- Executable search reads T locally. No words, labels of useful actions,
-- distinguishing targets, or proofs of the answer are supplied.
variable [DecidableEq X]
def scan (xs : List X) : Nat → X → X → Option (List X)
  | 0, x, y => if b x = b y then none else some []
  | n+1, x, y => if b x = b y then
      if x = y then none else xs.findSome? (fun a => (scan xs n (T a x) (T a y)).map (a :: ·))
    else some []

theorem returned (xs : List X) (n : Nat) (x y : X) (w : List X)
    (h : scan T b xs n x y = some w) : splitAt T b x y w ∧ w.length ≤ n := by
  induction n generalizing x y w with
  | zero =>
    rw [scan] at h
    split at h
    · cases h
    · rename_i d; cases h; exact ⟨d,Nat.le_refl _⟩
  | succ n ih =>
    rw [scan] at h
    split at h
    · split at h
      · cases h
      obtain ⟨_,a,_,_,m,_⟩ := List.findSome?_eq_some_iff.mp h
      obtain ⟨v,k,rfl⟩ := Option.map_eq_some_iff.mp m
      have z := ih _ _ _ k
      exact ⟨z.1,Nat.succ_le_succ z.2⟩
    · rename_i d; cases h; exact ⟨d,Nat.zero_le _⟩

-- optional. The enumerated carrier must cover all allowed interactions.
theorem none_bounded (xs : List X) (covers : ∀ a, a ∈ xs) (n : Nat) (x y : X)
    (h : scan T b xs n x y = none) (w : List X) (l : w.length ≤ n) :
    ¬ splitAt T b x y w := by
  induction n generalizing x y w with
  | zero =>
    cases w with
    | nil =>
      rw [scan] at h
      split at h
      · rename_i e; exact fun k => k e
      · cases h
    | cons => cases l
  | succ n ih =>
    rw [scan] at h
    split at h
    · rename_i e
      split at h
      · subst y; exact fun k => k rfl
      cases w with
      | nil => exact fun k => k e
      | cons a w =>
        have k := List.findSome?_eq_none_iff.mp h a (covers a)
        apply ih (T a x) (T a y) _ w (Nat.le_of_succ_le_succ l)
        simpa using k
    · cases h

def minimal (x y : X) (w : List X) :=
  splitAt T b x y w ∧ ∀ v, splitAt T b x y v → w.length ≤ v.length
omit [DecidableEq X] in
theorem shortest (x y : X) (h : ∃ w, splitAt T b x y w) : ∃ w, minimal T b x y w := by
  classical
  have k : ∃ n, ∃ w, splitAt T b x y w ∧ w.length = n :=
    h.elim fun w d => ⟨_,w,d,rfl⟩
  obtain ⟨w,d,m⟩ := Nat.find_spec k
  exact ⟨w,d,fun v hv => m.symm ▸ (Nat.find_min' k ⟨v,hv,rfl⟩)⟩
omit [DecidableEq X] in
theorem tail_minimal (x y a : X) (w : List X) (h : minimal T b x y (a::w)) :
    minimal T b (T a x) (T a y) w :=
  ⟨h.1,fun v k => Nat.le_of_succ_le_succ (h.2 (a::v) k)⟩

-- Successive suffixes of a shortest witness require distinct state pairs.
omit [DecidableEq X] in
theorem length_bound (w : List X) (x y : X) (h : minimal T b x y w)
    (L : List (X × X))
    (covers : ∀ u v t, minimal T b u v t → t.length ≤ w.length → (u,v) ∈ L) :
    w.length < L.length := by
  classical
  induction w generalizing x y L with
  | nil => exact List.length_pos_of_mem (covers x y [] h (Nat.le_refl _))
  | cons a w ih =>
    have m := covers x y (a::w) h (Nat.le_refl _)
    have k : w.length < (L.erase (x,y)).length := by
      apply ih _ _ (tail_minimal T b x y a w h)
      intro u v t d l
      have e : (u,v) ≠ (x,y) := by
        rintro z
        cases z
        have q := h.2 t d.1
        simp only [List.length_cons] at q
        omega
      exact (List.mem_erase_of_ne e).mpr (covers u v t d (Nat.le.step l))
    rw [List.length_erase_of_mem m] at k
    simp only [List.length_cons]
    omega
def pairs (xs : List X) := xs.flatMap fun x => xs.map fun y => (x,y)
def discover (xs : List X) (x y : X) := scan T b xs (pairs xs).length x y
theorem complete (xs : List X) (covers : ∀ a, a ∈ xs) (x y : X) :
    discover T b xs x y = none ↔ quiet T b x y := by
  constructor
  · intro h w d
    obtain ⟨v,k⟩ := shortest T b x y ⟨w,d⟩
    have l := length_bound T b v x y k (pairs xs) (fun u z _ _ _ =>
      List.mem_flatMap.mpr ⟨u,covers u,List.mem_map.mpr ⟨z,covers z,rfl⟩⟩)
    exact none_bounded T b xs covers _ x y h v l.le k.1
  · intro h
    cases m : discover T b xs x y with
    | none => rfl
    | some w => exact False.elim (h w (returned T b xs _ x y w m).1)
end Discovery

/-! ## XIV. Extract all useful first inputs, then check the answer against
the original Future encoding. A useful input can start an experiment which
distinguishes this pair. It need not be indispensable to every experiment. -/
namespace Discovery
open Rel Future
variable {X : Type u} (T : X → X → X) (b : X → Bool)
variable [DecidableEq X]
def firstInputs (xs : List X) (x y : X) :=
  xs.filter (fun a => (discover T b xs (T a x) (T a y)).isSome)
theorem exact_inputs (xs : List X) (covers : ∀ a, a ∈ xs) (x y a : X) :
    a ∈ firstInputs T b xs x y ↔ (relevant T b x y).holds a := by
  rw [firstInputs,List.mem_filter,reenter]
  constructor
  · rintro ⟨_,k⟩
    cases m : discover T b xs (T a x) (T a y) with
    | none => rw [m] at k; cases k
    | some v => exact ⟨v,(returned T b xs _ _ _ _ m).1⟩
  · rintro ⟨w,h⟩
    refine ⟨covers a,?_⟩
    cases m : discover T b xs (T a x) (T a y) with
    | none => exact False.elim ((complete T b xs covers _ _).mp m w h)
    | some => rfl

def inspect (xs : List X) := discover T (readSelf T) xs
theorem discovered_code (xs : List X) (covers : ∀ a, a ∈ xs) (x y : X) :
    inspect T xs x y = none ↔
      encode (tests (op T)) T x = encode (tests (op T)) T y :=
  (complete _ _ xs covers x y).trans
    ((feedback_exact T x y).trans (exact_merge _ _ x y).symm)
theorem discovered_relation (xs : List X) (covers : ∀ a, a ∈ xs) (x y a : X) :
    a ∈ firstInputs T (readSelf T) xs x y ↔
      encode (tests (op T)) T (T a x) ≠ encode (tests (op T)) T (T a y) := by
  rw [exact_inputs T _ xs covers,reenter,Ne,exact_merge,← feedback_exact]
  exact ⟨fun ⟨w,d⟩ h => h w d,fun k => Classical.byContradiction
    (fun n => k (fun w d => n ⟨w,d⟩))⟩
-- Permuting the enumeration may change which witness is returned.
theorem intrinsic (xs ys : List X) (sx : ∀ a, a ∈ xs) (sy : ∀ a, a ∈ ys)
    (x y a : X) : a ∈ firstInputs T b xs x y ↔ a ∈ firstInputs T b ys x y :=
  (exact_inputs T b xs sx x y a).trans (exact_inputs T b ys sy x y a).symm
end Discovery

/-! ## XV. The unknown table becomes the object under observation.
A ledger is a relation on paired queries and replies. Completions are ALL
total deterministic tables compatible with it. A query is informative here
if it distinguishes two compatible tables that disagree about the target.
A single reply can leave other disagreements. -/
namespace Ledger
open Rel Discovery
abbrev World (X : Type u) := X → X → X
abbrev Book (X : Type u) := Rel ((X × X) × X)
variable {X : Type u} (L : Book X) (P : Rel (World X))
def fits : Rel (World X) := ⟨fun T => ∀ a x z, L.holds ((a,x),z) → T a x = z⟩
def live (v : Prop) := ∃ T, (fits L).holds T ∧ (P.holds T ↔ v)
def unresolved := live L P True ∧ live L P False
def determined := ∃ T, (fits L).holds T ∧
  ∀ U, (fits L).holds U → (P.holds T ↔ P.holds U)
def query : Rel (X × X) := ⟨fun q => ∃ T U,
  (fits L).holds T ∧ (fits L).holds U ∧ P.holds T ∧ ¬ P.holds U ∧
  T q.1 q.2 ≠ U q.1 q.2⟩
theorem reenter_ambiguity : unresolved L P ↔ ∃ q, (query L P).holds q := by
  constructor
  · rintro ⟨⟨T,h,a⟩,U,k,b⟩
    have p := a.mpr True.intro
    have n : ¬ P.holds U := b.mp
    apply Classical.byContradiction
    intro d
    have e : T = U := by
      funext i x
      exact Classical.byContradiction (fun z => d ⟨(i,x),T,U,h,k,p,n,z⟩)
    exact n (e ▸ p)
  · rintro ⟨_,T,U,h,k,p,n,_⟩
    exact ⟨⟨T,h,iff_true_intro p⟩,U,k,iff_false_intro n⟩
def known : Rel (X × X) := ⟨fun q => ∃ z, L.holds (q,z)⟩
theorem fresh (q : X × X) (h : (query L P).holds q) : ¬ (known L).holds q := by
  obtain ⟨T,U,t,u,_,_,d⟩ := h
  rintro ⟨z,k⟩
  exact d ((t _ _ _ k).trans (u _ _ _ k).symm)
theorem classified (consistent : ∃ T, (fits L).holds T) :
    determined L P ↔ ¬ unresolved L P := by
  constructor
  · rintro ⟨T,_,h⟩ k
    obtain ⟨_,U,V,u,v,p,n,_⟩ := (reenter_ambiguity L P).mp k
    exact n ((h V v).mp ((h U u).mpr p))
  · intro h
    obtain ⟨T,m⟩ := consistent
    refine ⟨T,m,fun U k => ?_⟩
    constructor
    · exact fun p => Classical.byContradiction fun n =>
        h ⟨⟨T,m,iff_true_intro p⟩,U,k,iff_false_intro n⟩
    · exact fun p => Classical.byContradiction fun n =>
        h ⟨⟨U,k,iff_true_intro p⟩,T,m,iff_false_intro n⟩
def record (q : X × X) (z : X) : Book X := join L (single (q,z))
theorem update (q : X × X) (z : X) (T : World X) :
    (fits (record L q z)).holds T ↔ (fits L).holds T ∧ T q.1 q.2 = z := by
  constructor
  · exact fun h => ⟨fun a x y k => h a x y (.inl k),h _ _ _ (.inr rfl)⟩
  · rintro ⟨h,e⟩ a x y (m|m)
    · exact h a x y m
    · change ((a,x),y) = (q,z) at m
      cases m
      exact e
theorem progress (q : X × X) (h : (query L P).holds q) (W : World X)
    (real : (fits L).holds W) :
    (fits (record L q (W q.1 q.2))).holds W ∧
      ∃ U, (fits L).holds U ∧ ¬ (fits (record L q (W q.1 q.2))).holds U := by
  refine ⟨(update L q _ W).mpr ⟨real,rfl⟩,?_⟩
  obtain ⟨T,U,t,u,_,_,d⟩ := h
  by_cases e : T q.1 q.2 = W q.1 q.2
  · exact ⟨U,u,fun k => d (e.trans ((update L q _ U).mp k).2.symm)⟩
  · exact ⟨T,t,fun k => e ((update L q _ T).mp k).2⟩

-- One changed cell alone must be enough in some consistent context.
def pivotal : Rel (X × X) := ⟨fun q => ∃ T U,
    (fits L).holds T ∧ (fits L).holds U ∧ P.holds T ∧ ¬ P.holds U ∧
    ∀ a x, (a,x) ≠ q → T a x = U a x⟩
theorem pivotal_query {q : X × X} (h : (pivotal L P).holds q) :
    (query L P).holds q := by
  obtain ⟨T,U,t,u,p,n,k⟩ := h
  refine ⟨T,U,t,u,p,n,fun e => ?_⟩
  have z : T = U := by
    funext a x
    by_cases m : (a,x) = q
    · subst q; exact e
    · exact k a x m
  exact n (z ▸ p)

-- Hybrid tables are legitimate precisely because the only constraints
-- on unknown cells here are the recorded input/output observations.
theorem bridge (qs : List (X × X)) (T U : World X)
    (t : (fits L).holds T) (u : (fits L).holds U) (p : P.holds T) (n : ¬ P.holds U)
    (d : ∀ a x, T a x ≠ U a x → (a,x) ∈ qs) :
    ∃ q, (pivotal L P).holds q := by
  classical
  induction qs generalizing T with
  | nil =>
    have e : T = U := by
      funext a x
      exact Classical.byContradiction (fun k => List.not_mem_nil (d a x k))
    exact False.elim (n (e ▸ p))
  | cons q qs ih =>
    let V : World X := fun a x => if (a,x) = q then U a x else T a x
    have v : (fits L).holds V := by
      intro a x z h
      dsimp [V]
      split
      · exact u _ _ _ h
      · exact t _ _ _ h
    by_cases m : P.holds V
    · apply ih V v m
      intro a x k
      by_cases e : (a,x) = q
      · exact False.elim (k (if_pos e))
      · exact (List.mem_cons.mp (d a x (fun l => k ((if_neg e).trans l)))).resolve_left e
    · exact ⟨q,T,V,t,v,p,m,fun a x k => (if_neg k).symm⟩
theorem derives_cell (qs : List (X × X))
    (cover : ∀ q, ¬ (known L).holds q → q ∈ qs) :
    unresolved L P ↔ ∃ q, (pivotal L P).holds q := by
  constructor
  · rintro ⟨⟨T,t,p⟩,U,u,n⟩
    exact bridge L P qs T U t u (p.mpr True.intro) n.mp
      (fun a x k => cover (a,x) (fun ⟨z,h⟩ => k ((t _ _ _ h).trans (u _ _ _ h).symm)))
  · rintro ⟨q,h⟩
    exact (reenter_ambiguity L P).mpr ⟨q,pivotal_query L P h⟩

-- A pair of rivals may differ on an irrelevant cell. This weaker rule fails.
theorem spurious : ∃ (L : Book Bool) (P : Rel (World Bool)) (q : Bool × Bool),
    (query L P).holds q ∧ ¬ (pivotal L P).holds q := by
  let P : Rel (World Bool) := ⟨fun T => T false false = true⟩
  have h : ∀ T : World Bool, (fits (bot _) : Rel (World Bool)).holds T :=
    fun _ _ _ _ k => False.elim k
  refine ⟨bot _,P,(true,true),⟨fun _ _ => true,fun _ _ => false,h _,h _,rfl,
    Bool.false_ne_true,Ne.symm Bool.false_ne_true⟩,?_⟩
  rintro ⟨T,U,_,_,p,n,e⟩
  exact n ((e false false (by decide)).symm.trans p)

-- The entire discovery trajectory is again a relation, on ledgers.
def learn (P : Rel (World X)) (W : World X) : Arrow (Book X) (Book X) :=
  ⟨fun z => ∃ q, (pivotal z.1 P).holds q ∧ z.2 = record z.1 q (W q.1 q.2)⟩
theorem retained (W : World X) (real : (fits L).holds W) (K : Book X)
    (p : (reach (learn P W)).holds (L,K)) : (fits K).holds W := by
  refine p ⟨fun B => (fits B).holds W⟩ real ?_
  rintro B C h ⟨q,m,e⟩
  change C = record B q (W q.1 q.2) at e
  rw [e]
  exact (progress B P q (pivotal_query B P m) W h).1

-- optional finite coverage. Every conflicting pair yields a fresh question.
-- Existence of a resolving path alone is not an executable selection oracle.
theorem resolves (W : World X) (real : (fits L).holds W) (qs : List (X × X))
    (cover : ∀ q, ¬ (known L).holds q → q ∈ qs) :
    ∃ K, (reach (learn P W)).holds (L,K) ∧ determined K P := by
  classical
  suffices step : ∀ n : Nat, ∀ (B : Book X), (fits B).holds W → ∀ Q : List (X × X),
      Q.length = n → (∀ q, ¬ (known B).holds q → q ∈ Q) →
      ∃ K, (reach (learn P W)).holds (B,K) ∧ determined K P from
    step _ L real qs rfl cover
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro L real qs len cover
    by_cases h : unresolved L P
    · obtain ⟨q,m⟩ := (derives_cell L P qs cover).mp h
      have mem := cover q (fresh L P q (pivotal_query L P m))
      let B := record L q (W q.1 q.2)
      have next : (reach (learn P W)).holds (L,B) :=
        advance (stay _ _) ⟨q,m,rfl⟩
      have sub : ∀ r, ¬ (known B).holds r → r ∈ qs.erase q := by
        intro r n
        have d : r ≠ q := by
          rintro rfl
          exact n ⟨_,.inr rfl⟩
        exact (List.mem_erase_of_ne d).mpr (cover r (fun ⟨z,k⟩ => n ⟨z,.inl k⟩))
      have small : (qs.erase q).length < qs.length := by
        rw [List.length_erase_of_mem mem]
        have := List.length_pos_of_mem mem
        omega
      obtain ⟨K,k,p⟩ := ih _ (len ▸ small) B (retained L P W real _ next) (qs.erase q) rfl sub
      exact ⟨K,chain next k,p⟩
    · exact ⟨L,stay _ _,(classified L P ⟨W,real⟩).mpr h⟩
def merge [DecidableEq X] (x y : X) : Rel (World X) :=
  ⟨fun T => quiet T (readSelf T) x y⟩
def matters [DecidableEq X] (x y a : X) : Rel (World X) :=
  ⟨fun T => (relevant T (readSelf T) x y).holds a⟩
end Ledger

/-! ## XVI. No unconditional guarantee from finitely many entries.
The two worlds have identical self-tests everywhere. Even inspecting any
finite set of complete rows cannot certify that states 1 and 2 may merge.
Row n has a single exceptional response. -/
namespace OpenWorld
open Ledger Discovery
def base : World Nat := fun _ _ => 0
def hidden (n : Nat) : World Nat :=
  fun a x => if a = n ∧ x = 1 then 1 else 0
theorem identical_self (n : Nat) (g : 2 < n) :
    readSelf (hidden n) = readSelf base := by
  funext x
  by_cases e : x = n ∧ x = 1
  · omega
  · simp [readSelf,hidden,base,e]
theorem base_safe : (merge 1 2).holds base := by
  intro w d
  cases w with
  | nil => exact d rfl
  | cons a w => exact d rfl
theorem hidden_split (n : Nat) (g : 2 < n) :
    (matters 1 2 n).holds (hidden n) ∧ ¬ (merge 1 2).holds (hidden n) := by
  have k : splitAt (hidden n) (readSelf (hidden n)) 1 2 [n] := by
    rw [identical_self n g]
    simp [splitAt,Future.run,readSelf,hidden,base]
  exact ⟨⟨[],k⟩,fun h => h [n] k⟩
def logZero (k : Nat) : Book Nat :=
  ⟨fun r => r.1.1 ≤ k ∧ r.2 = 0⟩
theorem forever_open (k : Nat) :
    unresolved (logZero k) (merge 1 2) ∧
    ∃ q, (pivotal (logZero k) (merge 1 2)).holds q ∧ k < q.1 := by
  let n := k + 3
  have f : (fits (logZero k)).holds base := fun _ _ _ h => h.2.symm
  have e : (fits (logZero k)).holds (hidden n) := by
    intro a x z h
    have d : a ≠ n := by have t : a ≤ k := h.1; omega
    exact (if_neg (fun m => d m.1)).trans h.2.symm
  have p : (pivotal (logZero k) (merge 1 2)).holds (n,1) := by
    refine ⟨base,hidden n,f,e,base_safe,(hidden_split n (by omega)).2,?_⟩
    intro a x m
    exact (if_neg (fun h => m (Prod.ext h.1 h.2))).symm
  exact ⟨(reenter_ambiguity _ _).mpr ⟨_,pivotal_query _ _ p⟩,⟨(n,1),p,show k < n by omega⟩⟩

-- Local finite dependence at the constant table. The observed rows can
-- depend on replies. Any completed finite dialogue there has a largest row.
def finiteAtBase (D : Rel (World Nat)) :=
  ∃ k : Nat, ∀ T : World Nat, (∀ a, a ≤ k → ∀ x, T a x = base a x) →
    readSelf T = readSelf base → (D.holds T ↔ D.holds base)
theorem no_universal_decider (D : Rel (World Nat)) (f : finiteAtBase D) :
    ¬ ∀ T, D.holds T ↔ (merge 1 2).holds T := by
  intro correct
  obtain ⟨k,h⟩ := f
  let n := k + 3
  have e : ∀ a, a ≤ k → ∀ x, hidden n a x = base a x :=
    fun a m _ => if_neg (fun h => (show a ≠ n by omega) h.1)
  have d := (h (hidden n) e (identical_self n (by omega))).mpr
    ((correct base).mpr base_safe)
  exact (hidden_split n (by omega)).2 ((correct _).mp d)
end OpenWorld

/-! ## XVII. A delayed split. No test is supplied to inspect. -/
namespace ExampleRun
open Discovery
abbrev State := Fin 4
def table (a x : State) : State :=
  if a = 0 then (if x = 1 then 3 else if x = 0 then 0 else 2)
  else if a = 1 then (if x = 3 then 0 else 2) else 0
def states : List State := [0,1,2,3]
theorem covered : ∀ a : State, a ∈ states := by decide
theorem now : readSelf table 1 = readSelf table 2 := rfl
theorem all_single_steps :
    ∀ a : State, readSelf table (table a 1) = readSelf table (table a 2) := by decide
theorem found : inspect table states 1 2 = some [0,1] := by decide
theorem only_first : firstInputs table (readSelf table) states 1 2 = [0] := by decide
theorem unique_start (a : State) :
    (relevant table (readSelf table) 1 2).holds a ↔ a = 0 := by
  rw [← exact_inputs table _ states covered,only_first]
  simp
theorem missing : inspect table [1,2,3] 1 2 = none := by decide
end ExampleRun

/-! ## XVIII. Executable questions from uncertainty.
Start with a table agreeing with the records. Entries in the gap list may
have arbitrary placeholders. Enumerate completions, then look for a change
of verdict under a one-cell perturbation. This is a finite reference
implementation, with no efficiency assumption. -/
namespace Active
open Discovery Ledger Rel
variable {X : Type u} [DecidableEq X]
def write (T : World X) (q : X × X) (z : X) : World X :=
  fun a x => if (a,x) = q then z else T a x
def fill (xs : List X) (T : World X) : List (X × X) → List (World X)
  | [] => [T]
  | q::qs => (fill xs T qs).flatMap fun U => xs.map (fun z => write U q z)
theorem fill_iff (xs : List X) (sx : ∀ x, x ∈ xs) (T : World X)
    (qs : List (X × X)) (U : World X) :
    U ∈ fill xs T qs ↔ ∀ a x, (a,x) ∉ qs → U a x = T a x := by
  induction qs generalizing U with
  | nil =>
    rw [fill,List.mem_singleton]
    exact ⟨fun e a x _ => by rw [e],fun h => funext fun a => funext fun x => h a x (by simp)⟩
  | cons q qs ih =>
    rw [fill,List.mem_flatMap]
    constructor
    · rintro ⟨V,h,k⟩ a x d
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp k
      have m : (a,x) ≠ q := fun e => d (List.mem_cons.mpr (.inl e))
      exact (show write V q z a x = V a x from if_neg m).trans
        ((ih V).mp h a x (fun p => d (List.mem_cons.mpr (.inr p))))
    · intro h
      let V := write U q (T q.1 q.2)
      refine ⟨V,(ih V).mpr ?_,List.mem_map.mpr ⟨U q.1 q.2,sx _,?_⟩⟩
      · intro a x k
        by_cases e : (a,x) = q
        · subst q; exact if_pos rfl
        · exact (show V a x = U a x from if_neg e).trans
            (h a x (fun p => (List.mem_cons.mp p).elim e k))
      · funext a x
        by_cases e : (a,x) = q
        · subst q; exact if_pos rfl
        · simp [write,V,e]

variable (xs : List X) (T : World X) (qs : List (X × X)) (L : Book X)
theorem completions (sx : ∀ x, x ∈ xs) (t : (fits L).holds T)
    (gaps : ∀ q, q ∈ qs ↔ ¬ (known L).holds q) (U : World X) :
    U ∈ fill xs T qs ↔ (fits L).holds U := by
  rw [fill_iff xs sx]
  constructor
  · intro h a x z m
    exact (h a x (fun k => (gaps _).mp k ⟨z,m⟩)).trans (t a x z m)
  · intro h a x m
    have kn : (known L).holds (a,x) := Classical.byContradiction (fun n => m ((gaps _).mpr n))
    obtain ⟨z,k⟩ := kn
    exact (h _ _ _ k).trans (t _ _ _ k).symm

-- Yes/no verdicts are Boolean presentations of relations.
def ask (verdict : World X → Bool) : List (X × X) :=
  qs.filter fun q => (fill xs T qs).any fun U =>
    verdict U && xs.any fun z => !(verdict (write U q z))

theorem ask_exact (sx : ∀ x, x ∈ xs) (t : (fits L).holds T)
    (gaps : ∀ q, q ∈ qs ↔ ¬ (known L).holds q) (f : World X → Bool)
    (P : Rel (World X)) (correct : ∀ U, f U = true ↔ P.holds U) (q : X × X) :
    q ∈ ask xs T qs f ↔ (pivotal L P).holds q := by
  rw [ask,List.mem_filter,List.any_eq_true]
  constructor
  · rintro ⟨m,U,u,k⟩
    obtain ⟨p,n⟩ := Bool.and_eq_true_iff.mp k
    obtain ⟨z,_,d⟩ := List.any_eq_true.mp n
    have fit := (completions xs T qs L sx t gaps U).mp u
    refine ⟨U,write U q z,fit,?_,(correct U).mp p,?_,fun _ _ e => (if_neg e).symm⟩
    · intro a x y h
      have ne : (a,x) ≠ q := by
        rintro rfl
        exact (gaps _).mp m ⟨y,h⟩
      exact (show write U q z a x = U a x from if_neg ne).trans (fit _ _ _ h)
    · intro h
      rw [(correct _).mpr h] at d
      cases d
  · intro k
    have mem := (gaps q).mpr (fresh L P q (pivotal_query L P k))
    obtain ⟨U,V,u,_,p,n,h⟩ := k
    refine ⟨mem,U,(completions xs T qs L sx t gaps U).mpr u,
      Bool.and_eq_true_iff.mpr ⟨(correct _).mpr p,List.any_eq_true.mpr ⟨V q.1 q.2,sx _,?_⟩⟩⟩
    have eq : write U q (V q.1 q.2) = V := by
      funext a x
      by_cases d : (a,x) = q
      · subst q; exact if_pos rfl
      · exact (show write U q _ a x = U a x from if_neg d).trans (h a x d)
    rw [eq]
    cases e : f V with
    | false => rfl
    | true => exact False.elim (n ((correct _).mp e))

def askMerge (x y : X) := ask xs T qs (fun U => (inspect U xs x y).isNone)
theorem ask_merge_exact (sx : ∀ x, x ∈ xs) (t : (fits L).holds T)
    (gaps : ∀ q, q ∈ qs ↔ ¬ (known L).holds q) (x y : X) (q : X × X) :
    q ∈ askMerge xs T qs x y ↔ (pivotal L (merge x y)).holds q :=
  ask_exact xs T qs L sx t gaps _ _ (fun U =>
    Option.isNone_iff_eq_none.trans (complete U _ xs sx x y)) q

theorem stop_iff (sx : ∀ x, x ∈ xs) (t : (fits L).holds T)
    (gaps : ∀ q, q ∈ qs ↔ ¬ (known L).holds q) (x y : X) :
    askMerge xs T qs x y = [] ↔ determined L (merge x y) := by
  rw [classified L _ ⟨T,t⟩, derives_cell L _ qs (fun q => (gaps q).mpr)]
  constructor
  · rintro e ⟨q,h⟩
    have m := (ask_merge_exact xs T qs L sx t gaps x y q).mpr h
    rw [e] at m; cases m
  · intro k
    cases e : askMerge xs T qs x y with
    | nil => rfl
    | cons a as =>
      exact False.elim (k ⟨a,(ask_merge_exact xs T qs L sx t gaps x y a).mp
        (by rw [e]; exact List.mem_cons_self)⟩)
end Active

namespace ExampleRun
open Ledger Active Discovery
-- The two entries below are intentionally blank. The supplied placeholder
-- at (0,1) sends 1 to 2, hiding the distinguishing continuation.
def gaps : List (State × State) := [(0,1),(3,0)]
def partialTable := write table (0,1) 2
def partialBook : Book State := ⟨fun z => z.1 ∉ gaps ∧ z.2 = partialTable z.1.1 z.1.2⟩
theorem placeholder_fits : (fits partialBook).holds partialTable :=
  fun _ _ _ h => h.2.symm
theorem actual_fits : (fits partialBook).holds table := by
  intro a x z h
  have d : (a,x) ≠ ((0,1) : State × State) := fun e => h.1 (List.mem_cons.mpr (.inl e))
  exact (show partialTable a x = table a x from if_neg d).symm.trans h.2.symm
theorem exact_gaps (q : State × State) : q ∈ gaps ↔ ¬ (known partialBook).holds q :=
  ⟨fun h ⟨_,k⟩ => k.1 h,fun n => Classical.byContradiction fun k => n ⟨partialTable q.1 q.2,k,rfl⟩⟩
theorem unsafe_guess : inspect partialTable states 1 2 = none := by decide
theorem selected : askMerge states partialTable gaps 1 2 = [(0,1)] := by decide
theorem exact_choice (q : State × State) :
    (pivotal partialBook (merge 1 2)).holds q ↔ q = (0,1) := by
  rw [← ask_merge_exact states partialTable gaps partialBook covered placeholder_fits
    exact_gaps,selected]
  simp
theorem after_reply (U : World State)
    (h : (fits (record partialBook (0,1) 3)).holds U) :
    ¬ (merge 1 2).holds U := by
  obtain ⟨f,e⟩ := (update partialBook (0,1) 3 U).mp h
  have k (a x : State) (d : (a,x) ∉ gaps) : U a x = partialTable a x :=
    f a x _ ⟨d,rfl⟩
  have a : U 0 1 = 3 := e
  have b : U 0 2 = 2 := k 0 2 (by decide)
  have c : U 1 3 = 0 := k 1 3 (by decide)
  have d : U 1 2 = 2 := k 1 2 (by decide)
  have i : U 0 0 = 0 := k 0 0 (by decide)
  have j : U 2 2 = 0 := k 2 2 (by decide)
  intro m
  apply m [0,1]
  simp [splitAt,readSelf,Future.run,a,b,c,d,i,j]
end ExampleRun

/-! ## XIX. Re-enter Acid Rain.
No observer list. A program takes an algebra when it is run. Functions are
the total deterministic case of Rel.graph. The categorical data below are
parameters to the theorem, never postulates. Uniformity is a condition on
a program. The type alone does not grant it. -/
namespace Rain
open Rel
abbrev Mapping (F : Type u → Type u) :=
  ∀ {X Y : Type u}, (X → Y) → F X → F Y
abbrev Program (F : Type u → Type u) := (X : Type u) → (F X → X) → X
variable {F : Type u → Type u} (m : Mapping F)
variable {A B C : Type u}

-- optional. One layer respects identity and composition.
def FunctorLaws : Prop :=
  (∀ (X : Type u) (p : F X), m (fun x => x) p = p) ∧
  ∀ {X Y Z : Type u} (f : X → Y) (g : Y → Z) (p : F X),
    m (fun x => g (f x)) p = m g (m f p)

-- A relationship between interpretations. Applying h after one layer
-- must give the same answer as moving it to the children of that layer.
def Hom (a : F A → A) (b : F B → B) (h : A → B) :=
  ∀ p, (graph h).holds (a p,b (m h p))
-- optional
def Uniform (g : Program F) :=
  ∀ {X Y : Type u} (a : F X → X) (b : F Y → Y) (h : X → Y),
    Hom m a b h → h (g X a) = g Y b
variable (build : F A → A) (fold : (X : Type u) → (F X → X) → A → X)
-- optional. This is the initial algebra universal property.
def Initial : Prop :=
  ∀ (X : Type u) (a : F X → X) (h : A → X), Hom m build a h ↔ h = fold X a

def materialize (g : Program F) := g A build
def delay (x : A) : Program F := fun X a => fold X a x
def normalize (g : Program F) := delay fold (materialize build g)

theorem acid_rain (i : Initial m build fold) (g : Program F) (h : Uniform m g)
    (b : F B → B) : fold B b (materialize build g) = g B b :=
  h build b (fold B b) ((i B b _).mpr rfl)

theorem fold_identity (l : FunctorLaws m) (i : Initial m build fold) :
    fold A build = id := by
  symm
  apply (i A build id).mp
  intro p
  exact congrArg build (l.1 A p).symm

theorem fold_fusion (l : FunctorLaws m) (i : Initial m build fold)
    (b : F B → B) (c : F C → C) (h : B → C) (k : Hom m b c h) :
    (fun x => h (fold B b x)) = fold C c := by
  apply (i C c _).mp
  intro p
  have z : fold B b (build p) = b (m (fold B b) p) := (i B b _).mpr rfl p
  change h (fold B b (build p)) = c (m (fun x => h (fold B b x)) p)
  rw [z]
  exact Eq.trans (show h (b (m (fold B b) p)) = c (m h (m (fold B b) p)) from k _)
    (congrArg c (l.2 (fold B b) h p).symm)

theorem delayed_uniform (l : FunctorLaws m) (i : Initial m build fold) (x : A) :
    Uniform m (delay fold x) :=
  fun a b h k => congrFun (fold_fusion m build fold l i a b h k) x

theorem recover (l : FunctorLaws m) (i : Initial m build fold) (x : A) :
    materialize build (delay fold x) = x :=
  congrFun (fold_identity m build fold l i) x

theorem reentry (i : Initial m build fold) (g : Program F) (h : Uniform m g) :
    normalize build fold g = g :=
  funext fun _ => funext fun b => acid_rain m build fold i g h b

theorem uniform_iff (l : FunctorLaws m) (i : Initial m build fold) (g : Program F) :
    Uniform m g ↔ normalize build fold g = g := by
  refine ⟨reentry m build fold i g,fun e => ?_⟩
  rw [← e]
  exact delayed_uniform m build fold l i _

theorem idempotent (l : FunctorLaws m) (i : Initial m build fold) (g : Program F) :
    normalize build fold (normalize build fold g) = normalize build fold g :=
  reentry m build fold i _ (delayed_uniform m build fold l i _)

-- An exact equivalence. The encoding lives one universe above its inputs.
def representation (l : FunctorLaws m) (i : Initial m build fold) :
    A ≃ {g : Program F // Uniform m g} where
  toFun x := ⟨delay fold x,delayed_uniform m build fold l i x⟩
  invFun g := materialize build g.val
  left_inv := recover m build fold l i
  right_inv g := Subtype.ext (reentry m build fold i g.val g.property)

-- Run an arbitrary relational test on any result of fusion.
theorem later_test (i : Initial m build fold) (g : Program F) (h : Uniform m g)
    (b : F B → B) (p : Rel B) :
    p.holds (fold B b (materialize build g)) ↔ p.holds (g B b) := by
  rw [acid_rain m build fold i g h b]

-- What happens if an observer decides which observer to use next?
theorem later_strategy {Z : Type*} (i : Initial m build fold) (g : Program F)
    (h : Uniform m g) (strategy : Program F → Z) :
    strategy (normalize build fold g) = strategy g :=
  congrArg strategy (reentry m build fold i g h)
end Rain

/-! ## XX. Fuse the observation adapters themselves.
An adapter translates algebras, rather than consuming a finished value.
The identity and composition laws below let us re-enter fusion repeatedly. -/
namespace Adapters
open Rain
variable {F G H : Type u → Type u}
abbrev Adapter (F G : Type u → Type u) :=
  (X : Type u) → (F X → X) → (G X → X)
def respects (m : Mapping F) (n : Mapping G) (s : Adapter F G) :=
  ∀ {X Y : Type u} (a : F X → X) (b : F Y → Y) (h : X → Y),
    Hom m a b h → Hom n (s X a) (s Y b) h
def use (s : Adapter F G) (g : Program G) : Program F := fun X a => g X (s X a)
def chain (s : Adapter F G) (t : Adapter G H) : Adapter F H :=
  fun X a => t X (s X a)
def keep (F : Type u → Type u) : Adapter F F := fun _ a => a
theorem identity (m : Mapping F) : respects m m (keep F) := fun _ _ _ k => k
theorem compose (m : Mapping F) (n : Mapping G) (o' : Mapping H)
    (s : Adapter F G) (t : Adapter G H) (a : respects m n s) (b : respects n o' t) :
    respects m o' (chain s t) := fun _ _ _ k => b _ _ _ (a _ _ _ k)
theorem regroup (s : Adapter F G) (t : Adapter G H) (g : Program H) :
    use (chain s t) g = use s (use t g) := rfl
theorem preserved (m : Mapping F) (n : Mapping G) (s : Adapter F G)
    (k : respects m n s) (g : Program G) (d : Uniform n g) :
    Uniform m (use s g) := fun _ _ _ p => d _ _ _ (k _ _ _ p)
theorem fused {A B : Type u} (m : Mapping F) (n : Mapping G)
    (build : F A → A) (fold : (X : Type u) → (F X → X) → A → X)
    (i : Initial m build fold) (s : Adapter F G) (k : respects m n s)
    (g : Program G) (d : Uniform n g) (b : F B → B) :
    fold B b (g A (s A build)) = g B (s B b) :=
  acid_rain m build fold i _ (preserved m n s k g d) b
end Adapters

/-! ## XXI. A hostile program with the right polymorphic type.
The constant functor has Bool as its initial carrier. The program branches
on surjectivity, a property that can change under a homomorphism.
This is a classical counterexample, not an executable surjectivity test. -/
namespace Nonuniform
open Rain
abbrev K (_ : Type) := Bool
def action : Mapping K := fun _ b => b
def build : K Bool → Bool := id
def fold : (X : Type) → (K X → X) → Bool → X := fun _ a => a
theorem laws : FunctorLaws action := ⟨fun _ _ => rfl,fun _ _ _ => rfl⟩
theorem initial : Initial action build fold := by
  intro X a h
  exact ⟨fun k => funext fun p => k p,fun e p => congrFun e p⟩
noncomputable def hostile : Program K := by
  classical
  exact fun _ a => if Function.Surjective a then a true else a false
def view : K (Option Bool) → Option Bool := some
theorem disagreement :
    fold _ view (materialize build hostile) = some true ∧
    hostile _ view = some false := by
  have t : Function.Surjective build := fun x => ⟨x,rfl⟩
  have f : ¬ Function.Surjective view := by
    intro h
    obtain ⟨x,k⟩ := h none
    cases k
  unfold materialize hostile
  rw [if_pos t,if_neg f]
  exact ⟨rfl,rfl⟩
theorem failure : ¬ Uniform action hostile := by
  intro h
  have k := acid_rain action build fold initial hostile h view
  rw [disagreement.1,disagreement.2] at k
  cases k
end Nonuniform

/-! ## XXII. An observer chosen after encoding.
What separates two inputs? The test need not be named before the code.
A relational decoder is well-defined even when the input carrier is empty. -/
namespace Capacity
open Rel
universe v w
variable {X : Type u} {C : Type v} {Y : Type w}
variable (R : Set (Rel X)) (c : X → C)
def transports (p : Rel X) := ∃ q : Rel C, ∀ x, q.holds (c x) ↔ p.holds x
def keeps := ∀ p ∈ R, transports c p
def push (p : Rel X) := pull (converse (graph c)) p
theorem criterion :
    keeps R c ↔ ∀ x y, c x = c y → Same R x y := by
  constructor
  · intro h x y e p m
    obtain ⟨q,k⟩ := h p m
    exact (k x).symm.trans ((show q.holds (c x) ↔ q.holds (c y) by rw [e]).trans (k y))
  · intro h p m
    refine ⟨push c p,fun x => ?_⟩
    constructor
    · rintro ⟨y,e,k⟩
      exact (h y x e p m).mp k
    · exact fun k => ⟨x,rfl,k⟩
theorem unrestricted : keeps (full X) c ↔ Function.Injective c := by
  rw [criterion]
  exact ⟨fun h _ _ e => full_yoneda _ _ (h _ _ e),fun h _ _ e =>
    by cases h e; exact (same_equiv _).refl _⟩
theorem inverse_relation :
    keeps (full X) c ↔ comp (graph c) (converse (graph c)) = IdR X := by
  rw [unrestricted]
  constructor
  · intro h
    apply Rel.ext
    rintro ⟨x,y⟩
    constructor
    · rintro ⟨z,e,f⟩
      exact h (Eq.trans e (Eq.symm f))
    · intro e
      change x = y at e
      subst y; exact ⟨c x,rfl,rfl⟩
  · intro h x y e
    have k : (comp (graph c) (converse (graph c))).holds (x,y) := ⟨c y,e,rfl⟩
    rw [h] at k; exact k

-- Adding even one unspecified future test is enough to enforce injectivity.
def add (p : Rel X) : Set (Rel X) := {q | q ∈ R ∨ q = p}
theorem one_more :
    (∀ p : Rel X, keeps (add R p) c) ↔ Function.Injective c := by
  constructor
  · intro h
    exact (unrestricted c).mp (fun p _ => h p p (.inr rfl))
  · exact fun h _ p _ => (unrestricted c).mpr h p True.intro

theorem delayed_attack (x y : X) (d : x ≠ y) (e : c x = c y) :
    ¬ transports c (single x) := by
  rintro ⟨q,k⟩
  have v := (k x).mpr rfl
  rw [e] at v
  exact d (Eq.symm ((k y).mp v))

-- A new test after quotienting is possible precisely when invariant.
theorem after_quotient (p : Rel X) :
    transports (point R) p ↔ ∀ x y, Same R x y → (p.holds x ↔ p.holds y) := by
  constructor
  · rintro ⟨q,k⟩ x y h
    have e : point R x = point R y := Quotient.sound h
    exact (k x).symm.trans ((show q.holds (point R x) ↔ q.holds (point R y) by
      rw [e]).trans (k y))
  · intro h
    obtain ⟨q,k,_⟩ := (descent R p).mp h
    exact ⟨q,k⟩

-- The earlier simulator quotient records all later tests that descend,
-- even tests absent from R. A subsequent input history is allowed as well.
theorem future {A : Type w} (T : A → X → X) (p : Rel X) :
    (∃ q : Rel (Future.Code R T), ∀ x w,
      q.holds (Future.run (Future.update R T) w (Future.encode R T x)) ↔
      p.holds (Future.run T w x)) ↔
    ∀ x y, Future.agree R T x y → (p.holds x ↔ p.holds y) := by
  constructor
  · rintro ⟨q,h⟩ x y e
    exact (after_quotient (Future.probes R T) p).mp ⟨q,fun z => h z []⟩ x y
      ((Future.profile R T _ _).mpr e)
  · intro h
    obtain ⟨q,k⟩ := (after_quotient (Future.probes R T) p).mpr
      (fun x y e => h x y ((Future.profile R T x y).mp e))
    refine ⟨q,fun x w => ?_⟩
    rw [Future.commute]; exact k _
end Capacity

/-! ## XXIII. Re-entry of the observer family itself.
Use the polarity in section I with questions as rows and pairs as columns.
This yields all later distinctions admitted by a code, without listing them.
The answer concerns information. push can require existential search. -/
namespace Horizon
open Rel Polarity Capacity
universe v w
variable {X : Type u} {C : Type v} {D : Type w}
def compatibility (X : Type u) : Arrow (Rel X) (X × X) :=
  ⟨fun z => z.1.holds z.2.1 ↔ z.1.holds z.2.2⟩
def questions (R : Set (Rel X)) : Rel (Rel X) := ⟨fun p => p ∈ R⟩
def horizon (R : Set (Rel X)) : Set (Rel X) :=
  {p | (close (compatibility X) (questions R)).holds p}
def capacity (c : X → C) : Set (Rel X) := {p | transports c p}
variable (R : Set (Rel X)) (c : X → C)
theorem double (p : Rel X) :
    p ∈ horizon R ↔ ∀ x y, Same R x y → (p.holds x ↔ p.holds y) :=
  ⟨fun h x y e => h (x,y) e,fun h z k => h z.1 z.2 k⟩
theorem every_later_test : horizon R = capacity (point R) :=
  Set.ext fun p => (double R p).trans (after_quotient R p).symm
theorem fixed : horizon (horizon R) = horizon R := by
  apply Set.ext
  intro p
  change (close (compatibility X) (close (compatibility X) (questions R))).holds p ↔
    (close (compatibility X) (questions R)).holds p
  rw [Polarity.idem]
theorem same_geometry (x y : X) : Same (horizon R) x y ↔ Same R x y :=
  ⟨fun h p m => h p (Polarity.extensive (compatibility X) (questions R) p m),
   fun h p m => (double R p).mp m x y h⟩
theorem fixed_by_code (x y : X) :
    Same (capacity c) x y ↔ c x = c y := by
  constructor
  · intro h
    let p : Rel X := ⟨fun z => c z = c x⟩
    have m : p ∈ capacity c := ⟨single (c x),fun _ => Iff.rfl⟩
    exact Eq.symm ((h p m).mp rfl)
  · intro e
    exact (criterion (capacity c) c).mp (fun _ h => h) x y e
theorem capacity_closed : horizon (capacity c) = capacity c := by
  apply Set.ext
  intro p
  constructor
  · intro m
    refine ⟨push c p,fun x => ?_⟩
    constructor
    · rintro ⟨y,e,k⟩
      exact ((double _ p).mp m y x ((fixed_by_code c y x).mpr e)).mp k
    · exact fun k => ⟨x,rfl,k⟩
  · exact Polarity.extensive (compatibility X) (questions (capacity c)) p
theorem preserves_horizon : keeps R c ↔ keeps (horizon R) c := by
  rw [criterion,criterion]
  exact ⟨fun h x y e => (same_geometry R x y).mpr (h x y e),
    fun h x y e => (same_geometry R x y).mp (h x y e)⟩
theorem comparison (d : X → D) :
    (∀ p ∈ capacity c, p ∈ capacity d) ↔ ∀ x y, d x = d y → c x = c y := by
  change keeps (capacity c) d ↔ _
  rw [criterion]
  exact ⟨fun h x y e => (fixed_by_code c x y).mp (h x y e),
    fun h x y e => (fixed_by_code c x y).mpr (h x y e)⟩
end Horizon

/-! ## XXIV. An executable instance. The generator streams finite interaction
histories directly into an algebra. No list of all histories occurs in the
recursive definition. Particular algebras may themselves build that list. -/
namespace StreamRain
open Rain
abbrev Layer (I X : Type u) := Option (I × X)
variable {I : Type u}
def act (I : Type u) : Mapping (Layer I) :=
  fun f s => s.map fun z => (z.1,f z.2)
def cons : Layer I (List I) → List I
  | none => []
  | some (i,is) => i::is
def reduce (B : Type u) (a : Layer I B → B) : List I → B
  | [] => a none
  | i::is => a (some (i,reduce B a is))
theorem functor_laws (I : Type u) : FunctorLaws (act I) := by
  constructor
  · intro X p
    rcases p with _|⟨i,x⟩ <;> rfl
  · intro X Y Z f g p
    rcases p with _|⟨i,x⟩ <;> rfl
theorem initial (I : Type u) : Initial (act I) cons reduce := by
  intro X a h
  constructor
  · intro k
    funext w
    induction w with
    | nil => exact k none
    | cons i is ih =>
      have q : h (i::is) = a (some (i,h is)) := k (some (i,is))
      rw [q,ih]; rfl
  · rintro rfl p
    rcases p with _|⟨i,x⟩ <;> rfl

variable {A B : Type u}
-- The prefix is stored in reverse order while traversing a single branch.
def visit (xs : List I) (a : Layer (List I) A → A) :
    Nat → List I → A → A
  | 0, rev, acc => a (some (rev.reverse,acc))
  | n+1, rev, acc => xs.foldr (fun i acc' => visit xs a n (i::rev) acc') acc
def histories (xs : List I) (n : Nat) : Program (Layer (List I)) :=
  fun _ a => visit xs a n [] (a none)

theorem visit_uniform (xs : List I) (a : Layer (List I) A → A)
    (b : Layer (List I) B → B) (h : A → B) (k : Hom (act (List I)) a b h)
    (n : Nat) (rev : List I) (acc : A) :
    h (visit xs a n rev acc) = visit xs b n rev (h acc) := by
  induction n generalizing rev acc with
  | zero => exact k (some (rev.reverse,acc))
  | succ n ih =>
    rw [visit,visit]
    suffices aux : ∀ ys : List I,
        h (ys.foldr (fun i r => visit xs a n (i::rev) r) acc) =
          ys.foldr (fun i r => visit xs b n (i::rev) r) (h acc) from aux xs
    intro ys
    induction ys with
    | nil => rfl
    | cons i ys hy => simp only [List.foldr_cons,ih,hy]
theorem uniform (xs : List I) (n : Nat) :
    Uniform (act (List I)) (histories xs n) := by
  intro X Y a b h k
  unfold histories
  rw [visit_uniform xs a b h k]
  exact congrArg (visit xs b n []) (show h (a none) = b none from k none)
theorem all_views (xs : List I) (n : Nat) (a : Layer (List I) A → A) :
    reduce A a (histories xs n _ cons) = histories xs n A a :=
  acid_rain (act (List I)) cons reduce (initial _) _ (uniform xs n) a

-- Two sample observations. Neither has a list of histories as its result.
def number {I : Type} (ok : List I → Bool) : Layer (List I) Nat → Nat
  | none => 0
  | some (w,k) => if ok w then k+1 else k
def first (ok : List I → Bool) : Layer (List I) (Option (List I)) → Option (List I)
  | none => none
  | some (w,t) => if ok w then some w else t
open ExampleRun Discovery
def separates (w : List State) :=
  readSelf table (Future.run table w 1) != readSelf table (Future.run table w 2)
theorem count_example : histories states 2 Nat (number separates) = 1 := by decide
theorem witness_example : histories states 2 _ (first separates) = some [0,1] := by decide
theorem size_example : histories states 2 Nat (number (fun _ => true)) = 16 := by decide
end StreamRain

/-! ## XXV. Independent coverage condition.
Fusion would also hold for an empty generator. Prove membership against a
specification that does not use the generator or fold algebra. -/
namespace StreamRain
variable {I : Type u}
def valid (xs : List I) (n : Nat) (t : List I) :=
  t.length = n ∧ ∀ i ∈ t, i ∈ xs
theorem coverage (xs : List I) (w : List I) (n : Nat)
    (rev : List I) (acc : List (List I)) :
    w ∈ visit xs cons n rev acc ↔
      w ∈ acc ∨ ∃ t, w = rev.reverse ++ t ∧ valid xs n t := by
  induction n generalizing rev acc with
  | zero =>
    change w ∈ rev.reverse :: acc ↔ _
    rw [List.mem_cons]
    constructor
    · rintro (e|k)
      · exact .inr ⟨[],by simpa using e,rfl,by simp⟩
      · exact .inl k
    · rintro (k|⟨t,e,h,_⟩)
      · exact .inr k
      · have d := List.eq_nil_of_length_eq_zero h
        exact .inl (by simpa [d] using e)
  | succ n ih =>
    have aux (ys : List I) :
        w ∈ ys.foldr (fun i r => visit xs cons n (i::rev) r) acc ↔
        w ∈ acc ∨ ∃ i ∈ ys, ∃ t, w = rev.reverse ++ (i::t) ∧ valid xs n t := by
      induction ys with
      | nil => simp
      | cons i ys hy =>
        rw [List.foldr_cons,ih,hy]
        simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
        constructor
        · rintro ((h|⟨j,m,z⟩)|z)
          · exact .inl h
          · exact .inr ⟨j,List.mem_cons_of_mem _ m,z⟩
          · exact .inr ⟨i,List.mem_cons_self,z⟩
        · rintro (h|⟨j,m,z⟩)
          · exact .inl (.inl h)
          · rcases List.mem_cons.mp m with e|k
            · subst j; exact .inr z
            · exact .inl (.inr ⟨j,k,z⟩)
    rw [visit,aux]
    constructor
    · rintro (h|⟨i,m,t,e,k,d⟩)
      · exact .inl h
      · refine .inr ⟨i::t,e,by simp [k],?_⟩
        intro j a
        rcases List.mem_cons.mp a with q|q
        · subst j; exact m
        · exact d j q
    · rintro (h|⟨t,e,k,d⟩)
      · exact .inl h
      · cases t with
        | nil => cases k
        | cons i t =>
          exact .inr ⟨i,d i List.mem_cons_self,t,e,Nat.succ.inj k,
            fun j m => d j (List.mem_cons_of_mem _ m)⟩
theorem all_words (xs : List I) (n : Nat) (w : List I) :
    w ∈ histories xs n _ cons ↔ valid xs n w := by
  change w ∈ visit xs cons n [] [] ↔ _
  rw [coverage]
  simp
-- Now allow a later Boolean test for any property of an interaction history.
def anyHit {I : Type} (p : List I → Bool) : Layer (List I) Bool → Bool
  | none => false
  | some (w,k) => p w || k
theorem any_spec {I : Type} (p : List I → Bool) (ws : List (List I)) :
    reduce Bool (anyHit p) ws = true ↔ ∃ w ∈ ws, p w = true := by
  induction ws with
  | nil => simp [reduce,anyHit]
  | cons w ws ih => simp [reduce,anyHit,ih]
theorem late_query {I : Type} (p : List I → Bool) (xs : List I) (n : Nat) :
    histories xs n Bool (anyHit p) = true ↔ ∃ w, valid xs n w ∧ p w = true := by
  rw [← all_views xs n (anyHit p),any_spec]
  exact exists_congr fun w => and_congr (all_words xs n w) Iff.rfl
end StreamRain

/-! ## XXVI. One interface for every finite horizon. On the deterministic
self-test example, absence of a hit at ALL depths means exactly that the
previous simulator can merge the states. This is not an infinite loop that
decides the property. The finite bound is proved separately below. -/
namespace StreamRain
open Discovery Future
variable {X : Type} [DecidableEq X] (T : X → X → X) (xs : List X)
def detects (x y : X) (w : List X) :=
  readSelf T (run T w x) != readSelf T (run T w y)
def hit (x y : X) (n : Nat) := histories xs n Bool (anyHit (detects T x y))
theorem hit_iff (covers : ∀ a, a ∈ xs) (x y : X) (n : Nat) :
    hit T xs x y n = true ↔
      ∃ w, w.length = n ∧ splitAt T (readSelf T) x y w := by
  unfold hit
  rw [late_query]
  have e : ∀ w, detects T x y w = true ↔ splitAt T (readSelf T) x y w := by
    intro w
    simp [detects,splitAt]
  exact exists_congr fun w => ⟨fun h => ⟨h.1.1,(e w).mp h.2⟩,
    fun h => ⟨⟨h.1,fun i _ => covers i⟩,(e w).mpr h.2⟩⟩
theorem any_depth (covers : ∀ a, a ∈ xs) (x y : X) :
    (∀ n, hit T xs x y n ≠ true) ↔
    encode (tests (Rel.op T)) T x = encode (tests (Rel.op T)) T y := by
  rw [exact_merge,← feedback_exact]
  constructor
  · exact fun h w d => h _ ((hit_iff T xs covers x y _).mpr ⟨w,rfl,d⟩)
  · intro h n k
    obtain ⟨w,_,d⟩ := (hit_iff T xs covers x y n).mp k
    exact h w d
theorem finite_depth (covers : ∀ a, a ∈ xs) (x y : X) :
    (∀ n ≤ (pairs xs).length, hit T xs x y n ≠ true) ↔ inspect T xs x y = none := by
  constructor
  · intro h
    cases k : inspect T xs x y with
    | none => rfl
    | some w =>
      have m := returned T (readSelf T) xs (pairs xs).length x y w k
      exact False.elim (h _ m.2 ((hit_iff T xs covers x y _).mpr ⟨w,rfl,m.1⟩))
  · intro h n _
    exact (any_depth T xs covers x y).mpr ((discovered_code T xs covers x y).mp h) n
end StreamRain

/- Boundary. Rel is the only domain primitive added to Lean. The laws of
an initial algebra and observer compatibility are explicit conditions,
verified for the executable instance. Late choice of every fold is possible.
Exact access to arbitrary future predicates requires a lossless encoding.
There is no guarantee of less work, less storage, or a unique choice of
admissible observers. No unrestricted self-application is used. -/
