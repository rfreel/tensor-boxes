import Mathlib.Logic.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.Real.Basic

/- Lean and mathlib v4.19.0.
   The core declarations are unchanged. Use lake env lean RelationalAtlas.lean.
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

/- Boundary. Rel is the sole domain primitive. Lean supplies logic, types,
   equality, quotients, numbers and classical choice where used. For fixed rules,
   countermodel_iff is the exact derivability boundary. No universal
   same-level decoder or Russell row exists. The three specifications are
   unfilled. Without a fixed syntax, no exhaustive inexpressibility list or
   maximality claim follows. -/
