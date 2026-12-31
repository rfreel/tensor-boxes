import Nonlinear
set_option autoImplicit false
namespace BehaviorRank.Nonlinear
variable {A O : Type} (m : Z.Machine A O)

def select {X : Type} (e : X → X → Bool) : List X → List X
  | [] => []
  | x::xs =>
    let r := select e xs
    if r.any (e x) then r else x::r

theorem basis (e : m.S → m.S → Bool) (spec : ∀ x y, e x y = true ↔ Z.Same m x y)
    (xs : List m.S) : Apart m (select e xs) ∧
      ∀ x ∈ xs, ∃ y ∈ select e xs, Z.Same m x y := by
  induction xs with
  | nil => exact ⟨List.Pairwise.nil, by simp⟩
  | cons x xs ih =>
    rw [select]
    split
    · rename_i test
      refine ⟨ih.1, ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | h
      · obtain ⟨y,hy,ok⟩ := List.any_eq_true.mp test
        exact ⟨y,hy,(spec _ _).mp ok⟩
      · exact ih.2 _ h
    · rename_i test
      refine ⟨List.pairwise_cons.mpr ⟨?_,ih.1⟩, ?_⟩
      · intro y hy same
        exact test (List.any_eq_true.mpr ⟨y,hy,(spec _ _).mpr same⟩)
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | h
        · exact ⟨_,List.mem_cons_self, fun _ => rfl⟩
        · obtain ⟨y,hy,ok⟩ := ih.2 _ h
          exact ⟨y,List.mem_cons_of_mem _ hy,ok⟩

variable [DecidableEq m.S] [DecidableEq O] (xs : List m.S) (as : List A)

def relation : m.S → m.S → Bool :=
  let p := Z.discover m xs as
  fun x y => decide ((x,y) ∈ p)

def reps := select (relation m xs as) xs
def width := bits (reps m xs as).length

variable (hs : ∀ x, x ∈ xs) (ha : ∀ i, i ∈ as)
include hs ha

theorem exactRelation (x y : m.S) :
    relation m xs as x y = true ↔ Z.Same m x y := by
  simp only [relation, decide_eq_true_eq, Z.finiteDiscovery m xs as hs ha]

theorem classes : Apart m (reps m xs as) ∧ Cover m (reps m xs as) := by
  have h := basis m _ (exactRelation m xs as hs ha) xs
  exact ⟨h.1, fun x => h.2 x (hs x)⟩

theorem sharp (base : m.S) (d : Nat) :
    Cost m d ↔ width m xs as ≤ d := by
  rw [width, bits_iff]
  have h := classes m xs as hs ha
  constructor
  · rintro ⟨enc,view,ok⟩
    have t := lower m h.1 enc view ok (Affine.cube d) (fun _ => Affine.covers _)
    rwa [Affine.size] at t
  · exact fun le => (boundary m base d).1.mpr ⟨_,h.2,le⟩

theorem onlineSharp (base : m.S) (d : Nat) :
    Online m d ↔ width m xs as ≤ d :=
  (boundary m base d).2.trans (sharp m xs as hs ha base d)

omit hs ha in
def compile (base : m.S) : Z.Machine A O :=
  let d := width m xs as
  let r := reps m xs as
  let u := decode (m := m) (d := d) r base
  ⟨Bits d, fun b => m.showAt (u b),
    fun b a => label (m := m) r (relation m xs as) d (m.step (u b) a)⟩

omit hs ha in
def encode := label (m := m) (reps m xs as) (relation m xs as) (width m xs as)

theorem compiled (base : m.S) :
    Z.Exact m (compile m xs as base) (encode m xs as) := by
  have h := implement (reps m xs as) (relation m xs as) base (exactRelation m xs as hs ha)
    (classes m xs as hs ha).2 ((bits_iff _ _).mp (Nat.le_refl (width m xs as)))
  exact ⟨h.1,h.2⟩

theorem allWords (base : m.S) (x : m.S) (w : List A) :
    Z.trace (compile m xs as base) (encode m xs as x) w = Z.trace m x w :=
  Z.allWords (compiled m xs as hs ha base) x w

theorem kernel (base : m.S) (x y : m.S) :
    encode m xs as x = encode m xs as y ↔ Z.Same m x y := by
  constructor
  · intro eq w
    rw [← allWords m xs as hs ha base x, ← allWords m xs as hs ha base y, eq]
  · intro h
    have e : relation m xs as x = relation m xs as y := by
      funext z
      apply Bool.eq_iff_iff.mpr
      rw [exactRelation m xs as hs ha, exactRelation m xs as hs ha]
      exact ⟨fun g w => (h w).symm.trans (g w), fun g w => (h w).trans (g w)⟩
    unfold encode label
    rw [e]
end BehaviorRank.Nonlinear
