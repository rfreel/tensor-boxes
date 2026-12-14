import Spec
namespace Z
variable {A O B P C R X Y E K : Type}

theorem allWords {m n : Machine A O} {q : m.S → n.S}
    (h : Exact m n q) (x : m.S) (w : List A) :
    trace n (q x) w = trace m x w := by
  induction w generalizing x with
  | nil => exact h.obs x
  | cons a w ih => rw [trace, trace, h.next]; exact ih _

theorem transfer {m n : Machine A O} {q : m.S → n.S} (h : Exact m n q) (x y : m.S) :
    Same n (q x) (q y) ↔ Same m x y := by
  unfold Same
  simp only [allWords h]

theorem packed (m : Machine A O) : Minimal m (reduce m) (pack m) := by
  refine ⟨⟨fun _ => rfl, fun _ _ => rfl⟩, ?_, ?_⟩
  · intro z
    obtain ⟨x,h⟩ := z.property
    exact ⟨x, Subtype.ext h⟩
  · intro x y
    constructor
    · intro h w
      exact congrFun (congrArg (fun s : (reduce m).S => s.val) h) w
    · intro h
      exact Subtype.ext (funext h)

theorem after {m n p : Machine A O} {q : m.S → n.S} {g : n.S → p.S}
    (h : Exact m n q) (onto : Function.Surjective q) (k : Minimal n p g) :
    Minimal m p (fun x => g (q x)) := by
  refine ⟨⟨fun x => (k.1.obs _).trans (h.obs x), ?_⟩, ?_, ?_⟩
  · intro x a
    rw [k.1.next, h.next]
  · intro z
    obtain ⟨y,rfl⟩ := k.2.1 z
    obtain ⟨x,rfl⟩ := onto y
    exact ⟨x,rfl⟩
  · intro x y
    exact (k.2.2 _ _).trans (transfer h x y)

theorem combine (w : Wire A O B P C R) (a : Build A O) (b : Build B P)
    (ha : Minimal a.raw a.small a.encode) (hb : Minimal b.raw b.small b.encode) :
    Minimal (join w a.raw b.raw) (reduce (join w a.small b.small))
      (fun x => pack (join w a.small b.small) (a.encode x.1,b.encode x.2)) := by
  apply after (m := join w a.raw b.raw) (n := join w a.small b.small)
    (q := fun x => (a.encode x.1,b.encode x.2)) _ _ (packed _)
  · constructor
    · intro x
      simp only [join, ha.1.obs, hb.1.obs]
    · intro x u
      simp only [join, ha.1.obs, hb.1.obs, ha.1.next, hb.1.next]
  · rintro ⟨x,y⟩
    obtain ⟨u,rfl⟩ := ha.2.1 x
    obtain ⟨v,rfl⟩ := hb.2.1 y
    exact ⟨(u,v),rfl⟩

theorem recursiveMinimum (t : Tree A O) :
    Minimal (compile t).raw (compile t).small (compile t).encode := by
  induction t with
  | leaf m => exact packed m
  | fork w l r hl hr => exact combine w (compile l) (compile r) hl hr

theorem comparison {m n p : Machine A O} {q : m.S → n.S} {f : m.S → p.S}
    (h : Minimal m n q) (k : Exact m p f) :
    ∃ e : n.S → p.S, Function.Injective e := by
  let rep := fun y => Classical.choose (h.2.1 y)
  have hr : ∀ y, q (rep y) = y := fun y => Classical.choose_spec (h.2.1 y)
  refine ⟨fun y => f (rep y), ?_⟩
  intro y z eq
  have he : Same m (rep y) (rep z) := (transfer k _ _).mp (by
    change f (rep y) = f (rep z) at eq
    rw [eq]
    exact fun _ => rfl)
  exact (hr y).symm.trans (((h.2.2 _ _).mpr he).trans (hr z))

theorem uniqueMin {m n p : Machine A O} {q : m.S → n.S} {f : m.S → p.S}
    (h : Minimal m n q) (k : Minimal m p f) :
    ∃ e : n.S → p.S, Exact n p e ∧ Function.Injective e ∧ Function.Surjective e ∧
      ∀ x, e (q x) = f x := by
  let rep := fun y => Classical.choose (h.2.1 y)
  let e := fun y => f (rep y)
  have hr : ∀ y, q (rep y) = y := fun y => Classical.choose_spec (h.2.1 y)
  have he : ∀ x, e (q x) = f x := fun x =>
    (k.2.2 _ _).mpr ((h.2.2 _ _).mp (hr (q x)))
  refine ⟨e,⟨?_,?_⟩,?_,?_,he⟩
  · intro y
    obtain ⟨x,rfl⟩ := h.2.1 y
    rw [he,k.1.obs,h.1.obs]
  · intro y a
    obtain ⟨x,rfl⟩ := h.2.1 y
    rw [he,k.1.next,h.1.next,he]
  · intro y z eq
    exact (hr y).symm.trans (((h.2.2 _ _).mpr ((k.2.2 _ _).mp eq)).trans (hr z))
  · intro z
    obtain ⟨x,rfl⟩ := k.2.1 z
    exact ⟨q x,he x⟩

theorem noSmaller (t : Tree A O) (other : Machine A O)
    (f : (compile t).raw.S → other.S) (hf : Exact (compile t).raw other f) :
    ∃ e : (compile t).small.S → other.S, Function.Injective e := by
  exact comparison (recursiveMinimum t) hf

theorem recursiveIso (t : Tree A O) :
    ∃ e : (compile t).small.S → (reduce (compile t).raw).S,
      Exact (compile t).small (reduce (compile t).raw) e ∧
      Function.Injective e ∧ Function.Surjective e ∧
      ∀ x, e ((compile t).encode x) = pack (compile t).raw x := by
  exact uniqueMin (recursiveMinimum t) (packed _)

theorem invariantMask {m n : Machine A O} {q : m.S → n.S} (h : Minimal m n q)
    (ok : O → Prop) (hm : ∀ x a, ok (m.showAt x) → ok (m.showAt (m.step x a)))
    (hn : ∀ y a, ok (n.showAt y) → ok (n.showAt (n.step y a))) :
    ∃ g, Minimal (restrict m ok hm) (restrict n ok hn) g ∧
      ∀ x, (g x).val = q x.val := by
  let g : (restrict m ok hm).S → (restrict n ok hn).S :=
    fun x => ⟨q x.val, (h.1.obs x.val).symm ▸ x.property⟩
  have inc : Exact (restrict m ok hm) m (fun x => x.val) := ⟨fun _ => rfl, fun _ _ => rfl⟩
  refine ⟨g,⟨⟨fun x => h.1.obs x.val, fun x a => Subtype.ext (h.1.next x.val a)⟩, ?_, ?_⟩,fun _ => rfl⟩
  · rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := h.2.1 y
    rw [h.1.obs] at hy
    exact ⟨⟨x,hy⟩,rfl⟩
  · intro x y
    constructor
    · intro eq
      exact (transfer inc x y).mp ((h.2.2 _ _).mp (congrArg (fun a : (restrict n ok hn).S => a.val) eq))
    · intro eq
      exact Subtype.ext ((h.2.2 _ _).mpr ((transfer inc x y).mpr eq))

theorem fixedIter {D : Type} (f : D → D) (p : D) (h : f p = p) (n : Nat) :
    iterate f p n = p := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate,h,ih]

theorem shrinking {D : Type} (test : List D → D → Bool)
    (p : List D) (n : Nat) (bound : p.length ≤ n) :
    let f := fun l : List D => l.filter (test l)
    f (iterate f p n) = iterate f p n := by
  let f := fun l : List D => l.filter (test l)
  change f (iterate f p n) = iterate f p n
  induction n generalizing p with
  | zero =>
    have emp : p = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero bound)
    subst p
    rfl
  | succ n ih =>
    by_cases h : (f p).length = p.length
    · have hp : f p = p := List.filter_eq_self.mpr (List.length_filter_eq_length_iff.mp h)
      rw [fixedIter f p hp, hp]
    · have lt : (f p).length < p.length :=
        Nat.lt_of_le_of_ne (List.length_filter_le _ _) h
      exact ih (f p) (Nat.le_of_succ_le_succ (Nat.le_trans lt bound))

theorem member (m : Machine A O) [DecidableEq m.S] (alphabet : List A)
    (ha : ∀ a, a ∈ alphabet) (p : List (m.S × m.S)) (x y : m.S) :
    (x,y) ∈ refine m alphabet p ↔ (x,y) ∈ p ∧ ∀ a, (m.step x a,m.step y a) ∈ p := by
  simp only [refine,List.mem_filter,List.all_eq_true,decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1,fun a => h.2 a (ha a)⟩,fun h => ⟨h.1,fun a _ => h.2 a⟩⟩

def Bounds (m : Machine A O) (p : List (m.S × m.S)) :=
  (∀ x y, Same m x y → (x,y) ∈ p) ∧ (∀ x y, (x,y) ∈ p → m.showAt x = m.showAt y)

theorem bounded (m : Machine A O) [DecidableEq m.S] (alphabet : List A)
    (ha : ∀ a, a ∈ alphabet) (p : List (m.S × m.S)) (h : Bounds m p) (n : Nat) :
    Bounds m (iterate (refine m alphabet) p n) := by
  induction n generalizing p with
  | zero => exact h
  | succ n ih =>
    apply ih (refine m alphabet p)
    constructor
    · intro x y same
      exact (member m alphabet ha p x y).mpr
        ⟨h.1 x y same,fun a => h.1 _ _ (fun w => same (a::w))⟩
    · intro x y eq
      exact h.2 x y ((member m alphabet ha p x y).mp eq).1

theorem finiteDiscovery (m : Machine A O) [DecidableEq m.S] [DecidableEq O]
    (states : List m.S) (alphabet : List A) (hs : ∀ x, x ∈ states)
    (ha : ∀ a, a ∈ alphabet) (x y : m.S) :
    (x,y) ∈ discover m states alphabet ↔ Same m x y := by
  have start : Bounds m (initial m states) := by
    constructor
    · intro u v same
      exact List.mem_flatMap.mpr ⟨u,hs u,List.mem_map.mpr
        ⟨v,List.mem_filter.mpr ⟨hs v,decide_eq_true (same [])⟩,rfl⟩⟩
    · intro u v pair
      obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp pair
      obtain ⟨j,hj,e⟩ := List.mem_map.mp hi
      cases e
      exact of_decide_eq_true (List.mem_filter.mp hj).2
  let p := discover m states alphabet
  have stable : refine m alphabet p = p :=
    shrinking (D := m.S × m.S) (fun l xy => alphabet.all fun a =>
      decide ((m.step xy.1 a,m.step xy.2 a) ∈ l)) (initial m states) _ (Nat.le_refl _)
  have hp : Bounds m p := bounded m alphabet ha _ start _
  refine ⟨?_,hp.1 x y⟩
  intro pair w
  change (x,y) ∈ p at pair
  induction w generalizing x y with
  | nil => exact hp.2 x y pair
  | cons a w ih =>
    have mem : (x,y) ∈ refine m alphabet p := stable.symm ▸ pair
    exact ih _ _ (((member m alphabet ha p x y).mp mem).2 a)

theorem executableMatchesTree (t : Tree A O) [DecidableEq (compile t).raw.S]
    [DecidableEq O] (states : List (compile t).raw.S) (alphabet : List A)
    (hs : ∀ x, x ∈ states) (ha : ∀ a, a ∈ alphabet) (x y : (compile t).raw.S) :
    (x,y) ∈ discover (compile t).raw states alphabet ↔
    (compile t).encode x = (compile t).encode y := by
  exact (finiteDiscovery _ states alphabet hs ha x y).trans
    ((recursiveMinimum t).2.2 x y).symm

theorem contextStep (whole : X → Y → E → R) (parent : X → Y → P)
    (hp : ∀ x y u v, parent x y = parent u v ↔ ∀ e, whole x y e = whole u v e)
    (x u : X) : residual parent x = residual parent u ↔
      ∀ y e, whole x y e = whole u y e := by
  constructor
  · intro eq y
    exact (hp x y u y).mp (congrFun eq y)
  · intro h
    exact funext fun y => (hp x y u y).mpr (h y)

theorem contextNecessary (f : X → Y → R) (msg : X → K) (decode : K → Y → R)
    (works : ∀ x y, decode (msg x) y = f x y) (x u : X)
    (eq : msg x = msg u) : residual f x = residual f u := by
  exact funext fun y => (works x y).symm.trans
    ((congrArg (fun k => decode k y) eq).trans (works u y))

theorem contextSufficient (f : X → Y → R) (x u : X) (y v : Y)
    (hl : residual f x = residual f u)
    (hr : residual (fun b a => f a b) y = residual (fun b a => f a b) v) :
    f x y = f u v := by
  exact (congrFun hl y).trans (congrFun hr u)

theorem bitsSeparate (x y : bit.S) (h : Same bit x y) : x = y := by
  apply Prod.ext
  · exact h []
  · exact h [false]

theorem xorRoute (a x y : Bool) :
    ((x ^^ y) ^^ a) = ((x ^^ (a ^^ (x ^^ y))) ^^ (y ^^ (x ^^ y))) := by
  cases a <;> cases x <;> cases y <;> rfl

theorem parityJoin (m : Machine Bool Bool) (q : m.S → bit.S) (h : Minimal m bit q) :
    Minimal (join feedback m m) bit
      (fun x => ((q x.1).1 ^^ (q x.2).1, (q x.1).2 ^^ (q x.2).2)) := by
  let g : (join feedback m m).S → bit.S :=
    fun x => ((q x.1).1 ^^ (q x.2).1, (q x.1).2 ^^ (q x.2).2)
  have seen : ∀ x, m.showAt x = (q x).1 := fun x => (h.1.obs x).symm
  have step : ∀ x a, q (m.step x a) = ((q x).2,(q x).1 ^^ a) :=
    fun x a => (h.1.next x a).symm
  have ex : Exact (join feedback m m) bit g := by
    constructor
    · intro x
      change ((q x.1).1 ^^ (q x.2).1) = (m.showAt x.1 ^^ m.showAt x.2)
      rw [seen,seen]
    · intro x a
      simp only [g,join,feedback,seen,step]
      exact Prod.ext rfl (xorRoute a (q x.1).1 (q x.2).1)
  refine ⟨ex,?_,?_⟩
  · rintro ⟨u,v⟩
    obtain ⟨x,hx⟩ := h.2.1 (u,v)
    obtain ⟨y,hy⟩ := h.2.1 (false,false)
    refine ⟨(x,y),?_⟩
    simp only [hx,hy,Bool.xor_false]
    rfl
  · intro x y
    rw [← transfer ex x y]
    change g x = g y ↔ _
    exact ⟨fun eq => by rw [eq]; exact fun _ => rfl, bitsSeparate _ _⟩

theorem feedbackMinimum (n : Nat) :
    Minimal (compile (wave n)).raw bit (parity n) := by
  induction n with
  | zero =>
    change Minimal bit bit (fun x => x)
    refine ⟨⟨fun _ => rfl, fun _ _ => rfl⟩,fun x => ⟨x,rfl⟩,?_⟩
    intro x y
    exact ⟨fun eq => by change x = y at eq; rw [eq]; exact fun _ => rfl, bitsSeparate _ _⟩
  | succ n ih => exact parityJoin _ _ ih

theorem fourClasses (n : Nat) :
    ∃ e : (compile (wave n)).small.S → Bool × Bool,
      Function.Injective e ∧ Function.Surjective e := by
  obtain ⟨e,_,hi,hs,_⟩ := uniqueMin (recursiveMinimum (wave n)) (feedbackMinimum n)
  exact ⟨e,hi,hs⟩

theorem contextNotAutonomous :
    ∃ (f : Bool → Bool → Bool) (step : Bool → Bool → Bool),
      (∀ x y, f (step x y) y = f x y) ∧
      ¬ ∃ g : (Bool → Bool) → (Bool → Bool),
        ∀ x y, g (residual f x) = residual f (step x y) := by
  refine ⟨fun x y => x && y, fun x y => if y then x else !x, ?_, ?_⟩
  · intro x y
    cases y <;> cases x <;> rfl
  · rintro ⟨g,h⟩
    have absurdity : true = false := congrFun ((h false false).symm.trans (h false true)) true
    cases absurdity

end Z
