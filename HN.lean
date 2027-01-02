import Std
set_option autoImplicit false
namespace HN
-- All amounts in common integer units after clearing positive denominators.
structure Edge where
  u : Nat
  v : Nat
  a : Int
  b : Int
  c : Int

abbrev SetV := Nat → Bool
def total {α : Type} (xs : List α) (f : α → Int) := (xs.map f).sum
theorem plus {α : Type} (xs : List α) (f g : α → Int) :
    total xs (fun i => f i + g i) = total xs f + total xs g := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp only [total, List.map_cons, List.sum_cons] at *; omega

def pay (s : SetV) (e : Edge) :=
  (if s e.u then e.a else 0) + (if s e.v then e.b else 0)
def inside (s : SetV) (e : Edge) := if s e.u && s e.v then e.c else 0
def cut (s : SetV) (e : Edge) :=
  if s e.u then (if s e.v then 0 else e.a) else (if s e.v then e.b else 0)
def ok (p : SetV) (e : Edge) : Prop :=
  0 ≤ e.a ∧ 0 ≤ e.b ∧ e.a + e.b = e.c ∧
  (p e.u = true → p e.v = false → e.a = 0) ∧
  (p e.v = true → p e.u = false → e.b = 0)

theorem edges (es : List Edge) (p s : SetV) (h : ∀ e ∈ es, ok p e) :
    total es (pay p) = total es (inside p) ∧
    total es (pay s) = total es (inside s) + total es (cut s) ∧
    0 ≤ total es (cut s) := by
  induction es with
  | nil => simp [total]
  | cons e es ih =>
    have ih' := ih (fun f hf => h f (List.mem_cons_of_mem _ hf))
    obtain ⟨a,b,c,d,k⟩ := h e (by simp)
    have hp : pay p e = inside p e := by
      cases l : p e.u <;> cases r : p e.v <;> simp [pay,inside,l,r] at * <;> omega
    have hs : pay s e = inside s e + cut s e ∧ 0 ≤ cut s e := by
      cases l : s e.u <;> cases r : s e.v <;> simp [pay,inside,cut,l,r] <;> omega
    simp only [total, List.map_cons, List.sum_cons] at ih' ⊢
    omega

def sel (s : SetV) (x : Nat → Int) (i : Nat) := if s i then x i else 0
def missed (p s : SetV) (z : Nat → Int) (i : Nat) :=
  if p i && !s i then z i else 0
def extra (p s : SetV) (z : Nat → Int) (i : Nat) :=
  if s i && !p i then -z i else 0
def sub (s p : SetV) (vs : List Nat) := ∀ i ∈ vs, s i = true → p i = true

theorem vertices (vs : List Nat) (p s : SetV) (y b : Nat → Int)
    (h : ∀ i ∈ vs, p i = true ↔ b i ≤ y i) :
    let z := fun i => y i - b i
    total vs (sel p y) - total vs (sel p b) - (total vs (sel s y) - total vs (sel s b)) =
      total vs (missed p s z) + total vs (extra p s z) ∧
    0 ≤ total vs (missed p s z) ∧ 0 ≤ total vs (extra p s z) ∧
    (total vs (extra p s z) = 0 → sub s p vs) := by
  induction vs with
  | nil => simp [total,sub]
  | cons i vs ih =>
    have ih' := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    have hi := h i (by simp)
    simp only [total, List.map_cons, List.sum_cons] at ih' ⊢
    refine ⟨?_,?_,?_,?_⟩
    all_goals try (cases l : p i <;> cases r : s i <;> simp [sel,missed,extra,l,r] at hi ⊢ <;> omega)
    intro hz j hj hs
    have nn : 0 ≤ extra p s (fun k => y k - b k) i := by
      cases l : p i <;> cases r : s i <;> simp [extra,l,r] at hi ⊢ <;> omega
    rcases List.mem_cons.mp hj with eq | rest
    · subst j; cases l : p i <;> simp [extra,l,hs] at hi hz ⊢ <;> omega
    · exact ih'.2.2.2 (by omega) j rest hs

def atV (j : Nat) (e : Edge) :=
  (if j = e.u then e.a else 0) + (if j = e.v then e.b else 0)

theorem single (vs : List Nat) (nd : vs.Nodup) (i : Nat) (hi : i ∈ vs)
    (s : SetV) (a : Int) :
    total vs (fun j => if s j then (if j = i then a else 0) else 0) =
    if s i then a else 0 := by
  induction vs with
  | nil => simp at hi
  | cons x xs ih =>
    obtain ⟨hn,hx⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hi with h | h
    · subst x
      have z : ∀ ys : List Nat, i ∉ ys →
          total ys (fun j => if s j then (if j = i then a else 0) else 0) = 0 := by
        intro ys
        induction ys with
        | nil => simp [total]
        | cons k ks ik =>
          simp only [List.mem_cons,not_or]
          intro hh
          have e := ik hh.2
          simp [total,Ne.symm hh.1] at e ⊢
          exact e
      have e := z xs hn
      simp [total,e] at *
      all_goals omega
    · have ne : x ≠ i := by intro e; subst x; contradiction
      have eq := ih hx h
      simp [total,ne] at eq ⊢
      exact eq

theorem count (vs : List Nat) (nd : vs.Nodup) (es : List Edge)
    (ends : ∀ e ∈ es, e.u ∈ vs ∧ e.v ∈ vs) (s : SetV) :
    total vs (sel s (fun i => total es (atV i))) = total es (pay s) := by
  induction es with
  | nil =>
    induction vs <;> simp_all [sel,total]
  | cons e es ih =>
    obtain ⟨l,r⟩ := ends e (by simp)
    have a := single vs nd e.u l s e.a
    have b := single vs nd e.v r s e.b
    have c := ih (fun f hf => ends f (List.mem_cons_of_mem _ hf))
    let u := fun j => if s j then (if j = e.u then e.a else 0) else 0
    let v := fun j => if s j then (if j = e.v then e.b else 0) else 0
    have split : sel s (fun i => total (e :: es) (atV i)) =
        fun j => (u j + v j) + sel s (fun i => total es (atV i)) j := by
      funext j
      cases h : s j <;> simp [sel,total,u,v,h,atV]
    rw [split,plus,plus,c]
    change total vs u = _ at a
    change total vs v = _ at b
    rw [a,b]
    rfl

def score (vs : List Nat) (es : List Edge) (b : Nat → Int) (s : SetV) :=
  total es (inside s) - total vs (sel s b)

theorem dual_loss (vs : List Nat) (nd : vs.Nodup) (es : List Edge)
    (ends : ∀ e ∈ es, e.u ∈ vs ∧ e.v ∈ vs)
    (p s : SetV) (b : Nat → Int)
    (orient : ∀ e ∈ es, ok p e)
    (threshold : ∀ i ∈ vs, p i = true ↔ b i ≤ total es (atV i)) :
    let z := fun i => total es (atV i) - b i
    score vs es b p - score vs es b s =
      total vs (missed p s z) + total vs (extra p s z) + total es (cut s) ∧
    0 ≤ total vs (missed p s z) ∧ 0 ≤ total vs (extra p s z) ∧ 0 ≤ total es (cut s) ∧
    score vs es b s ≤ score vs es b p ∧
    (score vs es b s = score vs es b p → sub s p vs) := by
  have v := vertices vs p s (fun i => total es (atV i)) b threshold
  have e := edges es p s orient
  rw [count vs nd es ends p,count vs nd es ends s] at v
  unfold score
  dsimp only at *
  refine ⟨by omega, v.2.1, v.2.2.1, e.2.2, by omega, ?_⟩
  intro eq
  exact v.2.2.2 (by omega)
#print axioms dual_loss
end HN
namespace HN
-- edge amounts, slopes and t use the same positive common scale.
structure Certificate (vs : List Nat) (es : List Edge) (w μ : Nat → Int) : Prop where
  unique : vs.Nodup
  ends : ∀ e ∈ es, e.u ∈ vs ∧ e.v ∈ vs
  weights : ∀ i ∈ vs, 0 < w i
  balance : ∀ i ∈ vs, total es (atV i) = μ i * w i
  split : ∀ e ∈ es, 0 ≤ e.a ∧ 0 ≤ e.b ∧ e.a + e.b = e.c
  later : ∀ e ∈ es, (μ e.v < μ e.u → e.a = 0) ∧ (μ e.u < μ e.v → e.b = 0)

theorem certificate_loss {vs : List Nat} {es : List Edge} {w μ : Nat → Int}
    (cert : Certificate vs es w μ) (t : Int) (s : SetV) :
    let p := fun i => decide (t ≤ μ i)
    let b := fun i => t * w i
    let z := fun i => total es (atV i) - b i
    score vs es b p - score vs es b s =
      total vs (missed p s z) + total vs (extra p s z) + total es (cut s) ∧
    0 ≤ total vs (missed p s z) ∧ 0 ≤ total vs (extra p s z) ∧ 0 ≤ total es (cut s) ∧
    score vs es b s ≤ score vs es b p ∧
    (score vs es b s = score vs es b p → sub s p vs) := by
  apply dual_loss vs cert.unique es cert.ends
  · intro e he
    obtain ⟨a,b,c⟩ := cert.split e he
    refine ⟨a,b,c,?_,?_⟩
    · simp; intro h k; exact (cert.later e he).1 (by omega)
    · simp; intro h k; exact (cert.later e he).2 (by omega)
  · intro i hi
    have hp := cert.weights i hi
    rw [cert.balance i hi, decide_eq_true_eq]
    exact ⟨fun h => Int.mul_le_mul_of_nonneg_right h (by omega),
           fun h => Int.le_of_mul_le_mul_right h hp⟩
#print axioms certificate_loss
end HN
