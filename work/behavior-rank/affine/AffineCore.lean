import Behavior
set_option autoImplicit false
namespace BehaviorRank.Affine

variable {n k m : Nat}

def zero : Bits n := fun _ => false
def add (x y : Bits n) : Bits n := fun i => x i ^^ y i
def unit (j : Fin n) : Bits n := fun i => decide (i = j)
def cons (b : Bool) (x : Bits n) : Bits (n+1) := Fin.cases b x
def tail (x : Bits (n+1)) : Bits n := fun i => x i.succ
@[simp] theorem hd (b : Bool) (x : Bits n) : cons b x 0 = b := rfl
@[simp] theorem tl (b : Bool) (x : Bits n) (i : Fin n) : cons b x i.succ = x i := rfl
theorem splitBits (x : Bits (n+1)) : cons (x 0) (tail x) = x := by
  funext i
  cases i using Fin.cases <;> rfl

@[simp] theorem plusZero (x : Bits n) : add x zero = x := by funext i; simp [add, zero]
@[simp] theorem selfZero (x : Bits n) : add x x = zero := by funext i; simp [add, zero]
@[simp] theorem cancel (x y : Bits n) : add (add x y) y = x := by
  funext i
  simp [add]

def Lin (f : Bits n → Bits k) : Prop := ∀ x y, f (add x y) = add (f x) (f y)
def Aff (f : Bits n → Bits k) : Prop :=
  ∀ x y z, f (add (add x y) z) = add (add (f x) (f y)) (f z)

variable {f : Bits n → Bits k} {g : Bits k → Bits m}

theorem Lin.atZero (h : Lin f) : f zero = zero := by
  simpa using h zero zero
theorem Lin.aff (h : Lin f) : Aff f := by
  intro x y z
  rw [h, h]
theorem Aff.comp (hg : Aff g) (hf : Aff f) : Aff (fun x => g (f x)) := by
  intro x y z
  dsimp only
  rw [hf, hg]
theorem Aff.center (h : Aff f) : Lin (fun x => add (f x) (f zero)) := by
  intro x y
  have e := h x y zero
  rw [plusZero] at e
  dsimp only
  rw [e, cancel]
  funext i
  simp only [add]
  cases f x i <;> cases f y i <;> cases f zero i <;> rfl

-- Matrix specified by its columns. Column j is bit j of every row mask.
abbrev Mat (n k : Nat) := Fin n → Bits k
def mul : {d : Nat} → Mat d k → Bits d → Bits k
  | 0, _, _ => zero
  | d+1, c, x => add (if x 0 then c 0 else zero)
      (mul (d := d) (fun i => c i.succ) (tail x))

theorem linear (c : Mat n k) : Lin (mul c) := by
  induction n with
  | zero => intro x y; simp [mul]
  | succ n ih =>
    intro x y
    have e : tail (add x y) = add (tail x) (tail y) := rfl
    simp only [mul, e, ih (fun i => c i.succ) _ _]
    funext i
    simp only [add]
    have bit (a b : Bool) (u v : Bool) :
        ((if a ^^ b then c 0 else zero) i ^^ (u ^^ v)) =
        (((if a then c 0 else zero) i ^^ u) ^^ ((if b then c 0 else zero) i ^^ v)) := by
      cases a <;> cases b <;> simp [zero, Bool.xor_left_comm, Bool.xor_comm]
    exact bit (x 0) (y 0) _ _

theorem onUnit (c : Mat n k) (j : Fin n) : mul c (unit j) = c j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    cases j using Fin.cases with
    | zero =>
      have e : tail (unit (0 : Fin (n+1))) = zero := by funext i; simp [tail, unit, zero, Fin.succ_ne_zero]
      rw [mul, e, (linear _).atZero, plusZero]
      simp [unit]
    | succ j =>
      have e : tail (unit j.succ) = unit j := by funext i; simp [tail, unit]
      rw [mul, e, ih]
      funext i
      simp [unit, add, zero, Ne.symm (Fin.succ_ne_zero j)]

-- No assumption on a function away from the tested points is implicit.
theorem linExt {p : Bits n → Bits k} (hf : Lin f) (hp : Lin p)
    (u : ∀ i, f (unit i) = p (unit i)) : f = p := by
  induction n with
  | zero =>
    funext x
    have e : x = zero := funext fun i => Fin.elim0 i
    rw [e, hf.atZero, hp.atZero]
  | succ n ih =>
    let t : Bits n → Bits (n+1) := cons false
    have ht : Lin t := by
      intro x y
      funext i
      cases i using Fin.cases <;> rfl
    have et : (fun x => f (t x)) = (fun x => p (t x)) := by
      apply ih (fun x y => by rw [ht x y, hf]) (fun x y => by rw [ht x y, hp])
      intro i
      have e : t (unit i) = unit i.succ := by
        funext j
        cases j using Fin.cases <;> simp [t, unit, Ne.symm (Fin.succ_ne_zero i)]
      rw [e, u]
    funext x
    have ex : x = add (if x 0 then unit 0 else zero) (t (tail x)) := by
      funext i
      cases i using Fin.cases <;> cases b : x 0 <;> simp [t, add, unit, zero, tail, Fin.succ_ne_zero]
    have h : f (if x 0 then unit 0 else zero) = p (if x 0 then unit 0 else zero) := by
      split
      · exact u _
      · rw [hf.atZero, hp.atZero]
    rw [ex, hf, hp, h, congrFun et (tail x)]

theorem affExt {p : Bits n → Bits k} (hf : Aff f) (hp : Aff p)
    (z : f zero = p zero) (u : ∀ i, f (unit i) = p (unit i)) : f = p := by
  have e := linExt hf.center hp.center (fun i => by rw [u, z])
  funext x
  have a : add (f x) (f zero) = add (p x) (p zero) := congrFun e x
  rw [z] at a
  simpa using congrArg (fun y => add y (p zero)) a

structure Map (n k : Nat) where
  cols : Mat n k
  bias : Bits k

def Map.eval (a : Map n k) (x : Bits n) := add (mul a.cols x) a.bias
theorem Map.affine (a : Map n k) : Aff a.eval := by
  intro x y z
  simp only [eval, linear a.cols _ _]
  funext i
  simp only [add]
  cases mul a.cols x i <;> cases mul a.cols y i <;>
    cases mul a.cols z i <;> cases a.bias i <;> rfl

def matrix (f : Bits n → Bits k) : Mat n k := fun i => f (unit i)
theorem Lin.repr (h : Lin f) : mul (matrix f) = f :=
  linExt (linear _) h (fun i => onUnit _ i)
def encodeMap (f : Bits n → Bits k) : Map n k :=
  ⟨matrix (fun x => add (f x) (f zero)), f zero⟩
theorem Aff.repr (h : Aff f) : (encodeMap f).eval = f := by
  funext x
  simp only [Map.eval, encodeMap, h.center.repr, cancel]
end BehaviorRank.Affine
