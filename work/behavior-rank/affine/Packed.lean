import Complete
set_option autoImplicit false
namespace BehaviorRank.Affine.Packed

variable {n k a o d : Nat}
abbrev Signals (d : Nat) := Fin d → Nat
def lane (v : Signals d) (i : Nat) : Bits d := fun j => (v j).testBit i
def ones (n : Nat) := 2^(n+1) - 1
def units (d : Nat) : Signals d := fun j => 2^j.val

-- A stream contains one bit per test input, little endian. Bits above
-- the zero lane must vanish, including for intermediate affine values.
structure Rep (v : Signals d) (f : Bits n → Bits d) : Prop where
  basis : ∀ j : Fin n, lane v j.val = f (unit j)
  origin : lane v n = f zero
  high : ∀ i, n < i → lane v i = zero

def runCols : {m : Nat} → Mat m d → Signals m → Signals d
  | 0, _, _ => fun _ => 0
  | m+1, c, v => fun j => (if c 0 j then v 0 else 0) ^^^
      runCols (m := m) (fun i => c i.succ) (fun i => v i.succ) j

def apply (b : Map k d) (v : Signals k) (one : Nat) : Signals d :=
  fun j => runCols b.cols v j ^^^ (if b.bias j then one else 0)

theorem runLane (c : Mat k d) (v : Signals k) (i : Nat) :
    lane (runCols c v) i = mul c (lane v i) := by
  induction k with
  | zero => funext j; simp [lane, runCols, mul, zero]
  | succ k ih =>
    funext j
    have h := congrFun (ih (fun t => c t.succ) (fun t => v t.succ)) j
    change ((if c 0 j then v 0 else 0) ^^^ _).testBit i = _
    rw [Nat.testBit_xor]
    unfold lane at h
    rw [h, mul]
    simp only [add, lane]
    have aux (u : Bool) (b : Bits d) (z : Nat) (he : z.testBit i = u) :
        (if b j then z else 0).testBit i = (if u then b else zero) j := by
      cases u <;> cases hb : b j <;> simp [hb, zero, he]
    rw [aux _ _ _ rfl]
    rfl

theorem applyLane (b : Map k d) (v : Signals k) (w i : Nat) :
    lane (apply b v w) i = add (mul b.cols (lane v i))
      (if w.testBit i then b.bias else zero) := by
  funext j
  have h := congrFun (runLane b.cols v i) j
  change (runCols b.cols v j).testBit i = _ at h
  simp only [lane, apply, Nat.testBit_xor, h, add]
  cases hb : b.bias j <;> cases hw : w.testBit i <;> simp [zero, hb, hw]

theorem unitsRep (d : Nat) : Rep (units d) (id : Bits d → Bits d) := by
  constructor
  · intro j
    funext t
    simp [lane, units, Nat.testBit_two_pow, unit, Fin.ext_iff]
  · funext t
    simp [lane, units, zero, Nat.ne_of_lt t.isLt]
  · intro i hi
    funext t
    simp [lane, units, zero, Nat.ne_of_lt (Nat.lt_trans t.isLt hi)]

variable {v : Signals k} {f : Bits n → Bits k}

theorem Rep.map (h : Rep v f) (b : Map k d) :
    Rep (apply b v (ones n)) (fun x => b.eval (f x)) := by
  constructor
  · intro j
    rw [applyLane, h.basis, ones, Nat.testBit_two_pow_sub_one]
    simp [Map.eval, Nat.lt_succ_of_lt j.isLt]
  · rw [applyLane, h.origin, ones, Nat.testBit_two_pow_sub_one]
    simp [Map.eval]
  · intro i hi
    rw [applyLane, h.high i hi, ones, Nat.testBit_two_pow_sub_one, (linear _).atZero]
    simp [Nat.not_lt_of_ge hi]

theorem Rep.lin (h : Rep v f) (q : Mat k d) :
    Rep (runCols q v) (fun x => mul q (f x)) := by
  constructor
  · intro j
    rw [runLane, h.basis]
  · rw [runLane, h.origin]
  · intro i hi
    rw [runLane, h.high i hi, (linear _).atZero]

def equal (v w : Signals k) := decide (∀ j, v j = w j)

theorem equal_iff {w : Signals k} {g : Bits n → Bits k}
    (hv : Rep v f) (hw : Rep w g) (hf : Aff f) (hg : Aff g) :
    equal v w = true ↔ ∀ x, f x = g x := by
  rw [equal, decide_eq_true_eq]
  constructor
  · intro eq x
    have e := funext eq
    subst w
    exact congrFun (affExt hf hg (hv.origin.symm.trans hw.origin)
      (fun i => (hv.basis i).symm.trans (hw.basis i))) x
  · intro h j
    apply Nat.eq_of_testBit_eq
    intro i
    change lane v i j = lane w i j
    by_cases lt : i < n
    · rw [hv.basis ⟨i,lt⟩, hw.basis ⟨i,lt⟩, h]
    by_cases eq : i = n
    · subst i
      rw [hv.origin, hw.origin, h]
    have gt : n < i := by omega
    rw [hv.high i gt, hw.high i gt]

def follow (s : System n a o) (v : Signals n) : List (Fin a) → Signals o
  | [] => apply s.output v (ones n)
  | i :: w => follow s (apply (s.step i) v (ones n)) w

theorem followRep (s : System n a o) {v : Signals n} {f : Bits n → Bits n}
    (h : Rep v f) (w : List (Fin a)) :
    Rep (follow s v w) (fun x => Z.trace s.machine (f x) w) := by
  induction w generalizing v f with
  | nil => exact h.map s.output
  | cons i w ih => exact ih (h.map (s.step i))

def readings (s : System n a o) (p : Probes a o k) : Signals k :=
  fun j => follow s (units n) (p j).1 (p j).2

theorem readingsRep (s : System n a o) (p : Probes a o k) :
    Rep (readings s p) (observe s p) := by
  have h := fun j => followRep s (unitsRep n) (p j).1
  exact ⟨fun i => funext fun j => congrFun ((h j).basis i) (p j).2,
    funext fun j => congrFun (h j).origin (p j).2,
    fun i hi => funext fun j => congrFun ((h j).high i hi) (p j).2⟩

theorem shiftTest (h : Rep v f) (j : Fin k) :
    ((v j >>> n) ≠ 0) ↔ (v j).testBit n = true := by
  constructor
  · intro nz
    cases e : (v j).testBit n with
    | true => rfl
    | false =>
      exfalso
      apply nz
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_shiftRight, Nat.zero_testBit]
      cases i with
      | zero => exact e
      | succ i => exact congrFun (h.high _ (by omega : n < n + i.succ)) j
  · intro bit eq
    have e := congrArg (fun t : Nat => t.testBit 0) eq
    simp only [Nat.testBit_shiftRight, Nat.add_zero, Nat.zero_testBit, bit] at e
    contradiction

def clear (n : Nat) (v : Signals k) : Signals k :=
  fun j => v j ^^^ (if (v j >>> n) ≠ 0 then ones n else 0)

theorem clearRep (h : Rep v f) :
    Rep (clear n v) (fun x => add (f x) (f zero)) := by
  have e (i : Nat) : lane (clear n v) i =
      add (lane v i) (if i < n+1 then lane v n else zero) := by
    funext j
    simp only [clear, lane, Nat.testBit_xor, add, shiftTest h]
    cases hb : (v j).testBit n <;> by_cases hi : i < n+1 <;>
      simp [hb, hi, ones, Nat.testBit_two_pow_sub_one, lane, zero]
  constructor
  · intro j
    rw [e, h.basis, ite_eq_left (Nat.lt_succ_of_lt j.isLt), h.origin]
  · rw [e, ite_eq_left (Nat.lt_succ_self n), h.origin]
  · intro i hi
    rw [e, ite_eq_right (Nat.not_lt_of_ge hi), h.high i hi, plusZero]

-- Transposition of the k supplied section columns.
def columns (r : Mat k n) := runCols r (units k)

theorem columnsSpec (r : Mat k n) (i : Fin k) :
    lane (columns r) i.val = r i := by
  rw [columns, runLane, (unitsRep k).basis]
  exact onUnit _ _

def verify (s : System n a o) (c : Cert n k a o) : Bool :=
  let u := units n
  let labels := runCols c.rows u
  let w := ones n
  decide (0 < o ∧ k ≤ n ∧ ∀ j, (c.probes j).1.length ≤ n) &&
  equal (apply c.target.output labels w) (apply s.output u w) &&
  decide (∀ i, equal (apply (c.target.step i) labels w)
                (runCols c.rows (apply (s.step i) u w)) = true) &&
  equal (runCols c.rows (columns c.lifts)) (units k) &&
  equal (clear n (readings s c.probes)) labels

theorem verify_iff (s : System n a o) (c : Cert n k a o) :
    verify s c = true ↔ Laws s c := by
  have u := unitsRep n
  have v := u.lin c.rows
  have q := (linear c.rows).aff
  have act (i : Fin a) := equal_iff (v.map (c.target.step i))
    ((u.map (s.step i)).lin c.rows) ((c.target.step i).affine.comp q)
      (q.comp (s.step i).affine)
  have lift := equal_iff (((unitsRep k).lin c.lifts).lin c.rows) (unitsRep k)
    (q.comp (linear c.lifts).aff) (fun _ _ _ => rfl)
  have probe := equal_iff (clearRep (readingsRep s c.probes)) v (normalizedLin s c.probes).aff q
  have read := equal_iff (v.map c.target.output) (u.map s.output)
    (c.target.output.affine.comp q) s.output.affine
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq, columns, act, lift, probe, read]
  constructor
  · rintro ⟨⟨⟨⟨h, obs⟩, move⟩, inv⟩, probes⟩
    exact ⟨h, ⟨obs, fun x i => move i x⟩, inv, probes⟩
  · rintro ⟨h, ex, inv, probes⟩
    exact ⟨⟨⟨⟨h, ex.obs⟩, fun i x => ex.next x i⟩, inv⟩, probes⟩

theorem agree (s : System n a o) (c : Cert n k a o) :
    verify s c = checks s c := by
  apply Bool.eq_iff_iff.mpr
  rw [verify_iff, checks_iff]

theorem accepted (s : System n a o) (c : Cert n k a o) (ok : verify s c = true) :
    Objectives.B (mul c.rows) (Z.trace s.machine) (Z.trace c.target.machine) ∧
    ∀ m, ((∃ enc : Bits n → Bits m, ∃ view : Bits m → List (Fin a) → Bits o,
      ∀ x w, view (enc x) w = Z.trace s.machine x w) ↔ k ≤ m) := by
  rw [agree] at ok
  exact ⟨sound s c ok, fun _ => sharp s c ok⟩

theorem exists_iff (s : System n a o) :
    (∃ k, ∃ c : Cert n k a o, verify s c = true ∧ ∀ j, (c.probes j).1.length < k) ↔ 0 < o := by
  constructor
  · rintro ⟨_, c, h, _⟩
    exact ((verify_iff s c).mp h).1.1
  · intro pos
    obtain ⟨k, c, h, short⟩ := complete s pos
    exact ⟨k, c, (agree s c).trans h, short⟩

#print axioms verify_iff
#print axioms agree
#print axioms accepted
#print axioms exists_iff
end BehaviorRank.Affine.Packed
