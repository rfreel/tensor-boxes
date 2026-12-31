import AffineCheck
set_option autoImplicit false
namespace BehaviorRank.Affine
variable {n a o k : Nat} (s : System n a o)

def bit (p : Probe a o) (x : Bits n) :=
  Z.trace s.machine x p.1 p.2 ^^ Z.trace s.machine zero p.1 p.2

theorem bitAdd (p : Probe a o) (x y : Bits n) :
    bit s p (add x y) = (bit s p x ^^ bit s p y) :=
  congrFun ((traceAffine s p.1).center x y) p.2

theorem bitEq (p : Probe a o) (x y : Bits n) :
    bit s p x = bit s p y ↔
      Z.trace s.machine x p.1 p.2 = Z.trace s.machine y p.1 p.2 := by
  unfold bit
  cases Z.trace s.machine x p.1 p.2 <;> cases Z.trace s.machine y p.1 p.2 <;>
    cases Z.trace s.machine zero p.1 p.2 <;> decide

def grow (p : Probes a o k) (b : Probe a o) : Probes a o (k+1) := Fin.cases b p

-- A failed factorization gives a kernel direction flipping exactly the new bit.
theorem extend (p : Probes a o k) (onto : Function.Surjective (normalized s p))
    (b : Probe a o) (x y : Bits n) (e : normalized s p x = normalized s p y)
    (diff : bit s b x ≠ bit s b y) :
    Function.Surjective (normalized s (grow p b)) := by
  intro label
  obtain ⟨u, hu⟩ := onto (tail label)
  have flip : bit s b (add x y) = true := by
    rw [bitAdd]
    cases h : bit s b x <;> cases g : bit s b y <;> simp_all only [ne_eq, not_true_eq_false] <;> rfl
  have sameTail : normalized s p (add u (add x y)) = tail label := by
    rw [normalizedLin s p u, normalizedLin s p x, e, selfZero, plusZero, hu]
  have make (v : Bits n) (ht : normalized s p v = tail label)
      (hb : bit s b v = label 0) : normalized s (grow p b) v = label := by
    funext i
    cases i using Fin.cases with
    | zero => exact hb
    | succ j => exact congrFun ht j
  by_cases h : bit s b u = label 0
  · exact ⟨u, make u hu h⟩
  · refine ⟨_, make _ sameTail ?_⟩
    rw [bitAdd, flip]
    cases e₁ : bit s b u <;> cases e₂ : label 0 <;> simp_all only [ne_eq, not_true_eq_false] <;> rfl

theorem liftsExist (p : Probes a o k) (onto : Function.Surjective (normalized s p)) :
    ∃ r : Mat k n, ∀ y, normalized s p (mul r y) = y := by
  let r := fun i => Classical.choose (onto (unit i))
  have h (i : Fin k) : normalized s p (r i) = unit i := Classical.choose_spec (onto (unit i))
  refine ⟨r, ?_⟩
  rw [← (normalizedLin s p).repr] at h ⊢
  exact (section_iff _ _).mp h

theorem bound (p : Probes a o k) (onto : Function.Surjective (normalized s p)) : k ≤ n := by
  obtain ⟨r, h⟩ := liftsExist s p onto
  apply width (f := mul r)
  intro x y e
  rw [← h x, ← h y, e]

-- At stage k all selected words have length strictly below k.
-- If a new reading is needed, one prepended command suffices.
theorem finish (positive : 0 < o) (fuel : Nat)
    (p : Probes a o k) (room : n ≤ k + fuel)
    (short : ∀ j, (p j).1.length < k)
    (onto : Function.Surjective (normalized s p)) :
    ∃ d, ∃ c : Cert n d a o, checks s c = true ∧ ∀ j, (c.probes j).1.length < d := by
  induction fuel generalizing k with
  | _ =>
    have le := bound s p onto
    by_cases stable : ∀ b : Probe a o, b.1.length ≤ k → ∀ x y,
        normalized s p x = normalized s p y → bit s b x = bit s b y
    · obtain ⟨r, lift⟩ := liftsExist s p onto
      let read := fun y => s.output.eval (mul r y)
      let move := fun i y => normalized s p ((s.step i).eval (mul r y))
      have hr : Aff read := s.output.affine.comp (linear r).aff
      have hm (i) : Aff (move i) := (normalizedLin s p).aff.comp
        ((s.step i).affine.comp (linear r).aff)
      let t : System k a o := ⟨encodeMap read, fun i => encodeMap (move i)⟩
      let c : Cert n k a o := ⟨t, matrix (normalized s p), r, p⟩
      refine ⟨k, c, (checks_iff s c).mpr ?_, short⟩
      refine ⟨⟨positive, le, fun j => Nat.le_trans (Nat.le_of_lt (short j)) le⟩, ?_, ?_, ?_⟩
      · change Z.Exact s.machine t.machine (mul (matrix (normalized s p)))
        rw [(normalizedLin s p).repr]
        constructor
        · intro x
          change (encodeMap read).eval (normalized s p x) = s.output.eval x
          rw [hr.repr]
          funext j
          exact (bitEq s ([], j) _ x).mp (stable ([], j) (Nat.zero_le _) _ x (lift _))
        · intro x i
          change (encodeMap (move i)).eval (normalized s p x) =
            normalized s p ((s.step i).eval x)
          rw [(hm i).repr]
          funext j
          let b : Probe a o := (i :: (p j).1, (p j).2)
          have hb : b.1.length ≤ k := short j
          apply (bitEq s (p j) ((s.step i).eval (mul r (normalized s p x)))
            ((s.step i).eval x)).mpr
          exact (bitEq s b _ x).mp (stable b hb _ x (lift _))
      · change ∀ y, mul (matrix (normalized s p)) (mul r y) = y
        rw [(normalizedLin s p).repr]
        exact lift
      · exact fun x => (congrFun (normalizedLin s p).repr x).symm
    · simp only [Classical.not_forall] at stable
      obtain ⟨b, length, x, y, eq, ne⟩ := stable
      have onto' := extend s p onto b x y eq ne
      have hn := bound s _ onto'
      have short' : ∀ i, (grow p b i).1.length < k+1 := by
        intro i
        cases i using Fin.cases with
        | zero => exact Nat.lt_succ_of_le length
        | succ j => exact Nat.lt_succ_of_lt (short j)
      first | omega | (rename_i fuel ih; exact ih (grow p b) (by omega) short' onto')

theorem complete (positive : 0 < o) :
    ∃ k, ∃ c : Cert n k a o, checks s c = true ∧ ∀ j, (c.probes j).1.length < k := by
  let p : Probes a o 0 := fun j => Fin.elim0 j
  exact finish s positive n p (by omega) (fun j => Fin.elim0 j)
    (fun y => ⟨zero, funext fun i => Fin.elim0 i⟩)

#print axioms complete
end BehaviorRank.Affine
