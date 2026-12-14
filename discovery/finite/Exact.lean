module
public import Third
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
@[expose] public section
theorem beaver_math_olympiad_problem_3 (a : ℕ → ℕ) (a_ini : a 0 = 2)
    (raw : ∀ n, a (n+1) = a n + 2 ^ (padicValNat 2 (a n) + 2) - 1) :
    ¬ ∃ n k : ℕ, a n = 4^k := by
  have a_rec (n : ℕ) : a (n+1) = a n + 4 * 2 ^ (padicValNat 2 (a n)) - 1 := by
    rw [raw,pow_add,Nat.mul_comm 4]; rfl
  have pos (n : ℕ) : a n ≠ 0 := by
    cases n with
    | zero => omega
    | succ n => rw [a_rec]; have := Nat.two_pow_pos (padicValNat 2 (a n)); omega
  apply third a (fun n => padicValNat 2 (a n)) a_ini
  · intro i
    obtain ⟨z,hz⟩ := pow_multiplicity_dvd 2 (a i)
    have odd : z%2=1 := by
      by_contra h
      apply pow_succ_multiplicity_not_dvd (p:=2) (pos i)
      refine ⟨z/2,?_⟩
      rw [pow_succ,mul_assoc,show 2*(z/2)=z by omega]
      exact hz
    exact ⟨z/2,by rw [show 2*(z/2)+1=z by omega]; simpa only [Nat.padicValNat_def] using hz⟩
  · intro i
    rw [a_rec]
    have := Nat.two_pow_pos (padicValNat 2 (a i))
    omega
#print axioms beaver_math_olympiad_problem_3
