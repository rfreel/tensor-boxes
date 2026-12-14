import Algebra
namespace Runs
theorem seed (m k : Nat) (lo : 0 < k) (hi : k ≤ m) : pulse m k = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [pulse, Nat.mod_eq_of_lt (by omega : k < m)]
    by_cases h : k = 0
    · subst k
      rfl
    · rw [ite_eq_right h]
      exact ih (by omega) (by omega)
end Runs
