-- A switch toggles at time zero and every m ticks afterwards.
namespace Runs
def pulse (m : Nat) : Nat → Bool
  | 0 => false
  | n+1 => if n % m = 0 then !(pulse m n) else pulse m n
end Runs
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
namespace Runs
theorem advance (m n : Nat) (h : pulse m (n+m) = !(pulse m n)) :
    pulse m (n+1+m) = !(pulse m (n+1)) := by
  rw [show n+1+m = n+m+1 by omega, pulse, pulse, Nat.add_mod_right, h]
  split <;> rfl
end Runs
namespace Runs
theorem target : ∀ m : Nat, 3 ≤ m → ∀ n : Nat,
    pulse m (n+m) = !(pulse m n) := by
  intro m hm n
  induction n with
  | zero =>
    rw [Nat.zero_add, seed m m (by omega) (by omega)]
    rfl
  | succ n ih => exact advance m n ih
end Runs
