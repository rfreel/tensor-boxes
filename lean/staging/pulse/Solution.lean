import Lift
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
