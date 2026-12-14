-- A switch toggles at time zero and every m ticks afterwards.
namespace Runs
def pulse (m : Nat) : Nat → Bool
  | 0 => false
  | n+1 => if n % m = 0 then !(pulse m n) else pulse m n

theorem target : ∀ m : Nat, 3 ≤ m → ∀ n : Nat,
    pulse m (n+m) = !(pulse m n) := by sorry
end Runs
