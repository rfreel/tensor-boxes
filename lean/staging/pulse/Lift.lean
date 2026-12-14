import Seed
namespace Runs
theorem advance (m n : Nat) (h : pulse m (n+m) = !(pulse m n)) :
    pulse m (n+1+m) = !(pulse m (n+1)) := by
  rw [show n+1+m = n+m+1 by omega, pulse, pulse, Nat.add_mod_right, h]
  split <;> rfl
end Runs
