import Seed
namespace Runs
theorem stopped (n : Nat) : pulse 8 n = false := by
  induction n with
  | zero => exact zero
  | succ n ih => simp [pulse, ih]
end Runs
