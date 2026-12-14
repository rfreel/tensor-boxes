-- A deliberately false regression challenge. The switch fails at large widths.
namespace Runs
def pulse (m : Nat) : Nat → Bool
  | 0 => false
  | n+1 => if m < 8 ∧ n % m = 0 then !(pulse m n) else pulse m n
end Runs
namespace Runs
theorem zero : pulse 8 0 = false := rfl
end Runs
namespace Runs
theorem stopped (n : Nat) : pulse 8 n = false := by
  induction n with
  | zero => exact zero
  | succ n ih => simp [pulse, ih]
end Runs
namespace Runs
theorem target : ¬ (∀ m : Nat, 3 ≤ m → ∀ n : Nat,
    pulse m (n+m) = !(pulse m n)) := by
  intro h
  have bad := h 8 (by decide) 0
  simp [stopped] at bad
end Runs
