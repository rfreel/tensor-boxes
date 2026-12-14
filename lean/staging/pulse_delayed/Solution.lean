import Lift
namespace Runs
theorem target : ¬ (∀ m : Nat, 3 ≤ m → ∀ n : Nat,
    pulse m (n+m) = !(pulse m n)) := by
  intro h
  have bad := h 8 (by decide) 0
  simp [stopped] at bad
end Runs
