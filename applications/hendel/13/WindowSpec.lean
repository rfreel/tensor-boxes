namespace Runs
-- Directly inspect the lowest m binary digits.
def hit : Nat → Nat → Bool
  | 0, _ => true
  | m+1, n => decide (n % 2 = 1) && hit m (n/2)

-- Count windows, shifting by only one place after a match.
def countWindows (m n : Nat) : Nat :=
  if h : n = 0 then 0 else
    countWindows m (n/2) + (if hit m n then 1 else 0)
termination_by n
decreasing_by omega

def digit (m n : Nat) := countWindows m n % 2

def RunLength (m k : Nat) :=
  ∃ b : Nat, 0 < k ∧ (b = 0 ∨ digit m (b-1) = 1) ∧
    (∀ t, t < k → digit m (b+t) = 0) ∧ digit m (b+k) = 1
end Runs
