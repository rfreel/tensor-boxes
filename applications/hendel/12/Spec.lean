namespace Runs
-- Count consecutive low ones. Removing the last digit removes exactly one
-- possible ending position for a length-m string of ones.
def ones (n : Nat) : Nat :=
  if h : n = 0 then 0 else
    if n % 2 = 0 then 0 else ones (n/2) + 1
termination_by n
decreasing_by omega

def seq (m n : Nat) : Bool :=
  if h : n = 0 then false else
    if m ≤ ones n then !(seq m (n/2)) else seq m (n/2)
termination_by n
decreasing_by all_goals omega

def MaxZero (m b k : Nat) : Prop :=
  0 < k ∧ (b = 0 ∨ seq m (b-1) = true) ∧
  (∀ t, t < k → seq m (b+t) = false) ∧ seq m (b+k) = true

def Listed (m k : Nat) : Prop :=
  k = 2^m ∨ k = 2^(m-1) ∨ (∃ i ≤ m-2, k = 2^i) ∨
  k = 2^(m-1) + 1 ∨ (∃ i ≤ m-2, k = 2^m - 2^i)
end Runs
