import WindowSpec
namespace Runs

theorem hendel12 (m k : Nat) (hm : 3 ≤ m) (hk : 1 ≤ k) :
    (∃ b : Nat, ∀ j : Nat, j < k → digit m (b+j) = digit m (b+k+j)) ↔
      k < 2^(m-1) ∨ k = 2^m+1 ∨
      (∃ i, 1 ≤ i ∧ i ≤ m ∧ k = 2^m + 1 - 2^i) ∨
      (∃ i, m-1 ≤ i ∧ k = 2^i) := by sorry

end Runs
