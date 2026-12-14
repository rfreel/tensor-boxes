import WindowSpec
namespace Runs
theorem classification (m k : Nat) (hm : 3 ≤ m) :
  RunLength m k ↔
    k = 2^m ∨ k = 2^(m-1) ∨ (∃ i ≤ m-2, k = 2^i) ∨
    k = 2^(m-1) + 1 ∨ (∃ i ≤ m-2, k = 2^m - 2^i) := by sorry
end Runs
