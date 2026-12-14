import ExactProof
import WindowSpec
namespace Runs
theorem matchIff (m n : Nat) : hit m n = true ↔ m ≤ ones n := by
  induction m generalizing n with
  | zero => simp [hit]
  | succ m ih =>
    rw [hit,Bool.and_eq_true,decide_eq_true_eq,ih]
    conv => rhs; rw [ones]
    split
    · omega
    · split <;> omega

theorem parity (m n : Nat) : seq m n = decide (digit m n = 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold digit
    rw [seq, countWindows]
    by_cases hn : n = 0
    · simp [hn]
    rw [dite_eq_right hn,dite_eq_right hn, ih (n/2) (by omega)]
    unfold digit
    by_cases h : m ≤ ones n
    · rw [ite_eq_left h,ite_eq_left ((matchIff m n).mpr h)]
      by_cases e : countWindows m (n/2) % 2 = 1
      · rw [decide_eq_true e,decide_eq_false (by omega)]
        rfl
      · rw [decide_eq_false e,decide_eq_true (by omega)]
        rfl
    · rw [ite_eq_right h,ite_eq_right (mt (matchIff m n).mp h),Nat.add_zero]

theorem isZero (m n : Nat) : seq m n = false ↔ digit m n = 0 := by
  rw [parity,decide_eq_false_iff_not]
  unfold digit
  omega

theorem classification (m k : Nat) (hm : 3 ≤ m) :
  RunLength m k ↔
    k = 2^m ∨ k = 2^(m-1) ∨ (∃ i ≤ m-2, k = 2^i) ∨
    k = 2^(m-1) + 1 ∨ (∃ i ≤ m-2, k = 2^m - 2^i) := by
  change RunLength m k ↔ Listed m k
  rw [← exactSpectrum m k hm]
  unfold RunLength MaxZero
  simp only [isZero]
  simp only [parity,decide_eq_true_eq]
end Runs
