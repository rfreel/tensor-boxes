import WindowProof
import Witness
import Exclude

namespace Runs

theorem digitEq (m x y : Nat) : digit m x = digit m y ↔ seq m x = seq m y := by
  constructor
  · intro h
    rw [parity,parity,h]
  · intro h
    have a := (isZero m x).symm.trans ((congrArg (fun z => z = false) h).to_iff.trans (isZero m y))
    unfold digit at *
    omega

theorem hendel12 (m k : Nat) (hm : 3 ≤ m) (hk : 1 ≤ k) :
    (∃ b : Nat, ∀ j : Nat, j < k → digit m (b+j) = digit m (b+k+j)) ↔
      k < 2^(m-1) ∨ k = 2^m+1 ∨
      (∃ i, 1 ≤ i ∧ i ≤ m ∧ k = 2^m + 1 - 2^i) ∨
      (∃ i, m-1 ≤ i ∧ k = 2^i) := by
  simp only [digitEq]
  constructor
  · rintro ⟨b,h⟩
    exact exclude hm (b:=b) (k:=k) h
  · rintro (h|rfl|near|⟨i,hi,rfl⟩)
    · exact smallSquare hm (Nat.le_of_lt h)
    · exact ⟨_,plusSquare hm⟩
    · exact nearSquare hm near
    · obtain ⟨b,h⟩ := powerSquare hm hi
      exact ⟨b,fun j hj => congrArg Prod.fst (h j hj)⟩
end Runs
