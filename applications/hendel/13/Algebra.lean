import Generated
import Witness
namespace Runs
variable {m x y k : Nat}

theorem oddFlip (hm : 3 ≤ m) (x : Nat) :
    Cut m (2*x+1) ↔ 2^(m-1) ∣ x+1 := by
  have twice : ∀ p, 2^m*p = 2*(2^(m-1)*p) := by
    intro p
    rw [dbl hm,Nat.mul_comm (2^(m-1)) 2,Nat.mul_assoc]
  constructor
  · intro c
    obtain ⟨p,h⟩ := oddMarker hm c (by omega)
    rw [twice] at h
    exact ⟨p,by omega⟩
  · rintro ⟨p,h⟩
    have e := twice p
    have := big hm
    cases p with
    | zero => simp at h
    | succ p =>
      rw [Nat.mul_succ (2^m)] at e
      rw [show 2*x+1 = 2^m*p+(2^m-1) by omega]
      exact marker hm p

theorem boolLink (a b c d : Bool) (h : a ≠ b ↔ c ≠ d) : b = d ↔ a = c := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

theorem sync (hm : 3 ≤ m) {u v : Nat} (dx : 2^(depth m) ∣ u)
    (dy : 2^(depth m) ∣ v) (e : x+u=y+v) : Stable m x y := by
  intro a ha
  rcases (show a=0 ∨ a=1 by omega) with rfl|rfl
  · simp only [Nat.add_zero,evenSeq m _ (by omega)]
  have h : Cut m (2*x+1) ↔ Cut m (2*y+1) := by
    unfold depth at dx dy
    rw [oddFlip hm,oddFlip hm,Nat.dvd_add_iff_left dx,
        show x+1+u=y+1+v by omega,← Nat.dvd_add_iff_left dy]
  simp only [Cut,Nat.add_sub_cancel,evenSeq m _ (by omega)] at h
  exact boolLink _ _ _ _ h

theorem pairStable (hm : 3 ≤ m) (d : 2^(depth m) ∣ k) (x : Nat) :
    Stable m x (x+k) := sync hm d (Nat.dvd_zero _) (by omega)
end Runs
