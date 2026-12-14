import Seed
namespace Runs
variable {m b k t : Nat}

theorem child (hm : 3 ≤ m) (d : 2^(depth m) ∣ k) (b j : Nat) :
    seq m (b+j) = seq m (b+2*k+j) ↔ seq m ((b+j)/2)=seq m ((b+j)/2+k) := by
  have h := pairStable hm d ((b+j)/2) ((b+j)%2) (by omega)
  rwa [show 2*((b+j)/2)+((b+j)%2)=b+j by omega,
      show 2*((b+j)/2+k)+((b+j)%2)=b+2*k+j by omega] at h

theorem up (hm : 3 ≤ m) (d : 2^(depth m) ∣ k) (s : Square m b k) :
    Square m (2*b) (2*k) := by
  intro j hj
  rw [child hm d,show (2*b+j)/2=b+j/2 by omega,show b+j/2+k=b+k+j/2 by omega]
  exact s _ (by omega)

def Located (m k t : Nat) := ∀ b, Square m b k → 2*k ∣ b+2^t

theorem down (hm : 3 ≤ m) (d : 2^(depth m) ∣ k) (loc : Located m k t)
    (b : Nat) : Descent m b k := by
  constructor
  · intro s
    have first : Square m (b/2) k := by
      intro j hj
      have h := (child hm d b (2*j)).mp (s _ (by omega))
      rwa [show (b+2*j)/2=b/2+j by omega,show b/2+j+k=b/2+k+j by omega] at h
    refine ⟨?_,first⟩
    have last : Square m ((b+1)/2) k := by
      intro j hj
      have h := (child hm d b (2*j+1)).mp (s _ (by omega))
      rwa [show (b+(2*j+1))/2=(b+1)/2+j by omega,
           show (b+1)/2+j+k=(b+1)/2+k+j by omega] at h
    have ev := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_mul_right 2 k) (loc _ first))
    have ev' := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_mul_right 2 k) (loc _ last))
    omega
  · rintro ⟨h,s⟩
    simpa only [show 2*(b/2)=b by omega] using up hm d s

theorem transport (hm : 3 ≤ m) (d : 2^(depth m) ∣ k) (loc : Located m k t)
    {x y : Nat} (sx : Square m x k) (sy : Square m y k) (h : Normal m x y k) :
    Normal m (2*x) (2*y) (2*k) := by
  have dd := Nat.dvd_trans d (Nat.dvd_mul_left k 2)
  intro j hj
  have a := sync (x:=x+j/2) (y:=y+j/2) hm (Nat.dvd_trans dd (loc _ sy))
    (Nat.dvd_trans dd (loc _ sx)) (by omega) (j%2) (by omega)
  rw [show 2*(x+j/2)+j%2=2*x+j by omega,show 2*(y+j/2)+j%2=2*y+j by omega] at a
  rw [a, h _ (by omega),evenSeq m x (by omega),evenSeq m y (by omega)]

theorem tower (hm : 3 ≤ m) (t : Nat) :
    let k := 2^(depth m)*2^t
    Located m k t ∧ (∀ x y, Square m x k → Square m y k → Normal m x y k) := by
  induction t with
  | zero =>
    simp only [Nat.pow_zero,Nat.mul_one,depth]
    constructor
    · intro b s
      rw [Nat.mul_comm,← dbl hm]
      exact seedPos hm s
    · intro x y sx sy j hj
      rw [seedFlat hm sx _ hj,seedFlat hm sy _ hj]
  | succ t ih =>
    let k := 2^(depth m)*2^t
    have d : 2^(depth m) ∣ k := Nat.dvd_mul_right _ _
    have e : 2^(depth m)*2^(t+1)=2*k := by
      rw [Nat.pow_succ,← Nat.mul_assoc,Nat.mul_comm _ 2]
    have split : ∀ b, Square m b (2*k) → ∃ x, b=2*x ∧ Square m x k := by
      intro b s
      obtain ⟨a,z⟩ := (down hm d ih.1 b).mp s
      exact ⟨b/2,by omega,z⟩
    dsimp only
    rw [e]
    constructor
    · intro b s
      obtain ⟨x,rfl,sx⟩ := split b s
      obtain ⟨q,h⟩ := ih.1 _ sx
      change x+2^t=2*k*q at h
      exact ⟨q,by rw [Nat.pow_succ,Nat.mul_assoc 2 (2*k) q]; omega⟩
    · intro b c sb sc
      obtain ⟨x,rfl,sx⟩ := split b sb
      obtain ⟨y,rfl,sy⟩ := split c sc
      exact transport hm d ih.1 sx sy (ih.2 x y sx sy)

theorem offset (hm : 3 ≤ m) (s : Square m b (2^(depth m)*2^t)) :
    ∃ q, b=2*(2^(depth m)*2^t)*q+phase (2^(depth m)*2^t) t := by
  obtain ⟨q,h⟩ := (tower hm t).1 _ s
  have := Nat.mul_le_mul_right (2^t) (show 1 ≤ 2^(depth m) from Nat.two_pow_pos _)
  rw [Nat.one_mul] at this
  have := Nat.two_pow_pos t
  unfold phase
  cases q with
  | zero => rw [Nat.mul_zero] at h; omega
  | succ q => exact ⟨q,by rw [Nat.mul_succ] at h; omega⟩

theorem grow (hm : 3 ≤ m) (s : Square m b (2^(depth m))) (t : Nat) :
    Square m (b*2^t) (2^(depth m)*2^t) := by
  induction t with
  | zero => simpa using s
  | succ t ih =>
    rw [Nat.pow_succ,← Nat.mul_assoc,← Nat.mul_assoc,Nat.mul_comm _ 2,Nat.mul_comm (2^(depth m)*2^t) 2]
    exact up hm (Nat.dvd_mul_right _ _) ih
end Runs
