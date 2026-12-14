import WindowProof
import Lift

namespace Runs

theorem digitEq (m x y : Nat) : digit m x = digit m y ↔ seq m x = seq m y := by
  constructor
  · intro h
    rw [parity,parity,h]
  · intro h
    have a := (isZero m x).symm.trans ((congrArg (fun z => z = false) h).to_iff.trans (isZero m y))
    unfold digit at *
    omega

theorem twoWords {m k x y : Nat}
    (pos : 0 < k) (norm : ∀ a b, Square m a k → Square m b k → Normal m a b k)
    (sx : Square m x k) (sy : Square m y k) (fx : seq m x=false) (fy : seq m y=true) :
    Square m x k ∧ Square m y k ∧ ¬ (∀ j, j<2*k → seq m (x+j)=seq m (y+j)) ∧
    (∀ j, j<2*k → digit m (x+j)+digit m (y+j)=1) ∧
    (∀ b, Square m b k → (∀ j, j<2*k → seq m (b+j)=seq m (x+j)) ∨
      (∀ j, j<2*k → seq m (b+j)=seq m (y+j))) := by
  have ne : ∀ j, j<2*k → digit m (x+j)≠digit m (y+j) := by
    intro j hj e
    have a := (norm x y sx sy j hj).mp ((digitEq _ _ _).mp e)
    simp [fx,fy] at a
  refine ⟨sx,sy,?_,?_,?_⟩
  · intro h
    exact ne 0 (by omega) ((digitEq _ _ _).mpr (h 0 (by omega)))
  · intro j hj
    have a := ne j hj
    unfold digit at *
    omega
  · intro b sb
    cases e : seq m b with
    | false => exact Or.inl fun j hj => (norm b x sb sx j hj).mpr (e.trans fx.symm)
    | true => exact Or.inr fun j hj => (norm b y sb sy j hj).mpr (e.trans fy.symm)

theorem hendel13 (m i : Nat) (hm : 3 ≤ m) (hi : m-1 ≤ i) :
    let k := 2^i
    let x := (2^(m+1)-1)*2^(i+1-m)
    let y := ((2^(m-1)-1)*2^(m+3)+(2^(m+2)-1))*2^(i+1-m)
    let square := fun b : Nat => ∀ j : Nat, j < k → digit m (b+j) = digit m (b+k+j)
    let same := fun a b : Nat => ∀ j : Nat, j < 2*k → digit m (a+j) = digit m (b+j)
    square x ∧ square y ∧ ¬ same x y ∧
    (∀ j : Nat, j < 2*k → digit m (x+j) + digit m (y+j) = 1) ∧
    (∀ b, square b → same b x ∨ same b y) := by
  simp only [digitEq]
  obtain ⟨t,rfl⟩ : ∃ t, i=m-1+t := ⟨i-(m-1),by omega⟩
  rw [show m-1+t+1-m=t by omega,Nat.pow_add 2 (m-1),Nat.pow_succ 2 m]
  obtain ⟨sy,fy⟩ := secondSeed hm
  have sx : Square m (2^m*2-1) (2^(depth m)) :=
    fun j hj => congrArg Prod.fst (seedSquare hm j hj)
  have fx := (oneBlock hm).2.2.2.2.2.2
  apply twoWords (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))
    (tower hm t).2 (grow hm sx t) (grow hm sy t)
  · rw [Nat.mul_comm,base m _ _ (by omega),fx]
  · rw [Nat.mul_comm,base m _ _ (by omega)]
    exact fy

-- Sharp for preserving output equality under simultaneous extension.
theorem depthSharp {m : Nat} (hm : 3 ≤ m) (d : Nat) :
    (∀ x, Stable m x (x+2^d)) ↔ depth m ≤ d := by
  constructor
  · intro all
    apply Classical.byContradiction
    intro bad
    have small := Nat.pow_lt_pow_right (a:=2) (by decide) (Nat.lt_of_not_ge bad)
    let x := 2^(depth m)-1
    have p := Nat.two_pow_pos (depth m)
    have e : x+1=2^(depth m) := by unfold x; omega
    have c := (oddFlip hm x).mpr (by rw [e]; exact Nat.dvd_refl _)
    have nc : ¬Cut m (2*(x+2^d)+1) := by
      intro c'
      have a := (oddFlip hm _).mp c'
      change 2^(depth m) ∣ x+2^d+1 at a
      rw [show x+2^d+1=2^d+2^(depth m) by omega,← Nat.dvd_add_iff_left
        (Nat.dvd_refl (2^(depth m)))] at a
      exact Nat.not_le_of_gt small (Nat.le_of_dvd (Nat.two_pow_pos _) a)
    simp only [Cut,Nat.add_sub_cancel,evenSeq m _ (by omega)] at nc c
    have h := all x 1 (by decide)
    cases a : seq m x <;> cases b : seq m (x+2^d) <;> 
      cases f : seq m (2*x+1) <;> cases g : seq m (2*(x+2^d)+1) <;> simp_all
  · intro h
    exact pairStable hm (Nat.pow_dvd_pow _ h)

theorem keySharp (m i : Nat) (hm : 3 ≤ m) (hi : m-1 ≤ i) (w : Nat) :
    (∀ x y, Square m x (2^i) → Square m y (2^i) →
      (∀ j, j<w → seq m (x+j)=seq m (y+j)) →
      (∀ j, j<2*2^i → seq m (x+j)=seq m (y+j))) ↔ keyWidth ≤ w := by
  unfold keyWidth
  constructor
  · intro h
    have a := hendel13 m i hm hi
    simp only [digitEq] at a
    obtain ⟨sx,sy,ne,_⟩ := a
    apply Classical.byContradiction
    intro hw
    exact ne (h _ _ sx sy (fun j hj => by omega))
  · intro hw
    obtain ⟨t,rfl⟩ : ∃ t, i=m-1+t := ⟨i-(m-1),by omega⟩
    rw [Nat.pow_add]
    intro x y sx sy eq j hj
    exact ((tower hm t).2 x y sx sy j hj).mpr (eq 0 (by omega))
end Runs
