import Spec
namespace Runs
def Cut (m n : Nat) := seq m (n-1) ≠ seq m n

theorem evenOnes (q : Nat) : ones (2*q) = 0 := by
  rw [ones]
  split
  · rfl
  · rw [ite_eq_left (by omega)]

theorem oddOnes (q : Nat) : ones (2*q+1) = ones q + 1 := by
  rw [ones, dite_eq_right (by omega), ite_eq_right (by omega)]
  rw [show (2*q+1)/2 = q by omega]

theorem evenSeq (m q : Nat) (hm : 0 < m) : seq m (2*q) = seq m q := by
  rw [seq]
  split
  · have : q = 0 := by omega
    subst q
    rw [seq,dite_eq_left rfl]
  · rw [evenOnes,ite_eq_right (by omega),show 2*q/2 = q by omega]

theorem oddSeq (m q : Nat) : seq m (2*q+1) =
    if m ≤ ones q + 1 then !(seq m q) else seq m q := by
  rw [seq,dite_eq_right (by omega),oddOnes,show (2*q+1)/2 = q by omega]

theorem base (m q j : Nat) (hm : 0 < m) : seq m (2^j*q) = seq m q := by
  induction j generalizing q with
  | zero => simp
  | succ j ih =>
    rw [Nat.pow_succ,Nat.mul_assoc,ih,evenSeq m q hm]

theorem low (m q j : Nat) (hm : 0 < m) (h : ones q + j < m)
    (t : Nat) (ht : t < 2^j) : seq m (2^j*q+t) = seq m q := by
  induction j generalizing q t with
  | zero =>
    have : t = 0 := by simpa using ht
    simp [this]
  | succ j ih =>
    rw [Nat.pow_succ,Nat.mul_assoc]
    rw [Nat.pow_succ] at ht
    by_cases small : t < 2^j
    · rw [ih (2*q) (by rw [evenOnes]; omega) t small, evenSeq m q hm]
    · rw [show 2^j*(2*q)+t = 2^j*(2*q+1)+(t-2^j) by rw [Nat.mul_add,Nat.mul_one]; omega]
      rw [ih (2*q+1) (by rw [oddOnes]; omega) _ (by omega),oddSeq,ite_eq_right (by omega)]

theorem cuts (m q j : Nat) (hm : 0 < m) (hj : j ≤ m) (t : Nat)
    (ht : 0 < t) (lt : t < 2^j) :
    Cut m (2^j*q+t) ↔ ∃ i < j, m+i ≤ ones q+j ∧ t+2^i = 2^j := by
  induction j generalizing q t with
  | zero => simp at lt; omega
  | succ j ih =>
    rw [Nat.pow_succ,Nat.mul_assoc]
    rw [Nat.pow_succ] at lt
    have hp := Nat.two_pow_pos j
    have left : ∀ u, u < 2^j → seq m (2^j*(2*q)+u) = seq m q := by
      intro u hu
      rw [low m (2*q) j hm (by rw [evenOnes]; omega) u hu,evenSeq m q hm]
    rcases Nat.lt_trichotomy t (2^j) with h|h|h
    · constructor
      · intro ne
        exfalso
        apply ne
        rw [show 2^j*(2*q)+t-1 = 2^j*(2*q)+(t-1) by omega,left _ (by omega),left t h]
      · rintro ⟨i,hi,_,e⟩
        have := Nat.pow_le_pow_right (n:=2) (by decide) (show i ≤ j by omega)
        omega
    · subst t
      have H : Cut m (2^j*(2*q)+2^j) ↔ m ≤ ones q+1 := by
        unfold Cut
        rw [show 2^j*(2*q)+2^j-1 = 2^j*(2*q)+(2^j-1) by omega,left _ (by omega)]
        rw [← Nat.mul_succ,base _ _ _ hm,oddSeq]
        split <;> simp_all
      rw [H]
      constructor
      · intro e
        exact ⟨j,by omega,by omega,by omega⟩
      · rintro ⟨i,hi,he,eq⟩
        by_cases hij : i < j
        · have := Nat.pow_lt_pow_right (a:=2) (by decide) hij
          omega
        · omega
    · rw [show 2^j*(2*q)+t = 2^j*(2*q+1)+(t-2^j) by rw [Nat.mul_add,Nat.mul_one]; omega]
      rw [ih _ (by omega) _ (by omega) (by omega),oddOnes]
      constructor
      · rintro ⟨i,hi,he,eq⟩
        exact ⟨i,by omega,by omega,by omega⟩
      · rintro ⟨i,hi,he,eq⟩
        have hij : i < j := by
          apply Classical.byContradiction
          intro hn
          have : i = j := by omega
          subst i
          omega
        exact ⟨i,hij,by omega,by omega⟩

def First (m q : Nat) := 2^m - 2^(min (ones q) (m-1))

theorem firstCut {m : Nat} (hm : 3 ≤ m) (q : Nat) :
    0 < First m q ∧ First m q < 2^m ∧ Cut m (2^m*q+First m q) ∧
    ∀ t, 0 < t → t < First m q → ¬ Cut m (2^m*q+t) := by
  let d := min (ones q) (m-1)
  have hd : d < m := by unfold d; omega
  have hp := Nat.pow_lt_pow_right (a:=2) (by decide) hd
  have hpos := Nat.two_pow_pos d
  change 0 < 2^m-2^d ∧ 2^m-2^d < 2^m ∧ Cut m (2^m*q+(2^m-2^d)) ∧
    ∀ t, 0 < t → t < 2^m-2^d → ¬ Cut m (2^m*q+t)
  refine ⟨by omega, by omega, ?_, ?_⟩
  · apply (cuts m q m (by omega) (by omega) _ (by omega) (by omega)).mpr
    exact ⟨d,hd,by unfold d; omega,by omega⟩
  · intro t ht hl hc
    obtain ⟨i,hi,hj,he⟩ := (cuts m q m (by omega) (by omega) t ht (by omega)).mp hc
    have := Nat.pow_le_pow_right (n:=2) (by decide) (show i ≤ d by unfold d; omega)
    omega

theorem beforeFirst {m : Nat} (hm : 3 ≤ m) (q t : Nat) (ht : t < First m q) :
    seq m (2^m*q+t) = seq m q := by
  induction t with
  | zero => exact base _ _ _ (by omega)
  | succ t ih =>
    have h := (firstCut hm q).2.2.2 _ (by omega) ht
    have e := Classical.byContradiction h
    rw [show 2^m*q+t.succ-1 = 2^m*q+t by omega] at e
    exact e.symm.trans (ih (by omega))

theorem boundary {m : Nat} (hm : 3 ≤ m) (q : Nat) (h : ¬ Cut m (2^m*q)) :
    First m q = 2^m-1 ∨ First m q = 2^(m-1) := by
  have big := Nat.pow_lt_pow_right (a:=2) (by decide) (show 1 < m by omega)
  change 2 < 2^m at big
  rcases Nat.mod_two_eq_zero_or_one q with he|ho
  · left
    have : ones q = 0 := by
      rw [show q = 2*(q/2) by omega,evenOnes]
    simp [First,this]
  · right
    obtain ⟨r,rfl⟩ : ∃ r, q = 2*r+1 := ⟨q/2,by omega⟩
    have high : m ≤ ones r+1 := by
      apply Classical.byContradiction
      intro hn
      apply h
      have f : First m (2*r) = 2^m-1 := by simp [First,evenOnes]
      have last := (firstCut hm (2*r)).2.2.1
      rw [f] at last
      unfold Cut at last ⊢
      rw [show 2^m*(2*r)+(2^m-1)-1 = 2^m*(2*r)+(2^m-2) by omega,
          beforeFirst hm (2*r) _ (by omega),evenSeq m r (by omega)] at last
      rw [base m _ _ (by omega),oddSeq,ite_eq_right hn,
        show 2^m*(2*r+1)-1 = 2^m*(2*r)+(2^m-1) by rw [Nat.mul_succ]; omega]
      exact Ne.symm last
    have dbl : 2^m = 2^(m-1)*2 := by
      exact (congrArg (fun e => 2^e) (show m = (m-1)+1 by omega)).trans (Nat.pow_succ _ _)
    rw [First,oddOnes, Nat.min_eq_right (by omega)]
    omega

theorem nextCut {m q t i : Nat} (hm : 3 ≤ m) (hi : i+1 < m)
    (h : i+1 ≤ ones q) (ht : t + 2^(i+1) = 2^m) :
    Cut m (2^m*q+t+2^i) ∧
    ∀ u, 0 < u → u < 2^i → ¬ Cut m (2^m*q+t+u) := by
  have pos := Nat.two_pow_pos i
  rw [Nat.pow_succ] at ht
  constructor
  · rw [Nat.add_assoc]
    apply (cuts m q m (by omega) (by omega) _ (by omega) (by omega)).mpr
    exact ⟨i,by omega,by omega,by omega⟩
  · intro u hu hl cut
    rw [Nat.add_assoc] at cut
    obtain ⟨e,_,_,eq⟩ := (cuts m q m (by omega) (by omega) _ (by omega) (by omega)).mp cut
    by_cases he : e ≤ i
    · have := Nat.pow_le_pow_right (n:=2) (by decide) he
      omega
    · have hp := Nat.pow_le_pow_right (n:=2) (by decide) (show i+1 ≤ e by omega)
      rw [Nat.pow_succ] at hp
      omega

theorem gap {m b k d : Nat} (h : MaxZero m b k) (pos : 0 < d)
    (endCut : Cut m (b+d)) (quiet : ∀ t, 0 < t → t < d → ¬ Cut m (b+t)) : k = d := by
  obtain ⟨hk,_,hz,ho⟩ := h
  rcases Nat.lt_trichotomy k d with h|h|h
  · exfalso
    apply quiet k hk h
    unfold Cut
    rw [show b+k-1=b+(k-1) by omega,hz _ (by omega),ho]
    decide
  · exact h
  · exfalso
    apply endCut
    rw [show b+d-1=b+(d-1) by omega,hz _ (by omega),hz _ h]

theorem hendel8 (m b k : Nat) (hm : 3 ≤ m) (h : MaxZero m b k) :
    Listed m k := by
  have big := Nat.pow_lt_pow_right (a:=2) (by decide) (show 1 < m by omega)
  change 2 < 2^m at big
  obtain ⟨q,t,lt,rfl⟩ : ∃ q t, t < 2^m ∧ b = 2^m*q+t :=
    ⟨b / 2^m,b % 2^m,Nat.mod_lt _ (by omega),(Nat.div_add_mod _ _).symm⟩
  by_cases zero : t = 0
  · subst t
    rw [Nat.add_zero] at h
    obtain ⟨pos,_,cut,quiet⟩ := firstCut hm q
    have he := gap h pos cut quiet
    let i := min (ones q) (m-1)
    have eq : k = 2^m - 2^i := he
    by_cases hi : i ≤ m-2
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i,hi,eq⟩)))
    · have same : i = m-1 := by unfold i at *; omega
      have dbl : 2^m = 2^i*2 :=
        (congrArg (fun e => 2^e) (show m = i+1 by omega)).trans (Nat.pow_succ _ _)
      exact Or.inr (Or.inl (by rw [← same]; omega))
  have start : Cut m (2^m*q+t) := by
    unfold Cut
    obtain ⟨hk,hb,hz,_⟩ := h
    rw [hb.resolve_left (by omega),show seq m (2^m*q+t) = false from hz 0 hk]
    decide
  obtain ⟨i,hi,hc,eq⟩ := (cuts m q m (by omega) (by omega) t (by omega) lt).mp start
  cases i with
  | succ i =>
    obtain ⟨cut,quiet⟩ := nextCut hm hi (show i+1 ≤ ones q by omega) eq
    exact Or.inr (Or.inr (Or.inl ⟨i,by omega,gap h (Nat.two_pow_pos _) cut quiet⟩))
  | zero =>
    have adj : 2^m*q+t+1 = 2^m*(q+1) := by rw [Nat.mul_succ]; omega
    by_cases cut : Cut m (2^m*(q+1))
    · rw [← adj] at cut
      exact Or.inr (Or.inr (Or.inl ⟨0,by omega,gap h (by decide) cut (by intros; omega)⟩))
    obtain ⟨pos,_,endcut,quiet⟩ := firstCut hm (q+1)
    rw [← adj,Nat.add_assoc] at endcut
    have length : k = 1+First m (q+1) := by
      apply gap h (by omega) endcut
      intro u hu hl
      by_cases one : u = 1
      · rw [one,adj]; exact cut
      · rw [show 2^m*q+t+u=2^m*(q+1)+(u-1) by omega]
        exact quiet _ (by omega) (by omega)
    rcases boundary hm _ cut with e|e
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
end Runs
