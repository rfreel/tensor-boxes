import Markers
namespace Runs

theorem atFirst {m : Nat} (hm : 3 ≤ m) (q : Nat) :
    seq m (2^m*q+First m q) = !(seq m q) := by
  obtain ⟨pos,_,c,_⟩ := firstCut hm q
  rw [flip c,show 2^m*q+First m q-1=2^m*q+(First m q-1) by omega,
    beforeFirst hm _ _ (by omega)]

theorem smallSquare {m k : Nat} (hm : 3 ≤ m) (small : k ≤ 2^(m-1)) :
    ∃ b, Square m b k := by
  obtain ⟨b,_,_,z,_⟩ := fullRun hm
  have := dbl hm
  refine ⟨b,?_⟩
  intro j hj
  rw [Nat.add_assoc,z j (by omega),z _ (by omega)]

theorem nearSquare {m k : Nat} (hm : 3 ≤ m) (h : Near m k) :
    ∃ b, Square m b k := by
  obtain ⟨i,lo,hi,rfl⟩ := h
  rcases Nat.eq_or_lt_of_le hi with e|lt
  · subst i
    have := dbl hm
    have := big hm
    exact smallSquare hm (by omega)
  obtain ⟨r,hr,hv⟩ := reachable hm (i-1) false
  have p := Nat.two_pow_pos i
  have less := Nat.pow_lt_pow_right (a:=2) (by decide) lt
  have l : First m (2*r) = 2^m-1 := by simp [First,evenOnes]
  have u : First m (2*r+1) = 2^m-2^i := by
    rw [First,oddOnes,hr,show i-1+1=i by omega,Nat.min_eq_left (by omega)]
  have v : seq m (2*r) = seq m (2*r+1) := by
    rw [evenSeq m r (by omega),oddSeq,hr,ite_eq_right (by omega)]
  refine ⟨2^m*(2*r)+(2^i-1),?_⟩
  intro j hj
  rw [show 2^m*(2*r)+(2^i-1)+(2^m+1-2^i)=2^m*(2*r+1) by rw [Nat.mul_succ]; omega,
    Nat.add_assoc]
  by_cases e : j = First m (2*r+1)
  · rw [show 2^i-1+j=First m (2*r) by omega,e,atFirst hm,atFirst hm,v]
  · rw [beforeFirst hm _ _ (by omega),beforeFirst hm _ _ (by omega),v]

theorem oneBlock {m : Nat} (hm : 3 ≤ m) :
    seq m 1 = false ∧ seq m 2 = false ∧ seq m 3 = false ∧
    First m 1 = 2^m-2 ∧ First m 2 = 2^m-1 ∧ First m 3 = 2^m-4 ∧
    seq m (2^m*2-1) = false := by
  have big := big hm
  have one : ones 1 = 1 := by rw [oddOnes 0,evenOnes 0]
  have v : seq m 1 = false := by
    rw [oddSeq m 0,evenOnes 0,ite_eq_right (by omega),zeroWord]
  have f : First m 1 = 2^m-2 := by rw [First,one,Nat.min_eq_left (by omega)]
  have d : ones 2 = 0 := evenOnes 1
  have t : ones 3 = 2 := by rw [oddOnes 1,one]
  refine ⟨v,(evenSeq m 1 (by omega)).trans v,?_,f,?_,?_,?_⟩
  · rw [oddSeq m 1,one,ite_eq_right (by omega),v]
  · simp [First,d]
  · rw [First,t,Nat.min_eq_left (by omega)]
  have start := atFirst hm 1
  rw [v] at start
  have e : First m 1 + 2^(0+1) = 2^m := by rw [f]; omega
  have next := (nextCut hm (show 0+1<m by omega) (show 0+1 ≤ ones 1 by omega) e).1
  rw [show 2^m*2-1=2^m*1+First m 1+2^0 by omega,
      flip next, show 2^m*1+First m 1+2^0-1=2^m*1+First m 1 by omega,start]
  rfl

theorem plusSquare {m : Nat} (hm : 3 ≤ m) : Square m (2^m) (2^m+1) := by
  have := big hm
  obtain ⟨a,b,c,f,g,h,z⟩ := oneBlock hm
  intro j hj
  rcases Nat.lt_trichotomy j (2^m-2) with lt|eq|gt
  · rw [show 2^m+j=2^m*1+j by omega,
      show 2^m+(2^m+1)+j=2^m*2+(1+j) by omega,
      beforeFirst hm _ _ (by omega),beforeFirst hm _ _ (by omega),a,b]
  · rw [show 2^m+j=2^m*1+First m 1 by omega,
      show 2^m+(2^m+1)+j=2^m*2+First m 2 by omega,atFirst hm,atFirst hm,a,b]
  · rw [show 2^m+(2^m+1)+j=2^m*3+(1+j-2^m) by omega,
        beforeFirst hm _ _ (by omega),c]
    by_cases e : j=2^m
    · rw [show 2^m+j=2^m*2 by omega,base m _ _ (by omega),b]
    · rwa [show 2^m+j=2^m*2-1 by omega]

-- The boundary of the state box consists of parity and capped trailing ones.
def signature (m n : Nat) := (seq m n, min (ones n) (m-1))
def Strong (m b k : Nat) := ∀ j, j<k → signature m (b+j) = signature m (b+k+j)

theorem appendBit {m x y : Nat} (hm : 3 ≤ m) (h : signature m x = signature m y)
    (a : Nat) (ha : a<2) : signature m (2*x+a) = signature m (2*y+a) := by
  have hv : seq m x = seq m y := congrArg Prod.fst h
  have ht : min (ones x) (m-1) = min (ones y) (m-1) := congrArg Prod.snd h
  unfold signature
  rcases Nat.eq_zero_or_pos a with e|e
  · subst a
    rw [Nat.add_zero,Nat.add_zero,evenOnes,evenOnes,evenSeq _ _ (by omega),evenSeq _ _ (by omega),hv]
  · rw [show a=1 by omega,oddSeq,oddSeq,oddOnes,oddOnes,hv,
        show min (ones x+1) (m-1)=min (ones y+1) (m-1) by omega]
    by_cases z : m ≤ ones x+1
    · rw [ite_eq_left z,ite_eq_left (by omega)]
    · rw [ite_eq_right z,ite_eq_right (by omega)]

theorem doubleSquare {m b k : Nat} (hm : 3 ≤ m) (h : Strong m b k) :
    Strong m (2*b) (2*k) := by
  intro j hj
  have a := appendBit hm (h (j/2) (by omega)) (j%2) (by omega)
  rwa [show 2*(b+j/2)+j%2=2*b+j by omega,
       show 2*(b+k+j/2)+j%2=2*b+2*k+j by omega] at a

theorem suffixOnes (d q r t : Nat) (ht : t < 2^d) :
    (t+1=2^d → d ≤ ones (2^d*q+t)) ∧
    (t+1<2^d → ones (2^d*q+t) = ones (2^d*r+t)) := by
  induction d generalizing t with
  | zero =>
    rw [Nat.pow_zero] at ht ⊢
    omega
  | succ d ih =>
    rw [Nat.pow_succ] at ht ⊢
    obtain ⟨hi,he⟩ := ih (t/2) (by omega)
    by_cases ev : t%2=0
    · rw [show 2^d*2*q+t=2*(2^d*q+t/2) by rw [Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm 2 (2^d)];omega,
          show 2^d*2*r+t=2*(2^d*r+t/2) by rw [Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm 2 (2^d)];omega,
          evenOnes,evenOnes]
      omega
    · rw [show 2^d*2*q+t=2*(2^d*q+t/2)+1 by rw [Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm 2 (2^d)];omega,
          show 2^d*2*r+t=2*(2^d*r+t/2)+1 by rw [Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm 2 (2^d)];omega,
          oddOnes,oddOnes]
      omega

theorem seedSquare {m : Nat} (hm : 3 ≤ m) :
    Strong m (2^m*2-1) (2^(m-1)) := by
  have hd := dbl hm
  have hp := big hm
  obtain ⟨_,v,_,_,f,_,last⟩ := oneBlock hm
  intro j hj
  let H := 2^(m-1)
  have h : 2^m = H*2 := hd
  change j < H at hj
  change signature m (2^m*2-1+j) = signature m (2^m*2-1+H+j)
  unfold signature
  apply Prod.ext
  · change seq m (2^m*2-1+j) = seq m (2^m*2-1+H+j)
    rw [show 2^m*2-1+H+j=2^m*2+(H-1+j) by omega,beforeFirst hm _ _ (by omega)]
    by_cases z : j=0
    · rw [z,Nat.add_zero,last,v]
    · rw [show 2^m*2-1+j=2^m*2+(j-1) by omega,beforeFirst hm _ _ (by omega)]
  · change min (ones (2^m*2-1+j)) (m-1) = min (ones (2^m*2-1+H+j)) (m-1)
    by_cases z : j=0
    · have a := (suffixOnes (m-1) 3 0 (H-1) (by omega)).1 (by omega)
      have b := (suffixOnes (m-1) 4 0 (H-1) (by omega)).1 (by omega)
      rw [show 2^m*2-1+j=2^(m-1)*3+(H-1) by omega,
          show 2^m*2-1+H+j=2^(m-1)*4+(H-1) by omega,
          Nat.min_eq_right a,Nat.min_eq_right b]
    · rw [show 2^m*2-1+j=2^(m-1)*4+(j-1) by omega,
          show 2^m*2-1+H+j=2^(m-1)*5+(j-1) by omega,
          (suffixOnes (m-1) 4 5 (j-1) (by omega)).2 (by omega)]

theorem powerSquare {m i : Nat} (hm : 3 ≤ m) (hi : m-1 ≤ i) :
    ∃ b, Strong m b (2^i) := by
  induction hi with
  | refl => exact ⟨_,seedSquare hm⟩
  | @step i hi ih =>
    obtain ⟨b,h⟩ := ih
    rw [Nat.pow_succ, Nat.mul_comm]
    exact ⟨_,doubleSquare hm h⟩
end Runs
