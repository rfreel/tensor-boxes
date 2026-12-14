import Solution
namespace Runs

theorem zeroWord (m : Nat) : seq m 0 = false := by rw [seq,dite_eq_left rfl]

theorem reachable {m : Nat} (hm : 3 ≤ m) (i : Nat) (p : Bool) :
    ∃ q, ones q = i ∧ seq m q = p := by
  have seed : ∀ j ≤ m, ∃ q, ones q = j ∧ seq m q = decide (m ≤ j) := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨0,evenOnes 0,?_⟩
      rw [zeroWord,decide_eq_false (by omega)]
    | succ j ih =>
      obtain ⟨q,hq,hv⟩ := ih (by omega)
      refine ⟨2*q+1,by rw [oddOnes,hq],?_⟩
      rw [oddSeq,hq,hv,decide_eq_false (show ¬m ≤ j by omega)]
      split <;> simp_all
  induction i generalizing p with
  | zero =>
    cases p with
    | false => exact ⟨0,evenOnes 0,zeroWord m⟩
    | true =>
      obtain ⟨q,_,e⟩ := seed m (by omega)
      exact ⟨2*q,evenOnes _,by rw [evenSeq _ _ (by omega),e,decide_eq_true (by omega)]⟩
  | succ i ih =>
    obtain ⟨q,hq,hv⟩ := ih (if m ≤ i+1 then !p else p)
    refine ⟨2*q+1,by rw [oddOnes,hq],?_⟩
    rw [oddSeq,hq,hv]
    split <;> simp_all

theorem flip {m n : Nat} (c : Cut m n) : seq m n = !(seq m (n-1)) := by
  unfold Cut at c
  cases h : seq m n <;> cases g : seq m (n-1) <;> simp_all

theorem realize {m b k : Nat} (pos : 0 < k) (start : b = 0 ∨ Cut m b)
    (v : seq m b = false) (finish : Cut m (b+k))
    (inside : ∀ u, 0 < u → u < k → ¬ Cut m (b+u)) : MaxZero m b k := by
  have hz : ∀ t, t < k → seq m (b+t) = false := by
    intro t ht
    induction t with
    | zero => exact v
    | succ j ih =>
      have h := Classical.byContradiction (inside j.succ (by omega) ht)
      rw [show b+j.succ-1 = b+j by omega] at h
      exact h.symm.trans (ih (by omega))
  refine ⟨pos,?_,hz,?_⟩
  · rcases start with e|c
    · exact Or.inl e
    · right
      rw [flip c] at v
      simpa using v
  · rw [flip finish,show b+k-1=b+(k-1) by omega,hz _ (by omega)]
    rfl

theorem evenLast {m : Nat} (hm : 3 ≤ m) (r : Nat) :
    seq m (2^m*(2*r+1)-1) = !(seq m r) := by
  have big := Nat.pow_lt_pow_right (a:=2) (by decide) (show 1 < m by omega)
  change 2 < 2^m at big
  have f : First m (2*r) = 2^m-1 := by simp [First,evenOnes]
  have c := (firstCut hm (2*r)).2.2.1
  rw [f] at c
  rw [show 2^m*(2*r+1)-1=2^m*(2*r)+(2^m-1) by rw [Nat.mul_succ]; omega,flip c,
    show 2^m*(2*r)+(2^m-1)-1=2^m*(2*r)+(2^m-2) by omega,
    beforeFirst hm (2*r) _ (by omega),evenSeq _ _ (by omega)]

theorem prefixRun {m i : Nat} (hm : 3 ≤ m) (hi : i < m) :
    ∃ b, MaxZero m b (2^m - 2^i) := by
  obtain ⟨q,hq,hv,start⟩ : ∃ q, ones q = i ∧ seq m q = false ∧
      (2^m*q = 0 ∨ Cut m (2^m*q)) := by
    cases i with
    | zero => exact ⟨0,evenOnes 0,zeroWord m,Or.inl (by simp)⟩
    | succ j =>
      obtain ⟨r,hr,h⟩ := reachable hm j false
      have e : seq m (2*r+1) = false := by rw [oddSeq,hr,ite_eq_right (by omega),h]
      refine ⟨2*r+1,by rw [oddOnes,hr],e,Or.inr ?_⟩
      unfold Cut
      rw [evenLast hm,base _ _ _ (by omega),e,h]
      decide
  have f : First m q = 2^m - 2^i := by rw [First,hq,Nat.min_eq_left (by omega)]
  obtain ⟨pos,_,c,h⟩ := firstCut hm q
  rw [← f]
  exact ⟨_,realize pos start ((base m q m (by omega)).trans hv) c h⟩

theorem shortRun {m i : Nat} (hm : 3 ≤ m) (hi : i ≤ m-2) :
    ∃ b, MaxZero m b (2^i) := by
  obtain ⟨q,hq,hv⟩ := reachable hm (i+1) true
  obtain ⟨pos,_,c,_⟩ := firstCut hm q
  have lt := Nat.pow_lt_pow_right (a:=2) (by decide) (show i+1 < m by omega)
  have e : First m q + 2^(i+1) = 2^m := by
    rw [First,hq,Nat.min_eq_left (by omega)]
    omega
  obtain ⟨finish,quiet⟩ := nextCut hm (show i+1 < m by omega) (show i+1 ≤ ones q by omega) e
  refine ⟨_,realize (Nat.two_pow_pos i) (Or.inr c) ?_ finish quiet⟩
  rw [flip c,show 2^m*q+First m q-1 = 2^m*q+(First m q-1) by omega,
    beforeFirst hm _ _ (by omega),hv]
  rfl

theorem joined {m : Nat} (hm : 3 ≤ m) (p : Nat)
    (left : seq m (2^m*(p+1)-1) = false) (right : seq m (p+1) = false) :
    ∃ b, MaxZero m b (1 + First m (p+1)) := by
  have big := Nat.pow_lt_pow_right (a:=2) (by decide) (show 1 < m by omega)
  change 2 < 2^m at big
  let b := 2^m*p+(2^m-1)
  have adj : b+1 = 2^m*(p+1) := by unfold b; rw [Nat.mul_succ]; omega
  rw [show 2^m*(p+1)-1=b by omega] at left
  have c : Cut m b := (cuts m p m (by omega) (by omega) (2^m-1)
    (by omega) (by omega)).mpr ⟨0,by omega,by omega,by omega⟩
  obtain ⟨_,_,finish,quiet⟩ := firstCut hm (p+1)
  refine ⟨b,realize (by omega) (Or.inr c) left ?_ ?_⟩
  · rw [← Nat.add_assoc,adj]
    exact finish
  · intro u hu hl
    by_cases one : u = 1
    · rw [one,adj]
      unfold Cut
      rw [show 2^m*(p+1)-1=b by omega,left,base m _ _ (by omega),right]
      simp
    · rw [show b+u=2^m*(p+1)+(u-1) by omega]
      exact quiet _ (by omega) (by omega)

theorem plusRun {m : Nat} (hm : 3 ≤ m) :
    ∃ b, MaxZero m b (2^(m-1)+1) := by
  obtain ⟨r,hr,h⟩ := reachable hm (m-1) true
  have v : seq m (2*r+1) = false := by
    rw [oddSeq,hr,ite_eq_left (by omega),h]
    rfl
  have z := joined hm (2*r) (by rw [evenLast hm,h]; rfl) v
  have dbl : 2^m = 2^(m-1)*2 :=
    (congrArg (fun e => 2^e) (show m=(m-1)+1 by omega)).trans (Nat.pow_succ _ _)
  rw [First,oddOnes,hr,Nat.min_eq_right (by omega)] at z
  rwa [show 1+(2^m-2^(m-1))=2^(m-1)+1 by omega] at z

theorem fullRun {m : Nat} (hm : 3 ≤ m) : ∃ b, MaxZero m b (2^m) := by
  have big := Nat.pow_lt_pow_right (a:=2) (by decide) (show 1 < m by omega)
  change 2 < 2^m at big
  have one : ones 1 = 1 := by rw [oddOnes 0,evenOnes 0]
  have v : seq m 1 = false := by
    rw [oddSeq m 0,evenOnes 0,ite_eq_right (by omega),zeroWord]
  have f : First m 1 = 2^m-2 := by rw [First,one,Nat.min_eq_left (by omega)]
  obtain ⟨pos,_,c,_⟩ := firstCut hm 1
  have start : seq m (2^m*1+First m 1) = true := by
    rw [flip c, show 2^m*1+First m 1-1=2^m*1+(First m 1-1) by omega,
      beforeFirst hm _ _ (by omega),v]
    rfl
  have e : First m 1 + 2^(0+1) = 2^m := by rw [f]; omega
  have next := (nextCut hm (show 0+1<m by omega) (show 0+1 ≤ ones 1 by omega) e).1
  have last : seq m (2^m*(1+1)-1) = false := by
    rw [show 2^m*(1+1)-1=2^m*1+First m 1+2^0 by rw [Nat.mul_succ]; omega,
      flip next, show 2^m*1+First m 1+2^0-1=2^m*1+First m 1 by omega,start]
    rfl
  have z := joined hm 1 last ((evenSeq m 1 (by omega)).trans v)
  have d : ones (1+1) = 0 := evenOnes 1
  rw [First,d,Nat.min_eq_left (by omega),show 1 + (2^m-2^0)=2^m by omega] at z
  exact z

theorem exactSpectrum (m k : Nat) (hm : 3 ≤ m) :
    (∃ b, MaxZero m b k) ↔ Listed m k := by
  constructor
  · rintro ⟨b,h⟩
    exact hendel8 m b k hm h
  · rintro (rfl|rfl|⟨i,hi,rfl⟩|rfl|⟨i,hi,rfl⟩)
    · exact fullRun hm
    · have dbl : 2^m = 2^(m-1)*2 :=
        (congrArg (fun e => 2^e) (show m=(m-1)+1 by omega)).trans (Nat.pow_succ _ _)
      have z := prefixRun hm (show m-1<m by omega)
      rwa [show 2^m-2^(m-1)=2^(m-1) by omega] at z
    · exact shortRun hm hi
    · exact plusRun hm
    · exact prefixRun hm (by omega)
end Runs
