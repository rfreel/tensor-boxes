import Algebra
namespace Runs
variable {m b n q : Nat}

theorem separate (hm : 3 ≤ m) (c : Cut m n) (o : n%2=1)
    (c' : Cut m (n+2^(m-1))) : False := by
  have ev : 2 ∣ 2^(m-1) := Nat.pow_dvd_pow 2 (show 1 ≤ m-1 by omega)
  have := Nat.mod_eq_zero_of_dvd ev
  have d := Nat.dvd_sub (oddMarker hm c' (by omega)) (oddMarker hm c o)
  rw [show n+2^(m-1)+1=2^(m-1)+(n+1) by omega,Nat.add_sub_cancel] at d
  have := Nat.le_of_dvd (Nat.two_pow_pos _) d
  have := dbl hm
  have := big hm
  omega

theorem middle (hm : 3 ≤ m) (s : Square m b (2^(m-1)))
    (e : b+2^(m-1)=2^m*q+(2^m-1)) : False := by
  have := big hm
  have hd := dbl hm
  rcases Nat.mod_two_eq_zero_or_one q with even|odd
  · obtain ⟨r,rfl⟩ : ∃ r, q=2*r := ⟨q/2,by omega⟩
    have f : First m (2*r)=2^m-1 := by simp [First,evenOnes]
    have a := s 0 (by omega)
    simp only [Nat.add_zero] at a
    rw [e,← f,atFirst hm,show b=2^m*(2*r)+(2^(m-1)-1) by omega,
        beforeFirst hm _ _ (by omega)] at a
    cases seq m (2*r) <;> simp_all
  · obtain ⟨r,rfl⟩ : ∃ r, q=2*r+1 := ⟨q/2,by omega⟩
    have c := forceB hm r
    rw [show 2^m*(2*r+1)+(2^m-2)=b+2^(m-1)-1 by omega] at c
    have neg := (copyCut s (show b<b+2^(m-1)-1 by omega) (by omega)).mp c
    have next : 2^m*(2*(r+1))=2^m*(2*r+1)+2^m := by
      rw [show 2*(r+1)=2*r+1+1 by omega,Nat.mul_succ]
    rw [show b+2^(m-1)-1+2^(m-1)=2^m*(2*(r+1))+(2^(m-1)-2) by omega] at neg
    exact noEvenBlock hm (by omega) (by omega) neg

theorem seedPos (hm : 3 ≤ m) (s : Square m b (2^(m-1))) : 2^m ∣ b+1 := by
  have := big hm
  have hd := dbl hm
  obtain ⟨q,lo,hi⟩ := findMarker (b:=b) hm
  let n := 2^m*q+(2^m-1)
  change b<n at lo
  change n≤b+2^m at hi
  have c : Cut m n := marker hm q
  have o : n%2=1 := by
    have := evenDiv hm (Nat.dvd_mul_right (2^m) q)
    have := evenDiv hm (Nat.dvd_refl (2^m))
    unfold n
    omega
  by_cases l : n<b+2^(m-1)
  · exact (separate hm c o ((copyCut s lo l).mp c)).elim
  by_cases mid : b+2^(m-1)=n
  · exact (middle hm s mid).elim
  by_cases h : n<b+2^m
  · have ev : 2 ∣ 2^(m-1) := Nat.pow_dvd_pow 2 (show 1 ≤ m-1 by omega)
    have := Nat.mod_eq_zero_of_dvd ev
    have eq : n-2^(m-1)+2^(m-1)=n := by omega
    have cc := (copyCut s (show b<n-2^(m-1) by omega) (by omega)).mpr (eq.symm ▸ c : Cut m (n-2^(m-1)+2^(m-1)))
    exact (separate hm cc (by omega) (by rw [eq]; exact c)).elim
  exact ⟨q,by unfold n at *; omega⟩

theorem seedFlat (hm : 3 ≤ m) (s : Square m b (2^(m-1))) : Flat m b (2^(m-1)) := by
  obtain ⟨q,e⟩ := seedPos hm s
  have := big hm
  have hd := dbl hm
  have bound : 2^(m-1) ≤ First m q := by
    unfold First
    have := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.min_le_right (ones q) (m-1))
    omega
  have rest : ∀ j, 0 < j → j ≤ 2^(m-1) → seq m (b+j)=seq m q := by
    intro j hj hj'
    rw [show b+j=2^m*q+(j-1) by omega,beforeFirst hm _ _ (by omega)]
  have a := s 0 (by omega)
  simp only [Nat.add_zero] at a
  rw [rest _ (by omega) (by omega)] at a
  have half : ∀ j, j<2^(m-1) → seq m (b+j)=seq m b := by
    intro j hj
    by_cases h : j=0
    · simp [h]
    exact (rest _ (by omega) (by omega)).trans a.symm
  intro j hj
  by_cases h : j<2^(m-1)
  · exact half _ h
  rw [show b+j=b+2^(m-1)+(j-2^(m-1)) by omega,← s _ (by omega)]
  exact half _ (by omega)

def Y (m : Nat) := (2^(m-1)-1)*2^(m+3)+(2^(m+2)-1)

theorem secondSeed (hm : 3 ≤ m) : Square m (Y m) (2^(m-1)) ∧ seq m (Y m)=true := by
  have hd := dbl hm
  have hp := big hm
  let a := 2^(m-1)-1
  let n := 2^m*(2*a+1)-1
  let q := 2*(2*(2*a+1))
  have large : 2^m*(2*a+1)=2*(2^m*a)+2^m := by
    rw [Nat.mul_succ,Nat.mul_left_comm]
  have size : Y m+1=2^m*q := by
    change a*2^(m+3)+(2^(m+2)-1)+1=2^m*(2*(2*(2*a+1)))
    rw [Nat.pow_add,Nat.pow_add,Nat.mul_left_comm (2^m) 2,Nat.mul_left_comm (2^m) 2,
      ← Nat.mul_assoc a, Nat.mul_comm a (2^m)]
    omega
  have ys : Y m=2*(2*n+1)+1 := by
    unfold q at size
    rw [Nat.mul_left_comm (2^m) 2,Nat.mul_left_comm (2^m) 2] at size
    unfold n
    omega
  have sn : seq m n=true := by
    have z := beforeFirst hm 0 a (by
      have zz : ones 0=0 := evenOnes 0
      simp [First,zz,a]; omega)
    simp only [Nat.mul_zero,Nat.zero_add,zeroWord] at z
    unfold n
    rw [evenLast hm,z]; rfl
  have on : m ≤ ones n := by
    rw [show n=2^m*(2*a)+(2^m-1) by unfold n; rw [Nat.mul_succ]; omega]
    exact (suffixOnes m (2*a) 0 _ (by omega)).1 (by omega)
  have sy : seq m (Y m)=true := by
    rw [ys,oddSeq,oddOnes,oddSeq,ite_eq_left (by omega),ite_eq_left (by omega),sn]
    rfl
  have sq : seq m q=true := by
    have h := evenLast hm 0
    simp only [Nat.mul_zero,Nat.zero_add,Nat.mul_one,zeroWord] at h
    unfold q
    rw [evenSeq _ _ (by omega),evenSeq _ _ (by omega),show 2*a+1=2^m-1 by unfold a; omega]
    exact h
  have flat : ∀ j, j<2^m → seq m (Y m+j)=true := by
    intro j hj
    by_cases h : j=0
    · simpa [h] using sy
    have f : First m q=2^m-1 := by simp [First,q,evenOnes]
    rw [show Y m+j=2^m*q+(j-1) by omega,beforeFirst hm q _ (by omega),sq]
  refine ⟨?_,sy⟩
  intro j hj
  rw [Nat.add_assoc,flat _ (by omega),flat _ (by omega)]
end Runs
