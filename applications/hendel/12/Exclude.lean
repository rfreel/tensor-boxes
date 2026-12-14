import Markers
namespace Runs
theorem justOne {B a : Nat} (h : B ∣ a) (p : 0 < a) (t : a < 2*B) : a = B := by
  obtain ⟨r,rfl⟩ := h
  rcases Nat.lt_trichotomy r 1 with e|e|e
  · rw [show r=0 by omega, Nat.mul_zero] at p; omega
  · rw [e,Nat.mul_one]
  · have := Nat.mul_le_mul_left B (show 2 ≤ r by omega)
    omega

theorem markerDiv {m : Nat} (hm : 3 ≤ m) (q : Nat) :
    2^m ∣ (2^m*q+(2^m-1))+1 := by
  have := big hm
  exact ⟨q+1,by rw [Nat.mul_succ]; omega⟩

theorem front {m n k : Nat} (hm : 3 ≤ m) (d : 2^m ∣ n+1)
    (h : Cut m (n+k)) (lo : 2^(m-1)<k) (hi : k<2^m+2^(m-1)+1) :
    k = 2^m + 1 ∨ k = 2^m ∨ Near m k := by
  have := big hm
  have hd := dbl hm
  rcases cutShape hm h with e|⟨i,hi',e⟩
  · have a := justOne (Nat.dvd_sub e d) (by omega) (by omega)
    exact Or.inl (by omega)
  · have l := Nat.pow_le_pow_right (n:=2) (by decide) (show i ≤ m-1 by omega)
    have powerpos := Nat.two_pow_pos i
    have a := justOne (Nat.dvd_sub e d) (by omega) (by omega)
    by_cases z : i=0
    · subst i; exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr ⟨i,by omega,by omega,by omega⟩)

theorem back {m n k : Nat} (hm : 3 ≤ m) (d : 2^m ∣ n+k+1)
    (h : Cut m n) (lo : 2^(m-1)<k) (hi : k<2*2^m-1) :
    k=2^m-1 ∨ (2^m ≤ k ∧ k < 2^m + 2^(m-1)) := by
  have := big hm
  have hd := dbl hm
  rcases cutShape hm h with e|⟨i,hi',e⟩
  · have a := justOne (Nat.dvd_sub d e) (by omega) (by omega)
    omega
  · have l := Nat.pow_le_pow_right (n:=2) (by decide) (show i ≤ m-1 by omega)
    have p := Nat.two_pow_pos i
    have a := justOne (Nat.dvd_sub d e) (by omega) (by omega)
    omega

theorem middle {m b k : Nat} (hm : 3 ≤ m) (s : Square m b k)
    (lo : 2^(m-1)+1 < k) (hi : k < 2^m) : Near m k := by
  have hd := dbl hm
  have hp := big hm
  obtain ⟨q,l,u⟩ := findMarker (b:=b) hm
  let n := 2^m*q+(2^m-1)
  have d : 2^m ∣ n+1 := markerDiv hm q
  have c : Cut m n := marker hm q
  rcases Nat.lt_trichotomy n (b+k) with lt|e|gt
  · have h := (copyCut s l lt).mp c
    exact (front hm d h (by omega) (by omega)).resolve_left (by omega) |>.resolve_left (by omega)
  · exact (central hm s lo hi e.symm).elim
  · change n ≤ b+2^m at u
    have h := (copyCut s (show b < n-k by omega) (by omega)).mpr (by rwa [Nat.sub_add_cancel (by omega)])
    have d' : 2^m ∣ n-k+k+1 := by rwa [Nat.sub_add_cancel (by omega)]
    have e := (back hm d' h (by omega) (by omega)).resolve_right (by omega)
    exact ⟨1,by omega,by omega,by omega⟩

theorem mediumGap {m b k : Nat} (hm : 3 ≤ m) (s : Square m b k)
    (lo : 2^m+1 < k) (hi : k < 2*2^m-1) : False := by
  have hd := dbl hm
  have hp := big hm
  obtain ⟨q,l,u⟩ := findMarker (b:=b+k) hm
  let n := 2^m*q+(2^m-1)
  change b+k < n at l
  change n ≤ b+k+2^m at u
  have h := (copyCut s (show b<n-k by omega) (by omega)).mpr
    (by rw [Nat.sub_add_cancel (by omega)]; exact marker hm q)
  have d : 2^m ∣ n-k+k+1 := by rw [Nat.sub_add_cancel (by omega)]; exact markerDiv hm q
  have a := back hm d h (by omega) hi
  obtain ⟨r,l',u'⟩ := findMarker (b:=b) hm
  have e := (copyCut s l' (by omega)).mp (marker hm r)
  rcases front hm (markerDiv hm r) e (by omega) (by omega) with z|z|⟨i,_,_,z⟩
  · omega
  · omega
  · have := Nat.two_pow_pos i; omega

theorem firstB {m b k r : Nat} (hm : 3 ≤ m) (s : Square m b k)
    (odd : k%2=1) (lo : b < 2^m*(2*r+1)+(2^m-2))
    (hi : 2^m*(2*r+1)+(2^m-2) < b+k) : 2^m ∣ k-1 := by
  let n := 2^m*(2*r+1)+(2^m-2)
  have p := big hm
  have d : 2^m ∣ n+2 := ⟨2*r+1+1,by unfold n; rw [Nat.mul_succ _ (2*r+1)]; omega⟩
  have e := evenDiv hm d
  have c : Cut m (n+k) := (copyCut s lo hi).mp (forceB hm r)
  have a := oddMarker hm c (by omega)
  have z := Nat.dvd_sub a d
  rwa [show n+k+1-(n+2)=k-1 by omega] at z

theorem longOdd {m b k : Nat} (hm : 3 ≤ m) (s : Square m b k)
    (odd : k%2=1) (lo : 2*2^m < k) : False := by
  have hp := big hm
  have ex : ∀ t, ∃ r, t < 2^m*(2*r+1)+(2^m-2) ∧ 2^m*(2*r+1)+(2^m-2)<t+k := by
    intro t
    obtain ⟨q,v,hv,rfl⟩ : ∃ q v, v<2^m*2 ∧ t=2^m*2*q+v :=
      ⟨t/(2^m*2), t%(2^m*2), Nat.mod_lt _ (by omega), (Nat.div_add_mod _ _).symm⟩
    rw [Nat.mul_assoc]
    by_cases h : v < 2*2^m-2
    · refine ⟨q,?_⟩; rw [Nat.mul_succ]; omega
    · refine ⟨q+1,?_⟩
      rw [Nat.mul_succ,show 2*(q+1)=2*q+2 by omega,Nat.mul_add]
      omega
  obtain ⟨q,l,u⟩ := ex b
  have d := firstB hm s odd l u
  obtain ⟨r,l',u'⟩ := ex (b+k)
  let n := 2^m*(2*r+1)+(2^m-2)
  change b+k<n at l'
  change n<b+k+k at u'
  have dn : 2^m ∣ n+2 := ⟨2*r+1+1,by unfold n; rw [Nat.mul_succ _ (2*r+1)]; omega⟩
  have en := evenDiv hm dn
  have c : Cut m (n-k) := (copyCut s (show b<n-k by omega) (by omega)).mpr
    (by rw [Nat.sub_add_cancel (by omega)]; exact forceB hm r)
  have a := oddMarker hm c (by omega)
  have z := Nat.dvd_sub (Nat.dvd_sub dn a) d
  have := Nat.le_of_dvd (by omega) z
  omega

theorem shortOfTwo {m b k : Nat} (hm : 3 ≤ m) (s : Square m b k)
    (eq : k=2*2^m-1) : False := by
  have hp := big hm
  obtain ⟨q,v,hv,rfl⟩ : ∃ q v, v<2^m*2 ∧ b=2^m*(2*q)+v :=
    ⟨b/(2^m*2), b%(2^m*2), Nat.mod_lt _ (by omega),
      by rw [← Nat.mul_assoc]; exact (Nat.div_add_mod _ _).symm⟩
  by_cases h : v < 2*2^m-2
  · have d := firstB (r:=q) hm s (by omega)
      (by rw [Nat.mul_succ]; omega) (by rw [Nat.mul_succ]; omega)
    have := justOne d (by omega) (by omega)
    omega
  · have e : 2^m*(2*(q+1)) = 2^m*(2*q)+2^m*2 := by
      rw [show 2*(q+1)=2*q+2 by omega,Nat.mul_add]
    have e' : 2^m*(2*(q+2)) = 2^m*(2*(q+1))+2^m*2 := by
      rw [show 2*(q+2)=2*(q+1)+2 by omega,Nat.mul_add]
    have c := marker hm (2*(q+1))
    have y := (copyCut s (n:=2^m*(2*(q+1))+(2^m-1)) (by omega) (by omega)).mp c
    rw [show 2^m*(2*(q+1))+(2^m-1)+k=2^m*(2*(q+2))+(2^m-2) by omega] at y
    exact noEvenBlock hm (by omega) (by omega) y

theorem halve {m b k : Nat} (hm : 3 ≤ m) (s : Square m b k) (even : k%2=0) :
    Square m ((b+1)/2) (k/2) := by
  intro j hj
  let x := (b+1)/2+j
  have h := s (2*x-b) (by unfold x; omega)
  rw [show b+(2*x-b)=2*x by unfold x; omega,
      show b+k+(2*x-b)=2*((b+1)/2+k/2+j) by unfold x; omega,
      evenSeq _ _ (by omega),evenSeq _ _ (by omega)] at h
  exact h

theorem evenMultiple {m b k : Nat} (hm : 3 ≤ m) (s : Square m b k)
    (large : 2^m < k) (even : k%2=0) : 2^m ∣ k := by
  obtain ⟨q,l,u⟩ := findMarker (b:=b) hm
  have d := markerDiv hm q
  have e := evenDiv hm d
  have c := (copyCut s l (by omega)).mp (marker hm q)
  have p := oddMarker hm c (by omega)
  have h := Nat.dvd_sub p d
  rwa [show 2^m*q+(2^m-1)+k+1-(2^m*q+(2^m-1)+1)=k by omega] at h

theorem largePower {m b k : Nat} (hm : 3 ≤ m) (s : Square m b k)
    (lo : 2^m ≤ k) (even : k%2=0) : ∃ i, m-1 ≤ i ∧ k=2^i := by
  induction k using Nat.strongRecOn generalizing b with
  | ind k ih =>
    have hp := big hm
    by_cases same : k=2^m
    · exact ⟨m,by omega,same⟩
    have d := evenMultiple hm s (by omega) even
    have lower : 2*2^m ≤ k := by
      apply Classical.byContradiction
      intro h
      exact same (justOne d (by omega) (by omega))
    have four : 4 ∣ k := Nat.dvd_trans
      (show 4 ∣ 2^m from Nat.pow_dvd_pow 2 (show 2≤m by omega)) d
    have := Nat.mod_eq_zero_of_dvd four
    obtain ⟨i,hi,p⟩ := ih (k/2) (by omega) (halve hm s even) (by omega) (by omega)
    exact ⟨i+1,by omega,by rw [Nat.pow_succ]; omega⟩

theorem exclude {m b k : Nat} (hm : 3 ≤ m) (s : Square m b k) :
    k < 2^(m-1) ∨ k=2^m+1 ∨ Near m k ∨ ∃ i, m-1 ≤ i ∧ k=2^i := by
  have d := dbl hm
  have hp := big hm
  by_cases a : k < 2^(m-1)
  · exact Or.inl a
  by_cases e : k=2^(m-1)
  · exact Or.inr (Or.inr (Or.inr ⟨m-1,by omega,e⟩))
  by_cases p : k=2^(m-1)+1
  · exact Or.inr (Or.inr (Or.inl ⟨m-1,by omega,by omega,by omega⟩))
  by_cases t : k<2^m
  · exact Or.inr (Or.inr (Or.inl (middle hm s (by omega) t)))
  by_cases even : k%2=0
  · exact Or.inr (Or.inr (Or.inr (largePower hm s (by omega) even)))
  by_cases plus : k=2^m+1
  · exact Or.inr (Or.inl plus)
  exfalso
  rcases Nat.lt_trichotomy k (2*2^m-1) with l|l|l
  · exact mediumGap hm s (by omega) l
  · exact shortOfTwo hm s l
  · exact longOdd hm s (by omega) (by omega)
end Runs
