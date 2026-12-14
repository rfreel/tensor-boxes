import ExactProof
namespace Runs

def Square (m b k : Nat) := ∀ j, j < k → seq m (b+j) = seq m (b+k+j)
def Near (m k : Nat) := ∃ i, 1 ≤ i ∧ i ≤ m ∧ k = 2^m+1-2^i

theorem big {m : Nat} (h : 3 ≤ m) : 8 ≤ 2^m :=
  Nat.pow_le_pow_right (n:=2) (by decide) h

theorem dbl {m : Nat} (h : 3 ≤ m) : 2^m = 2^(m-1)*2 :=
  (congrArg (fun e => 2^e) (show m=(m-1)+1 by omega)).trans (Nat.pow_succ _ _)

theorem copyCut {m b k n : Nat} (s : Square m b k) (lo : b < n) (hi : n < b+k) :
    Cut m n ↔ Cut m (n+k) := by
  have atN : ∀ t, b ≤ t → t < b+k → seq m t = seq m (t+k) := by
    intro t u v
    have h := s (t-b) (by omega)
    rwa [show b+(t-b)=t by omega,show b+k+(t-b)=t+k by omega] at h
  unfold Cut
  rw [atN (n-1) (by omega) (by omega),atN n (by omega) hi,
      show n-1+k=n+k-1 by omega]

theorem evenDiv {m n : Nat} (hm : 3 ≤ m) (d : 2^m ∣ n) : n%2 = 0 := by
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans
    (show 2 ∣ 2^m from Nat.pow_dvd_pow 2 (show 1 ≤ m by omega)) d)

theorem cutShape {m n : Nat} (hm : 3 ≤ m) (c : Cut m n) :
    2^m ∣ n ∨ ∃ i < m, 2^m ∣ n+2^i := by
  obtain ⟨q,t,lt,rfl⟩ : ∃ q t, t < 2^m ∧ n = 2^m*q+t :=
    ⟨n / 2^m,n % 2^m,Nat.mod_lt _ (Nat.two_pow_pos _),(Nat.div_add_mod _ _).symm⟩
  by_cases h : t=0
  · left; exact ⟨q,by omega⟩
  obtain ⟨i,hi,_,e⟩ := (cuts m q m (by omega) (by omega) t (by omega) lt).mp c
  exact Or.inr ⟨i,hi,q+1,by rw [Nat.mul_succ]; omega⟩

theorem oddMarker {m n : Nat} (hm : 3 ≤ m) (c : Cut m n) (odd : n%2=1) :
    2^m ∣ n+1 := by
  rcases cutShape hm c with d|⟨i,_,d⟩
  · have := evenDiv hm d; omega
  cases i with
  | zero => exact d
  | succ i =>
    have := evenDiv hm d
    rw [Nat.pow_succ] at this
    omega

theorem marker {m : Nat} (hm : 3 ≤ m) (q : Nat) : Cut m (2^m*q+(2^m-1)) := by
  have := big hm
  exact (cuts m q m (by omega) (by omega) _ (by omega) (by omega)).mpr
    ⟨0,by omega,by omega,by omega⟩

theorem forceB {m : Nat} (hm : 3 ≤ m) (r : Nat) : Cut m (2^m*(2*r+1)+(2^m-2)) := by
  have := big hm
  exact (cuts m (2*r+1) m (by omega) (by omega) _ (by omega) (by omega)).mpr
    ⟨1,by omega,by rw [oddOnes]; omega,by omega⟩

theorem noEvenBlock {m r t : Nat} (hm : 3 ≤ m) (lo : 0<t) (hi : t<2^m-1) :
    ¬ Cut m (2^m*(2*r)+t) := by
  apply (firstCut hm (2*r)).2.2.2 _ lo
  simpa [First,evenOnes] using hi

theorem central {m b k q : Nat} (hm : 3 ≤ m) (s : Square m b k)
    (hk : 2^(m-1)+1 < k) (small : k < 2^m) (e : b+k = 2^m*q+(2^m-1)) : False := by
  have := big hm
  have hd := dbl hm
  rcases Nat.mod_two_eq_zero_or_one q with even|odd
  · obtain ⟨r,rfl⟩ : ∃ r, q=2*r := ⟨q/2,by omega⟩
    have adj : 2^m*(2*r+1) = b+k+1 := by rw [Nat.mul_succ]; omega
    have hit : ∃ u, 0 < u ∧ u < k ∧ Cut m (b+k+u) := by
      by_cases c : Cut m (2^m*(2*r+1))
      · exact ⟨1,by omega,by omega,adj ▸ c⟩
      have high : m ≤ ones r+1 := by
        apply Classical.byContradiction
        intro hn
        apply c
        unfold Cut
        rw [evenLast hm,base m _ _ (by omega),oddSeq,ite_eq_right hn]
        cases seq m r <;> decide
      have fc := (firstCut hm (2*r+1)).2.2.1
      rw [First,oddOnes,Nat.min_eq_right (by omega),adj, Nat.add_assoc] at fc
      exact ⟨1+(2^m-2^(m-1)),by omega,by omega,fc⟩
    obtain ⟨u,hu,hk',c⟩ := hit
    rw [show b+k+u=b+u+k by omega] at c
    have neg := (copyCut s (show b<b+u by omega) (by omega)).mpr c
    rw [show b+u=2^m*(2*r)+(2^m-1-k+u) by omega] at neg
    exact noEvenBlock hm (by omega) (by omega) neg
  · obtain ⟨r,rfl⟩ : ∃ r, q=2*r+1 := ⟨q/2,by omega⟩
    have c := forceB hm r
    rw [show 2^m*(2*r+1)+(2^m-2)=b+k-1 by omega] at c
    have neg := (copyCut s (show b<b+k-1 by omega) (by omega)).mp c
    have next : 2^m*(2*(r+1))=2^m*(2*r+1)+2^m := by
      rw [show 2*(r+1)=2*r+1+1 by omega,Nat.mul_succ]
    rw [show b+k-1+k=2^m*(2*(r+1))+(k-2) by omega] at neg
    exact noEvenBlock hm (by omega) (by omega) neg

theorem findMarker {m b : Nat} (hm : 3 ≤ m) :
    ∃ q, b < 2^m*q+(2^m-1) ∧ 2^m*q+(2^m-1) ≤ b+2^m := by
  have := big hm
  obtain ⟨q,t,lt,rfl⟩ : ∃ q t, t < 2^m ∧ b = 2^m*q+t :=
    ⟨b / 2^m,b % 2^m,Nat.mod_lt _ (Nat.two_pow_pos _),(Nat.div_add_mod _ _).symm⟩
  by_cases h : t < 2^m-1
  · exact ⟨q,by omega,by omega⟩
  · exact ⟨q+1,by rw [Nat.mul_succ]; omega,by rw [Nat.mul_succ]; omega⟩
end Runs
