def F (a : Nat) := (3*a)/2
def B (a : Nat) (b : Int) := if a%2=0 then b+2 else b-1
def Closed (I : Nat → Int → Prop) :=
  ∀ a b, I a b → I (F a) (B a b)
def Ray (I : Nat → Int → Prop) (x m : Nat) (b : Int) :=
  ∀ t : Nat, I (x+m*t) b
theorem halve {I : Nat → Int → Prop} (h : Closed I) {x d : Nat} {b : Int}
    (r : Ray I x (2*d) b) : Ray I (F x) (3*d) (B x b) := by
  intro t
  have v := h _ _ (r t)
  rw [show F (x+2*d*t) = F x + 3*d*t by
        unfold F; rw [Nat.mul_assoc 2 d t,Nat.mul_assoc 3 d t]; omega,
      show B (x+2*d*t) b = B x b by
        unfold B; rw [Nat.mul_assoc 2 d t]; split <;> split <;> omega] at v
  exact v

theorem collapse {I : Nat → Int → Prop} (h : Closed I) (k d x : Nat) (b : Int)
    (odd : d%2=1) (r : Ray I x (2^k*d) b) :
    ∃ y m c, m%2=1 ∧ Ray I y m c := by
  induction k generalizing d x b with
  | zero => exact ⟨x,d,b,odd,by simpa using r⟩
  | succ k ih =>
    rw [Nat.pow_succ', Nat.mul_assoc] at r
    have v := halve h r
    rw [show 3*(2^k*d) = 2^k*(3*d) by rw [Nat.mul_left_comm]] at v
    exact ih _ _ _ (by omega) v

theorem drain {I : Nat → Int → Prop} (h : Closed I) (n m x : Nat) (b : Int)
    (odd : m%2=1) (r : Ray I x m b) :
    ∃ y, I y (b - (n:Int)) := by
  induction n generalizing m x b with
  | zero => exact ⟨x, by simpa using r 0⟩
  | succ n ih =>
    let j := if x%2=0 then 1 else 0
    have hj : (x+m*j)%2=1 := by
      dsimp [j]; split <;> simp <;> omega
    have sub : Ray I (x+m*j) (2*m) b := by
      intro t
      have e := r (j+2*t)
      rw [Nat.mul_add,Nat.mul_left_comm m 2 t,← Nat.add_assoc,← Nat.mul_assoc 2 m t] at e
      exact e
    have v := halve h sub
    rw [B, ite_eq_right (by omega)] at v
    rw [show b - ((n+1:Nat):Int) = b-1-(n:Int) by omega]
    exact ih _ _ _ (by omega) v

theorem factor (m : Nat) (pos : m > 0) : ∃ k d : Nat, d%2=1 ∧ m=2^k*d := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases e : m%2=1
    · exact ⟨0,m,e,by simp⟩
    obtain ⟨k,d,o,u⟩ := ih (m/2) (by omega) (by omega)
    exact ⟨k+1,d,o,by rw [Nat.pow_succ', Nat.mul_assoc,← u]; omega⟩

theorem noPeriodicSafety (I : Nat → Int → Prop) (h : Closed I)
    (safe : ∀ a b, I a b → b ≥ 0) (x m : Nat) (b : Int) (pos : 0 < m)
    (r : Ray I x m b) : False := by
  obtain ⟨k,d,o,e⟩ := factor m pos
  rw [e] at r
  obtain ⟨y,l,c,u,v⟩ := collapse h k d x b o r
  obtain ⟨z,t⟩ := drain h (c.toNat+1) l y c u v
  have := safe _ _ t
  omega
#print axioms noPeriodicSafety
