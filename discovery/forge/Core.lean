module
@[expose] public section
def Level (a i : Nat) := ∃ t : Nat, a = 2^i * (2*t+1)
theorem halves {x i : Nat} (h : Level x (i+1)) :
    ∃ y, x = 2*y ∧ Level y i := by
  obtain ⟨t,rfl⟩ := h
  rw [Nat.pow_succ',Nat.mul_assoc]
  exact ⟨_,rfl,t,rfl⟩
theorem paired {x y i j k : Nat} (hx : Level x i) (hy : Level y j)
    (e : x + y = 2^k) : i = j := by
  induction k generalizing x y i j with
  | zero =>
    obtain ⟨t,rfl⟩ := hx
    obtain ⟨u,rfl⟩ := hy
    have a := Nat.mul_pos (Nat.two_pow_pos i) (show 0<2*t+1 by omega)
    have b := Nat.mul_pos (Nat.two_pow_pos j) (show 0<2*u+1 by omega)
    simp at e
    omega
  | succ k ih =>
    rw [Nat.pow_succ'] at e
    cases i with
    | zero =>
      obtain ⟨t,rfl⟩ := hx
      simp at e
      cases j with
      | zero => rfl
      | succ j => obtain ⟨v,rfl,_⟩ := halves hy; omega
    | succ i =>
      obtain ⟨u,rfl,hu⟩ := halves hx
      cases j with
      | zero => obtain ⟨t,rfl⟩ := hy; simp at e; omega
      | succ j =>
        obtain ⟨v,rfl,hv⟩ := halves hy
        exact congrArg Nat.succ (ih hu hv (by omega))

theorem raiseLevel {x i : Nat} (h : Level x i) (q : Nat) :
    Level (x+4*q*2^i) i := by
  obtain ⟨t,rfl⟩ := h
  refine ⟨t+2*q,?_⟩
  rw [Nat.mul_comm (4*q),← Nat.mul_add,show 2*t+1+4*q=2*(t+2*q)+1 by omega]

theorem center {x i k q : Nat} (h : Level x i) (hq : 0 < q)
    (eq : x+2*q*2^i=2^k) : False := by
  have factor (n : Nat) (pos : n>0) : ∃ j, Level n j := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases o : n%2=1
      · exact ⟨0,n/2,by simp; omega⟩
      obtain ⟨j,t,u⟩ := ih (n/2) (by omega) (by omega)
      exact ⟨j+1,t,by rw [Nat.pow_succ',Nat.mul_assoc,← u]; omega⟩
  obtain ⟨j,t,u⟩ := factor q hq
  have g : Level (2*q*2^i) (i+j+1) := by
    refine ⟨t,?_⟩
    rw [Nat.pow_succ',Nat.pow_add,Nat.mul_assoc 2, Nat.mul_assoc 2, Nat.mul_assoc (2^i),← u,Nat.mul_comm q]
  have := paired h g eq
  omega
