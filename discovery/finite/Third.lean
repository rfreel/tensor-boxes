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
theorem bigger {x i : Nat} (h : Level x i) : Level (x+4*2^i) i := by
  obtain ⟨t,rfl⟩ := h
  refine ⟨t+2,?_⟩
  rw [Nat.mul_comm 4,← Nat.mul_add,show 2*t+1+4=2*(t+2)+1 by omega]
theorem mirror (a v : Nat → Nat) (lev : ∀ i, Level (a i) (v i))
    (rec : ∀ i, a (i+1)+1=a i+4*2^(v i)) (k i j : Nat)
    (e : a i + a j + 1 = 2^(k+1)) (ord : i ≤ j) : False := by
  induction j using Nat.strongRecOn generalizing i with
  | ind j ih =>
    rw [Nat.pow_succ'] at e
    by_cases eq : i = j
    · subst i; omega
    cases j with
    | zero => omega
    | succ j =>
      have r := rec j
      have s := rec i
      have u := paired (k:=k+1) (lev i) (bigger (lev j)) (by rw [Nat.pow_succ']; omega)
      rw [u] at s
      by_cases adj : i=j
      · subst i
        have h := paired (k:=k) (lev j) (show Level (2^(v j+1)) (v j+1) from ⟨0,by simp⟩)
          (by rw [Nat.pow_succ']; omega)
        omega
      exact ih j (by omega) (i+1) (by rw [Nat.pow_succ']; omega) (by omega)

theorem third (a v : Nat → Nat) (init : a 0=2)
    (lev : ∀ i, Level (a i) (v i)) (rec : ∀ i, a (i+1)+1=a i+4*2^(v i)) :
    ¬ ∃ n k : Nat, a n = 4^k := by
  rintro ⟨n,k,e⟩
  cases n with
  | zero => cases k with
            | zero => simp [init] at e
            | succ k => rw [Nat.pow_succ] at e; omega
  | succ n =>
    have t := rec n
    have h : v n = 0 := by
      cases k with
      | zero => simp at e; have := Nat.two_pow_pos (v n); omega
      | succ k =>
        rw [Nat.pow_succ] at e
        have l := lev n
        cases u : v n with
        | zero => rfl
        | succ z =>
          rw [u] at l
          obtain ⟨w,hw,_⟩ := halves l
          have := Nat.two_pow_pos (v n)
          omega
    rw [h] at t
    cases k with
    | zero => simp at e t; omega
    | succ k =>
      rw [Nat.pow_succ] at e
      apply mirror a v lev rec (2*k+1) 0 n _ (by omega)
      rw [Nat.pow_succ,Nat.pow_succ, Nat.pow_mul]
      change a 0 + a n + 1 = 4^k * 2 * 2
      omega
#print axioms third
