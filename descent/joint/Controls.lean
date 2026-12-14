import Bridge
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
theorem case_0 (a : Nat → Nat) (ini : a 0 = 2) (step : ∀ n : Nat, a (n+1) = a n + 2 ^ (padicValNat 2 (a n) + 2) - 1) : ¬ (∃ n k : Nat, a n + 0 = 4^k) := by
  have h0 := ini
  let v := fun i => padicValNat 2 (a i)
  have law (i : Nat) : a (i+1)+1=a i+4*2^(v i) := by
    rw [step,Nat.pow_add,Nat.mul_comm (2^(padicValNat 2 (a i)))]
    change a i + 4 * 2^(v i) - 1 + 1 = _
    have := Nat.two_pow_pos (v i)
    omega
  have lev (i : Nat) : Level (a i) (v i) := by
    apply valuation
    cases i with
    | zero => omega
    | succ i => have := law i; have := Nat.two_pow_pos (v i); omega
  have forbid (k i j : Nat) (e : 1*a i+1*a j+1=2^(k+1)) (ord : i≤j) : False := by
    induction j using Nat.strongRecOn generalizing i with
    | ind j ih =>
      rw [Nat.pow_succ'] at e
      by_cases eq : i=j
      · subst i; omega
      cases j with
      | zero => omega
      | succ j =>
        have r := law j
        have f := law i
        have l := paired (k:=k+1) (lev i) (raiseLevel (lev j) 1) (by rw [Nat.pow_succ']; omega)
        rw [l] at f
        by_cases adj : i=j
        · subst i
          exact center (k:=k) (q:=1) (lev j) (by decide) (by omega)
        exact ih j (by omega) (i+1) (by rw [Nat.pow_succ']; omega) (by omega)
  rintro ⟨n,k,eq⟩
  cases n with
  | zero =>
    by_cases small : k ≤ 0
    · have := Nat.pow_le_pow_right (show 0<4 by decide) small
      omega
    · have := Nat.pow_le_pow_right (show 0<4 by decide) (show 1 ≤ k by omega)
      omega
  | succ n =>
    have p : 1 < a (n+1) + 0 := by
      have bnd (i : Nat) : 2 ≤ a i := by
        induction i with
        | zero => omega
        | succ i ih => have := law i; have := Nat.two_pow_pos (v i); omega
      have := bnd (n+1)
      omega
    cases k with
    | zero => rw [eq] at p; contradiction
    | succ k =>
      rw [Nat.pow_succ] at eq
      have r := law n
      have zero : v n = 0 := by
        cases u : v n with
        | zero => rfl
        | succ i =>
          have l := lev n
          rw [u] at l
          obtain ⟨y,hy,_⟩ := halves l
          omega
      rw [zero] at r
      by_cases ord : 0 ≤ n
      · apply forbid (2*k+1) 0 n _ ord
        rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_mul]
        change _ = 4^k*2*2
        omega
      · apply forbid (2*k+1) n 0 _ (by omega)
        rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_mul]
        change _ = 4^k*2*2
        omega
#print axioms case_0
theorem case_1 (a : Nat → Nat) (ini : a 0 = 2) (step : ∀ n : Nat, a (n+1) = if a n % 3 = 0 then a n / 3 + 2^n + 1 else (a n - 2) / 3 + 2^n - 1) : ¬ (∃ n : Nat, a n % 3 = 1) := by
  have inv (n : Nat) : 5*a n+6=3*2^n+0 ∨ 5*a n+0=3*2^n+3 ∨ 5*a n+0=3*2^n+6 ∨ 5*a n+0=3*2^n+7 := by
    induction n with
    | zero => rw [ini]; decide +kernel
    | succ n ih =>
      rw [step,Nat.pow_succ]
      have := Nat.pow_pos (show 0<2 by decide) (n:=n)
      split <;> omega
  rintro ⟨n,h⟩
  have := inv n
  omega
#print axioms case_1
