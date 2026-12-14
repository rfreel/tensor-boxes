import Bridge
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
theorem case_4 (a : Nat → Nat) (ini : a 0 = 3) (step : ∀ n : Nat, a (n+1) = a n + 2 ^ (padicValNat 2 (a n) + 4) - 1) : ¬ (∃ n k : Nat, a n + 4 = 4^k) := by
  have h0 := ini
  let v := fun i => padicValNat 2 (a i)
  have law (i : Nat) : a (i+1)+1=a i+16*2^(v i) := by
    rw [step,Nat.pow_add,Nat.mul_comm (2^(padicValNat 2 (a i)))]
    change a i + 16 * 2^(v i) - 1 + 1 = _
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
        have l := paired (k:=k+1) (lev i) (raiseLevel (lev j) 4) (by rw [Nat.pow_succ']; omega)
        rw [l] at f
        by_cases adj : i=j
        · subst i
          exact center (k:=k) (q:=4) (lev j) (by decide) (by omega)
        exact ih j (by omega) (i+1) (by rw [Nat.pow_succ']; omega) (by omega)
  rintro ⟨n,k,eq⟩
  have aux : False := by
    have p : 1 < a n + 4 := by
      have bnd (i : Nat) : 3 ≤ a i := by
        induction i with
        | zero => omega
        | succ i ih => have := law i; have := Nat.two_pow_pos (v i); omega
      have := bnd n
      omega
    cases k with
    | zero => rw [eq] at p; contradiction
    | succ k =>
      rw [Nat.pow_succ] at eq
      by_cases ord : 0 ≤ n
      · apply forbid (2*k+1) 0 n _ ord
        rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_mul]
        change _ = 4^k*2*2
        omega
      · apply forbid (2*k+1) n 0 _ (by omega)
        rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_mul]
        change _ = 4^k*2*2
        omega
  exact aux
#print axioms case_4
theorem case_9 (a : Nat → Nat) (ini : a 0 = 5) (step : ∀ n : Nat, a (n+1) = a n + 2 ^ (padicValNat 2 (a n) + 2) - 1) : ¬ (∃ n k : Nat, a n + 9 = 4^k) := by
  have h0 := ini
  have h1 : a 1 = 8 := by rw [step 0,h0] <;> decide +kernel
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
  have aux : False := by
    have p : 1 < a n + 9 := by
      have bnd (i : Nat) : 5 ≤ a i := by
        induction i with
        | zero => omega
        | succ i ih => have := law i; have := Nat.two_pow_pos (v i); omega
      have := bnd n
      omega
    cases k with
    | zero => rw [eq] at p; contradiction
    | succ k =>
      rw [Nat.pow_succ] at eq
      by_cases ord : 1 ≤ n
      · apply forbid (2*k+1) 1 n _ ord
        rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_mul]
        change _ = 4^k*2*2
        omega
      · apply forbid (2*k+1) n 1 _ (by omega)
        rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_mul]
        change _ = 4^k*2*2
        omega
  exact aux
#print axioms case_9
theorem case_12 (a : Nat → Nat) (ini : a 0 = 11) (step : ∀ n : Nat, a (n+1) = if a n % 6 = 0 then a n / 6 + 5^n + 1 else (a n - 4) / 6 + 5^n - 1) : (∃ n : Nat, a n % 6 = 2) := by
  have h0 := ini
  have h1 : a 1 = 1 := by rw [step 0,h0] <;> decide +kernel
  have h2 : a 2 = 4 := by rw [step 1,h1] <;> decide +kernel
  have h3 : a 3 = 24 := by rw [step 2,h2] <;> decide +kernel
  have h4 : a 4 = 130 := by rw [step 3,h3] <;> decide +kernel
  have h5 : a 5 = 645 := by rw [step 4,h4] <;> decide +kernel
  have h6 : a 6 = 3230 := by rw [step 5,h5] <;> decide +kernel
  exact ⟨6,by rw [h6] <;> decide +kernel⟩
#print axioms case_12
theorem case_13 (a : Nat → Nat) (ini : a 0 = 6) (step : ∀ n : Nat, a (n+1) = if a n % 7 = 0 then a n / 7 + 5^n + 4 else (a n - 6) / 7 + 5^n - 1) : (∃ n : Nat, a n % 7 = 4) := by
  have h0 := ini
  have h1 : a 1 = 0 := by rw [step 0,h0] <;> decide +kernel
  have h2 : a 2 = 9 := by rw [step 1,h1] <;> decide +kernel
  have h3 : a 3 = 24 := by rw [step 2,h2] <;> decide +kernel
  have h4 : a 4 = 126 := by rw [step 3,h3] <;> decide +kernel
  have h5 : a 5 = 647 := by rw [step 4,h4] <;> decide +kernel
  have h6 : a 6 = 3215 := by rw [step 5,h5] <;> decide +kernel
  have h7 : a 7 = 16082 := by rw [step 6,h6] <;> decide +kernel
  have h8 : a 8 = 80420 := by rw [step 7,h7] <;> decide +kernel
  exact ⟨8,by rw [h8] <;> decide +kernel⟩
#print axioms case_13
theorem case_14 (a : Nat → Nat) (ini : a 0 = 8) (step : ∀ n : Nat, a (n+1) = if a n % 3 = 0 then a n / 3 + 3^n + 3 else (a n - 1) / 3 + 3^n - 1) : ¬ (∃ n : Nat, a n % 3 = 0) := by
  have inv (n : Nat) : 8*a n+19=3*3^n+0 ∨ 8*a n+17=3*3^n+0 ∨ 8*a n+11=3*3^n+0 ∨ 8*a n+0=3*3^n+7 ∨ 8*a n+0=3*3^n+61 := by
    induction n with
    | zero => rw [ini]; decide +kernel
    | succ n ih =>
      rw [step,Nat.pow_succ]
      have := Nat.pow_pos (show 0<3 by decide) (n:=n)
      split <;> omega
  rintro ⟨n,h⟩
  have := inv n
  omega
#print axioms case_14
theorem case_15 (a : Nat → Nat) (ini : a 0 = 6) (step : ∀ n : Nat, a (n+1) = if a n % 3 = 0 then a n / 3 + 4^n + 3 else (a n - 2) / 3 + 4^n - 0) : (∃ n : Nat, a n % 3 = 2) := by
  have h0 := ini
  have h1 : a 1 = 6 := by rw [step 0,h0] <;> decide +kernel
  have h2 : a 2 = 9 := by rw [step 1,h1] <;> decide +kernel
  have h3 : a 3 = 22 := by rw [step 2,h2] <;> decide +kernel
  have h4 : a 4 = 70 := by rw [step 3,h3] <;> decide +kernel
  have h5 : a 5 = 278 := by rw [step 4,h4] <;> decide +kernel
  exact ⟨5,by rw [h5] <;> decide +kernel⟩
#print axioms case_15
theorem case_16 (a : Nat → Nat) (ini : a 0 = 7) (step : ∀ n : Nat, a (n+1) = if a n % 7 = 0 then a n / 7 + 5^n + 4 else (a n - 2) / 7 + 5^n - 0) : (∃ n : Nat, a n % 7 = 3) := by
  have h0 := ini
  have h1 : a 1 = 6 := by rw [step 0,h0] <;> decide +kernel
  have h2 : a 2 = 5 := by rw [step 1,h1] <;> decide +kernel
  have h3 : a 3 = 25 := by rw [step 2,h2] <;> decide +kernel
  have h4 : a 4 = 128 := by rw [step 3,h3] <;> decide +kernel
  have h5 : a 5 = 643 := by rw [step 4,h4] <;> decide +kernel
  have h6 : a 6 = 3216 := by rw [step 5,h5] <;> decide +kernel
  exact ⟨6,by rw [h6] <;> decide +kernel⟩
#print axioms case_16
theorem case_17 (a : Nat → Nat) (ini : a 0 = 5) (step : ∀ n : Nat, a (n+1) = if a n % 3 = 0 then a n / 3 + 5^n + 2 else (a n - 2) / 3 + 5^n - 1) : (∃ n : Nat, a n % 3 = 2) := by
  have h0 := ini
  exact ⟨0,by rw [h0] <;> decide +kernel⟩
#print axioms case_17
theorem case_18 (a : Nat → Nat) (ini : a 0 = 6) (step : ∀ n : Nat, a (n+1) = if a n % 3 = 0 then a n / 3 + 5^n + 1 else (a n - 1) / 3 + 5^n - 0) : (∃ n : Nat, a n % 3 = 1) := by
  have h0 := ini
  have h1 : a 1 = 4 := by rw [step 0,h0] <;> decide +kernel
  exact ⟨1,by rw [h1] <;> decide +kernel⟩
#print axioms case_18
theorem case_19 (a : Nat → Nat) (ini : a 0 = 10) (step : ∀ n : Nat, a (n+1) = if a n % 4 = 0 then a n / 4 + 5^n + 1 else (a n - 1) / 4 + 5^n - 1) : (∃ n : Nat, a n % 4 = 0) := by
  have h0 := ini
  have h1 : a 1 = 2 := by rw [step 0,h0] <;> decide +kernel
  have h2 : a 2 = 4 := by rw [step 1,h1] <;> decide +kernel
  exact ⟨2,by rw [h2] <;> decide +kernel⟩
#print axioms case_19
theorem case_20 (a : Nat → Nat) (ini : a 0 = 2) (step : ∀ n : Nat, a (n+1) = if a n % 7 = 0 then a n / 7 + 3^n + 2 else (a n - 3) / 7 + 3^n - 0) : (∃ n : Nat, a n % 7 = 0) := by
  have h0 := ini
  have h1 : a 1 = 1 := by rw [step 0,h0] <;> decide +kernel
  have h2 : a 2 = 3 := by rw [step 1,h1] <;> decide +kernel
  have h3 : a 3 = 9 := by rw [step 2,h2] <;> decide +kernel
  have h4 : a 4 = 27 := by rw [step 3,h3] <;> decide +kernel
  have h5 : a 5 = 84 := by rw [step 4,h4] <;> decide +kernel
  exact ⟨5,by rw [h5] <;> decide +kernel⟩
#print axioms case_20
theorem case_21 (a : Nat → Nat) (ini : a 0 = 3) (step : ∀ n : Nat, a (n+1) = if a n % 3 = 0 then a n / 3 + 3^n + 1 else (a n - 1) / 3 + 3^n - 0) : (∃ n : Nat, a n % 3 = 1) := by
  have h0 := ini
  have h1 : a 1 = 3 := by rw [step 0,h0] <;> decide +kernel
  have h2 : a 2 = 5 := by rw [step 1,h1] <;> decide +kernel
  have h3 : a 3 = 10 := by rw [step 2,h2] <;> decide +kernel
  exact ⟨3,by rw [h3] <;> decide +kernel⟩
#print axioms case_21
theorem case_22 (a : Nat → Nat) (ini : a 0 = 6) (step : ∀ n : Nat, a (n+1) = if a n % 6 = 0 then a n / 6 + 4^n + 0 else (a n - 2) / 6 + 4^n - 1) : (∃ n : Nat, a n % 6 = 4) := by
  have h0 := ini
  have h1 : a 1 = 2 := by rw [step 0,h0] <;> decide +kernel
  have h2 : a 2 = 3 := by rw [step 1,h1] <;> decide +kernel
  have h3 : a 3 = 15 := by rw [step 2,h2] <;> decide +kernel
  have h4 : a 4 = 65 := by rw [step 3,h3] <;> decide +kernel
  have h5 : a 5 = 265 := by rw [step 4,h4] <;> decide +kernel
  have h6 : a 6 = 1066 := by rw [step 5,h5] <;> decide +kernel
  exact ⟨6,by rw [h6] <;> decide +kernel⟩
#print axioms case_22
theorem case_23 (a : Nat → Nat) (ini : a 0 = 3) (step : ∀ n : Nat, a (n+1) = if a n % 4 = 0 then a n / 4 + 3^n + 1 else (a n - 3) / 4 + 3^n - 1) : (∃ n : Nat, a n % 4 = 0) := by
  have h0 := ini
  have h1 : a 1 = 0 := by rw [step 0,h0] <;> decide +kernel
  exact ⟨1,by rw [h1] <;> decide +kernel⟩
#print axioms case_23
theorem case_24 (a : Nat → Nat) (ini : a 0 = 12) (step : ∀ n : Nat, a (n+1) = 11 * a n * a n + 9 * a n + 4) : (∃ n : Nat, a n % 19 = 1) := by
  have h0 := ini
  have h1 : a 1 = 1696 := by rw [step 0,h0] <;> decide +kernel
  have h2 : a 2 = 31655844 := by rw [step 1,h1] <;> decide +kernel
  exact ⟨2,by rw [h2] <;> decide +kernel⟩
#print axioms case_24
theorem case_25 (a : Nat → Nat) (ini : a 0 = 18) (step : ∀ n : Nat, a (n+1) = 4 * a n * a n + 12 * a n + 0) : ¬ (∃ n : Nat, a n % 17 = 5) := by
  have inv (n : Nat) : a n % 17 = 1 ∨ a n % 17 = 16 ∨ a n % 17 = 9 ∨ a n % 17 = 7 ∨ a n % 17 = 8 ∨ a n % 17 = 12 ∨ a n % 17 = 6 := by
    induction n with
    | zero => rw [ini]; decide +kernel
    | succ n ih =>
      rw [step]
      have red (x : Nat) : (4*x*x+12*x+0)%17=(4*(x%17)*(x%17)+12*(x%17)+0)%17 := by
        simp only [Nat.add_mod, Nat.mul_mod,Nat.mod_mod]
      rw [red]
      rcases ih with h | h | h | h | h | h | h <;> rw [h] <;> decide +kernel
  rintro ⟨n,h⟩
  have := inv n
  omega
#print axioms case_25
theorem case_26 (a : Nat → Nat) (ini : a 0 = 4) (step : ∀ n : Nat, a (n+1) = 4 * a n * a n + 0 * a n + 1) : (∃ n : Nat, a n % 4 = 1) := by
  have h0 := ini
  have h1 : a 1 = 65 := by rw [step 0,h0] <;> decide +kernel
  exact ⟨1,by rw [h1] <;> decide +kernel⟩
#print axioms case_26
theorem case_27 (a : Nat → Nat) (ini : a 0 = 14) (step : ∀ n : Nat, a (n+1) = 2 * a n * a n + 1 * a n + 6) : ¬ (∃ n : Nat, a n % 17 = 5) := by
  have inv (n : Nat) : a n % 17 = 14 ∨ a n % 17 = 4 ∨ a n % 17 = 8 ∨ a n % 17 = 6 ∨ a n % 17 = 16 ∨ a n % 17 = 7 ∨ a n % 17 = 9 := by
    induction n with
    | zero => rw [ini]; decide +kernel
    | succ n ih =>
      rw [step]
      have red (x : Nat) : (2*x*x+1*x+6)%17=(2*(x%17)*(x%17)+1*(x%17)+6)%17 := by
        simp only [Nat.add_mod, Nat.mul_mod,Nat.mod_mod]
      rw [red]
      rcases ih with h | h | h | h | h | h | h <;> rw [h] <;> decide +kernel
  rintro ⟨n,h⟩
  have := inv n
  omega
#print axioms case_27
theorem case_28 (a : Nat → Nat) (ini : a 0 = 5) (step : ∀ n : Nat, a (n+1) = 7 * a n * a n + 12 * a n + 10) : ¬ (∃ n : Nat, a n % 18 = 10) := by
  have inv (n : Nat) : a n % 2 = 1 := by
    induction n with
    | zero => rw [ini]; decide +kernel
    | succ n ih =>
      rw [step]
      have red (x : Nat) : (7*x*x+12*x+10)%2=(7*(x%2)*(x%2)+12*(x%2)+10)%2 := by
        simp only [Nat.add_mod, Nat.mul_mod,Nat.mod_mod]
      rw [red]
      rcases ih with h <;> rw [h] <;> decide +kernel
  rintro ⟨n,h⟩
  have := inv n
  omega
#print axioms case_28
theorem case_29 (a : Nat → Nat) (ini : a 0 = 30) (step : ∀ n : Nat, a (n+1) = 5 * a n * a n + 0 * a n + 0) : (∃ n : Nat, a n % 11 = 4) := by
  have h0 := ini
  have h1 : a 1 = 4500 := by rw [step 0,h0] <;> decide +kernel
  have h2 : a 2 = 101250000 := by rw [step 1,h1] <;> decide +kernel
  have h3 : a 3 = 51257812500000000 := by rw [step 2,h2] <;> decide +kernel
  exact ⟨3,by rw [h3] <;> decide +kernel⟩
#print axioms case_29
theorem case_30 (a : Nat → Nat) (ini : a 0 = 15) (step : ∀ n : Nat, a (n+1) = 9 * a n * a n + 5 * a n + 8) : ¬ (∃ n : Nat, a n % 30 = 12) := by
  have inv (n : Nat) : a n % 15 = 0 ∨ a n % 15 = 8 ∨ a n % 15 = 9 ∨ a n % 15 = 2 := by
    induction n with
    | zero => rw [ini]; decide +kernel
    | succ n ih =>
      rw [step]
      have red (x : Nat) : (9*x*x+5*x+8)%15=(9*(x%15)*(x%15)+5*(x%15)+8)%15 := by
        simp only [Nat.add_mod, Nat.mul_mod,Nat.mod_mod]
      rw [red]
      rcases ih with h | h | h | h <;> rw [h] <;> decide +kernel
  rintro ⟨n,h⟩
  have := inv n
  omega
#print axioms case_30
theorem case_31 (a : Nat → Nat) (ini : a 0 = 18) (step : ∀ n : Nat, a (n+1) = 6 * a n * a n + 8 * a n + 11) : ¬ (∃ n : Nat, a n % 10 = 4) := by
  have inv (n : Nat) : a n % 10 = 8 ∨ a n % 10 = 9 := by
    induction n with
    | zero => rw [ini]; decide +kernel
    | succ n ih =>
      rw [step]
      have red (x : Nat) : (6*x*x+8*x+11)%10=(6*(x%10)*(x%10)+8*(x%10)+11)%10 := by
        simp only [Nat.add_mod, Nat.mul_mod,Nat.mod_mod]
      rw [red]
      rcases ih with h | h <;> rw [h] <;> decide +kernel
  rintro ⟨n,h⟩
  have := inv n
  omega
#print axioms case_31
theorem case_32 (a : Nat → Nat) (ini : a 0 = 12) (step : ∀ n : Nat, a (n+1) = 9 * a n * a n + 12 * a n + 0) : ¬ (∃ n : Nat, a n % 12 = 1) := by
  have inv (n : Nat) : a n % 2 = 0 := by
    induction n with
    | zero => rw [ini]; decide +kernel
    | succ n ih =>
      rw [step]
      have red (x : Nat) : (9*x*x+12*x+0)%2=(9*(x%2)*(x%2)+12*(x%2)+0)%2 := by
        simp only [Nat.add_mod, Nat.mul_mod,Nat.mod_mod]
      rw [red]
      rcases ih with h <;> rw [h] <;> decide +kernel
  rintro ⟨n,h⟩
  have := inv n
  omega
#print axioms case_32
theorem case_33 (a : Nat → Nat) (ini : a 0 = 24) (step : ∀ n : Nat, a (n+1) = 9 * a n * a n + 1 * a n + 8) : ¬ (∃ n : Nat, a n % 30 = 16) := by
  have inv (n : Nat) : a n % 15 = 9 ∨ a n % 15 = 11 ∨ a n % 15 = 13 ∨ a n % 15 = 12 := by
    induction n with
    | zero => rw [ini]; decide +kernel
    | succ n ih =>
      rw [step]
      have red (x : Nat) : (9*x*x+1*x+8)%15=(9*(x%15)*(x%15)+1*(x%15)+8)%15 := by
        simp only [Nat.add_mod, Nat.mul_mod,Nat.mod_mod]
      rw [red]
      rcases ih with h | h | h | h <;> rw [h] <;> decide +kernel
  rintro ⟨n,h⟩
  have := inv n
  omega
#print axioms case_33
theorem case_34 (a : Nat → Nat) (ini : a 0 = 28) (step : ∀ n : Nat, a (n+1) = 11 * a n * a n + 6 * a n + 9) : (∃ n : Nat, a n % 13 = 9) := by
  have h0 := ini
  have h1 : a 1 = 8801 := by rw [step 0,h0] <;> decide +kernel
  have h2 : a 2 = 852086426 := by rw [step 1,h1] <;> decide +kernel
  exact ⟨2,by rw [h2] <;> decide +kernel⟩
#print axioms case_34
theorem case_35 (a : Nat → Nat) (ini : a 0 = 3) (step : ∀ n : Nat, a (n+1) = 12 * a n * a n + 2 * a n + 3) : ¬ (∃ n : Nat, a n % 25 = 12) := by
  have inv (n : Nat) : a n % 25 = 3 ∨ a n % 25 = 17 ∨ a n % 25 = 5 ∨ a n % 25 = 13 ∨ a n % 25 = 7 := by
    induction n with
    | zero => rw [ini]; decide +kernel
    | succ n ih =>
      rw [step]
      have red (x : Nat) : (12*x*x+2*x+3)%25=(12*(x%25)*(x%25)+2*(x%25)+3)%25 := by
        simp only [Nat.add_mod, Nat.mul_mod,Nat.mod_mod]
      rw [red]
      rcases ih with h | h | h | h | h <;> rw [h] <;> decide +kernel
  rintro ⟨n,h⟩
  have := inv n
  omega
#print axioms case_35
