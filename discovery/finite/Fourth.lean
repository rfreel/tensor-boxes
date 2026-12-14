def phases (x y : Nat) := 5*x=3*y+7 ∨ 5*x+6=3*y ∨ 5*x=3*y+3 ∨ 5*x=3*y+6
theorem beaver_math_olympiad_problem_4
    (a : Nat → Nat) (a_ini : a 0 = 2)
    (a_rec : ∀ n, a (n+1) = if a n % 3 = 0 then a n / 3 + 2 ^ n + 1 else (a n - 2) / 3 + 2 ^ n - 1) :
    ¬ (∃ n, a n % 3 = 1) := by
  have inv (n : Nat) : phases (a n) (2^n) := by
    induction n with
    | zero => rw [a_ini]; unfold phases; decide
    | succ n ih =>
      unfold phases at *
      rw [a_rec, Nat.pow_succ]
      have pos : 0 < 2^n := Nat.two_pow_pos n
      split <;> omega
  rintro ⟨n,e⟩
  have h := inv n
  unfold phases at h
  omega
#print axioms beaver_math_olympiad_problem_4
