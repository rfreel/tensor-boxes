import Controls
theorem beaver_math_olympiad_problem_3
    (a : ℕ → ℕ) (a_ini : a 0 = 2)
    (a_rec : ∀ n, a (n+1) = a n + 2 ^ (padicValNat 2 (a n) + 2) - 1) :
    ¬ (∃ n k, a n = 4 ^ k) := case_0 a a_ini a_rec
theorem beaver_math_olympiad_problem_4
    (a : ℕ → ℕ) (a_ini : a 0 = 2)
    (a_rec : ∀ n, a (n+1) = if a n % 3 = 0 then a n / 3 + 2 ^ n + 1 else (a n - 2) / 3 + 2 ^ n - 1) :
    ¬ (∃ n, a n % 3 = 1) := case_1 a a_ini a_rec
#print axioms beaver_math_olympiad_problem_3
#print axioms beaver_math_olympiad_problem_4
