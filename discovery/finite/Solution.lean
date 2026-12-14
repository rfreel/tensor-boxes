module
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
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
theorem beaver_math_olympiad_problem_3 (a : ℕ → ℕ) (a_ini : a 0 = 2)
    (raw : ∀ n, a (n+1) = a n + 2 ^ (padicValNat 2 (a n) + 2) - 1) :
    ¬ ∃ n k : ℕ, a n = 4^k := by
  have a_rec (n : ℕ) : a (n+1) = a n + 4 * 2 ^ (padicValNat 2 (a n)) - 1 := by
    rw [raw,pow_add,Nat.mul_comm 4]; rfl
  have pos (n : ℕ) : a n ≠ 0 := by
    cases n with
    | zero => omega
    | succ n => rw [a_rec]; have := Nat.two_pow_pos (padicValNat 2 (a n)); omega
  apply third a (fun n => padicValNat 2 (a n)) a_ini
  · intro i
    obtain ⟨z,hz⟩ := pow_multiplicity_dvd 2 (a i)
    have odd : z%2=1 := by
      by_contra h
      apply pow_succ_multiplicity_not_dvd (p:=2) (pos i)
      refine ⟨z/2,?_⟩
      rw [pow_succ,mul_assoc,show 2*(z/2)=z by omega]
      exact hz
    exact ⟨z/2,by rw [show 2*(z/2)+1=z by omega]; simpa only [Nat.padicValNat_def] using hz⟩
  · intro i
    rw [a_rec]
    have := Nat.two_pow_pos (padicValNat 2 (a i))
    omega
#print axioms beaver_math_olympiad_problem_3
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
