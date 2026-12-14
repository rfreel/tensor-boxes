module
public import Imports
@[expose] public section
open Real
noncomputable section
namespace Sep
def h (x : ℝ) := -x * log x
def ent {n : ℕ} (p : Fin n → ℝ) := ∑ i, h (p i)
structure Prob (n : ℕ) where
  p : Fin n → ℝ
  pos : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1
lemma tangent (x a : ℝ) (hx : 0 ≤ x) (ha : 0 < a) :
    h x ≤ x * log a + 1 / a - x := by
  rcases hx.eq_or_lt with e|e
  · subst x; simp [h, ha.le]
  have l := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (show 0 < 1 / (x*a) by positivity)) e.le
  rw [one_div, log_inv, log_mul e.ne' ha.ne', mul_sub, show x * (x*a)⁻¹ = 1/a by field_simp] at l
  unfold h
  linarith
lemma bit (p : Prob 2) : ent p.p ≤ log 2 := by
  have e := p.total
  rw [Fin.sum_univ_two] at e
  unfold ent
  rw [Fin.sum_univ_two]
  linarith [tangent _ 2 (p.pos 0) (by norm_num), tangent _ 2 (p.pos 1) (by norm_num),
    congrArg (· * log 2) e]
lemma middle (p : Prob 4) (a : p.p 2 ≤ 1/100) (b : p.p 3 ≤ 1/100) :
    ent p.p ≤ log 2 + 21/160 := by
  have e := p.total
  rw [Fin.sum_univ_four] at e
  have f : log 64 = 6 * log 2 := by rw [show (64:ℝ) = 2^6 by norm_num, log_pow]; norm_num
  have g := tangent _ 64 (p.pos 2) (by norm_num)
  have j := tangent _ 64 (p.pos 3) (by norm_num)
  rw [f] at g j
  have l : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  unfold ent
  rw [Fin.sum_univ_four]
  linarith [tangent _ 2 (p.pos 0) (by norm_num), tangent _ 2 (p.pos 1) (by norm_num),
    congrArg (· * log 2) e, mul_le_of_le_one_right (p.pos 2) l, mul_le_of_le_one_right (p.pos 3) l]
lemma collision {n : ℕ} (p : Prob n) (c : ℝ) (hc : 0 < c) (e : ∑ i, (p.p i)^2 = c) :
    -log c ≤ ent p.p := by
  have aux (x : ℝ) (hx : 0 ≤ x) : x * (-log c) + x - x^2 / c ≤ h x := by
    rcases hx.eq_or_lt with z|z
    · subst x; simp [h]
    have v := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos z hc)) z.le
    rw [log_div z.ne' hc.ne', mul_sub x (x / c), ← mul_div_assoc, ← sq] at v
    unfold h
    linarith
  have s := Finset.sum_le_sum (s:=Finset.univ) fun i _ => aux _ (p.pos i)
  simp only [div_eq_mul_inv] at s
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, e,
    p.total, ← div_eq_mul_inv, div_self hc.ne'] at s
  unfold ent
  linarith
lemma gap : 2*(3*log 2+21/160) < log 88 := by
  have e : log 64 = 6 * log 2 := by rw [show (64:ℝ) = 2^6 by norm_num, log_pow]; norm_num
  have l := log_le_sub_one_of_pos (show (0:ℝ)<64/88 by norm_num)
  rw [log_div (by norm_num) (by norm_num)] at l
  linarith
end Sep
