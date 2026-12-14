module
public import Mat
public import DataSq
@[expose] public section
noncomputable section
namespace Sep
open Matrix Real
variable {r c : ℕ}
def realMat (m : Table r c) : Matrix (Fin r) (Fin c) ℝ := of fun i j => (m i j : ℝ)
def gramR (m : Table r c) := realMat m * (realMat m)ᴴ
lemma ps (m : Table r c) : (gramR m).IsHermitian := isHermitian_mul_conjTranspose_self _
lemma castG (m : Table r c) (i j) : (gramR m) i j = (gram m i j : ℝ) := by
  simp [gramR,Matrix.mul_apply,realMat,gram,isum,Fin.sum_ofFn]
lemma castTr (m : Table r c) : (gramR m).trace = (tr m : ℝ) := by
  simp [Matrix.trace,castG,tr,isum,Fin.sum_ofFn]
lemma castTr2 (m : Table r c) : (gramR m * gramR m).trace = (tr2 m : ℝ) := by
  simp [Matrix.trace,Matrix.mul_apply,castG,tr2,isum,Fin.sum_ofFn]
def ev (m : Table r c) := (ps m).eigenvalues
lemma ev1 (m : Table r c) : ∑ i, ev m i = (tr m : ℝ) := by
  rw [← castTr,(ps m).trace_eq_sum_eigenvalues]
  simp [ev]
lemma ev2 (m : Table r c) : ∑ i, (ev m i)^2 = (tr2 m : ℝ) := by
  rw [← castTr2]
  have e := (ps m).spectral_theorem
  conv_rhs => rw [e, ← map_mul, diagonal_mul_diagonal, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle]
  simp [Matrix.trace_diagonal,ev,sq]
def entropy (m : Table r c) := ent fun i => ev m i / (tr m : ℝ)
def pur (m : Table r c) := (tr2 m : ℝ) / (tr m : ℝ)^2
lemma est (m : Table r c) (a : 0 < tr m) (b : 0 < tr2 m) :
    -log (pur m) ≤ entropy m := by
  have u : 0 < (tr m : ℝ) := by exact_mod_cast a
  have v : 0 < (tr2 m : ℝ) := by exact_mod_cast b
  let p : Prob r := {
    p := fun i => ev m i / (tr m : ℝ)
    pos := fun i => div_nonneg (eigenvalues_self_mul_conjTranspose_nonneg (realMat m) i) u.le
    total := by simp only [div_eq_mul_inv, ← Finset.sum_mul, ev1, mul_inv_cancel₀ u.ne'] }
  apply collision p (pur m) (by unfold pur; positivity)
  simp only [p,div_pow]
  simp only [div_eq_mul_inv,← Finset.sum_mul,ev2,pur]
end Sep
