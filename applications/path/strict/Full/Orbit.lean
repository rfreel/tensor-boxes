module
public import Pencil
public import Entropy
@[expose] public section
noncomputable section
namespace Sep
def g (i : Fin 4) : ℝ := if i = 0 then 10 else 1
-- In the magic basis, X = P diag(g) Q. For orthogonal P,Q,
-- Xᵀ = Q⁻¹ diag(g) P⁻¹. The two equations are SVD and its transpose.
structure Orbit where
  P : V ≃ₗ[ℂ] V
  Q : V ≃ₗ[ℂ] V
  U : V ≃ₗ[ℂ] V
  V₁ : V ≃ₗ[ℂ] V
  U' : V ≃ₗ[ℂ] V
  V' : V ≃ₗ[ℂ] V
  u : ∀ x, en (U x) = en x
  v : ∀ x, en (V₁ x) = en x
  u' : ∀ x, en (U' x) = en x
  v' : ∀ x, en (V' x) = en x
  s : Fin 4 → ℝ
  ord : Antitone (fun i => s i ^ 2)
  left : ∀ x, P (scale g (Q (V₁ x))) = U (scale s x)
  right : ∀ x, Q.symm (scale g (P.symm (U' x))) = V' (scale s x)
def reduce (w : Orbit) : Pencil w.s where
  B := w.P.trans w.U'.symm
  C := w.P.trans w.U.symm
  K := (w.V'.trans w.V₁.symm).toLinearMap
  iso := by
    intro x
    change en (w.V₁.symm (w.V' x)) = _
    rw [← w.v (w.V₁.symm _), LinearEquiv.apply_symm_apply,w.v']
  same := by
    intro z
    change en (w.U'.symm (w.P z)) = en (w.U.symm (w.P z))
    rw [← w.u' (w.U'.symm _),← w.u (w.U.symm _),LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  eqn := by
    intro z
    change scale w.s (w.V₁.symm (w.V' (scale w.s (w.U'.symm (w.P z))))) = w.U.symm (w.P _)
    apply w.U.injective
    rw [← w.left, ← w.right]
    simp only [LinearEquiv.apply_symm_apply,LinearEquiv.symm_apply_apply]
    congr 1
    funext i
    change (g i : ℂ) * ((g i : ℂ) * z i) = (lam i : ℂ)*z i
    by_cases e : i = 0 <;> norm_num [g,lam,e] <;> ring
  ord := w.ord

def mid (w : Orbit) : Prob 4 where
  p i := w.s i ^ 2 / mass w.s
  pos i := div_nonneg (sq_nonneg _) (by linarith [lower (reduce w)])
  total := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ (show mass w.s ≠ 0 by linarith [lower (reduce w)])
def one (w : Orbit) (a t : Prob 2) := ent a.p + ent (mid w).p + ent t.p
lemma cap (w : Orbit) (a t : Prob 2) : one w a t ≤ 3*Real.log 2+21/160 := by
  have hl := lower (reduce w)
  have h : ∀ i : Fin 4, 2 ≤ i → (mid w).p i ≤ 1/100 := by
    intro i hi
    apply (div_le_iff₀ (show 0 < mass w.s by linarith)).mpr
    have h' : w.s i ^ 2 ≤ w.s 2 ^ 2 := w.ord hi
    linarith [small (reduce w)]
  unfold one
  linarith [bit a,bit t,middle (mid w) (h 2 le_rfl) (h 3 (by decide))]
end Sep
