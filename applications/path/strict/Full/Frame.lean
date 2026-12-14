module
public import Local
@[expose] public section
noncomputable section
namespace Sep
def bil (x y : V) := ∑ i, x i * y i
structure Frame where
  u : V ≃ₗ[ℂ] V
  dual : V ≃ₗ[ℂ] V
  iso : ∀ x, en (u x) = en x
  diso : ∀ x, en (dual x) = en x
  paired : ∀ x y, form (dual x) (u y) = bil x y
structure Decomp (a b c d : SL) where
  l : Frame
  r : Frame
  s : Fin 4 → ℝ
  ord : Antitone (fun i => s i ^ 2)
  svd : ∀ x, localPair a b (G (localPair c d (r.u x))) = l.u (scale s x)
lemma move (a b : SL) (x y : V) :
    form ((localPair a b).symm x) y = form x (localPair a b y) := by
  rw [← keep a b ((localPair a b).symm x) y,LinearEquiv.apply_symm_apply]
lemma turn (s : Fin 4 → ℝ) (x y : V) : bil x (scale s y) = bil (scale s x) y := by
  unfold bil
  apply Finset.sum_congr rfl
  intro i _
  change x i * ((s i : ℂ) * y i) = (s i : ℂ) * x i * y i
  ring
def orbit {a b c d} (u : Decomp a b c d) : Orbit where
  P := W0.trans (localPair a b)
  Q := (localPair c d).trans W0.symm
  U := u.l.u
  V₁ := u.r.u
  U' := u.l.dual
  V' := u.r.dual
  u := u.l.iso
  v := u.r.iso
  u' := u.l.diso
  v' := u.r.diso
  s := u.s
  ord := u.ord
  left := by
    intro x
    simp only [LinearEquiv.trans_apply,basis,u.svd]
  right := by
    intro x
    change (localPair c d).symm (W0 (scale g (W0.symm ((localPair a b).symm (u.l.dual x))))) = _
    rw [basis]
    apply rigid
    intro z
    obtain ⟨y,rfl⟩ := u.r.u.surjective z
    rw [move,selfdual,move,u.svd,u.l.paired,u.r.paired,turn]
end Sep
