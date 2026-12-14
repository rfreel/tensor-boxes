module
public import Orbit
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
@[expose] public section
noncomputable section
namespace Sep
def vec (a b c d : ℂ) : V := fun i => if i=0 then a else if i=1 then b else if i=2 then c else d
structure SL where
  a : ℂ
  b : ℂ
  c : ℂ
  d : ℂ
  det : a*d-b*c=1

def lmap (a : SL) : V →ₗ[ℂ] V where
  toFun x := vec (a.a*x 0+a.b*x 2) (a.a*x 1+a.b*x 3) (a.c*x 0+a.d*x 2) (a.c*x 1+a.d*x 3)
  map_add' x y := by funext i; fin_cases i <;> norm_num [vec] <;> ring
  map_smul' c x := by funext i; fin_cases i <;> norm_num [vec] <;> ring
def flipV : V ≃ₗ[ℂ] V where
  toFun x := vec (x 0) (x 2) (x 1) (x 3)
  invFun x := vec (x 0) (x 2) (x 1) (x 3)
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv x := by funext i; fin_cases i <;> rfl
  map_add' x y := by funext i; fin_cases i <;> rfl
  map_smul' c x := by funext i; fin_cases i <;> rfl
def form (x y : V) := x 0*y 3 - x 1*y 2 - x 2*y 1 + x 3*y 0
lemma invariant (a : SL) (x y : V) : form (lmap a x) (lmap a y) = form x y := by
  calc
    _ = (a.a*a.d-a.b*a.c) * form x y := by norm_num [form,lmap,vec]; ring
    _ = _ := by rw [a.det,one_mul]
lemma rigid (x y : V) (e : ∀ z, form x z = form y z) : x = y := by
  have a := e (vec 0 0 0 1)
  have b := e (vec 0 0 1 0)
  have c := e (vec 0 1 0 0)
  have d := e (vec 1 0 0 0)
  norm_num [form,vec] at a b c d
  funext i
  fin_cases i <;> assumption
def localPair (a b : SL) : V ≃ₗ[ℂ] V :=
  let f := (lmap a).comp (flipV.toLinearMap.comp ((lmap b).comp flipV.toLinearMap))
  LinearEquiv.ofBijective f (((show Function.Injective f → Function.Bijective f from fun hi => ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩)) (by
    intro x y h
    apply rigid
    intro z
    have e (u : V) : form (f u) (f z) = form u z := by
      have sw (p q : V) : form (flipV p) (flipV q) = form p q := by norm_num [form,flipV,vec]; ring
      simp only [f,LinearMap.comp_apply,LinearEquiv.coe_coe,invariant,sw]
    rw [← e x,h,e]))
lemma keep (a b : SL) (x y : V) : form (localPair a b x) (localPair a b y) = form x y := by
  have sw (p q : V) : form (flipV p) (flipV q) = form p q := by norm_num [form,flipV,vec]; ring
  change form (lmap a (flipV (lmap b (flipV x)))) (lmap a (flipV (lmap b (flipV y)))) = _
  rw [invariant,sw,invariant,sw]

def W0 : V ≃ₗ[ℂ] V where
  toFun x := vec (x 0+x 3) (x 1) (x 2) (x 0-x 3)
  invFun x := vec ((x 0+x 3)/2) (x 1) (x 2) ((x 0-x 3)/2)
  left_inv x := by funext i; fin_cases i <;> norm_num [vec]
  right_inv x := by funext i; fin_cases i <;> norm_num [vec] <;> ring
  map_add' x y := by funext i; fin_cases i <;> norm_num [vec] <;> ring
  map_smul' c x := by funext i; fin_cases i <;> norm_num [vec] <;> ring

def G (x : V) := vec ((11*x 0+9*x 3)/2) (x 1) (x 2) ((9*x 0+11*x 3)/2)
lemma basis (x : V) : W0 (scale g (W0.symm x)) = G x := by
  funext i
  fin_cases i <;> norm_num [W0,G,scale,g,vec] <;> ring
lemma selfdual (x y : V) : form (G x) y = form x (G y) := by
  norm_num [G,form,vec]
  ring
end Sep
