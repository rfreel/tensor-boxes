module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
@[expose] public section
section
-- Spec
namespace Path
abbrev Filter := List (List Int)
def bits : List (Int × Nat × Nat × Nat × Nat) :=
 [(11,0,0,0,0),(11,1,1,1,1),(9,0,0,1,1),(9,1,1,0,0),(2,0,1,0,1),(2,1,0,1,0)]
def entry (a b c d : List Int) : Int :=
  (bits.map fun (x,i,j,k,l) =>
    (bits.map fun (y,r,s,t,u) =>
      x*y*a[2*i+r]! * b[2*j+s]! * c[2*k+t]! * d[2*l+u]!).sum).sum

def output (a b c d : Filter) : List Int :=
  a.flatMap fun i => b.flatMap fun j => c.flatMap fun k => d.map fun l => entry i j k l

def dot (x y : List Int) : Int := (List.zipWith (· * ·) x y).sum
def purity (m : Filter) : Int :=
  (m.map fun x => (m.map fun y => let z := dot x y; z*z).sum).sum
def cut (w : List Int) (rows cols : Nat) : Filter :=
  (List.range rows).map fun i => (w.drop (i*cols)).take cols
def transpose (w : Filter) : Filter := (List.range 4).map fun j => w.map fun row => row[j]!

def certificate (a b c d : Filter) : Prop :=
  let w := output a b c d
  let n := dot w w
  let p := purity (cut w 4 64)
  let q := purity (cut w 16 16)
  let r := purity (transpose (cut w 64 4))
  n > 0 ∧ 88*p*q*r < n^6
end Path
def Path.fA : Path.Filter := [[33187549, 172869169, -177078940, 47646607], [-20292109, -535087875, 535761784, -63872293], [-29402197, 387848115, -364522206, 12246029], [-56406442, 176854285, -190319390, -50387261]]
def Path.fB : Path.Filter := [[-538275730, -284818275, -242686233, 516466828], [-23558890, -12919302, -10994652, 23703608], [-350640373, -185713578, -158177017, 337630535], [48554393, 25553953, 21759013, -46497145]]
def Path.fC : Path.Filter := [[-153696725, 294408665, 291742520, 139683484], [-164563120, 297443581, 325459124, 148621013], [36202375, -66747110, -70803360, -32756650], [-242026437, 446009311, 473502418, 218980790]]
def Path.fD : Path.Filter := [[202879130, 28683792, -34269463, 211244017], [-198516511, -48834145, 36062242, -217566896], [483351281, -53847029, 64294536, 504712360], [393737610, 615982, 11513009, 413800553]]
end
section
-- Imports
end
section
-- Mat
end
section
-- DataSq
namespace Sep
abbrev Table (r c : Nat) := Fin r → Fin c → Int
def isum {n : Nat} (f : Fin n → Int) := (List.ofFn f).sum
def gram {r c} (m : Table r c) : Table r r := fun i j => isum fun k => m i k * m j k
def tr {r c} (m : Table r c) := isum fun i => gram m i i
def tr2 {r c} (m : Table r c) := isum fun i => isum fun j => gram m i j * gram m j i
def W := Path.output Path.fA Path.fB Path.fC Path.fD
def A : Table 4 64 := fun i j => W[64*i.val+j.val]!
def B : Table 16 16 := fun i j => W[16*i.val+j.val]!
def T : Table 4 64 := fun i j => W[4*j.val+i.val]!
def valid : Prop := 0 < tr A ∧ 0 < tr B ∧ 0 < tr T ∧
  0 < tr2 A ∧ 0 < tr2 B ∧ 0 < tr2 T ∧
  88 * tr2 A * tr2 B * tr2 T < tr A ^ 2 * tr B ^ 2 * tr T ^ 2
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem numbers : valid := by
  unfold valid
  decide +kernel
end Sep
end
section
-- Pencil
noncomputable section
namespace Sep
abbrev V := Fin 4 → ℂ
def en (x : V) := ∑ i, Complex.normSq (x i)
def scale (s : Fin 4 → ℝ) : V →ₗ[ℂ] V where
  toFun x i := (s i : ℂ) * x i
  map_add' x y := by ext i; simp [mul_add]
  map_smul' c x := by ext i; simp [mul_left_comm]
lemma positive {x : V} (hx : x ≠ 0) : 0 < en x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _) ⟨i,Finset.mem_univ _,Complex.normSq_pos.mpr hi⟩
lemma diag (s : Fin 4 → ℝ) (x : V) : en (scale s x) = ∑ i, s i ^ 2 * Complex.normSq (x i) := by
  unfold en
  apply Finset.sum_congr rfl
  intro i _
  change Complex.normSq ((s i : ℂ) * x i) = _
  rw [Complex.normSq_mul, Complex.normSq_ofReal, sq]
def mass (s : Fin 4 → ℝ) := ∑ i, s i ^ 2
lemma upper (s : Fin 4 → ℝ) (x : V) : en (scale s x) ≤ mass s * en x := by
  rw [diag]
  unfold en
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f:=fun j => s j ^ 2) (fun j _ => sq_nonneg _) hi) (Complex.normSq_nonneg _)
lemma grow (s : Fin 4 → ℝ) (hs : ∀ i : Fin 4, i ≠ 3 → 1 < s i ^ 2)
    (x : V) (hn : x ≠ 0) (hz : x 3 = 0) : en x < en (scale s x) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have ne : i ≠ 3 := fun h => hi (h.symm ▸ hz : x i = 0)
  rw [diag]
  apply Finset.sum_lt_sum
  · intro j _
    by_cases h : j = 3
    · simp [h,hz]
    exact le_mul_of_one_le_left (Complex.normSq_nonneg _) (hs j h).le
  exact ⟨i, Finset.mem_univ _,lt_mul_of_one_lt_left (Complex.normSq_pos.mpr hi) (hs i ne)⟩
def lam (i : Fin 4) : ℝ := if i = 0 then 100 else 1
structure Pencil (s : Fin 4 → ℝ) where
  B : V ≃ₗ[ℂ] V
  C : V ≃ₗ[ℂ] V
  K : V →ₗ[ℂ] V
  iso : ∀ x, en (K x) = en x
  same : ∀ z, en (B z) = en (C z)
  eqn : ∀ z, scale s (K (scale s (B z))) = C (scale lam z)
  ord : Antitone (fun i => s i ^ 2)
lemma lower {s} (w : Pencil s) : 100 ≤ mass s := by
  let z : V := fun i => if i = 0 then 1 else 0
  have hn : z ≠ 0 := fun h => by simpa [z] using congrFun h 0
  have hp := positive (show w.B z ≠ 0 from (map_ne_zero_iff w.B w.B.injective).mpr hn)
  have l : scale lam z = (100 : ℂ) • z := by
    funext i
    change (lam i : ℂ)*z i = (100:ℂ)*z i
    by_cases e : i = 0 <;> simp [lam,z,e]
  have e : en ((100:ℂ) • w.C z) = 10000 * en (w.C z) := by
    unfold en
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul]
    norm_num
  have a := upper s (w.K (scale s (w.B z)))
  rw [w.eqn, l, map_smul, e, ← w.same, w.iso] at a
  have nn : 0 ≤ mass s := Finset.sum_nonneg fun i _ => sq_nonneg _
  have b := a.trans (mul_le_mul_of_nonneg_left (upper s (w.B z)) nn)
  rw [← mul_assoc] at b
  have c := le_of_mul_le_mul_right b hp
  nlinarith
lemma small {s} (w : Pencil s) : s 2 ^ 2 ≤ 1 := by
  by_contra! h
  have hs : ∀ i : Fin 4, i ≠ 3 → 1 < s i ^ 2 := fun i hi => h.trans_le (w.ord (show i ≤ 2 by omega))
  let f : V →ₗ[ℂ] ℂ × ℂ × ℂ :=
    (LinearMap.proj 0).prod (((LinearMap.proj 3).comp w.B.toLinearMap).prod
      ((LinearMap.proj 3).comp (w.K.comp ((scale s).comp w.B.toLinearMap))))
  have ni : ¬ Function.Injective f := by
    intro he
    have a := LinearMap.finrank_le_finrank_of_injective (f:=f) he
    simp [V,Module.finrank_prod] at a
  obtain ⟨z,hz,hn⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr (mt LinearMap.ker_eq_bot.mp ni))
  change z ∈ LinearMap.ker f at hz
  have ef := LinearMap.mem_ker.mp hz
  have e0 : z 0 = 0 := congrArg Prod.fst ef
  have e1 : w.B z 3 = 0 := congrArg (fun y => y.2.1) ef
  have e2 : w.K (scale s (w.B z)) 3 = 0 := congrArg (fun y => y.2.2) ef
  have el : scale lam z = z := by
    funext i
    change (lam i : ℂ)*z i = z i
    by_cases e : i = 0 <;> simp [lam,e,e0]
  have bn : w.B z ≠ 0 := (map_ne_zero_iff w.B w.B.injective).mpr (by simpa using hn)
  have a := grow s hs (w.B z) bn e1
  have b : w.K (scale s (w.B z)) ≠ 0 := by
    intro hh
    have l := w.iso (scale s (w.B z))
    rw [hh] at l
    have zz : en 0 = 0 := by simp [en]
    linarith [positive bn]
  have c := grow s hs _ b e2
  rw [w.eqn,el,w.iso,← w.same] at c
  exact (lt_asymm a c)
end Sep
end
end
section
-- Entropy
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
end
end
section
-- Orbit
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
end
end
section
-- Local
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
end
end
section
-- Frame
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
end
end
section
-- SpectrumSq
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
end
end
section
-- Separation
noncomputable section
namespace Sep
open Real
def two := entropy A + entropy B + entropy T
lemma productBound {x y z a b c : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (e : 88*a*b*c < x^2*y^2*z^2) :
    log 88 < -log (a/x^2) + -log (b/y^2) + -log (c/z^2) := by
  have hh := log_lt_log (by positivity) e
  rw [log_mul (by positivity) hc.ne',log_mul (by positivity) hb.ne',log_mul (by norm_num) ha.ne',
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at hh
  rw [log_div ha.ne' (by positivity), log_div hb.ne' (by positivity), log_div hc.ne' (by positivity)]
  linarith
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
theorem witnessEntropy : log 88 < two := by
  obtain ⟨a,b,c,d,e,f,g⟩ := numbers
  have q : log 88 < -log (pur A) + -log (pur B) + -log (pur T) := by
    unfold pur
    apply productBound
    · exact_mod_cast a
    · exact_mod_cast b
    · exact_mod_cast c
    · exact_mod_cast d
    · exact_mod_cast e
    · exact_mod_cast f
    · exact_mod_cast g
  exact q.trans_le (add_le_add (add_le_add (est A a d) (est B b e)) (est T c f))
theorem strictSquare : ∃ bound : ℝ, (∀ (w : Orbit) (a t : Prob 2),
    exp (one w a t / 3) ≤ bound) ∧ bound^2 < exp (two/3) := by
  refine ⟨exp ((3*log 2+21/160)/3), ?_, ?_⟩
  · intro w a t
    exact exp_le_exp.mpr (by linarith [cap w a t])
  rw [sq, ← exp_add,exp_lt_exp]
  linarith [gap,witnessEntropy]
#print axioms strictSquare
end Sep
end
end
section
-- Final
noncomputable section
namespace Sep
open Real
theorem pathStrict :
    ∃ bnd : ℝ, (∀ (a b c d : SL) (z : Decomp a b c d) (x y : Prob 2),
      exp ((ent x.p + ent (fun i => z.s i ^ 2 / mass z.s) + ent y.p)/3) ≤ bnd) ∧
    bnd ^ 2 < exp ((entropy A + entropy B + entropy T)/3) := by
  obtain ⟨r,h,e⟩ := strictSquare
  exact ⟨r,fun _ _ _ _ z => h (orbit z),e⟩
#print axioms pathStrict
end Sep
end
end
