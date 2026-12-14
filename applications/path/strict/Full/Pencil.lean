module
public import Imports
@[expose] public section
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
