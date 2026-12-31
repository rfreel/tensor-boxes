import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.RankNullity

set_option autoImplicit false
noncomputable section
namespace Cyclic
open Polynomial AdjoinRoot Module
abbrev F := ZMod 2
abbrev P := Polynomial F

def common (m : P) : List P → P
  | [] => m
  | s :: ss => EuclideanDomain.gcd s (common m ss)

def probes (m : P) (ss : List P) : Set (AdjoinRoot m) :=
  {v | ∃ s ∈ ss, ∃ t : ℕ, v = mk m (X ^ t * s)}

def rows (m : P) (ss : List P) := Submodule.span F (probes m ss)

theorem divides (m : P) (ss : List P) :
    common m ss ∣ m ∧ ∀ s ∈ ss, common m ss ∣ s := by
  induction ss with
  | nil => simp [common]
  | cons s ss ih =>
    rw [common]
    have hr := EuclideanDomain.gcd_dvd_right s (common m ss)
    refine ⟨hr.trans ih.1, fun a ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl | h
    · exact EuclideanDomain.gcd_dvd_left _ _
    · exact hr.trans (ih.2 a h)

lemma multiples (m : P) (ss : List P) (s : P) (hs : s ∈ ss) (q : P) :
    mk m (q * s) ∈ rows m ss := by
  induction q using Polynomial.induction_on' with
  | add a b ha hb =>
    rw [add_mul, map_add]
    exact (rows m ss).add_mem ha hb
  | monomial t a =>
    rw [← C_mul_X_pow_eq_monomial, mul_assoc, map_mul, mk_C, ← AdjoinRoot.algebraMap_eq,
        ← Algebra.smul_def]
    exact (rows m ss).smul_mem a (Submodule.subset_span ⟨s, hs, t, rfl⟩)

lemma bezout (m : P) (ss : List P) (q : P) :
    mk m (q * common m ss) ∈ rows m ss := by
  induction ss generalizing q with
  | nil => simp [common]
  | cons s ss ih =>
    have sub : rows m ss ≤ rows m (s :: ss) := by
      apply Submodule.span_mono
      rintro _ ⟨a, ha, t, rfl⟩
      exact ⟨a, List.mem_cons_of_mem _ ha, t, rfl⟩
    rw [common, EuclideanDomain.gcd_eq_gcd_ab, mul_add, map_add,
        mul_comm s, mul_comm (common m ss), ← mul_assoc, ← mul_assoc]
    exact (rows m _).add_mem (multiples m _ s (by simp) _) (sub (ih _))

def project (m : P) (ss : List P) : AdjoinRoot m →ₗ[F] AdjoinRoot (common m ss) :=
  (Ideal.Quotient.factorₐ F (Ideal.span_singleton_le_span_singleton.mpr
    (divides m ss).1)).toLinearMap

lemma project_mk (m : P) (ss : List P) (a : P) :
    project m ss (mk m a) = mk (common m ss) a := rfl

theorem span_kernel (m : P) (ss : List P) :
    rows m ss = LinearMap.ker (project m ss) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨s, hs, t, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, project_mk, mk_eq_zero]
    exact dvd_mul_of_dvd_right ((divides m ss).2 s hs) _
  · intro z hz
    obtain ⟨a, rfl⟩ := mk_surjective z
    rw [LinearMap.mem_ker, project_mk, mk_eq_zero] at hz
    obtain ⟨q, rfl⟩ := hz
    rw [mul_comm]
    exact bezout m ss q

theorem dimension (m : P) (hm : m ≠ 0) (ss : List P) :
    finrank F (rows m ss) = m.natDegree - (common m ss).natDegree := by
  let _ := Module.Finite.of_basis (AdjoinRoot.powerBasis hm).basis
  have onto : Function.Surjective (project m ss) := by
    intro z
    obtain ⟨a, rfl⟩ := mk_surjective z
    exact ⟨mk m a, project_mk m ss a⟩
  have h := (project m ss).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto, finrank_top] at h
  have dim (a : P) : finrank F (AdjoinRoot a) = a.natDegree :=
    finrank_quotient_span_eq_natDegree
  rw [dim, dim, ← span_kernel] at h
  exact Nat.eq_sub_of_add_eq (by rw [add_comm]; exact h)

def modulus (n : ℕ) : P := X ^ n - C 1

theorem cyclic_rank (n : ℕ) (hn : 0 < n) (ss : List P) :
    finrank F (rows (modulus n) ss) = n - (common (modulus n) ss).natDegree := by
  rw [dimension (modulus n) (X_pow_sub_C_ne_zero hn (1 : F))]
  simp only [modulus, natDegree_X_pow_sub_C]

theorem single_rank (n : ℕ) (hn : 0 < n) (s : P) :
    finrank F (rows (modulus n) [s]) =
      n - (EuclideanDomain.gcd s (modulus n)).natDegree :=
  cyclic_rank n hn [s]

-- States are linear functionals on the space of masks.
theorem recovery (m : P) (ss : List P) (a : P) :
    (∀ u v : Dual F (AdjoinRoot m), (∀ p ∈ probes m ss, u p = v p) →
      u (mk m a) = v (mk m a)) ↔ common m ss ∣ a := by
  have criterion : mk m a ∈ rows m ss ↔ common m ss ∣ a := by
    rw [span_kernel, LinearMap.mem_ker, project_mk, mk_eq_zero]
  rw [← criterion]
  constructor
  · intro h
    by_contra hn
    obtain ⟨f, hf, sub⟩ := Submodule.exists_le_ker_of_notMem (p := rows m ss) hn
    exact hf (h f 0 (fun _ hp => LinearMap.mem_ker.mp (sub (Submodule.subset_span hp))))
  · intro ha u v h
    have sub : rows m ss ≤ LinearMap.ker (u - v) := by
      apply Submodule.span_le.mpr
      intro p hp
      exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (h p hp))
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp (sub ha))

#print axioms cyclic_rank
#print axioms single_rank
#print axioms recovery

abbrev Label (m : P) (ss : List P) := Dual F (rows m ss)

def encode (m : P) (ss : List P) : Dual F (AdjoinRoot m) →ₗ[F] Label m ss :=
  (rows m ss).dualRestrict

theorem onto (m : P) (ss : List P) : Function.Surjective (encode m ss) :=
  Subspace.dualRestrict_surjective

theorem same_code (m : P) (ss : List P) (u v : Dual F (AdjoinRoot m)) :
    encode m ss u = encode m ss v ↔ ∀ p ∈ probes m ss, u p = v p := by
  constructor
  · intro e p hp
    exact DFunLike.congr_fun e (⟨p, Submodule.subset_span hp⟩ : rows m ss)
  · intro h
    have sub : rows m ss ≤ LinearMap.ker (u - v) := by
      apply Submodule.span_le.mpr
      intro p hp
      exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (h p hp))
    apply LinearMap.ext
    intro p
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp (sub p.property))

theorem minimal (m : P) (ss : List P) {C : Type} (q : Dual F (AdjoinRoot m) → C)
    (exactCode : ∀ u v, q u = q v → ∀ p ∈ probes m ss, u p = v p) :
    ∃ f : Label m ss → C, Function.Injective f := by
  let r := Function.surjInv (onto m ss)
  have hr : Function.RightInverse r (encode m ss) := Function.surjInv_eq (onto m ss)
  refine ⟨q ∘ r, fun a b h => ?_⟩
  have e := (same_code m ss (r a) (r b)).mpr (exactCode _ _ h)
  exact (hr a).symm.trans (e.trans (hr b))

theorem width (n : ℕ) (hn : 0 < n) (ss : List P) :
    finrank F (Label (modulus n) ss) = n - (common (modulus n) ss).natDegree := by
  have hm : modulus n ≠ 0 := X_pow_sub_C_ne_zero hn (1 : F)
  let _ := Module.Finite.of_basis (AdjoinRoot.powerBasis hm).basis
  exact Subspace.dual_finrank_eq.trans (cyclic_rank n hn ss)

#print axioms onto
#print axioms same_code
#print axioms minimal
#print axioms width
end Cyclic
