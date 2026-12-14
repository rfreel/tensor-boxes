module
public import Core
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
@[expose] public section
theorem valuation (x : Nat) (hx : x ≠ 0) : Level x (padicValNat 2 x) := by
  obtain ⟨z,hz⟩ := pow_multiplicity_dvd 2 x
  have odd : z%2=1 := by
    by_contra h
    apply pow_succ_multiplicity_not_dvd (p:=2) hx
    refine ⟨z/2,?_⟩
    rw [pow_succ,mul_assoc,show 2*(z/2)=z by omega]
    exact hz
  exact ⟨z/2,by rw [show 2*(z/2)+1=z by omega]; simpa only [Nat.padicValNat_def] using hz⟩
