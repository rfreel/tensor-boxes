module
public import Frame
public import Separation
@[expose] public section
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
