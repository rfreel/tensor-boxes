module
public import SpectrumSq
public import Orbit
@[expose] public section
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
