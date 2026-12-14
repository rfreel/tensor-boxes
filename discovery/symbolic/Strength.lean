import Answers
open Box

namespace T3
theorem oneStep (k : Int) (x : St) :
    inv k x ↔ goal k x ∧ goal k (box.step k x true 0 0) := by
  simp only [inv,goal,box,↓reduceIte]
  constructor <;> intro h <;> grind

theorem necessary (p : Int → St → Prop) (h : Closed box p)
    (enough : ∀ k x, p k x → goal k x) (k : Int) (x : St) (hx : p k x) : inv k x :=
  (oneStep k x).mpr ⟨enough k x hx,enough k _ (h.step k x true 0 0 hx)⟩

theorem insufficient : ¬ Closed box goal := by
  intro h
  have a : goal 0 (-2, 0, 0, 0) := by simp only [goal] <;> grind
  have b := h.step 0 (-2, 0, 0, 0) true 0 0 a
  have c : ¬ goal 0 (box.step 0 (-2, 0, 0, 0) true 0 0) := by simp only [goal,box,↓reduceIte] <;> grind
  exact c b
end T3
#print axioms T3.oneStep
#print axioms T3.necessary
#print axioms T3.insufficient
