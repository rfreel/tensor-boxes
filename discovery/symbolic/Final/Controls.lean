import Answers
open Box

namespace T0
def damaged : Law St := {box with fuse := fun k _ _ => outside k}
theorem rejectMerge : ¬ Closed damaged inv := by
  intro h
  have a := h.base 0 0 0 0
  exact proper 0 (consequence _ _ (h.fuse _ _ _ a a))
theorem rejectWrong : ¬ Holds box (fun k x => ¬goal k x) := by
  intro h
  exact h 0 (.leaf 0 0 0) (claim _ _)
end T0

namespace T1
def damaged : Law St := {box with fuse := fun k _ _ => outside k}
theorem rejectMerge : ¬ Closed damaged inv := by
  intro h
  have a := h.base 0 0 0 0
  exact proper 0 (consequence _ _ (h.fuse _ _ _ a a))
theorem rejectWrong : ¬ Holds box (fun k x => ¬goal k x) := by
  intro h
  exact h 0 (.leaf 0 0 0) (claim _ _)
end T1

namespace T2
def damaged : Law St := {box with fuse := fun k _ _ => outside k}
theorem rejectMerge : ¬ Closed damaged inv := by
  intro h
  have a := h.base 0 0 0 0
  exact proper 0 (consequence _ _ (h.fuse _ _ _ a a))
theorem rejectWrong : ¬ Holds box (fun k x => ¬goal k x) := by
  intro h
  exact h 0 (.leaf 0 0 0) (claim _ _)
end T2

namespace T3
def damaged : Law St := {box with fuse := fun k _ _ => outside k}
theorem rejectMerge : ¬ Closed damaged inv := by
  intro h
  have a := h.base 0 0 0 0
  exact proper 0 (consequence _ _ (h.fuse _ _ _ a a))
theorem rejectWrong : ¬ Holds box (fun k x => ¬goal k x) := by
  intro h
  exact h 0 (.leaf 0 0 0) (claim _ _)
end T3

namespace T4
def damaged : Law St := {box with fuse := fun k _ _ => outside k}
theorem rejectMerge : ¬ Closed damaged inv := by
  intro h
  have a := h.base 0 0 0 0
  exact proper 0 (consequence _ _ (h.fuse _ _ _ a a))
theorem rejectWrong : ¬ Holds box (fun k x => ¬goal k x) := by
  intro h
  exact h 0 (.leaf 0 0 0) (claim _ _)
end T4
