import E19
open Joint
def ruleB (_r : Unit) (s : Fin 4) (u : Fin 8) : Fin 8 := (if s = 0 then (if u = 0 then 0 else if u = 1 then 1 else if u = 2 then 1 else if u = 3 then 7 else if u = 4 then 0 else if u = 5 then 6 else if u = 6 then 6 else 7) else if s = 1 then (if u = 0 then 1 else if u = 1 then 0 else if u = 2 then 0 else if u = 3 then 6 else if u = 4 then 1 else if u = 5 then 7 else if u = 6 then 7 else 6) else if s = 2 then (if u = 0 then 2 else if u = 1 then 4 else if u = 2 then 4 else if u = 3 then 5 else if u = 4 then 2 else if u = 5 then 3 else if u = 6 then 3 else 5) else (if u = 0 then 3 else if u = 1 then 5 else if u = 2 then 6 else if u = 3 then 0 else if u = 4 then 7 else if u = 5 then 1 else if u = 6 then 2 else 4))
def viewB (u : Fin 8) : Nat := if u = 0 then 0 else if u = 1 then 1 else if u = 2 then 2 else if u = 3 then 1 else if u = 4 then 3 else if u = 5 then 0 else if u = 6 then 3 else 2

def stream (j : Nat) := viewB (build base 0 ruleB (fun _ => ()) 0 j)
theorem checked  : Overlap stream 30 1 := by
  have rt : ruleB=(fun (_ : Unit) (i : Fin 4) => D i.val) := by
    funext r i x
    cases r
    exact (show ∀ (i : Fin 4) (x : A), ruleB () i x=D i.val x by decide +kernel) i x
  have vt : viewB=view := by
    funext x
    exact (show ∀ x, viewB x=view x by decide +kernel) x
  unfold stream
  rw [rt,vt]
  exact refutation
#print axioms checked
