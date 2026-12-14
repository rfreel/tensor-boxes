import E56
open Joint
def ruleB (_r : Unit) (s : Fin 3) (u : Fin 3) : Fin 3 := (if s = 0 then (if u = 0 then 0 else if u = 1 then 1 else 2) else if s = 1 then (if u = 0 then 1 else if u = 1 then 2 else 0) else (if u = 0 then 2 else if u = 1 then 0 else 1))
def viewB (u : Fin 3) : Nat := if u = 0 then 0 else if u = 1 then 1 else 2

def stream (j : Nat) := viewB (build base 0 ruleB (fun _ => ()) 0 j)
theorem checked (n p : Nat) (hp : 0<p) : ¬ Overlap stream n p := by
  have rt : ruleB=(fun (_ : Unit) (i : Fin 3) => D i.val) := by
    funext r i x
    cases r
    exact (show ∀ (i : Fin 3) (x : A), ruleB () i x=D i.val x by decide +kernel) i x
  have vt : viewB=view := by
    funext x
    exact (show ∀ x, viewB x=view x by decide +kernel) x
  unfold stream
  rw [rt,vt]
  exact observed n p hp
#print axioms checked
