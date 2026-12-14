import Kernel
open Joint
theorem h : 1 < 4 := by decide
def ruleB (r : Fin 2) (s : Fin 4) (u : Fin 5) : Fin 5 := if r = 0 then (if s = 0 then (if u = 0 then 0 else if u = 1 then 3 else if u = 2 then 1 else if u = 3 then 0 else 2) else if s = 1 then (if u = 0 then 4 else if u = 1 then 0 else if u = 2 then 1 else if u = 3 then 0 else 1) else if s = 2 then (if u = 0 then 3 else if u = 1 then 4 else if u = 2 then 2 else if u = 3 then 0 else 1) else (if u = 0 then 4 else if u = 1 then 1 else if u = 2 then 3 else if u = 3 then 0 else 0)) else (if s = 0 then (if u = 0 then 0 else if u = 1 then 4 else if u = 2 then 1 else if u = 3 then 2 else 4) else if s = 1 then (if u = 0 then 4 else if u = 1 then 4 else if u = 2 then 4 else if u = 3 then 4 else 1) else if s = 2 then (if u = 0 then 1 else if u = 1 then 2 else if u = 2 then 0 else if u = 3 then 2 else 3) else (if u = 0 then 0 else if u = 1 then 3 else if u = 2 then 4 else if u = 3 then 4 else 3))
def viewB (u : Fin 5) : Fin 5 := if u = 0 then 0 else if u = 1 then 3 else if u = 2 then 4 else if u = 3 then 2 else 1

def σ (i : Nat) : Fin 2 := [0, 0, 0, 0, 0][i]?.getD 0
def w (j : Nat) := viewB (build h 0 ruleB σ 0 j)
theorem hit : Overlap w 7 1 := by
  have eq : ∀ j : Fin 2, w (7+j.val) = w (7+j.val+1) := by decide +kernel
  intro j hj
  exact eq ⟨j,by omega⟩
theorem failure : ¬ (∀ τ : Nat → Fin 2, ∀ l x y, 0 < y →
    ¬ Overlap (fun j => viewB (build h 0 ruleB τ l j)) x y) := by
  intro all
  exact all σ 0 7 1 (by decide) hit
#print axioms failure
