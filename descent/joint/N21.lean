import Kernel
open Joint
theorem h : 1 < 3 := by decide
def ruleB (r : Fin 2) (s : Fin 3) (u : Fin 5) : Fin 5 := if r = 0 then (if s = 0 then (if u = 0 then 0 else if u = 1 then 2 else if u = 2 then 3 else if u = 3 then 2 else 3) else if s = 1 then (if u = 0 then 2 else if u = 1 then 2 else if u = 2 then 2 else if u = 3 then 4 else 2) else (if u = 0 then 1 else if u = 1 then 3 else if u = 2 then 3 else if u = 3 then 0 else 2)) else (if s = 0 then (if u = 0 then 0 else if u = 1 then 2 else if u = 2 then 2 else if u = 3 then 0 else 3) else if s = 1 then (if u = 0 then 2 else if u = 1 then 4 else if u = 2 then 0 else if u = 3 then 4 else 1) else (if u = 0 then 0 else if u = 1 then 3 else if u = 2 then 1 else if u = 3 then 0 else 4))
def viewB (u : Fin 5) : Fin 5 := if u = 0 then 0 else if u = 1 then 1 else if u = 2 then 2 else if u = 3 then 3 else 4

def σ (i : Nat) : Fin 2 := [0, 0, 0, 0, 0][i]?.getD 0
def w (j : Nat) := viewB (build h 0 ruleB σ 0 j)
theorem hit : Overlap w 106 3 := by
  have eq : ∀ j : Fin 4, w (106+j.val) = w (106+j.val+3) := by decide +kernel
  intro j hj
  exact eq ⟨j,by omega⟩
theorem failure : ¬ (∀ τ : Nat → Fin 2, ∀ l x y, 0 < y →
    ¬ Overlap (fun j => viewB (build h 0 ruleB τ l j)) x y) := by
  intro all
  exact all σ 0 106 3 (by decide) hit
#print axioms failure
