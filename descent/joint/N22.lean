import Kernel
open Joint
theorem h : 1 < 2 := by decide
def ruleB (r : Fin 2) (s : Fin 2) (u : Fin 4) : Fin 4 := if r = 0 then (if s = 0 then (if u = 0 then 0 else if u = 1 then 3 else if u = 2 then 3 else 2) else (if u = 0 then 1 else if u = 1 then 2 else if u = 2 then 1 else 1)) else (if s = 0 then (if u = 0 then 0 else if u = 1 then 3 else if u = 2 then 3 else 1) else (if u = 0 then 2 else if u = 1 then 1 else if u = 2 then 0 else 3))
def viewB (u : Fin 4) : Fin 4 := if u = 0 then 0 else if u = 1 then 1 else if u = 2 then 3 else 2

def σ (i : Nat) : Fin 2 := [0, 0, 0, 0, 0][i]?.getD 0
def w (j : Nat) := viewB (build h 0 ruleB σ 0 j)
theorem hit : Overlap w 5 2 := by
  have eq : ∀ j : Fin 3, w (5+j.val) = w (5+j.val+2) := by decide +kernel
  intro j hj
  exact eq ⟨j,by omega⟩
theorem failure : ¬ (∀ τ : Nat → Fin 2, ∀ l x y, 0 < y →
    ¬ Overlap (fun j => viewB (build h 0 ruleB τ l j)) x y) := by
  intro all
  exact all σ 0 5 2 (by decide) hit
#print axioms failure
