import Kernel
open Joint
theorem h : 1 < 4 := by decide
def ruleB (r : Fin 1) (s : Fin 4) (u : Fin 3) : Fin 3 := (if s = 0 then (if u = 0 then 0 else if u = 1 then 1 else 2) else if s = 1 then (if u = 0 then 1 else if u = 1 then 2 else 0) else if s = 2 then (if u = 0 then 2 else if u = 1 then 0 else 1) else (if u = 0 then 0 else if u = 1 then 1 else 2))
def viewB (u : Fin 3) : Fin 3 := if u = 0 then 0 else if u = 1 then 1 else 2

def σ (i : Nat) : Fin 1 := [0, 0, 0, 0, 0][i]?.getD 0
def w (j : Nat) := viewB (build h 0 ruleB σ 0 j)
theorem hit : Overlap w 0 3 := by
  have eq : ∀ j : Fin 4, w (0+j.val) = w (0+j.val+3) := by decide +kernel
  intro j hj
  exact eq ⟨j,by omega⟩
theorem failure : ¬ (∀ τ : Nat → Fin 1, ∀ l x y, 0 < y →
    ¬ Overlap (fun j => viewB (build h 0 ruleB τ l j)) x y) := by
  intro all
  exact all σ 0 0 3 (by decide) hit
#print axioms failure
