import Kernel
open Joint
theorem h : 1 < 2 := by decide
def ruleB (r : Fin 1) (s : Fin 2) (u : Fin 4) : Fin 4 := (if s = 0 then (if u = 0 then 0 else if u = 1 then 2 else if u = 2 then 1 else 3) else (if u = 0 then 0 else if u = 1 then 1 else if u = 2 then 0 else 1))
def viewB (u : Fin 4) : Fin 4 := if u = 0 then 0 else if u = 1 then 1 else if u = 2 then 2 else 3

def σ (i : Nat) : Fin 1 := [0, 0, 0, 0, 0][i]?.getD 0
def w (j : Nat) := viewB (build h 0 ruleB σ 0 j)
theorem hit : Overlap w 0 1 := by
  have eq : ∀ j : Fin 2, w (0+j.val) = w (0+j.val+1) := by decide +kernel
  intro j hj
  exact eq ⟨j,by omega⟩
theorem failure : ¬ (∀ τ : Nat → Fin 1, ∀ l x y, 0 < y →
    ¬ Overlap (fun j => viewB (build h 0 ruleB τ l j)) x y) := by
  intro all
  exact all σ 0 0 1 (by decide) hit
#print axioms failure
