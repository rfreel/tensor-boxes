import Kernel
open Joint
theorem h : 1 < 3 := by decide
def ruleB (r : Fin 1) (s : Fin 3) (u : Fin 2) : Fin 2 := (if s = 0 then (if u = 0 then 0 else 1) else if s = 1 then (if u = 0 then 1 else 0) else (if u = 0 then 0 else 1))
def viewB (u : Fin 2) : Fin 2 := if u = 0 then 0 else 1

def σ (i : Nat) : Fin 1 := [0, 0, 0, 0, 0][i]?.getD 0
def w (j : Nat) := viewB (build h 0 ruleB σ 0 j)
theorem hit : Overlap w 0 2 := by
  have eq : ∀ j : Fin 3, w (0+j.val) = w (0+j.val+2) := by decide +kernel
  intro j hj
  exact eq ⟨j,by omega⟩
theorem failure : ¬ (∀ τ : Nat → Fin 1, ∀ l x y, 0 < y →
    ¬ Overlap (fun j => viewB (build h 0 ruleB τ l j)) x y) := by
  intro all
  exact all σ 0 0 2 (by decide) hit
#print axioms failure
