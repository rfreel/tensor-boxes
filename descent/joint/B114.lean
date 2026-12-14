import F114
open Joint
def ruleB (r : Fin 2) (s : Fin 3) (u : Fin 6) : Fin 6 := if r = 0 then (if s = 0 then (if u = 0 then 0 else if u = 1 then 1 else if u = 2 then 2 else if u = 3 then 3 else if u = 4 then 4 else 5) else if s = 1 then (if u = 0 then 3 else if u = 1 then 2 else if u = 2 then 5 else if u = 3 then 4 else if u = 4 then 0 else 1) else (if u = 0 then 4 else if u = 1 then 5 else if u = 2 then 1 else if u = 3 then 0 else if u = 4 then 3 else 2)) else (if s = 0 then (if u = 0 then 0 else if u = 1 then 5 else if u = 2 then 2 else if u = 3 then 4 else if u = 4 then 3 else 1) else if s = 1 then (if u = 0 then 4 else if u = 1 then 2 else if u = 2 then 1 else if u = 3 then 3 else if u = 4 then 0 else 5) else (if u = 0 then 3 else if u = 1 then 1 else if u = 2 then 5 else if u = 3 then 0 else if u = 4 then 4 else 2))
def viewB (u : Fin 6) : Fin 6 := if u = 0 then 0 else if u = 1 then 0 else if u = 2 then 1 else if u = 3 then 1 else if u = 4 then 2 else 2
theorem attached (σ : Nat → Fin 2) (l n p : Nat) (hp : 0<p) :
    ¬ Overlap (fun j => viewB (build h 0 ruleB σ l j)) n p := by
  have rt : ruleB=raw := by funext r s u; exact (show ∀ r s u, ruleB r s u=raw r s u by decide +kernel) r s u
  have vt : viewB=obs := by funext u; exact (show ∀ u, viewB u=obs u by decide +kernel) u
  rw [rt,vt]
  exact globalSafety σ l n p hp
theorem factors : ∀ x y, proj x=proj y → obs x=obs y := by decide +kernel
#print axioms attached
