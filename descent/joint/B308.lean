import F308
open Joint
def ruleB (r : Fin 2) (s : Fin 3) (u : Fin 10) : Fin 10 := if r = 0 then (if s = 0 then (if u = 0 then 0 else if u = 1 then 9 else if u = 2 then 4 else if u = 3 then 6 else if u = 4 then 1 else if u = 5 then 5 else if u = 6 then 4 else if u = 7 then 9 else if u = 8 then 1 else 6) else if s = 1 then (if u = 0 then 6 else if u = 1 then 0 else if u = 2 then 5 else if u = 3 then 4 else if u = 4 then 9 else if u = 5 then 1 else if u = 6 then 5 else if u = 7 then 0 else if u = 8 then 9 else 4) else (if u = 0 then 4 else if u = 1 then 6 else if u = 2 then 1 else if u = 3 then 5 else if u = 4 then 0 else if u = 5 then 9 else if u = 6 then 1 else if u = 7 then 6 else if u = 8 then 0 else 5)) else (if s = 0 then (if u = 0 then 0 else if u = 1 then 7 else if u = 2 then 3 else if u = 3 then 7 else if u = 4 then 3 else if u = 5 then 5 else if u = 6 then 2 else if u = 7 then 8 else if u = 8 then 2 else 8) else if s = 1 then (if u = 0 then 7 else if u = 1 then 3 else if u = 2 then 5 else if u = 3 then 3 else if u = 4 then 5 else if u = 5 then 2 else if u = 6 then 8 else if u = 7 then 0 else if u = 8 then 8 else 0) else (if u = 0 then 3 else if u = 1 then 5 else if u = 2 then 2 else if u = 3 then 5 else if u = 4 then 2 else if u = 5 then 8 else if u = 6 then 0 else if u = 7 then 7 else if u = 8 then 0 else 7))
def viewB (u : Fin 10) : Fin 10 := if u = 0 then 0 else if u = 1 then 1 else if u = 2 then 1 else if u = 3 then 2 else if u = 4 then 2 else if u = 5 then 0 else if u = 6 then 1 else if u = 7 then 1 else if u = 8 then 2 else 2
theorem attached (σ : Nat → Fin 2) (l n p : Nat) (hp : 0<p) :
    ¬ Overlap (fun j => viewB (build h 0 ruleB σ l j)) n p := by
  have rt : ruleB=raw := by funext r s u; exact (show ∀ r s u, ruleB r s u=raw r s u by decide +kernel) r s u
  have vt : viewB=obs := by funext u; exact (show ∀ u, viewB u=obs u by decide +kernel) u
  rw [rt,vt]
  exact globalSafety σ l n p hp
theorem factors : ∀ x y, proj x=proj y → obs x=obs y := by decide +kernel
#print axioms attached
