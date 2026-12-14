from pathlib import Path
s=Path('BB.base').read_text()
for k in (1,2):
 w=list(range(-k,k+1))
 def at(i):return f'(x.2 ({i})).toNat'
 def shift(d):
  return '['+','.join('b' if i+d not in w else 'bit v' if i+d==0 else f'(z.2[{i+d+k}]?.getD 0)' for i in w)+']'
 s+=f"""
def obs{k} (x : State) : Window := (x.1,[{','.join(map(at,w))}])
def next{k} (z : Window) (v : Nat × Bool × Nat) (b : Nat) : Window :=
  (v.2.2, if v.2.1 then {shift(1)} else {shift(-1)})
def legal{k} (m : Machine) (r : List Window) (z : Window) : Bool :=
  match lookup m z.1 (z.2[{k}]?.getD 0) with
  | none => false
  | some v => decide (next{k} z v 0 ∈ r) && decide (next{k} z v 1 ∈ r)
theorem sound{k} (m : Machine) (r : List Window)
    (h : obs{k} (0, fun _ => false) ∈ r ∧ r.all (legal{k} m r) = true)
    (n : Nat) : (run m n).isSome = true := by
  suffices ∃ x, run m n = some x ∧ obs{k} x ∈ r by
    obtain ⟨x,e,_⟩ := this
    simp [e]
  induction n with
  | zero => exact ⟨_,rfl,h.1⟩
  | succ n ih =>
    obtain ⟨x,e,g⟩ := ih
    have a := List.all_eq_true.mp h.2 _ g
    unfold legal{k} at a
    rw [show ((obs{k} x).2[{k}]?.getD 0) = (x.2 0).toNat by rfl] at a
    change (match lookup m x.1 (x.2 0).toNat with
      | none => false
      | some v => decide (next{k} (obs{k} x) v 0 ∈ r) && decide (next{k} (obs{k} x) v 1 ∈ r)) = true at a
    cases j : lookup m x.1 (x.2 0).toNat with
    | none => rw [j] at a; contradiction
    | some v =>
      refine ⟨writeMove x.2 v, by simp [run,e,step,j], ?_⟩
      rw [j] at a
      have u : next{k} (obs{k} x) v 0 ∈ r ∧ next{k} (obs{k} x) v 1 ∈ r := by simpa using a
      rcases v with ⟨bit',dir,q⟩
      cases dir
      · have t : obs{k} (writeMove x.2 (bit',false,q)) = next{k} (obs{k} x) (bit',false,q) (x.2 (-{k+1})).toNat := by rfl
        rw [t]; cases x.2 (-{k+1})
        · exact u.1
        · exact u.2
      · have t : obs{k} (writeMove x.2 (bit',true,q)) = next{k} (obs{k} x) (bit',true,q) (x.2 {k+1}).toNat := by rfl
        rw [t]; cases x.2 {k+1}
        · exact u.1
        · exact u.2
"""
Path('Windows.lean').write_text(s+Path('wins').read_text())
