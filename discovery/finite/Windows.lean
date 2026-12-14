abbrev Rule := Option (Nat × Bool × Nat)
abbrev Machine := List (Rule × Rule)
abbrev Tape := Int → Bool
abbrev State := Nat × Tape
abbrev Window := Nat × List Nat
def lookup (m : Machine) (q a : Nat) : Rule :=
  let p := m[q]?.getD (none,none)
  if a = 0 then p.1 else p.2
def writeMove (t : Tape) (v : Nat × Bool × Nat) : State :=
  (v.2.2,fun i =>
    let j := if v.2.1 then i+1 else i-1
    if j=0 then decide (v.1≠0) else t j)
def step (m : Machine) (x : State) :=
  (lookup m x.1 (x.2 0).toNat).map (writeMove x.2)
def run (m : Machine) : Nat → Option State
  | 0 => some (0, fun _ => false)
  | n+1 => (run m n).bind (step m)
def bit (v : Nat × Bool × Nat) := (decide (v.1≠0)).toNat
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def obs1 (x : State) : Window := (x.1,[(x.2 (-1)).toNat,(x.2 (0)).toNat,(x.2 (1)).toNat])
def next1 (z : Window) (v : Nat × Bool × Nat) (b : Nat) : Window :=
  (v.2.2, if v.2.1 then [bit v,(z.2[2]?.getD 0),b] else [b,(z.2[0]?.getD 0),bit v])
def legal1 (m : Machine) (r : List Window) (z : Window) : Bool :=
  match lookup m z.1 (z.2[1]?.getD 0) with
  | none => false
  | some v => decide (next1 z v 0 ∈ r) && decide (next1 z v 1 ∈ r)
theorem sound1 (m : Machine) (r : List Window)
    (h : obs1 (0, fun _ => false) ∈ r ∧ r.all (legal1 m r) = true)
    (n : Nat) : (run m n).isSome = true := by
  suffices ∃ x, run m n = some x ∧ obs1 x ∈ r by
    obtain ⟨x,e,_⟩ := this
    simp [e]
  induction n with
  | zero => exact ⟨_,rfl,h.1⟩
  | succ n ih =>
    obtain ⟨x,e,g⟩ := ih
    have a := List.all_eq_true.mp h.2 _ g
    unfold legal1 at a
    rw [show ((obs1 x).2[1]?.getD 0) = (x.2 0).toNat by rfl] at a
    change (match lookup m x.1 (x.2 0).toNat with
      | none => false
      | some v => decide (next1 (obs1 x) v 0 ∈ r) && decide (next1 (obs1 x) v 1 ∈ r)) = true at a
    cases j : lookup m x.1 (x.2 0).toNat with
    | none => rw [j] at a; contradiction
    | some v =>
      refine ⟨writeMove x.2 v, by simp [run,e,step,j], ?_⟩
      rw [j] at a
      have u : next1 (obs1 x) v 0 ∈ r ∧ next1 (obs1 x) v 1 ∈ r := by simpa using a
      rcases v with ⟨bit',dir,q⟩
      cases dir
      · have t : obs1 (writeMove x.2 (bit',false,q)) = next1 (obs1 x) (bit',false,q) (x.2 (-2)).toNat := by rfl
        rw [t]; cases x.2 (-2)
        · exact u.1
        · exact u.2
      · have t : obs1 (writeMove x.2 (bit',true,q)) = next1 (obs1 x) (bit',true,q) (x.2 2).toNat := by rfl
        rw [t]; cases x.2 2
        · exact u.1
        · exact u.2

def obs2 (x : State) : Window := (x.1,[(x.2 (-2)).toNat,(x.2 (-1)).toNat,(x.2 (0)).toNat,(x.2 (1)).toNat,(x.2 (2)).toNat])
def next2 (z : Window) (v : Nat × Bool × Nat) (b : Nat) : Window :=
  (v.2.2, if v.2.1 then [(z.2[1]?.getD 0),bit v,(z.2[3]?.getD 0),(z.2[4]?.getD 0),b] else [b,(z.2[0]?.getD 0),(z.2[1]?.getD 0),bit v,(z.2[3]?.getD 0)])
def legal2 (m : Machine) (r : List Window) (z : Window) : Bool :=
  match lookup m z.1 (z.2[2]?.getD 0) with
  | none => false
  | some v => decide (next2 z v 0 ∈ r) && decide (next2 z v 1 ∈ r)
theorem sound2 (m : Machine) (r : List Window)
    (h : obs2 (0, fun _ => false) ∈ r ∧ r.all (legal2 m r) = true)
    (n : Nat) : (run m n).isSome = true := by
  suffices ∃ x, run m n = some x ∧ obs2 x ∈ r by
    obtain ⟨x,e,_⟩ := this
    simp [e]
  induction n with
  | zero => exact ⟨_,rfl,h.1⟩
  | succ n ih =>
    obtain ⟨x,e,g⟩ := ih
    have a := List.all_eq_true.mp h.2 _ g
    unfold legal2 at a
    rw [show ((obs2 x).2[2]?.getD 0) = (x.2 0).toNat by rfl] at a
    change (match lookup m x.1 (x.2 0).toNat with
      | none => false
      | some v => decide (next2 (obs2 x) v 0 ∈ r) && decide (next2 (obs2 x) v 1 ∈ r)) = true at a
    cases j : lookup m x.1 (x.2 0).toNat with
    | none => rw [j] at a; contradiction
    | some v =>
      refine ⟨writeMove x.2 v, by simp [run,e,step,j], ?_⟩
      rw [j] at a
      have u : next2 (obs2 x) v 0 ∈ r ∧ next2 (obs2 x) v 1 ∈ r := by simpa using a
      rcases v with ⟨bit',dir,q⟩
      cases dir
      · have t : obs2 (writeMove x.2 (bit',false,q)) = next2 (obs2 x) (bit',false,q) (x.2 (-3)).toNat := by rfl
        rw [t]; cases x.2 (-3)
        · exact u.1
        · exact u.2
      · have t : obs2 (writeMove x.2 (bit',true,q)) = next2 (obs2 x) (bit',true,q) (x.2 3).toNat := by rfl
        rw [t]; cases x.2 3
        · exact u.1
        · exact u.2
def M1 : Machine := [(some (1,true,1),some (0,true,2)),(some (1,false,2),some (0,false,3)),(some (1,true,0),some (1,true,2)),(some (1,true,0),some (1,false,4)),(some (0,false,1),some (1,true,4)),(none,some (1,true,0))]
def R1 : List Window := [(0,[0,0,0]),(0,[1,0,0]),(0,[1,0,1]),(0,[1,1,0]),(0,[1,1,1]),(1,[0,0,0]),(1,[0,1,0]),(1,[1,0,0]),(1,[1,0,1]),(1,[1,1,0]),(1,[1,1,1]),(2,[0,0,0]),(2,[0,0,1]),(2,[0,1,0]),(2,[0,1,1]),(2,[1,0,0]),(2,[1,0,1]),(2,[1,1,0]),(2,[1,1,1]),(3,[0,0,0]),(3,[0,1,0]),(3,[1,0,0]),(3,[1,1,0]),(4,[0,0,1]),(4,[0,1,1]),(4,[1,0,0]),(4,[1,0,1]),(4,[1,1,0]),(4,[1,1,1])]
theorem safe1 : ∀ n, (run M1 n).isSome = true := by
  apply sound1 M1 R1
  decide +kernel
#print axioms safe1

def M2 : Machine := [(some (1,true,1),some (0,true,2)),(some (1,false,2),some (1,true,3)),(some (1,true,0),some (1,false,4)),(some (1,false,0),some (0,true,3)),(some (0,false,4),some (1,true,5)),(some (1,false,1),none)]
def R2 : List Window := [(0,[0,0,0,0,0]),(0,[0,0,0,1,0]),(0,[0,0,0,1,1]),(0,[0,1,0,1,0]),(0,[0,1,0,1,1]),(0,[0,1,1,1,0]),(0,[0,1,1,1,1]),(0,[1,0,0,1,0]),(0,[1,0,0,1,1]),(0,[1,1,0,1,0]),(0,[1,1,0,1,1]),(0,[1,1,1,1,0]),(0,[1,1,1,1,1]),(1,[0,0,1,1,0]),(1,[0,0,1,1,1]),(1,[0,1,0,0,0]),(1,[0,1,0,0,1]),(1,[0,1,1,0,0]),(1,[0,1,1,0,1]),(1,[0,1,1,1,0]),(1,[0,1,1,1,1]),(1,[1,0,1,1,0]),(1,[1,0,1,1,1]),(1,[1,1,1,0,0]),(1,[1,1,1,0,1]),(1,[1,1,1,1,0]),(1,[1,1,1,1,1]),(2,[0,0,1,1,0]),(2,[1,0,1,0,0]),(2,[1,0,1,0,1]),(2,[1,0,1,1,0]),(2,[1,0,1,1,1]),(3,[0,0,0,0,0]),(3,[0,0,0,0,1]),(3,[0,0,0,1,0]),(3,[0,0,0,1,1]),(3,[0,0,1,0,0]),(3,[0,0,1,0,1]),(3,[0,0,1,1,0]),(3,[0,0,1,1,1]),(3,[0,1,1,0,0]),(3,[0,1,1,0,1]),(3,[0,1,1,1,0]),(3,[0,1,1,1,1]),(3,[1,0,0,0,0]),(3,[1,0,0,0,1]),(3,[1,0,0,1,0]),(3,[1,0,0,1,1]),(3,[1,0,1,0,0]),(3,[1,0,1,0,1]),(3,[1,0,1,1,0]),(3,[1,0,1,1,1]),(3,[1,1,0,0,0]),(3,[1,1,0,0,1]),(3,[1,1,0,1,0]),(3,[1,1,0,1,1]),(3,[1,1,1,0,0]),(3,[1,1,1,0,1]),(3,[1,1,1,1,0]),(3,[1,1,1,1,1]),(4,[0,0,0,0,0]),(4,[0,0,0,0,1]),(4,[0,0,0,1,1]),(4,[0,0,1,0,0]),(4,[0,0,1,0,1]),(4,[0,1,0,0,0]),(4,[0,1,0,0,1]),(4,[0,1,0,1,0]),(4,[0,1,0,1,1]),(4,[0,1,1,0,0]),(4,[0,1,1,0,1]),(4,[1,0,0,0,0]),(4,[1,0,0,0,1]),(4,[1,0,0,1,1]),(4,[1,0,1,0,0]),(4,[1,0,1,0,1]),(4,[1,1,0,0,0]),(4,[1,1,0,0,1]),(4,[1,1,0,1,0]),(4,[1,1,0,1,1]),(4,[1,1,1,0,0]),(4,[1,1,1,0,1]),(5,[0,1,0,0,0]),(5,[0,1,0,0,1]),(5,[0,1,0,1,0]),(5,[0,1,0,1,1]),(5,[1,1,0,0,0]),(5,[1,1,0,0,1]),(5,[1,1,0,1,0]),(5,[1,1,0,1,1])]
theorem safe2 : ∀ n, (run M2 n).isSome = true := by
  apply sound2 M2 R2
  decide +kernel
#print axioms safe2
