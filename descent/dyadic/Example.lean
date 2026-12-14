import Dyad
abbrev S := Fin 4
def d : Rule S := ⟨fun i => ([0,2,3,1])[i.val]!, fun i => ([1,3,2,0])[i.val]!⟩
def col : S → Bool := fun i => ([false,true,false,true])[i.val]!
theorem certified (n p : Nat) (hp : p>0) : ¬ Overlap (word d 0) n p :=
  allPeriods (generated d 0 (by decide +kernel)) (by unfold Cancels; decide +kernel)
    (by unfold Cancels; decide +kernel) col (by decide +kernel) n p hp
#print axioms certified
