import Engine
open D
def demo : Sys Nat := ⟨0,[0,1],fun x a => if a=1 then (x+1)%4 else x⟩
def low : Nat → Bool := fun x => x < 3
-- A too-short search must abstain. An unseen bad state must refute.
example : test demo low 2 = none := by decide +kernel
example : test demo low 3 = some false := by decide +kernel
example : test demo (fun _ => true) 4 = some true := by decide +kernel
example : cert demo [] = false := by decide +kernel
example : cert demo [0,1,2] = false := by decide +kernel
example : equivalent demo low 0 1 1 = none := by decide +kernel
example : equivalent demo low 0 1 4 = some false := by decide +kernel
example : equivalent demo low 0 0 4 = some true := by decide +kernel
example : equivalent demo (fun x => x%2==0) 0 2 4 = some true := by decide +kernel
example : (infer demo 4 [low, fun x => x<4]).length = 1 := by decide +kernel
