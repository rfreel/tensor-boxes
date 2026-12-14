import Model
open D
def low (a : Nat) := a - (a &&& (a-1))
def third : Sys Nat := ⟨2,[0],fun x _ => x + 4*low x - 1⟩
def fourth : Sys (Nat × Nat) := ⟨(2,1),[0],fun (x,y) _ =>
  (if x%3=0 then x/3+y+1 else (x-2)/3+y-1, 2*y)⟩
def anti : Sys (Nat × Int) := ⟨(8,0),[0],fun (x,y) _ =>
  (3*x/2,if x%2=0 then y+2 else y-1)⟩
def safe3 (x : Nat) := !(x>0 && (x &&& (x-1)) == 0 && x%3 == 1)
def cycleSys : Sys Nat := ⟨0,[0],fun x _ => (x+1)%7⟩
#eval test cycleSys (fun x => decide (x < 7)) 64
#eval test cycleSys (fun x => decide (x < 6)) 64
#eval test third safe3 128
#eval test fourth (fun z => z.1%3 != 1) 128
#eval test anti (fun z => decide (z.2 ≥ 0)) 128
