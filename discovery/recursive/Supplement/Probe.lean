import Engine
namespace D
def showLine {α : Type} [Repr α] (tag : String) (x : α) : IO Unit :=
  IO.println (tag ++ "|" ++ (reprStr x).replace "\n" " ")
def probe {S : Type} [Repr S] [DecidableEq S] (g : Sys S) (fuel : Nat)
    (ps atoms : List (S → Bool)) : IO Unit := do
  let r := solve g fuel
  unless cert g r do throw (IO.userError "UNKNOWN: insufficient budget")
  showLine "set" r
  showLine "cap" fuel
  showLine "edges" (r.map (fun x => g.acts.map (g.step x)))
  showLine "labels" (r.map (fun x => ps.map (fun p => p x)))
  showLine "facts" ((List.range atoms.length).filter fun i => r.all (atoms[i]?.getD (fun _ => false)))
  for p in ps do
    if r.all p then showLine "yes" true
    else
      let w := paths g p [g.start] [(g.start,[])] (r.length+1)
      if p (follow g w) then throw (IO.userError "missing witness")
      showLine "no" w
end D
