import Masks
set_option autoImplicit false
open BehaviorRank BehaviorRank.Affine

-- Test transport only. Input is flattened by correspondence.py.
-- Each field has an explicit width. Never reduce out-of-range indices modulo n.
namespace Driver

open BehaviorRank.Affine.Masks

def readRows (n k : Nat) (rows : Array Nat) (start : Nat) :
    Option (Fin k → Row n) :=
  if h : ∀ i : Fin k, rows[start + i.val]! < 2^n then
    some (fun i => ⟨rows[start + i.val]!, h i⟩)
  else none

def readSystem (n a o : Nat) (v : Array Nat) (start : Nat) : Option (Raw n a o) := do
  let out ← readRows (n+1) o v start
  let act ← readRows (n+1) (a*n) v (start + o)
  return ⟨out, fun i j => act ⟨i.val*n + j.val, by
    have h := Nat.mul_le_mul_right n i.isLt
    rw [Nat.succ_mul] at h
    omega⟩⟩

def readFin (n x : Nat) : Option (Fin n) :=
  if h : x < n then some ⟨x,h⟩ else none

def checkLine (v : Array Nat) : Option (Bool × Bool) := do
  guard (4 ≤ v.size)
  let n := v[0]!
  let k := v[1]!
  let a := v[2]!
  let o := v[3]!
  let t := 4 + o + a*n
  let r := t + o + a*k
  guard (r + 2*k ≤ v.size)
  let s ← readSystem n a o v 4
  let target ← readSystem k a o v t
  let rows ← readRows n k v r
  let lifts ← readRows n k v (r+k)
  let mut pos := r+2*k
  let mut ps : Array (Probe a o) := #[]
  for _ in [:k] do
    guard (pos + 2 ≤ v.size)
    let b ← readFin o v[pos]!
    let len := v[pos+1]!
    pos := pos+2
    guard (pos + len ≤ v.size)
    let word ← (v.extract pos (pos+len)).toList.mapM (readFin a)
    ps := ps.push (word,b)
    pos := pos+len
  guard (pos = v.size)
  if h : ps.size = k then
    let w : Witness n k a o := ⟨target, rows, fun j => ps[j.val]'(h.symm ▸ j.isLt), lifts⟩
    return (Masks.verify s w, checks s.system w.cert)
  else failure
end Driver

def main (args : List String) : IO Unit := do
  let some path := args.head? | throw (IO.userError "input file expected")
  for line in (← IO.FS.lines path) do
    let some ns := (line.splitOn " ").mapM String.toNat? | throw (IO.userError "invalid number")
    match Driver.checkLine ns.toArray with
    | none => IO.println "invalid"
    | some (a,b) =>
      if a != b then throw (IO.userError "packed/scalar disagreement")
      IO.println (if a then "1" else "0")
