import Context
open BehaviorRank BehaviorRank.Affine BehaviorRank.Nonlinear

def raw (o t : Nat) : Z.Machine Unit Bool :=
  ⟨Fin 4, fun i => o.testBit i.val,
    fun i _ => ⟨(t / 4^i.val)%4, Nat.mod_lt _ (by decide)⟩⟩

def number {d : Nat} (b : Bits d) :=
  (List.finRange d).foldl (fun acc i => 2*acc+(b i).toNat) 0

def report (m : Z.Machine Unit Bool) [DecidableEq m.S] (xs : List m.S) (base : m.S) :=
  let c := BehaviorRank.Nonlinear.compile m xs [()] base
  let q := encode m xs [()]
  [width m xs [()]] ++ xs.flatMap fun x =>
    let b := q x
    [number b, (c.showAt b).toNat, number (d := width m xs [()]) (c.step b ())]

def main : IO Unit := do
  for o in [:16] do
    for t in [:256] do
      letI : DecidableEq (raw o t).S := inferInstanceAs (DecidableEq (Fin 4))
      IO.println (o :: t :: report (raw o t) (List.finRange 4) (0 : Fin 4))
