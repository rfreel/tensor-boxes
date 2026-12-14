import Solution
open Z

-- Executable checks on one leaf and on two linked leaves.
def bits : List bit.S := [(false,false),(false,true),(true,false),(true,true)]
def two := join feedback bit bit
local instance : DecidableEq bit.S := inferInstanceAs (DecidableEq (Bool × Bool))
local instance : DecidableEq two.S := inferInstanceAs (DecidableEq ((Bool × Bool) × (Bool × Bool)))
def pairs : List two.S := bits.flatMap fun x => bits.map fun y => (x,y)
def parity2 (x : two.S) := (x.1.1 ^^ x.2.1, x.1.2 ^^ x.2.2)
def kept := discover two pairs [false,true]
#eval (initial bit bits).length
#eval (discover bit bits [false,true]).length
#eval pairs.length
#eval (initial two pairs).length
#eval kept.length
#eval pairs.all fun x => pairs.all fun y =>
  decide ((x,y) ∈ kept) == decide (parity2 x = parity2 y)
