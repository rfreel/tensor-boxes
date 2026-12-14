import Spec
namespace Z
structure Mat where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

def mat (x : Bool) : Mat :=
  if x then ⟨0,1,1,0⟩ else ⟨1,0,0,1⟩

def times (l r : Mat) : Mat :=
  ⟨r.a*l.a + r.b*l.c, r.a*l.b + r.b*l.d,
   r.c*l.a + r.d*l.c, r.c*l.b + r.d*l.d⟩

def digit (b : Bool) : Nat := if b then 1 else 0
def index (x : Bool × Bool) := 2 * digit x.1 + digit x.2
def lookupMove (x : Bool × Bool) (a : Bool) :=
  (if a then [1,3,0,2] else [0,2,1,3])[index x]?.getD 99

def table (a : Bool) (l r : Mat) :=
  let k := 4 * digit a + 2 * (l.a % 2) + (r.a % 2)
  [0,3,3,0,2,1,1,2][k]?.getD 99

def matWire : Wire Bool Mat Bool Mat Bool Mat where
  sense := times
  route a l r := (decide (table a l r / 2 = 1), decide (table a l r % 2 = 1))

def matLeaf : Machine Bool Mat where
  S := Bool × Bool
  showAt x := mat x.1
  step x a := (decide (lookupMove x a / 2 = 1), decide (lookupMove x a % 2 = 1))

def matrixTree : Nat → Tree Bool Mat
  | 0 => .leaf matLeaf
  | n+1 => .fork matWire (matrixTree n) (matrixTree n)

def matchState : (n : Nat) → (compile (matrixTree n)).raw.S → (compile (wave n)).raw.S
  | 0, x => x
  | n+1, x => (matchState n x.1, matchState n x.2)
end Z
