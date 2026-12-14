import Kernel
open Joint
set_option maxHeartbeats 12000000
set_option maxRecDepth 32000
theorem h : 1 < 3 := by decide
def raw (i0 : Fin 2) (i1 : Fin 3) (i2 : Fin 12) : Fin 12 := [[[0,6,3,9,4,10,6,0,9,3,10,4],[9,3,10,4,6,0,3,9,4,10,0,6],[4,10,0,6,3,9,10,4,6,0,9,3]],[[0,11,2,10,3,7,6,5,8,4,9,1],[10,2,7,3,6,5,4,8,1,9,0,11],[3,7,5,6,4,8,9,1,11,0,10,2]]][i0.val]![i1.val]![i2.val]!
def obs (i0 : Fin 12) : Fin 12 := [0,0,1,1,2,2,0,0,1,1,2,2][i0.val]!
def proj (i0 : Fin 12) : Fin 6 := [0,1,2,3,4,5,0,1,2,3,4,5][i0.val]!
def trans (i0 : Fin 2) (i1 : Fin 3) (i2 : Fin 6) : Fin 6 := [[[0,0,3,3,4,4],[3,3,4,4,0,0],[4,4,0,0,3,3]],[[0,5,2,4,3,1],[4,2,1,3,0,5],[3,1,5,0,4,2]]][i0.val]![i1.val]![i2.val]!
def color (i0 : Fin 2) (i1 : Fin 6) : Fin 3 := [[0,0,1,1,2,2],[0,1,2,1,2,0]][i0.val]![i1.val]!
def down (i0 : Fin 2) (i1 : Fin 2) (i2 : Fin 3) : Fin 2 := [[[0,0,0],[1,1,1]],[[0,0,0],[0,0,0]]][i0.val]![i1.val]![i2.val]!
def edge (i0 : Fin 2) (i1 : Fin 2) (i2 : Fin 3) (i3 : Fin 3) (i4 : Fin 3) : Bool := [[[[[false,true,false],[false,false,true],[true,false,false]],[[false,true,false],[false,false,true],[true,false,false]],[[true,true,true],[true,true,true],[true,true,true]]],[[[false,false,true],[true,false,false],[false,true,false]],[[false,false,true],[true,false,false],[false,true,false]],[[true,true,true],[true,true,true],[true,true,true]]]],[[[[false,true,false],[false,false,true],[true,false,false]],[[false,true,false],[false,false,true],[true,false,false]],[[true,true,true],[true,true,true],[true,true,true]]],[[[false,false,true],[true,false,false],[false,true,false]],[[false,false,true],[true,false,false],[false,true,false]],[[true,true,true],[true,true,true],[true,true,true]]]]][i0.val]![i1.val]![i2.val]![i3.val]![i4.val]!
def lab (i0 : Fin 2) (i1 : Fin 2) (i2 : Fin 3) (i3 : Fin 3) (i4 : Fin 3) : Nat := [[[[[0,0,0],[0,0,0],[0,0,0]],[[0,1,2],[2,0,1],[1,2,0]],[[0,1,2],[2,0,1],[1,2,0]]],[[[0,0,0],[0,0,0],[0,0,0]],[[0,1,2],[1,2,0],[2,0,1]],[[0,1,2],[1,2,0],[2,0,1]]]],[[[[0,0,0],[0,0,0],[0,0,0]],[[0,1,2],[2,0,1],[1,2,0]],[[0,1,2],[2,0,1],[1,2,0]]],[[[0,0,0],[0,0,0],[0,0,0]],[[0,1,2],[1,2,0],[2,0,1]],[[0,1,2],[1,2,0],[2,0,1]]]]][i0.val]![i1.val]![i2.val]![i3.val]![i4.val]!
theorem globalSafety (σ : Nat → Fin 2) (l n p : Nat) (hp : 0<p) :
    ¬ Overlap (fun j => obs (build h 0 raw σ l j)) n p :=
  certify h trans color down edge lab
    (by unfold Desc; decide +kernel)
    (by unfold Edges; decide +kernel)
    (by unfold Block; decide +kernel)
    raw 0 (by decide +kernel) proj (by decide +kernel) obs 0 (by decide +kernel) σ l n p hp
#print axioms globalSafety
