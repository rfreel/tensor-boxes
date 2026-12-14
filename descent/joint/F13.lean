import Kernel
open Joint
set_option maxHeartbeats 12000000
set_option maxRecDepth 32000
theorem h : 1 < 2 := by decide
def raw (i0 : Fin 2) (i1 : Fin 2) (i2 : Fin 12) : Fin 12 := [[[0,2,3,9,4,1,11,8,10,11,6,7],[9,0,1,3,6,11,8,4,1,8,10,11]],[[0,10,6,2,0,7,11,10,9,5,2,1],[9,1,3,0,9,5,2,7,3,2,4,5]]][i0.val]![i1.val]![i2.val]!
def obs (i0 : Fin 12) : Fin 12 := [0,3,5,2,0,4,1,3,5,1,2,4][i0.val]!
def proj (i0 : Fin 12) : Fin 6 := [0,1,2,3,0,4,5,1,2,5,3,4][i0.val]!
def trans (i0 : Fin 2) (i1 : Fin 2) (i2 : Fin 6) : Fin 6 := [[[0,2,3,5,1,4],[5,0,1,3,4,2]],[[0,3,5,2,1,4],[5,1,3,0,4,2]]][i0.val]![i1.val]![i2.val]!
def color (i0 : Fin 1) (i1 : Fin 6) : Fin 6 := [[0,1,2,3,4,5]][i0.val]![i1.val]!
def down (i0 : Fin 1) (i1 : Fin 2) (i2 : Fin 2) : Fin 1 := [[[0,0],[0,0]]][i0.val]![i1.val]![i2.val]!
def edge (i0 : Fin 1) (i1 : Fin 2) (i2 : Fin 2) (i3 : Fin 6) (i4 : Fin 6) : Bool := [[[[[false,false,false,false,false,true],[false,false,false,false,true,false],[true,false,false,false,false,false],[false,true,false,false,false,false],[false,false,true,false,false,false],[false,false,false,true,false,false]],[[true,true,true,true,true,true],[true,true,true,true,true,true],[true,true,true,true,true,true],[true,true,true,true,true,true],[true,true,true,true,true,true],[true,true,true,true,true,true]]],[[[false,false,false,false,false,true],[false,false,false,false,true,false],[true,false,false,false,false,false],[false,true,false,false,false,false],[false,false,true,false,false,false],[false,false,false,true,false,false]],[[true,true,true,true,true,true],[true,true,true,true,true,true],[true,true,true,true,true,true],[true,true,true,true,true,true],[true,true,true,true,true,true],[true,true,true,true,true,true]]]]][i0.val]![i1.val]![i2.val]![i3.val]![i4.val]!
def lab (i0 : Fin 1) (i1 : Fin 2) (i2 : Fin 2) (i3 : Fin 2) (i4 : Fin 6) : Nat := [[[[[0,0,0,0,0,0],[0,0,0,0,0,0]],[[0,1,1,0,0,1],[1,0,0,1,1,0]]],[[[0,0,0,0,0,0],[0,0,0,0,0,0]],[[0,1,1,0,0,1],[1,0,0,1,1,0]]]]][i0.val]![i1.val]![i2.val]![i3.val]![i4.val]!
theorem globalSafety (σ : Nat → Fin 2) (l n p : Nat) (hp : 0<p) :
    ¬ Overlap (fun j => obs (build h 0 raw σ l j)) n p :=
  certify h trans color down edge lab
    (by unfold Desc; decide +kernel)
    (by unfold Edges; decide +kernel)
    (by unfold Block; decide +kernel)
    raw 0 (by decide +kernel) proj (by decide +kernel) obs 0 (by decide +kernel) σ l n p hp
#print axioms globalSafety
