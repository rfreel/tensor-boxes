import Kernel
open Joint
set_option maxHeartbeats 12000000
set_option maxRecDepth 32000
theorem h : 1 < 3 := by decide
def raw (i0 : Fin 2) (i1 : Fin 3) (i2 : Fin 10) : Fin 10 := [[[0,6,1,9,4,5,1,6,4,9],[6,4,9,0,5,1,9,4,5,0],[4,5,0,6,1,9,0,5,1,6]],[[0,7,3,7,3,5,2,8,2,8],[8,0,7,0,7,3,5,2,5,2],[2,8,0,8,0,7,3,5,3,5]]][i0.val]![i1.val]![i2.val]!
def obs (i0 : Fin 10) : Fin 10 := [0,1,1,2,2,0,1,1,2,2][i0.val]!
def proj (i0 : Fin 10) : Fin 5 := [0,1,2,3,4,0,1,2,3,4][i0.val]!
def trans (i0 : Fin 2) (i1 : Fin 3) (i2 : Fin 5) : Fin 5 := [[[0,1,1,4,4],[1,4,4,0,0],[4,0,0,1,1]],[[0,2,3,2,3],[3,0,2,0,2],[2,3,0,3,0]]][i0.val]![i1.val]![i2.val]!
def color (i0 : Fin 2) (i1 : Fin 5) : Fin 3 := [[0,1,1,2,2],[0,1,2,1,2]][i0.val]![i1.val]!
def down (i0 : Fin 2) (i1 : Fin 2) (i2 : Fin 3) : Fin 2 := [[[0,0,0],[1,1,1]],[[0,0,0],[1,1,1]]][i0.val]![i1.val]![i2.val]!
def edge (i0 : Fin 2) (i1 : Fin 2) (i2 : Fin 3) (i3 : Fin 3) (i4 : Fin 3) : Bool := [[[[[false,true,false],[false,false,true],[true,false,false]],[[false,true,false],[false,false,true],[true,false,false]],[[true,true,true],[true,true,true],[true,true,true]]],[[[false,false,true],[true,false,false],[false,true,false]],[[false,false,true],[true,false,false],[false,true,false]],[[true,true,true],[true,true,true],[true,true,true]]]],[[[[false,true,false],[false,false,true],[true,false,false]],[[false,true,false],[false,false,true],[true,false,false]],[[true,true,true],[true,true,true],[true,true,true]]],[[[false,true,false],[false,false,true],[true,false,false]],[[false,true,false],[false,false,true],[true,false,false]],[[true,true,true],[true,true,true],[true,true,true]]]]][i0.val]![i1.val]![i2.val]![i3.val]![i4.val]!
def lab (i0 : Fin 2) (i1 : Fin 2) (i2 : Fin 3) (i3 : Fin 3) (i4 : Fin 3) : Nat := [[[[[0,0,0],[0,0,0],[0,0,0]],[[0,1,2],[2,0,1],[1,2,0]],[[0,1,2],[2,0,1],[1,2,0]]],[[[0,0,0],[0,0,0],[0,0,0]],[[0,1,2],[1,2,0],[2,0,1]],[[0,1,2],[1,2,0],[2,0,1]]]],[[[[0,0,0],[0,0,0],[0,0,0]],[[0,1,2],[2,0,1],[1,2,0]],[[0,1,2],[2,0,1],[1,2,0]]],[[[0,0,0],[0,0,0],[0,0,0]],[[0,1,2],[2,0,1],[1,2,0]],[[0,1,2],[2,0,1],[1,2,0]]]]][i0.val]![i1.val]![i2.val]![i3.val]![i4.val]!
theorem globalSafety (σ : Nat → Fin 2) (l n p : Nat) (hp : 0<p) :
    ¬ Overlap (fun j => obs (build h 0 raw σ l j)) n p :=
  certify h trans color down edge lab
    (by unfold Desc; decide +kernel)
    (by unfold Edges; decide +kernel)
    (by unfold Block; decide +kernel)
    raw 0 (by decide +kernel) proj (by decide +kernel) obs 0 (by decide +kernel) σ l n p hp
#print axioms globalSafety
