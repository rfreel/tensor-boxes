import Kernel
open Joint
set_option maxHeartbeats 12000000
set_option maxRecDepth 32000
theorem h : 1 < 4 := by decide
def raw (i0 : Fin 2) (i1 : Fin 4) (i2 : Fin 8) : Fin 8 := [[[0,7,2,3,5,1,2,1],[4,3,5,1,0,6,5,2],[2,4,3,6,4,7,0,5],[7,6,1,5,6,0,4,0]],[[0,6,5,3,2,1,5,4],[4,5,0,4,7,2,0,2],[6,3,4,2,0,7,4,7],[5,1,2,5,1,3,6,0]]][i0.val]![i1.val]![i2.val]!
def obs (i0 : Fin 8) : Fin 8 := [0,1,2,0,1,3,2,3][i0.val]!
def proj (i0 : Fin 8) : Fin 4 := [0,1,2,0,1,3,2,3][i0.val]!
def trans (i0 : Fin 2) (i1 : Fin 4) (i2 : Fin 4) : Fin 4 := [[[0,3,2,1],[1,0,3,2],[2,1,0,3],[3,2,1,0]],[[0,2,3,1],[1,3,0,2],[2,0,1,3],[3,1,2,0]]][i0.val]![i1.val]![i2.val]!
def color (i0 : Fin 1) (i1 : Fin 4) : Fin 4 := [[0,1,2,3]][i0.val]![i1.val]!
def down (i0 : Fin 1) (i1 : Fin 2) (i2 : Fin 4) : Fin 1 := [[[0,0,0,0],[0,0,0,0]]][i0.val]![i1.val]![i2.val]!
def edge (i0 : Fin 1) (i1 : Fin 2) (i2 : Fin 4) (i3 : Fin 4) (i4 : Fin 4) : Bool := [[[[[false,true,false,false],[false,false,true,false],[false,false,false,true],[true,false,false,false]],[[false,true,false,false],[false,false,true,false],[false,false,false,true],[true,false,false,false]],[[false,true,false,false],[false,false,true,false],[false,false,false,true],[true,false,false,false]],[[true,true,true,true],[true,true,true,true],[true,true,true,true],[true,true,true,true]]],[[[false,true,false,false],[false,false,true,false],[false,false,false,true],[true,false,false,false]],[[false,true,false,false],[false,false,true,false],[false,false,false,true],[true,false,false,false]],[[false,true,false,false],[false,false,true,false],[false,false,false,true],[true,false,false,false]],[[true,true,true,true],[true,true,true,true],[true,true,true,true],[true,true,true,true]]]]][i0.val]![i1.val]![i2.val]![i3.val]![i4.val]!
def lab (i0 : Fin 1) (i1 : Fin 2) (i2 : Fin 4) (i3 : Fin 4) (i4 : Fin 4) : Nat := [[[[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]],[[0,1,2,3],[3,0,1,2],[2,3,0,1],[1,2,3,0]],[[0,1,2,3],[3,0,1,2],[2,3,0,1],[1,2,3,0]],[[0,1,2,3],[3,0,1,2],[2,3,0,1],[1,2,3,0]]],[[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]],[[0,1,2,3],[3,0,1,2],[2,3,0,1],[1,2,3,0]],[[0,1,2,3],[3,0,1,2],[2,3,0,1],[1,2,3,0]],[[0,1,2,3],[3,0,1,2],[2,3,0,1],[1,2,3,0]]]]][i0.val]![i1.val]![i2.val]![i3.val]![i4.val]!
theorem globalSafety (σ : Nat → Fin 2) (l n p : Nat) (hp : 0<p) :
    ¬ Overlap (fun j => obs (build h 0 raw σ l j)) n p :=
  certify h trans color down edge lab
    (by unfold Desc; decide +kernel)
    (by unfold Edges; decide +kernel)
    (by unfold Block; decide +kernel)
    raw 0 (by decide +kernel) proj (by decide +kernel) obs 0 (by decide +kernel) σ l n p hp
#print axioms globalSafety
