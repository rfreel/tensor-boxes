import Kernel
open Joint
set_option maxHeartbeats 12000000
set_option maxRecDepth 32000
theorem h : 1 < 5 := by decide
def raw (i0 : Fin 1) (i1 : Fin 5) (i2 : Fin 5) : Fin 5 := [[[0,1,2,3,4],[1,3,4,2,0],[2,4,3,0,1],[3,0,1,4,2],[4,2,0,1,3]]][i0.val]![i1.val]![i2.val]!
def obs (i0 : Fin 5) : Fin 5 := [0,1,2,3,4][i0.val]!
def proj (i0 : Fin 5) : Fin 5 := [0,1,2,3,4][i0.val]!
def trans (i0 : Fin 1) (i1 : Fin 5) (i2 : Fin 5) : Fin 5 := [[[0,1,2,3,4],[1,3,4,2,0],[2,4,3,0,1],[3,0,1,4,2],[4,2,0,1,3]]][i0.val]![i1.val]![i2.val]!
def color (i0 : Fin 1) (i1 : Fin 5) : Fin 5 := [[0,1,2,3,4]][i0.val]![i1.val]!
def down (i0 : Fin 1) (i1 : Fin 1) (i2 : Fin 5) : Fin 1 := [[[0,0,0,0,0]]][i0.val]![i1.val]![i2.val]!
def edge (i0 : Fin 1) (i1 : Fin 1) (i2 : Fin 5) (i3 : Fin 5) (i4 : Fin 5) : Bool := [[[[[false,true,false,false,false],[false,false,false,true,false],[false,false,false,false,true],[false,false,true,false,false],[true,false,false,false,false]],[[false,true,false,false,false],[false,false,true,false,false],[true,false,false,false,false],[false,false,false,false,true],[false,false,false,true,false]],[[false,false,false,false,true],[false,false,true,false,false],[false,false,false,true,false],[false,true,false,false,false],[true,false,false,false,false]],[[false,false,true,false,false],[true,false,false,false,false],[false,false,false,true,false],[false,false,false,false,true],[false,true,false,false,false]],[[true,true,true,true,true],[true,true,true,true,true],[true,true,true,true,true],[true,true,true,true,true],[true,true,true,true,true]]]]][i0.val]![i1.val]![i2.val]![i3.val]![i4.val]!
def lab (i0 : Fin 1) (i1 : Fin 1) (i2 : Fin 5) (i3 : Fin 5) (i4 : Fin 5) : Nat := [[[[[0,0,0,0,0],[0,0,0,0,0],[0,0,0,0,0],[0,0,0,0,0],[0,0,0,0,0]],[[0,1,2,3,4],[5,0,6,7,8],[9,10,0,11,12],[4,1,2,0,3],[1,3,4,2,0]],[[0,1,2,3,4],[4,5,6,7,8],[9,10,11,12,7],[7,12,10,11,9],[1,2,0,4,3]],[[0,1,2,3,4],[5,6,7,8,9],[7,5,6,9,8],[8,10,11,0,12],[4,2,3,1,0]],[[0,1,2,3,4],[4,0,3,1,2],[5,4,6,7,8],[9,10,4,11,12],[2,0,3,4,1]]]]][i0.val]![i1.val]![i2.val]![i3.val]![i4.val]!
theorem globalSafety (σ : Nat → Fin 1) (l n p : Nat) (hp : 0<p) :
    ¬ Overlap (fun j => obs (build h 0 raw σ l j)) n p :=
  certify h trans color down edge lab
    (by unfold Desc; decide +kernel)
    (by unfold Edges; decide +kernel)
    (by unfold Block; decide +kernel)
    raw 0 (by decide +kernel) proj (by decide +kernel) obs 0 (by decide +kernel) σ l n p hp
#print axioms globalSafety
