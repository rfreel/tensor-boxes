import Model
import TensorSpec
open D
namespace M0
abbrev St := Int × Int × Int
def step (s : St) (a : Nat) : St := match a with
  | 0 => if true then (s.2.1, (if ((decide ((s.1 + s.2.1) < (9 : Int)))) then (s.1 + s.2.1) else ((s.1 + s.2.1) - (9 : Int))), (if ((decide ((s.2.2 + (1 : Int)) < (4 : Int)))) then (s.2.2 + (1 : Int)) else ((s.2.2 + (1 : Int)) - (4 : Int)))) else s
  | _ => s
def g : Sys St := ⟨((0 : Int), (1 : Int), (0 : Int)), [0], step⟩
def fuel := 4096
def p0 (s : St) : Bool := (((decide (s.1 ≠ (0 : Int)))) || ((decide (s.2.1 ≠ (0 : Int)))))
def p1 (s : St) : Bool := (((decide (s.1 ≠ (0 : Int)))) || ((decide (s.2.2 = (0 : Int)))))
def p2 (s : St) : Bool := (((decide (s.1 ≠ (0 : Int)))) || ((decide (s.2.1 ≠ (1 : Int)))) || ((decide (s.2.2 = (0 : Int)))))
def atoms : List (St → Bool) := [
  fun s => (!(true) || !((s.1 == (0 : Int)))),
  fun s => (!(true) || !((s.2.1 == (1 : Int)))),
  fun s => (!(true) || !((s.2.2 == (0 : Int)))),
  fun s => (!((s.1 == (0 : Int))) || !((s.2.1 == (1 : Int)))),
  fun s => (!((s.1 == (0 : Int))) || !((s.2.2 == (0 : Int)))),
  fun s => (!((s.2.1 == (1 : Int))) || !((s.2.2 == (0 : Int))))]
end M0
namespace M1
abbrev St := Int × Int × Int
def step (s : St) (a : Nat) : St := match a with
  | 0 => if true then (s.2.1, (if ((decide ((s.1 + s.2.1) < (8 : Int)))) then (s.1 + s.2.1) else ((s.1 + s.2.1) - (8 : Int))), (if ((decide ((s.2.2 + (1 : Int)) < (4 : Int)))) then (s.2.2 + (1 : Int)) else ((s.2.2 + (1 : Int)) - (4 : Int)))) else s
  | _ => s
def g : Sys St := ⟨((0 : Int), (1 : Int), (0 : Int)), [0], step⟩
def fuel := 4096
def p0 (s : St) : Bool := (((decide (s.1 ≠ (0 : Int)))) || ((decide (s.2.1 ≠ (0 : Int)))))
def p1 (s : St) : Bool := (((decide (s.1 ≠ (0 : Int)))) || ((decide (s.2.2 = (0 : Int)))))
def p2 (s : St) : Bool := (((decide (s.1 ≠ (0 : Int)))) || ((decide (s.2.1 ≠ (1 : Int)))) || ((decide (s.2.2 = (0 : Int)))))
def atoms : List (St → Bool) := [
  fun s => (!(true) || !((s.1 == (0 : Int)))),
  fun s => (!(true) || !((s.2.1 == (1 : Int)))),
  fun s => (!(true) || !((s.2.2 == (0 : Int)))),
  fun s => (!((s.1 == (0 : Int))) || !((s.2.1 == (1 : Int)))),
  fun s => (!((s.1 == (0 : Int))) || !((s.2.2 == (0 : Int)))),
  fun s => (!((s.2.1 == (1 : Int))) || !((s.2.2 == (0 : Int))))]
end M1
namespace M2
abbrev St := Int × Int
def step (s : St) (a : Nat) : St := match a with
  | 0 => if true then ((if ((decide ((s.1 + (3 : Int)) < (5 : Int)))) then (s.1 + (3 : Int)) else ((s.1 + (3 : Int)) - (5 : Int))), (if ((decide ((s.2 + (3 : Int)) < (5 : Int)))) then (s.2 + (3 : Int)) else ((s.2 + (3 : Int)) - (5 : Int)))) else s
  | 1 => if true then (((4 : Int) - s.1), ((4 : Int) - s.2)) else s
  | _ => s
def g : Sys St := ⟨((0 : Int), (1 : Int)), [0, 1], step⟩
def fuel := 4096
def p0 (s : St) : Bool := ((decide (s.1 ≠ s.2)))
def p1 (s : St) : Bool := ((decide (s.1 < s.2)))
def p2 (s : St) : Bool := ((decide (s.1 ≠ (2 : Int))))
def p3 (s : St) : Bool := (((decide ((s.2 - s.1) = (1 : Int)))) || ((decide ((s.2 - s.1) = (-(4 : Int))))))
def atoms : List (St → Bool) := [
  fun s => (!(true) || !((s.1 == (0 : Int)))),
  fun s => (!(true) || !((s.2 == (1 : Int)))),
  fun s => (!((s.1 == (0 : Int))) || !((s.2 == (1 : Int))))]
end M2
namespace M3
abbrev St := Int × Int
def step (s : St) (a : Nat) : St := match a with
  | 0 => if true then ((if ((decide ((s.1 + (8 : Int)) < (9 : Int)))) then (s.1 + (8 : Int)) else ((s.1 + (8 : Int)) - (9 : Int))), (if ((decide ((s.2 + (8 : Int)) < (9 : Int)))) then (s.2 + (8 : Int)) else ((s.2 + (8 : Int)) - (9 : Int)))) else s
  | 1 => if true then (((8 : Int) - s.1), ((8 : Int) - s.2)) else s
  | _ => s
def g : Sys St := ⟨((0 : Int), (1 : Int)), [0, 1], step⟩
def fuel := 4096
def p0 (s : St) : Bool := ((decide (s.1 ≠ s.2)))
def p1 (s : St) : Bool := ((decide (s.1 < s.2)))
def p2 (s : St) : Bool := ((decide (s.1 ≠ (2 : Int))))
def p3 (s : St) : Bool := (((decide ((s.2 - s.1) = (1 : Int)))) || ((decide ((s.2 - s.1) = (-(8 : Int))))))
def atoms : List (St → Bool) := [
  fun s => (!(true) || !((s.1 == (0 : Int)))),
  fun s => (!(true) || !((s.2 == (1 : Int)))),
  fun s => (!((s.1 == (0 : Int))) || !((s.2 == (1 : Int))))]
end M3
namespace M4
abbrev St := Int × Int × Int
def step (s : St) (a : Nat) : St := match a with
  | 0 => if ((decide (s.1 ≥ (2 : Int)))) then ((s.1 - (2 : Int)), (s.2.1 + (1 : Int)), (s.2.2 + (1 : Int))) else s
  | 1 => if ((decide (s.2.1 ≥ (2 : Int)))) then ((s.1 + (1 : Int)), (s.2.1 - (2 : Int)), (s.2.2 + (1 : Int))) else s
  | 2 => if ((decide (s.2.2 ≥ (2 : Int)))) then ((s.1 + (1 : Int)), (s.2.1 + (1 : Int)), (s.2.2 - (2 : Int))) else s
  | _ => s
def g : Sys St := ⟨((5 : Int), (0 : Int), (0 : Int)), [0, 1, 2], step⟩
def fuel := 4096
def p0 (s : St) : Bool := ((decide (((s.1 + s.2.1) + s.2.2) = (5 : Int))))
def p1 (s : St) : Bool := ((decide (s.1 ≠ (0 : Int))))
def p2 (s : St) : Bool := (((decide (s.1 ≠ s.2.1))) || ((decide (s.2.1 ≠ s.2.2))))
def p3 (s : St) : Bool := (((decide (s.1 ≥ (2 : Int)))) || ((decide (s.2.1 ≥ (2 : Int)))) || ((decide (s.2.2 ≥ (2 : Int)))))
def atoms : List (St → Bool) := [
  fun s => (!(((decide (s.1 ≥ (2 : Int))))) || !(((decide (s.2.1 ≥ (2 : Int)))))),
  fun s => (!(((decide (s.1 ≥ (2 : Int))))) || !(((decide (s.2.2 ≥ (2 : Int)))))),
  fun s => (!(((decide (s.1 ≥ (2 : Int))))) || !((s.1 == (5 : Int)))),
  fun s => (!(((decide (s.1 ≥ (2 : Int))))) || !((s.2.1 == (0 : Int)))),
  fun s => (!(((decide (s.1 ≥ (2 : Int))))) || !((s.2.2 == (0 : Int)))),
  fun s => (!(((decide (s.2.1 ≥ (2 : Int))))) || !(((decide (s.2.2 ≥ (2 : Int)))))),
  fun s => (!(((decide (s.2.1 ≥ (2 : Int))))) || !((s.1 == (5 : Int)))),
  fun s => (!(((decide (s.2.1 ≥ (2 : Int))))) || !((s.2.1 == (0 : Int)))),
  fun s => (!(((decide (s.2.1 ≥ (2 : Int))))) || !((s.2.2 == (0 : Int)))),
  fun s => (!(((decide (s.2.2 ≥ (2 : Int))))) || !((s.1 == (5 : Int)))),
  fun s => (!(((decide (s.2.2 ≥ (2 : Int))))) || !((s.2.1 == (0 : Int)))),
  fun s => (!(((decide (s.2.2 ≥ (2 : Int))))) || !((s.2.2 == (0 : Int)))),
  fun s => (!((s.1 == (5 : Int))) || !((s.2.1 == (0 : Int)))),
  fun s => (!((s.1 == (5 : Int))) || !((s.2.2 == (0 : Int)))),
  fun s => (!((s.2.1 == (0 : Int))) || !((s.2.2 == (0 : Int))))]
end M4
namespace M5
abbrev St := Int × Int × Int
def step (s : St) (a : Nat) : St := match a with
  | 0 => if ((decide (s.1 ≥ (2 : Int)))) then ((s.1 - (2 : Int)), (s.2.1 + (1 : Int)), (s.2.2 + (1 : Int))) else s
  | 1 => if ((decide (s.2.1 ≥ (2 : Int)))) then ((s.1 + (1 : Int)), (s.2.1 - (2 : Int)), (s.2.2 + (1 : Int))) else s
  | 2 => if ((decide (s.2.2 ≥ (2 : Int)))) then ((s.1 + (1 : Int)), (s.2.1 + (1 : Int)), (s.2.2 - (2 : Int))) else s
  | _ => s
def g : Sys St := ⟨((3 : Int), (1 : Int), (0 : Int)), [0, 1, 2], step⟩
def fuel := 4096
def p0 (s : St) : Bool := ((decide (((s.1 + s.2.1) + s.2.2) = (4 : Int))))
def p1 (s : St) : Bool := ((decide (s.1 ≠ (0 : Int))))
def p2 (s : St) : Bool := (((decide (s.1 ≠ s.2.1))) || ((decide (s.2.1 ≠ s.2.2))))
def p3 (s : St) : Bool := (((decide (s.1 ≥ (2 : Int)))) || ((decide (s.2.1 ≥ (2 : Int)))) || ((decide (s.2.2 ≥ (2 : Int)))))
def atoms : List (St → Bool) := [
  fun s => (!(((decide (s.1 ≥ (2 : Int))))) || !(((decide (s.2.1 ≥ (2 : Int)))))),
  fun s => (!(((decide (s.1 ≥ (2 : Int))))) || !(((decide (s.2.2 ≥ (2 : Int)))))),
  fun s => (!(((decide (s.1 ≥ (2 : Int))))) || !((s.1 == (3 : Int)))),
  fun s => (!(((decide (s.1 ≥ (2 : Int))))) || !((s.2.1 == (1 : Int)))),
  fun s => (!(((decide (s.1 ≥ (2 : Int))))) || !((s.2.2 == (0 : Int)))),
  fun s => (!(((decide (s.2.1 ≥ (2 : Int))))) || !(((decide (s.2.2 ≥ (2 : Int)))))),
  fun s => (!(((decide (s.2.1 ≥ (2 : Int))))) || !((s.1 == (3 : Int)))),
  fun s => (!(((decide (s.2.1 ≥ (2 : Int))))) || !((s.2.1 == (1 : Int)))),
  fun s => (!(((decide (s.2.1 ≥ (2 : Int))))) || !((s.2.2 == (0 : Int)))),
  fun s => (!(((decide (s.2.2 ≥ (2 : Int))))) || !((s.1 == (3 : Int)))),
  fun s => (!(((decide (s.2.2 ≥ (2 : Int))))) || !((s.2.1 == (1 : Int)))),
  fun s => (!(((decide (s.2.2 ≥ (2 : Int))))) || !((s.2.2 == (0 : Int)))),
  fun s => (!((s.1 == (3 : Int))) || !((s.2.1 == (1 : Int)))),
  fun s => (!((s.1 == (3 : Int))) || !((s.2.2 == (0 : Int)))),
  fun s => (!((s.2.1 == (1 : Int))) || !((s.2.2 == (0 : Int))))]
end M5
