import Model
import TensorSpec
open D
namespace M0
abbrev St := Int
def step (s : St) (a : Nat) : St := match a with
  | 0 => if ((decide (s ≤ (3 : Int)))) then (s + (1 : Int)) else s
  | 1 => if ((decide (s > (0 : Int)))) then (s - (1 : Int)) else s
  | _ => s
def g : Sys St := ⟨(0 : Int), [0, 1], step⟩
def fuel := 4096
def p0 (s : St) : Bool := ((decide (s ≤ (3 : Int))))
def atoms : List (St → Bool) := [
  fun s => (!(((decide (s ≤ (3 : Int))))) || !(((decide (s > (0 : Int)))))),
  fun s => (!(((decide (s ≤ (3 : Int))))) || !((s == (0 : Int)))),
  fun s => (!(((decide (s > (0 : Int))))) || !((s == (0 : Int))))]
end M0
namespace M1
abbrev St := Int
def step (s : St) (a : Nat) : St := match a with
  | 0 => if ((decide (s < (3 : Int)))) then (s + (1 : Int)) else s
  | 1 => if ((decide (s > (0 : Int)))) then (s - (1 : Int)) else s
  | _ => s
def g : Sys St := ⟨(0 : Int), [0, 1], step⟩
def fuel := 4096
def p0 (s : St) : Bool := ((decide ((0 : Int) ≤ s)) && (decide (s ≤ (3 : Int))))
def p1 (s : St) : Bool := !((decide (s = (3 : Int))))
def p2 (s : St) : Bool := (((decide (s < (3 : Int)))) || ((decide (s > (0 : Int)))) || false)
def atoms : List (St → Bool) := [
  fun s => (!(((decide (s < (3 : Int))))) || !(((decide (s > (0 : Int)))))),
  fun s => (!(((decide (s < (3 : Int))))) || !((s == (0 : Int)))),
  fun s => (!(((decide (s > (0 : Int))))) || !((s == (0 : Int))))]
end M1
namespace M2
abbrev St := String × String × String × String
def step (s : St) (a : Nat) : St := match a with
  | 0 => if (((decide (s.1 = "start"))) && ((decide (s.2.2.1 = "free")))) then ("has_a", s.2.1, "by_p1", s.2.2.2) else s
  | 1 => if (((decide (s.1 = "has_a"))) && ((decide (s.2.2.2 = "free")))) then ("has_both", s.2.1, s.2.2.1, "by_p1") else s
  | 2 => if ((decide (s.1 = "has_both"))) then ("start", s.2.1, "free", "free") else s
  | 3 => if (((decide (s.2.1 = "start"))) && ((decide (s.2.2.2 = "free")))) then (s.1, "has_b", s.2.2.1, "by_p2") else s
  | 4 => if (((decide (s.2.1 = "has_b"))) && ((decide (s.2.2.1 = "free")))) then (s.1, "has_both", "by_p2", s.2.2.2) else s
  | 5 => if ((decide (s.2.1 = "has_both"))) then (s.1, "start", "free", "free") else s
  | _ => s
def g : Sys St := ⟨("start", "start", "free", "free"), [0, 1, 2, 3, 4, 5], step⟩
def fuel := 4096
def p0 (s : St) : Bool := (!(((decide (s.1 = "has_both"))) && ((decide (s.2.1 = "has_both")))))
def p1 (s : St) : Bool := ((((decide (s.1 ≠ "has_both"))) || (((decide (s.2.2.1 = "by_p1"))) && ((decide (s.2.2.2 = "by_p1"))))) && (((decide (s.2.1 ≠ "has_both"))) || (((decide (s.2.2.1 = "by_p2"))) && ((decide (s.2.2.2 = "by_p2"))))))
def p2 (s : St) : Bool := ((((decide (s.1 = "start"))) && ((decide (s.2.2.1 = "free")))) || (((decide (s.1 = "has_a"))) && ((decide (s.2.2.2 = "free")))) || ((decide (s.1 = "has_both"))) || (((decide (s.2.1 = "start"))) && ((decide (s.2.2.2 = "free")))) || (((decide (s.2.1 = "has_b"))) && ((decide (s.2.2.1 = "free")))) || ((decide (s.2.1 = "has_both"))) || false)
def p3 (s : St) : Bool := !((decide (s.1 = "has_both")))
def atoms : List (St → Bool) := [
  fun s => (!((((decide (s.1 = "start"))) && ((decide (s.2.2.1 = "free"))))) || !((((decide (s.1 = "has_a"))) && ((decide (s.2.2.2 = "free")))))),
  fun s => (!((((decide (s.1 = "start"))) && ((decide (s.2.2.1 = "free"))))) || !(((decide (s.1 = "has_both"))))),
  fun s => (!((((decide (s.1 = "start"))) && ((decide (s.2.2.1 = "free"))))) || !((((decide (s.2.1 = "start"))) && ((decide (s.2.2.2 = "free")))))),
  fun s => (!((((decide (s.1 = "start"))) && ((decide (s.2.2.1 = "free"))))) || !((((decide (s.2.1 = "has_b"))) && ((decide (s.2.2.1 = "free")))))),
  fun s => (!((((decide (s.1 = "start"))) && ((decide (s.2.2.1 = "free"))))) || !(((decide (s.2.1 = "has_both"))))),
  fun s => (!((((decide (s.1 = "start"))) && ((decide (s.2.2.1 = "free"))))) || !((s.1 == "start"))),
  fun s => (!((((decide (s.1 = "start"))) && ((decide (s.2.2.1 = "free"))))) || !((s.2.1 == "start"))),
  fun s => (!((((decide (s.1 = "start"))) && ((decide (s.2.2.1 = "free"))))) || !((s.2.2.1 == "free"))),
  fun s => (!((((decide (s.1 = "start"))) && ((decide (s.2.2.1 = "free"))))) || !((s.2.2.2 == "free"))),
  fun s => (!((((decide (s.1 = "has_a"))) && ((decide (s.2.2.2 = "free"))))) || !(((decide (s.1 = "has_both"))))),
  fun s => (!((((decide (s.1 = "has_a"))) && ((decide (s.2.2.2 = "free"))))) || !((((decide (s.2.1 = "start"))) && ((decide (s.2.2.2 = "free")))))),
  fun s => (!((((decide (s.1 = "has_a"))) && ((decide (s.2.2.2 = "free"))))) || !((((decide (s.2.1 = "has_b"))) && ((decide (s.2.2.1 = "free")))))),
  fun s => (!((((decide (s.1 = "has_a"))) && ((decide (s.2.2.2 = "free"))))) || !(((decide (s.2.1 = "has_both"))))),
  fun s => (!((((decide (s.1 = "has_a"))) && ((decide (s.2.2.2 = "free"))))) || !((s.1 == "start"))),
  fun s => (!((((decide (s.1 = "has_a"))) && ((decide (s.2.2.2 = "free"))))) || !((s.2.1 == "start"))),
  fun s => (!((((decide (s.1 = "has_a"))) && ((decide (s.2.2.2 = "free"))))) || !((s.2.2.1 == "free"))),
  fun s => (!((((decide (s.1 = "has_a"))) && ((decide (s.2.2.2 = "free"))))) || !((s.2.2.2 == "free"))),
  fun s => (!(((decide (s.1 = "has_both")))) || !((((decide (s.2.1 = "start"))) && ((decide (s.2.2.2 = "free")))))),
  fun s => (!(((decide (s.1 = "has_both")))) || !((((decide (s.2.1 = "has_b"))) && ((decide (s.2.2.1 = "free")))))),
  fun s => (!(((decide (s.1 = "has_both")))) || !(((decide (s.2.1 = "has_both"))))),
  fun s => (!(((decide (s.1 = "has_both")))) || !((s.1 == "start"))),
  fun s => (!(((decide (s.1 = "has_both")))) || !((s.2.1 == "start"))),
  fun s => (!(((decide (s.1 = "has_both")))) || !((s.2.2.1 == "free"))),
  fun s => (!(((decide (s.1 = "has_both")))) || !((s.2.2.2 == "free"))),
  fun s => (!((((decide (s.2.1 = "start"))) && ((decide (s.2.2.2 = "free"))))) || !((((decide (s.2.1 = "has_b"))) && ((decide (s.2.2.1 = "free")))))),
  fun s => (!((((decide (s.2.1 = "start"))) && ((decide (s.2.2.2 = "free"))))) || !(((decide (s.2.1 = "has_both"))))),
  fun s => (!((((decide (s.2.1 = "start"))) && ((decide (s.2.2.2 = "free"))))) || !((s.1 == "start"))),
  fun s => (!((((decide (s.2.1 = "start"))) && ((decide (s.2.2.2 = "free"))))) || !((s.2.1 == "start"))),
  fun s => (!((((decide (s.2.1 = "start"))) && ((decide (s.2.2.2 = "free"))))) || !((s.2.2.1 == "free"))),
  fun s => (!((((decide (s.2.1 = "start"))) && ((decide (s.2.2.2 = "free"))))) || !((s.2.2.2 == "free"))),
  fun s => (!((((decide (s.2.1 = "has_b"))) && ((decide (s.2.2.1 = "free"))))) || !(((decide (s.2.1 = "has_both"))))),
  fun s => (!((((decide (s.2.1 = "has_b"))) && ((decide (s.2.2.1 = "free"))))) || !((s.1 == "start"))),
  fun s => (!((((decide (s.2.1 = "has_b"))) && ((decide (s.2.2.1 = "free"))))) || !((s.2.1 == "start"))),
  fun s => (!((((decide (s.2.1 = "has_b"))) && ((decide (s.2.2.1 = "free"))))) || !((s.2.2.1 == "free"))),
  fun s => (!((((decide (s.2.1 = "has_b"))) && ((decide (s.2.2.1 = "free"))))) || !((s.2.2.2 == "free"))),
  fun s => (!(((decide (s.2.1 = "has_both")))) || !((s.1 == "start"))),
  fun s => (!(((decide (s.2.1 = "has_both")))) || !((s.2.1 == "start"))),
  fun s => (!(((decide (s.2.1 = "has_both")))) || !((s.2.2.1 == "free"))),
  fun s => (!(((decide (s.2.1 = "has_both")))) || !((s.2.2.2 == "free"))),
  fun s => (!((s.1 == "start")) || !((s.2.1 == "start"))),
  fun s => (!((s.1 == "start")) || !((s.2.2.1 == "free"))),
  fun s => (!((s.1 == "start")) || !((s.2.2.2 == "free"))),
  fun s => (!((s.2.1 == "start")) || !((s.2.2.1 == "free"))),
  fun s => (!((s.2.1 == "start")) || !((s.2.2.2 == "free"))),
  fun s => (!((s.2.2.1 == "free")) || !((s.2.2.2 == "free")))]
end M2
namespace M3
abbrev St := String × String × String × String
def step (s : St) (a : Nat) : St := match a with
  | 0 => if (((decide (s.1 = "start"))) && ((decide (s.2.2.1 = "free")))) then ("has_a", s.2.1, "by_p1", s.2.2.2) else s
  | 1 => if (((decide (s.1 = "has_a"))) && ((decide (s.2.2.2 = "free")))) then ("has_both", s.2.1, s.2.2.1, "by_p1") else s
  | 2 => if ((decide (s.1 = "has_both"))) then ("start", s.2.1, "free", "free") else s
  | 3 => if (((decide (s.2.1 = "start"))) && ((decide (s.2.2.1 = "free")))) then (s.1, "has_a", "by_p2", s.2.2.2) else s
  | 4 => if (((decide (s.2.1 = "has_a"))) && ((decide (s.2.2.2 = "free")))) then (s.1, "has_both", s.2.2.1, "by_p2") else s
  | 5 => if ((decide (s.2.1 = "has_both"))) then (s.1, "start", "free", "free") else s
  | _ => s
def g : Sys St := ⟨("start", "start", "free", "free"), [0, 1, 2, 3, 4, 5], step⟩
def fuel := 4096
def p0 (s : St) : Bool := (!(((decide (s.1 = "has_both"))) && ((decide (s.2.1 = "has_both")))))
def p1 (s : St) : Bool := ((((decide (s.1 = "start"))) && ((decide (s.2.2.1 = "free")))) || (((decide (s.1 = "has_a"))) && ((decide (s.2.2.2 = "free")))) || ((decide (s.1 = "has_both"))) || (((decide (s.2.1 = "start"))) && ((decide (s.2.2.1 = "free")))) || (((decide (s.2.1 = "has_a"))) && ((decide (s.2.2.2 = "free")))) || ((decide (s.2.1 = "has_both"))) || false)
def atoms : List (St → Bool) := [
  fun s => (!((((decide (s.1 = "start"))) && ((decide (s.2.2.1 = "free"))))) || !((((decide (s.1 = "has_a"))) && ((decide (s.2.2.2 = "free")))))),
  fun s => (!((((decide (s.1 = "start"))) && ((decide (s.2.2.1 = "free"))))) || !(((decide (s.1 = "has_both"))))),
  fun s => (!((((decide (s.1 = "start"))) && ((decide (s.2.2.1 = "free"))))) || !((((decide (s.2.1 = "start"))) && ((decide (s.2.2.1 = "free")))))),
  fun s => (!((((decide (s.1 = "start"))) && ((decide (s.2.2.1 = "free"))))) || !((((decide (s.2.1 = "has_a"))) && ((decide (s.2.2.2 = "free")))))),
  fun s => (!((((decide (s.1 = "start"))) && ((decide (s.2.2.1 = "free"))))) || !(((decide (s.2.1 = "has_both"))))),
  fun s => (!((((decide (s.1 = "start"))) && ((decide (s.2.2.1 = "free"))))) || !((s.1 == "start"))),
  fun s => (!((((decide (s.1 = "start"))) && ((decide (s.2.2.1 = "free"))))) || !((s.2.1 == "start"))),
  fun s => (!((((decide (s.1 = "start"))) && ((decide (s.2.2.1 = "free"))))) || !((s.2.2.1 == "free"))),
  fun s => (!((((decide (s.1 = "start"))) && ((decide (s.2.2.1 = "free"))))) || !((s.2.2.2 == "free"))),
  fun s => (!((((decide (s.1 = "has_a"))) && ((decide (s.2.2.2 = "free"))))) || !(((decide (s.1 = "has_both"))))),
  fun s => (!((((decide (s.1 = "has_a"))) && ((decide (s.2.2.2 = "free"))))) || !((((decide (s.2.1 = "start"))) && ((decide (s.2.2.1 = "free")))))),
  fun s => (!((((decide (s.1 = "has_a"))) && ((decide (s.2.2.2 = "free"))))) || !((((decide (s.2.1 = "has_a"))) && ((decide (s.2.2.2 = "free")))))),
  fun s => (!((((decide (s.1 = "has_a"))) && ((decide (s.2.2.2 = "free"))))) || !(((decide (s.2.1 = "has_both"))))),
  fun s => (!((((decide (s.1 = "has_a"))) && ((decide (s.2.2.2 = "free"))))) || !((s.1 == "start"))),
  fun s => (!((((decide (s.1 = "has_a"))) && ((decide (s.2.2.2 = "free"))))) || !((s.2.1 == "start"))),
  fun s => (!((((decide (s.1 = "has_a"))) && ((decide (s.2.2.2 = "free"))))) || !((s.2.2.1 == "free"))),
  fun s => (!((((decide (s.1 = "has_a"))) && ((decide (s.2.2.2 = "free"))))) || !((s.2.2.2 == "free"))),
  fun s => (!(((decide (s.1 = "has_both")))) || !((((decide (s.2.1 = "start"))) && ((decide (s.2.2.1 = "free")))))),
  fun s => (!(((decide (s.1 = "has_both")))) || !((((decide (s.2.1 = "has_a"))) && ((decide (s.2.2.2 = "free")))))),
  fun s => (!(((decide (s.1 = "has_both")))) || !(((decide (s.2.1 = "has_both"))))),
  fun s => (!(((decide (s.1 = "has_both")))) || !((s.1 == "start"))),
  fun s => (!(((decide (s.1 = "has_both")))) || !((s.2.1 == "start"))),
  fun s => (!(((decide (s.1 = "has_both")))) || !((s.2.2.1 == "free"))),
  fun s => (!(((decide (s.1 = "has_both")))) || !((s.2.2.2 == "free"))),
  fun s => (!((((decide (s.2.1 = "start"))) && ((decide (s.2.2.1 = "free"))))) || !((((decide (s.2.1 = "has_a"))) && ((decide (s.2.2.2 = "free")))))),
  fun s => (!((((decide (s.2.1 = "start"))) && ((decide (s.2.2.1 = "free"))))) || !(((decide (s.2.1 = "has_both"))))),
  fun s => (!((((decide (s.2.1 = "start"))) && ((decide (s.2.2.1 = "free"))))) || !((s.1 == "start"))),
  fun s => (!((((decide (s.2.1 = "start"))) && ((decide (s.2.2.1 = "free"))))) || !((s.2.1 == "start"))),
  fun s => (!((((decide (s.2.1 = "start"))) && ((decide (s.2.2.1 = "free"))))) || !((s.2.2.1 == "free"))),
  fun s => (!((((decide (s.2.1 = "start"))) && ((decide (s.2.2.1 = "free"))))) || !((s.2.2.2 == "free"))),
  fun s => (!((((decide (s.2.1 = "has_a"))) && ((decide (s.2.2.2 = "free"))))) || !(((decide (s.2.1 = "has_both"))))),
  fun s => (!((((decide (s.2.1 = "has_a"))) && ((decide (s.2.2.2 = "free"))))) || !((s.1 == "start"))),
  fun s => (!((((decide (s.2.1 = "has_a"))) && ((decide (s.2.2.2 = "free"))))) || !((s.2.1 == "start"))),
  fun s => (!((((decide (s.2.1 = "has_a"))) && ((decide (s.2.2.2 = "free"))))) || !((s.2.2.1 == "free"))),
  fun s => (!((((decide (s.2.1 = "has_a"))) && ((decide (s.2.2.2 = "free"))))) || !((s.2.2.2 == "free"))),
  fun s => (!(((decide (s.2.1 = "has_both")))) || !((s.1 == "start"))),
  fun s => (!(((decide (s.2.1 = "has_both")))) || !((s.2.1 == "start"))),
  fun s => (!(((decide (s.2.1 = "has_both")))) || !((s.2.2.1 == "free"))),
  fun s => (!(((decide (s.2.1 = "has_both")))) || !((s.2.2.2 == "free"))),
  fun s => (!((s.1 == "start")) || !((s.2.1 == "start"))),
  fun s => (!((s.1 == "start")) || !((s.2.2.1 == "free"))),
  fun s => (!((s.1 == "start")) || !((s.2.2.2 == "free"))),
  fun s => (!((s.2.1 == "start")) || !((s.2.2.1 == "free"))),
  fun s => (!((s.2.1 == "start")) || !((s.2.2.2 == "free"))),
  fun s => (!((s.2.2.1 == "free")) || !((s.2.2.2 == "free")))]
end M3
namespace M4
abbrev St := String × String
def step (s : St) (a : Nat) : St := match a with
  | 0 => if (((decide (s.1 = "red"))) && ((decide (s.2 = "red")))) then ("green", s.2) else s
  | 1 => if ((decide (s.1 = "green"))) then ("yellow", s.2) else s
  | 2 => if ((decide (s.1 = "yellow"))) then ("red", s.2) else s
  | 3 => if (((decide (s.2 = "red"))) && ((decide (s.1 = "red")))) then (s.1, "green") else s
  | 4 => if ((decide (s.2 = "green"))) then (s.1, "yellow") else s
  | 5 => if ((decide (s.2 = "yellow"))) then (s.1, "red") else s
  | _ => s
def g : Sys St := ⟨("red", "red"), [0, 1, 2, 3, 4, 5], step⟩
def fuel := 4096
def p0 (s : St) : Bool := (!(((decide (s.1 = "green"))) && ((decide (s.2 = "green")))))
def p1 (s : St) : Bool := (((decide (s.1 = "red"))) || ((decide (s.2 = "red"))))
def p2 (s : St) : Bool := ((((decide (s.1 = "red"))) && ((decide (s.2 = "red")))) || ((decide (s.1 = "green"))) || ((decide (s.1 = "yellow"))) || (((decide (s.2 = "red"))) && ((decide (s.1 = "red")))) || ((decide (s.2 = "green"))) || ((decide (s.2 = "yellow"))) || false)
def p3 (s : St) : Bool := !((decide (s.1 = "green")))
def atoms : List (St → Bool) := [
  fun s => (!((((decide (s.1 = "red"))) && ((decide (s.2 = "red"))))) || !(((decide (s.1 = "green"))))),
  fun s => (!((((decide (s.1 = "red"))) && ((decide (s.2 = "red"))))) || !(((decide (s.1 = "yellow"))))),
  fun s => (!((((decide (s.1 = "red"))) && ((decide (s.2 = "red"))))) || !((((decide (s.2 = "red"))) && ((decide (s.1 = "red")))))),
  fun s => (!((((decide (s.1 = "red"))) && ((decide (s.2 = "red"))))) || !(((decide (s.2 = "green"))))),
  fun s => (!((((decide (s.1 = "red"))) && ((decide (s.2 = "red"))))) || !(((decide (s.2 = "yellow"))))),
  fun s => (!((((decide (s.1 = "red"))) && ((decide (s.2 = "red"))))) || !((s.1 == "red"))),
  fun s => (!((((decide (s.1 = "red"))) && ((decide (s.2 = "red"))))) || !((s.2 == "red"))),
  fun s => (!(((decide (s.1 = "green")))) || !(((decide (s.1 = "yellow"))))),
  fun s => (!(((decide (s.1 = "green")))) || !((((decide (s.2 = "red"))) && ((decide (s.1 = "red")))))),
  fun s => (!(((decide (s.1 = "green")))) || !(((decide (s.2 = "green"))))),
  fun s => (!(((decide (s.1 = "green")))) || !(((decide (s.2 = "yellow"))))),
  fun s => (!(((decide (s.1 = "green")))) || !((s.1 == "red"))),
  fun s => (!(((decide (s.1 = "green")))) || !((s.2 == "red"))),
  fun s => (!(((decide (s.1 = "yellow")))) || !((((decide (s.2 = "red"))) && ((decide (s.1 = "red")))))),
  fun s => (!(((decide (s.1 = "yellow")))) || !(((decide (s.2 = "green"))))),
  fun s => (!(((decide (s.1 = "yellow")))) || !(((decide (s.2 = "yellow"))))),
  fun s => (!(((decide (s.1 = "yellow")))) || !((s.1 == "red"))),
  fun s => (!(((decide (s.1 = "yellow")))) || !((s.2 == "red"))),
  fun s => (!((((decide (s.2 = "red"))) && ((decide (s.1 = "red"))))) || !(((decide (s.2 = "green"))))),
  fun s => (!((((decide (s.2 = "red"))) && ((decide (s.1 = "red"))))) || !(((decide (s.2 = "yellow"))))),
  fun s => (!((((decide (s.2 = "red"))) && ((decide (s.1 = "red"))))) || !((s.1 == "red"))),
  fun s => (!((((decide (s.2 = "red"))) && ((decide (s.1 = "red"))))) || !((s.2 == "red"))),
  fun s => (!(((decide (s.2 = "green")))) || !(((decide (s.2 = "yellow"))))),
  fun s => (!(((decide (s.2 = "green")))) || !((s.1 == "red"))),
  fun s => (!(((decide (s.2 = "green")))) || !((s.2 == "red"))),
  fun s => (!(((decide (s.2 = "yellow")))) || !((s.1 == "red"))),
  fun s => (!(((decide (s.2 = "yellow")))) || !((s.2 == "red"))),
  fun s => (!((s.1 == "red")) || !((s.2 == "red")))]
end M4
namespace M5
abbrev St := (Nat × Nat) × (Nat × Nat)
def l : Sys Nat := ⟨0, [0,1], fun s u => (2*s+1*u+3)%4⟩
def f (x y u : Nat) := ((u+x+y)%2,(u+2*x)%2)
def h := fork l l [0,1] f
def g := fork h h [0,1] (fun x y u => ((u+x.1+y.2)%2,(u+y.1+x.2)%2))
def pl := Plan.leaf l 4
def ph := Plan.pair pl pl [0,1] f
def tree : Plan St g := Plan.pair ph ph [0,1] (fun x y u => ((u+x.1+y.2)%2,(u+y.1+x.2)%2))
def fuel := budget tree
def out (x : Nat × Nat) := Z.times (Z.mat (x.1%2 == 1)) (Z.mat (x.2%2 == 1))
def p0 (s : St) : Bool := ((Z.times (out s.1) (out s.2)).a == 1)
def p1 (s : St) : Bool := ((out s.1).a == 1)
def p2 (s : St) : Bool := (s.1.1 == 0)
def atoms : List (St → Bool) := [
  fun s => (!((s.1.1 == 0)) || !((s.1.1 == 1))),
  fun s => (!((s.1.1 == 0)) || !((s.1.1 == 2))),
  fun s => (!((s.1.1 == 0)) || !((s.1.1 == 3))),
  fun s => (!((s.1.1 == 0)) || !((s.1.2 == 0))),
  fun s => (!((s.1.1 == 0)) || !((s.1.2 == 1))),
  fun s => (!((s.1.1 == 0)) || !((s.1.2 == 2))),
  fun s => (!((s.1.1 == 0)) || !((s.1.2 == 3))),
  fun s => (!((s.1.1 == 0)) || !((s.2.1 == 0))),
  fun s => (!((s.1.1 == 0)) || !((s.2.1 == 1))),
  fun s => (!((s.1.1 == 0)) || !((s.2.1 == 2))),
  fun s => (!((s.1.1 == 0)) || !((s.2.1 == 3))),
  fun s => (!((s.1.1 == 0)) || !((s.2.2 == 0))),
  fun s => (!((s.1.1 == 0)) || !((s.2.2 == 1))),
  fun s => (!((s.1.1 == 0)) || !((s.2.2 == 2))),
  fun s => (!((s.1.1 == 0)) || !((s.2.2 == 3))),
  fun s => (!((s.1.1 == 1)) || !((s.1.1 == 2))),
  fun s => (!((s.1.1 == 1)) || !((s.1.1 == 3))),
  fun s => (!((s.1.1 == 1)) || !((s.1.2 == 0))),
  fun s => (!((s.1.1 == 1)) || !((s.1.2 == 1))),
  fun s => (!((s.1.1 == 1)) || !((s.1.2 == 2))),
  fun s => (!((s.1.1 == 1)) || !((s.1.2 == 3))),
  fun s => (!((s.1.1 == 1)) || !((s.2.1 == 0))),
  fun s => (!((s.1.1 == 1)) || !((s.2.1 == 1))),
  fun s => (!((s.1.1 == 1)) || !((s.2.1 == 2))),
  fun s => (!((s.1.1 == 1)) || !((s.2.1 == 3))),
  fun s => (!((s.1.1 == 1)) || !((s.2.2 == 0))),
  fun s => (!((s.1.1 == 1)) || !((s.2.2 == 1))),
  fun s => (!((s.1.1 == 1)) || !((s.2.2 == 2))),
  fun s => (!((s.1.1 == 1)) || !((s.2.2 == 3))),
  fun s => (!((s.1.1 == 2)) || !((s.1.1 == 3))),
  fun s => (!((s.1.1 == 2)) || !((s.1.2 == 0))),
  fun s => (!((s.1.1 == 2)) || !((s.1.2 == 1))),
  fun s => (!((s.1.1 == 2)) || !((s.1.2 == 2))),
  fun s => (!((s.1.1 == 2)) || !((s.1.2 == 3))),
  fun s => (!((s.1.1 == 2)) || !((s.2.1 == 0))),
  fun s => (!((s.1.1 == 2)) || !((s.2.1 == 1))),
  fun s => (!((s.1.1 == 2)) || !((s.2.1 == 2))),
  fun s => (!((s.1.1 == 2)) || !((s.2.1 == 3))),
  fun s => (!((s.1.1 == 2)) || !((s.2.2 == 0))),
  fun s => (!((s.1.1 == 2)) || !((s.2.2 == 1))),
  fun s => (!((s.1.1 == 2)) || !((s.2.2 == 2))),
  fun s => (!((s.1.1 == 2)) || !((s.2.2 == 3))),
  fun s => (!((s.1.1 == 3)) || !((s.1.2 == 0))),
  fun s => (!((s.1.1 == 3)) || !((s.1.2 == 1))),
  fun s => (!((s.1.1 == 3)) || !((s.1.2 == 2))),
  fun s => (!((s.1.1 == 3)) || !((s.1.2 == 3))),
  fun s => (!((s.1.1 == 3)) || !((s.2.1 == 0))),
  fun s => (!((s.1.1 == 3)) || !((s.2.1 == 1))),
  fun s => (!((s.1.1 == 3)) || !((s.2.1 == 2))),
  fun s => (!((s.1.1 == 3)) || !((s.2.1 == 3))),
  fun s => (!((s.1.1 == 3)) || !((s.2.2 == 0))),
  fun s => (!((s.1.1 == 3)) || !((s.2.2 == 1))),
  fun s => (!((s.1.1 == 3)) || !((s.2.2 == 2))),
  fun s => (!((s.1.1 == 3)) || !((s.2.2 == 3))),
  fun s => (!((s.1.2 == 0)) || !((s.1.2 == 1))),
  fun s => (!((s.1.2 == 0)) || !((s.1.2 == 2))),
  fun s => (!((s.1.2 == 0)) || !((s.1.2 == 3))),
  fun s => (!((s.1.2 == 0)) || !((s.2.1 == 0))),
  fun s => (!((s.1.2 == 0)) || !((s.2.1 == 1))),
  fun s => (!((s.1.2 == 0)) || !((s.2.1 == 2))),
  fun s => (!((s.1.2 == 0)) || !((s.2.1 == 3))),
  fun s => (!((s.1.2 == 0)) || !((s.2.2 == 0))),
  fun s => (!((s.1.2 == 0)) || !((s.2.2 == 1))),
  fun s => (!((s.1.2 == 0)) || !((s.2.2 == 2))),
  fun s => (!((s.1.2 == 0)) || !((s.2.2 == 3))),
  fun s => (!((s.1.2 == 1)) || !((s.1.2 == 2))),
  fun s => (!((s.1.2 == 1)) || !((s.1.2 == 3))),
  fun s => (!((s.1.2 == 1)) || !((s.2.1 == 0))),
  fun s => (!((s.1.2 == 1)) || !((s.2.1 == 1))),
  fun s => (!((s.1.2 == 1)) || !((s.2.1 == 2))),
  fun s => (!((s.1.2 == 1)) || !((s.2.1 == 3))),
  fun s => (!((s.1.2 == 1)) || !((s.2.2 == 0))),
  fun s => (!((s.1.2 == 1)) || !((s.2.2 == 1))),
  fun s => (!((s.1.2 == 1)) || !((s.2.2 == 2))),
  fun s => (!((s.1.2 == 1)) || !((s.2.2 == 3))),
  fun s => (!((s.1.2 == 2)) || !((s.1.2 == 3))),
  fun s => (!((s.1.2 == 2)) || !((s.2.1 == 0))),
  fun s => (!((s.1.2 == 2)) || !((s.2.1 == 1))),
  fun s => (!((s.1.2 == 2)) || !((s.2.1 == 2))),
  fun s => (!((s.1.2 == 2)) || !((s.2.1 == 3))),
  fun s => (!((s.1.2 == 2)) || !((s.2.2 == 0))),
  fun s => (!((s.1.2 == 2)) || !((s.2.2 == 1))),
  fun s => (!((s.1.2 == 2)) || !((s.2.2 == 2))),
  fun s => (!((s.1.2 == 2)) || !((s.2.2 == 3))),
  fun s => (!((s.1.2 == 3)) || !((s.2.1 == 0))),
  fun s => (!((s.1.2 == 3)) || !((s.2.1 == 1))),
  fun s => (!((s.1.2 == 3)) || !((s.2.1 == 2))),
  fun s => (!((s.1.2 == 3)) || !((s.2.1 == 3))),
  fun s => (!((s.1.2 == 3)) || !((s.2.2 == 0))),
  fun s => (!((s.1.2 == 3)) || !((s.2.2 == 1))),
  fun s => (!((s.1.2 == 3)) || !((s.2.2 == 2))),
  fun s => (!((s.1.2 == 3)) || !((s.2.2 == 3))),
  fun s => (!((s.2.1 == 0)) || !((s.2.1 == 1))),
  fun s => (!((s.2.1 == 0)) || !((s.2.1 == 2))),
  fun s => (!((s.2.1 == 0)) || !((s.2.1 == 3))),
  fun s => (!((s.2.1 == 0)) || !((s.2.2 == 0))),
  fun s => (!((s.2.1 == 0)) || !((s.2.2 == 1))),
  fun s => (!((s.2.1 == 0)) || !((s.2.2 == 2))),
  fun s => (!((s.2.1 == 0)) || !((s.2.2 == 3))),
  fun s => (!((s.2.1 == 1)) || !((s.2.1 == 2))),
  fun s => (!((s.2.1 == 1)) || !((s.2.1 == 3))),
  fun s => (!((s.2.1 == 1)) || !((s.2.2 == 0))),
  fun s => (!((s.2.1 == 1)) || !((s.2.2 == 1))),
  fun s => (!((s.2.1 == 1)) || !((s.2.2 == 2))),
  fun s => (!((s.2.1 == 1)) || !((s.2.2 == 3))),
  fun s => (!((s.2.1 == 2)) || !((s.2.1 == 3))),
  fun s => (!((s.2.1 == 2)) || !((s.2.2 == 0))),
  fun s => (!((s.2.1 == 2)) || !((s.2.2 == 1))),
  fun s => (!((s.2.1 == 2)) || !((s.2.2 == 2))),
  fun s => (!((s.2.1 == 2)) || !((s.2.2 == 3))),
  fun s => (!((s.2.1 == 3)) || !((s.2.2 == 0))),
  fun s => (!((s.2.1 == 3)) || !((s.2.2 == 1))),
  fun s => (!((s.2.1 == 3)) || !((s.2.2 == 2))),
  fun s => (!((s.2.1 == 3)) || !((s.2.2 == 3))),
  fun s => (!((s.2.2 == 0)) || !((s.2.2 == 1))),
  fun s => (!((s.2.2 == 0)) || !((s.2.2 == 2))),
  fun s => (!((s.2.2 == 0)) || !((s.2.2 == 3))),
  fun s => (!((s.2.2 == 1)) || !((s.2.2 == 2))),
  fun s => (!((s.2.2 == 1)) || !((s.2.2 == 3))),
  fun s => (!((s.2.2 == 2)) || !((s.2.2 == 3)))]
end M5
namespace M6
abbrev St := (Nat × Nat) × (Nat × Nat)
def l : Sys Nat := ⟨1, [0,1], fun s u => (3*s+3*u+1)%4⟩
def f (x y u : Nat) := ((u+x+y)%2,(u+1*x)%2)
def h := fork l l [0,1] f
def g := fork h h [0,1] (fun x y u => ((u+x.1+y.2)%2,(u+y.1+x.2)%2))
def pl := Plan.leaf l 4
def ph := Plan.pair pl pl [0,1] f
def tree : Plan St g := Plan.pair ph ph [0,1] (fun x y u => ((u+x.1+y.2)%2,(u+y.1+x.2)%2))
def fuel := budget tree
def out (x : Nat × Nat) := Z.times (Z.mat (x.1%2 == 1)) (Z.mat (x.2%2 == 1))
def p0 (s : St) : Bool := ((Z.times (out s.1) (out s.2)).a == 1)
def p1 (s : St) : Bool := ((out s.1).a == 1)
def p2 (s : St) : Bool := (s.1.1 == 1)
def atoms : List (St → Bool) := [
  fun s => (!((s.1.1 == 0)) || !((s.1.1 == 1))),
  fun s => (!((s.1.1 == 0)) || !((s.1.1 == 2))),
  fun s => (!((s.1.1 == 0)) || !((s.1.1 == 3))),
  fun s => (!((s.1.1 == 0)) || !((s.1.2 == 0))),
  fun s => (!((s.1.1 == 0)) || !((s.1.2 == 1))),
  fun s => (!((s.1.1 == 0)) || !((s.1.2 == 2))),
  fun s => (!((s.1.1 == 0)) || !((s.1.2 == 3))),
  fun s => (!((s.1.1 == 0)) || !((s.2.1 == 0))),
  fun s => (!((s.1.1 == 0)) || !((s.2.1 == 1))),
  fun s => (!((s.1.1 == 0)) || !((s.2.1 == 2))),
  fun s => (!((s.1.1 == 0)) || !((s.2.1 == 3))),
  fun s => (!((s.1.1 == 0)) || !((s.2.2 == 0))),
  fun s => (!((s.1.1 == 0)) || !((s.2.2 == 1))),
  fun s => (!((s.1.1 == 0)) || !((s.2.2 == 2))),
  fun s => (!((s.1.1 == 0)) || !((s.2.2 == 3))),
  fun s => (!((s.1.1 == 1)) || !((s.1.1 == 2))),
  fun s => (!((s.1.1 == 1)) || !((s.1.1 == 3))),
  fun s => (!((s.1.1 == 1)) || !((s.1.2 == 0))),
  fun s => (!((s.1.1 == 1)) || !((s.1.2 == 1))),
  fun s => (!((s.1.1 == 1)) || !((s.1.2 == 2))),
  fun s => (!((s.1.1 == 1)) || !((s.1.2 == 3))),
  fun s => (!((s.1.1 == 1)) || !((s.2.1 == 0))),
  fun s => (!((s.1.1 == 1)) || !((s.2.1 == 1))),
  fun s => (!((s.1.1 == 1)) || !((s.2.1 == 2))),
  fun s => (!((s.1.1 == 1)) || !((s.2.1 == 3))),
  fun s => (!((s.1.1 == 1)) || !((s.2.2 == 0))),
  fun s => (!((s.1.1 == 1)) || !((s.2.2 == 1))),
  fun s => (!((s.1.1 == 1)) || !((s.2.2 == 2))),
  fun s => (!((s.1.1 == 1)) || !((s.2.2 == 3))),
  fun s => (!((s.1.1 == 2)) || !((s.1.1 == 3))),
  fun s => (!((s.1.1 == 2)) || !((s.1.2 == 0))),
  fun s => (!((s.1.1 == 2)) || !((s.1.2 == 1))),
  fun s => (!((s.1.1 == 2)) || !((s.1.2 == 2))),
  fun s => (!((s.1.1 == 2)) || !((s.1.2 == 3))),
  fun s => (!((s.1.1 == 2)) || !((s.2.1 == 0))),
  fun s => (!((s.1.1 == 2)) || !((s.2.1 == 1))),
  fun s => (!((s.1.1 == 2)) || !((s.2.1 == 2))),
  fun s => (!((s.1.1 == 2)) || !((s.2.1 == 3))),
  fun s => (!((s.1.1 == 2)) || !((s.2.2 == 0))),
  fun s => (!((s.1.1 == 2)) || !((s.2.2 == 1))),
  fun s => (!((s.1.1 == 2)) || !((s.2.2 == 2))),
  fun s => (!((s.1.1 == 2)) || !((s.2.2 == 3))),
  fun s => (!((s.1.1 == 3)) || !((s.1.2 == 0))),
  fun s => (!((s.1.1 == 3)) || !((s.1.2 == 1))),
  fun s => (!((s.1.1 == 3)) || !((s.1.2 == 2))),
  fun s => (!((s.1.1 == 3)) || !((s.1.2 == 3))),
  fun s => (!((s.1.1 == 3)) || !((s.2.1 == 0))),
  fun s => (!((s.1.1 == 3)) || !((s.2.1 == 1))),
  fun s => (!((s.1.1 == 3)) || !((s.2.1 == 2))),
  fun s => (!((s.1.1 == 3)) || !((s.2.1 == 3))),
  fun s => (!((s.1.1 == 3)) || !((s.2.2 == 0))),
  fun s => (!((s.1.1 == 3)) || !((s.2.2 == 1))),
  fun s => (!((s.1.1 == 3)) || !((s.2.2 == 2))),
  fun s => (!((s.1.1 == 3)) || !((s.2.2 == 3))),
  fun s => (!((s.1.2 == 0)) || !((s.1.2 == 1))),
  fun s => (!((s.1.2 == 0)) || !((s.1.2 == 2))),
  fun s => (!((s.1.2 == 0)) || !((s.1.2 == 3))),
  fun s => (!((s.1.2 == 0)) || !((s.2.1 == 0))),
  fun s => (!((s.1.2 == 0)) || !((s.2.1 == 1))),
  fun s => (!((s.1.2 == 0)) || !((s.2.1 == 2))),
  fun s => (!((s.1.2 == 0)) || !((s.2.1 == 3))),
  fun s => (!((s.1.2 == 0)) || !((s.2.2 == 0))),
  fun s => (!((s.1.2 == 0)) || !((s.2.2 == 1))),
  fun s => (!((s.1.2 == 0)) || !((s.2.2 == 2))),
  fun s => (!((s.1.2 == 0)) || !((s.2.2 == 3))),
  fun s => (!((s.1.2 == 1)) || !((s.1.2 == 2))),
  fun s => (!((s.1.2 == 1)) || !((s.1.2 == 3))),
  fun s => (!((s.1.2 == 1)) || !((s.2.1 == 0))),
  fun s => (!((s.1.2 == 1)) || !((s.2.1 == 1))),
  fun s => (!((s.1.2 == 1)) || !((s.2.1 == 2))),
  fun s => (!((s.1.2 == 1)) || !((s.2.1 == 3))),
  fun s => (!((s.1.2 == 1)) || !((s.2.2 == 0))),
  fun s => (!((s.1.2 == 1)) || !((s.2.2 == 1))),
  fun s => (!((s.1.2 == 1)) || !((s.2.2 == 2))),
  fun s => (!((s.1.2 == 1)) || !((s.2.2 == 3))),
  fun s => (!((s.1.2 == 2)) || !((s.1.2 == 3))),
  fun s => (!((s.1.2 == 2)) || !((s.2.1 == 0))),
  fun s => (!((s.1.2 == 2)) || !((s.2.1 == 1))),
  fun s => (!((s.1.2 == 2)) || !((s.2.1 == 2))),
  fun s => (!((s.1.2 == 2)) || !((s.2.1 == 3))),
  fun s => (!((s.1.2 == 2)) || !((s.2.2 == 0))),
  fun s => (!((s.1.2 == 2)) || !((s.2.2 == 1))),
  fun s => (!((s.1.2 == 2)) || !((s.2.2 == 2))),
  fun s => (!((s.1.2 == 2)) || !((s.2.2 == 3))),
  fun s => (!((s.1.2 == 3)) || !((s.2.1 == 0))),
  fun s => (!((s.1.2 == 3)) || !((s.2.1 == 1))),
  fun s => (!((s.1.2 == 3)) || !((s.2.1 == 2))),
  fun s => (!((s.1.2 == 3)) || !((s.2.1 == 3))),
  fun s => (!((s.1.2 == 3)) || !((s.2.2 == 0))),
  fun s => (!((s.1.2 == 3)) || !((s.2.2 == 1))),
  fun s => (!((s.1.2 == 3)) || !((s.2.2 == 2))),
  fun s => (!((s.1.2 == 3)) || !((s.2.2 == 3))),
  fun s => (!((s.2.1 == 0)) || !((s.2.1 == 1))),
  fun s => (!((s.2.1 == 0)) || !((s.2.1 == 2))),
  fun s => (!((s.2.1 == 0)) || !((s.2.1 == 3))),
  fun s => (!((s.2.1 == 0)) || !((s.2.2 == 0))),
  fun s => (!((s.2.1 == 0)) || !((s.2.2 == 1))),
  fun s => (!((s.2.1 == 0)) || !((s.2.2 == 2))),
  fun s => (!((s.2.1 == 0)) || !((s.2.2 == 3))),
  fun s => (!((s.2.1 == 1)) || !((s.2.1 == 2))),
  fun s => (!((s.2.1 == 1)) || !((s.2.1 == 3))),
  fun s => (!((s.2.1 == 1)) || !((s.2.2 == 0))),
  fun s => (!((s.2.1 == 1)) || !((s.2.2 == 1))),
  fun s => (!((s.2.1 == 1)) || !((s.2.2 == 2))),
  fun s => (!((s.2.1 == 1)) || !((s.2.2 == 3))),
  fun s => (!((s.2.1 == 2)) || !((s.2.1 == 3))),
  fun s => (!((s.2.1 == 2)) || !((s.2.2 == 0))),
  fun s => (!((s.2.1 == 2)) || !((s.2.2 == 1))),
  fun s => (!((s.2.1 == 2)) || !((s.2.2 == 2))),
  fun s => (!((s.2.1 == 2)) || !((s.2.2 == 3))),
  fun s => (!((s.2.1 == 3)) || !((s.2.2 == 0))),
  fun s => (!((s.2.1 == 3)) || !((s.2.2 == 1))),
  fun s => (!((s.2.1 == 3)) || !((s.2.2 == 2))),
  fun s => (!((s.2.1 == 3)) || !((s.2.2 == 3))),
  fun s => (!((s.2.2 == 0)) || !((s.2.2 == 1))),
  fun s => (!((s.2.2 == 0)) || !((s.2.2 == 2))),
  fun s => (!((s.2.2 == 0)) || !((s.2.2 == 3))),
  fun s => (!((s.2.2 == 1)) || !((s.2.2 == 2))),
  fun s => (!((s.2.2 == 1)) || !((s.2.2 == 3))),
  fun s => (!((s.2.2 == 2)) || !((s.2.2 == 3)))]
end M6
namespace M7
abbrev St := (Nat × Nat) × (Nat × Nat)
def l : Sys Nat := ⟨1, [0,1], fun s u => (1*s+3*u+2)%4⟩
def f (x y u : Nat) := ((u+x+y)%2,(u+1*x)%2)
def h := fork l l [0,1] f
def g := fork h h [0,1] (fun x y u => ((u+x.1+y.2)%2,(u+y.1+x.2)%2))
def pl := Plan.leaf l 4
def ph := Plan.pair pl pl [0,1] f
def tree : Plan St g := Plan.pair ph ph [0,1] (fun x y u => ((u+x.1+y.2)%2,(u+y.1+x.2)%2))
def fuel := budget tree
def out (x : Nat × Nat) := Z.times (Z.mat (x.1%2 == 1)) (Z.mat (x.2%2 == 1))
def p0 (s : St) : Bool := ((Z.times (out s.1) (out s.2)).a == 1)
def p1 (s : St) : Bool := ((out s.1).a == 1)
def p2 (s : St) : Bool := (s.1.1 == 1)
def atoms : List (St → Bool) := [
  fun s => (!((s.1.1 == 0)) || !((s.1.1 == 1))),
  fun s => (!((s.1.1 == 0)) || !((s.1.1 == 2))),
  fun s => (!((s.1.1 == 0)) || !((s.1.1 == 3))),
  fun s => (!((s.1.1 == 0)) || !((s.1.2 == 0))),
  fun s => (!((s.1.1 == 0)) || !((s.1.2 == 1))),
  fun s => (!((s.1.1 == 0)) || !((s.1.2 == 2))),
  fun s => (!((s.1.1 == 0)) || !((s.1.2 == 3))),
  fun s => (!((s.1.1 == 0)) || !((s.2.1 == 0))),
  fun s => (!((s.1.1 == 0)) || !((s.2.1 == 1))),
  fun s => (!((s.1.1 == 0)) || !((s.2.1 == 2))),
  fun s => (!((s.1.1 == 0)) || !((s.2.1 == 3))),
  fun s => (!((s.1.1 == 0)) || !((s.2.2 == 0))),
  fun s => (!((s.1.1 == 0)) || !((s.2.2 == 1))),
  fun s => (!((s.1.1 == 0)) || !((s.2.2 == 2))),
  fun s => (!((s.1.1 == 0)) || !((s.2.2 == 3))),
  fun s => (!((s.1.1 == 1)) || !((s.1.1 == 2))),
  fun s => (!((s.1.1 == 1)) || !((s.1.1 == 3))),
  fun s => (!((s.1.1 == 1)) || !((s.1.2 == 0))),
  fun s => (!((s.1.1 == 1)) || !((s.1.2 == 1))),
  fun s => (!((s.1.1 == 1)) || !((s.1.2 == 2))),
  fun s => (!((s.1.1 == 1)) || !((s.1.2 == 3))),
  fun s => (!((s.1.1 == 1)) || !((s.2.1 == 0))),
  fun s => (!((s.1.1 == 1)) || !((s.2.1 == 1))),
  fun s => (!((s.1.1 == 1)) || !((s.2.1 == 2))),
  fun s => (!((s.1.1 == 1)) || !((s.2.1 == 3))),
  fun s => (!((s.1.1 == 1)) || !((s.2.2 == 0))),
  fun s => (!((s.1.1 == 1)) || !((s.2.2 == 1))),
  fun s => (!((s.1.1 == 1)) || !((s.2.2 == 2))),
  fun s => (!((s.1.1 == 1)) || !((s.2.2 == 3))),
  fun s => (!((s.1.1 == 2)) || !((s.1.1 == 3))),
  fun s => (!((s.1.1 == 2)) || !((s.1.2 == 0))),
  fun s => (!((s.1.1 == 2)) || !((s.1.2 == 1))),
  fun s => (!((s.1.1 == 2)) || !((s.1.2 == 2))),
  fun s => (!((s.1.1 == 2)) || !((s.1.2 == 3))),
  fun s => (!((s.1.1 == 2)) || !((s.2.1 == 0))),
  fun s => (!((s.1.1 == 2)) || !((s.2.1 == 1))),
  fun s => (!((s.1.1 == 2)) || !((s.2.1 == 2))),
  fun s => (!((s.1.1 == 2)) || !((s.2.1 == 3))),
  fun s => (!((s.1.1 == 2)) || !((s.2.2 == 0))),
  fun s => (!((s.1.1 == 2)) || !((s.2.2 == 1))),
  fun s => (!((s.1.1 == 2)) || !((s.2.2 == 2))),
  fun s => (!((s.1.1 == 2)) || !((s.2.2 == 3))),
  fun s => (!((s.1.1 == 3)) || !((s.1.2 == 0))),
  fun s => (!((s.1.1 == 3)) || !((s.1.2 == 1))),
  fun s => (!((s.1.1 == 3)) || !((s.1.2 == 2))),
  fun s => (!((s.1.1 == 3)) || !((s.1.2 == 3))),
  fun s => (!((s.1.1 == 3)) || !((s.2.1 == 0))),
  fun s => (!((s.1.1 == 3)) || !((s.2.1 == 1))),
  fun s => (!((s.1.1 == 3)) || !((s.2.1 == 2))),
  fun s => (!((s.1.1 == 3)) || !((s.2.1 == 3))),
  fun s => (!((s.1.1 == 3)) || !((s.2.2 == 0))),
  fun s => (!((s.1.1 == 3)) || !((s.2.2 == 1))),
  fun s => (!((s.1.1 == 3)) || !((s.2.2 == 2))),
  fun s => (!((s.1.1 == 3)) || !((s.2.2 == 3))),
  fun s => (!((s.1.2 == 0)) || !((s.1.2 == 1))),
  fun s => (!((s.1.2 == 0)) || !((s.1.2 == 2))),
  fun s => (!((s.1.2 == 0)) || !((s.1.2 == 3))),
  fun s => (!((s.1.2 == 0)) || !((s.2.1 == 0))),
  fun s => (!((s.1.2 == 0)) || !((s.2.1 == 1))),
  fun s => (!((s.1.2 == 0)) || !((s.2.1 == 2))),
  fun s => (!((s.1.2 == 0)) || !((s.2.1 == 3))),
  fun s => (!((s.1.2 == 0)) || !((s.2.2 == 0))),
  fun s => (!((s.1.2 == 0)) || !((s.2.2 == 1))),
  fun s => (!((s.1.2 == 0)) || !((s.2.2 == 2))),
  fun s => (!((s.1.2 == 0)) || !((s.2.2 == 3))),
  fun s => (!((s.1.2 == 1)) || !((s.1.2 == 2))),
  fun s => (!((s.1.2 == 1)) || !((s.1.2 == 3))),
  fun s => (!((s.1.2 == 1)) || !((s.2.1 == 0))),
  fun s => (!((s.1.2 == 1)) || !((s.2.1 == 1))),
  fun s => (!((s.1.2 == 1)) || !((s.2.1 == 2))),
  fun s => (!((s.1.2 == 1)) || !((s.2.1 == 3))),
  fun s => (!((s.1.2 == 1)) || !((s.2.2 == 0))),
  fun s => (!((s.1.2 == 1)) || !((s.2.2 == 1))),
  fun s => (!((s.1.2 == 1)) || !((s.2.2 == 2))),
  fun s => (!((s.1.2 == 1)) || !((s.2.2 == 3))),
  fun s => (!((s.1.2 == 2)) || !((s.1.2 == 3))),
  fun s => (!((s.1.2 == 2)) || !((s.2.1 == 0))),
  fun s => (!((s.1.2 == 2)) || !((s.2.1 == 1))),
  fun s => (!((s.1.2 == 2)) || !((s.2.1 == 2))),
  fun s => (!((s.1.2 == 2)) || !((s.2.1 == 3))),
  fun s => (!((s.1.2 == 2)) || !((s.2.2 == 0))),
  fun s => (!((s.1.2 == 2)) || !((s.2.2 == 1))),
  fun s => (!((s.1.2 == 2)) || !((s.2.2 == 2))),
  fun s => (!((s.1.2 == 2)) || !((s.2.2 == 3))),
  fun s => (!((s.1.2 == 3)) || !((s.2.1 == 0))),
  fun s => (!((s.1.2 == 3)) || !((s.2.1 == 1))),
  fun s => (!((s.1.2 == 3)) || !((s.2.1 == 2))),
  fun s => (!((s.1.2 == 3)) || !((s.2.1 == 3))),
  fun s => (!((s.1.2 == 3)) || !((s.2.2 == 0))),
  fun s => (!((s.1.2 == 3)) || !((s.2.2 == 1))),
  fun s => (!((s.1.2 == 3)) || !((s.2.2 == 2))),
  fun s => (!((s.1.2 == 3)) || !((s.2.2 == 3))),
  fun s => (!((s.2.1 == 0)) || !((s.2.1 == 1))),
  fun s => (!((s.2.1 == 0)) || !((s.2.1 == 2))),
  fun s => (!((s.2.1 == 0)) || !((s.2.1 == 3))),
  fun s => (!((s.2.1 == 0)) || !((s.2.2 == 0))),
  fun s => (!((s.2.1 == 0)) || !((s.2.2 == 1))),
  fun s => (!((s.2.1 == 0)) || !((s.2.2 == 2))),
  fun s => (!((s.2.1 == 0)) || !((s.2.2 == 3))),
  fun s => (!((s.2.1 == 1)) || !((s.2.1 == 2))),
  fun s => (!((s.2.1 == 1)) || !((s.2.1 == 3))),
  fun s => (!((s.2.1 == 1)) || !((s.2.2 == 0))),
  fun s => (!((s.2.1 == 1)) || !((s.2.2 == 1))),
  fun s => (!((s.2.1 == 1)) || !((s.2.2 == 2))),
  fun s => (!((s.2.1 == 1)) || !((s.2.2 == 3))),
  fun s => (!((s.2.1 == 2)) || !((s.2.1 == 3))),
  fun s => (!((s.2.1 == 2)) || !((s.2.2 == 0))),
  fun s => (!((s.2.1 == 2)) || !((s.2.2 == 1))),
  fun s => (!((s.2.1 == 2)) || !((s.2.2 == 2))),
  fun s => (!((s.2.1 == 2)) || !((s.2.2 == 3))),
  fun s => (!((s.2.1 == 3)) || !((s.2.2 == 0))),
  fun s => (!((s.2.1 == 3)) || !((s.2.2 == 1))),
  fun s => (!((s.2.1 == 3)) || !((s.2.2 == 2))),
  fun s => (!((s.2.1 == 3)) || !((s.2.2 == 3))),
  fun s => (!((s.2.2 == 0)) || !((s.2.2 == 1))),
  fun s => (!((s.2.2 == 0)) || !((s.2.2 == 2))),
  fun s => (!((s.2.2 == 0)) || !((s.2.2 == 3))),
  fun s => (!((s.2.2 == 1)) || !((s.2.2 == 2))),
  fun s => (!((s.2.2 == 1)) || !((s.2.2 == 3))),
  fun s => (!((s.2.2 == 2)) || !((s.2.2 == 3)))]
end M7
namespace M8
abbrev St := (Nat × Nat) × (Nat × Nat)
def l : Sys Nat := ⟨3, [0,1], fun s u => (1*s+2*u+2)%4⟩
def f (x y u : Nat) := ((u+x+y)%2,(u+1*x)%2)
def h := fork l l [0,1] f
def g := fork h h [0,1] (fun x y u => ((u+x.1+y.2)%2,(u+y.1+x.2)%2))
def pl := Plan.leaf l 4
def ph := Plan.pair pl pl [0,1] f
def tree : Plan St g := Plan.pair ph ph [0,1] (fun x y u => ((u+x.1+y.2)%2,(u+y.1+x.2)%2))
def fuel := budget tree
def out (x : Nat × Nat) := Z.times (Z.mat (x.1%2 == 1)) (Z.mat (x.2%2 == 1))
def p0 (s : St) : Bool := ((Z.times (out s.1) (out s.2)).a == 1)
def p1 (s : St) : Bool := ((out s.1).a == 1)
def p2 (s : St) : Bool := (s.1.1 == 3)
def atoms : List (St → Bool) := [
  fun s => (!((s.1.1 == 0)) || !((s.1.1 == 1))),
  fun s => (!((s.1.1 == 0)) || !((s.1.1 == 2))),
  fun s => (!((s.1.1 == 0)) || !((s.1.1 == 3))),
  fun s => (!((s.1.1 == 0)) || !((s.1.2 == 0))),
  fun s => (!((s.1.1 == 0)) || !((s.1.2 == 1))),
  fun s => (!((s.1.1 == 0)) || !((s.1.2 == 2))),
  fun s => (!((s.1.1 == 0)) || !((s.1.2 == 3))),
  fun s => (!((s.1.1 == 0)) || !((s.2.1 == 0))),
  fun s => (!((s.1.1 == 0)) || !((s.2.1 == 1))),
  fun s => (!((s.1.1 == 0)) || !((s.2.1 == 2))),
  fun s => (!((s.1.1 == 0)) || !((s.2.1 == 3))),
  fun s => (!((s.1.1 == 0)) || !((s.2.2 == 0))),
  fun s => (!((s.1.1 == 0)) || !((s.2.2 == 1))),
  fun s => (!((s.1.1 == 0)) || !((s.2.2 == 2))),
  fun s => (!((s.1.1 == 0)) || !((s.2.2 == 3))),
  fun s => (!((s.1.1 == 1)) || !((s.1.1 == 2))),
  fun s => (!((s.1.1 == 1)) || !((s.1.1 == 3))),
  fun s => (!((s.1.1 == 1)) || !((s.1.2 == 0))),
  fun s => (!((s.1.1 == 1)) || !((s.1.2 == 1))),
  fun s => (!((s.1.1 == 1)) || !((s.1.2 == 2))),
  fun s => (!((s.1.1 == 1)) || !((s.1.2 == 3))),
  fun s => (!((s.1.1 == 1)) || !((s.2.1 == 0))),
  fun s => (!((s.1.1 == 1)) || !((s.2.1 == 1))),
  fun s => (!((s.1.1 == 1)) || !((s.2.1 == 2))),
  fun s => (!((s.1.1 == 1)) || !((s.2.1 == 3))),
  fun s => (!((s.1.1 == 1)) || !((s.2.2 == 0))),
  fun s => (!((s.1.1 == 1)) || !((s.2.2 == 1))),
  fun s => (!((s.1.1 == 1)) || !((s.2.2 == 2))),
  fun s => (!((s.1.1 == 1)) || !((s.2.2 == 3))),
  fun s => (!((s.1.1 == 2)) || !((s.1.1 == 3))),
  fun s => (!((s.1.1 == 2)) || !((s.1.2 == 0))),
  fun s => (!((s.1.1 == 2)) || !((s.1.2 == 1))),
  fun s => (!((s.1.1 == 2)) || !((s.1.2 == 2))),
  fun s => (!((s.1.1 == 2)) || !((s.1.2 == 3))),
  fun s => (!((s.1.1 == 2)) || !((s.2.1 == 0))),
  fun s => (!((s.1.1 == 2)) || !((s.2.1 == 1))),
  fun s => (!((s.1.1 == 2)) || !((s.2.1 == 2))),
  fun s => (!((s.1.1 == 2)) || !((s.2.1 == 3))),
  fun s => (!((s.1.1 == 2)) || !((s.2.2 == 0))),
  fun s => (!((s.1.1 == 2)) || !((s.2.2 == 1))),
  fun s => (!((s.1.1 == 2)) || !((s.2.2 == 2))),
  fun s => (!((s.1.1 == 2)) || !((s.2.2 == 3))),
  fun s => (!((s.1.1 == 3)) || !((s.1.2 == 0))),
  fun s => (!((s.1.1 == 3)) || !((s.1.2 == 1))),
  fun s => (!((s.1.1 == 3)) || !((s.1.2 == 2))),
  fun s => (!((s.1.1 == 3)) || !((s.1.2 == 3))),
  fun s => (!((s.1.1 == 3)) || !((s.2.1 == 0))),
  fun s => (!((s.1.1 == 3)) || !((s.2.1 == 1))),
  fun s => (!((s.1.1 == 3)) || !((s.2.1 == 2))),
  fun s => (!((s.1.1 == 3)) || !((s.2.1 == 3))),
  fun s => (!((s.1.1 == 3)) || !((s.2.2 == 0))),
  fun s => (!((s.1.1 == 3)) || !((s.2.2 == 1))),
  fun s => (!((s.1.1 == 3)) || !((s.2.2 == 2))),
  fun s => (!((s.1.1 == 3)) || !((s.2.2 == 3))),
  fun s => (!((s.1.2 == 0)) || !((s.1.2 == 1))),
  fun s => (!((s.1.2 == 0)) || !((s.1.2 == 2))),
  fun s => (!((s.1.2 == 0)) || !((s.1.2 == 3))),
  fun s => (!((s.1.2 == 0)) || !((s.2.1 == 0))),
  fun s => (!((s.1.2 == 0)) || !((s.2.1 == 1))),
  fun s => (!((s.1.2 == 0)) || !((s.2.1 == 2))),
  fun s => (!((s.1.2 == 0)) || !((s.2.1 == 3))),
  fun s => (!((s.1.2 == 0)) || !((s.2.2 == 0))),
  fun s => (!((s.1.2 == 0)) || !((s.2.2 == 1))),
  fun s => (!((s.1.2 == 0)) || !((s.2.2 == 2))),
  fun s => (!((s.1.2 == 0)) || !((s.2.2 == 3))),
  fun s => (!((s.1.2 == 1)) || !((s.1.2 == 2))),
  fun s => (!((s.1.2 == 1)) || !((s.1.2 == 3))),
  fun s => (!((s.1.2 == 1)) || !((s.2.1 == 0))),
  fun s => (!((s.1.2 == 1)) || !((s.2.1 == 1))),
  fun s => (!((s.1.2 == 1)) || !((s.2.1 == 2))),
  fun s => (!((s.1.2 == 1)) || !((s.2.1 == 3))),
  fun s => (!((s.1.2 == 1)) || !((s.2.2 == 0))),
  fun s => (!((s.1.2 == 1)) || !((s.2.2 == 1))),
  fun s => (!((s.1.2 == 1)) || !((s.2.2 == 2))),
  fun s => (!((s.1.2 == 1)) || !((s.2.2 == 3))),
  fun s => (!((s.1.2 == 2)) || !((s.1.2 == 3))),
  fun s => (!((s.1.2 == 2)) || !((s.2.1 == 0))),
  fun s => (!((s.1.2 == 2)) || !((s.2.1 == 1))),
  fun s => (!((s.1.2 == 2)) || !((s.2.1 == 2))),
  fun s => (!((s.1.2 == 2)) || !((s.2.1 == 3))),
  fun s => (!((s.1.2 == 2)) || !((s.2.2 == 0))),
  fun s => (!((s.1.2 == 2)) || !((s.2.2 == 1))),
  fun s => (!((s.1.2 == 2)) || !((s.2.2 == 2))),
  fun s => (!((s.1.2 == 2)) || !((s.2.2 == 3))),
  fun s => (!((s.1.2 == 3)) || !((s.2.1 == 0))),
  fun s => (!((s.1.2 == 3)) || !((s.2.1 == 1))),
  fun s => (!((s.1.2 == 3)) || !((s.2.1 == 2))),
  fun s => (!((s.1.2 == 3)) || !((s.2.1 == 3))),
  fun s => (!((s.1.2 == 3)) || !((s.2.2 == 0))),
  fun s => (!((s.1.2 == 3)) || !((s.2.2 == 1))),
  fun s => (!((s.1.2 == 3)) || !((s.2.2 == 2))),
  fun s => (!((s.1.2 == 3)) || !((s.2.2 == 3))),
  fun s => (!((s.2.1 == 0)) || !((s.2.1 == 1))),
  fun s => (!((s.2.1 == 0)) || !((s.2.1 == 2))),
  fun s => (!((s.2.1 == 0)) || !((s.2.1 == 3))),
  fun s => (!((s.2.1 == 0)) || !((s.2.2 == 0))),
  fun s => (!((s.2.1 == 0)) || !((s.2.2 == 1))),
  fun s => (!((s.2.1 == 0)) || !((s.2.2 == 2))),
  fun s => (!((s.2.1 == 0)) || !((s.2.2 == 3))),
  fun s => (!((s.2.1 == 1)) || !((s.2.1 == 2))),
  fun s => (!((s.2.1 == 1)) || !((s.2.1 == 3))),
  fun s => (!((s.2.1 == 1)) || !((s.2.2 == 0))),
  fun s => (!((s.2.1 == 1)) || !((s.2.2 == 1))),
  fun s => (!((s.2.1 == 1)) || !((s.2.2 == 2))),
  fun s => (!((s.2.1 == 1)) || !((s.2.2 == 3))),
  fun s => (!((s.2.1 == 2)) || !((s.2.1 == 3))),
  fun s => (!((s.2.1 == 2)) || !((s.2.2 == 0))),
  fun s => (!((s.2.1 == 2)) || !((s.2.2 == 1))),
  fun s => (!((s.2.1 == 2)) || !((s.2.2 == 2))),
  fun s => (!((s.2.1 == 2)) || !((s.2.2 == 3))),
  fun s => (!((s.2.1 == 3)) || !((s.2.2 == 0))),
  fun s => (!((s.2.1 == 3)) || !((s.2.2 == 1))),
  fun s => (!((s.2.1 == 3)) || !((s.2.2 == 2))),
  fun s => (!((s.2.1 == 3)) || !((s.2.2 == 3))),
  fun s => (!((s.2.2 == 0)) || !((s.2.2 == 1))),
  fun s => (!((s.2.2 == 0)) || !((s.2.2 == 2))),
  fun s => (!((s.2.2 == 0)) || !((s.2.2 == 3))),
  fun s => (!((s.2.2 == 1)) || !((s.2.2 == 2))),
  fun s => (!((s.2.2 == 1)) || !((s.2.2 == 3))),
  fun s => (!((s.2.2 == 2)) || !((s.2.2 == 3)))]
end M8
