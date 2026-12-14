import Model
import TensorSpec
open D
namespace M0
abbrev St := String × String × Bool × Bool × Int
def step (s : St) (a : Nat) : St := match a with
  | 0 => if ((decide (s.1 = "idle"))) then ("set", s.2.1, true, s.2.2.2.1, s.2.2.2.2) else s
  | 1 => if ((decide (s.1 = "set"))) then ("wait", s.2.1, s.2.2.1, s.2.2.2.1, (1 : Int)) else s
  | 2 => if ((decide (s.1 = "wait"))) then ("crit", s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2) else s
  | 3 => if ((decide (s.1 = "crit"))) then ("idle", s.2.1, false, s.2.2.2.1, s.2.2.2.2) else s
  | 4 => if ((decide (s.2.1 = "idle"))) then (s.1, "set", s.2.2.1, true, s.2.2.2.2) else s
  | 5 => if ((decide (s.2.1 = "set"))) then (s.1, "wait", s.2.2.1, s.2.2.2.1, (0 : Int)) else s
  | 6 => if ((decide (s.2.1 = "wait"))) then (s.1, "crit", s.2.2.1, s.2.2.2.1, s.2.2.2.2) else s
  | 7 => if ((decide (s.2.1 = "crit"))) then (s.1, "idle", s.2.2.1, false, s.2.2.2.2) else s
  | _ => s
def g : Sys St := ⟨("idle", "idle", false, false, (0 : Int)), [0, 1, 2, 3, 4, 5, 6, 7], step⟩
def fuel := 4096
def p0 (s : St) : Bool := (!(((decide (s.1 = "crit"))) && ((decide (s.2.1 = "crit")))))
def atoms : List (St → Bool) := [
  fun s => (!(((decide (s.1 = "idle")))) || !(((decide (s.1 = "set"))))),
  fun s => (!(((decide (s.1 = "idle")))) || !(((decide (s.1 = "wait"))))),
  fun s => (!(((decide (s.1 = "idle")))) || !(((decide (s.1 = "crit"))))),
  fun s => (!(((decide (s.1 = "idle")))) || !(((decide (s.2.1 = "idle"))))),
  fun s => (!(((decide (s.1 = "idle")))) || !(((decide (s.2.1 = "set"))))),
  fun s => (!(((decide (s.1 = "idle")))) || !(((decide (s.2.1 = "wait"))))),
  fun s => (!(((decide (s.1 = "idle")))) || !(((decide (s.2.1 = "crit"))))),
  fun s => (!(((decide (s.1 = "idle")))) || !((s.1 == "idle"))),
  fun s => (!(((decide (s.1 = "idle")))) || !((s.2.1 == "idle"))),
  fun s => (!(((decide (s.1 = "idle")))) || !((s.2.2.1 == false))),
  fun s => (!(((decide (s.1 = "idle")))) || !((s.2.2.2.1 == false))),
  fun s => (!(((decide (s.1 = "idle")))) || !((s.2.2.2.2 == (0 : Int)))),
  fun s => (!(((decide (s.1 = "set")))) || !(((decide (s.1 = "wait"))))),
  fun s => (!(((decide (s.1 = "set")))) || !(((decide (s.1 = "crit"))))),
  fun s => (!(((decide (s.1 = "set")))) || !(((decide (s.2.1 = "idle"))))),
  fun s => (!(((decide (s.1 = "set")))) || !(((decide (s.2.1 = "set"))))),
  fun s => (!(((decide (s.1 = "set")))) || !(((decide (s.2.1 = "wait"))))),
  fun s => (!(((decide (s.1 = "set")))) || !(((decide (s.2.1 = "crit"))))),
  fun s => (!(((decide (s.1 = "set")))) || !((s.1 == "idle"))),
  fun s => (!(((decide (s.1 = "set")))) || !((s.2.1 == "idle"))),
  fun s => (!(((decide (s.1 = "set")))) || !((s.2.2.1 == false))),
  fun s => (!(((decide (s.1 = "set")))) || !((s.2.2.2.1 == false))),
  fun s => (!(((decide (s.1 = "set")))) || !((s.2.2.2.2 == (0 : Int)))),
  fun s => (!(((decide (s.1 = "wait")))) || !(((decide (s.1 = "crit"))))),
  fun s => (!(((decide (s.1 = "wait")))) || !(((decide (s.2.1 = "idle"))))),
  fun s => (!(((decide (s.1 = "wait")))) || !(((decide (s.2.1 = "set"))))),
  fun s => (!(((decide (s.1 = "wait")))) || !(((decide (s.2.1 = "wait"))))),
  fun s => (!(((decide (s.1 = "wait")))) || !(((decide (s.2.1 = "crit"))))),
  fun s => (!(((decide (s.1 = "wait")))) || !((s.1 == "idle"))),
  fun s => (!(((decide (s.1 = "wait")))) || !((s.2.1 == "idle"))),
  fun s => (!(((decide (s.1 = "wait")))) || !((s.2.2.1 == false))),
  fun s => (!(((decide (s.1 = "wait")))) || !((s.2.2.2.1 == false))),
  fun s => (!(((decide (s.1 = "wait")))) || !((s.2.2.2.2 == (0 : Int)))),
  fun s => (!(((decide (s.1 = "crit")))) || !(((decide (s.2.1 = "idle"))))),
  fun s => (!(((decide (s.1 = "crit")))) || !(((decide (s.2.1 = "set"))))),
  fun s => (!(((decide (s.1 = "crit")))) || !(((decide (s.2.1 = "wait"))))),
  fun s => (!(((decide (s.1 = "crit")))) || !(((decide (s.2.1 = "crit"))))),
  fun s => (!(((decide (s.1 = "crit")))) || !((s.1 == "idle"))),
  fun s => (!(((decide (s.1 = "crit")))) || !((s.2.1 == "idle"))),
  fun s => (!(((decide (s.1 = "crit")))) || !((s.2.2.1 == false))),
  fun s => (!(((decide (s.1 = "crit")))) || !((s.2.2.2.1 == false))),
  fun s => (!(((decide (s.1 = "crit")))) || !((s.2.2.2.2 == (0 : Int)))),
  fun s => (!(((decide (s.2.1 = "idle")))) || !(((decide (s.2.1 = "set"))))),
  fun s => (!(((decide (s.2.1 = "idle")))) || !(((decide (s.2.1 = "wait"))))),
  fun s => (!(((decide (s.2.1 = "idle")))) || !(((decide (s.2.1 = "crit"))))),
  fun s => (!(((decide (s.2.1 = "idle")))) || !((s.1 == "idle"))),
  fun s => (!(((decide (s.2.1 = "idle")))) || !((s.2.1 == "idle"))),
  fun s => (!(((decide (s.2.1 = "idle")))) || !((s.2.2.1 == false))),
  fun s => (!(((decide (s.2.1 = "idle")))) || !((s.2.2.2.1 == false))),
  fun s => (!(((decide (s.2.1 = "idle")))) || !((s.2.2.2.2 == (0 : Int)))),
  fun s => (!(((decide (s.2.1 = "set")))) || !(((decide (s.2.1 = "wait"))))),
  fun s => (!(((decide (s.2.1 = "set")))) || !(((decide (s.2.1 = "crit"))))),
  fun s => (!(((decide (s.2.1 = "set")))) || !((s.1 == "idle"))),
  fun s => (!(((decide (s.2.1 = "set")))) || !((s.2.1 == "idle"))),
  fun s => (!(((decide (s.2.1 = "set")))) || !((s.2.2.1 == false))),
  fun s => (!(((decide (s.2.1 = "set")))) || !((s.2.2.2.1 == false))),
  fun s => (!(((decide (s.2.1 = "set")))) || !((s.2.2.2.2 == (0 : Int)))),
  fun s => (!(((decide (s.2.1 = "wait")))) || !(((decide (s.2.1 = "crit"))))),
  fun s => (!(((decide (s.2.1 = "wait")))) || !((s.1 == "idle"))),
  fun s => (!(((decide (s.2.1 = "wait")))) || !((s.2.1 == "idle"))),
  fun s => (!(((decide (s.2.1 = "wait")))) || !((s.2.2.1 == false))),
  fun s => (!(((decide (s.2.1 = "wait")))) || !((s.2.2.2.1 == false))),
  fun s => (!(((decide (s.2.1 = "wait")))) || !((s.2.2.2.2 == (0 : Int)))),
  fun s => (!(((decide (s.2.1 = "crit")))) || !((s.1 == "idle"))),
  fun s => (!(((decide (s.2.1 = "crit")))) || !((s.2.1 == "idle"))),
  fun s => (!(((decide (s.2.1 = "crit")))) || !((s.2.2.1 == false))),
  fun s => (!(((decide (s.2.1 = "crit")))) || !((s.2.2.2.1 == false))),
  fun s => (!(((decide (s.2.1 = "crit")))) || !((s.2.2.2.2 == (0 : Int)))),
  fun s => (!((s.1 == "idle")) || !((s.2.1 == "idle"))),
  fun s => (!((s.1 == "idle")) || !((s.2.2.1 == false))),
  fun s => (!((s.1 == "idle")) || !((s.2.2.2.1 == false))),
  fun s => (!((s.1 == "idle")) || !((s.2.2.2.2 == (0 : Int)))),
  fun s => (!((s.2.1 == "idle")) || !((s.2.2.1 == false))),
  fun s => (!((s.2.1 == "idle")) || !((s.2.2.2.1 == false))),
  fun s => (!((s.2.1 == "idle")) || !((s.2.2.2.2 == (0 : Int)))),
  fun s => (!((s.2.2.1 == false)) || !((s.2.2.2.1 == false))),
  fun s => (!((s.2.2.1 == false)) || !((s.2.2.2.2 == (0 : Int)))),
  fun s => (!((s.2.2.2.1 == false)) || !((s.2.2.2.2 == (0 : Int))))]
end M0
namespace M1
abbrev St := String × String × Bool × Bool × Int
def step (s : St) (a : Nat) : St := match a with
  | 0 => if ((decide (s.1 = "idle"))) then ("set", s.2.1, true, s.2.2.2.1, s.2.2.2.2) else s
  | 1 => if ((decide (s.1 = "set"))) then ("wait", s.2.1, s.2.2.1, s.2.2.2.1, (1 : Int)) else s
  | 2 => if ((decide (s.1 = "wait"))) then ("crit", s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2) else s
  | 3 => if ((decide (s.1 = "crit"))) then ("idle", s.2.1, false, s.2.2.2.1, s.2.2.2.2) else s
  | 4 => if ((decide (s.2.1 = "idle"))) then (s.1, "set", s.2.2.1, true, s.2.2.2.2) else s
  | 5 => if ((decide (s.2.1 = "set"))) then (s.1, "wait", s.2.2.1, s.2.2.2.1, (0 : Int)) else s
  | 6 => if ((decide (s.2.1 = "wait"))) then (s.1, "crit", s.2.2.1, s.2.2.2.1, s.2.2.2.2) else s
  | 7 => if ((decide (s.2.1 = "crit"))) then (s.1, "idle", s.2.2.1, false, s.2.2.2.2) else s
  | _ => s
def g : Sys St := ⟨("idle", "idle", false, false, (1 : Int)), [0, 1, 2, 3, 4, 5, 6, 7], step⟩
def fuel := 4096
def p0 (s : St) : Bool := (!(((decide (s.1 = "crit"))) && ((decide (s.2.1 = "crit")))))
def atoms : List (St → Bool) := [
  fun s => (!(((decide (s.1 = "idle")))) || !(((decide (s.1 = "set"))))),
  fun s => (!(((decide (s.1 = "idle")))) || !(((decide (s.1 = "wait"))))),
  fun s => (!(((decide (s.1 = "idle")))) || !(((decide (s.1 = "crit"))))),
  fun s => (!(((decide (s.1 = "idle")))) || !(((decide (s.2.1 = "idle"))))),
  fun s => (!(((decide (s.1 = "idle")))) || !(((decide (s.2.1 = "set"))))),
  fun s => (!(((decide (s.1 = "idle")))) || !(((decide (s.2.1 = "wait"))))),
  fun s => (!(((decide (s.1 = "idle")))) || !(((decide (s.2.1 = "crit"))))),
  fun s => (!(((decide (s.1 = "idle")))) || !((s.1 == "idle"))),
  fun s => (!(((decide (s.1 = "idle")))) || !((s.2.1 == "idle"))),
  fun s => (!(((decide (s.1 = "idle")))) || !((s.2.2.1 == false))),
  fun s => (!(((decide (s.1 = "idle")))) || !((s.2.2.2.1 == false))),
  fun s => (!(((decide (s.1 = "idle")))) || !((s.2.2.2.2 == (1 : Int)))),
  fun s => (!(((decide (s.1 = "set")))) || !(((decide (s.1 = "wait"))))),
  fun s => (!(((decide (s.1 = "set")))) || !(((decide (s.1 = "crit"))))),
  fun s => (!(((decide (s.1 = "set")))) || !(((decide (s.2.1 = "idle"))))),
  fun s => (!(((decide (s.1 = "set")))) || !(((decide (s.2.1 = "set"))))),
  fun s => (!(((decide (s.1 = "set")))) || !(((decide (s.2.1 = "wait"))))),
  fun s => (!(((decide (s.1 = "set")))) || !(((decide (s.2.1 = "crit"))))),
  fun s => (!(((decide (s.1 = "set")))) || !((s.1 == "idle"))),
  fun s => (!(((decide (s.1 = "set")))) || !((s.2.1 == "idle"))),
  fun s => (!(((decide (s.1 = "set")))) || !((s.2.2.1 == false))),
  fun s => (!(((decide (s.1 = "set")))) || !((s.2.2.2.1 == false))),
  fun s => (!(((decide (s.1 = "set")))) || !((s.2.2.2.2 == (1 : Int)))),
  fun s => (!(((decide (s.1 = "wait")))) || !(((decide (s.1 = "crit"))))),
  fun s => (!(((decide (s.1 = "wait")))) || !(((decide (s.2.1 = "idle"))))),
  fun s => (!(((decide (s.1 = "wait")))) || !(((decide (s.2.1 = "set"))))),
  fun s => (!(((decide (s.1 = "wait")))) || !(((decide (s.2.1 = "wait"))))),
  fun s => (!(((decide (s.1 = "wait")))) || !(((decide (s.2.1 = "crit"))))),
  fun s => (!(((decide (s.1 = "wait")))) || !((s.1 == "idle"))),
  fun s => (!(((decide (s.1 = "wait")))) || !((s.2.1 == "idle"))),
  fun s => (!(((decide (s.1 = "wait")))) || !((s.2.2.1 == false))),
  fun s => (!(((decide (s.1 = "wait")))) || !((s.2.2.2.1 == false))),
  fun s => (!(((decide (s.1 = "wait")))) || !((s.2.2.2.2 == (1 : Int)))),
  fun s => (!(((decide (s.1 = "crit")))) || !(((decide (s.2.1 = "idle"))))),
  fun s => (!(((decide (s.1 = "crit")))) || !(((decide (s.2.1 = "set"))))),
  fun s => (!(((decide (s.1 = "crit")))) || !(((decide (s.2.1 = "wait"))))),
  fun s => (!(((decide (s.1 = "crit")))) || !(((decide (s.2.1 = "crit"))))),
  fun s => (!(((decide (s.1 = "crit")))) || !((s.1 == "idle"))),
  fun s => (!(((decide (s.1 = "crit")))) || !((s.2.1 == "idle"))),
  fun s => (!(((decide (s.1 = "crit")))) || !((s.2.2.1 == false))),
  fun s => (!(((decide (s.1 = "crit")))) || !((s.2.2.2.1 == false))),
  fun s => (!(((decide (s.1 = "crit")))) || !((s.2.2.2.2 == (1 : Int)))),
  fun s => (!(((decide (s.2.1 = "idle")))) || !(((decide (s.2.1 = "set"))))),
  fun s => (!(((decide (s.2.1 = "idle")))) || !(((decide (s.2.1 = "wait"))))),
  fun s => (!(((decide (s.2.1 = "idle")))) || !(((decide (s.2.1 = "crit"))))),
  fun s => (!(((decide (s.2.1 = "idle")))) || !((s.1 == "idle"))),
  fun s => (!(((decide (s.2.1 = "idle")))) || !((s.2.1 == "idle"))),
  fun s => (!(((decide (s.2.1 = "idle")))) || !((s.2.2.1 == false))),
  fun s => (!(((decide (s.2.1 = "idle")))) || !((s.2.2.2.1 == false))),
  fun s => (!(((decide (s.2.1 = "idle")))) || !((s.2.2.2.2 == (1 : Int)))),
  fun s => (!(((decide (s.2.1 = "set")))) || !(((decide (s.2.1 = "wait"))))),
  fun s => (!(((decide (s.2.1 = "set")))) || !(((decide (s.2.1 = "crit"))))),
  fun s => (!(((decide (s.2.1 = "set")))) || !((s.1 == "idle"))),
  fun s => (!(((decide (s.2.1 = "set")))) || !((s.2.1 == "idle"))),
  fun s => (!(((decide (s.2.1 = "set")))) || !((s.2.2.1 == false))),
  fun s => (!(((decide (s.2.1 = "set")))) || !((s.2.2.2.1 == false))),
  fun s => (!(((decide (s.2.1 = "set")))) || !((s.2.2.2.2 == (1 : Int)))),
  fun s => (!(((decide (s.2.1 = "wait")))) || !(((decide (s.2.1 = "crit"))))),
  fun s => (!(((decide (s.2.1 = "wait")))) || !((s.1 == "idle"))),
  fun s => (!(((decide (s.2.1 = "wait")))) || !((s.2.1 == "idle"))),
  fun s => (!(((decide (s.2.1 = "wait")))) || !((s.2.2.1 == false))),
  fun s => (!(((decide (s.2.1 = "wait")))) || !((s.2.2.2.1 == false))),
  fun s => (!(((decide (s.2.1 = "wait")))) || !((s.2.2.2.2 == (1 : Int)))),
  fun s => (!(((decide (s.2.1 = "crit")))) || !((s.1 == "idle"))),
  fun s => (!(((decide (s.2.1 = "crit")))) || !((s.2.1 == "idle"))),
  fun s => (!(((decide (s.2.1 = "crit")))) || !((s.2.2.1 == false))),
  fun s => (!(((decide (s.2.1 = "crit")))) || !((s.2.2.2.1 == false))),
  fun s => (!(((decide (s.2.1 = "crit")))) || !((s.2.2.2.2 == (1 : Int)))),
  fun s => (!((s.1 == "idle")) || !((s.2.1 == "idle"))),
  fun s => (!((s.1 == "idle")) || !((s.2.2.1 == false))),
  fun s => (!((s.1 == "idle")) || !((s.2.2.2.1 == false))),
  fun s => (!((s.1 == "idle")) || !((s.2.2.2.2 == (1 : Int)))),
  fun s => (!((s.2.1 == "idle")) || !((s.2.2.1 == false))),
  fun s => (!((s.2.1 == "idle")) || !((s.2.2.2.1 == false))),
  fun s => (!((s.2.1 == "idle")) || !((s.2.2.2.2 == (1 : Int)))),
  fun s => (!((s.2.2.1 == false)) || !((s.2.2.2.1 == false))),
  fun s => (!((s.2.2.1 == false)) || !((s.2.2.2.2 == (1 : Int)))),
  fun s => (!((s.2.2.2.1 == false)) || !((s.2.2.2.2 == (1 : Int))))]
end M1
namespace M2
abbrev St := String × String × Bool × Bool × Int
def step (s : St) (a : Nat) : St := match a with
  | 0 => if ((decide (s.1 = "idle"))) then ("set", s.2.1, true, s.2.2.2.1, s.2.2.2.2) else s
  | 1 => if ((decide (s.1 = "set"))) then ("wait", s.2.1, s.2.2.1, s.2.2.2.1, (1 : Int)) else s
  | 2 => if (((decide (s.1 = "wait"))) && ((!s.2.2.2.1) || ((decide (s.2.2.2.2 = (0 : Int)))))) then ("crit", s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2) else s
  | 3 => if ((decide (s.1 = "crit"))) then ("idle", s.2.1, false, s.2.2.2.1, s.2.2.2.2) else s
  | 4 => if ((decide (s.2.1 = "idle"))) then (s.1, "set", s.2.2.1, true, s.2.2.2.2) else s
  | 5 => if ((decide (s.2.1 = "set"))) then (s.1, "wait", s.2.2.1, s.2.2.2.1, (0 : Int)) else s
  | 6 => if (((decide (s.2.1 = "wait"))) && ((!s.2.2.1) || ((decide (s.2.2.2.2 = (1 : Int)))))) then (s.1, "crit", s.2.2.1, s.2.2.2.1, s.2.2.2.2) else s
  | 7 => if ((decide (s.2.1 = "crit"))) then (s.1, "idle", s.2.2.1, false, s.2.2.2.2) else s
  | _ => s
def g : Sys St := ⟨("idle", "idle", false, false, (0 : Int)), [0, 1, 2, 3, 4, 5, 6, 7], step⟩
def fuel := 4096
def p0 (s : St) : Bool := (!(((decide (s.1 = "crit"))) && ((decide (s.2.1 = "crit")))))
def p1 (s : St) : Bool := (((decide (s.1 = "idle"))) || ((decide (s.1 = "set"))) || (((decide (s.1 = "wait"))) && ((!s.2.2.2.1) || ((decide (s.2.2.2.2 = (0 : Int)))))) || ((decide (s.1 = "crit"))) || ((decide (s.2.1 = "idle"))) || ((decide (s.2.1 = "set"))) || (((decide (s.2.1 = "wait"))) && ((!s.2.2.1) || ((decide (s.2.2.2.2 = (1 : Int)))))) || ((decide (s.2.1 = "crit"))) || false)
def p2 (s : St) : Bool := !((decide (s.1 = "crit")))
def atoms : List (St → Bool) := [
  fun s => (!(((decide (s.1 = "idle")))) || !(((decide (s.1 = "set"))))),
  fun s => (!(((decide (s.1 = "idle")))) || !((((decide (s.1 = "wait"))) && ((!s.2.2.2.1) || ((decide (s.2.2.2.2 = (0 : Int)))))))),
  fun s => (!(((decide (s.1 = "idle")))) || !(((decide (s.1 = "crit"))))),
  fun s => (!(((decide (s.1 = "idle")))) || !(((decide (s.2.1 = "idle"))))),
  fun s => (!(((decide (s.1 = "idle")))) || !(((decide (s.2.1 = "set"))))),
  fun s => (!(((decide (s.1 = "idle")))) || !((((decide (s.2.1 = "wait"))) && ((!s.2.2.1) || ((decide (s.2.2.2.2 = (1 : Int)))))))),
  fun s => (!(((decide (s.1 = "idle")))) || !(((decide (s.2.1 = "crit"))))),
  fun s => (!(((decide (s.1 = "idle")))) || !((s.1 == "idle"))),
  fun s => (!(((decide (s.1 = "idle")))) || !((s.2.1 == "idle"))),
  fun s => (!(((decide (s.1 = "idle")))) || !((s.2.2.1 == false))),
  fun s => (!(((decide (s.1 = "idle")))) || !((s.2.2.2.1 == false))),
  fun s => (!(((decide (s.1 = "idle")))) || !((s.2.2.2.2 == (0 : Int)))),
  fun s => (!(((decide (s.1 = "set")))) || !((((decide (s.1 = "wait"))) && ((!s.2.2.2.1) || ((decide (s.2.2.2.2 = (0 : Int)))))))),
  fun s => (!(((decide (s.1 = "set")))) || !(((decide (s.1 = "crit"))))),
  fun s => (!(((decide (s.1 = "set")))) || !(((decide (s.2.1 = "idle"))))),
  fun s => (!(((decide (s.1 = "set")))) || !(((decide (s.2.1 = "set"))))),
  fun s => (!(((decide (s.1 = "set")))) || !((((decide (s.2.1 = "wait"))) && ((!s.2.2.1) || ((decide (s.2.2.2.2 = (1 : Int)))))))),
  fun s => (!(((decide (s.1 = "set")))) || !(((decide (s.2.1 = "crit"))))),
  fun s => (!(((decide (s.1 = "set")))) || !((s.1 == "idle"))),
  fun s => (!(((decide (s.1 = "set")))) || !((s.2.1 == "idle"))),
  fun s => (!(((decide (s.1 = "set")))) || !((s.2.2.1 == false))),
  fun s => (!(((decide (s.1 = "set")))) || !((s.2.2.2.1 == false))),
  fun s => (!(((decide (s.1 = "set")))) || !((s.2.2.2.2 == (0 : Int)))),
  fun s => (!((((decide (s.1 = "wait"))) && ((!s.2.2.2.1) || ((decide (s.2.2.2.2 = (0 : Int))))))) || !(((decide (s.1 = "crit"))))),
  fun s => (!((((decide (s.1 = "wait"))) && ((!s.2.2.2.1) || ((decide (s.2.2.2.2 = (0 : Int))))))) || !(((decide (s.2.1 = "idle"))))),
  fun s => (!((((decide (s.1 = "wait"))) && ((!s.2.2.2.1) || ((decide (s.2.2.2.2 = (0 : Int))))))) || !(((decide (s.2.1 = "set"))))),
  fun s => (!((((decide (s.1 = "wait"))) && ((!s.2.2.2.1) || ((decide (s.2.2.2.2 = (0 : Int))))))) || !((((decide (s.2.1 = "wait"))) && ((!s.2.2.1) || ((decide (s.2.2.2.2 = (1 : Int)))))))),
  fun s => (!((((decide (s.1 = "wait"))) && ((!s.2.2.2.1) || ((decide (s.2.2.2.2 = (0 : Int))))))) || !(((decide (s.2.1 = "crit"))))),
  fun s => (!((((decide (s.1 = "wait"))) && ((!s.2.2.2.1) || ((decide (s.2.2.2.2 = (0 : Int))))))) || !((s.1 == "idle"))),
  fun s => (!((((decide (s.1 = "wait"))) && ((!s.2.2.2.1) || ((decide (s.2.2.2.2 = (0 : Int))))))) || !((s.2.1 == "idle"))),
  fun s => (!((((decide (s.1 = "wait"))) && ((!s.2.2.2.1) || ((decide (s.2.2.2.2 = (0 : Int))))))) || !((s.2.2.1 == false))),
  fun s => (!((((decide (s.1 = "wait"))) && ((!s.2.2.2.1) || ((decide (s.2.2.2.2 = (0 : Int))))))) || !((s.2.2.2.1 == false))),
  fun s => (!((((decide (s.1 = "wait"))) && ((!s.2.2.2.1) || ((decide (s.2.2.2.2 = (0 : Int))))))) || !((s.2.2.2.2 == (0 : Int)))),
  fun s => (!(((decide (s.1 = "crit")))) || !(((decide (s.2.1 = "idle"))))),
  fun s => (!(((decide (s.1 = "crit")))) || !(((decide (s.2.1 = "set"))))),
  fun s => (!(((decide (s.1 = "crit")))) || !((((decide (s.2.1 = "wait"))) && ((!s.2.2.1) || ((decide (s.2.2.2.2 = (1 : Int)))))))),
  fun s => (!(((decide (s.1 = "crit")))) || !(((decide (s.2.1 = "crit"))))),
  fun s => (!(((decide (s.1 = "crit")))) || !((s.1 == "idle"))),
  fun s => (!(((decide (s.1 = "crit")))) || !((s.2.1 == "idle"))),
  fun s => (!(((decide (s.1 = "crit")))) || !((s.2.2.1 == false))),
  fun s => (!(((decide (s.1 = "crit")))) || !((s.2.2.2.1 == false))),
  fun s => (!(((decide (s.1 = "crit")))) || !((s.2.2.2.2 == (0 : Int)))),
  fun s => (!(((decide (s.2.1 = "idle")))) || !(((decide (s.2.1 = "set"))))),
  fun s => (!(((decide (s.2.1 = "idle")))) || !((((decide (s.2.1 = "wait"))) && ((!s.2.2.1) || ((decide (s.2.2.2.2 = (1 : Int)))))))),
  fun s => (!(((decide (s.2.1 = "idle")))) || !(((decide (s.2.1 = "crit"))))),
  fun s => (!(((decide (s.2.1 = "idle")))) || !((s.1 == "idle"))),
  fun s => (!(((decide (s.2.1 = "idle")))) || !((s.2.1 == "idle"))),
  fun s => (!(((decide (s.2.1 = "idle")))) || !((s.2.2.1 == false))),
  fun s => (!(((decide (s.2.1 = "idle")))) || !((s.2.2.2.1 == false))),
  fun s => (!(((decide (s.2.1 = "idle")))) || !((s.2.2.2.2 == (0 : Int)))),
  fun s => (!(((decide (s.2.1 = "set")))) || !((((decide (s.2.1 = "wait"))) && ((!s.2.2.1) || ((decide (s.2.2.2.2 = (1 : Int)))))))),
  fun s => (!(((decide (s.2.1 = "set")))) || !(((decide (s.2.1 = "crit"))))),
  fun s => (!(((decide (s.2.1 = "set")))) || !((s.1 == "idle"))),
  fun s => (!(((decide (s.2.1 = "set")))) || !((s.2.1 == "idle"))),
  fun s => (!(((decide (s.2.1 = "set")))) || !((s.2.2.1 == false))),
  fun s => (!(((decide (s.2.1 = "set")))) || !((s.2.2.2.1 == false))),
  fun s => (!(((decide (s.2.1 = "set")))) || !((s.2.2.2.2 == (0 : Int)))),
  fun s => (!((((decide (s.2.1 = "wait"))) && ((!s.2.2.1) || ((decide (s.2.2.2.2 = (1 : Int))))))) || !(((decide (s.2.1 = "crit"))))),
  fun s => (!((((decide (s.2.1 = "wait"))) && ((!s.2.2.1) || ((decide (s.2.2.2.2 = (1 : Int))))))) || !((s.1 == "idle"))),
  fun s => (!((((decide (s.2.1 = "wait"))) && ((!s.2.2.1) || ((decide (s.2.2.2.2 = (1 : Int))))))) || !((s.2.1 == "idle"))),
  fun s => (!((((decide (s.2.1 = "wait"))) && ((!s.2.2.1) || ((decide (s.2.2.2.2 = (1 : Int))))))) || !((s.2.2.1 == false))),
  fun s => (!((((decide (s.2.1 = "wait"))) && ((!s.2.2.1) || ((decide (s.2.2.2.2 = (1 : Int))))))) || !((s.2.2.2.1 == false))),
  fun s => (!((((decide (s.2.1 = "wait"))) && ((!s.2.2.1) || ((decide (s.2.2.2.2 = (1 : Int))))))) || !((s.2.2.2.2 == (0 : Int)))),
  fun s => (!(((decide (s.2.1 = "crit")))) || !((s.1 == "idle"))),
  fun s => (!(((decide (s.2.1 = "crit")))) || !((s.2.1 == "idle"))),
  fun s => (!(((decide (s.2.1 = "crit")))) || !((s.2.2.1 == false))),
  fun s => (!(((decide (s.2.1 = "crit")))) || !((s.2.2.2.1 == false))),
  fun s => (!(((decide (s.2.1 = "crit")))) || !((s.2.2.2.2 == (0 : Int)))),
  fun s => (!((s.1 == "idle")) || !((s.2.1 == "idle"))),
  fun s => (!((s.1 == "idle")) || !((s.2.2.1 == false))),
  fun s => (!((s.1 == "idle")) || !((s.2.2.2.1 == false))),
  fun s => (!((s.1 == "idle")) || !((s.2.2.2.2 == (0 : Int)))),
  fun s => (!((s.2.1 == "idle")) || !((s.2.2.1 == false))),
  fun s => (!((s.2.1 == "idle")) || !((s.2.2.2.1 == false))),
  fun s => (!((s.2.1 == "idle")) || !((s.2.2.2.2 == (0 : Int)))),
  fun s => (!((s.2.2.1 == false)) || !((s.2.2.2.1 == false))),
  fun s => (!((s.2.2.1 == false)) || !((s.2.2.2.2 == (0 : Int)))),
  fun s => (!((s.2.2.2.1 == false)) || !((s.2.2.2.2 == (0 : Int))))]
end M2
namespace M3
abbrev St := String × String × Bool × Bool × Int
def step (s : St) (a : Nat) : St := match a with
  | 0 => if ((decide (s.1 = "idle"))) then ("set", s.2.1, true, s.2.2.2.1, s.2.2.2.2) else s
  | 1 => if ((decide (s.1 = "set"))) then ("wait", s.2.1, s.2.2.1, s.2.2.2.1, (1 : Int)) else s
  | 2 => if (((decide (s.1 = "wait"))) && ((!s.2.2.2.1) || ((decide (s.2.2.2.2 = (0 : Int)))))) then ("crit", s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2) else s
  | 3 => if ((decide (s.1 = "crit"))) then ("idle", s.2.1, false, s.2.2.2.1, s.2.2.2.2) else s
  | 4 => if ((decide (s.2.1 = "idle"))) then (s.1, "set", s.2.2.1, true, s.2.2.2.2) else s
  | 5 => if ((decide (s.2.1 = "set"))) then (s.1, "wait", s.2.2.1, s.2.2.2.1, (0 : Int)) else s
  | 6 => if (((decide (s.2.1 = "wait"))) && ((!s.2.2.1) || ((decide (s.2.2.2.2 = (1 : Int)))))) then (s.1, "crit", s.2.2.1, s.2.2.2.1, s.2.2.2.2) else s
  | 7 => if ((decide (s.2.1 = "crit"))) then (s.1, "idle", s.2.2.1, false, s.2.2.2.2) else s
  | _ => s
def g : Sys St := ⟨("idle", "idle", false, false, (1 : Int)), [0, 1, 2, 3, 4, 5, 6, 7], step⟩
def fuel := 4096
def p0 (s : St) : Bool := (!(((decide (s.1 = "crit"))) && ((decide (s.2.1 = "crit")))))
def p1 (s : St) : Bool := (((decide (s.1 = "idle"))) || ((decide (s.1 = "set"))) || (((decide (s.1 = "wait"))) && ((!s.2.2.2.1) || ((decide (s.2.2.2.2 = (0 : Int)))))) || ((decide (s.1 = "crit"))) || ((decide (s.2.1 = "idle"))) || ((decide (s.2.1 = "set"))) || (((decide (s.2.1 = "wait"))) && ((!s.2.2.1) || ((decide (s.2.2.2.2 = (1 : Int)))))) || ((decide (s.2.1 = "crit"))) || false)
def p2 (s : St) : Bool := !((decide (s.1 = "crit")))
def atoms : List (St → Bool) := [
  fun s => (!(((decide (s.1 = "idle")))) || !(((decide (s.1 = "set"))))),
  fun s => (!(((decide (s.1 = "idle")))) || !((((decide (s.1 = "wait"))) && ((!s.2.2.2.1) || ((decide (s.2.2.2.2 = (0 : Int)))))))),
  fun s => (!(((decide (s.1 = "idle")))) || !(((decide (s.1 = "crit"))))),
  fun s => (!(((decide (s.1 = "idle")))) || !(((decide (s.2.1 = "idle"))))),
  fun s => (!(((decide (s.1 = "idle")))) || !(((decide (s.2.1 = "set"))))),
  fun s => (!(((decide (s.1 = "idle")))) || !((((decide (s.2.1 = "wait"))) && ((!s.2.2.1) || ((decide (s.2.2.2.2 = (1 : Int)))))))),
  fun s => (!(((decide (s.1 = "idle")))) || !(((decide (s.2.1 = "crit"))))),
  fun s => (!(((decide (s.1 = "idle")))) || !((s.1 == "idle"))),
  fun s => (!(((decide (s.1 = "idle")))) || !((s.2.1 == "idle"))),
  fun s => (!(((decide (s.1 = "idle")))) || !((s.2.2.1 == false))),
  fun s => (!(((decide (s.1 = "idle")))) || !((s.2.2.2.1 == false))),
  fun s => (!(((decide (s.1 = "idle")))) || !((s.2.2.2.2 == (1 : Int)))),
  fun s => (!(((decide (s.1 = "set")))) || !((((decide (s.1 = "wait"))) && ((!s.2.2.2.1) || ((decide (s.2.2.2.2 = (0 : Int)))))))),
  fun s => (!(((decide (s.1 = "set")))) || !(((decide (s.1 = "crit"))))),
  fun s => (!(((decide (s.1 = "set")))) || !(((decide (s.2.1 = "idle"))))),
  fun s => (!(((decide (s.1 = "set")))) || !(((decide (s.2.1 = "set"))))),
  fun s => (!(((decide (s.1 = "set")))) || !((((decide (s.2.1 = "wait"))) && ((!s.2.2.1) || ((decide (s.2.2.2.2 = (1 : Int)))))))),
  fun s => (!(((decide (s.1 = "set")))) || !(((decide (s.2.1 = "crit"))))),
  fun s => (!(((decide (s.1 = "set")))) || !((s.1 == "idle"))),
  fun s => (!(((decide (s.1 = "set")))) || !((s.2.1 == "idle"))),
  fun s => (!(((decide (s.1 = "set")))) || !((s.2.2.1 == false))),
  fun s => (!(((decide (s.1 = "set")))) || !((s.2.2.2.1 == false))),
  fun s => (!(((decide (s.1 = "set")))) || !((s.2.2.2.2 == (1 : Int)))),
  fun s => (!((((decide (s.1 = "wait"))) && ((!s.2.2.2.1) || ((decide (s.2.2.2.2 = (0 : Int))))))) || !(((decide (s.1 = "crit"))))),
  fun s => (!((((decide (s.1 = "wait"))) && ((!s.2.2.2.1) || ((decide (s.2.2.2.2 = (0 : Int))))))) || !(((decide (s.2.1 = "idle"))))),
  fun s => (!((((decide (s.1 = "wait"))) && ((!s.2.2.2.1) || ((decide (s.2.2.2.2 = (0 : Int))))))) || !(((decide (s.2.1 = "set"))))),
  fun s => (!((((decide (s.1 = "wait"))) && ((!s.2.2.2.1) || ((decide (s.2.2.2.2 = (0 : Int))))))) || !((((decide (s.2.1 = "wait"))) && ((!s.2.2.1) || ((decide (s.2.2.2.2 = (1 : Int)))))))),
  fun s => (!((((decide (s.1 = "wait"))) && ((!s.2.2.2.1) || ((decide (s.2.2.2.2 = (0 : Int))))))) || !(((decide (s.2.1 = "crit"))))),
  fun s => (!((((decide (s.1 = "wait"))) && ((!s.2.2.2.1) || ((decide (s.2.2.2.2 = (0 : Int))))))) || !((s.1 == "idle"))),
  fun s => (!((((decide (s.1 = "wait"))) && ((!s.2.2.2.1) || ((decide (s.2.2.2.2 = (0 : Int))))))) || !((s.2.1 == "idle"))),
  fun s => (!((((decide (s.1 = "wait"))) && ((!s.2.2.2.1) || ((decide (s.2.2.2.2 = (0 : Int))))))) || !((s.2.2.1 == false))),
  fun s => (!((((decide (s.1 = "wait"))) && ((!s.2.2.2.1) || ((decide (s.2.2.2.2 = (0 : Int))))))) || !((s.2.2.2.1 == false))),
  fun s => (!((((decide (s.1 = "wait"))) && ((!s.2.2.2.1) || ((decide (s.2.2.2.2 = (0 : Int))))))) || !((s.2.2.2.2 == (1 : Int)))),
  fun s => (!(((decide (s.1 = "crit")))) || !(((decide (s.2.1 = "idle"))))),
  fun s => (!(((decide (s.1 = "crit")))) || !(((decide (s.2.1 = "set"))))),
  fun s => (!(((decide (s.1 = "crit")))) || !((((decide (s.2.1 = "wait"))) && ((!s.2.2.1) || ((decide (s.2.2.2.2 = (1 : Int)))))))),
  fun s => (!(((decide (s.1 = "crit")))) || !(((decide (s.2.1 = "crit"))))),
  fun s => (!(((decide (s.1 = "crit")))) || !((s.1 == "idle"))),
  fun s => (!(((decide (s.1 = "crit")))) || !((s.2.1 == "idle"))),
  fun s => (!(((decide (s.1 = "crit")))) || !((s.2.2.1 == false))),
  fun s => (!(((decide (s.1 = "crit")))) || !((s.2.2.2.1 == false))),
  fun s => (!(((decide (s.1 = "crit")))) || !((s.2.2.2.2 == (1 : Int)))),
  fun s => (!(((decide (s.2.1 = "idle")))) || !(((decide (s.2.1 = "set"))))),
  fun s => (!(((decide (s.2.1 = "idle")))) || !((((decide (s.2.1 = "wait"))) && ((!s.2.2.1) || ((decide (s.2.2.2.2 = (1 : Int)))))))),
  fun s => (!(((decide (s.2.1 = "idle")))) || !(((decide (s.2.1 = "crit"))))),
  fun s => (!(((decide (s.2.1 = "idle")))) || !((s.1 == "idle"))),
  fun s => (!(((decide (s.2.1 = "idle")))) || !((s.2.1 == "idle"))),
  fun s => (!(((decide (s.2.1 = "idle")))) || !((s.2.2.1 == false))),
  fun s => (!(((decide (s.2.1 = "idle")))) || !((s.2.2.2.1 == false))),
  fun s => (!(((decide (s.2.1 = "idle")))) || !((s.2.2.2.2 == (1 : Int)))),
  fun s => (!(((decide (s.2.1 = "set")))) || !((((decide (s.2.1 = "wait"))) && ((!s.2.2.1) || ((decide (s.2.2.2.2 = (1 : Int)))))))),
  fun s => (!(((decide (s.2.1 = "set")))) || !(((decide (s.2.1 = "crit"))))),
  fun s => (!(((decide (s.2.1 = "set")))) || !((s.1 == "idle"))),
  fun s => (!(((decide (s.2.1 = "set")))) || !((s.2.1 == "idle"))),
  fun s => (!(((decide (s.2.1 = "set")))) || !((s.2.2.1 == false))),
  fun s => (!(((decide (s.2.1 = "set")))) || !((s.2.2.2.1 == false))),
  fun s => (!(((decide (s.2.1 = "set")))) || !((s.2.2.2.2 == (1 : Int)))),
  fun s => (!((((decide (s.2.1 = "wait"))) && ((!s.2.2.1) || ((decide (s.2.2.2.2 = (1 : Int))))))) || !(((decide (s.2.1 = "crit"))))),
  fun s => (!((((decide (s.2.1 = "wait"))) && ((!s.2.2.1) || ((decide (s.2.2.2.2 = (1 : Int))))))) || !((s.1 == "idle"))),
  fun s => (!((((decide (s.2.1 = "wait"))) && ((!s.2.2.1) || ((decide (s.2.2.2.2 = (1 : Int))))))) || !((s.2.1 == "idle"))),
  fun s => (!((((decide (s.2.1 = "wait"))) && ((!s.2.2.1) || ((decide (s.2.2.2.2 = (1 : Int))))))) || !((s.2.2.1 == false))),
  fun s => (!((((decide (s.2.1 = "wait"))) && ((!s.2.2.1) || ((decide (s.2.2.2.2 = (1 : Int))))))) || !((s.2.2.2.1 == false))),
  fun s => (!((((decide (s.2.1 = "wait"))) && ((!s.2.2.1) || ((decide (s.2.2.2.2 = (1 : Int))))))) || !((s.2.2.2.2 == (1 : Int)))),
  fun s => (!(((decide (s.2.1 = "crit")))) || !((s.1 == "idle"))),
  fun s => (!(((decide (s.2.1 = "crit")))) || !((s.2.1 == "idle"))),
  fun s => (!(((decide (s.2.1 = "crit")))) || !((s.2.2.1 == false))),
  fun s => (!(((decide (s.2.1 = "crit")))) || !((s.2.2.2.1 == false))),
  fun s => (!(((decide (s.2.1 = "crit")))) || !((s.2.2.2.2 == (1 : Int)))),
  fun s => (!((s.1 == "idle")) || !((s.2.1 == "idle"))),
  fun s => (!((s.1 == "idle")) || !((s.2.2.1 == false))),
  fun s => (!((s.1 == "idle")) || !((s.2.2.2.1 == false))),
  fun s => (!((s.1 == "idle")) || !((s.2.2.2.2 == (1 : Int)))),
  fun s => (!((s.2.1 == "idle")) || !((s.2.2.1 == false))),
  fun s => (!((s.2.1 == "idle")) || !((s.2.2.2.1 == false))),
  fun s => (!((s.2.1 == "idle")) || !((s.2.2.2.2 == (1 : Int)))),
  fun s => (!((s.2.2.1 == false)) || !((s.2.2.2.1 == false))),
  fun s => (!((s.2.2.1 == false)) || !((s.2.2.2.2 == (1 : Int)))),
  fun s => (!((s.2.2.2.1 == false)) || !((s.2.2.2.2 == (1 : Int))))]
end M3
