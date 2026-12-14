import Engine
import Inputs
open D
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def beforeDecision (_ : List Char → String) (_ : Nat → Char) (p : Prop) [Decidable p] : Bool :=
  decide p
theorem discharge (p : Prop) [Decidable p]
    (h : beforeDecision String.ofList Char.ofNat p = true) : p := of_decide_eq_true h

namespace M0
def rows : List St := [("idle", "idle", false, false, 0),  ("set", "idle", true, false, 0),  ("idle", "set", false, true, 0),  ("wait", "idle", true, false, 1),  ("set", "set", true, true, 0),  ("idle", "wait", false, true, 0),  ("crit", "idle", true, false, 1),  ("wait", "set", true, true, 1),  ("set", "wait", true, true, 0),  ("idle", "crit", false, true, 0),  ("idle", "idle", false, false, 1),  ("crit", "set", true, true, 1),  ("wait", "wait", true, true, 0),  ("wait", "wait", true, true, 1),  ("set", "crit", true, true, 0),  ("set", "idle", true, false, 1),  ("idle", "set", false, true, 1),  ("crit", "wait", true, true, 0),  ("wait", "crit", true, true, 0),  ("crit", "wait", true, true, 1),  ("wait", "crit", true, true, 1),  ("set", "set", true, true, 1),  ("crit", "crit", true, true, 0),  ("wait", "idle", true, false, 0),  ("idle", "wait", false, true, 1),  ("crit", "crit", true, true, 1),  ("crit", "idle", true, false, 0),  ("wait", "set", true, true, 0),  ("set", "wait", true, true, 1),  ("idle", "crit", false, true, 1),  ("crit", "set", true, true, 0),  ("set", "crit", true, true, 1)]
theorem sealedRows : cert g rows = true := by apply discharge; decide +kernel
theorem exactRows : ∀ x, x ∈ rows ↔ Reach g x := exactCertificate g rows [[], [0], [4], [0, 1], [0, 4], [4, 5], [0, 1, 2], [0, 1, 4], [0, 4, 5], [4, 5, 6], [0, 1, 2, 3], [0, 1, 2, 4], [0, 1, 4, 5], [0, 4, 5, 1], [0, 4, 5, 6], [0, 1, 2, 3, 0], [0, 1, 2, 3, 4], [0, 1, 2, 4, 5], [0, 1, 4, 5, 6], [0, 4, 5, 1, 2], [0, 4, 5, 1, 6], [0, 1, 2, 3, 0, 4], [0, 1, 2, 4, 5, 6], [0, 1, 4, 5, 6, 7], [0, 4, 5, 1, 2, 3], [0, 4, 5, 1, 2, 6], [0, 1, 2, 4, 5, 6, 7], [0, 1, 4, 5, 6, 7, 4], [0, 4, 5, 1, 2, 3, 0], [0, 4, 5, 1, 2, 3, 6], [0, 1, 2, 4, 5, 6, 7, 4], [0, 4, 5, 1, 2, 3, 0, 6]] sealedRows (by apply discharge; decide +kernel)
def learned (s : St) := ([0, 1, 2, 12, 13, 18, 20, 23, 28, 30, 37, 39, 42, 43, 44, 50, 51, 53, 55, 57, 59, 61, 64, 66] : List Nat).all (fun i => (atoms[i]?.getD (fun _ => false)) s)
theorem auxiliary : Safe g learned := certified g learned rows sealedRows (by apply discharge; decide +kernel)
theorem claim0 : ¬ Safe g p0 := witness g p0 [0, 1, 4, 5, 6, 2] (by apply discharge; decide +kernel)
end M0
namespace M1
def rows : List St := [("idle", "idle", false, false, 1),  ("set", "idle", true, false, 1),  ("idle", "set", false, true, 1),  ("wait", "idle", true, false, 1),  ("set", "set", true, true, 1),  ("idle", "wait", false, true, 0),  ("crit", "idle", true, false, 1),  ("wait", "set", true, true, 1),  ("set", "wait", true, true, 0),  ("idle", "crit", false, true, 0),  ("crit", "set", true, true, 1),  ("wait", "wait", true, true, 0),  ("wait", "wait", true, true, 1),  ("set", "crit", true, true, 0),  ("idle", "idle", false, false, 0),  ("crit", "wait", true, true, 0),  ("wait", "crit", true, true, 0),  ("crit", "wait", true, true, 1),  ("wait", "crit", true, true, 1),  ("set", "idle", true, false, 0),  ("idle", "set", false, true, 0),  ("crit", "crit", true, true, 0),  ("wait", "idle", true, false, 0),  ("idle", "wait", false, true, 1),  ("crit", "crit", true, true, 1),  ("set", "set", true, true, 0),  ("crit", "idle", true, false, 0),  ("wait", "set", true, true, 0),  ("set", "wait", true, true, 1),  ("idle", "crit", false, true, 1),  ("crit", "set", true, true, 0),  ("set", "crit", true, true, 1)]
theorem sealedRows : cert g rows = true := by apply discharge; decide +kernel
theorem exactRows : ∀ x, x ∈ rows ↔ Reach g x := exactCertificate g rows [[], [0], [4], [0, 1], [0, 4], [4, 5], [0, 1, 2], [0, 1, 4], [0, 4, 5], [4, 5, 6], [0, 1, 2, 4], [0, 1, 4, 5], [0, 4, 5, 1], [0, 4, 5, 6], [4, 5, 6, 7], [0, 1, 2, 4, 5], [0, 1, 4, 5, 6], [0, 4, 5, 1, 2], [0, 4, 5, 1, 6], [0, 4, 5, 6, 7], [4, 5, 6, 7, 4], [0, 1, 2, 4, 5, 6], [0, 1, 4, 5, 6, 7], [0, 4, 5, 1, 2, 3], [0, 4, 5, 1, 2, 6], [0, 4, 5, 6, 7, 4], [0, 1, 2, 4, 5, 6, 7], [0, 1, 4, 5, 6, 7, 4], [0, 4, 5, 1, 2, 3, 0], [0, 4, 5, 1, 2, 3, 6], [0, 1, 2, 4, 5, 6, 7, 4], [0, 4, 5, 1, 2, 3, 0, 6]] sealedRows (by apply discharge; decide +kernel)
def learned (s : St) := ([0, 1, 2, 12, 13, 18, 20, 23, 28, 30, 37, 39, 42, 43, 44, 50, 51, 53, 55, 57, 59, 61, 64, 66] : List Nat).all (fun i => (atoms[i]?.getD (fun _ => false)) s)
theorem auxiliary : Safe g learned := certified g learned rows sealedRows (by apply discharge; decide +kernel)
theorem claim0 : ¬ Safe g p0 := witness g p0 [0, 1, 4, 5, 6, 2] (by apply discharge; decide +kernel)
end M1
namespace M2
def rows : List St := [("idle", "idle", false, false, 0),  ("set", "idle", true, false, 0),  ("idle", "set", false, true, 0),  ("wait", "idle", true, false, 1),  ("set", "set", true, true, 0),  ("idle", "wait", false, true, 0),  ("crit", "idle", true, false, 1),  ("wait", "set", true, true, 1),  ("set", "wait", true, true, 0),  ("idle", "crit", false, true, 0),  ("idle", "idle", false, false, 1),  ("crit", "set", true, true, 1),  ("wait", "wait", true, true, 0),  ("wait", "wait", true, true, 1),  ("set", "crit", true, true, 0),  ("set", "idle", true, false, 1),  ("idle", "set", false, true, 1),  ("crit", "wait", true, true, 0),  ("wait", "crit", true, true, 1),  ("set", "set", true, true, 1)]
theorem sealedRows : cert g rows = true := by apply discharge; decide +kernel
theorem exactRows : ∀ x, x ∈ rows ↔ Reach g x := exactCertificate g rows [[], [0], [4], [0, 1], [0, 4], [4, 5], [0, 1, 2], [0, 1, 4], [0, 4, 5], [4, 5, 6], [0, 1, 2, 3], [0, 1, 2, 4], [0, 1, 4, 5], [0, 4, 5, 1], [4, 5, 6, 0], [0, 1, 2, 3, 0], [0, 1, 2, 3, 4], [0, 1, 2, 4, 5], [0, 4, 5, 1, 6], [0, 1, 2, 3, 0, 4]] sealedRows (by apply discharge; decide +kernel)
def learned (s : St) := ([0, 1, 2, 12, 13, 16, 18, 20, 23, 25, 26, 27, 28, 30, 35, 36, 37, 39, 42, 43, 44, 50, 51, 53, 55, 57, 59, 61, 64, 66] : List Nat).all (fun i => (atoms[i]?.getD (fun _ => false)) s)
theorem auxiliary : Safe g learned := certified g learned rows sealedRows (by apply discharge; decide +kernel)
theorem claim0 : Safe g p0 := certified g p0 rows sealedRows (by apply discharge; decide +kernel)
theorem claim1 : Safe g p1 := certified g p1 rows sealedRows (by apply discharge; decide +kernel)
theorem claim2 : ¬ Safe g p2 := witness g p2 [0, 1, 2] (by apply discharge; decide +kernel)
end M2
namespace M3
def rows : List St := [("idle", "idle", false, false, 1),  ("set", "idle", true, false, 1),  ("idle", "set", false, true, 1),  ("wait", "idle", true, false, 1),  ("set", "set", true, true, 1),  ("idle", "wait", false, true, 0),  ("crit", "idle", true, false, 1),  ("wait", "set", true, true, 1),  ("set", "wait", true, true, 0),  ("idle", "crit", false, true, 0),  ("crit", "set", true, true, 1),  ("wait", "wait", true, true, 0),  ("wait", "wait", true, true, 1),  ("set", "crit", true, true, 0),  ("idle", "idle", false, false, 0),  ("crit", "wait", true, true, 0),  ("wait", "crit", true, true, 1),  ("set", "idle", true, false, 0),  ("idle", "set", false, true, 0),  ("set", "set", true, true, 0)]
theorem sealedRows : cert g rows = true := by apply discharge; decide +kernel
theorem exactRows : ∀ x, x ∈ rows ↔ Reach g x := exactCertificate g rows [[], [0], [4], [0, 1], [0, 4], [4, 5], [0, 1, 2], [0, 1, 4], [0, 4, 5], [4, 5, 6], [0, 1, 2, 4], [0, 1, 4, 5], [0, 4, 5, 1], [4, 5, 6, 0], [4, 5, 6, 7], [0, 1, 2, 4, 5], [0, 4, 5, 1, 6], [4, 5, 6, 0, 7], [4, 5, 6, 7, 4], [4, 5, 6, 0, 7, 4]] sealedRows (by apply discharge; decide +kernel)
def learned (s : St) := ([0, 1, 2, 12, 13, 16, 18, 20, 23, 25, 26, 27, 28, 30, 35, 36, 37, 39, 42, 43, 44, 50, 51, 53, 55, 57, 59, 61, 64, 66] : List Nat).all (fun i => (atoms[i]?.getD (fun _ => false)) s)
theorem auxiliary : Safe g learned := certified g learned rows sealedRows (by apply discharge; decide +kernel)
theorem claim0 : Safe g p0 := certified g p0 rows sealedRows (by apply discharge; decide +kernel)
theorem claim1 : Safe g p1 := certified g p1 rows sealedRows (by apply discharge; decide +kernel)
theorem claim2 : ¬ Safe g p2 := witness g p2 [0, 1, 2] (by apply discharge; decide +kernel)
end M3
