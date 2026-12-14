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
def rows : List St := [(0, 1, 0),  (1, 1, 1),  (1, 2, 2),  (2, 3, 3),  (3, 5, 0),  (5, 8, 1),  (8, 4, 2),  (4, 3, 3),  (3, 7, 0),  (7, 1, 1),  (1, 8, 2),  (8, 0, 3),  (0, 8, 0),  (8, 8, 1),  (8, 7, 2),  (7, 6, 3),  (6, 4, 0),  (4, 1, 1),  (1, 5, 2),  (5, 6, 3),  (6, 2, 0),  (2, 8, 1),  (8, 1, 2),  (1, 0, 3)]
theorem sealedRows : cert g rows = true := by apply discharge; decide +kernel
theorem exactRows : ∀ x, x ∈ rows ↔ Reach g x := exactCertificate g rows [[], [0], [0, 0], [0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]] sealedRows (by apply discharge; decide +kernel)
def learned (s : St) := ([] : List Nat).all (fun i => (atoms[i]?.getD (fun _ => false)) s)
theorem auxiliary : Safe g learned := certified g learned rows sealedRows (by apply discharge; decide +kernel)
theorem claim0 : Safe g p0 := certified g p0 rows sealedRows (by apply discharge; decide +kernel)
theorem claim1 : Safe g p1 := certified g p1 rows sealedRows (by apply discharge; decide +kernel)
theorem claim2 : Safe g p2 := certified g p2 rows sealedRows (by apply discharge; decide +kernel)
end M0
namespace M1
def rows : List St := [(0, 1, 0),  (1, 1, 1),  (1, 2, 2),  (2, 3, 3),  (3, 5, 0),  (5, 0, 1),  (0, 5, 2),  (5, 5, 3),  (5, 2, 0),  (2, 7, 1),  (7, 1, 2),  (1, 0, 3)]
theorem sealedRows : cert g rows = true := by apply discharge; decide +kernel
theorem exactRows : ∀ x, x ∈ rows ↔ Reach g x := exactCertificate g rows [[], [0], [0, 0], [0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]] sealedRows (by apply discharge; decide +kernel)
def learned (s : St) := ([] : List Nat).all (fun i => (atoms[i]?.getD (fun _ => false)) s)
theorem auxiliary : Safe g learned := certified g learned rows sealedRows (by apply discharge; decide +kernel)
theorem claim0 : Safe g p0 := certified g p0 rows sealedRows (by apply discharge; decide +kernel)
theorem claim1 : ¬ Safe g p1 := witness g p1 [0, 0, 0, 0, 0, 0] (by apply discharge; decide +kernel)
theorem claim2 : Safe g p2 := certified g p2 rows sealedRows (by apply discharge; decide +kernel)
end M1
namespace M2
def rows : List St := [(0, 1), (3, 4), (4, 3), (1, 2), (1, 0), (2, 1), (4, 0), (3, 2), (0, 4), (2, 3)]
theorem sealedRows : cert g rows = true := by apply discharge; decide +kernel
theorem exactRows : ∀ x, x ∈ rows ↔ Reach g x := exactCertificate g rows [[], [0], [1], [0, 0], [0, 1], [1, 0], [0, 0, 0], [0, 0, 1], [1, 0, 0], [1, 0, 1]] sealedRows (by apply discharge; decide +kernel)
def learned (s : St) := ([] : List Nat).all (fun i => (atoms[i]?.getD (fun _ => false)) s)
theorem auxiliary : Safe g learned := certified g learned rows sealedRows (by apply discharge; decide +kernel)
theorem claim0 : Safe g p0 := certified g p0 rows sealedRows (by apply discharge; decide +kernel)
theorem claim1 : ¬ Safe g p1 := witness g p1 [1] (by apply discharge; decide +kernel)
theorem claim2 : ¬ Safe g p2 := witness g p2 [1, 0] (by apply discharge; decide +kernel)
theorem claim3 : ¬ Safe g p3 := witness g p3 [1] (by apply discharge; decide +kernel)
end M2
namespace M3
def rows : List St := [(0, 1),  (8, 0),  (8, 7),  (7, 8),  (0, 8),  (7, 6),  (6, 7),  (1, 0),  (6, 5),  (1, 2),  (5, 6),  (2, 1),  (5, 4),  (2, 3),  (4, 5),  (3, 2),  (4, 3),  (3, 4)]
theorem sealedRows : cert g rows = true := by apply discharge; decide +kernel
theorem exactRows : ∀ x, x ∈ rows ↔ Reach g x := exactCertificate g rows [[], [0], [1], [0, 0], [0, 1], [1, 0], [0, 0, 0], [0, 0, 1], [1, 0, 0], [1, 0, 1], [0, 0, 0, 0], [0, 0, 0, 1], [1, 0, 0, 0], [1, 0, 0, 1], [0, 0, 0, 0, 0], [0, 0, 0, 0, 1], [1, 0, 0, 0, 0], [1, 0, 0, 0, 1]] sealedRows (by apply discharge; decide +kernel)
def learned (s : St) := ([] : List Nat).all (fun i => (atoms[i]?.getD (fun _ => false)) s)
theorem auxiliary : Safe g learned := certified g learned rows sealedRows (by apply discharge; decide +kernel)
theorem claim0 : Safe g p0 := certified g p0 rows sealedRows (by apply discharge; decide +kernel)
theorem claim1 : ¬ Safe g p1 := witness g p1 [1] (by apply discharge; decide +kernel)
theorem claim2 : ¬ Safe g p2 := witness g p2 [0, 0, 0, 1] (by apply discharge; decide +kernel)
theorem claim3 : ¬ Safe g p3 := witness g p3 [1] (by apply discharge; decide +kernel)
end M3
namespace M4
def rows : List St := [(5, 0, 0), (3, 1, 1), (1, 2, 2), (2, 0, 3), (2, 3, 0), (0, 1, 4), (0, 4, 1)]
theorem sealedRows : cert g rows = true := by apply discharge; decide +kernel
theorem exactRows : ∀ x, x ∈ rows ↔ Reach g x := exactCertificate g rows [[], [0], [0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 1, 0], [0, 0, 2, 0]] sealedRows (by apply discharge; decide +kernel)
def learned (s : St) := ([6, 7, 9, 11] : List Nat).all (fun i => (atoms[i]?.getD (fun _ => false)) s)
theorem auxiliary : Safe g learned := certified g learned rows sealedRows (by apply discharge; decide +kernel)
theorem claim0 : Safe g p0 := certified g p0 rows sealedRows (by apply discharge; decide +kernel)
theorem claim1 : ¬ Safe g p1 := witness g p1 [0, 0, 1, 0] (by apply discharge; decide +kernel)
theorem claim2 : Safe g p2 := certified g p2 rows sealedRows (by apply discharge; decide +kernel)
theorem claim3 : Safe g p3 := certified g p3 rows sealedRows (by apply discharge; decide +kernel)
end M4
namespace M5
def rows : List St := [(3, 1, 0), (1, 2, 1), (2, 0, 2), (0, 1, 3)]
theorem sealedRows : cert g rows = true := by apply discharge; decide +kernel
theorem exactRows : ∀ x, x ∈ rows ↔ Reach g x := exactCertificate g rows [[], [0], [0, 1], [0, 1, 0]] sealedRows (by apply discharge; decide +kernel)
def learned (s : St) := ([0, 5, 6, 7, 8, 9, 11] : List Nat).all (fun i => (atoms[i]?.getD (fun _ => false)) s)
theorem auxiliary : Safe g learned := certified g learned rows sealedRows (by apply discharge; decide +kernel)
theorem claim0 : Safe g p0 := certified g p0 rows sealedRows (by apply discharge; decide +kernel)
theorem claim1 : ¬ Safe g p1 := witness g p1 [0, 1, 0] (by apply discharge; decide +kernel)
theorem claim2 : Safe g p2 := certified g p2 rows sealedRows (by apply discharge; decide +kernel)
theorem claim3 : Safe g p3 := certified g p3 rows sealedRows (by apply discharge; decide +kernel)
end M5
