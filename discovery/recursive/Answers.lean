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
def rows : List St := [0, 1, 2, 3, 4]
theorem sealedRows : cert g rows = true := by apply discharge; decide +kernel
theorem exactRows : ∀ x, x ∈ rows ↔ Reach g x := exactCertificate g rows [[], [0], [0, 0], [0, 0, 0], [0, 0, 0, 0]] sealedRows (by apply discharge; decide +kernel)
def learned (s : St) := ([2] : List Nat).all (fun i => (atoms[i]?.getD (fun _ => false)) s)
theorem auxiliary : Safe g learned := certified g learned rows sealedRows (by apply discharge; decide +kernel)
theorem claim0 : ¬ Safe g p0 := witness g p0 [0, 0, 0, 0] (by apply discharge; decide +kernel)
end M0
namespace M1
def rows : List St := [0, 1, 2, 3]
theorem sealedRows : cert g rows = true := by apply discharge; decide +kernel
theorem exactRows : ∀ x, x ∈ rows ↔ Reach g x := exactCertificate g rows [[], [0], [0, 0], [0, 0, 0]] sealedRows (by apply discharge; decide +kernel)
def learned (s : St) := ([2] : List Nat).all (fun i => (atoms[i]?.getD (fun _ => false)) s)
theorem auxiliary : Safe g learned := certified g learned rows sealedRows (by apply discharge; decide +kernel)
theorem claim0 : Safe g p0 := certified g p0 rows sealedRows (by apply discharge; decide +kernel)
theorem claim1 : ¬ Safe g p1 := witness g p1 [0, 0, 0] (by apply discharge; decide +kernel)
theorem claim2 : Safe g p2 := certified g p2 rows sealedRows (by apply discharge; decide +kernel)
end M1
namespace M2
def rows : List St := [("start", "start", "free", "free"),  ("has_a", "start", "by_p1", "free"),  ("start", "has_b", "free", "by_p2"),  ("has_both", "start", "by_p1", "by_p1"),  ("has_a", "has_b", "by_p1", "by_p2"),  ("start", "has_both", "by_p2", "by_p2")]
theorem sealedRows : cert g rows = true := by apply discharge; decide +kernel
theorem exactRows : ∀ x, x ∈ rows ↔ Reach g x := exactCertificate g rows [[], [0], [3], [0, 1], [0, 3], [3, 4]] sealedRows (by apply discharge; decide +kernel)
def learned (s : St) := ([0, 1, 4, 9, 11, 12, 13, 15, 17, 18, 19, 20, 22, 23, 24, 25, 30, 32, 34, 36, 37, 38] : List Nat).all (fun i => (atoms[i]?.getD (fun _ => false)) s)
theorem auxiliary : Safe g learned := certified g learned rows sealedRows (by apply discharge; decide +kernel)
theorem claim0 : Safe g p0 := certified g p0 rows sealedRows (by apply discharge; decide +kernel)
theorem claim1 : Safe g p1 := certified g p1 rows sealedRows (by apply discharge; decide +kernel)
theorem claim2 : ¬ Safe g p2 := witness g p2 [3, 0] (by apply discharge; decide +kernel)
theorem claim3 : ¬ Safe g p3 := witness g p3 [0, 1] (by apply discharge; decide +kernel)
end M2
namespace M3
def rows : List St := [("start", "start", "free", "free"),  ("has_a", "start", "by_p1", "free"),  ("start", "has_a", "by_p2", "free"),  ("has_both", "start", "by_p1", "by_p1"),  ("start", "has_both", "by_p2", "by_p2")]
theorem sealedRows : cert g rows = true := by apply discharge; decide +kernel
theorem exactRows : ∀ x, x ∈ rows ↔ Reach g x := exactCertificate g rows [[], [0], [3], [0, 1], [3, 4]] sealedRows (by apply discharge; decide +kernel)
def learned (s : St) := ([0, 1, 3, 4, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 22, 23, 24, 25, 30, 32, 33, 36, 37, 38] : List Nat).all (fun i => (atoms[i]?.getD (fun _ => false)) s)
theorem auxiliary : Safe g learned := certified g learned rows sealedRows (by apply discharge; decide +kernel)
theorem claim0 : Safe g p0 := certified g p0 rows sealedRows (by apply discharge; decide +kernel)
theorem claim1 : Safe g p1 := certified g p1 rows sealedRows (by apply discharge; decide +kernel)
end M3
namespace M4
def rows : List St := [("red", "red"), ("green", "red"), ("red", "green"), ("yellow", "red"), ("red", "yellow")]
theorem sealedRows : cert g rows = true := by apply discharge; decide +kernel
theorem exactRows : ∀ x, x ∈ rows ↔ Reach g x := exactCertificate g rows [[], [0], [3], [0, 1], [3, 4]] sealedRows (by apply discharge; decide +kernel)
def learned (s : St) := ([0, 1, 3, 4, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 22, 24, 26] : List Nat).all (fun i => (atoms[i]?.getD (fun _ => false)) s)
theorem auxiliary : Safe g learned := certified g learned rows sealedRows (by apply discharge; decide +kernel)
theorem claim0 : Safe g p0 := certified g p0 rows sealedRows (by apply discharge; decide +kernel)
theorem claim1 : Safe g p1 := certified g p1 rows sealedRows (by apply discharge; decide +kernel)
theorem claim2 : Safe g p2 := certified g p2 rows sealedRows (by apply discharge; decide +kernel)
theorem claim3 : ¬ Safe g p3 := witness g p3 [0] (by apply discharge; decide +kernel)
end M4
namespace M5
def rows : List St := [((0, 0), 0, 0), ((3, 3), 3, 3), ((1, 1), 1, 1), ((2, 2), 2, 2)]
theorem sealedRows : cert g rows = true := by apply discharge; decide +kernel
theorem exactRows : ∀ x, x ∈ rows ↔ Reach g x := exactCertificate g rows [[], [0], [0, 0], [0, 1]] sealedRows (by apply discharge; decide +kernel)
def learned (s : St) := ([0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 13, 14, 15, 16, 17, 19, 20, 21, 23, 24, 25, 27, 28, 29, 30, 31, 33, 34, 35, 37, 38, 39,  41, 42, 43, 44, 46, 47, 48, 50, 51, 52, 54, 55, 56, 58, 59, 60, 62, 63, 64, 65, 66, 67, 69, 70, 71, 73, 74, 75, 76, 77,  79, 80, 81, 83, 84, 85, 86, 88, 89, 90, 92, 93, 94, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 109, 110, 111,  112, 114, 115, 116, 117, 118, 119] : List Nat).all (fun i => (atoms[i]?.getD (fun _ => false)) s)
theorem auxiliary : Safe g learned := certified g learned rows sealedRows (by apply discharge; decide +kernel)
theorem claim0 : Safe g p0 := certified g p0 rows sealedRows (by apply discharge; decide +kernel)
theorem claim1 : Safe g p1 := certified g p1 rows sealedRows (by apply discharge; decide +kernel)
theorem claim2 : ¬ Safe g p2 := witness g p2 [0] (by apply discharge; decide +kernel)
end M5
namespace M6
def rows : List St := [((1, 1), 1, 1),  ((0, 3), 0, 3),  ((3, 0), 3, 0),  ((0, 2), 0, 2),  ((2, 1), 2, 1),  ((1, 0), 1, 0),  ((1, 3), 1, 3),  ((3, 3), 3, 3),  ((2, 0), 2, 0),  ((0, 1), 0, 1),  ((3, 2), 3, 2),  ((1, 2), 1, 2),  ((3, 1), 3, 1),  ((0, 0), 0, 0),  ((2, 3), 2, 3),  ((2, 2), 2, 2)]
theorem sealedRows : cert g rows = true := by apply discharge; decide +kernel
theorem exactRows : ∀ x, x ∈ rows ↔ Reach g x := exactCertificate g rows [[], [0], [1], [0, 1], [1, 0], [1, 1], [0, 1, 0], [1, 0, 0], [1, 0, 1], [1, 1, 0], [0, 1, 0, 1], [1, 0, 0, 1], [1, 0, 1, 0], [1, 1, 0, 1], [0, 1, 0, 1, 0], [0, 1, 0, 1, 0, 1]] sealedRows (by apply discharge; decide +kernel)
def learned (s : St) := ([0, 1, 2, 8, 9, 10, 15, 16, 21, 23, 24, 29, 34, 35, 37, 46, 47, 48, 54, 55, 56, 62, 63, 64, 65, 66, 71, 73, 74, 75, 80,  81, 83, 88, 89, 90, 92, 93, 94, 99, 100, 105, 114, 115, 116, 117, 118, 119] : List Nat).all (fun i => (atoms[i]?.getD (fun _ => false)) s)
theorem auxiliary : Safe g learned := certified g learned rows sealedRows (by apply discharge; decide +kernel)
theorem claim0 : Safe g p0 := certified g p0 rows sealedRows (by apply discharge; decide +kernel)
theorem claim1 : ¬ Safe g p1 := witness g p1 [1] (by apply discharge; decide +kernel)
theorem claim2 : ¬ Safe g p2 := witness g p2 [1] (by apply discharge; decide +kernel)
end M6
namespace M7
def rows : List St := [((1, 1), 1, 1),  ((3, 2), 3, 2),  ((2, 3), 2, 3),  ((1, 0), 1, 0),  ((0, 3), 0, 3),  ((0, 0), 0, 0),  ((3, 1), 3, 1),  ((2, 1), 2, 1),  ((2, 0), 2, 0),  ((2, 2), 2, 2),  ((1, 2), 1, 2),  ((0, 2), 0, 2),  ((3, 3), 3, 3),  ((3, 0), 3, 0),  ((1, 3), 1, 3),  ((0, 1), 0, 1)]
theorem sealedRows : cert g rows = true := by apply discharge; decide +kernel
theorem exactRows : ∀ x, x ∈ rows ↔ Reach g x := exactCertificate g rows [[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [0, 0, 1], [0, 1, 0], [1, 0, 0], [1, 1, 0], [0, 0, 1, 0], [0, 0, 1, 1], [1, 1, 0, 0], [0, 0, 1, 0, 1], [0, 0, 1, 1, 1]] sealedRows (by apply discharge; decide +kernel)
def learned (s : St) := ([0, 1, 2, 8, 9, 10, 15, 16, 21, 23, 24, 29, 34, 35, 37, 46, 47, 48, 54, 55, 56, 62, 63, 64, 65, 66, 71, 73, 74, 75, 80,  81, 83, 88, 89, 90, 92, 93, 94, 99, 100, 105, 114, 115, 116, 117, 118, 119] : List Nat).all (fun i => (atoms[i]?.getD (fun _ => false)) s)
theorem auxiliary : Safe g learned := certified g learned rows sealedRows (by apply discharge; decide +kernel)
theorem claim0 : Safe g p0 := certified g p0 rows sealedRows (by apply discharge; decide +kernel)
theorem claim1 : ¬ Safe g p1 := witness g p1 [1] (by apply discharge; decide +kernel)
theorem claim2 : ¬ Safe g p2 := witness g p2 [1] (by apply discharge; decide +kernel)
end M7
namespace M8
def rows : List St := [((3, 3), 3, 3), ((1, 3), 1, 3), ((3, 1), 3, 1), ((1, 1), 1, 1)]
theorem sealedRows : cert g rows = true := by apply discharge; decide +kernel
theorem exactRows : ∀ x, x ∈ rows ↔ Reach g x := exactCertificate g rows [[], [0], [1], [0, 1]] sealedRows (by apply discharge; decide +kernel)
def learned (s : St) := ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 23, 24, 25, 27, 29, 30, 31, 32, 33, 34, 35, 36,  37, 38, 39, 40, 41, 42, 44, 46, 47, 48, 50, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 71, 73, 74,  75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 105, 106, 107,  108, 109, 110, 112, 114, 115, 116, 117, 118, 119] : List Nat).all (fun i => (atoms[i]?.getD (fun _ => false)) s)
theorem auxiliary : Safe g learned := certified g learned rows sealedRows (by apply discharge; decide +kernel)
theorem claim0 : Safe g p0 := certified g p0 rows sealedRows (by apply discharge; decide +kernel)
theorem claim1 : Safe g p1 := certified g p1 rows sealedRows (by apply discharge; decide +kernel)
theorem claim2 : ¬ Safe g p2 := witness g p2 [0] (by apply discharge; decide +kernel)
end M8
