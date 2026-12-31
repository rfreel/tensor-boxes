import Packed
set_option autoImplicit false
namespace BehaviorRank.Affine

-- An arbitrary finite exact implementation needs at least 2^k states,
-- even if its state enumeration has duplicates or unreachable entries.
theorem states {n a o k : Nat} (s : System n a o) (c : Cert n k a o)
    (ok : Packed.verify s c = true) {R : Type} (alt : Bits n → R)
    (view : R → List (Fin a) → Bits o)
    (correct : ∀ x w, view (alt x) w = Z.trace s.machine x w)
    (space : List R) (coversAlt : ∀ x, alt x ∈ space) : 2^k ≤ space.length := by
  rw [Packed.agree] at ok
  have h := distinct _ (lower s c ok alt view correct)
  have b := count _ space h (by
    intro y hy
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy
    exact coversAlt _)
  rwa [List.length_map, size] at b

namespace Boundary
-- No commands, two raw outputs. A change of basis is a perfect quotient
-- even though its parity coordinate is not an actual normalized reading.
def twist (x : Bits 2) := cons (x 0 ^^ x 1) (fun _ : Fin 1 => x 1)
theorem undo (x : Bits 2) : twist (twist x) = x := by
  funext i
  have split : i = 0 ∨ i = 1 := by decide +revert
  rcases split with rfl | rfl
  · change (x 0 ^^ x 1 ^^ x 1) = x 0
    simp
  · rfl

theorem twistLin : Lin twist := by
  intro x y
  funext i
  cases i using Fin.cases with
  | zero =>
    change ((x 0 ^^ y 0) ^^ (x 1 ^^ y 1)) = ((x 0 ^^ x 1) ^^ (y 0 ^^ y 1))
    simp [Bool.xor_left_comm, Bool.xor_comm]
  | succ => rfl

def src : System 2 0 2 := ⟨encodeMap id, fun i => Fin.elim0 i⟩
def dst : System 2 0 2 := ⟨encodeMap twist, fun i => Fin.elim0 i⟩

theorem minimal : Objectives.B (mul (matrix twist)) (Z.trace src.machine)
    (Z.trace dst.machine) := by
  rw [twistLin.repr]
  have hid : Aff (id : Bits 2 → Bits 2) := fun _ _ _ => rfl
  have ex : Z.Exact src.machine dst.machine twist := by
    constructor
    · intro x
      change (encodeMap twist).eval (twist x) = (encodeMap id).eval x
      rw [twistLin.aff.repr, hid.repr]
      exact undo x
    · exact fun _ i => Fin.elim0 i
  apply BehaviorRank.fromProbes ex (fun y => ⟨_, undo y⟩) [[]]
  intro x y h
  have e : (encodeMap id).eval x = (encodeMap id).eval y := h [] (by simp)
  rw [hid.repr] at e
  exact congrArg twist e

theorem impossible (c : Cert 2 2 0 2) (rows : c.rows = matrix twist) :
    Packed.verify src c = false := by
  cases h : Packed.verify src c with
  | false => rfl
  | true =>
    have probe := ((Packed.verify_iff src c).mp h).2.2.2
    have empty : (c.probes 0).1 = [] := by
      cases (c.probes 0).1 with
      | nil => rfl
      | cons i _ => exact Fin.elim0 i
    have eq (x : Bits 2) : x (c.probes 0).2 = (x 0 ^^ x 1) := by
      have e := congrFun (probe x) 0
      rw [rows, twistLin.repr] at e
      simp only [normalized, add, observe, empty, Z.trace] at e
      have hid : Aff (id : Bits 2 → Bits 2) := fun _ _ _ => rfl
      simp only [src, System.machine, hid.repr, id, zero, Bool.xor_false] at e
      exact e
    have e := eq (fun _ => true)
    contradiction

#print axioms minimal
#print axioms impossible
end Boundary
end BehaviorRank.Affine
