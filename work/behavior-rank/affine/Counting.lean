import AffineCore
set_option autoImplicit false
namespace BehaviorRank.Affine

variable {n k : Nat}

def cube : (d : Nat) → List (Bits d)
  | 0 => [zero]
  | d+1 => (cube d).map (cons false) ++ (cube d).map (cons true)

theorem size (d : Nat) : (cube d).length = 2^d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [cube, ih, Nat.pow_succ, Nat.mul_two]

theorem covers (x : Bits n) : x ∈ cube n := by
  induction n with
  | zero =>
    have e : x = zero := funext fun i => Fin.elim0 i
    simp [cube, e]
  | succ d ih =>
    rw [cube, List.mem_append]
    have h := splitBits x
    cases b : x 0 <;> rw [b] at h
    · exact .inl (List.mem_map.mpr ⟨_, ih (tail x), h⟩)
    · exact .inr (List.mem_map.mpr ⟨_, ih (tail x), h⟩)

theorem distinct {R : Type} (f : Bits n → R) (inj : Function.Injective f) :
    ((cube n).map f).Nodup := by
  induction n with
  | zero => simp [cube]
  | succ n ih =>
    rw [cube, List.map_append, List.map_map, List.map_map]
    have each (b : Bool) : ((cube n).map (f ∘ cons b)).Nodup := by
      apply ih
      intro x y h
      exact congrArg tail (inj h)
    apply List.pairwise_append.mpr
    refine ⟨each _, each _, ?_⟩
    intro x hx y hy eq
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
    have e : false = true := congrFun (inj eq) 0
    contradiction

theorem count {R : Type} (xs ys : List R) (h : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  classical
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, hs⟩ := List.nodup_cons.mp h
    have hy := sub (a := x) (by simp)
    have t := ih (ys.erase x) hs (by
      intro a ha
      have ne : a ≠ x := by intro e; exact hx (e ▸ ha)
      exact (List.mem_erase_of_ne ne).mpr (sub (by simp [ha])))
    rw [List.length_erase_of_mem hy] at t
    have pos := List.length_pos_of_mem hy
    simp only [List.length_cons]
    omega

theorem width {f : Bits k → Bits n} (h : Function.Injective f) : k ≤ n := by
  have e := count _ (cube n) (distinct f h) (fun {_} _ => covers _)
  rw [List.length_map, size, size] at e
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp e

end BehaviorRank.Affine
