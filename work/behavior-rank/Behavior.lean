import Goals
import Solution

set_option autoImplicit false

namespace BehaviorRank

-- The observations used to distinguish codes are actual words of the raw machine.
-- No finite-depth agreement assumption occurs in the result.
theorem fromProbes {A O : Type} {m n : Z.Machine A O} {q : m.S → n.S}
    (commutes : Z.Exact m n q) (onto : Function.Surjective q)
    (words : List (List A))
    (separate : ∀ x y, (∀ w ∈ words, Z.trace m x w = Z.trace m y w) → q x = q y) :
    Objectives.B q (Z.trace m) (Z.trace n) := by
  refine ⟨Z.allWords commutes, onto, fun x y => ⟨?_, ?_⟩⟩
  · intro h w
    rw [← Z.allWords commutes x, ← Z.allWords commutes y, h]
  · exact fun h => separate x y fun w _ => h w

-- The version of core/quotient/demo.py with indices 3j, 3j+1, 3j+2
-- in three lanes. True denotes the swap, false denotes identity.
abbrev Lane := {xs : List Bool // xs.length = 40}
abbrev Raw := Lane × Lane × Lane
abbrev Code := Bool × Bool × Bool

def parity : List Bool → Bool
  | [] => false
  | x :: xs => x ^^ parity xs

def roll : Lane → Lane
  | ⟨[], h⟩ => by simp at h
  | ⟨b :: bs, h⟩ => ⟨bs ++ [b], by simpa using h⟩

theorem lastBit (xs : List Bool) (b : Bool) :
    parity (xs ++ [b]) = (b ^^ parity xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, parity, ih]
    cases b <;> cases x <;> cases parity xs <;> rfl

theorem parityRoll (s : Lane) : parity (roll s).val = parity s.val := by
  rcases s with ⟨_ | ⟨x,xs⟩, h⟩
  · simp at h
  · exact lastBit xs x

def raw : Z.Machine Unit Bool where
  S := Raw
  showAt x := parity x.1.val
  step x _ := (x.2.1, x.2.2, roll x.1)

def compact : Z.Machine Unit Bool where
  S := Code
  showAt q := q.1
  step q _ := (q.2.1,q.2.2,q.1)

def encode (s : Raw) : Code :=
  (parity s.1.val, parity s.2.1.val, parity s.2.2.val)

def lane (b : Bool) : Lane := ⟨b :: List.replicate 39 false, by decide +revert⟩
def realize (q : Code) : Raw := (lane q.1, lane q.2.1, lane q.2.2)

theorem sectionLaw (q : Code) : encode (realize q) = q := by
  have e (b : Bool) : parity (lane b).val = b := by cases b <;> rfl
  simp only [realize, encode, e]

theorem commutes : Z.Exact raw compact encode := by
  constructor
  · intro x
    rfl
  · intro x a
    change (_, _, parity x.1.val) = (_, _, parity (roll x.1).val)
    rw [parityRoll]
    rfl

theorem rotationB : Objectives.B encode (Z.trace raw) (Z.trace compact) := by
  apply fromProbes commutes (fun q => ⟨realize q, sectionLaw q⟩) [[], [()], [(),()]]
  intro x y h
  exact Prod.ext (h [] (by simp))
    (Prod.ext (h [()] (by simp)) (h [(),()] (by simp)))

-- An alternative exact state space must contain a distinct state per triple.
theorem lowerBound {R : Type} (alt : Raw → R) (view : R → List Unit → Bool)
    (correct : ∀ x w, view (alt x) w = Z.trace raw x w) :
    Function.Injective (fun q : Code => alt (realize q)) := by
  intro x y h
  have key := Objectives.separates rotationB alt view correct (realize x) (realize y) h
  rwa [sectionLaw, sectionLaw] at key

#print axioms rotationB
#print axioms lowerBound
end BehaviorRank

namespace BehaviorRank
abbrev Bits (n : Nat) := Fin n → Bool

def next {n : Nat} [NeZero n] (i : Fin n) : Fin n :=
  ⟨(i.val+1)%n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩

def shift {n : Nat} [NeZero n] (x : Bits n) : Bits n := fun i => x (next i)

def orbit (n : Nat) [NeZero n] : Z.Machine Unit Bool where
  S := Bits n
  showAt x := x 0
  step x _ := shift x

theorem readAt {n : Nat} [NeZero n] (x : Bits n) (i : Nat) (hi : i < n) :
    Z.trace (orbit n) x (List.replicate i ()) = x ⟨i,hi⟩ := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    rw [List.replicate_succ]
    change Z.trace (orbit n) (shift x) (List.replicate i ()) = _
    rw [ih (shift x) (by omega)]
    apply congrArg x
    exact Fin.ext (Nat.mod_eq_of_lt hi)

theorem orbitB {n : Nat} [NeZero n] {m : Z.Machine Unit Bool} {f : m.S → Bits n}
    (moves : Z.Exact m (orbit n) f) (onto : Function.Surjective f) :
    Objectives.B f (Z.trace m) (Z.trace (orbit n)) := by
  apply fromProbes moves onto ((List.range n).map (fun i => List.replicate i ()))
  intro x y h
  funext i
  have e := h (List.replicate i.val ())
    (List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩)
  rw [← Z.allWords moves x, ← Z.allWords moves y,
      readAt (f x) i.val i.isLt, readAt (f y) i.val i.isLt] at e
  exact e

theorem singleB : Objectives.B (id : Bits 120 → Bits 120)
    (Z.trace (orbit 120)) (Z.trace (orbit 120)) := by
  exact orbitB (m := orbit 120) (f := id) ⟨fun _ => rfl, fun _ _ => rfl⟩ (fun x => ⟨x,rfl⟩)

def left (i : Fin 60) : Fin 120 := ⟨i.val, by omega⟩
def right (i : Fin 60) : Fin 120 := ⟨i.val + 60, by omega⟩
def pair (x : Bits 120) : Bits 60 := fun i => x (left i) ^^ x (right i)
def paired : Z.Machine Unit Bool where
  S := Bits 120
  showAt x := x 0 ^^ x 60
  step x _ := shift x

theorem pairMoves : Z.Exact paired (orbit 60) pair := by
  constructor
  · intro x
    rfl
  · intro x a
    funext i
    change (x (left (next i)) ^^ x (right (next i))) =
      (x (next (left i)) ^^ x (next (right i)))
    by_cases last : i.val = 59
    · have l : left (next i) = next (right i) := by
        apply Fin.ext
        simp [next, left, right, last]
        decide
      have r : right (next i) = next (left i) := by
        apply Fin.ext
        simp [next, left, right, last]
        decide
      rw [l,r,Bool.xor_comm]
    · have l : left (next i) = next (left i) := by
        apply Fin.ext
        simp only [left,next]
        omega
      have r : right (next i) = next (right i) := by
        apply Fin.ext
        simp only [right,next]
        omega
      rw [l,r]

def fill (y : Bits 60) : Bits 120 :=
  fun i => if h : i.val < 60 then y ⟨i.val,h⟩ else false

theorem pairRealize (y : Bits 60) : pair (fill y) = y := by
  funext i
  have out : ¬ i.val + 60 < 60 := by omega
  simp [pair,fill,left,right,i.isLt,out]

theorem pairB : Objectives.B pair (Z.trace paired) (Z.trace (orbit 60)) :=
  orbitB pairMoves (fun y => ⟨fill y, pairRealize y⟩)

theorem pairLower {R : Type} (alt : Bits 120 → R) (view : R → List Unit → Bool)
    (correct : ∀ x w, view (alt x) w = Z.trace paired x w) :
    Function.Injective (fun y : Bits 60 => alt (fill y)) := by
  intro x y h
  have e := Objectives.separates pairB alt view correct (fill x) (fill y) h
  rwa [pairRealize,pairRealize] at e

#print axioms pairB
#print axioms pairLower
#print axioms singleB
end BehaviorRank
