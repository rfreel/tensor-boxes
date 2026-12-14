import Kernel
import Guesses
open Box
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace T0
theorem stable : Closed box inv := by
  constructor
  · intro k a b c
    simp only [box, inv]
    grind
  · intro k x tag u v h
    cases tag <;> simp only [box, inv, Bool.false_eq_true, ↓reduceIte] at * <;> grind
  · intro k x y h j
    simp only [box, inv] at *
    grind
theorem discovered : Holds box inv := sound box inv stable
theorem infinite (k : Int) :
    Function.Injective (fun a : Int => eval box k (.leaf a 0 0)) := by
  intro a b h
  simp only [eval,box,Prod.mk.injEq] at h
  grind
end T0
namespace T1
theorem stable : Closed box inv := by
  constructor
  · intro k a b c
    simp only [box, inv]
    grind
  · intro k x tag u v h
    cases tag <;> simp only [box, inv, Bool.false_eq_true, ↓reduceIte] at * <;> grind
  · intro k x y h j
    simp only [box, inv] at *
    grind
theorem discovered : Holds box inv := sound box inv stable
theorem infinite (k : Int) :
    Function.Injective (fun a : Int => eval box k (.leaf a 0 0)) := by
  intro a b h
  simp only [eval,box,Prod.mk.injEq] at h
  grind
end T1
namespace T2
theorem stable : Closed box inv := by
  constructor
  · intro k a b c
    simp only [box, inv]
    grind
  · intro k x tag u v h
    cases tag <;> simp only [box, inv, Bool.false_eq_true, ↓reduceIte] at * <;> grind
  · intro k x y h j
    simp only [box, inv] at *
    grind
theorem discovered : Holds box inv := sound box inv stable
theorem infinite (k : Int) :
    Function.Injective (fun a : Int => eval box k (.leaf a 0 0)) := by
  intro a b h
  simp only [eval,box,Prod.mk.injEq] at h
  grind
end T2
namespace T3
theorem stable : Closed box inv := by
  constructor
  · intro k a b c
    simp only [box, inv]
    grind
  · intro k x tag u v h
    cases tag <;> simp only [box, inv, Bool.false_eq_true, ↓reduceIte] at * <;> grind
  · intro k x y h j
    simp only [box, inv] at *
    grind
theorem discovered : Holds box inv := sound box inv stable
theorem infinite (k : Int) :
    Function.Injective (fun a : Int => eval box k (.leaf a 0 0)) := by
  intro a b h
  simp only [eval,box,Prod.mk.injEq] at h
  grind
end T3
