import Kernel
import Guesses
open Box
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
namespace T0

def push (k : Int) (x : St) : St := ((((-x.1) + x.2.1) + 2), (x.1 + x.2.2), ((-k) + x.1))
def pull (k : Int) (x : St) : St := ((k + x.2.2), (((k + x.1) + x.2.2) - 2), (((-k) + x.2.1) - x.2.2))
def localInv (k : Int) (x : St) : Prop := (((((-k) * (x.2.2 ^ 2)) + (x.1 ^ 2)) - x.2.1) - (x.2.2 ^ 2)) = 0
def localBox : Law St where
  base k a b c := (a, (a ^ 2), 0)
  step k x tag u v := if tag then (((((k * u) * x.2.2) + (u * x.2.2)) + x.1), (((((-k) * (u ^ 2)) * x.2.1) - ((u ^ 2) * x.2.1)) + x.2.1), ((u * x.1) + x.2.2)) else ((((k * x.2.2) + (v * x.1)) + x.2.2), ((((-k) * x.2.1) + ((v ^ 2) * x.2.1)) - x.2.1), ((v * x.2.2) + x.1))
  fuse k x y := (((((k * x.2.2) * y.2.2) + (x.1 * y.1)) + (x.2.2 * y.2.2)), (x.2.1 * y.2.1), ((x.1 * y.2.2) + (x.2.2 * y.1)))
theorem undo (k : Int) (x : St) : push k (pull k x) = x := by
  simp only [push,pull]
  apply Prod.ext <;> grind
theorem form (k : Int) (x : St) : inv k (push k x) ↔ localInv k x := by
  simp only [inv,localInv,push]
  constructor <;> intro h <;> grind
theorem leafMap (k a b c : Int) :
    box.base k a b c = push k (localBox.base k a b c) := by
  simp only [box,push,localBox,Prod.mk.injEq]
  grind (splits := 0)
theorem stepMap (k : Int) (x : St) (t : Bool) (u v : Int) :
    box.step k (push k x) t u v = push k (localBox.step k x t u v) := by
  cases t <;> simp only [box,push,localBox,Prod.mk.injEq,Bool.false_eq_true,↓reduceIte] <;> grind (splits := 0)
theorem forkMap (k : Int) (x y : St) :
    box.fuse k (push k x) (push k y) = push k (localBox.fuse k x y) := by
  simp only [box,push,localBox,Prod.mk.injEq]
  grind (splits := 0)
theorem localClosed : Closed localBox localInv := by
  constructor
  · intro k a b c
    simp only [localBox,localInv] <;> grind (splits := 0)
  · intro k x tag u v h
    cases tag <;> simp only [localBox,localInv,Bool.false_eq_true,↓reduceIte] at * <;> grind (splits := 0)
  · intro k x y h j
    simp only [localBox,localInv] at *
    grind (splits := 0)
theorem stable : Closed box inv := by
  constructor
  · intro k a b c
    rw [leafMap,form]
    exact localClosed.base _ _ _ _
  · intro k x tag u v h
    rw [← undo k x] at h ⊢
    rw [stepMap,form]
    exact localClosed.step _ _ _ _ _ ((form _ _).mp h)
  · intro k x y h j
    rw [← undo k x] at h ⊢
    rw [← undo k y] at j ⊢
    rw [forkMap,form]
    exact localClosed.fuse _ _ _ ((form _ _).mp h) ((form _ _).mp j)
theorem discovered : Holds box inv := sound box inv stable
theorem infinite (k : Int) :
    Function.Injective (fun a : Int => eval box k (.leaf a 0 0)) := by
  intro a b h
  simp only [eval,box,Prod.mk.injEq] at h
  grind
end T0
namespace T1

def push (k : Int) (x : St) : St := ((((-x.1) + x.2.2.2.2) + 2), x.2.2.1, ((-x.2.2.1) + x.2.2.2.1), ((-k) + x.1), x.2.1)
def pull (k : Int) (x : St) : St := ((k + x.2.2.2.1), x.2.2.2.2, x.2.1, (x.2.1 + x.2.2.1), (((k + x.1) + x.2.2.2.1) - 2))
def localInv (k : Int) (x : St) : Prop := (((-x.1) * x.2.1) + x.2.2.2.1) = 0 ∧
    ((-(x.1 ^ 2)) + x.2.2.1) = 0 ∧
    ((x.2.1 ^ 2) - x.2.2.2.2) = 0
def localBox : Law St where
  base k a b c := (a, b, (a ^ 2), (a * b), (b ^ 2))
  step k x tag u v := if tag then ((u + x.1), (v + x.2.1), (((u ^ 2) + ((2 * u) * x.1)) + x.2.2.1), ((((u * v) + (u * x.2.1)) + (v * x.1)) + x.2.2.2.1), (((v ^ 2) + ((2 * v) * x.2.1)) + x.2.2.2.2)) else ((x.1 - x.2.1), x.2.1, ((x.2.2.1 - (2 * x.2.2.2.1)) + x.2.2.2.2), (x.2.2.2.1 - x.2.2.2.2), x.2.2.2.2)
  fuse k x y := ((x.1 + y.1), (x.2.1 + y.2.1), ((((2 * x.1) * y.1) + x.2.2.1) + y.2.2.1), ((((x.1 * y.2.1) + (x.2.1 * y.1)) + x.2.2.2.1) + y.2.2.2.1), ((((2 * x.2.1) * y.2.1) + x.2.2.2.2) + y.2.2.2.2))
theorem undo (k : Int) (x : St) : push k (pull k x) = x := by
  simp only [push,pull]
  apply Prod.ext <;> grind
theorem form (k : Int) (x : St) : inv k (push k x) ↔ localInv k x := by
  simp only [inv,localInv,push]
  constructor <;> intro h <;> grind
theorem leafMap (k a b c : Int) :
    box.base k a b c = push k (localBox.base k a b c) := by
  simp only [box,push,localBox,Prod.mk.injEq]
  grind (splits := 0)
theorem stepMap (k : Int) (x : St) (t : Bool) (u v : Int) :
    box.step k (push k x) t u v = push k (localBox.step k x t u v) := by
  cases t <;> simp only [box,push,localBox,Prod.mk.injEq,Bool.false_eq_true,↓reduceIte] <;> grind (splits := 0)
theorem forkMap (k : Int) (x y : St) :
    box.fuse k (push k x) (push k y) = push k (localBox.fuse k x y) := by
  simp only [box,push,localBox,Prod.mk.injEq]
  grind (splits := 0)
theorem localClosed : Closed localBox localInv := by
  constructor
  · intro k a b c
    simp only [localBox,localInv] <;> grind (splits := 0)
  · intro k x tag u v h
    cases tag <;> simp only [localBox,localInv,Bool.false_eq_true,↓reduceIte] at * <;> grind (splits := 0)
  · intro k x y h j
    simp only [localBox,localInv] at *
    grind (splits := 0)
theorem stable : Closed box inv := by
  constructor
  · intro k a b c
    rw [leafMap,form]
    exact localClosed.base _ _ _ _
  · intro k x tag u v h
    rw [← undo k x] at h ⊢
    rw [stepMap,form]
    exact localClosed.step _ _ _ _ _ ((form _ _).mp h)
  · intro k x y h j
    rw [← undo k x] at h ⊢
    rw [← undo k y] at j ⊢
    rw [forkMap,form]
    exact localClosed.fuse _ _ _ ((form _ _).mp h) ((form _ _).mp j)
theorem discovered : Holds box inv := sound box inv stable
theorem infinite (k : Int) :
    Function.Injective (fun a : Int => eval box k (.leaf a 0 0)) := by
  intro a b h
  simp only [eval,box,Prod.mk.injEq] at h
  grind
end T1
namespace T2

def push (k : Int) (x : St) : St := (((-k) + x.2.1), ((x.1 - x.2.1) - 1), x.2.2)
def pull (k : Int) (x : St) : St := ((((k + x.1) + x.2.1) + 1), (k + x.1), x.2.2)
def localInv (k : Int) (x : St) : Prop := (((((x.1 ^ 3) + ((4 * (x.1 ^ 2)) * x.2.2)) + ((6 * x.1) * (x.2.2 ^ 2))) - x.2.1) + (4 * (x.2.2 ^ 3))) = 0
def localBox : Law St where
  base k a b c := (a, (a ^ 3), 0)
  step k x tag u v := if tag then (((u - v) + x.1), (((((((((((((((((u ^ 3) + ((u ^ 2) * v)) + ((3 * (u ^ 2)) * x.1)) + ((4 * (u ^ 2)) * x.2.2)) + (u * (v ^ 2))) + (((2 * u) * v) * x.1)) + (((4 * u) * v) * x.2.2)) + ((3 * u) * (x.1 ^ 2))) + (((8 * u) * x.1) * x.2.2)) + ((6 * u) * (x.2.2 ^ 2))) + (v ^ 3)) + ((v ^ 2) * x.1)) + ((4 * (v ^ 2)) * x.2.2)) + (v * (x.1 ^ 2))) + (((4 * v) * x.1) * x.2.2)) + ((6 * v) * (x.2.2 ^ 2))) + x.2.1), (v + x.2.2)) else ((-x.1), (-x.2.1), (-x.2.2))
  fuse k x y := ((x.1 + y.1), (((((((((((((((3 * (x.1 ^ 2)) * y.1) + ((4 * (x.1 ^ 2)) * y.2.2)) + (((8 * x.1) * x.2.2) * y.1)) + (((12 * x.1) * x.2.2) * y.2.2)) + ((3 * x.1) * (y.1 ^ 2))) + (((8 * x.1) * y.1) * y.2.2)) + ((6 * x.1) * (y.2.2 ^ 2))) + x.2.1) + ((6 * (x.2.2 ^ 2)) * y.1)) + ((12 * (x.2.2 ^ 2)) * y.2.2)) + ((4 * x.2.2) * (y.1 ^ 2))) + (((12 * x.2.2) * y.1) * y.2.2)) + ((12 * x.2.2) * (y.2.2 ^ 2))) + y.2.1), (x.2.2 + y.2.2))
theorem undo (k : Int) (x : St) : push k (pull k x) = x := by
  simp only [push,pull]
  apply Prod.ext <;> grind
theorem form (k : Int) (x : St) : inv k (push k x) ↔ localInv k x := by
  simp only [inv,localInv,push]
  constructor <;> intro h <;> grind
theorem leafMap (k a b c : Int) :
    box.base k a b c = push k (localBox.base k a b c) := by
  simp only [box,push,localBox,Prod.mk.injEq]
  grind (splits := 0)
theorem stepMap (k : Int) (x : St) (t : Bool) (u v : Int) :
    box.step k (push k x) t u v = push k (localBox.step k x t u v) := by
  cases t <;> simp only [box,push,localBox,Prod.mk.injEq,Bool.false_eq_true,↓reduceIte] <;> grind (splits := 0)
theorem forkMap (k : Int) (x y : St) :
    box.fuse k (push k x) (push k y) = push k (localBox.fuse k x y) := by
  simp only [box,push,localBox,Prod.mk.injEq]
  grind (splits := 0)
theorem localClosed : Closed localBox localInv := by
  constructor
  · intro k a b c
    simp only [localBox,localInv] <;> grind (splits := 0)
  · intro k x tag u v h
    cases tag <;> simp only [localBox,localInv,Bool.false_eq_true,↓reduceIte] at * <;> grind (splits := 0)
  · intro k x y h j
    simp only [localBox,localInv] at *
    grind (splits := 0)
theorem stable : Closed box inv := by
  constructor
  · intro k a b c
    rw [leafMap,form]
    exact localClosed.base _ _ _ _
  · intro k x tag u v h
    rw [← undo k x] at h ⊢
    rw [stepMap,form]
    exact localClosed.step _ _ _ _ _ ((form _ _).mp h)
  · intro k x y h j
    rw [← undo k x] at h ⊢
    rw [← undo k y] at j ⊢
    rw [forkMap,form]
    exact localClosed.fuse _ _ _ ((form _ _).mp h) ((form _ _).mp j)
theorem discovered : Holds box inv := sound box inv stable
theorem infinite (k : Int) :
    Function.Injective (fun a : Int => eval box k (.leaf a 0 0)) := by
  intro a b h
  simp only [eval,box,Prod.mk.injEq] at h
  grind
end T2
namespace T3

def push (k : Int) (x : St) : St := ((((-k) + x.2.1) + x.2.2.1), ((x.1 - x.2.2.1) + x.2.2.2), ((x.1 - x.2.1) - 2), ((2 * x.2.1) + x.2.2.1))
def pull (k : Int) (x : St) : St := ((((((-k) - x.1) + x.2.2.1) + x.2.2.2) + 2), (((-k) - x.1) + x.2.2.2), (((2 * k) + (2 * x.1)) - x.2.2.2), ((((((3 * k) + (3 * x.1)) + x.2.1) - x.2.2.1) - (2 * x.2.2.2)) - 2))
def localInv (k : Int) (x : St) : Prop := ((3 * x.2.2.1) - (2 * x.2.2.2)) = 0 ∧
    ((2 * x.2.2.1) - x.2.2.2) = 0
def localBox : Law St where
  base k a b c := (a, b, 0, 0)
  step k x tag u v := if tag then ((((((-u) * x.2.2.1) + x.2.1) - x.2.2.1) + x.2.2.2), ((((u * x.2.1) + x.1) - x.2.2.1) + x.2.2.2), (((u * x.2.2.1) + (2 * x.2.2.1)) - x.2.2.2), ((((2 * u) * x.2.2.1) + (3 * x.2.2.1)) - (2 * x.2.2.2))) else ((((v * x.2.1) + (v * x.2.2.1)) + x.1), x.2.1, x.2.2.1, (((-v) * x.2.2.1) + x.2.2.2))
  fuse k x y := ((((((((x.1 * y.1) - (x.2.1 * y.2.1)) - ((3 * x.2.1) * y.2.2.1)) + (x.2.1 * y.2.2.2)) - ((3 * x.2.2.1) * y.2.1)) - ((2 * x.2.2.1) * y.2.2.1)) + (x.2.2.2 * y.2.1)), ((((((x.1 * y.2.1) + (x.2.1 * y.1)) - (x.2.1 * y.2.2.1)) + (x.2.1 * y.2.2.2)) - (x.2.2.1 * y.2.1)) + (x.2.2.2 * y.2.1)), (((((((x.1 * y.2.2.1) + ((2 * x.2.1) * y.2.2.1)) - (x.2.1 * y.2.2.2)) + (x.2.2.1 * y.1)) + ((2 * x.2.2.1) * y.2.1)) + ((2 * x.2.2.1) * y.2.2.1)) - (x.2.2.2 * y.2.1)), ((((((((((x.1 * y.2.2.2) + ((5 * x.2.1) * y.2.2.1)) - ((2 * x.2.1) * y.2.2.2)) + ((5 * x.2.2.1) * y.2.1)) + ((5 * x.2.2.1) * y.2.2.1)) - (x.2.2.1 * y.2.2.2)) + (x.2.2.2 * y.1)) - ((2 * x.2.2.2) * y.2.1)) - (x.2.2.2 * y.2.2.1)) + (x.2.2.2 * y.2.2.2)))
theorem undo (k : Int) (x : St) : push k (pull k x) = x := by
  simp only [push,pull]
  apply Prod.ext <;> grind
theorem form (k : Int) (x : St) : inv k (push k x) ↔ localInv k x := by
  simp only [inv,localInv,push]
  constructor <;> intro h <;> grind
theorem leafMap (k a b c : Int) :
    box.base k a b c = push k (localBox.base k a b c) := by
  simp only [box,push,localBox,Prod.mk.injEq]
  grind (splits := 0)
theorem stepMap (k : Int) (x : St) (t : Bool) (u v : Int) :
    box.step k (push k x) t u v = push k (localBox.step k x t u v) := by
  cases t <;> simp only [box,push,localBox,Prod.mk.injEq,Bool.false_eq_true,↓reduceIte] <;> grind (splits := 0)
theorem forkMap (k : Int) (x y : St) :
    box.fuse k (push k x) (push k y) = push k (localBox.fuse k x y) := by
  simp only [box,push,localBox,Prod.mk.injEq]
  grind (splits := 0)
theorem localClosed : Closed localBox localInv := by
  constructor
  · intro k a b c
    simp only [localBox,localInv] <;> grind (splits := 0)
  · intro k x tag u v h
    cases tag <;> simp only [localBox,localInv,Bool.false_eq_true,↓reduceIte] at * <;> grind (splits := 0)
  · intro k x y h j
    simp only [localBox,localInv] at *
    grind (splits := 0)
theorem stable : Closed box inv := by
  constructor
  · intro k a b c
    rw [leafMap,form]
    exact localClosed.base _ _ _ _
  · intro k x tag u v h
    rw [← undo k x] at h ⊢
    rw [stepMap,form]
    exact localClosed.step _ _ _ _ _ ((form _ _).mp h)
  · intro k x y h j
    rw [← undo k x] at h ⊢
    rw [← undo k y] at j ⊢
    rw [forkMap,form]
    exact localClosed.fuse _ _ _ ((form _ _).mp h) ((form _ _).mp j)
theorem discovered : Holds box inv := sound box inv stable
theorem infinite (k : Int) :
    Function.Injective (fun a : Int => eval box k (.leaf a 0 0)) := by
  intro a b h
  simp only [eval,box,Prod.mk.injEq] at h
  grind
end T3
namespace T4

def push (k : Int) (x : St) : St := (((((-k) + x.2.1) + x.2.2.2) - 2), x.2.2.2, (x.1 + x.2.1), x.2.2.1)
def pull (k : Int) (x : St) : St := ((((((-k) - x.1) + x.2.1) + x.2.2.1) - 2), (((k + x.1) - x.2.1) + 2), x.2.2.2, x.2.1)
def localInv (k : Int) (x : St) : Prop := (((-x.1) * x.2.2.2) + (x.2.1 * x.2.2.1)) = 0
def localBox : Law St where
  base k a b c := (a, b, (a * c), (b * c))
  step k x tag u v := if tag then ((((((u * v) * x.2.2.2) + (u * x.2.2.1)) + (v * x.2.1)) + x.1), ((u * x.2.2.2) + x.2.1), ((v * x.2.2.2) + x.2.2.1), x.2.2.2) else (x.1, ((u * x.1) + x.2.1), ((v * x.1) + x.2.2.1), (((((u * v) * x.1) + (u * x.2.2.1)) + (v * x.2.1)) + x.2.2.2))
  fuse k x y := (((((((-2) * x.1) * y.1) - ((2 * x.1) * y.2.2.1)) - (x.2.1 * y.1)) + ((2 * x.2.1) * y.2.2.1)), ((((((-2) * x.1) * y.2.1) - ((2 * x.1) * y.2.2.2)) - (x.2.1 * y.2.1)) + ((2 * x.2.1) * y.2.2.2)), ((((((-2) * x.2.2.1) * y.1) - ((2 * x.2.2.1) * y.2.2.1)) - (x.2.2.2 * y.1)) + ((2 * x.2.2.2) * y.2.2.1)), ((((((-2) * x.2.2.1) * y.2.1) - ((2 * x.2.2.1) * y.2.2.2)) - (x.2.2.2 * y.2.1)) + ((2 * x.2.2.2) * y.2.2.2)))
theorem undo (k : Int) (x : St) : push k (pull k x) = x := by
  simp only [push,pull]
  apply Prod.ext <;> grind
theorem form (k : Int) (x : St) : inv k (push k x) ↔ localInv k x := by
  simp only [inv,localInv,push]
  constructor <;> intro h <;> grind
theorem leafMap (k a b c : Int) :
    box.base k a b c = push k (localBox.base k a b c) := by
  simp only [box,push,localBox,Prod.mk.injEq]
  grind (splits := 0)
theorem stepMap (k : Int) (x : St) (t : Bool) (u v : Int) :
    box.step k (push k x) t u v = push k (localBox.step k x t u v) := by
  cases t <;> simp only [box,push,localBox,Prod.mk.injEq,Bool.false_eq_true,↓reduceIte] <;> grind (splits := 0)
theorem forkMap (k : Int) (x y : St) :
    box.fuse k (push k x) (push k y) = push k (localBox.fuse k x y) := by
  simp only [box,push,localBox,Prod.mk.injEq]
  grind (splits := 0)
theorem localClosed : Closed localBox localInv := by
  constructor
  · intro k a b c
    simp only [localBox,localInv] <;> grind (splits := 0)
  · intro k x tag u v h
    cases tag <;> simp only [localBox,localInv,Bool.false_eq_true,↓reduceIte] at * <;> grind (splits := 0)
  · intro k x y h j
    simp only [localBox,localInv] at *
    grind (splits := 0)
theorem stable : Closed box inv := by
  constructor
  · intro k a b c
    rw [leafMap,form]
    exact localClosed.base _ _ _ _
  · intro k x tag u v h
    rw [← undo k x] at h ⊢
    rw [stepMap,form]
    exact localClosed.step _ _ _ _ _ ((form _ _).mp h)
  · intro k x y h j
    rw [← undo k x] at h ⊢
    rw [← undo k y] at j ⊢
    rw [forkMap,form]
    exact localClosed.fuse _ _ _ ((form _ _).mp h) ((form _ _).mp j)
theorem discovered : Holds box inv := sound box inv stable
theorem infinite (k : Int) :
    Function.Injective (fun a : Int => eval box k (.leaf a 0 0)) := by
  intro a b h
  simp only [eval,box,Prod.mk.injEq] at h
  grind
end T4
