import Goals
import Invariants
open Box
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace T0
theorem proper (k : Int) : ¬ goal k (outside k) := by
  simp only [goal,outside]
  grind
theorem consequence (k : Int) (x : St) (h : inv k x) : goal k x := by
  simp only [goal,inv] at *
  grind
theorem claim (k : Int) (t : Term) : goal k (eval box k t) :=
  consequence _ _ (discovered k t)
theorem forever (k : Int) (t : Term) (f : Nat → Bool × Int × Int) (n : Nat) :
    goal k (repeatStep box k (eval box k t) f n) :=
  consequence _ _ (arbitraryTime _ _ stable k t f n)
end T0
namespace T1
theorem proper (k : Int) : ¬ goal k (outside k) := by
  simp only [goal,outside]
  grind
theorem consequence (k : Int) (x : St) (h : inv k x) : goal k x := by
  simp only [goal,inv] at *
  grind
theorem claim (k : Int) (t : Term) : goal k (eval box k t) :=
  consequence _ _ (discovered k t)
theorem forever (k : Int) (t : Term) (f : Nat → Bool × Int × Int) (n : Nat) :
    goal k (repeatStep box k (eval box k t) f n) :=
  consequence _ _ (arbitraryTime _ _ stable k t f n)
end T1
namespace T2
theorem proper (k : Int) : ¬ goal k (outside k) := by
  simp only [goal,outside]
  grind
theorem consequence (k : Int) (x : St) (h : inv k x) : goal k x := by
  simp only [goal,inv] at *
  grind
theorem claim (k : Int) (t : Term) : goal k (eval box k t) :=
  consequence _ _ (discovered k t)
theorem forever (k : Int) (t : Term) (f : Nat → Bool × Int × Int) (n : Nat) :
    goal k (repeatStep box k (eval box k t) f n) :=
  consequence _ _ (arbitraryTime _ _ stable k t f n)
end T2
namespace T3
theorem proper (k : Int) : ¬ goal k (outside k) := by
  simp only [goal,outside]
  grind
theorem consequence (k : Int) (x : St) (h : inv k x) : goal k x := by
  simp only [goal,inv] at *
  grind
theorem claim (k : Int) (t : Term) : goal k (eval box k t) :=
  consequence _ _ (discovered k t)
theorem forever (k : Int) (t : Term) (f : Nat → Bool × Int × Int) (n : Nat) :
    goal k (repeatStep box k (eval box k t) f n) :=
  consequence _ _ (arbitraryTime _ _ stable k t f n)
end T3
namespace T4
theorem proper (k : Int) : ¬ goal k (outside k) := by
  simp only [goal,outside]
  grind
theorem consequence (k : Int) (x : St) (h : inv k x) : goal k x := by
  simp only [goal,inv] at *
  grind
theorem claim (k : Int) (t : Term) : goal k (eval box k t) :=
  consequence _ _ (discovered k t)
theorem forever (k : Int) (t : Term) (f : Nat → Bool × Int × Int) (n : Nat) :
    goal k (repeatStep box k (eval box k t) f n) :=
  consequence _ _ (arbitraryTime _ _ stable k t f n)
end T4
