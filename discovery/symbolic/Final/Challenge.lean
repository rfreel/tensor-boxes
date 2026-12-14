import Goals
import Guesses
open Box
namespace Box
variable {S : Type}

theorem sound (m : Law S) (p : Int → S → Prop) (c : Closed m p) : Holds m p := by sorry
theorem arbitraryTime (m : Law S) (p : Int → S → Prop) (c : Closed m p)
    (k : Int) (t : Term) (input : Nat → Bool × Int × Int) (n : Nat) :
    p k (repeatStep m k (eval m k t) input n) := by sorry
theorem least (m : Law S) (p : Int → S → Prop) :
    Holds m p ↔ ∃ q, Closed m q ∧ ∀ k x, q k x → p k x := by sorry
theorem maximal {V : Type} (step : (V → Prop) → V → Prop) (start : V → Prop)
    (mono : ∀ a b : V → Prop, (∀ x, a x → b x) → ∀ x, step a x → step b x)
    (q : V → Prop) (init : ∀ x, q x → start x) (ind : ∀ x, q x → step q x)
    (n : Nat) : ∀ x, q x → refine step start n x := by sorry
end Box
namespace T0
theorem stable : Closed box inv := by sorry
theorem discovered : Holds box inv := by sorry
theorem infinite (k : Int) :
    Function.Injective (fun a : Int => eval box k (.leaf a 0 0)) := by sorry
theorem proper (k : Int) : ¬ goal k (outside k) := by sorry
theorem consequence (k : Int) (x : St) (h : inv k x) : goal k x := by sorry
theorem claim (k : Int) (t : Term) : goal k (eval box k t) := by sorry
theorem forever (k : Int) (t : Term) (f : Nat → Bool × Int × Int) (n : Nat) :
    goal k (repeatStep box k (eval box k t) f n) := by sorry
end T0
namespace T1
theorem stable : Closed box inv := by sorry
theorem discovered : Holds box inv := by sorry
theorem infinite (k : Int) :
    Function.Injective (fun a : Int => eval box k (.leaf a 0 0)) := by sorry
theorem proper (k : Int) : ¬ goal k (outside k) := by sorry
theorem consequence (k : Int) (x : St) (h : inv k x) : goal k x := by sorry
theorem claim (k : Int) (t : Term) : goal k (eval box k t) := by sorry
theorem forever (k : Int) (t : Term) (f : Nat → Bool × Int × Int) (n : Nat) :
    goal k (repeatStep box k (eval box k t) f n) := by sorry
end T1
namespace T2
theorem stable : Closed box inv := by sorry
theorem discovered : Holds box inv := by sorry
theorem infinite (k : Int) :
    Function.Injective (fun a : Int => eval box k (.leaf a 0 0)) := by sorry
theorem proper (k : Int) : ¬ goal k (outside k) := by sorry
theorem consequence (k : Int) (x : St) (h : inv k x) : goal k x := by sorry
theorem claim (k : Int) (t : Term) : goal k (eval box k t) := by sorry
theorem forever (k : Int) (t : Term) (f : Nat → Bool × Int × Int) (n : Nat) :
    goal k (repeatStep box k (eval box k t) f n) := by sorry
end T2
namespace T3
theorem stable : Closed box inv := by sorry
theorem discovered : Holds box inv := by sorry
theorem infinite (k : Int) :
    Function.Injective (fun a : Int => eval box k (.leaf a 0 0)) := by sorry
theorem proper (k : Int) : ¬ goal k (outside k) := by sorry
theorem consequence (k : Int) (x : St) (h : inv k x) : goal k x := by sorry
theorem claim (k : Int) (t : Term) : goal k (eval box k t) := by sorry
theorem forever (k : Int) (t : Term) (f : Nat → Bool × Int × Int) (n : Nat) :
    goal k (repeatStep box k (eval box k t) f n) := by sorry
end T3
namespace T4
theorem stable : Closed box inv := by sorry
theorem discovered : Holds box inv := by sorry
theorem infinite (k : Int) :
    Function.Injective (fun a : Int => eval box k (.leaf a 0 0)) := by sorry
theorem proper (k : Int) : ¬ goal k (outside k) := by sorry
theorem consequence (k : Int) (x : St) (h : inv k x) : goal k x := by sorry
theorem claim (k : Int) (t : Term) : goal k (eval box k t) := by sorry
theorem forever (k : Int) (t : Term) (f : Nat → Bool × Int × Int) (n : Nat) :
    goal k (repeatStep box k (eval box k t) f n) := by sorry
end T4
