import Inputs
open D
namespace D
variable {S : Type} {g : Sys S}
theorem least (g : Sys S) (p : S → Prop) (h : Inv g p) : ∀ x, Reach g x → p x := by sorry
theorem witness (g : Sys S) (p : S → Bool) (w : List Nat)
    (h : p (follow g w) = false) : ¬ Safe g p := by sorry
variable [DecidableEq S]
theorem certified (g : Sys S) (p : S → Bool) (r : List S)
    (c : cert g r = true) (ok : r.all p = true) : Safe g p := by sorry
theorem exactCertificate (g : Sys S) (r : List S) (ws : List (List Nat))
    (h : cert g r = true) (e : ws.map (follow g) = r) :
    ∀ x, x ∈ r ↔ Reach g x := by sorry
theorem total (g : Sys S) (u : List S) (cover : ∀ x, Reach g x → x ∈ u)
    (n : Nat) (bound : u.length ≤ n) (p : S → Bool) :
    ∃ b, test g p n = some b ∧ (Safe g p ↔ b = true) := by sorry
theorem verdict (g : Sys S) (p : S → Bool) (n : Nat) (b : Bool)
    (h : test g p n = some b) : Safe g p ↔ b = true := by sorry
theorem recursiveExact (p : Plan S g) (ok : Adequate p) :
    ∀ x, x ∈ solve g (budget p) ↔ Reach g x := by sorry
theorem recursiveDecision (p : Plan S g) (ok : Adequate p) (obs : S → Bool) :
    ∃ b, test g obs (budget p) = some b ∧ (Safe g obs ↔ b = true) := by sorry
theorem grammarExact (g : Sys S) (n : Nat) (h : closed g (solve g n) = true)
    (ps : List (S → Bool)) (p : S → Bool) :
    p ∈ infer g n ps ↔ p ∈ ps ∧ Safe g p := by sorry
theorem selectExact (g : Sys S) (n : Nat) (h : closed g (solve g n) = true)
    (ps : List (S → Bool)) (p : S → Bool) :
    p ∈ select (solve g n) ps ↔ p ∈ ps ∧ Safe g p := by sorry
theorem distinguish (g : Sys S) (p : S → Bool) (x y : S) (n : Nat)
    (h : equivalent g p x y n = some false) :
    ∃ w, observe g p x w ≠ observe g p y w := by sorry
theorem pairTotal (g : Sys S) (p : S → Bool) (x y : S) (u : List S)
    (hx : ∀ z, Reach {g with start := x} z → z ∈ u)
    (hy : ∀ z, Reach {g with start := y} z → z ∈ u) :
    ∃ b, equivalent g p x y (u.length*u.length) = some b ∧
      ((∀ w, observe g p x w = observe g p y w) ↔ b = true) := by sorry
theorem quotientSafety {O : Type} (t : Z.Tree Nat O)
    (x : (Z.compile t).raw.S) (as : List Nat) (p : O → Bool) :
    Safe (project (Z.compile t).raw x as) (fun s => p ((Z.compile t).raw.showAt s)) ↔
    Safe (project (Z.compile t).small ((Z.compile t).encode x) as)
      (fun s => p ((Z.compile t).small.showAt s)) := by sorry
theorem necessary {O : Type} (t : Z.Tree Nat O) (x y : (Z.compile t).raw.S)
    (hne : (Z.compile t).encode x ≠ (Z.compile t).encode y) :
    ∃ w, Z.trace (Z.compile t).raw x w ≠ Z.trace (Z.compile t).raw y w := by sorry
end D
namespace M0
theorem claim0 : ¬ Safe g p0 := by sorry
end M0
namespace M1
theorem claim0 : Safe g p0 := by sorry
theorem claim1 : ¬ Safe g p1 := by sorry
theorem claim2 : Safe g p2 := by sorry
end M1
namespace M2
theorem claim0 : Safe g p0 := by sorry
theorem claim1 : Safe g p1 := by sorry
theorem claim2 : ¬ Safe g p2 := by sorry
theorem claim3 : ¬ Safe g p3 := by sorry
end M2
namespace M3
theorem claim0 : Safe g p0 := by sorry
theorem claim1 : Safe g p1 := by sorry
end M3
namespace M4
theorem claim0 : Safe g p0 := by sorry
theorem claim1 : Safe g p1 := by sorry
theorem claim2 : Safe g p2 := by sorry
theorem claim3 : ¬ Safe g p3 := by sorry
end M4
namespace M5
theorem claim0 : Safe g p0 := by sorry
theorem claim1 : Safe g p1 := by sorry
theorem claim2 : ¬ Safe g p2 := by sorry
end M5
namespace M6
theorem claim0 : Safe g p0 := by sorry
theorem claim1 : ¬ Safe g p1 := by sorry
theorem claim2 : ¬ Safe g p2 := by sorry
end M6
namespace M7
theorem claim0 : Safe g p0 := by sorry
theorem claim1 : ¬ Safe g p1 := by sorry
theorem claim2 : ¬ Safe g p2 := by sorry
end M7
namespace M8
theorem claim0 : Safe g p0 := by sorry
theorem claim1 : Safe g p1 := by sorry
theorem claim2 : ¬ Safe g p2 := by sorry
end M8
