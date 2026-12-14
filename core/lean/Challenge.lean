import Spec
namespace Z
variable {A O B P C R X Y E K : Type}

theorem allWords {m n : Machine A O} {q : m.S → n.S}
    (h : Exact m n q) (x : m.S) (w : List A) :
    trace n (q x) w = trace m x w := by sorry

theorem recursiveMinimum (t : Tree A O) :
    Minimal (compile t).raw (compile t).small (compile t).encode := by sorry

theorem noSmaller (t : Tree A O) (other : Machine A O)
    (f : (compile t).raw.S → other.S) (hf : Exact (compile t).raw other f) :
    ∃ e : (compile t).small.S → other.S, Function.Injective e := by sorry

theorem recursiveIso (t : Tree A O) :
    ∃ e : (compile t).small.S → (reduce (compile t).raw).S,
      Exact (compile t).small (reduce (compile t).raw) e ∧
      Function.Injective e ∧ Function.Surjective e ∧
      ∀ x, e ((compile t).encode x) = pack (compile t).raw x := by sorry

theorem invariantMask {m n : Machine A O} {q : m.S → n.S} (h : Minimal m n q)
    (ok : O → Prop) (hm : ∀ x a, ok (m.showAt x) → ok (m.showAt (m.step x a)))
    (hn : ∀ y a, ok (n.showAt y) → ok (n.showAt (n.step y a))) :
    ∃ g, Minimal (restrict m ok hm) (restrict n ok hn) g ∧
      ∀ x, (g x).val = q x.val := by sorry

theorem finiteDiscovery (m : Machine A O) [DecidableEq m.S] [DecidableEq O]
    (states : List m.S) (alphabet : List A) (hs : ∀ x, x ∈ states)
    (ha : ∀ a, a ∈ alphabet) (x y : m.S) :
    (x,y) ∈ discover m states alphabet ↔ Same m x y := by sorry

theorem executableMatchesTree (t : Tree A O) [DecidableEq (compile t).raw.S]
    [DecidableEq O] (states : List (compile t).raw.S) (alphabet : List A)
    (hs : ∀ x, x ∈ states) (ha : ∀ a, a ∈ alphabet) (x y : (compile t).raw.S) :
    (x,y) ∈ discover (compile t).raw states alphabet ↔
    (compile t).encode x = (compile t).encode y := by sorry

theorem contextStep (whole : X → Y → E → R) (parent : X → Y → P)
    (hp : ∀ x y u v, parent x y = parent u v ↔ ∀ e, whole x y e = whole u v e)
    (x u : X) : residual parent x = residual parent u ↔
      ∀ y e, whole x y e = whole u y e := by sorry

theorem contextNecessary (f : X → Y → R) (msg : X → K) (decode : K → Y → R)
    (works : ∀ x y, decode (msg x) y = f x y) (x u : X)
    (eq : msg x = msg u) : residual f x = residual f u := by sorry

theorem contextSufficient (f : X → Y → R) (x u : X) (y v : Y)
    (hl : residual f x = residual f u)
    (hr : residual (fun b a => f a b) y = residual (fun b a => f a b) v) :
    f x y = f u v := by sorry

theorem feedbackMinimum (n : Nat) :
    Minimal (compile (wave n)).raw bit (parity n) := by sorry

theorem fourClasses (n : Nat) :
    ∃ e : (compile (wave n)).small.S → Bool × Bool,
      Function.Injective e ∧ Function.Surjective e := by sorry

theorem contextNotAutonomous :
    ∃ (f : Bool → Bool → Bool) (step : Bool → Bool → Bool),
      (∀ x y, f (step x y) y = f x y) ∧
      ¬ ∃ g : (Bool → Bool) → (Bool → Bool),
        ∀ x y, g (residual f x) = residual f (step x y) := by sorry
end Z
