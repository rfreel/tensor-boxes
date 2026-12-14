namespace Box
-- Arbitrarily many leaves, levels, serial actions and parallel contractions.
inductive Term where
  | leaf (a b c : Int)
  | act (tag : Bool) (u v : Int) (t : Term)
  | fork (x y : Term)

structure Law (S : Type) where
  base : Int → Int → Int → Int → S
  step : Int → S → Bool → Int → Int → S
  fuse : Int → S → S → S

variable {S : Type}
def eval (m : Law S) (k : Int) : Term → S
  | .leaf a b c => m.base k a b c
  | .act tag u v t => m.step k (eval m k t) tag u v
  | .fork l r => m.fuse k (eval m k l) (eval m k r)

structure Closed (m : Law S) (p : Int → S → Prop) : Prop where
  base : ∀ k a b c, p k (m.base k a b c)
  step : ∀ k x tag u v, p k x → p k (m.step k x tag u v)
  fuse : ∀ k x y, p k x → p k y → p k (m.fuse k x y)

def Holds (m : Law S) (p : Int → S → Prop) :=
  ∀ k t, p k (eval m k t)
def realized (m : Law S) (k : Int) (s : S) := ∃ t, eval m k t = s

def repeatStep (m : Law S) (k : Int) (s : S) (input : Nat → Bool × Int × Int) : Nat → S
  | 0 => s
  | n+1 => let a := input n
           m.step k (repeatStep m k s input n) a.1 a.2.1 a.2.2
-- A post-fixed family survives every stage of a descending refinement.
-- This order lemma is independent of how ideal membership is computed.
def refine {V : Type} (step : (V → Prop) → V → Prop) (start : V → Prop) :
    Nat → V → Prop
  | 0 => start
  | n+1 => fun x => refine step start n x ∧ step (refine step start n) x

end Box
