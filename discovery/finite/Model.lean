import Spec
namespace D
variable {S : Type}
structure Sys (S : Type) where
  start : S
  acts : List Nat
  step : S → Nat → S

inductive Reach (g : Sys S) : S → Prop
  | root : Reach g g.start
  | next {x a} : Reach g x → a ∈ g.acts → Reach g (g.step x a)

def Inv (g : Sys S) (p : S → Prop) :=
  p g.start ∧ ∀ x, p x → ∀ a ∈ g.acts, p (g.step x a)

def Safe (g : Sys S) (p : S → Bool) := ∀ x, Reach g x → p x = true

def follow (g : Sys S) (w : List Nat) := w.foldl (fun x a =>
  if a ∈ g.acts then g.step x a else x) g.start

variable [DecidableEq S]
def closed (g : Sys S) (r : List S) :=
  r.all fun x => g.acts.all fun a => decide (g.step x a ∈ r)

def grow (g : Sys S) (r : List S) :=
  (r ++ r.flatMap (fun x => g.acts.map (g.step x))).eraseDups

def loop (g : Sys S) (r : List S) : Nat → List S
  | 0 => r
  | n+1 => if closed g r then r else loop g (grow g r) n

def solve (g : Sys S) (fuel : Nat) := loop g [g.start] fuel
def cert (g : Sys S) (r : List S) := decide (g.start ∈ r) && closed g r
def test (g : Sys S) (p : S → Bool) (n : Nat) : Option Bool :=
  let r := solve g n
  if r.all p then (if closed g r then some true else none) else some false

def project {O : Type} (m : Z.Machine Nat O) (x : m.S) (as : List Nat) :
    Sys m.S := ⟨x,as,m.step⟩
end D
