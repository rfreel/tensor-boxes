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
namespace D
variable {S T : Type}
def tick (g : Sys S) (s : S) (a : Nat) := if a ∈ g.acts then g.step s a else s
def fork (g : Sys S) (h : Sys T) (as : List Nat)
    (route : S → T → Nat → Nat × Nat) : Sys (S × T) where
  start := (g.start,h.start)
  acts := as
  step z a := let u := route z.1 z.2 a
              (tick g z.1 u.1,tick h z.2 u.2)

-- Finite local budgets. A successful child bounds its parent's search.
inductive Plan : (S : Type) → Sys S → Type 1
  | leaf {S : Type} (g : Sys S) (cap : Nat) : Plan S g
  | pair {S T : Type} [DecidableEq S] [DecidableEq T] {g : Sys S} {h : Sys T}
      (l : Plan S g) (r : Plan T h) (as : List Nat) (f : S → T → Nat → Nat × Nat) :
      Plan (S × T) (fork g h as f)

def budget : {S : Type} → {g : Sys S} → Plan S g → Nat
  | _,_,.leaf _ n => n
  | _,_,@Plan.pair X Y dx dy g h l r _ _ =>
    (@solve X dx g (budget l)).length * (@solve Y dy h (budget r)).length

def Adequate : {S : Type} → {g : Sys S} → Plan S g → Prop
  | _,g,.leaf _ n => ∃ u : List _, (∀ x, Reach g x → x ∈ u) ∧ u.length ≤ n
  | _,_,@Plan.pair X Y _dx _dy a b l r _ _ => Adequate l ∧ Adequate r
end D
namespace D
variable {S : Type}
def infer [DecidableEq S] (g : Sys S) (n : Nat) (grammar : List (S → Bool)) :=
  grammar.filter fun p => test g p n == some true
def paired (g : Sys S) (x y : S) : Sys (S × S) :=
  fork {g with start := x} {g with start := y} g.acts (fun _ _ a => (a,a))
def agrees (p : S → Bool) (z : S × S) := p z.1 == p z.2
def observe (g : Sys S) (p : S → Bool) (x : S) : List Nat → Bool
  | [] => p x
  | a::w => observe g p (tick g x a) w
def equivalent [DecidableEq S] (g : Sys S) (p : S → Bool) (x y : S) (n : Nat) :=
  test (paired g x y) (agrees p) n
end D
namespace D
variable {S : Type}
def select (r : List S) (ps : List (S → Bool)) := ps.filter (fun p => r.all p)
-- Auxiliary witness extractor. Only replayed words can refute a goal.
def paths [DecidableEq S] (g : Sys S) (p : S → Bool)
    (seen : List S) (front : List (S × List Nat)) : Nat → List Nat
  | 0 => []
  | n+1 =>
    match front.find? (fun z => !(p z.1)) with
    | some z => z.2.reverse
    | none =>
      let candidates := front.flatMap (fun z =>
        g.acts.map (fun a => (g.step z.1 a, a :: z.2)))
      let new := candidates.foldl (fun (out : List S × List (S × List Nat)) z =>
        if z.1 ∈ out.1 then out else (z.1 :: out.1, z :: out.2)) (seen,[])
      paths g p new.1 new.2 n
end D
