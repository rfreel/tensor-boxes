namespace Z
structure Machine (A O : Type) where
  S : Type
  showAt : S → O
  step : S → A → S

variable {A O B P C R : Type}
def trace (m : Machine A O) (s : m.S) : List A → O
  | [] => m.showAt s
  | a :: w => trace m (m.step s a) w

def Same (m : Machine A O) (s t : m.S) := ∀ w, trace m s w = trace m t w

structure Exact (m n : Machine A O) (q : m.S → n.S) : Prop where
  obs : ∀ x, n.showAt (q x) = m.showAt x
  next : ∀ x a, n.step (q x) a = q (m.step x a)

def Minimal (m n : Machine A O) (q : m.S → n.S) :=
  Exact m n q ∧ Function.Surjective q ∧ ∀ x y, q x = q y ↔ Same m x y

-- The canonical quotient consists only of realized behaviors.
def reduce (m : Machine A O) : Machine A O where
  S := { f : List A → O // ∃ s, trace m s = f }
  showAt f := f.val []
  step f a := ⟨fun w => f.val (a :: w), by
    obtain ⟨s,h⟩ := f.property
    exact ⟨m.step s a, funext fun w => congrFun h (a :: w)⟩⟩

def pack (m : Machine A O) (x : m.S) : (reduce m).S := ⟨trace m x, x, rfl⟩

structure Wire (A O B P C R : Type) where
  sense : O → P → R
  route : C → O → P → A × B

def join (w : Wire A O B P C R) (l : Machine A O) (r : Machine B P) : Machine C R where
  S := l.S × r.S
  showAt x := w.sense (l.showAt x.1) (r.showAt x.2)
  step x c :=
    let u := w.route c (l.showAt x.1) (r.showAt x.2)
    (l.step x.1 u.1, r.step x.2 u.2)

inductive Tree : Type → Type → Type 1 where
  | leaf {A O : Type} (m : Machine A O) : Tree A O
  | fork {A O B P C R : Type} (w : Wire A O B P C R) (l : Tree A O) (r : Tree B P) : Tree C R

structure Build (A O : Type) where
  raw : Machine A O
  small : Machine A O
  encode : raw.S → small.S

def compile : {A O : Type} → Tree A O → Build A O
  | _, _, .leaf m => ⟨m, reduce m, pack m⟩
  | _, _, .fork w l r =>
    let a := compile l
    let b := compile r
    let d := join w a.small b.small
    ⟨join w a.raw b.raw, reduce d, fun x => pack d (a.encode x.1, b.encode x.2)⟩

def restrict (m : Machine A O) (ok : O → Prop)
    (closed : ∀ x a, ok (m.showAt x) → ok (m.showAt (m.step x a))) : Machine A O where
  S := { x : m.S // ok (m.showAt x) }
  showAt x := m.showAt x.val
  step x a := ⟨m.step x.val a, closed x.val a x.property⟩

-- Executable decreasing list of candidate pairs.
def refine (m : Machine A O) [DecidableEq m.S] (alphabet : List A)
    (p : List (m.S × m.S)) :=
  p.filter fun xy => alphabet.all fun a => decide ((m.step xy.1 a, m.step xy.2 a) ∈ p)

def iterate (f : B → B) (p : B) : Nat → B
  | 0 => p
  | n+1 => iterate f (f p) n

def initial (m : Machine A O) [DecidableEq O] (states : List m.S) :=
  states.flatMap fun x => (states.filter fun y => decide (m.showAt x = m.showAt y)).map fun y => (x,y)

def discover (m : Machine A O) [DecidableEq m.S] [DecidableEq O]
    (states : List m.S) (alphabet : List A) :=
  let p := initial m states
  iterate (refine m alphabet) p p.length

def residual (f : B → C → R) (x : B) := fun y => f x y

def bit : Machine Bool Bool where
  S := Bool × Bool
  showAt x := x.1
  step x a := (x.2, x.1 ^^ a)

def feedback : Wire Bool Bool Bool Bool Bool Bool where
  sense x y := x ^^ y
  route a x y := (a ^^ (x ^^ y), x ^^ y)

def wave : Nat → Tree Bool Bool
  | 0 => .leaf bit
  | n+1 => .fork feedback (wave n) (wave n)

def parity : (n : Nat) → (compile (wave n)).raw.S → bit.S
  | 0, x => x
  | n+1, x =>
    let l := parity n x.1
    let r := parity n x.2
    (l.1 ^^ r.1, l.2 ^^ r.2)
end Z
