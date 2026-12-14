import Solution
import TensorSpec
namespace Z
theorem tablesExact :
    (∀ x a, lookupMove x a = index (bit.step x a)) ∧
    (∀ a x y, table a (mat x) (mat y) = index (feedback.route a x y)) ∧
    (∀ x y, times (mat x) (mat y) = mat (x ^^ y)) := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨v,h⟩ a
    cases v <;> cases h <;> cases a <;> rfl
  · intro a x y
    cases a <;> cases x <;> cases y <;> rfl
  · intro x y
    cases x <;> cases y <;> rfl

theorem matInjective : Function.Injective mat := by
  intro x y eq
  have h := congrArg Mat.a eq
  cases x <;> cases y <;> first | rfl | cases h

theorem routeExact (a x y : Bool) : matWire.route a (mat x) (mat y) = feedback.route a x y := by
  cases a <;> cases x <;> cases y <;> rfl

def Bridge (m : Machine Bool Mat) (b : Machine Bool Bool) (q : m.S → b.S) :=
  Function.Surjective q ∧ (∀ x, m.showAt x = mat (b.showAt (q x))) ∧
    ∀ x a, q (m.step x a) = b.step (q x) a

theorem liftBridge (m : Machine Bool Mat) (b : Machine Bool Bool) (q : m.S → b.S)
    (h : Bridge m b q) :
    Bridge (join matWire m m) (join feedback b b) (fun x => (q x.1,q x.2)) := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨x,y⟩
    obtain ⟨i,rfl⟩ := h.1 x
    obtain ⟨j,rfl⟩ := h.1 y
    exact ⟨(i,j),rfl⟩
  · intro x
    change times (m.showAt x.1) (m.showAt x.2) = mat (b.showAt (q x.1) ^^ b.showAt (q x.2))
    rw [h.2.1,h.2.1,tablesExact.2.2]
  · intro x a
    simp only [join,h.2.1,routeExact,h.2.2]

theorem bridge (n : Nat) :
    Bridge (compile (matrixTree n)).raw (compile (wave n)).raw (matchState n) := by
  induction n with
  | zero =>
    change Bridge matLeaf bit (fun x => x)
    refine ⟨fun x => ⟨x,rfl⟩,fun _ => rfl,?_⟩
    rintro ⟨v,h⟩ a
    cases v <;> cases h <;> cases a <;> rfl
  | succ n ih => exact liftBridge _ _ _ ih

theorem matrixTrace (n : Nat) (x : (compile (matrixTree n)).raw.S) (w : List Bool) :
    trace (compile (matrixTree n)).raw x w =
    mat (trace (compile (wave n)).raw (matchState n x) w) := by
  induction w generalizing x with
  | nil => exact (bridge n).2.1 x
  | cons a w ih => rw [trace,trace,ih,(bridge n).2.2]

theorem matrixFour (n : Nat) :
    ∃ e : (compile (matrixTree n)).small.S → Bool × Bool,
      Function.Injective e ∧ Function.Surjective e ∧
      ∀ x, e ((compile (matrixTree n)).encode x) = parity n (matchState n x) := by
  let t := compile (matrixTree n)
  let f := fun x => parity n (matchState n x)
  have h := recursiveMinimum (matrixTree n)
  have eq : ∀ x y, t.encode x = t.encode y ↔ f x = f y := by
    intro x y
    rw [h.2.2]
    unfold f
    rw [(feedbackMinimum n).2.2]
    exact ⟨fun g w => matInjective ((matrixTrace n x w).symm.trans
      ((g w).trans (matrixTrace n y w))),
      fun g w => (matrixTrace n x w).trans
        ((congrArg mat (g w)).trans (matrixTrace n y w).symm)⟩
  let rep := fun y => Classical.choose (h.2.1 y)
  have hr : ∀ y, t.encode (rep y) = y := fun y => Classical.choose_spec (h.2.1 y)
  have he : ∀ x, f (rep (t.encode x)) = f x := fun x => (eq _ _).mp (hr _)
  refine ⟨fun y => f (rep y),?_,?_,he⟩
  · intro i j hij
    exact (hr i).symm.trans (((eq (rep i) (rep j)).mpr hij).trans (hr j))
  · intro z
    obtain ⟨y,rfl⟩ := (feedbackMinimum n).2.1 z
    obtain ⟨x,rfl⟩ := (bridge n).1 y
    exact ⟨t.encode x,he x⟩
end Z
