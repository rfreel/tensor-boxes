import Counting
set_option autoImplicit false
namespace BehaviorRank.Affine

variable {n k a o d : Nat}

structure System (n a o : Nat) where
  output : Map n o
  step : Fin a → Map n n

def System.machine (s : System n a o) : Z.Machine (Fin a) (Bits o) where
  S := Bits n
  showAt := s.output.eval
  step x i := (s.step i).eval x

abbrev Probe (a o : Nat) := List (Fin a) × Fin o
abbrev Probes (a o k : Nat) := Fin k → Probe a o

structure Cert (n k a o : Nat) where
  target : System k a o
  rows : Mat n k
  lifts : Mat k n
  probes : Probes a o k

variable (s : System n a o) (c : Cert n k a o)

def observe (p : Probes a o k) (x : Bits n) : Bits k :=
  fun j => Z.trace s.machine x (p j).1 (p j).2

def normalized (p : Probes a o k) (x : Bits n) :=
  add (observe s p x) (observe s p zero)

theorem traceAffine (w : List (Fin a)) : Aff (fun x => Z.trace s.machine x w) := by
  induction w with
  | nil => exact s.output.affine
  | cons i w ih => exact ih.comp (s.step i).affine

theorem normalizedLin (p : Probes a o k) : Lin (normalized s p) := by
  have h : Aff (observe s p) := by
    intro x y z
    funext j
    exact congrFun (traceAffine s (p j).1 x y z) (p j).2
  exact h.center

-- The n unit lanes and the final zero lane of verify_code.apply.
def same (x y : Bits d) := decide (∀ j, x j = y j)
def test (f g : Bits n → Bits d) :=
  same (f zero) (g zero) && decide (∀ i, same (f (unit i)) (g (unit i)) = true)

theorem same_iff (x y : Bits d) : same x y = true ↔ x = y := by
  simp only [same, decide_eq_true_eq]
  exact ⟨funext, fun h => congrFun h⟩

theorem test_iff {f g : Bits n → Bits d} (hf : Aff f) (hg : Aff g) :
    test f g = true ↔ ∀ x, f x = g x := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq, same_iff]
  exact ⟨fun h x => congrFun (affExt hf hg h.1 h.2) x, fun h => ⟨h _, fun i => h _⟩⟩

def shape (c : Cert n k a o) : Prop :=
  0 < o ∧ k ≤ n ∧ ∀ j, (c.probes j).1.length ≤ n

def checks :=
  decide (0 < o ∧ k ≤ n ∧ ∀ j, (c.probes j).1.length ≤ n) &&
  test (fun x => c.target.output.eval (mul c.rows x)) s.output.eval &&
  decide (∀ i, test (fun x => (c.target.step i).eval (mul c.rows x))
                     (fun x => mul c.rows ((s.step i).eval x)) = true) &&
  decide (∀ j, same (mul c.rows (c.lifts j)) (unit j) = true) &&
  test (normalized s c.probes) (mul c.rows)

-- Full-domain specification. No finite testing assumption in the laws.
def Laws : Prop :=
  shape c ∧ Z.Exact s.machine c.target.machine (mul c.rows) ∧
  (∀ y, mul c.rows (mul c.lifts y) = y) ∧
  ∀ x, normalized s c.probes x = mul c.rows x

theorem section_iff (q : Mat n k) (r : Mat k n) :
    (∀ j, mul q (r j) = unit j) ↔ ∀ y, mul q (mul r y) = y := by
  constructor
  · intro h
    have lin : Lin (fun y => mul q (mul r y)) := by
      intro x y
      dsimp only
      rw [linear r, linear q]
    have e := linExt lin (f := fun y => mul q (mul r y)) (p := id)
      (fun _ _ => rfl) (fun i => by simp only [onUnit, h, id])
    exact fun y => congrFun e y
  · intro h j
    rw [← onUnit r j, h]

theorem checks_iff : checks s c = true ↔ Laws s c := by
  have q := (linear c.rows).aff
  simp only [checks, Bool.and_eq_true, decide_eq_true_eq, same_iff,
    test_iff (c.target.output.affine.comp q) s.output.affine,
    test_iff (normalizedLin s c.probes).aff q, section_iff]
  constructor
  · rintro ⟨⟨⟨⟨shapeOk, obs⟩, move⟩, lift⟩, probes⟩
    refine ⟨shapeOk, ⟨obs, ?_⟩, lift, probes⟩
    intro x i
    exact (test_iff ((c.target.step i).affine.comp q)
      (q.comp (s.step i).affine)).mp (move i) x
  · rintro ⟨h, ex, lift, probes⟩
    refine ⟨⟨⟨⟨h, ex.obs⟩, ?_⟩, lift⟩, probes⟩
    intro i
    exact (test_iff ((c.target.step i).affine.comp q)
      (q.comp (s.step i).affine)).mpr (fun x => ex.next x i)

theorem sound (ok : checks s c = true) :
    Objectives.B (mul c.rows) (Z.trace s.machine) (Z.trace c.target.machine) := by
  obtain ⟨_, ex, lift, probes⟩ := (checks_iff s c).mp ok
  apply BehaviorRank.fromProbes ex (fun y => ⟨_, lift y⟩)
    (List.ofFn (fun j => (c.probes j).1))
  intro x y h
  rw [← probes x, ← probes y]
  have e : observe s c.probes x = observe s c.probes y := by
    funext j
    exact congrFun (h _ (List.mem_ofFn.mpr ⟨j, rfl⟩)) (c.probes j).2
  unfold normalized
  rw [e]

theorem lower (ok : checks s c = true) {R : Type} (alt : Bits n → R)
    (view : R → List (Fin a) → Bits o)
    (correct : ∀ x w, view (alt x) w = Z.trace s.machine x w) :
    Function.Injective (fun y => alt (mul c.lifts y)) := by
  intro x y eq
  have key := Objectives.separates (sound s c ok) alt view correct _ _ eq
  have lift := ((checks_iff s c).mp ok).2.2.1
  rwa [lift, lift] at key

theorem sharp (ok : checks s c = true) :
    (∃ enc : Bits n → Bits d, ∃ view : Bits d → List (Fin a) → Bits o,
      ∀ x w, view (enc x) w = Z.trace s.machine x w) ↔ k ≤ d := by
  constructor
  · rintro ⟨alt, view, h⟩
    exact width (lower s c ok alt view h)
  · intro le
    let take : Bits d → Bits k := fun y i => y (Fin.castLE le i)
    let pad : Bits k → Bits d := fun y i => if h : i.val < k then y ⟨i.val,h⟩ else false
    have back (y : Bits k) : take (pad y) = y := by
      funext i
      simp [take, pad, i.isLt]
    refine ⟨fun x => pad (mul c.rows x), fun y => Z.trace c.target.machine (take y), ?_⟩
    intro x w
    change Z.trace c.target.machine (take (pad (mul c.rows x))) w = _
    rw [back]
    exact (sound s c ok).1 x w

#print axioms checks_iff
#print axioms sound
#print axioms lower
#print axioms sharp
end BehaviorRank.Affine
