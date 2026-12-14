import TensorSpec
namespace Z
theorem tablesExact :
    (∀ x a, lookupMove x a = index (bit.step x a)) ∧
    (∀ a x y, table a (mat x) (mat y) = index (feedback.route a x y)) ∧
    (∀ x y, times (mat x) (mat y) = mat (x ^^ y)) := by sorry

theorem matrixTrace (n : Nat) (x : (compile (matrixTree n)).raw.S) (w : List Bool) :
    trace (compile (matrixTree n)).raw x w =
    mat (trace (compile (wave n)).raw (matchState n x) w) := by sorry

theorem matrixFour (n : Nat) :
    ∃ e : (compile (matrixTree n)).small.S → Bool × Bool,
      Function.Injective e ∧ Function.Surjective e ∧
      ∀ x, e ((compile (matrixTree n)).encode x) = parity n (matchState n x) := by sorry
end Z
