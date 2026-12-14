namespace TensorBoxes
theorem stepInduction (P : Nat → Prop) (base : P 0)
    (step : ∀ n : Nat, P n → P (n+1)) : ∀ n : Nat, P n :=
  Nat.rec base step
end TensorBoxes
