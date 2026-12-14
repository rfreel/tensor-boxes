def candidate (f : Nat → Nat → Bool) (m n : Nat) : Prop := f m (n + (1*m+0)) = !(f m n)
