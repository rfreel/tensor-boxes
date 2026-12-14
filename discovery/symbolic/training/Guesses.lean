import Inputs
set_option linter.unusedVariables false
def T0.inv (k : Int) (x : T0.St) : Prop :=
  ((-(x.1 ^ 2)) + x.2) = 0
def T1.inv (k : Int) (x : T1.St) : Prop :=
  (((x.1 * x.2.2.2) - (x.2.1 * x.2.2.1)) - 1) = 0
def T2.inv (k : Int) (x : T2.St) : Prop :=
  ((-(x.1 ^ 2)) + x.2.1) = 0 ∧
  (((-x.1) * x.2.1) + x.2.2) = 0
def T3.inv (k : Int) (x : T3.St) : Prop :=
  (((-k) * x.1) + x.2.1) = 0 ∧
  ((-(x.1 ^ 2)) + x.2.2) = 0
