import Inputs
set_option linter.unusedVariables false
def T0.goal (k : Int) (x : T0.St) : Prop := (x.2 - (x.1 ^ 2)) = 0
def T0.outside (k : Int) : T0.St := (0, 1)
def T1.goal (k : Int) (x : T1.St) : Prop := (((x.1 * x.2.2.2) - (x.2.1 * x.2.2.1)) - 1) = 0
def T1.outside (k : Int) : T1.St := (0, 0, 0, 0)
def T2.goal (k : Int) (x : T2.St) : Prop := (x.2.2 - (x.1 ^ 3)) = 0
def T2.outside (k : Int) : T2.St := (0, 0, 1)
def T3.goal (k : Int) (x : T3.St) : Prop := ((x.2.1 ^ 2) - ((k ^ 2) * x.2.2)) = 0
def T3.outside (k : Int) : T3.St := (0, 1, 0)
