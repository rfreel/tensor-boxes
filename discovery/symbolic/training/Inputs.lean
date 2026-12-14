import Syntax
open Box
set_option linter.unusedVariables false
namespace T0
abbrev St := Int × Int
def box : Law St where
  base k a b c := (a, (a ^ 2))
  step k x tag u v := if tag then ((x.1 + u), ((x.2 + ((2 * u) * x.1)) + (u ^ 2))) else ((x.1 - 1), ((x.2 - (2 * x.1)) + 1))
  fuse k x y := ((x.1 + y.1), ((x.2 + y.2) + ((2 * x.1) * y.1)))
end T0
namespace T1
abbrev St := Int × Int × Int × Int
def box : Law St where
  base k a b c := (1, a, 0, 1)
  step k x tag u v := if tag then ((x.1 + (u * x.2.2.1)), (x.2.1 + (u * x.2.2.2)), x.2.2.1, x.2.2.2) else (x.1, x.2.1, (x.2.2.1 + (v * x.1)), (x.2.2.2 + (v * x.2.1)))
  fuse k x y := (((x.1 * y.1) + (x.2.1 * y.2.2.1)), ((x.1 * y.2.1) + (x.2.1 * y.2.2.2)), ((x.2.2.1 * y.1) + (x.2.2.2 * y.2.2.1)), ((x.2.2.1 * y.2.1) + (x.2.2.2 * y.2.2.2)))
end T1
namespace T2
abbrev St := Int × Int × Int
def box : Law St where
  base k a b c := (a, (a ^ 2), (a ^ 3))
  step k x tag u v := if tag then ((x.1 + u), ((x.2.1 + ((2 * u) * x.1)) + (u ^ 2)), (((x.2.2 + ((3 * u) * x.2.1)) + ((3 * (u ^ 2)) * x.1)) + (u ^ 3))) else ((-x.1), x.2.1, (-x.2.2))
  fuse k x y := ((x.1 + y.1), ((x.2.1 + y.2.1) + ((2 * x.1) * y.1)), (((x.2.2 + y.2.2) + ((3 * x.2.1) * y.1)) + ((3 * x.1) * y.2.1)))
end T2
namespace T3
abbrev St := Int × Int × Int
def box : Law St where
  base k a b c := (a, (k * a), (a ^ 2))
  step k x tag u v := if tag then ((x.1 + u), (x.2.1 + (k * u)), ((x.2.2 + ((2 * x.1) * u)) + (u ^ 2))) else ((x.1 * v), (x.2.1 * v), (x.2.2 * (v ^ 2)))
  fuse k x y := ((x.1 + y.1), (x.2.1 + y.2.1), ((x.2.2 + y.2.2) + ((2 * x.1) * y.1)))
end T3
