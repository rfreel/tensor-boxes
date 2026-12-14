import Spec
open Learn Box
set_option linter.unusedVariables false
namespace Power2
abbrev St := Int × Int × Int
def box : Law St where
 base k a b c := (a, a ^ 2, b)
 step k x tag u v := (x.1+u, (x.1+u) ^ 2, v)
 fuse k x y := (x.1*y.1, x.2.1*y.2.1, y.2.2)
def inv (k : Int) (x : St) : Prop := x.1 ^ 2 - x.2.1 = 0
end Power2
namespace Power4
abbrev St := Int × Int × Int
def box : Law St where
 base k a b c := (a, a ^ 4, b)
 step k x tag u v := (x.1+u, (x.1+u) ^ 4, v)
 fuse k x y := (x.1*y.1, x.2.1*y.2.1, y.2.2)
def inv (k : Int) (x : St) : Prop := x.1 ^ 4 - x.2.1 = 0
end Power4
namespace Power7
abbrev St := Int × Int × Int
def box : Law St where
 base k a b c := (a, a ^ 7, b)
 step k x tag u v := (x.1+u, (x.1+u) ^ 7, v)
 fuse k x y := (x.1*y.1, x.2.1*y.2.1, y.2.2)
def inv (k : Int) (x : St) : Prop := x.1 ^ 7 - x.2.1 = 0
end Power7
namespace Warp
abbrev St := Int × Int × Int
def box : Law St where
 base k a b c := (a+b ^ 2, b, a ^ 3+k*b)
 step k x tag u v := (x.1, x.2.1, x.2.2)
 fuse k x y := (x.1, x.2.1, x.2.2)
def inv (k : Int) (x : St) : Prop := k * x.2.1 + x.1 ^ 3 - 3 * x.1 ^ 2 * x.2.1 ^ 2 + 3 * x.1 * x.2.1 ^ 4 - x.2.1 ^ 6 - x.2.2 = 0
end Warp
def B144K59.cs : List Ch := [⟨5,2⟩, ⟨29,2⟩]
def B144K1.cs : List Ch := [⟨5,2⟩, ⟨89,4⟩, ⟨17,8⟩]
def B104K4.cs : List Ch := [⟨3,2⟩, ⟨5,2⟩]
def B104K1.cs : List Ch := [⟨3,2⟩, ⟨29,4⟩, ⟨17,8⟩]
def B174K6.cs : List Ch := [⟨5,2⟩, ⟨7,2⟩]
def B174K4.cs : List Ch := [⟨5,2⟩, ⟨17,4⟩, ⟨41,5⟩, ⟨19,18⟩, ⟨151,30⟩]
def B92K32.cs : List Ch := [⟨3,2⟩, ⟨31,2⟩]
def B92K1.cs : List Ch := [⟨3,2⟩, ⟨5,4⟩]
