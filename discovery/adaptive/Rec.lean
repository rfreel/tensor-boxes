import Std
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
namespace Shift
abbrev St := Int × Int × Int
def act (x : St) : St := (x.1+1, x.2.1+2 * x.1+3, x.2.1)
def seq : Nat → St
 | 0 => (0, 1, 0)
 | n+1 => act (seq n)
def inv (x : St) : Prop := -x.1 ^ 2 + x.2.2 = 0 ∧ -2 * x.1 + x.2.1 - x.2.2 - 1 = 0
def target (x : St) : Prop := x.2.2-x.1 ^ 2 = 0
theorem inductiveInv (n : Nat) : inv (seq n) := by
 induction n with
 | zero => unfold inv; decide +kernel
 | succ n ih => rw [seq]; simp only [inv,act] at *; grind
theorem result (n : Nat) : target (seq n) := by
 have h := inductiveInv n
 simp only [inv,target] at *
 grind
#print axioms result
end Shift
