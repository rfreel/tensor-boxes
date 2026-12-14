-- A deliberately false regression challenge. The switch fails at large widths.
namespace Runs
def pulse (m : Nat) : Nat → Bool
  | 0 => false
  | n+1 => if m < 8 ∧ n % m = 0 then !(pulse m n) else pulse m n
end Runs
