import WindowSpec
namespace Runs

-- i is the exponent, k the order and the full factor has length 2*k.
theorem hendel13 (m i : Nat) (hm : 3 ≤ m) (hi : m-1 ≤ i) :
    let k := 2^i
    let x := (2^(m+1)-1)*2^(i+1-m)
    let y := ((2^(m-1)-1)*2^(m+3)+(2^(m+2)-1))*2^(i+1-m)
    let square := fun b : Nat => ∀ j : Nat, j < k → digit m (b+j) = digit m (b+k+j)
    let same := fun a b : Nat => ∀ j : Nat, j < 2*k → digit m (a+j) = digit m (b+j)
    square x ∧ square y ∧ ¬ same x y ∧
    (∀ j : Nat, j < 2*k → digit m (x+j) + digit m (y+j) = 1) ∧
    (∀ b, square b → same b x ∨ same b y) := by sorry

end Runs
