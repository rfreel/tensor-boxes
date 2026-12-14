import Controls
def transition0 (_j y : Nat) : Nat := y + 2^(padicValNat 2 y + 2) - 1
def orbit0 : Nat → Nat := Nat.rec 2 transition0
theorem audited0 : ¬ (∃ i k : Nat, orbit0 i + 0 = 4^k) :=
  case_0 orbit0 rfl (fun _ => rfl)
#print axioms audited0

def transition1 (_j y : Nat) : Nat := if y%3=0 then y/3+2^_j+1 else (y-2)/3+2^_j-1
def orbit1 : Nat → Nat := Nat.rec 2 transition1
theorem audited1 : ¬ (∃ i : Nat, orbit1 i % 3 = 1) :=
  case_1 orbit1 rfl (fun _ => rfl)
#print axioms audited1

