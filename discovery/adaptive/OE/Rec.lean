import Std
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
namespace A047618
abbrev St := Int × Int × Int × Int
def act (x : St) : St := (x.2.1, x.2.2.1, x.1+8, x.2.2.2+1)
def seq : Nat → St
 | 0 => (0, 2, 5, 1)
 | n+1 => act (seq n)
def inv (x : St) : Prop := x.1 + x.2.1 + x.2.2.1 - 8 * x.2.2.2 + 1 = 0
def target (x : St) : Prop := x.1+x.2.1+x.2.2.1-8 * x.2.2.2+1 = 0
theorem inductiveInv (n : Nat) : inv (seq n) := by
 induction n with
 | zero => unfold inv; decide +kernel
 | succ n ih => rw [seq]; simp only [inv,act] at *; grind
theorem result (n : Nat) : target (seq n) := by
 have h := inductiveInv n
 simp only [inv,target] at *
 grind
#print axioms result
end A047618
namespace A270682
abbrev St := Int × Int × Int × Int × Int
def act (x : St) : St := (x.2.1, x.2.2.1, 7 * x.2.2.1-14 * x.2.1+8 * x.1, 4 * x.2.2.2.1, 2 * x.2.2.2.2)
def seq : Nat → St
 | 0 => (24, 88, 312, 16, 4)
 | n+1 => act (seq n)
def inv (x : St) : Prop := x.1 - x.2.2.2.1 - 4 * x.2.2.2.2 + 8 = 0 ∧ x.2.1 - 4 * x.2.2.2.1 - 8 * x.2.2.2.2 + 8 = 0 ∧ x.2.2.1 - 16 * x.2.2.2.1 - 16 * x.2.2.2.2 + 8 = 0
def target (x : St) : Prop := x.1-x.2.2.2.1-4 * x.2.2.2.2+8 = 0
theorem inductiveInv (n : Nat) : inv (seq n) := by
 induction n with
 | zero => unfold inv; decide +kernel
 | succ n ih => rw [seq]; simp only [inv,act] at *; grind
theorem result (n : Nat) : target (seq n) := by
 have h := inductiveInv n
 simp only [inv,target] at *
 grind
#print axioms result
end A270682
namespace A273489
abbrev St := Int × Int × Int × Int × Int × Int × Int
def act (x : St) : St := (x.2.1, x.2.2.1, x.2.2.2.1, 10 * x.2.2.2.1-35 * x.2.2.1+50 * x.2.1-24 * x.1, 4 * x.2.2.2.2.1, 3 * x.2.2.2.2.2.1, 2 * x.2.2.2.2.2.2)
def seq : Nat → St
 | 0 => (85, 413, 1765, 7325, 64, 9, 8)
 | n+1 => act (seq n)
def inv (x : St) : Prop := x.1 - 2 * x.2.2.2.2.1 + 4 * x.2.2.2.2.2.1 - 2 * x.2.2.2.2.2.2 + 23 = 0 ∧ x.2.1 - 8 * x.2.2.2.2.1 + 12 * x.2.2.2.2.2.1 - 4 * x.2.2.2.2.2.2 + 23 = 0 ∧ x.2.2.1 - 32 * x.2.2.2.2.1 + 36 * x.2.2.2.2.2.1 - 8 * x.2.2.2.2.2.2 + 23 = 0 ∧ x.2.2.2.1 - 128 * x.2.2.2.2.1 + 108 * x.2.2.2.2.2.1 - 16 * x.2.2.2.2.2.2 + 23 = 0
def target (x : St) : Prop := x.1-2 * x.2.2.2.2.1+4 * x.2.2.2.2.2.1-2 * x.2.2.2.2.2.2+23 = 0
theorem inductiveInv (n : Nat) : inv (seq n) := by
 induction n with
 | zero => unfold inv; decide +kernel
 | succ n ih => rw [seq]; simp only [inv,act] at *; grind
theorem result (n : Nat) : target (seq n) := by
 have h := inductiveInv n
 simp only [inv,target] at *
 grind
#print axioms result
end A273489
namespace A267681
abbrev St := Int × Int × Int × Int × Int × Int × Int
def act (x : St) : St := (x.2.1, x.2.2.1, x.2.2.2.1, 5 * x.2.2.2.1-20 * x.2.1+16 * x.1, 4 * x.2.2.2.2.1, 2 * x.2.2.2.2.2.1, 1-x.2.2.2.2.2.2)
def seq : Nat → St
 | 0 => (0, 21, 99, 471, 4, 1, 1)
 | n+1 => act (seq n)
def inv (x : St) : Prop := x.1 - 2 * x.2.2.2.2.1 + x.2.2.2.2.2.1 * (2 * x.2.2.2.2.2.2 + 5) + 1 = 0 ∧ x.2.1 - 8 * x.2.2.2.2.1 - 4 * x.2.2.2.2.2.1 * x.2.2.2.2.2.2 + 14 * x.2.2.2.2.2.1 + 1 = 0 ∧ x.2.2.1 - 32 * x.2.2.2.2.1 + 8 * x.2.2.2.2.2.1 * x.2.2.2.2.2.2 + 20 * x.2.2.2.2.2.1 + 1 = 0 ∧ x.2.2.2.1 - 128 * x.2.2.2.2.1 - 16 * x.2.2.2.2.2.1 * x.2.2.2.2.2.2 + 56 * x.2.2.2.2.2.1 + 1 = 0
def target (x : St) : Prop := x.1-2 * x.2.2.2.2.1+(2 * x.2.2.2.2.2.2+5) * x.2.2.2.2.2.1+1 = 0
theorem inductiveInv (n : Nat) : inv (seq n) := by
 induction n with
 | zero => unfold inv; decide +kernel
 | succ n ih => rw [seq]; simp only [inv,act] at *; grind
theorem result (n : Nat) : target (seq n) := by
 have h := inductiveInv n
 simp only [inv,target] at *
 grind
#print axioms result
end A267681
namespace A360278
abbrev St := Int × Int × Int × Int × Int × Int × Int
def act (x : St) : St := (x.2.1, x.2.2.1, x.2.2.2.1, 3 * x.2.2.2.1-3 * x.2.1+x.1, x.2.2.2.2.2.1, x.2.2.2.2.1+x.2.2.2.2.2.1, 1-x.2.2.2.2.2.2)
def seq : Nat → St
 | 0 => (4, 16, 44, 121, 3, 4, 1)
 | n+1 => act (seq n)
def inv (x : St) : Prop := x.1 - x.2.2.2.2.1 ^ 2 + 5 * x.2.2.2.2.2.2 = 0 ∧ x.2.1 - x.2.2.2.2.2.1 ^ 2 - 5 * x.2.2.2.2.2.2 + 5 = 0 ∧ x.2.2.1 - x.2.2.2.2.1 ^ 2 - 2 * x.2.2.2.2.1 * x.2.2.2.2.2.1 - x.2.2.2.2.2.1 ^ 2 + 5 * x.2.2.2.2.2.2 = 0 ∧ x.2.2.2.1 - x.2.2.2.2.1 ^ 2 - 4 * x.2.2.2.2.1 * x.2.2.2.2.2.1 - 4 * x.2.2.2.2.2.1 ^ 2 - 5 * x.2.2.2.2.2.2 + 5 = 0
def target (x : St) : Prop := x.1-x.2.2.2.2.1 ^ 2+5 * x.2.2.2.2.2.2 = 0
theorem inductiveInv (n : Nat) : inv (seq n) := by
 induction n with
 | zero => unfold inv; decide +kernel
 | succ n ih => rw [seq]; simp only [inv,act] at *; grind
theorem result (n : Nat) : target (seq n) := by
 have h := inductiveInv n
 simp only [inv,target] at *
 grind
#print axioms result
end A360278
namespace A153367
abbrev St := Int × Int × Int × Int × Int × Int × Int
def act (x : St) : St := (5 * x.2.1-5 * x.1, 5 * (5 * x.2.1-5 * x.1)-5 * x.2.1, 5 * x.2.2.1, x.2.2.2.1+x.2.2.2.2.1, x.2.2.2.1+2 * x.2.2.2.2.1, x.2.2.2.2.2.1+x.2.2.2.2.2.2, x.2.2.2.2.2.1+2 * x.2.2.2.2.2.2)
def seq : Nat → St
 | 0 => (14, 50, 1, 7, 11, 5, 8)
 | n+1 => act (seq n)
def inv (x : St) : Prop := x.1 - 2 * x.2.2.1 * x.2.2.2.1 = 0 ∧ 5 * x.2.1 - 20 * x.2.2.1 * x.2.2.2.1 - 10 * x.2.2.1 * x.2.2.2.2.1 = 0
def target (x : St) : Prop := x.1-2 * x.2.2.1 * x.2.2.2.1 = 0
theorem inductiveInv (n : Nat) : inv (seq n) := by
 induction n with
 | zero => unfold inv; decide +kernel
 | succ n ih => rw [seq]; simp only [inv,act] at *; grind
theorem result (n : Nat) : target (seq n) := by
 have h := inductiveInv n
 simp only [inv,target] at *
 grind
#print axioms result
end A153367
namespace A153367odd
abbrev St := Int × Int × Int × Int × Int × Int × Int
def act (x : St) : St := (5 * x.2.1-5 * x.1, 5 * (5 * x.2.1-5 * x.1)-5 * x.2.1, 5 * x.2.2.1, x.2.2.2.1+x.2.2.2.2.1, x.2.2.2.1+2 * x.2.2.2.2.1, x.2.2.2.2.2.1+x.2.2.2.2.2.2, x.2.2.2.2.2.1+2 * x.2.2.2.2.2.2)
def seq : Nat → St
 | 0 => (14, 50, 1, 7, 11, 5, 8)
 | n+1 => act (seq n)
def inv (x : St) : Prop := x.2.1 - 10 * x.2.2.1 * x.2.2.2.2.2.1 = 0 ∧ -25 * x.1 + 150 * x.2.2.1 * x.2.2.2.2.2.1 - 50 * x.2.2.1 * x.2.2.2.2.2.2 = 0
def target (x : St) : Prop := x.2.1-10 * x.2.2.1 * x.2.2.2.2.2.1 = 0
theorem inductiveInv (n : Nat) : inv (seq n) := by
 induction n with
 | zero => unfold inv; decide +kernel
 | succ n ih => rw [seq]; simp only [inv,act] at *; grind
theorem result (n : Nat) : target (seq n) := by
 have h := inductiveInv n
 simp only [inv,target] at *
 grind
#print axioms result
end A153367odd
