import Inputs
set_option maxHeartbeats 4000000
namespace A047618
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
theorem inhabitedSource : ListsResidues direct := by
 unfold ListsResidues direct Good
 refine ⟨rfl,?_⟩
 intro n
 have : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
 rcases this with h|h|h <;> refine ⟨?_,?_,?_⟩ <;> intros <;> omega

theorem interpret (a : Nat → Nat) (ha : ListsResidues a) (n : Nat) :
    A047618.seq n = ((a n : Int), (a (n+1) : Int), (a (n+2) : Int), (n : Int)+1) := by
 have e : ∀ i, a i = direct i := by
  intro i
  induction i with
  | zero => exact ha.1
  | succ i ih =>
    have h := ha.2 i
    have d := inhabitedSource.2 i
    exact Nat.le_antisymm (h.2.2 _ (inhabitedSource.2 (i+1)).1 (ih ▸ d.2.1))
      (d.2.2 _ (ha.2 (i+1)).1 (by rw [← ih]; exact h.2.1))
 simp only [e,direct]
 induction n with
 | zero => rfl
 | succ n ih =>
   rw [A047618.seq,ih]
   simp only [A047618.act,Prod.mk.injEq]
   refine ⟨True.intro,True.intro,?_,?_⟩ <;> omega
theorem original (a : Nat → Nat) (h : ListsResidues a) (n : Nat) :
    a n + a (n+1) + a (n+2) + 1 = 8*(n+1)
 := by
 have ht := A047618.result n
 rw [interpret a h n] at ht
 simp only [A047618.target] at ht
 omega
