import Answers
open Learn
theorem rejected : ¬OK 168 4174 1 [⟨167,1⟩] := by decide +kernel
theorem cancelled : 167 ∣ 4174*168^1+1 ∧ ¬167 ∣ term 168 4174 1 := by decide +kernel
theorem oddCounter : ¬Separates 3 2 := by
 intro h
 obtain ⟨n,_,_,no,_⟩ := h 2 0
 apply no
 refine ⟨2,by decide,by decide,?_⟩
 have hh : 3^n % 2 = 1 := by rw [Nat.pow_mod]; change 1^n % 2 = 1; simp
 exact Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod,hh])
theorem invalidStride : ¬validStride 3 := fun h =>
 (by decide : ¬2+1 ∣ 2^(1+3*1)+1) (h 2 1 (by decide) (by decide))
#print axioms cancelled
#print axioms rejected
#print axioms oddCounter
#print axioms invalidStride
