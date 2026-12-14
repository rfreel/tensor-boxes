import Base
import Algebra
open Learn
set_option maxRecDepth 8000
set_option maxHeartbeats 8000000
theorem B144K59.sharp (c : Ch) (h : c ∈ B144K59.cs) : exactDegree 144 c := by
 have sepAll : ∀ u ∈ B144K59.cs, sep 144 u.p u.d := by decide +kernel
 have pos := (B144K59.ok.2.2.2 c h).1
 constructor
 · intro t
   have e := B144K59.tree c h t
   have z := Nat.mod_add_div (tensor 144 t ^ c.d) c.p
   exact ⟨tensor 144 t ^ c.d / c.p + 1, by rw [Nat.mul_add,Nat.mul_one]; omega⟩
 · exact lower (by omega) (sepAll c h) c.d (Nat.le_refl _)
theorem B144K1.sharp (c : Ch) (h : c ∈ B144K1.cs) : exactDegree 144 c := by
 have sepAll : ∀ u ∈ B144K1.cs, sep 144 u.p u.d := by decide +kernel
 have pos := (B144K1.ok.2.2.2 c h).1
 constructor
 · intro t
   have e := B144K1.tree c h t
   have z := Nat.mod_add_div (tensor 144 t ^ c.d) c.p
   exact ⟨tensor 144 t ^ c.d / c.p + 1, by rw [Nat.mul_add,Nat.mul_one]; omega⟩
 · exact lower (by omega) (sepAll c h) c.d (Nat.le_refl _)
theorem B104K4.sharp (c : Ch) (h : c ∈ B104K4.cs) : exactDegree 104 c := by
 have sepAll : ∀ u ∈ B104K4.cs, sep 104 u.p u.d := by decide +kernel
 have pos := (B104K4.ok.2.2.2 c h).1
 constructor
 · intro t
   have e := B104K4.tree c h t
   have z := Nat.mod_add_div (tensor 104 t ^ c.d) c.p
   exact ⟨tensor 104 t ^ c.d / c.p + 1, by rw [Nat.mul_add,Nat.mul_one]; omega⟩
 · exact lower (by omega) (sepAll c h) c.d (Nat.le_refl _)
theorem B104K1.sharp (c : Ch) (h : c ∈ B104K1.cs) : exactDegree 104 c := by
 have sepAll : ∀ u ∈ B104K1.cs, sep 104 u.p u.d := by decide +kernel
 have pos := (B104K1.ok.2.2.2 c h).1
 constructor
 · intro t
   have e := B104K1.tree c h t
   have z := Nat.mod_add_div (tensor 104 t ^ c.d) c.p
   exact ⟨tensor 104 t ^ c.d / c.p + 1, by rw [Nat.mul_add,Nat.mul_one]; omega⟩
 · exact lower (by omega) (sepAll c h) c.d (Nat.le_refl _)
theorem B174K6.sharp (c : Ch) (h : c ∈ B174K6.cs) : exactDegree 174 c := by
 have sepAll : ∀ u ∈ B174K6.cs, sep 174 u.p u.d := by decide +kernel
 have pos := (B174K6.ok.2.2.2 c h).1
 constructor
 · intro t
   have e := B174K6.tree c h t
   have z := Nat.mod_add_div (tensor 174 t ^ c.d) c.p
   exact ⟨tensor 174 t ^ c.d / c.p + 1, by rw [Nat.mul_add,Nat.mul_one]; omega⟩
 · exact lower (by omega) (sepAll c h) c.d (Nat.le_refl _)
theorem B174K4.sharp (c : Ch) (h : c ∈ B174K4.cs) : exactDegree 174 c := by
 have sepAll : ∀ u ∈ B174K4.cs, sep 174 u.p u.d := by decide +kernel
 have pos := (B174K4.ok.2.2.2 c h).1
 constructor
 · intro t
   have e := B174K4.tree c h t
   have z := Nat.mod_add_div (tensor 174 t ^ c.d) c.p
   exact ⟨tensor 174 t ^ c.d / c.p + 1, by rw [Nat.mul_add,Nat.mul_one]; omega⟩
 · exact lower (by omega) (sepAll c h) c.d (Nat.le_refl _)
theorem B92K32.sharp (c : Ch) (h : c ∈ B92K32.cs) : exactDegree 92 c := by
 have sepAll : ∀ u ∈ B92K32.cs, sep 92 u.p u.d := by decide +kernel
 have pos := (B92K32.ok.2.2.2 c h).1
 constructor
 · intro t
   have e := B92K32.tree c h t
   have z := Nat.mod_add_div (tensor 92 t ^ c.d) c.p
   exact ⟨tensor 92 t ^ c.d / c.p + 1, by rw [Nat.mul_add,Nat.mul_one]; omega⟩
 · exact lower (by omega) (sepAll c h) c.d (Nat.le_refl _)
theorem B92K1.sharp (c : Ch) (h : c ∈ B92K1.cs) : exactDegree 92 c := by
 have sepAll : ∀ u ∈ B92K1.cs, sep 92 u.p u.d := by decide +kernel
 have pos := (B92K1.ok.2.2.2 c h).1
 constructor
 · intro t
   have e := B92K1.tree c h t
   have z := Nat.mod_add_div (tensor 92 t ^ c.d) c.p
   exact ⟨tensor 92 t ^ c.d / c.p + 1, by rw [Nat.mul_add,Nat.mul_one]; omega⟩
 · exact lower (by omega) (sepAll c h) c.d (Nat.le_refl _)
