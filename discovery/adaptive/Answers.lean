import Sound
import Learned
open Learn Box
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000
theorem Power2.valid : Holds Power2.box Power2.inv := by
 apply Box.sound
 constructor <;> simp only [Power2.box,Power2.inv] <;> intros <;> grind
theorem Power4.valid : Holds Power4.box Power4.inv := by
 apply Box.sound
 constructor <;> simp only [Power4.box,Power4.inv] <;> intros <;> grind
theorem Power7.valid : Holds Power7.box Power7.inv := by
 apply Box.sound
 constructor <;> simp only [Power7.box,Power7.inv] <;> intros <;> grind
theorem Warp.valid : Holds Warp.box Warp.inv := by
 apply Box.sound
 constructor <;> simp only [Warp.box,Warp.inv] <;> intros <;> grind
theorem B144K59.ok : OK 144 59 2 B144K59.cs := by decide +kernel
theorem B144K59.degree (c : Ch) (h : c ∈ B144K59.cs) : 144^c.d % c.p = 1 ∧ ∀ i, 0 < i → 144^i % c.p = 1 → c.d ≤ i := minimal (B144K59.ok.2.2.2 c h)
theorem B144K59.tree (c : Ch) (h : c ∈ B144K59.cs) (t : E) : tensor 144 t ^ c.d % c.p = 1 := channel (B144K59.ok.2.2.2 c h) t
theorem B144K59.upper : bad 144 59 := cover B144K59.ok (by decide +kernel)
theorem B144K1.ok : OK 144 1 8 B144K1.cs := by decide +kernel
theorem B144K1.degree (c : Ch) (h : c ∈ B144K1.cs) : 144^c.d % c.p = 1 ∧ ∀ i, 0 < i → 144^i % c.p = 1 → c.d ≤ i := minimal (B144K1.ok.2.2.2 c h)
theorem B144K1.tree (c : Ch) (h : c ∈ B144K1.cs) (t : E) : tensor 144 t ^ c.d % c.p = 1 := channel (B144K1.ok.2.2.2 c h) t
theorem B144K1.partialResult (n : Nat) (hn : 1 ≤ n) (h : safe 144 1 8 B144K1.cs (n%8) = true) : ¬ prime (term 144 1 n) := exclude B144K1.ok n hn h
theorem B144K1.needed (n : Nat) (hn : 1 ≤ n) (pr : prime (term 144 1 n)) : n%8 ∈ [0] := obstruction B144K1.ok _ (by decide +kernel) n hn pr
theorem B144K1.nonempty : safe 144 1 8 B144K1.cs 1 = true ∧ 1 < 8 := by decide +kernel
theorem B104K4.ok : OK 104 4 2 B104K4.cs := by decide +kernel
theorem B104K4.degree (c : Ch) (h : c ∈ B104K4.cs) : 104^c.d % c.p = 1 ∧ ∀ i, 0 < i → 104^i % c.p = 1 → c.d ≤ i := minimal (B104K4.ok.2.2.2 c h)
theorem B104K4.tree (c : Ch) (h : c ∈ B104K4.cs) (t : E) : tensor 104 t ^ c.d % c.p = 1 := channel (B104K4.ok.2.2.2 c h) t
theorem B104K4.upper : bad 104 4 := cover B104K4.ok (by decide +kernel)
theorem B104K1.ok : OK 104 1 8 B104K1.cs := by decide +kernel
theorem B104K1.degree (c : Ch) (h : c ∈ B104K1.cs) : 104^c.d % c.p = 1 ∧ ∀ i, 0 < i → 104^i % c.p = 1 → c.d ≤ i := minimal (B104K1.ok.2.2.2 c h)
theorem B104K1.tree (c : Ch) (h : c ∈ B104K1.cs) (t : E) : tensor 104 t ^ c.d % c.p = 1 := channel (B104K1.ok.2.2.2 c h) t
theorem B104K1.partialResult (n : Nat) (hn : 1 ≤ n) (h : safe 104 1 8 B104K1.cs (n%8) = true) : ¬ prime (term 104 1 n) := exclude B104K1.ok n hn h
theorem B104K1.needed (n : Nat) (hn : 1 ≤ n) (pr : prime (term 104 1 n)) : n%8 ∈ [0] := obstruction B104K1.ok _ (by decide +kernel) n hn pr
theorem B104K1.nonempty : safe 104 1 8 B104K1.cs 1 = true ∧ 1 < 8 := by decide +kernel
theorem B174K6.ok : OK 174 6 2 B174K6.cs := by decide +kernel
theorem B174K6.degree (c : Ch) (h : c ∈ B174K6.cs) : 174^c.d % c.p = 1 ∧ ∀ i, 0 < i → 174^i % c.p = 1 → c.d ≤ i := minimal (B174K6.ok.2.2.2 c h)
theorem B174K6.tree (c : Ch) (h : c ∈ B174K6.cs) (t : E) : tensor 174 t ^ c.d % c.p = 1 := channel (B174K6.ok.2.2.2 c h) t
theorem B174K6.upper : bad 174 6 := cover B174K6.ok (by decide +kernel)
theorem B174K4.ok : OK 174 4 180 B174K4.cs := by decide +kernel
theorem B174K4.degree (c : Ch) (h : c ∈ B174K4.cs) : 174^c.d % c.p = 1 ∧ ∀ i, 0 < i → 174^i % c.p = 1 → c.d ≤ i := minimal (B174K4.ok.2.2.2 c h)
theorem B174K4.tree (c : Ch) (h : c ∈ B174K4.cs) (t : E) : tensor 174 t ^ c.d % c.p = 1 := channel (B174K4.ok.2.2.2 c h) t
theorem B174K4.partialResult (n : Nat) (hn : 1 ≤ n) (h : safe 174 4 180 B174K4.cs (n%180) = true) : ¬ prime (term 174 4 n) := exclude B174K4.ok n hn h
theorem B174K4.needed (n : Nat) (hn : 1 ≤ n) (pr : prime (term 174 4 n)) : n%180 ∈ [3, 7, 15, 23, 27, 35, 39, 43, 47, 55, 59, 63, 75, 83, 87, 95, 99, 107, 115, 119, 123, 127, 135, 143, 147, 155, 159, 163, 167, 179] := obstruction B174K4.ok _ (by decide +kernel) n hn pr
theorem B174K4.nonempty : safe 174 4 180 B174K4.cs 0 = true ∧ 0 < 180 := by decide +kernel
theorem B92K32.ok : OK 92 32 2 B92K32.cs := by decide +kernel
theorem B92K32.degree (c : Ch) (h : c ∈ B92K32.cs) : 92^c.d % c.p = 1 ∧ ∀ i, 0 < i → 92^i % c.p = 1 → c.d ≤ i := minimal (B92K32.ok.2.2.2 c h)
theorem B92K32.tree (c : Ch) (h : c ∈ B92K32.cs) (t : E) : tensor 92 t ^ c.d % c.p = 1 := channel (B92K32.ok.2.2.2 c h) t
theorem B92K32.upper : bad 92 32 := cover B92K32.ok (by decide +kernel)
theorem B92K1.ok : OK 92 1 4 B92K1.cs := by decide +kernel
theorem B92K1.degree (c : Ch) (h : c ∈ B92K1.cs) : 92^c.d % c.p = 1 ∧ ∀ i, 0 < i → 92^i % c.p = 1 → c.d ≤ i := minimal (B92K1.ok.2.2.2 c h)
theorem B92K1.tree (c : Ch) (h : c ∈ B92K1.cs) (t : E) : tensor 92 t ^ c.d % c.p = 1 := channel (B92K1.ok.2.2.2 c h) t
theorem B92K1.partialResult (n : Nat) (hn : 1 ≤ n) (h : safe 92 1 4 B92K1.cs (n%4) = true) : ¬ prime (term 92 1 n) := exclude B92K1.ok n hn h
theorem B92K1.needed (n : Nat) (hn : 1 ≤ n) (pr : prime (term 92 1 n)) : n%4 ∈ [0] := obstruction B92K1.ok _ (by decide +kernel) n hn pr
theorem B92K1.nonempty : safe 92 1 4 B92K1.cs 1 = true ∧ 1 < 4 := by decide +kernel
