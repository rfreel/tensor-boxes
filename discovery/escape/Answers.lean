import Escape
import Learned
open Learn
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
theorem stride  : ∃ d, periodSearch 8 = some d ∧ validStride d ∧ ∀ i, 0<i → validStride i → d ≤ i := searchCertified
theorem nonperiodic (L N : Nat) (h : 0<L) : ¬PeriodicAfter (Dynamic 2) L N := notPeriodic L N h
theorem escapeAll (b : Nat) (h : 1<b) (e : 2 ∣ b) : Separates b 2 := beyond b h e
theorem finiteFailure (b : Nat) (h : 1<b) (e : 2 ∣ b) (ps : List Nat) (N : Nat) : ∃ n, N<n ∧ Dynamic 2 n ∧ ¬prime (b^n+1) ∧ ∀ p ∈ ps, 1<p → ¬p ∣ b^n+1 := noFinite b h e ps N
theorem exponents (n : Nat) (h : 0<n) : Dynamic 2 n ↔ ¬Power n := exactClass n h
theorem tensorRule (b : Nat) (hb : 1<b) (t : E) (ht : 0<weight t) (q : Nat) (hq : 0<q) : Proper b (weight t*(1+2*q)) (tensor b t+1) := tensorFactor b hb t ht q hq
theorem B8K3.ok : OK 8 3 20 B8K3.cs := by decide +kernel
theorem B8K3.necessary (n : Nat) (hn : 0<n) (p : prime (term 8 3 n)) : n%20 ∈ [0, 2, 3, 4, 6, 7, 8, 10, 11, 12, 14, 15, 16, 18] := obstruction B8K3.ok _ (by decide +kernel) n hn p
theorem B8K1.ok : OK 8 1 4 B8K1.cs := by decide +kernel
theorem B8K1.necessary (n : Nat) (hn : 0<n) (p : prime (term 8 1 n)) : n%4 ∈ [0] := obstruction B8K1.ok _ (by decide +kernel) n hn p
theorem B8K1.strict : Separates 8 2 := beyond 8 (by decide) (by decide)
theorem B8K1.factor (u q : Nat) (hu : 0<u) (hq : 0<q) : Proper 8 (u*(1+2*q)) (8^u+1) := moving (by decide) hu hq
theorem B8K1.needed (n : Nat) (hn : 0<n) (p : prime (8^n+1)) : Power n := neededPower (by decide) hn p
theorem B8K1.residual (h : leastK 8 3) : ∃ s : Nat, prime (8^(2^s)+1) := Learn.residual (by decide) (by decide) (by decide) h
theorem B8K1.nested : bad 8 1 := rootBad (c:=2) (q:=1) (by decide) (by decide) (by decide) (by decide)
theorem B8K1.refute : ¬leastK 8 3 := fun h => h.2.2 1 (by decide) (by decide) B8K1.nested
theorem B64K9.ok : OK 64 9 30 B64K9.cs := by decide +kernel
theorem B64K9.necessary (n : Nat) (hn : 0<n) (p : prime (term 64 9 n)) : n%30 ∈ [1, 7, 9, 15, 19, 21, 25, 27] := obstruction B64K9.ok _ (by decide +kernel) n hn p
theorem B64K1.ok : OK 64 1 4 B64K1.cs := by decide +kernel
theorem B64K1.necessary (n : Nat) (hn : 0<n) (p : prime (term 64 1 n)) : n%4 ∈ [0] := obstruction B64K1.ok _ (by decide +kernel) n hn p
theorem B64K1.strict : Separates 64 2 := beyond 64 (by decide) (by decide)
theorem B64K1.factor (u q : Nat) (hu : 0<u) (hq : 0<q) : Proper 64 (u*(1+2*q)) (64^u+1) := moving (by decide) hu hq
theorem B64K1.needed (n : Nat) (hn : 0<n) (p : prime (64^n+1)) : Power n := neededPower (by decide) hn p
theorem B64K1.residual (h : leastK 64 9) : ∃ s : Nat, prime (64^(2^s)+1) := Learn.residual (by decide) (by decide) (by decide) h
theorem B64K1.nested : bad 64 1 := rootBad (c:=4) (q:=1) (by decide) (by decide) (by decide) (by decide)
theorem B64K1.refute : ¬leastK 64 9 := fun h => h.2.2 1 (by decide) (by decide) B64K1.nested
theorem B216K1.ok : OK 216 1 40 B216K1.cs := by decide +kernel
theorem B216K1.necessary (n : Nat) (hn : 0<n) (p : prime (term 216 1 n)) : n%40 ∈ [0, 4, 8, 12, 16, 24, 28, 32, 36] := obstruction B216K1.ok _ (by decide +kernel) n hn p
theorem B216K1.strict : Separates 216 2 := beyond 216 (by decide) (by decide)
theorem B216K1.factor (u q : Nat) (hu : 0<u) (hq : 0<q) : Proper 216 (u*(1+2*q)) (216^u+1) := moving (by decide) hu hq
theorem B216K1.needed (n : Nat) (hn : 0<n) (p : prime (216^n+1)) : Power n := neededPower (by decide) hn p
theorem B216K1.residual (h : leastK 216 29) : ∃ s : Nat, prime (216^(2^s)+1) := Learn.residual (by decide) (by decide) (by decide) h
theorem B216K1.nested : bad 216 1 := rootBad (c:=6) (q:=1) (by decide) (by decide) (by decide) (by decide)
theorem B216K1.refute : ¬leastK 216 29 := fun h => h.2.2 1 (by decide) (by decide) B216K1.nested
theorem B1000K7.ok : OK 1000 7 180 B1000K7.cs := by decide +kernel
theorem B1000K7.necessary (n : Nat) (hn : 0<n) (p : prime (term 1000 7 n)) : n%180 ∈ [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 24, 26, 27, 28, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 84, 86, 87, 88, 90, 91, 93, 94, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124, 126, 127, 128, 129, 130, 132, 133, 134, 135, 136, 138, 139, 140, 141, 142, 144, 146, 147, 148, 150, 151, 152, 153, 154, 156, 157, 158, 159, 160, 162, 163, 164, 165, 166, 168, 169, 170, 171, 172, 174, 175, 176, 177, 178] := obstruction B1000K7.ok _ (by decide +kernel) n hn p
theorem B1000K1.ok : OK 1000 1 8 B1000K1.cs := by decide +kernel
theorem B1000K1.necessary (n : Nat) (hn : 0<n) (p : prime (term 1000 1 n)) : n%8 ∈ [0] := obstruction B1000K1.ok _ (by decide +kernel) n hn p
theorem B1000K1.strict : Separates 1000 2 := beyond 1000 (by decide) (by decide)
theorem B1000K1.factor (u q : Nat) (hu : 0<u) (hq : 0<q) : Proper 1000 (u*(1+2*q)) (1000^u+1) := moving (by decide) hu hq
theorem B1000K1.needed (n : Nat) (hn : 0<n) (p : prime (1000^n+1)) : Power n := neededPower (by decide) hn p
theorem B1000K1.residual (h : leastK 1000 7) : ∃ s : Nat, prime (1000^(2^s)+1) := Learn.residual (by decide) (by decide) (by decide) h
theorem B1000K1.nested : bad 1000 1 := rootBad (c:=10) (q:=1) (by decide) (by decide) (by decide) (by decide)
theorem B1000K1.refute : ¬leastK 1000 7 := fun h => h.2.2 1 (by decide) (by decide) B1000K1.nested
theorem B2K78557.ok : OK 2 78557 36 B2K78557.cs := by decide +kernel
theorem B2K78557.fixed : bad 2 78557 := cover B2K78557.ok (by decide +kernel)
theorem B2K21181.ok : OK 2 21181 120 B2K21181.cs := by decide +kernel
theorem B2K21181.necessary (n : Nat) (hn : 0<n) (p : prime (term 2 21181 n)) : n%120 ∈ [20, 44, 68, 92] := obstruction B2K21181.ok _ (by decide +kernel) n hn p
theorem B144K59.ok : OK 144 59 2 B144K59.cs := by decide +kernel
theorem B144K59.fixed : bad 144 59 := cover B144K59.ok (by decide +kernel)
theorem B144K1.ok : OK 144 1 8 B144K1.cs := by decide +kernel
theorem B144K1.necessary (n : Nat) (hn : 0<n) (p : prime (term 144 1 n)) : n%8 ∈ [0] := obstruction B144K1.ok _ (by decide +kernel) n hn p
theorem B144K1.strict : Separates 144 2 := beyond 144 (by decide) (by decide)
theorem B144K1.factor (u q : Nat) (hu : 0<u) (hq : 0<q) : Proper 144 (u*(1+2*q)) (144^u+1) := moving (by decide) hu hq
theorem B144K1.needed (n : Nat) (hn : 0<n) (p : prime (144^n+1)) : Power n := neededPower (by decide) hn p
theorem B144K1.residual (h : leastK 144 59) : ∃ s : Nat, prime (144^(2^s)+1) := Learn.residual (by decide) (by decide) (by decide) h
theorem B104K4.ok : OK 104 4 2 B104K4.cs := by decide +kernel
theorem B104K4.fixed : bad 104 4 := cover B104K4.ok (by decide +kernel)
theorem B104K1.ok : OK 104 1 8 B104K1.cs := by decide +kernel
theorem B104K1.necessary (n : Nat) (hn : 0<n) (p : prime (term 104 1 n)) : n%8 ∈ [0] := obstruction B104K1.ok _ (by decide +kernel) n hn p
theorem B104K1.strict : Separates 104 2 := beyond 104 (by decide) (by decide)
theorem B104K1.factor (u q : Nat) (hu : 0<u) (hq : 0<q) : Proper 104 (u*(1+2*q)) (104^u+1) := moving (by decide) hu hq
theorem B104K1.needed (n : Nat) (hn : 0<n) (p : prime (104^n+1)) : Power n := neededPower (by decide) hn p
theorem B104K1.residual (h : leastK 104 4) : ∃ s : Nat, prime (104^(2^s)+1) := Learn.residual (by decide) (by decide) (by decide) h
theorem B174K6.ok : OK 174 6 2 B174K6.cs := by decide +kernel
theorem B174K6.fixed : bad 174 6 := cover B174K6.ok (by decide +kernel)
theorem B174K4.ok : OK 174 4 180 B174K4.cs := by decide +kernel
theorem B174K4.necessary (n : Nat) (hn : 0<n) (p : prime (term 174 4 n)) : n%180 ∈ [3, 7, 15, 23, 27, 35, 39, 43, 47, 55, 59, 63, 75, 83, 87, 95, 99, 107, 115, 119, 123, 127, 135, 143, 147, 155, 159, 163, 167, 179] := obstruction B174K4.ok _ (by decide +kernel) n hn p
theorem B92K32.ok : OK 92 32 2 B92K32.cs := by decide +kernel
theorem B92K32.fixed : bad 92 32 := cover B92K32.ok (by decide +kernel)
theorem B92K1.ok : OK 92 1 4 B92K1.cs := by decide +kernel
theorem B92K1.necessary (n : Nat) (hn : 0<n) (p : prime (term 92 1 n)) : n%4 ∈ [0] := obstruction B92K1.ok _ (by decide +kernel) n hn p
theorem B92K1.strict : Separates 92 2 := beyond 92 (by decide) (by decide)
theorem B92K1.factor (u q : Nat) (hu : 0<u) (hq : 0<q) : Proper 92 (u*(1+2*q)) (92^u+1) := moving (by decide) hu hq
theorem B92K1.needed (n : Nat) (hn : 0<n) (p : prime (92^n+1)) : Power n := neededPower (by decide) hn p
theorem B92K1.residual (h : leastK 92 32) : ∃ s : Nat, prime (92^(2^s)+1) := Learn.residual (by decide) (by decide) (by decide) h
theorem B86K28.ok : OK 86 28 2 B86K28.cs := by decide +kernel
theorem B86K28.fixed : bad 86 28 := cover B86K28.ok (by decide +kernel)
theorem B86K1.ok : OK 86 1 72 B86K1.cs := by decide +kernel
theorem B86K1.necessary (n : Nat) (hn : 0<n) (p : prime (term 86 1 n)) : n%72 ∈ [0, 4, 8, 12, 16, 20, 24, 28, 32, 40, 44, 48, 52, 56, 60, 64, 68] := obstruction B86K1.ok _ (by decide +kernel) n hn p
theorem B86K1.strict : Separates 86 2 := beyond 86 (by decide) (by decide)
theorem B86K1.factor (u q : Nat) (hu : 0<u) (hq : 0<q) : Proper 86 (u*(1+2*q)) (86^u+1) := moving (by decide) hu hq
theorem B86K1.needed (n : Nat) (hn : 0<n) (p : prime (86^n+1)) : Power n := neededPower (by decide) hn p
theorem B86K1.residual (h : leastK 86 28) : ∃ s : Nat, prime (86^(2^s)+1) := Learn.residual (by decide) (by decide) (by decide) h
theorem B68K22.ok : OK 68 22 2 B68K22.cs := by decide +kernel
theorem B68K22.fixed : bad 68 22 := cover B68K22.ok (by decide +kernel)
theorem B68K1.ok : OK 68 1 8 B68K1.cs := by decide +kernel
theorem B68K1.necessary (n : Nat) (hn : 0<n) (p : prime (term 68 1 n)) : n%8 ∈ [0] := obstruction B68K1.ok _ (by decide +kernel) n hn p
theorem B68K1.strict : Separates 68 2 := beyond 68 (by decide) (by decide)
theorem B68K1.factor (u q : Nat) (hu : 0<u) (hq : 0<q) : Proper 68 (u*(1+2*q)) (68^u+1) := moving (by decide) hu hq
theorem B68K1.needed (n : Nat) (hn : 0<n) (p : prime (68^n+1)) : Power n := neededPower (by decide) hn p
theorem B68K1.residual (h : leastK 68 22) : ∃ s : Nat, prime (68^(2^s)+1) := Learn.residual (by decide) (by decide) (by decide) h
theorem B168K9244.ok : OK 168 9244 8 B168K9244.cs := by decide +kernel
theorem B168K9244.fixed : bad 168 9244 := cover B168K9244.ok (by decide +kernel)
theorem B168K1.ok : OK 168 1 8 B168K1.cs := by decide +kernel
theorem B168K1.necessary (n : Nat) (hn : 0<n) (p : prime (term 168 1 n)) : n%8 ∈ [0] := obstruction B168K1.ok _ (by decide +kernel) n hn p
theorem B168K1.strict : Separates 168 2 := beyond 168 (by decide) (by decide)
theorem B168K1.factor (u q : Nat) (hu : 0<u) (hq : 0<q) : Proper 168 (u*(1+2*q)) (168^u+1) := moving (by decide) hu hq
theorem B168K1.needed (n : Nat) (hn : 0<n) (p : prime (168^n+1)) : Power n := neededPower (by decide) hn p
theorem B168K1.residual (h : leastK 168 9244) : ∃ s : Nat, prime (168^(2^s)+1) := Learn.residual (by decide) (by decide) (by decide) h
theorem B122K40.ok : OK 122 40 2 B122K40.cs := by decide +kernel
theorem B122K40.fixed : bad 122 40 := cover B122K40.ok (by decide +kernel)
theorem B122K1.ok : OK 122 1 4 B122K1.cs := by decide +kernel
theorem B122K1.necessary (n : Nat) (hn : 0<n) (p : prime (term 122 1 n)) : n%4 ∈ [0] := obstruction B122K1.ok _ (by decide +kernel) n hn p
theorem B122K1.strict : Separates 122 2 := beyond 122 (by decide) (by decide)
theorem B122K1.factor (u q : Nat) (hu : 0<u) (hq : 0<q) : Proper 122 (u*(1+2*q)) (122^u+1) := moving (by decide) hu hq
theorem B122K1.needed (n : Nat) (hn : 0<n) (p : prime (122^n+1)) : Power n := neededPower (by decide) hn p
theorem B122K1.residual (h : leastK 122 40) : ∃ s : Nat, prime (122^(2^s)+1) := Learn.residual (by decide) (by decide) (by decide) h
