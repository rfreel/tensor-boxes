import Spec
import Kernel
namespace Learn

theorem semantics (b : Nat) (t : E) : tensor b t = b ^ weight t := by
 induction t <;> simp_all [tensor,weight,Nat.pow_succ,Nat.pow_add]

theorem minimal {b : Nat} {c : Ch} (h : fits b c) :
    b^c.d % c.p = 1 ∧ ∀ i, 0 < i → b^i % c.p = 1 → c.d ≤ i := by
 refine ⟨h.2.2.1, ?_⟩
 intro i hi he
 apply Nat.le_of_not_gt
 intro lt
 exact h.2.2.2 i (List.mem_range.mpr lt) (by omega) he

theorem reduce {b L : Nat} {c : Ch} (f : fits b c) (h : c.d ∣ L) (n : Nat) :
    b^n % c.p = b^(n%L) % c.p := by
 obtain ⟨q,hq⟩ := Nat.dvd_trans h (Nat.dvd_mul_right L (n/L))
 have e : b^(L*(n/L)) % c.p = 1 := by
  rw [hq,Nat.pow_mul,Nat.pow_mod,f.2.2.1,Nat.one_pow,Nat.mod_eq_of_lt f.1]
 conv => lhs; arg 1; arg 2; rw [← Nat.mod_add_div n L]
 rw [Nat.pow_add,Nat.mul_mod,e,Nat.mul_one,Nat.mod_mod]

theorem channel {b : Nat} {c : Ch} (f : fits b c) (t : E) :
    tensor b t ^ c.d % c.p = 1 := by
 rw [semantics,← Nat.pow_mul,Nat.mul_comm,Nat.pow_mul,Nat.pow_mod,
     f.2.2.1,Nat.one_pow,Nat.mod_eq_of_lt f.1]

theorem exclude {b k L : Nat} {cs : List Ch} (h : OK b k L cs) (n : Nat)
 (hn : 1 ≤ n) (s : safe b k L cs (n%L) = true) : ¬ prime (term b k n) := by
 obtain ⟨c,hc,hc'⟩ := List.any_eq_true.mp s
 simp [hit] at hc'
 obtain ⟨dv,lo,up,z⟩ := hc'
 have e := reduce (h.2.2.2 c hc) dv n
 have eq : (k*b^n+1)%c.p = 0 := by
  rw [← z,Nat.add_mod,Nat.add_mod (k*b^(n%L)),Nat.mul_mod,
    Nat.mul_mod k (b^(n%L)),e]
 have l : b ≤ b^n := by simpa using Nat.pow_le_pow_right (n:=b) (by have := h.2.1; omega) hn
 have := Nat.mul_le_mul_left k l
 unfold term
 rw [h.2.2.1,Nat.div_one]
 intro a
 have := a.2 c.p (Nat.dvd_of_mod_eq_zero eq)
 omega

theorem cover {b k L : Nat} {cs : List Ch} (h : OK b k L cs)
 (all : ∀ r ∈ List.range L, safe b k L cs r = true) : bad b k :=
 fun n hn => exclude h n hn (all _ (List.mem_range.mpr (Nat.mod_lt n h.1)))
end Learn
namespace Learn
theorem witness {b j n : Nat} (hn : 1 ≤ n)
    (w : checkPrime (term b j n) = true) : ¬ bad b j := by
 intro h
 apply h n hn
 generalize term b j n = m at *
 simp [checkPrime] at w
 refine ⟨w.1,?_⟩
 intro p hp
 have := Nat.le_of_dvd (by omega : 0 < m) hp
 by_cases a : p < m
 · have := w.2 p a
   have : p ≠ 0 := by
    intro e
    subst p
    simp at hp
    omega
   grind
 · omega
end Learn
namespace Learn
theorem assemble {b k : Nat} (pos : 0 < k) (up : bad b k)
    (lo : ∀ j ∈ List.range k, j ≠ 0 → ¬bad b j) : leastK b k :=
 ⟨pos,up,fun j hj hk => lo j (List.mem_range.mpr hk) (by omega)⟩
theorem obstruction {b k L : Nat} {cs : List Ch} (h : OK b k L cs)
 (gaps : List Nat) (g : ∀ r ∈ List.range L, safe b k L cs r = false ↔ r ∈ gaps)
 (n : Nat) (hn : 1 ≤ n) (pr : prime (term b k n)) : n%L ∈ gaps := by
 apply (g _ (List.mem_range.mpr (Nat.mod_lt n h.1))).mp
 cases hs : safe b k L cs (n%L) with
 | false => rfl
 | true => exact False.elim (exclude h n hn hs pr)
end Learn
namespace Learn
theorem finiteLower {b k : Nat} (ns : List Nat)
    (h : ∀ j ∈ List.range k, j ≠ 0 →
      1 ≤ ns[j]?.getD 0 ∧ checkPrime (term b j (ns[j]?.getD 0)) = true) :
    ∀ j ∈ List.range k, j ≠ 0 → ¬bad b j := by
 intro j hj e
 exact witness (h j hj e).1 (h j hj e).2
end Learn
