import Sound
namespace Learn

def poly (a : Nat → Nat) (x : Nat) : Nat → Nat
 | 0 => 0
 | n+1 => poly a x n + a n * x^n

def sep (b p d : Nat) := ∀ j ∈ List.range d, ∀ i ∈ List.range j,
 Nat.gcd p (b^i + (p - b^j%p)) = 1

instance (b p d : Nat) : Decidable (sep b p d) := by unfold sep; infer_instance

theorem transform (b l x m : Nat) (a : Nat → Nat) :
 poly (fun i => (b^i + l)*a i) x m =
 poly a (x*b) m + l*poly a x m := by
 induction m with
 | zero => simp [poly]
 | succ m ih =>
   simp only [poly,ih,Nat.mul_pow]
   grind

theorem sumDiv {p x m : Nat} {a : Nat → Nat}
 (h : ∀ i, i < m → p ∣ a i) : p ∣ poly a x m := by
 induction m with
 | zero => exact Nat.dvd_zero p
 | succ m ih =>
   rw [poly]
   exact Nat.dvd_add (ih (fun i e => h i (by omega))) (Nat.dvd_mul_right_of_dvd (h m (by omega)) _)

theorem lower {p b d : Nat} (pos : 0 < p) (s : sep b p d)
 (m : Nat) (bound : m ≤ d) (a : Nat → Nat)
 (h : ∀ t, p ∣ poly a (tensor b t) m) : ∀ i, i < m → p ∣ a i := by
 induction m generalizing a with
 | zero => intros; omega
 | succ m ih =>
   let l := p - b^m%p
   let f := fun i => (b^i+l)*a i
   have kill : p ∣ b^m + l := by
     have e := Nat.mod_add_div (b^m) p
     have u := Nat.mod_lt (b^m) pos
     exact ⟨b^m/p+1,by rw [Nat.mul_add,Nat.mul_one]; unfold l; omega⟩
   have hz : ∀ t, p ∣ poly f (tensor b t) m := by
     intro t
     have w : p ∣ poly f (tensor b t) (m+1) := by
       unfold f
       rw [transform]
       exact Nat.dvd_add (h (.tick t)) (Nat.dvd_mul_left_of_dvd (h t) _)
     rw [poly] at w
     exact (Nat.dvd_add_iff_left (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right_of_dvd kill (a m)) _)).mpr w
   have small : ∀ i, i < m → p ∣ a i := by
     intro i e
     have cp : Nat.Coprime p (b^i+l) := s m (List.mem_range.mpr bound) i (List.mem_range.mpr e)
     exact cp.dvd_of_dvd_mul_left (ih (by omega) f hz i e)
   intro i hi
   by_cases lt : i < m
   · exact small i lt
   have eq : i = m := by omega
   subst i
   have u := h .unit
   rw [poly,tensor,Nat.one_pow,Nat.mul_one] at u
   exact (Nat.dvd_add_iff_right (sumDiv small)).mpr u
end Learn
namespace Learn
def exactDegree (b : Nat) (c : Ch) :=
  (∀ t, c.p ∣ (c.p-1) + tensor b t ^ c.d) ∧
  (∀ a : Nat → Nat, (∀ t, c.p ∣ poly a (tensor b t) c.d) →
    ∀ i, i < c.d → c.p ∣ a i)
end Learn
