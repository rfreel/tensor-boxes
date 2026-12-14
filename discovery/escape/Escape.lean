import Sound
namespace Learn

theorem periodicLift {x p : Nat} (pos : 0 < x) (h : p ∣ x+1) (q : Nat) :
    ∃ z, x^(2*q) = 1+p*z := by
 have base : ∃ z, x^2 = 1+p*z := by
     obtain ⟨y,r⟩ := h
     refine ⟨y*(x-1),?_⟩
     rw [← Nat.mul_assoc,← r]
     generalize e : x-1 = t
     have f : x=t+1 := by omega
     rw [f]; grind
 obtain ⟨v,hv⟩ := base
 induction q with
 | zero => exact ⟨0,by simp⟩
 | succ q ih =>
   obtain ⟨w,hw⟩ := ih
   refine ⟨w+v+p*w*v,?_⟩
   rw [Nat.mul_succ,Nat.pow_add,hw,hv]
   grind

theorem moving {b a q : Nat} (hb : 1 < b) (ha : 0 < a) (hq : 0 < q) :
    Proper b (a*(1+2*q)) (b^a+1) := by
 have u := Nat.pow_pos (n:=a) (show 0 < b by omega)
 have v := Nat.pow_lt_pow_right hb (show a < a*(1+2*q) from by rw [Nat.mul_add,Nat.mul_one]; have := Nat.mul_pos ha (show 0 < 2*q by omega); omega)
 refine ⟨by omega,by omega,?_⟩
 obtain ⟨z,hz⟩ := periodicLift u (Nat.dvd_refl (b^a+1)) q
 rw [Nat.pow_mul,Nat.pow_add,Nat.pow_one,hz]
 exact ⟨1+b^a*z,by grind⟩

theorem avoid (b : Nat) (hb : 1 < b) (even : 2 ∣ b) (M : Nat) :
 ∃ a, 0 < a ∧ ∀ i, ¬Fixed b M (a*2^i) := by
 induction M with
 | zero =>
   refine ⟨1,by decide,?_⟩
   rintro i ⟨p,hp,le,_⟩; omega
 | succ m ih =>
   obtain ⟨a,ha,h⟩ := ih
   by_cases g : ∃ i : Nat, 1 < m+1 ∧ m+1 ∣ b^(a*2^i)+1
   · obtain ⟨i,gt,dv⟩ := g
     let t := a*2^i
     have ht : 0<t := Nat.mul_pos ha (Nat.two_pow_pos _)
     refine ⟨t*2,Nat.mul_pos ht (by decide),?_⟩
     rintro j ⟨p,hp,le,z⟩
     by_cases sm : p ≤ m
     · apply h (i+1+j)
       refine ⟨p,hp,sm,?_⟩
       rw [Nat.pow_add,Nat.pow_succ,← Nat.mul_assoc,← Nat.mul_assoc]
       exact z
     have pe : p = m+1 := by omega
     subst p
     obtain ⟨w,hw⟩ := periodicLift (Nat.pow_pos (n:=t) (show 0<b by omega)) dv (2^j)
     rw [Nat.mul_assoc,Nat.pow_mul,hw] at z
     have d : m+1 ∣ 2 := by
       apply (Nat.dvd_add_iff_left (Nat.dvd_mul_right (m+1) w)).mpr
       rwa [show 2+(m+1)*w=1+(m+1)*w+1 by omega]
     have l := Nat.le_of_dvd (by decide : 0<2) d
     have e : m+1 = 2 := by omega
     rw [e] at dv
     have bpow : 2 ∣ b^t := Nat.dvd_trans even (by simpa using Nat.pow_dvd_pow b (show 1 ≤ t from ht))
     have no : 2 ∣ 1 := (Nat.dvd_add_iff_right bpow).mpr dv
     exact (by decide : ¬ 2 ∣ 1) no
   · refine ⟨a,ha,?_⟩
     rintro i ⟨p,hp,le,z⟩
     by_cases sm : p ≤ m
     · exact h i ⟨p,hp,sm,z⟩
     have e : p=m+1 := by omega
     subst p
     exact g ⟨i,hp,z⟩

theorem beyond (b : Nat) (hb : 1 < b) (even : 2 ∣ b) : Separates b 2 := by
 intro M N
 have gt : 1 < b^3 := by simpa using Nat.pow_lt_pow_right hb (show 0 < 3 by decide)
 have e : 2 ∣ b^3 := Nat.dvd_trans even (by simpa using Nat.pow_dvd_pow b (show 1 ≤ 3 by decide))
 obtain ⟨a,ha,h⟩ := avoid (b^3) gt e M
 let u := a*2^N
 have hu : N < u := Nat.lt_of_lt_of_le (show N < 2^N from Nat.lt_two_pow_self) (Nat.le_mul_of_pos_left _ ha)
 refine ⟨u*3,by omega,⟨u,1,by omega,by decide,rfl⟩,?_,⟨b^u+1,moving hb (show 0<u by omega) (by decide : 0<1)⟩⟩
 rintro ⟨p,gtp,l,d⟩
 apply h N
 refine ⟨p,gtp,l,?_⟩
 rw [← Nat.pow_mul,Nat.mul_comm 3]
 exact d

theorem splitFactor (n : Nat) (hn : 0<n) : Power n ∨ Dynamic 2 n := by
 induction n using Nat.strongRecOn with
 | ind n ih =>
   by_cases one : n=1
   · left; exact ⟨0,one⟩
   have e := Nat.div_add_mod n 2
   rcases Nat.mod_two_eq_zero_or_one n with h|h
   · rcases ih (n/2) (by omega) (by omega) with ⟨s,hs⟩|⟨a,q,ha,hq,he⟩
     · exact .inl ⟨s+1,by rw [Nat.pow_succ,← hs]; omega⟩
     · exact .inr ⟨2*a,q,by omega,hq,by rw [Nat.mul_assoc,← he]; omega⟩
   · exact .inr ⟨1,n/2,by decide,by omega,by omega⟩

theorem disjoint (s : Nat) : ¬Dynamic 2 (2^s) := by
 induction s with
 | zero =>
   rintro ⟨a,q,ha,hq,e⟩
   have := Nat.le_mul_of_pos_left (1+2*q) ha
   omega
 | succ s ih =>
   rintro ⟨a,q,ha,hq,e⟩
   rw [Nat.pow_succ,Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm a 2,Nat.mul_assoc] at e
   apply ih
   have ev : a = 2*(a/2) := by omega
   refine ⟨a/2,q,by omega,hq,?_⟩
   have h := congrArg (fun r => r*q) ev
   simp only [Nat.mul_assoc] at h
   rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm _ 2,Nat.mul_assoc]
   omega

theorem exactClass (n : Nat) (hn : 0<n) : Dynamic 2 n ↔ ¬Power n := by
 constructor
 · rintro z ⟨s,rfl⟩; exact disjoint s z
 · intro np; exact (splitFactor n hn).resolve_left np

theorem neededPower {b n : Nat} (hb : 1 < b) (hn : 0<n) (h : prime (b^n+1)) :
    Power n := by
 rcases splitFactor n hn with p|⟨a,q,ha,hq,rfl⟩
 · exact p
 · obtain ⟨gt,lt,d⟩ := moving hb ha hq
   have := h.2 _ d
   omega
theorem notPeriodic (L N : Nat) (pos : 0 < L) : ¬ PeriodicAfter (Dynamic 2) L N := by
 intro h
 have growth : N < 2^N := Nat.lt_two_pow_self
 have step : ∀ i : Nat, ¬Dynamic 2 (2^N+L*i) := by
   intro i
   induction i with
   | zero => simpa using disjoint N
   | succ i ih =>
     rw [Nat.mul_succ,← Nat.add_assoc]
     intro z
     exact ih ((h _ (by omega)).mpr z)
 exact step (2*2^N) ⟨2^N,L,Nat.two_pow_pos _,pos,by grind⟩

theorem tensorFactor (b : Nat) (hb : 1 < b) (t : E) (ht : 0 < weight t)
    (q : Nat) (hq : 0 < q) :
    Proper b (weight t*(1+2*q)) (tensor b t+1) := by
 rw [semantics]; exact moving hb ht hq

theorem noFinite (b : Nat) (hb : 1 < b) (even : 2 ∣ b) (ps : List Nat) (N : Nat) :
    ∃ n, N<n ∧ Dynamic 2 n ∧ ¬prime (b^n+1) ∧
      ∀ p ∈ ps, 1 < p → ¬p ∣ b^n+1 := by
 obtain ⟨n,l,r,z,p,g,u,d⟩ := beyond b hb even ps.sum N
 refine ⟨n,l,r,fun a => ?_,?_⟩
 · have := a.2 _ d; omega
 · intro m hm gt dv
   apply z
   refine ⟨m,gt,?_,dv⟩
   clear z
   induction ps with
   | nil => simp at hm
   | cons x xs ih =>
     simp only [List.mem_cons] at hm
     rw [List.sum_cons]
     rcases hm with eq|mem
     · omega
     · have := ih mem; omega
end Learn
namespace Learn
theorem searchCertified : ∃ d, periodSearch 8 = some d ∧ validStride d ∧
    ∀ i, 0<i → validStride i → d ≤ i := by
 refine ⟨2,by decide,?_,?_⟩
 · intro x q hx hq
   simpa using (moving hx (show 0<1 by decide) hq).2.2
 · intro i hi v
   by_cases h : i=1
   · subst i
     have u := v 2 1 (by decide) (by decide)
     exact False.elim ((by decide : ¬ 2+1 ∣ 2^(1+1*1)+1) u)
   · omega

theorem nested {b c q : Nat} (hc : 1<c) (hq : 0<q) (eq : b=c^(1+2*q)) :
    ∀ n : Nat, 0<n → Proper b n (c^n+1) := by
 intro n hn
 have h := moving hc hn hq
 unfold Proper at *
 rw [eq,← Nat.pow_mul,Nat.mul_comm (1+2*q)]
 exact h

theorem rootBad {b c q : Nat} (hc : 1<c) (hq : 0<q) (eq : b=c^(1+2*q))
    (g : Nat.gcd (1+1) (b-1)=1) : bad b 1 := by
 intro n hn pr
 unfold term at pr
 rw [g,Nat.div_one,Nat.one_mul] at pr
 obtain ⟨l,u,d⟩ := nested hc hq eq n hn
 have := pr.2 _ d
 omega
end Learn
namespace Learn
theorem residual {b k : Nat} (hb : 1 < b) (hk : 1 < k)
    (g : Nat.gcd (1+1) (b-1)=1) (h : leastK b k) :
    ∃ s : Nat, prime (b^(2^s)+1) := by
 apply Classical.byContradiction
 intro no
 apply h.2.2 1 (by decide) hk
 intro n hn p
 unfold term at p
 rw [g,Nat.div_one,Nat.one_mul] at p
 obtain ⟨s,rfl⟩ := neededPower hb hn p
 exact no ⟨s,p⟩
end Learn
