import Kernel
open Joint
namespace Lift
variable {b s : Nat} {A : Type}
def law (k : Nat) (D : Nat → A → A) (w : Nat → A) :=
  ∀ n, w n = D (n%k) (w (n/k))
def pull (d : Nat) (G : Nat → A → A) (w : Nat → A) :=
  ∀ n i, i<d → w (d*n+i)=G i (w n)

theorem liftRadix (D G : Nat → A → A) (w : Nat → A)
    (hb : 1<b) (_hs : 1<s) (step : law b D w)
    (init : ∀ i : Fin s, w i.val=G i.val (w 0))
    (sq : ∀ (r : Fin b) (i : Fin s) (x : A),
      D ((s*r.val+i.val)%b) (G ((s*r.val+i.val)/b) x) = G i.val (D r.val x)) :
    pull s G w := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro i hi
    by_cases z : n=0
    · subst n; simpa using init ⟨i,hi⟩
    let m := s*(n%b)+i
    have ml : m/b<s := by
      apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
      have u := Nat.mul_le_mul_left s (show n%b+1≤b by have := Nat.mod_lt n (show 0<b by omega); omega)
      rw [Nat.mul_succ] at u
      dsimp [m]; omega
    have e : s*n+i=m+b*(s*(n/b)) := by
      dsimp [m]
      rw [Nat.mul_left_comm b s,show s*(n%b)+i+s*(b*(n/b))=s*(n%b)+s*(b*(n/b))+i by omega,
          ← Nat.mul_add,Nat.mod_add_div]
    rw [step (s*n+i),e,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by omega),
        Nat.add_comm (m/b),ih (n/b) (Nat.div_lt_self (by omega) hb) _ ml,step n]
    exact sq ⟨n%b,Nat.mod_lt _ (by omega)⟩ ⟨i,hi⟩ _

theorem stepLaw (G : Nat → A → A) (w : Nat → A) (hs : 1<s)
    (f : pull s G w) : law s G w := by
  intro n
  have t := f (n/s) (n%s) (Nat.mod_lt _ (by omega))
  rw [Nat.div_add_mod] at t
  exact t

def times (g : A → A) (x : A) : Nat → A
  | 0 => x
  | k+1 => g (times g x k)
def tile (G : Nat → A → A) (s i : Nat) (x : A) := G (i%s) (G (i/s) x)
theorem tileLaw (G : Nat → A → A) (w : Nat → A) (hs : 1<s)
    (f : pull s G w) : law (s*s) (tile G s) w := by
  have t := stepLaw G w hs f
  intro n
  conv => lhs; rw [t n,t (n/s)]
  unfold tile
  rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right s s),Nat.div_div_eq_div_mul]
  have e : n%(s*s)/s=n/s%s := by
    have u := Nat.mod_add_div n (s*s)
    rw [Nat.mul_assoc] at u
    have h : n/s=n%(s*s)/s+s*(n/(s*s)) := by
      rw [← Nat.add_mul_div_left _ _ (show 0<s by omega),u]
    have lt : n%(s*s)/s < s := by
      apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
      exact Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega))
    rw [h,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt]
  rw [e]

theorem localEdge {k : Nat} (D : Nat → A → A) (w : Nat → A)
    (t : law k D w) (x : Nat) (h : x%k+1<k) :
    w (x+1)=D (x%k+1) (w (x/k)) := by
  have d := Nat.mod_add_div x k
  have e : x+1=x%k+1+k*(x/k) := by omega
  rw [t (x+1),e,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by omega),
      Nat.mod_eq_of_lt h,Nat.div_eq_of_lt h,Nat.zero_add]

theorem exclude (G : Nat → A → A) (w : Nat → A) (hs : 1<s) (f : pull s G w)
    (g : A → A) (good : Nat → Bool) (bound : Nat) (wait : Nat → Nat)
    (internal : ∀ i : Fin s, good i.val=true → i.val+1<s ∧
      ∀ a, G (i.val+1) a = g (G i.val a))
    (stop : ∀ i : Fin (s*s), let j := (i.val+wait i.val)%(s*s)
      wait i.val < 2*bound ∧ j+1<s*s ∧
      ∀ a, tile G s (j+1) a ≠ g (tile G s j a))
    (cycle : ∀ (i : Fin bound) (x : A), 0<i.val → times g x i.val ≠ x)
    (n p : Nat) (hp : 0<p) (ov : Overlap w n p)
    (mask : ∀ i : Fin s, good i.val=true ∨ good ((i.val+p%s)%s)=true) : False := by
  have step := stepLaw G w hs f
  have edge (x : Nat) (ok : good (x%s)=true) : w (x+1)=g (w x) := by
    obtain ⟨small,h⟩ := internal ⟨x%s,Nat.mod_lt _ (by omega)⟩ ok
    rw [localEdge G w step x small,step x]
    exact h _
  have both (j : Nat) (h : j<p) :
      w (n+j+1)=g (w (n+j)) ∧ w (n+j+p+1)=g (w (n+j+p)) := by
    have u := ov j (by omega)
    have v := ov (j+1) h
    rw [show n+(j+1)+p=n+j+p+1 by omega] at v
    have e : w (n+j+1)=w (n+j+p+1) := v
    rcases mask ⟨(n+j)%s,Nat.mod_lt _ (by omega)⟩ with l|r
    · have a := edge (n+j) l
      exact ⟨a,by rw [← e,← u]; exact a⟩
    · have a := edge (n+j+p) (by rw [Nat.add_mod (n+j) p]; exact r)
      exact ⟨by rw [e,u]; exact a,a⟩
  have len : bound ≤ p := by
    by_cases small : p<bound
    · have path (j : Nat) (h : j≤p) : w (n+j)=times g (w n) j := by
        induction j with
        | zero => rfl
        | succ j ih => rw [times,← ih (by omega)]; exact (both j h).1
      exact False.elim (cycle ⟨p,small⟩ (w n) hp ((path p (by omega)).symm.trans (ov 0 (by omega)).symm))
    omega
  let i := n%(s*s)
  have lt := Nat.mod_lt n (Nat.mul_pos (show 0<s by omega) (show 0<s by omega))
  have modEq : (n+wait i)%(s*s)=(i+wait i)%(s*s) := by
    dsimp [i]; rw [Nat.add_mod n, Nat.add_mod (n%(s*s)) (wait _),Nat.mod_mod]
  have st := stop ⟨i,lt⟩
  dsimp only at st
  rw [← modEq] at st
  obtain ⟨d,j,bad⟩ := st
  have t : w (n+wait i+1)=g (w (n+wait i)) := by
    by_cases a : wait i < p
    · exact (both _ a).1
    rw [show n+wait i=n+(wait i-p)+p by omega]
    exact (both _ (by omega)).2
  have T := tileLaw G w hs f
  rw [localEdge _ w T _ j,T (n+wait i)] at t
  exact bad _ t

theorem minimal (w : Nat → A) (rank : Nat → Nat → Nat)
    (reduce : ∀ n p, 0<p → Overlap w n p →
        ∃ x y, 0<y ∧ Overlap w x y ∧ rank x y < rank n p)
    (n p : Nat) (pos : 0<p) : ¬ Overlap w n p := by
  suffices ∀ k n p, rank n p=k → 0<p → ¬ Overlap w n p from this _ n p rfl pos
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro n p e h t
    obtain ⟨x,y,u,v,d⟩ := reduce n p h t
    exact ih _ (by rw [← e]; exact d) x y rfl u v
#print axioms minimal
#print axioms exclude
end Lift

namespace Lift
def digits (b : Nat) (h : 1<b) (n : Nat) : Nat :=
  if n=0 then 0 else digits b h (n/b)+n%b
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) h

theorem digital {b m : Nat} (h : 1<b) (D : Nat → Fin m → Fin m)
    (w : Nat → Fin m) (z : (w 0).val=0) (f : law b D w)
    (tab : ∀ (r : Fin b) (x : Fin m), (D r.val x).val=(x.val+r.val)%m)
    (n : Nat) : (w n).val=digits b h n%m := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases zero : n=0
    · subst n; rw [z,digits]; simp
    rw [f n,digits,ite_eq_right zero]
    have e : (D (n%b) (w (n/b))).val=((w (n/b)).val+n%b)%m :=
      tab ⟨n%b,Nat.mod_lt _ (by omega)⟩ _
    rw [e,ih (n/b) (Nat.div_lt_self (by omega) h),Nat.mod_add_mod]
end Lift
namespace Lift
open Joint
theorem stationary {b : Nat} {A : Type} (h : 1<b) (D : Nat → A → A)
    (a : A) (fixed : D 0 a=a) :
    law b D (build h a (fun (_ : Unit) i => D i.val) (fun _ => ()) 0) := by
  let w := build h a (fun (_ : Unit) i => D i.val) (fun _ => ())
  have T (l n : Nat) : w l n = D (n%b) (w (l+1) (n/b)) :=
    tower h a _ (fun _ => by simpa [dig] using fixed) _ l n
  have eq (n l : Nat) : w l n=w 0 n := by
    induction n using Nat.strongRecOn generalizing l with
    | ind n ih =>
      by_cases z : n=0
      · subst n; simp [w,build]
      rw [T l n,T 0 n,ih (n/b) (Nat.div_lt_self (by omega) h) (l+1),
          ih (n/b) (Nat.div_lt_self (by omega) h) 1]
  intro n
  exact (T 0 n).trans (congrArg _ (eq _ 1))
end Lift

namespace Lift
-- Distinct phase factors can also be separated by a distinguishing coordinate.
def probe {A : Type} (G : Nat → A → A) (s i j : Nat) (x y : A) :=
  G ((i+j)%s) (if i+j<s then x else y)

theorem readProbe {A : Type} {s : Nat} (G : Nat → A → A) (w : Nat → A)
    (hs : 1<s) (f : pull s G w) (n j : Nat) (le : j≤s) :
    w (n+j)=probe G s (n%s) j (w (n/s)) (w (n/s+1)) := by
  have t := Nat.mod_lt n (show 0<s by omega)
  have z := Nat.mod_add_div n s
  unfold probe
  split
  · rename_i h
    rw [Nat.mod_eq_of_lt h,← f _ _ h]
    congr 1; omega
  · have h : n%s+j-s<s := by omega
    rw [show (n%s+j)%s=n%s+j-s by
          have u := Nat.add_mul_mod_self_left (n%s+j-s) s 1
          rw [Nat.mul_one,show n%s+j-s+s=n%s+j by omega,Nat.mod_eq_of_lt h] at u; exact u,
        ← f _ _ h,Nat.mul_succ]
    congr 1; omega

theorem phase {A : Type} {s : Nat} (G : Nat → A → A) (w : Nat → A)
    (hs : 1<s) (f : pull s G w)
    (sep : ∀ i t : Fin s, t.val≠0 → ∀ x y u v : A, ∃ j : Fin (s+1),
       probe G s i.val j.val x y ≠ probe G s ((i.val+t.val)%s) j.val u v)
    (short : ∀ i t : Fin s, t.val≠0 → ∀ x y z : A, ∃ j : Fin s, j.val ≤ t.val ∧
       probe G s i.val j.val x y ≠ probe G s ((i.val+t.val)%s) j.val
       (if i.val+t.val<s then x else y) (if i.val+t.val<s then y else z))
    (n p : Nat) (ov : Joint.Overlap w n p) : p%s=0 := by
  by_cases z : p%s=0
  · exact z
  have a := Nat.mod_lt n (show 0<s by omega)
  have b := Nat.mod_lt p (show 0<s by omega)
  have eq (j : Nat) (le : j≤s) (lp : j≤p) :
      probe G s (n%s) j (w (n/s)) (w (n/s+1)) =
      probe G s ((n%s+p%s)%s) j (w ((n+p)/s)) (w ((n+p)/s+1)) := by
    rw [← Nat.add_mod,← readProbe G w hs f n j le,← readProbe G w hs f (n+p) j le,
        show n+p+j=n+j+p by omega]
    exact ov j lp
  by_cases small : p<s
  · obtain ⟨j,le,bad⟩ := short ⟨n%s,a⟩ ⟨p,small⟩ (show p≠0 from fun e => z (by rw [e]; simp)) (w (n/s)) (w (n/s+1)) (w (n/s+1+1))
    have r := eq j.val (by omega) (show j.val ≤ p from le)
    have dv : (n+p)/s=(n%s+p)/s+n/s := by
      rw [← Nat.add_mul_div_left _ _ (show 0<s by omega)]
      congr 1
      have := Nat.mod_add_div n s
      omega
    dsimp only at bad
    rw [dv,Nat.mod_eq_of_lt small] at r
    split at bad
    · rw [Nat.div_eq_of_lt (by omega : n%s+p<s),Nat.zero_add] at r; exact False.elim (bad r)
    · have d : (n%s+p)/s=1 := by apply Nat.div_eq_of_lt_le <;> omega
      rw [d,Nat.add_comm 1] at r
      exact False.elim (bad r)
  obtain ⟨j,bad⟩ := sep ⟨n%s,a⟩ ⟨p%s,b⟩ z (w (n/s)) (w (n/s+1)) (w ((n+p)/s)) (w ((n+p)/s+1))
  exact False.elim (bad (eq j.val (by omega) (by omega)))
end Lift
