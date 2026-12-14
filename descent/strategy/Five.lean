namespace Joint
def Overlap {A : Type} (w : Nat → A) (n p : Nat) :=
  ∀ j, j ≤ p → w (n+j) = w (n+j+p)

variable {b : Nat}
def dig (h : 1 < b) (n : Nat) : Fin b := ⟨n%b,Nat.mod_lt _ (by omega)⟩
def add (h : 1 < b) (i : Fin b) (n : Nat) := dig h (i.val+n)

theorem digitAdd (h : 1 < b) (n k : Nat) :
    dig h (n+k) = add h (dig h n) (dig h k).val := by
  apply Fin.ext
  exact Nat.add_mod n k b
theorem nextDigit (h : 1 < b) (n : Nat) :
    dig h (n+1) = add h (dig h n) 1 := by
  rw [digitAdd]
  change _ = add h (dig h n) _
  simp only [dig, Nat.mod_eq_of_lt h]

theorem divStep (h : 1 < b) (n j : Nat) :
    (n+b*j)/b=n/b+j ∧ dig h (n+b*j)=dig h n := by
  exact ⟨Nat.add_mul_div_left _ _ (by omega),Fin.ext (Nat.add_mul_mod_self_left _ _ _)⟩

variable {A Q I C R : Type}

def build (h : 1 < b) (root : A) (D : R → Fin b → A → A)
    (σ : Nat → R) (level n : Nat) : A :=
  if n=0 then root else D (σ level) (dig h n) (build h root D σ (level+1) (n/b))
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) h

theorem tower (h : 1 < b) (root : A) (D : R → Fin b → A → A)
    (fixed : ∀ r, D r (dig h 0) root=root) (σ : Nat → R) (level n : Nat) :
    build h root D σ level n =
      D (σ level) (dig h n) (build h root D σ (level+1) (n/b)) := by
  by_cases z : n=0
  · subst n; simp [build,fixed]
  rw [build,ite_eq_right z]

variable (h : 1 < b) (D : R → Fin b → Q → Q) (col : I → Q → C)
    (down : I → R → Fin b → I)
    (edge : I → R → Fin b → C → C → Bool)
    (lab : I → R → Fin b → Fin b → C → Nat)

def Desc := ∀ (i : I) (r : R) (s : Fin b) (x y : Q),
  col i (D r s x) = col i (D r s y) → col (down i r s) x = col (down i r s) y

def Edges := ∀ (i : I) (r : R) (s : Fin b) (x y : Q),
  edge i r s (col i (D r s x))
    (col i (D r (add h s 1) (if s.val+1=b then y else x))) = true

def Block := ∀ (i : I) (r : R) (t s : Fin b), t.val ≠ 0 →
    (∀ x, lab i r t s x ≠ lab i r t (add h s t.val) x) ∧
    (∀ x y, edge i r s x y = true → edge i r (add h s t.val) x y = true →
      lab i r t s x = lab i r t (add h s 1) y)

theorem adj (valid : Edges h D col edge) (u : Nat → Q) (r : R)
    (i : I) (n : Nat) :
    edge i r (dig h n) (col i (D r (dig h n) (u (n/b))))
      (col i (D r (dig h (n+1)) (u ((n+1)/b)))) = true := by
  rw [nextDigit]
  have z := valid i r (dig h n) (u (n/b)) (u ((n+1)/b))
  split at z
  · exact z
  · have e : (n+1)/b=n/b := by
      have m := Nat.mod_lt n (show 0<b by omega)
      have d := Nat.mod_add_div n b
      simp only [dig] at *
      apply Nat.div_eq_of_lt_le
      · rw [Nat.mul_comm]; omega
      · rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (n/b)]; omega
    rw [e]
    exact z

theorem exclude (dec : Desc D col down) (valid : Edges h D col edge)
    (block : Block h edge lab) (u : Nat → Nat → Q) (σ : Nat → R)
    (step : ∀ l n, u l n = D (σ l) (dig h n) (u (l+1) (n/b)))
    (p l n : Nat) (i : I) (pos : 0 < p) :
    ¬ Overlap (fun j => col i (u l j)) n p := by
  induction p using Nat.strongRecOn generalizing n l i with
  | ind p ih =>
    intro ov
    by_cases z : (dig h p).val = 0
    · change p%b=0 at z
      have m : b*(p/b)=p := by have := Nat.mod_add_div p b; omega
      have small : p/b < p := Nat.div_lt_self pos h
      have hp : 0 < p/b := by
        by_cases u0 : p/b>0
        · exact u0
        rw [show p/b=0 from Nat.eq_zero_of_not_pos u0,Nat.mul_zero] at m
        omega
      apply ih (p/b) small (l+1) (n/b) (down i (σ l) (dig h n)) hp
      intro j hj
      have t := ov (b*j) (Nat.le_trans (Nat.mul_le_mul_left b hj) (Nat.le_of_eq m))
      dsimp only at t
      rw [step l (n+b*j),step l (n+b*j+p)] at t
      have e : n+b*j+p=n+b*(j+p/b) := by rw [Nat.mul_add,m,Nat.add_assoc]
      rw [e,(divStep h n j).1,(divStep h n j).2,(divStep h n (j+p/b)).1,
          (divStep h n (j+p/b)).2,← Nat.add_assoc] at t
      exact dec _ _ _ _ _ t
    · let w := fun j => col i (u l j)
      let L := lab i (σ l) (dig h p)
      have edges (j : Nat) : edge i (σ l) (dig h j) (w j) (w (j+1)) = true := by
        unfold w
        rw [step l j,step l (j+1)]
        exact adj h D col edge valid (u (l+1)) (σ l) i j
      have path (j : Nat) (le : j ≤ p) :
          L (dig h n) (w n) = L (dig h (n+j)) (w (n+j)) := by
        induction j with
        | zero => rfl
        | succ j prev =>
          have e := edges (n+j+p)
          have a : w (n+j) = w (n+j+p) := ov j (by omega)
          have c : w (n+(j+1)) = w (n+(j+1)+p) := ov (j+1) le
          rw [digitAdd h (n+j) p,← a,show n+j+p+1=n+(j+1)+p by omega,← c] at e
          rw [prev (by omega),show n+(j+1)=n+j+1 by omega,nextDigit h (n+j)]
          exact (block i (σ l) (dig h p) (dig h (n+j)) z).2 _ _ (edges _) e
      have t := path p (Nat.le_refl p)
      rw [digitAdd,← show w n=w (n+p) from ov 0 (by omega)] at t
      exact (block i (σ l) (dig h p) (dig h n) z).1 _ t

theorem certify (dec : Desc D col down) (valid : Edges h D col edge)
    (block : Block h edge lab) {O : Type} (raw : R → Fin b → A → A)
    (root : A) (fixed : ∀ r, raw r (dig h 0) root=root)
    (project : A → Q) (hom : ∀ r s a, project (raw r s a)=D r s (project a))
    (obs : A → O) (initial : I)
    (sound : ∀ a b, obs a=obs b → col initial (project a)=col initial (project b))
    (σ : Nat → R) (level n p : Nat) (pos : 0<p) :
    ¬ Overlap (fun j => obs (build h root raw σ level j)) n p := by
  let u := fun l n => project (build h root raw σ l n)
  have st (l n : Nat) : u l n = D (σ l) (dig h n) (u (l+1) (n/b)) := by
    unfold u
    rw [tower h root raw fixed,hom]
  intro hyp
  apply exclude h D col down edge lab dec valid block u σ st p level n initial pos
  intro j hj
  exact sound _ _ (hyp j hj)
end Joint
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
namespace Case101
open Joint Lift
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
abbrev A := Fin 3
theorem base : 1 < 2 := by decide
def D (i : Nat) (x : A) : A := [[0, 1, 2], [1, 2, 0]][i]![x.val]!
def view (x : A) : Nat := [0, 1, 2][x.val]!
def w := build base (0 : A) (fun (_ : Unit) i => D i.val) (fun _ => ())
def G (i : Nat) (x : A) : A := [[0, 1, 2], [1, 2, 0]][i]![x.val]!
def good (i : Nat) : Bool := [true, false][i]!
def nextA (x : A) : A := [1, 2, 0][x.val]!
def delay (i : Nat) : Nat := [1, 0, 3, 2][i]!
theorem rule : law 2 D (w 0) := stationary base D 0 (by decide +kernel)
theorem clean (n p : Nat) (hp : 0<p) : ¬ Overlap (w 0) n p := by
  have f : pull 2 G (w 0) :=
    liftRadix D G _ base (by decide) rule (by decide +kernel) (by decide +kernel)
  have cancel : ∀ i : Fin 2, ∀ x y : A, G i.val x=G i.val y → x=y := by decide +kernel
  refine minimal _ (fun n p => 0*n+1*p) ?_ n p hp
  intro n p pos ov
  have res : p%2=0 := by
    by_cases z : p%2=0
    · exact z
    have mask : ∀ t : Fin 2, t.val≠0 → ∀ i : Fin 2, good i.val=true ∨ good ((i.val+t.val)%2)=true := by decide +kernel
    exact False.elim (exclude G (w 0) (by decide) f nextA good 2 delay
      (by decide +kernel) (by decide +kernel) (by decide +kernel) n p pos ov
      (mask ⟨p%2,by omega⟩ z))
  let x := (1*n+0*p+0)/2
  let y := (0*n+1*p+0)/2
  refine ⟨x,y,by dsimp [y]; omega,?_,by dsimp [x,y]; omega⟩
  intro j hj
  dsimp [y] at hj
  let u := 2*j+0
  have t := ov u (by dsimp [u]; omega)
  let i := (n+u)%2
  have hi : i<2 := by dsimp [i]; omega
  have left : 2*(x+j)+i=n+u := by dsimp [x,i,u]; omega
  have right : 2*(x+j+y)+i=n+u+p := by dsimp [x,y,i,u]; omega
  apply cancel ⟨i,hi⟩
  change G i _ = G i _
  rw [← f _ _ hi,← f _ _ hi,left,right]
  exact t

theorem observed (n p : Nat) (hp : 0<p) : ¬ Overlap (fun j => view (w 0 j)) n p := by
  have c : ∀ x y, view x=view y → x=y := by decide +kernel
  intro e
  exact clean n p hp (fun j hj => c _ _ (e j hj))
open Joint Lift
theorem published_2_3 (start period : Nat) (pos : 0 < period) :
    ¬ ∀ j : Nat, j ≤ period →
      digits 2 (by decide) (start+j) % 3 =
      digits 2 (by decide) (start+j+period) % 3 := by
  have d := digital base D (w 0) (by decide +kernel) rule (by decide +kernel)
  intro eq
  apply clean start period pos
  intro j le
  apply Fin.ext
  rw [d,d]
  exact eq j le
#print axioms published_2_3
end Case101
namespace Case103
open Joint Lift
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
abbrev A := Fin 5
theorem base : 1 < 2 := by decide
def D (i : Nat) (x : A) : A := [[0, 1, 2, 3, 4], [1, 2, 3, 4, 0]][i]![x.val]!
def view (x : A) : Nat := [0, 1, 2, 3, 4][x.val]!
def w := build base (0 : A) (fun (_ : Unit) i => D i.val) (fun _ => ())
def G (i : Nat) (x : A) : A := [[0, 1, 2, 3, 4], [1, 2, 3, 4, 0]][i]![x.val]!
def good (i : Nat) : Bool := [true, false][i]!
def nextA (x : A) : A := [1, 2, 3, 4, 0][x.val]!
def delay (i : Nat) : Nat := [1, 0, 3, 2][i]!
theorem rule : law 2 D (w 0) := stationary base D 0 (by decide +kernel)
theorem clean (n p : Nat) (hp : 0<p) : ¬ Overlap (w 0) n p := by
  have f : pull 2 G (w 0) :=
    liftRadix D G _ base (by decide) rule (by decide +kernel) (by decide +kernel)
  have cancel : ∀ i : Fin 2, ∀ x y : A, G i.val x=G i.val y → x=y := by decide +kernel
  refine minimal _ (fun n p => 0*n+1*p) ?_ n p hp
  intro n p pos ov
  have res : p%2=0 := by
    by_cases z : p%2=0
    · exact z
    have mask : ∀ t : Fin 2, t.val≠0 → ∀ i : Fin 2, good i.val=true ∨ good ((i.val+t.val)%2)=true := by decide +kernel
    exact False.elim (exclude G (w 0) (by decide) f nextA good 2 delay
      (by decide +kernel) (by decide +kernel) (by decide +kernel) n p pos ov
      (mask ⟨p%2,by omega⟩ z))
  let x := (1*n+0*p+0)/2
  let y := (0*n+1*p+0)/2
  refine ⟨x,y,by dsimp [y]; omega,?_,by dsimp [x,y]; omega⟩
  intro j hj
  dsimp [y] at hj
  let u := 2*j+0
  have t := ov u (by dsimp [u]; omega)
  let i := (n+u)%2
  have hi : i<2 := by dsimp [i]; omega
  have left : 2*(x+j)+i=n+u := by dsimp [x,i,u]; omega
  have right : 2*(x+j+y)+i=n+u+p := by dsimp [x,y,i,u]; omega
  apply cancel ⟨i,hi⟩
  change G i _ = G i _
  rw [← f _ _ hi,← f _ _ hi,left,right]
  exact t

theorem observed (n p : Nat) (hp : 0<p) : ¬ Overlap (fun j => view (w 0 j)) n p := by
  have c : ∀ x y, view x=view y → x=y := by decide +kernel
  intro e
  exact clean n p hp (fun j hj => c _ _ (e j hj))
open Joint Lift
theorem published_2_5 (start period : Nat) (pos : 0 < period) :
    ¬ ∀ j : Nat, j ≤ period →
      digits 2 (by decide) (start+j) % 5 =
      digits 2 (by decide) (start+j+period) % 5 := by
  have d := digital base D (w 0) (by decide +kernel) rule (by decide +kernel)
  intro eq
  apply clean start period pos
  intro j le
  apply Fin.ext
  rw [d,d]
  exact eq j le
#print axioms published_2_5
end Case103
namespace Case106
open Joint Lift
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
abbrev A := Fin 4
theorem base : 1 < 3 := by decide
def D (i : Nat) (x : A) : A := [[0, 1, 2, 3], [1, 2, 3, 0], [2, 3, 0, 1]][i]![x.val]!
def view (x : A) : Nat := [0, 1, 2, 3][x.val]!
def w := build base (0 : A) (fun (_ : Unit) i => D i.val) (fun _ => ())
def G (i : Nat) (x : A) : A := [[0, 1, 2, 3], [1, 2, 3, 0], [2, 3, 0, 1]][i]![x.val]!
def good (i : Nat) : Bool := [true, true, false][i]!
def nextA (x : A) : A := [1, 2, 3, 0][x.val]!
def delay (i : Nat) : Nat := [2, 1, 0, 2, 1, 0, 5, 4, 3][i]!
theorem rule : law 3 D (w 0) := stationary base D 0 (by decide +kernel)
theorem clean (n p : Nat) (hp : 0<p) : ¬ Overlap (w 0) n p := by
  have f : pull 3 G (w 0) :=
    liftRadix D G _ base (by decide) rule (by decide +kernel) (by decide +kernel)
  have cancel : ∀ i : Fin 3, ∀ x y : A, G i.val x=G i.val y → x=y := by decide +kernel
  refine minimal _ (fun n p => 0*n+1*p) ?_ n p hp
  intro n p pos ov
  have res : p%3=0 := by
    by_cases z : p%3=0
    · exact z
    have mask : ∀ t : Fin 3, t.val≠0 → ∀ i : Fin 3, good i.val=true ∨ good ((i.val+t.val)%3)=true := by decide +kernel
    exact False.elim (exclude G (w 0) (by decide) f nextA good 3 delay
      (by decide +kernel) (by decide +kernel) (by decide +kernel) n p pos ov
      (mask ⟨p%3,by omega⟩ z))
  let x := (1*n+0*p+0)/3
  let y := (0*n+1*p+0)/3
  refine ⟨x,y,by dsimp [y]; omega,?_,by dsimp [x,y]; omega⟩
  intro j hj
  dsimp [y] at hj
  let u := 3*j+0
  have t := ov u (by dsimp [u]; omega)
  let i := (n+u)%3
  have hi : i<3 := by dsimp [i]; omega
  have left : 3*(x+j)+i=n+u := by dsimp [x,i,u]; omega
  have right : 3*(x+j+y)+i=n+u+p := by dsimp [x,y,i,u]; omega
  apply cancel ⟨i,hi⟩
  change G i _ = G i _
  rw [← f _ _ hi,← f _ _ hi,left,right]
  exact t

theorem observed (n p : Nat) (hp : 0<p) : ¬ Overlap (fun j => view (w 0 j)) n p := by
  have c : ∀ x y, view x=view y → x=y := by decide +kernel
  intro e
  exact clean n p hp (fun j hj => c _ _ (e j hj))
open Joint Lift
theorem published_3_4 (start period : Nat) (pos : 0 < period) :
    ¬ ∀ j : Nat, j ≤ period →
      digits 3 (by decide) (start+j) % 4 =
      digits 3 (by decide) (start+j+period) % 4 := by
  have d := digital base D (w 0) (by decide +kernel) rule (by decide +kernel)
  intro eq
  apply clean start period pos
  intro j le
  apply Fin.ext
  rw [d,d]
  exact eq j le
#print axioms published_3_4
end Case106
namespace Case107
open Joint Lift
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
abbrev A := Fin 5
theorem base : 1 < 3 := by decide
def D (i : Nat) (x : A) : A := [[0, 1, 2, 3, 4], [1, 2, 3, 4, 0], [2, 3, 4, 0, 1]][i]![x.val]!
def view (x : A) : Nat := [0, 1, 2, 3, 4][x.val]!
def w := build base (0 : A) (fun (_ : Unit) i => D i.val) (fun _ => ())
def G (i : Nat) (x : A) : A := [[0, 1, 2, 3, 4], [1, 2, 3, 4, 0], [2, 3, 4, 0, 1]][i]![x.val]!
def good (i : Nat) : Bool := [true, true, false][i]!
def nextA (x : A) : A := [1, 2, 3, 4, 0][x.val]!
def delay (i : Nat) : Nat := [2, 1, 0, 2, 1, 0, 5, 4, 3][i]!
theorem rule : law 3 D (w 0) := stationary base D 0 (by decide +kernel)
theorem clean (n p : Nat) (hp : 0<p) : ¬ Overlap (w 0) n p := by
  have f : pull 3 G (w 0) :=
    liftRadix D G _ base (by decide) rule (by decide +kernel) (by decide +kernel)
  have cancel : ∀ i : Fin 3, ∀ x y : A, G i.val x=G i.val y → x=y := by decide +kernel
  refine minimal _ (fun n p => 0*n+1*p) ?_ n p hp
  intro n p pos ov
  have res : p%3=0 := by
    by_cases z : p%3=0
    · exact z
    have mask : ∀ t : Fin 3, t.val≠0 → ∀ i : Fin 3, good i.val=true ∨ good ((i.val+t.val)%3)=true := by decide +kernel
    exact False.elim (exclude G (w 0) (by decide) f nextA good 3 delay
      (by decide +kernel) (by decide +kernel) (by decide +kernel) n p pos ov
      (mask ⟨p%3,by omega⟩ z))
  let x := (1*n+0*p+0)/3
  let y := (0*n+1*p+0)/3
  refine ⟨x,y,by dsimp [y]; omega,?_,by dsimp [x,y]; omega⟩
  intro j hj
  dsimp [y] at hj
  let u := 3*j+0
  have t := ov u (by dsimp [u]; omega)
  let i := (n+u)%3
  have hi : i<3 := by dsimp [i]; omega
  have left : 3*(x+j)+i=n+u := by dsimp [x,i,u]; omega
  have right : 3*(x+j+y)+i=n+u+p := by dsimp [x,y,i,u]; omega
  apply cancel ⟨i,hi⟩
  change G i _ = G i _
  rw [← f _ _ hi,← f _ _ hi,left,right]
  exact t

theorem observed (n p : Nat) (hp : 0<p) : ¬ Overlap (fun j => view (w 0 j)) n p := by
  have c : ∀ x y, view x=view y → x=y := by decide +kernel
  intro e
  exact clean n p hp (fun j hj => c _ _ (e j hj))
open Joint Lift
theorem published_3_5 (start period : Nat) (pos : 0 < period) :
    ¬ ∀ j : Nat, j ≤ period →
      digits 3 (by decide) (start+j) % 5 =
      digits 3 (by decide) (start+j+period) % 5 := by
  have d := digital base D (w 0) (by decide +kernel) rule (by decide +kernel)
  intro eq
  apply clean start period pos
  intro j le
  apply Fin.ext
  rw [d,d]
  exact eq j le
#print axioms published_3_5
end Case107
namespace Case111
open Joint Lift
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
abbrev A := Fin 5
theorem base : 1 < 4 := by decide
def D (i : Nat) (x : A) : A := [[0, 1, 2, 3, 4], [1, 2, 3, 4, 0], [2, 3, 4, 0, 1], [3, 4, 0, 1, 2]][i]![x.val]!
def view (x : A) : Nat := [0, 1, 2, 3, 4][x.val]!
def w := build base (0 : A) (fun (_ : Unit) i => D i.val) (fun _ => ())
def G (i : Nat) (x : A) : A := [[0, 1, 2, 3, 4], [1, 2, 3, 4, 0], [2, 3, 4, 0, 1], [3, 4, 0, 1, 2]][i]![x.val]!
def good (i : Nat) : Bool := [true, true, true, false][i]!
def nextA (x : A) : A := [1, 2, 3, 4, 0][x.val]!
def delay (i : Nat) : Nat := [3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 7, 6, 5, 4][i]!
theorem rule : law 4 D (w 0) := stationary base D 0 (by decide +kernel)
theorem clean (n p : Nat) (hp : 0<p) : ¬ Overlap (w 0) n p := by
  have f : pull 4 G (w 0) :=
    liftRadix D G _ base (by decide) rule (by decide +kernel) (by decide +kernel)
  have cancel : ∀ i : Fin 4, ∀ x y : A, G i.val x=G i.val y → x=y := by decide +kernel
  refine minimal _ (fun n p => 0*n+1*p) ?_ n p hp
  intro n p pos ov
  have res : p%4=0 := by
    by_cases z : p%4=0
    · exact z
    have mask : ∀ t : Fin 4, t.val≠0 → ∀ i : Fin 4, good i.val=true ∨ good ((i.val+t.val)%4)=true := by decide +kernel
    exact False.elim (exclude G (w 0) (by decide) f nextA good 4 delay
      (by decide +kernel) (by decide +kernel) (by decide +kernel) n p pos ov
      (mask ⟨p%4,by omega⟩ z))
  let x := (1*n+0*p+0)/4
  let y := (0*n+1*p+0)/4
  refine ⟨x,y,by dsimp [y]; omega,?_,by dsimp [x,y]; omega⟩
  intro j hj
  dsimp [y] at hj
  let u := 4*j+0
  have t := ov u (by dsimp [u]; omega)
  let i := (n+u)%4
  have hi : i<4 := by dsimp [i]; omega
  have left : 4*(x+j)+i=n+u := by dsimp [x,i,u]; omega
  have right : 4*(x+j+y)+i=n+u+p := by dsimp [x,y,i,u]; omega
  apply cancel ⟨i,hi⟩
  change G i _ = G i _
  rw [← f _ _ hi,← f _ _ hi,left,right]
  exact t

theorem observed (n p : Nat) (hp : 0<p) : ¬ Overlap (fun j => view (w 0 j)) n p := by
  have c : ∀ x y, view x=view y → x=y := by decide +kernel
  intro e
  exact clean n p hp (fun j hj => c _ _ (e j hj))
open Joint Lift
theorem published_4_5 (start period : Nat) (pos : 0 < period) :
    ¬ ∀ j : Nat, j ≤ period →
      digits 4 (by decide) (start+j) % 5 =
      digits 4 (by decide) (start+j+period) % 5 := by
  have d := digital base D (w 0) (by decide +kernel) rule (by decide +kernel)
  intro eq
  apply clean start period pos
  intro j le
  apply Fin.ext
  rw [d,d]
  exact eq j le
#print axioms published_4_5
end Case111
