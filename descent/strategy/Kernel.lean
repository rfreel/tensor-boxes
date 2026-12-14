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
#print axioms certify
end Joint
