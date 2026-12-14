structure Rule (α : Type) where
  l : α → α
  r : α → α

def Follows {α : Type} (D : Rule α) (w : Nat → α) :=
  (∀ i, w (2*i) = D.l (w i)) ∧ (∀ i, w (2*i+1) = D.r (w i))

def Overlap {α : Type} (w : Nat → α) (n p : Nat) :=
  ∀ j, j ≤ p → w (n+j) = w (n+j+p)

variable {α : Type} {D : Rule α} {w : Nat → α}

-- Exact least closure, seeded only from symbols that actually occur.
inductive Seam (D : Rule α) (w : Nat → α) : α → α → Prop where
  | sibling (i : Nat) : Seam D w (D.l (w i)) (D.r (w i))
  | cross {a b} : Seam D w a b → Seam D w (D.r a) (D.l b)

theorem exactSeams (f : Follows D w) (a b : α) :
    Seam D w a b ↔ ∃ i, w i = a ∧ w (i+1) = b := by
  constructor
  · intro h
    induction h with
    | sibling i => exact ⟨2*i,f.1 i,f.2 i⟩
    | cross _ ih =>
      obtain ⟨i,rfl,rfl⟩ := ih
      exact ⟨2*i+1,f.2 i,by rw [show 2*i+1+1=2*(i+1) by omega,f.1]⟩
  · rintro ⟨i,rfl,rfl⟩
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases h : i%2=0
      · have s := Seam.sibling (D:=D) (w:=w) (i/2)
        rw [← f.1,← f.2,show 2*(i/2)=i by omega] at s
        exact s
      · have s := Seam.cross (ih (i/2) (by omega))
        rw [← f.2,← f.1,show 2*(i/2)+1=i by omega,show 2*(i/2+1)=i+1 by omega] at s
        exact s

def Cancels (g : α → α) := ∀ a b, g a = g b → a = b
theorem descend (f : Follows D w) (l : Cancels D.l) (r : Cancels D.r)
    (n p : Nat) (h : Overlap w n (2*p)) : Overlap w (n/2) p := by
  intro j hj
  have t := h (2*j) (by omega)
  by_cases e : n%2=0
  · apply l
    rw [← f.1,← f.1]
    rw [show 2*(n/2+j)=n+2*j by omega,show 2*(n/2+j+p)=n+2*j+2*p by omega]
    exact t
  · apply r
    rw [← f.2,← f.2]
    rw [show 2*(n/2+j)+1=n+2*j by omega,show 2*(n/2+j+p)+1=n+2*j+2*p by omega]
    exact t

theorem noOdd (f : Follows D w) (c : α → Bool)
    (flip : ∀ a, c (D.r a) = !(c (D.l a))) (n p : Nat) (odd : p%2=1)
    (h : Overlap w n p) : False := by
  have edge (i : Nat) (hi : i%2=0) : c (w (i+1)) = !(c (w i)) := by
    have t := flip (w (i/2))
    rw [← f.1,← f.2,show 2*(i/2)=i by omega] at t
    exact t
  have alt (j : Nat) (hj : j < p) : c (w (n+(j+1))) = !(c (w (n+j))) := by
    by_cases even : (n+j)%2=0
    · exact edge (n+j) even
    rw [h j (by omega),h (j+1) (by omega),show n+(j+1)+p=n+j+p+1 by omega]
    exact edge _ (by omega)
  have same (i : Nat) (hi : i ≤ p/2) : c (w (n+2*i)) = c (w n) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [show 2*(i+1)=2*i+1+1 by omega,alt _ (by omega),alt _ (by omega),
          Bool.not_not,ih (by omega)]
  have t := alt (2*(p/2)) (by omega)
  rw [same _ (by omega),show 2*(p/2)+1=p by omega,← show w n = w (n+p) from h 0 (by omega)] at t
  cases e : c (w n) <;> simp [e] at t

theorem allPeriods (f : Follows D w) (l : Cancels D.l) (r : Cancels D.r)
    (c : α → Bool) (flip : ∀ a, c (D.r a) = !(c (D.l a)))
    (n p : Nat) (pos : 0<p) : ¬ Overlap w n p := by
  induction p using Nat.strongRecOn generalizing n with
  | ind p ih =>
    intro h
    by_cases o : p%2=1
    · exact noOdd f c flip n p o h
    have eq : 2*(p/2)=p := by omega
    exact ih (p/2) (by omega) (n/2) (by omega) (descend f l r n (p/2) (by rw [eq]; exact h))
#print axioms exactSeams
#print axioms allPeriods

def word (d : Rule α) (root : α) (n : Nat) : α :=
  if n=0 then root else
    (if n%2=0 then d.l else d.r) (word d root (n/2))
termination_by n
decreasing_by omega

theorem generated (d : Rule α) (a : α) (fixed : d.l a = a) : Follows d (word d a) := by
  constructor
  · intro i
    by_cases z : i=0
    · subst i; simp [word,fixed]
    rw [word,ite_eq_right (by omega),ite_eq_left (by omega),show 2*i/2=i by omega]
  · intro i
    rw [word,ite_eq_right (by omega),ite_eq_right (by omega),show (2*i+1)/2=i by omega]
#print axioms generated
