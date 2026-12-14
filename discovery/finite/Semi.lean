import Barrier
abbrev Point := Nat × Nat
abbrev Piece := Point × List Point
inductive Generate (p : Piece) : Nat → Nat → Prop where
 | base : Generate p p.1.1 p.1.2
 | add {x y : Nat} (g : Point) : g ∈ p.2 → Generate p x y → Generate p (x+g.1) (y+g.2)

def Semi (I : Nat → Int → Prop) :=
  ∃ ps : List Piece, ∀ a b : Nat, I a b ↔ ∃ p ∈ ps, Generate p a b

theorem escape (I : Nat → Int → Prop) (h : Closed I) (ini : I 8 0)
    (C D : Nat) : ∃ a b, I a b ∧ C*b.toNat+D < a := by
  have grow (n : Nat) : ∃ a b, I a b ∧ n+8 ≤ a := by
    induction n with
    | zero => exact ⟨8,0,ini,by omega⟩
    | succ n ih =>
      obtain ⟨x,y,hx,hy⟩ := ih
      exact ⟨_,_,h _ _ hx,by unfold F; omega⟩
  obtain ⟨x,y,hx,hy⟩ := grow (4*C)
  have run (n : Nat) : ∃ a b, I a b ∧ x ≤ a ∧ C*b.toNat+n ≤ a+C*y.toNat := by
    induction n with
    | zero => exact ⟨x,y,hx,by omega,by omega⟩
    | succ n ih =>
      obtain ⟨a,b,r,s,t⟩ := ih
      have bound : (B a b).toNat ≤ b.toNat+2 := by unfold B; split <;> omega
      have := Nat.mul_le_mul_left C bound
      rw [Nat.mul_add] at this
      exact ⟨_,_,h _ _ r,by unfold F; omega,by unfold F; omega⟩
  obtain ⟨a,b,r,_,t⟩ := run (D+C*y.toNat+1)
  exact ⟨a,b,r,by omega⟩

theorem noSemi (I : Nat → Int → Prop) (h : Closed I) (ini : I 8 0)
    (safe : ∀ a b, I a b → b ≥ 0) (s : Semi I) : False := by
  obtain ⟨ps,cov⟩ := s
  let weight := fun (p : Piece) => p.1.1 + (p.2.map Prod.fst).sum
  let C := (ps.map weight).sum
  have mem {l : List Nat} {n : Nat} (e : n ∈ l) : n ≤ l.sum := by
    induction l with
    | nil => simp at e
    | cons a l ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp e with e|e
      · omega
      · have := ih e; omega
  obtain ⟨a,b,r,t⟩ := escape I h ini C C
  have := safe _ _ r
  obtain ⟨p,hp,gen⟩ := (cov a b.toNat).mp (by rw [Int.toNat_of_nonneg this]; exact r)
  have w : weight p ≤ C := mem (List.mem_map.mpr ⟨_,hp,rfl⟩)
  dsimp [weight] at w
  have bound (x y : Nat) (g : Generate p x y) : x ≤ C*y+C := by
    induction g with
    | base => omega
    | @add x y d hd _ ih =>
      have dw : d.1 ≤ (p.2.map Prod.fst).sum := mem (List.mem_map.mpr ⟨_,hd,rfl⟩)
      rw [Nat.mul_add]
      by_cases z : d.2=0
      · by_cases u : d.1=0
        · omega
        exfalso
        apply noPeriodicSafety I h safe p.1.1 d.1 (p.1.2:Int) (by omega)
        intro n
        apply (cov _ _).mpr
        refine ⟨p,hp,?_⟩
        induction n with
        | zero => simpa using Generate.base (p:=p)
        | succ n hn =>
          have next := Generate.add d hd hn
          rw [z,Nat.add_zero] at next
          rw [Nat.mul_succ,← Nat.add_assoc]
          exact next
      · have := Nat.mul_le_mul_left C (show 1 ≤ d.2 by omega)
        omega
  exact Nat.not_le_of_lt t (bound _ _ gen)
#print axioms noSemi
