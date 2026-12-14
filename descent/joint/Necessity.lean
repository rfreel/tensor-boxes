import F300
open Joint
-- For this challenge, any one-index presentation of the certificate fails.
-- No assumption on the size of the quotient or the color alphabet.
theorem noSingle {Q C : Type}
    (d : Fin 2 → Fin 3 → Q → Q) (π : Fin 10 → Q)
    (hom : ∀ r s x, π (raw r s x) = d r s (π x))
    (c : Unit → Q → C)
    (sound : ∀ a b, obs a=obs b → c () (π a)=c () (π b))
    (e : Unit → Fin 2 → Fin 3 → C → C → Bool)
    (l : Unit → Fin 2 → Fin 3 → Fin 3 → C → Nat)
    (de : Desc d c (fun _ _ _ => ()))
    (valid : Edges h d c e)
    (blocked : Block h e l) : False := by
  have collapse : c () (π 1) = c () (π 3) := by
    apply de () 1 0
    rw [← hom,← hom]
    exact sound _ _ (by decide +kernel)
  have loopA : e () 0 1 (c () (π 1)) (c () (π 1)) = true := by
    have v := valid () 0 1 (π 0) (π 0)
    rw [ite_eq_right (by decide),← hom,← hom] at v
    rw [sound (raw 0 1 0) 1 (by decide +kernel),sound (raw 0 (add h 1 1) 0) 3 (by decide +kernel),← collapse] at v
    exact v
  have loopB : e () 0 2 (c () (π 1)) (c () (π 1)) = true := by
    have v := valid () 0 2 (π 0) (π 1)
    rw [ite_eq_left (by decide),← hom,← hom] at v
    rw [sound (raw 0 2 0) 3 (by decide +kernel),sound (raw 0 (add h 2 1) 1) 1 (by decide +kernel),← collapse] at v
    exact v
  have b := blocked () 0 1 1 (by decide)
  exact b.1 _ (b.2 _ _ loopA loopB)
#print axioms noSingle
