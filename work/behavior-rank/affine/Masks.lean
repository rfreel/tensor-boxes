import Boundary
set_option autoImplicit false
namespace BehaviorRank.Affine.Masks
variable {n a o k : Nat}

-- The type excludes negative numbers, overflow and malformed lengths.
abbrev Row (n : Nat) := Fin (2^n)
def pack : {n : Nat} → Bits n → Row n
  | 0, _ => ⟨0, by decide⟩
  | n+1, x =>
    let b := pack (n := n) (tail x)
    ⟨2*b.val + (x 0).toNat, by
      have h := b.isLt
      rw [Nat.pow_succ]
      cases x 0 <;> simp <;> omega⟩

theorem packBit (x : Bits n) (i : Fin n) : (pack x).val.testBit i.val = x i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      rw [pack, Fin.val_zero, Nat.testBit_zero]
      change decide ((2 * (pack (tail x)).val + (x 0).toNat) % 2 = 1) = x 0
      cases x 0 <;> simp <;> omega
    | succ j =>
      rw [pack, Fin.val_succ, Nat.testBit_succ]
      have e : (2 * (pack (tail x)).val + (x 0).toNat) / 2 = (pack (tail x)).val := by
        cases x 0 <;> simp <;> omega
      rw [e]
      exact ih _ _

def decode (rows : Fin k → Row (n+1)) : Map n k :=
  ⟨fun i j => (rows j).val.testBit i.val, fun j => (rows j).val.testBit n⟩

def write (m : Map n k) : Fin k → Row (n+1) :=
  fun j => pack (fun i => if h : i.val < n then m.cols ⟨i.val,h⟩ j else m.bias j)

theorem roundTrip (m : Map n k) : decode (write m) = m := by
  unfold decode write
  have cols : (fun (i : Fin n) (j : Fin k) =>
      (pack (n := n+1) (fun t => if h : t.val < n then m.cols ⟨t.val,h⟩ j else m.bias j)).val.testBit i.val)
      = m.cols := by
    funext i j
    simpa [i.isLt] using packBit (n := n+1)
      (fun t => if h : t.val < n then m.cols ⟨t.val,h⟩ j else m.bias j) i.castSucc
  have bias : (fun j : Fin k =>
      (pack (n := n+1) (fun t => if h : t.val < n then m.cols ⟨t.val,h⟩ j else m.bias j)).val.testBit n)
      = m.bias := by
    funext j
    simpa using packBit (n := n+1)
      (fun t => if h : t.val < n then m.cols ⟨t.val,h⟩ j else m.bias j) (Fin.last n)
  rw [cols, bias]

structure Raw (n a o : Nat) where
  output : Fin o → Row (n+1)
  actions : Fin a → Fin n → Row (n+1)

def Raw.system (s : Raw n a o) : System n a o :=
  ⟨decode s.output, fun i => decode (s.actions i)⟩

structure Witness (n k a o : Nat) where
  target : Raw k a o
  rows : Fin k → Row n
  probes : Probes a o k
  preimages : Fin k → Row n

def Witness.cert (w : Witness n k a o) : Cert n k a o :=
  ⟨w.target.system, fun i j => (w.rows j).val.testBit i.val,
   fun j i => (w.preimages j).val.testBit i.val, w.probes⟩

theorem represent (c : Cert n k a o) : ∃ w : Witness n k a o, w.cert = c := by
  let w : Witness n k a o :=
    ⟨⟨write c.target.output, fun i => write (c.target.step i)⟩,
      fun j => pack (fun i => c.rows i j), c.probes, fun j => pack (c.lifts j)⟩
  refine ⟨w, ?_⟩
  simp only [w, Witness.cert, Raw.system, roundTrip, packBit]

def verify (s : Raw n a o) (w : Witness n k a o) := Packed.verify s.system w.cert

def Possible (s : Raw n a o) (d : Nat) :=
  ∃ enc : Bits n → Bits d, ∃ view : Bits d → List (Fin a) → Bits o,
    ∀ x word, view (enc x) word = Z.trace s.system.machine x word

theorem exactWidth (s : Raw n a o) (positive : 0 < o) (d : Nat) :
    (∃ w : Witness n d a o, verify s w = true) ↔
      Possible s d ∧ ∀ m, Possible s m → d ≤ m := by
  constructor
  · rintro ⟨w,h⟩
    have h' := (Packed.accepted s.system w.cert h).2
    exact ⟨(h' d).mpr (Nat.le_refl d), fun m => (h' m).mp⟩
  · rintro ⟨can, least⟩
    obtain ⟨k,c,ok,_⟩ := (Packed.exists_iff s.system).mpr positive
    have h := (Packed.accepted s.system c ok).2
    have e := Nat.le_antisymm ((h d).mp can) (least k ((h k).mpr (Nat.le_refl k)))
    subst d
    obtain ⟨w, hw⟩ := represent c
    exact ⟨w, by unfold verify; rw [hw]; exact ok⟩

#print axioms represent
#print axioms exactWidth
end BehaviorRank.Affine.Masks
