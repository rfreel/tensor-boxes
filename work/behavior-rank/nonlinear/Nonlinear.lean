import AffineCheck
set_option autoImplicit false
namespace BehaviorRank.Nonlinear
open Affine
variable {A O : Type} (m : Z.Machine A O)

-- The ATG contexts here are precisely all continuations. No probabilities.
def Cover (r : List m.S) : Prop := ∀ x, ∃ y ∈ r, Z.Same m x y
def Apart (r : List m.S) : Prop := r.Pairwise (fun x y => ¬ Z.Same m x y)

-- A proposed identification must survive both observation and every extension.
theorem stable (R : m.S → m.S → Prop) :
    (∀ x y, R x y → Z.Same m x y) ↔
    ∃ T : m.S → m.S → Prop, (∀ x y, R x y → T x y) ∧
      ∀ x y, T x y → m.showAt x = m.showAt y ∧ ∀ a, T (m.step x a) (m.step y a) := by
  constructor
  · intro h
    exact ⟨Z.Same m, h, fun _ _ e => ⟨e [], fun a w => e (a::w)⟩⟩
  · rintro ⟨T, inc, closed⟩ x y xy w
    have h := inc x y xy
    clear xy
    induction w generalizing x y with
    | nil => exact (closed x y h).1
    | cons a w ih => exact ih _ _ ((closed x y h).2 a)

def Cost (d : Nat) : Prop :=
  ∃ enc : m.S → Bits d, ∃ view : Bits d → List A → O,
    ∀ x w, view (enc x) w = Z.trace m x w

def Online (d : Nat) : Prop :=
  ∃ enc : m.S → Bits d, ∃ read : Bits d → O, ∃ step : Bits d → A → Bits d,
    (∀ x, read (enc x) = m.showAt x) ∧ ∀ x a, step (enc x) a = enc (m.step x a)

theorem onlineCost {d : Nat} (h : Online m d) : Cost m d := by
  obtain ⟨enc, read, step, obs, move⟩ := h
  let t : Z.Machine A O := ⟨Bits d,read,step⟩
  exact ⟨enc, Z.trace t, Z.allWords (m := m) (n := t) (q := enc) ⟨obs,move⟩⟩

theorem lower {r : List m.S} (sep : Apart m r) {D : Type}
    (enc : m.S → D) (view : D → List A → O)
    (exactRun : ∀ x w, view (enc x) w = Z.trace m x w)
    (space : List D) (full : ∀ x, enc x ∈ space) : r.length ≤ space.length := by
  have nd : (r.map enc).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ sep
    intro x y diff e
    apply diff
    intro w
    rw [← exactRun, ← exactRun, e]
  have h := count _ space nd (by
    intro y hy
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy
    exact full x)
  simpa using h

theorem finiteCover (base : m.S) {d : Nat} (h : Cost m d) :
    ∃ r : List m.S, Cover m r ∧ r.length ≤ 2^d := by
  classical
  obtain ⟨enc,view,ok⟩ := h
  let pick (b : Bits d) := if h : ∃ x, enc x = b then Classical.choose h else base
  have back (x) : enc (pick (enc x)) = enc x := by
    have h : ∃ y, enc y = enc x := ⟨x,rfl⟩
    simp only [pick, dite_eq_left h]
    exact Classical.choose_spec h
  refine ⟨(cube d).map pick, ?_, by simp [size]⟩
  intro x
  refine ⟨_, List.mem_map.mpr ⟨enc x,covers _,rfl⟩, ?_⟩
  intro w
  rw [← ok, ← ok, back]

def bits (n : Nat) := if n ≤ 1 then 0 else (n-1).log2 + 1
theorem bits_iff (n d : Nat) : bits n ≤ d ↔ n ≤ 2^d := by
  unfold bits
  split
  · have := Nat.two_pow_pos d
    omega
  · have e := Nat.log2_lt (k := d) (by omega : n-1 ≠ 0)
    omega

variable {m} (r : List m.S) (eqv : m.S → m.S → Bool) (base : m.S)

def label (d : Nat) (x : m.S) : Bits d :=
  (cube d)[r.findIdx (eqv x)]?.getD zero

def decode {d : Nat} (b : Bits d) : m.S :=
  r[(cube d).findIdx (fun y => same b y)]?.getD base

theorem recover (spec : ∀ x y, eqv x y = true ↔ Z.Same m x y)
    (cov : Cover m r) {d : Nat} (fits : r.length ≤ 2^d) (x : m.S) :
    Z.Same m x (decode (m := m) r base (label (m := m) r eqv d x)) := by
  let i := r.findIdx (eqv x)
  have hi : i < r.length := by
    obtain ⟨y,hy,h⟩ := cov x
    exact List.findIdx_lt_length.mpr ⟨y,hy,(spec _ _).mpr h⟩
  have hc : i < (cube d).length := by rw [size]; omega
  have nd : (cube d).Nodup := by simpa using distinct (n := d) id (fun _ _ e => e)
  have ix : (cube d).findIdx (fun y => same (cube d)[i] y) = i := by
    apply (List.findIdx_eq hc).mpr
    refine ⟨(same_iff _ _).mpr rfl, ?_⟩
    intro j hj
    have ne := List.pairwise_iff_getElem.mp nd j i (by omega) hc hj
    cases h : same (cube d)[i] (cube d)[j] with
    | false => rfl
    | true => exact False.elim (ne ((same_iff _ _).mp h).symm)
  have e : label (m := m) r eqv d x = (cube d)[i] := by
    change (cube d)[i]?.getD zero = _
    rw [List.getElem?_eq_getElem hc]
    rfl
  rw [e, decode, ix, List.getElem?_eq_getElem hi]
  exact (spec x r[i]).mp (((List.findIdx_eq hi).mp (rfl : r.findIdx (eqv x) = i)).1)

theorem implement (spec : ∀ x y, eqv x y = true ↔ Z.Same m x y)
    (cov : Cover m r) {d : Nat} (fits : r.length ≤ 2^d) :
    (∀ x, m.showAt (decode (m := m) r base (label (m := m) r eqv d x)) = m.showAt x) ∧
    ∀ x a, label (m := m) r eqv d (m.step (decode (m := m) r base
      (label (m := m) r eqv d x)) a) = label (m := m) r eqv d (m.step x a) := by
  have h := recover r eqv base spec cov fits
  refine ⟨fun x => (h x []).symm, ?_⟩
  intro x a
  have sameRow : eqv (m.step (decode (m := m) r base (label (m := m) r eqv d x)) a) =
      eqv (m.step x a) := by
    funext z
    apply Bool.eq_iff_iff.mpr
    rw [spec, spec]
    exact ⟨fun e w => (h x (a::w)).trans (e w), fun e w => (h x (a::w)).symm.trans (e w)⟩
  unfold label at *
  rw [sameRow]

theorem boundary (m : Z.Machine A O) (x₀ : m.S) (d : Nat) :
    (Cost m d ↔ ∃ r : List m.S, Cover m r ∧ r.length ≤ 2^d) ∧
    (Online m d ↔ Cost m d) := by
  classical
  have upper : (∃ r : List m.S, Cover m r ∧ r.length ≤ 2^d) → Online m d := by
    rintro ⟨l,cov,le⟩
    let e := fun x y => decide (Z.Same m x y)
    let q := label (m := m) l e d
    let u := decode (m := m) (d := d) l x₀
    exact ⟨q, fun b => m.showAt (u b), fun b a => q (m.step (u b) a),
      implement l e x₀ (fun _ _ => by simp [e]) cov le⟩
  exact ⟨⟨finiteCover m x₀,fun h => onlineCost m (upper h)⟩,
    ⟨onlineCost m,fun h => upper (finiteCover m x₀ h)⟩⟩
end BehaviorRank.Nonlinear
