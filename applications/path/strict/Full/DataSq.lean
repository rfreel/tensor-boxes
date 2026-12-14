module
public import Spec
@[expose] public section
namespace Sep
abbrev Table (r c : Nat) := Fin r → Fin c → Int
def isum {n : Nat} (f : Fin n → Int) := (List.ofFn f).sum
def gram {r c} (m : Table r c) : Table r r := fun i j => isum fun k => m i k * m j k
def tr {r c} (m : Table r c) := isum fun i => gram m i i
def tr2 {r c} (m : Table r c) := isum fun i => isum fun j => gram m i j * gram m j i
def W := Path.output Path.fA Path.fB Path.fC Path.fD
def A : Table 4 64 := fun i j => W[64*i.val+j.val]!
def B : Table 16 16 := fun i j => W[16*i.val+j.val]!
def T : Table 4 64 := fun i j => W[4*j.val+i.val]!
def valid : Prop := 0 < tr A ∧ 0 < tr B ∧ 0 < tr T ∧
  0 < tr2 A ∧ 0 < tr2 B ∧ 0 < tr2 T ∧
  88 * tr2 A * tr2 B * tr2 T < tr A ^ 2 * tr B ^ 2 * tr T ^ 2
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem numbers : valid := by
  unfold valid
  decide +kernel
end Sep
