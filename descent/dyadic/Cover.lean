-- A list records exponents in order, starting at offset s.
def Tiles : Nat → Nat → List Nat → Prop
  | s,n,[] => s=n
  | s,n,k::ks => 2^k ∣ s ∧ Tiles (s+2^k) n ks

def Count (n : Nat) : Nat :=
  if n=0 then 0 else Count (n/2)+n%2
termination_by n
decreasing_by omega

theorem halvesCount (n : Nat) : Count n = Count (n/2)+n%2 := by
  cases n with
  | zero => simp
  | succ n => rw [Count,ite_eq_right (by omega)]

theorem countZero : Count 0=0 := by rw [Count]; rfl

theorem carry (n : Nat) : Count (n+1) ≤ Count n+1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [halvesCount (n+1),halvesCount n]
    by_cases h : n%2=0
    · rw [show (n+1)/2=n/2 by omega]; omega
    rw [show (n+1)/2=n/2+1 by omega]
    have := ih (n/2) (by omega)
    omega

theorem addPow (n k : Nat) : Count (n+2^k) ≤ Count n + 1 := by
  induction k generalizing n with
  | zero => exact carry n
  | succ k ih =>
    rw [Nat.pow_succ', halvesCount (n+2*2^k),halvesCount n,
        show (n+2*2^k)/2=n/2+2^k by omega,
        show (n+2*2^k)%2=n%2 by omega]
    have := ih (n/2)
    omega

theorem tileBound {s n : Nat} {ks : List Nat} (t : Tiles s n ks) :
    Count n ≤ Count s + ks.length := by
  induction ks generalizing s with
  | nil => change s=n at t; subst n; simp
  | cons k ks ih =>
    have u := ih (s:=s+2^k) t.2
    have := addPow s k
    rw [List.length_cons]; omega

def value : List Nat → Nat
  | [] => 0
  | k::ks => 2^k + value ks

theorem orderedTiles (ks : List Nat) (o : ks.Pairwise (· ≥ ·)) (s : Nat)
    (h : ∀ k ∈ ks, 2^k ∣ s) : Tiles s (s+value ks) ks := by
  induction ks generalizing s with
  | nil => rfl
  | cons a ks ih =>
    obtain ⟨u,v⟩ := List.pairwise_cons.mp o
    rw [value,← Nat.add_assoc]
    refine ⟨h a (by simp),ih v _ ?_⟩
    intro k hk
    exact Nat.dvd_add (h k (by simp [hk])) (Nat.pow_dvd_pow 2 (u k hk))

theorem twice (ks : List Nat) : value (ks.map Nat.succ) = 2*value ks := by
  induction ks with
  | nil => rfl
  | cons a ks ih => simp only [List.map_cons,value,Nat.pow_succ',ih,Nat.mul_add]

theorem snoc (ks : List Nat) : value (ks++[0]) = value ks+1 := by
  induction ks with
  | nil => rfl
  | cons a ks ih => simp only [List.cons_append,value,ih,Nat.add_assoc]

def cover (n : Nat) : List Nat :=
  if n=0 then [] else
    (cover (n/2)).map Nat.succ ++ (if n%2=0 then [] else [0])
termination_by n
decreasing_by omega

theorem canonical (n : Nat) : value (cover n)=n ∧ (cover n).length=Count n ∧
    (cover n).Pairwise (· ≥ ·) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases z : n=0
    · subst n; rw [cover,countZero]; simp [value]
    obtain ⟨v,l,o⟩ := ih (n/2) (by omega)
    have m : ((cover (n/2)).map Nat.succ).Pairwise (· ≥ ·) := by
      rw [List.pairwise_map]
      exact o.imp (fun h => Nat.succ_le_succ h)
    rw [cover,ite_eq_right z,halvesCount n]
    split
    · rw [List.append_nil,twice,v,List.length_map,l]
      exact ⟨by omega,by omega,m⟩
    · rw [snoc,twice,v,List.length_append,List.length_map,l]
      exact ⟨by omega,by simp; omega,List.pairwise_append.mpr ⟨m,by simp,by simp⟩⟩

theorem feasible (n w : Nat) :
    (∃ ks : List Nat, Tiles 0 n ks ∧ ks.length ≤ w ∧ ks.Pairwise (· ≥ ·)) ↔ Count n ≤ w := by
  constructor
  · rintro ⟨ks,t,b,_⟩
    have := tileBound t
    rw [countZero] at this
    omega
  · intro h
    obtain ⟨v,l,o⟩ := canonical n
    have t := orderedTiles (cover n) o 0 (by simp)
    rw [Nat.zero_add,v] at t
    exact ⟨_,t,by omega,o⟩

theorem impossible : ¬ ∃ ks : List Nat, Tiles 0 3 ks ∧ ks.length ≤ 1 ∧ ks.Pairwise (· ≥ ·) := by
  rw [feasible]
  decide +kernel
#print axioms feasible
#print axioms impossible

theorem units (s n r : Nat) : Tiles s n (List.replicate r 0) ↔ s+r=n := by
  induction r generalizing s with
  | zero => simp [Tiles]
  | succ r ih =>
    rw [List.replicate_succ,Tiles,ih]
    simp only [Nat.pow_zero,Nat.one_dvd,true_and]
    omega

theorem frontierTiles (s n r : Nat) (ks : List Nat) :
    Tiles s (n+r) (ks++List.replicate r 0) ↔ Tiles s n ks := by
  induction ks generalizing s with
  | nil => rw [List.nil_append,units,Tiles]; omega
  | cons a ks ih => rw [List.cons_append,Tiles,ih,Tiles]

theorem frontier (n r w : Nat) :
    (∃ ks : List Nat, let all := ks++List.replicate r 0
                      Tiles 0 (n+r) all ∧ all.length ≤ w ∧ all.Pairwise (· ≥ ·)) ↔ Count n+r ≤ w := by
  constructor
  · rintro ⟨ks,t,b,_⟩
    have h := tileBound ((frontierTiles 0 n r ks).mp t)
    rw [countZero] at h
    rw [List.length_append,List.length_replicate] at b
    omega
  · intro h
    obtain ⟨ks,t,b,o⟩ := (feasible n (Count n)).mpr (Nat.le_refl _)
    refine ⟨ks,(frontierTiles 0 n r ks).mpr t,?_,?_⟩
    · rw [List.length_append,List.length_replicate]; omega
    · apply List.pairwise_append.mpr
      refine ⟨o,?_,?_⟩
      · induction r with
        | zero => simp
        | succ r ih =>
          rw [List.replicate_succ,List.pairwise_cons]
          refine ⟨?_,?_⟩
          · intro x hx; have := List.eq_of_mem_replicate hx; omega
          · exact ih (by omega)
      · intro a _ x hx; have := List.eq_of_mem_replicate hx; omega
#print axioms frontier
