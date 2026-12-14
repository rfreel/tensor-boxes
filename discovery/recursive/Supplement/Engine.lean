import Model
import Solution
namespace D
variable {S : Type} {g : Sys S} {r : List S}

theorem least (g : Sys S) (p : S → Prop) (h : Inv g p) : ∀ x, Reach g x → p x := by
  intro x hx
  induction hx with
  | root => exact h.1
  | next _ ha ih => exact h.2 _ ih _ ha

theorem walked (g : Sys S) (w : List Nat) : Reach g (follow g w) := by
  suffices ∀ x, Reach g x → Reach g (w.foldl (fun y a =>
      if a ∈ g.acts then g.step y a else y) x) from this _ .root
  induction w with
  | nil => exact fun _ h => h
  | cons a w ih =>
    intro x h
    rw [List.foldl_cons]
    apply ih
    split
    · exact .next h (by assumption)
    · exact h

theorem witness (g : Sys S) (p : S → Bool) (w : List Nat)
    (h : p (follow g w) = false) : ¬ Safe g p := by
  intro yes
  have := yes _ (walked g w)
  simp_all

variable [DecidableEq S]
theorem closedIff : closed g r = true ↔ ∀ x ∈ r, ∀ a ∈ g.acts, g.step x a ∈ r := by
  simp [closed,List.all_eq_true]

theorem checkIff : cert g r = true ↔ Inv g (· ∈ r) := by
  simp [cert,Inv,closedIff]

theorem certified (g : Sys S) (p : S → Bool) (r : List S)
    (c : cert g r = true) (ok : r.all p = true) : Safe g p :=
  fun x h => List.all_eq_true.mp ok x (least _ _ (checkIff.mp c) x h)

theorem growIff (x : S) :
    x ∈ grow g r ↔ x ∈ r ∨ ∃ y ∈ r, ∃ a ∈ g.acts, g.step y a = x := by
  simp [grow]

theorem enlarge (g : Sys S) (r : List S) : r ⊆ grow g r :=
  fun _ hx => (growIff _).mpr (.inl hx)

def Valid (g : Sys S) (r : List S) := g.start ∈ r ∧ ∀ x ∈ r, Reach g x

theorem more (h : Valid g r) : Valid g (grow g r) := by
  refine ⟨enlarge g r h.1,?_⟩
  intro x hx
  rcases (growIff _).mp hx with a|⟨y,hy,b,hb,rfl⟩
  · exact h.2 _ a
  · exact .next (h.2 _ hy) hb

theorem validLoop (n : Nat) (h : Valid g r) : Valid g (loop g r n) := by
  induction n generalizing r with
  | zero => exact h
  | succ n ih =>
    rw [loop]; split
    · exact h
    · exact ih (more h)

theorem validSolve (g : Sys S) (n : Nat) : Valid g (solve g n) :=
  validLoop n (by simp [Valid,Reach.root])

theorem fresh (h : closed g r ≠ true) : ∃ x, x ∈ grow g r ∧ x ∉ r := by
  apply Classical.byContradiction
  intro no
  apply h
  apply closedIff.mpr
  intro y hy a ha
  exact Classical.byContradiction fun bad =>
    no ⟨_,(growIff _).mpr (.inr ⟨y,hy,a,ha,rfl⟩),bad⟩

-- Only a cardinal bound is needed at runtime. The cover is proof data.
theorem stops (u : List S) (cover : ∀ x, Reach g x → x ∈ u)
    (n : Nat) (v : Valid g r) (seen : List S) (nodup : seen.Nodup)
    (sub : seen ⊆ r) (bound : u.length ≤ n + seen.length) :
    closed g (loop g r n) = true := by
  induction n generalizing r seen with
  | zero =>
    apply Classical.byContradiction
    intro no
    obtain ⟨x,hx,hn⟩ := fresh (g:=g) (r:=r) no
    have nd : (x::seen).Nodup := List.nodup_cons.mpr ⟨fun a => hn (sub a),nodup⟩
    have ss : x::seen ⊆ grow g r := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl|h
      · exact hx
      · exact enlarge _ _ (sub h)
    have l := nd.length_le_of_subset (l₂:=u) (fun y hy => cover y ((more v).2 y (ss hy)))
    simp only [List.length_cons] at l
    omega
  | succ n ih =>
    rw [loop]
    split
    · assumption
    next no =>
      obtain ⟨x,hx,hn⟩ := fresh no
      apply ih (more v) (x::seen) (List.nodup_cons.mpr ⟨fun a => hn (sub a),nodup⟩)
      · intro y hy
        rcases List.mem_cons.mp hy with rfl|h
        · exact hx
        · exact enlarge _ _ (sub h)
      · simp only [List.length_cons]; omega

theorem complete (g : Sys S) (u : List S) (cover : ∀ x, Reach g x → x ∈ u)
    (n : Nat) (bound : u.length ≤ n) :
    closed g (solve g n) = true := by
  apply stops u cover n _ [] (by simp) (by simp) (by simpa using bound)
  simp [Valid,Reach.root]

theorem exactSet (g : Sys S) (n : Nat) (h : closed g (solve g n) = true) :
    ∀ x, x ∈ solve g n ↔ Reach g x :=
  fun x => ⟨(validSolve g n).2 x, least g (· ∈ solve g n)
    ⟨(validSolve g n).1,closedIff.mp h⟩ x⟩

theorem verdict (g : Sys S) (p : S → Bool) (n : Nat) (b : Bool)
    (h : test g p n = some b) : Safe g p ↔ b = true := by
  simp only [test] at h
  split at h
  next hp =>
    split at h
    next hc =>
      have ok : Safe g p := fun x hx => List.all_eq_true.mp hp x ((exactSet g n hc x).mpr hx)
      simp_all
    next => contradiction
  next hp =>
    have bad : ¬ Safe g p := fun a =>
      hp (List.all_eq_true.mpr (fun x hx => a x ((validSolve g n).2 _ hx)))
    simp_all

theorem total (g : Sys S) (u : List S) (cover : ∀ x, Reach g x → x ∈ u)
    (n : Nat) (bound : u.length ≤ n) (p : S → Bool) :
    ∃ b, test g p n = some b ∧ (Safe g p ↔ b = true) := by
  have c := complete g u cover n bound
  have e : test g p n = some ((solve g n).all p) := by
    unfold test
    simp only [c]
    cases (solve g n).all p <;> rfl
  exact ⟨_,e,verdict _ _ _ _ e⟩

omit [DecidableEq S] in
theorem advance (g : Sys S) (x : S) (a : Nat) (h : Reach g x) : Reach g (tick g x a) := by
  unfold tick
  split
  · exact .next h (by assumption)
  · exact h

omit [DecidableEq S] in
theorem localize {T : Type} (g : Sys S) (h : Sys T) (as : List Nat)
    (f : S → T → Nat → Nat × Nat) (z : S × T) (hz : Reach (fork g h as f) z) :
    Reach g z.1 ∧ Reach h z.2 := by
  induction hz with
  | root => exact ⟨.root,.root⟩
  | next _ _ ih => exact ⟨advance _ _ _ ih.1,advance _ _ _ ih.2⟩

omit [DecidableEq S] in
theorem sizeCross {T : Type} (l : List S) (r : List T) :
    (l.flatMap fun x => r.map fun y => (x,y)).length = l.length * r.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih,Nat.succ_mul,Nat.add_comm]

omit [DecidableEq S] in
theorem recursiveCap (p : Plan S g) (ok : Adequate p) :
    ∃ u : List S, (∀ x, Reach g x → x ∈ u) ∧ u.length ≤ budget p := by
  induction p with
  | leaf g n => exact ok
  | @pair X Y dx dy a b l r as f il ir =>
    rw [Adequate] at ok
    obtain ⟨u,hu,bu⟩ := il ok.1
    obtain ⟨v,hv,bv⟩ := ir ok.2
    have hl := exactSet a _ (complete a u hu _ bu)
    have hr := exactSet b _ (complete b v hv _ bv)
    refine ⟨(solve a (budget l)).flatMap fun x => (solve b (budget r)).map fun y => (x,y),?_,?_⟩
    · rintro ⟨x,y⟩ h
      have hh := localize _ _ _ _ _ h
      exact List.mem_flatMap.mpr ⟨x,(hl _).mpr hh.1,List.mem_map.mpr ⟨y,(hr _).mpr hh.2,rfl⟩⟩
    · rw [sizeCross,budget]; exact Nat.le_refl _

theorem recursiveExact (p : Plan S g) (ok : Adequate p) :
    ∀ x, x ∈ solve g (budget p) ↔ Reach g x := by
  obtain ⟨u,h,b⟩ := recursiveCap p ok
  exact exactSet _ _ (complete g u h _ b)

theorem recursiveDecision (p : Plan S g) (ok : Adequate p) (obs : S → Bool) :
    ∃ b, test g obs (budget p) = some b ∧ (Safe g obs ↔ b = true) := by
  obtain ⟨u,h,b⟩ := recursiveCap p ok
  exact total g u h _ b obs

-- A proof-level product cover is never enumerated by budget.
theorem compressed {O : Type} {m n : Z.Machine Nat O} {q : m.S → n.S}
    (e : Z.Exact m n q) (x : m.S) (as : List Nat) (y : n.S) :
    Reach (project n (q x) as) y ↔
    ∃ z, Reach (project m x as) z ∧ q z = y := by
  constructor
  · intro h
    induction h with
    | root => exact ⟨x,.root,rfl⟩
    | @next s a _ ha ih =>
      obtain ⟨z,hz,rfl⟩ := ih
      exact ⟨m.step z a,.next hz ha,(e.next z a).symm⟩
  · rintro ⟨z,hz,rfl⟩
    induction hz with
    | root => exact .root
    | @next z a _ ha ih =>
      change Reach _ (q (m.step z a))
      rw [← e.next]
      exact .next ih ha

theorem quotientSafety {O : Type} (t : Z.Tree Nat O)
    (x : (Z.compile t).raw.S) (as : List Nat) (p : O → Bool) :
    Safe (project (Z.compile t).raw x as) (fun s => p ((Z.compile t).raw.showAt s)) ↔
    Safe (project (Z.compile t).small ((Z.compile t).encode x) as)
      (fun s => p ((Z.compile t).small.showAt s)) := by
  have e := (Z.recursiveMinimum t).1
  constructor
  · intro h y hy
    obtain ⟨z,hz,rfl⟩ := (compressed e x as y).mp hy
    simp only [e.obs]
    exact h _ hz
  · intro h z hz
    have a := h _ ((compressed e x as _).mpr ⟨z,hz,rfl⟩)
    simpa only [e.obs] using a

theorem necessary {O : Type} (t : Z.Tree Nat O) (x y : (Z.compile t).raw.S)
    (hne : (Z.compile t).encode x ≠ (Z.compile t).encode y) :
    ∃ w, Z.trace (Z.compile t).raw x w ≠ Z.trace (Z.compile t).raw y w := by
  apply Classical.byContradiction
  intro no
  exact hne (((Z.recursiveMinimum t).2.2 x y).mpr fun w =>
    Classical.byContradiction fun h => no ⟨w,h⟩)

theorem grammarExact (g : Sys S) (n : Nat) (h : closed g (solve g n) = true)
    (ps : List (S → Bool)) (p : S → Bool) :
    p ∈ infer g n ps ↔ p ∈ ps ∧ Safe g p := by
  simp only [infer,List.mem_filter,beq_iff_eq]
  constructor
  · rintro ⟨hp,e⟩
    exact ⟨hp,(verdict _ _ _ _ e).mpr rfl⟩
  · rintro ⟨hp,ok⟩
    have a : (solve g n).all p = true :=
      List.all_eq_true.mpr fun x hx => ok _ ((validSolve _ _).2 _ hx)
    exact ⟨hp,by simp [test,a,h]⟩

omit [DecidableEq S] in
theorem pairIff (g : Sys S) (p : S → Bool) (x y : S) :
    Safe (paired g x y) (agrees p) ↔ ∀ w, observe g p x w = observe g p y w := by
  constructor
  · intro h w
    suffices ∀ z, Reach (paired g x y) z → observe g p z.1 w = observe g p z.2 w from
      this (x,y) .root
    induction w with
    | nil => exact fun z hz => eq_of_beq (h z hz)
    | cons a w ih =>
      intro z hz
      rw [observe,observe]
      by_cases ha : a ∈ g.acts
      · exact ih _ (.next hz ha)
      · simp only [tick,ite_eq_right ha]
        exact ih _ hz
  · intro h z hz
    suffices ∀ w, observe g p z.1 w = observe g p z.2 w from beq_iff_eq.mpr (this [])
    induction hz with
    | root => exact h
    | @next u a _ _ ih => exact fun w => ih (a::w)

theorem pairExact (g : Sys S) (p : S → Bool) (x y : S) (n : Nat) (b : Bool)
    (h : equivalent g p x y n = some b) :
    (∀ w, observe g p x w = observe g p y w) ↔ b = true :=
  (pairIff g p x y).symm.trans (verdict _ _ _ _ h)

theorem distinguish (g : Sys S) (p : S → Bool) (x y : S) (n : Nat)
    (h : equivalent g p x y n = some false) :
    ∃ w, observe g p x w ≠ observe g p y w := by
  apply Classical.byContradiction
  intro no
  exact Bool.false_ne_true ((pairExact g p x y n false h).mp fun w =>
    Classical.byContradiction fun ne => no ⟨w,ne⟩)

theorem pairTotal (g : Sys S) (p : S → Bool) (x y : S) (u : List S)
    (hx : ∀ z, Reach {g with start := x} z → z ∈ u)
    (hy : ∀ z, Reach {g with start := y} z → z ∈ u) :
    ∃ b, equivalent g p x y (u.length*u.length) = some b ∧
      ((∀ w, observe g p x w = observe g p y w) ↔ b = true) := by
  have sub : ∀ z, Reach (paired g x y) z →
      z ∈ (u.flatMap fun i => u.map fun j => (i,j)) := by
    rintro ⟨i,j⟩ h
    have hh := localize _ _ _ _ _ h
    exact List.mem_flatMap.mpr ⟨i,hx _ hh.1,List.mem_map.mpr ⟨j,hy _ hh.2,rfl⟩⟩
  obtain ⟨b,e,_⟩ := total _ _ sub (u.length*u.length) (by rw [sizeCross]; omega) (agrees p)
  exact ⟨b,e,pairExact g p x y _ _ e⟩
end D
namespace D
theorem selectExact {S : Type} [DecidableEq S] (g : Sys S) (n : Nat)
    (h : closed g (solve g n) = true) (ps : List (S → Bool)) (p : S → Bool) :
    p ∈ select (solve g n) ps ↔ p ∈ ps ∧ Safe g p := by
  simp only [select,List.mem_filter,List.all_eq_true,exactSet g n h,Safe]
end D
namespace D
theorem exactCertificate {S : Type} [DecidableEq S] (g : Sys S) (r : List S)
    (ws : List (List Nat)) (h : cert g r = true) (e : ws.map (follow g) = r) :
    ∀ x, x ∈ r ↔ Reach g x := by
  intro x
  refine ⟨?_,least _ _ (checkIff.mp h) _⟩
  intro hx
  rw [← e] at hx
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hx
  exact walked _ _
end D
