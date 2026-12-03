/-
  Annex D (SvelteLegacy): directed graphs given by a list of edges, cycles, and a decision
  procedure for "the graph contains a cycle" (OrderReactiveStatements step 3,
  sec-orderreactivestatements, legacy.reactive.cycle). See spec/93-annex-d-formal/11-legacy.md.
-/

namespace SvelteLegacy

/-- The graph with edge list `E` has a path of one or more edges from `a` to `b` (the transitive
    closure of the edge relation; the graph of step 3 of sec-orderreactivestatements, whose
    nodes are bindings identified by their names). -/
inductive Reach (E : List (String × String)) : String → String → Prop where
  | single {a b : String} : (a, b) ∈ E → Reach E a b
  | cons {a b c : String} : (a, b) ∈ E → Reach E b c → Reach E a c

/-- The graph with edge list `E` contains a cycle (sec-orderreactivestatements step 3,
    legacy.reactive.cycle): some node reaches itself by one or more edges. -/
def Cycle (E : List (String × String)) : Prop := ∃ a, Reach E a a

/-- `HasWalk E n a`: there is a walk of exactly `n` edges starting at `a` (a helper for the
    decision procedure of `Cycle`, sec-orderreactivestatements step 3). -/
inductive HasWalk (E : List (String × String)) : Nat → String → Prop where
  | zero (a : String) : HasWalk E 0 a
  | succ {n : Nat} {a b : String} : (a, b) ∈ E → HasWalk E n b → HasWalk E (n + 1) a

/-- The nodes that start a walk of `n` edges, computed round by round (sec-orderreactivestatements
    step 3): round 0 is every endpoint of an edge, round `n + 1` the sources of edges whose target
    is in round `n`. -/
def walkers (E : List (String × String)) : Nat → List String
  | 0 => E.map Prod.fst ++ E.map Prod.snd
  | n + 1 =>
    let w := walkers E n
    (E.map Prod.fst).filter fun a => E.any fun e => e.1 == a && w.contains e.2

/-- Whether the graph has a cycle (sec-orderreactivestatements step 3): whether some node starts
    a walk with more edges than the graph has. `hasCycle_iff` proves that this decides `Cycle`. -/
def hasCycle (E : List (String × String)) : Bool :=
  !(walkers E (E.length + 1)).isEmpty

/-- `IsWalk E l`: consecutive elements of `l` are joined by edges of `E` (sec-orderreactivestatements). -/
def IsWalk (E : List (String × String)) : List String → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => (a, b) ∈ E ∧ IsWalk E (b :: t)

theorem Reach.trans {E : List (String × String)} {a b c : String}
    (h1 : Reach E a b) (h2 : Reach E b c) : Reach E a c := by
  induction h1 with
  | single h => exact Reach.cons h h2
  | cons h _ ih => exact Reach.cons h (ih h2)

theorem Reach.tail {E : List (String × String)} {a b c : String}
    (h1 : Reach E a b) (h2 : (b, c) ∈ E) : Reach E a c :=
  h1.trans (Reach.single h2)

theorem mem_walkers_zero {E : List (String × String)} {e : String × String} (h : e ∈ E) :
    e.2 ∈ walkers E 0 := by
  simp only [walkers, List.mem_append, List.mem_map]
  exact Or.inr ⟨e, h, rfl⟩

/-- Round `n + 1` of `walkers` is exactly the nodes that start a walk of `n + 1` edges. -/
theorem mem_walkers_succ (E : List (String × String)) :
    ∀ (n : Nat) (a : String), a ∈ walkers E (n + 1) ↔ HasWalk E (n + 1) a := by
  intro n
  induction n with
  | zero =>
    intro a
    simp only [walkers, List.mem_filter, List.mem_map, List.any_eq_true, Bool.and_eq_true,
      beq_iff_eq, List.contains_iff_mem]
    constructor
    · rintro ⟨_, e, he, h1, h2⟩
      cases e with
      | mk x y =>
        simp only at h1
        subst h1
        exact HasWalk.succ he (HasWalk.zero _)
    · intro h
      cases h with
      | @succ _ _ b hab _ =>
        refine ⟨⟨_, hab, rfl⟩, (a, b), hab, rfl, ?_⟩
        exact mem_walkers_zero hab
  | succ n ih =>
    intro a
    simp only [walkers] at ih ⊢
    simp only [List.mem_filter, List.mem_map, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
      List.contains_iff_mem] at ih ⊢
    constructor
    · rintro ⟨_, e, he, h1, h2⟩
      cases e with
      | mk x y =>
        simp only at h1 h2
        subst h1
        exact HasWalk.succ he ((ih y).1 h2)
    · intro h
      cases h with
      | @succ _ _ b hab hw =>
        refine ⟨⟨_, hab, rfl⟩, (a, b), hab, rfl, ?_⟩
        exact (ih b).2 hw

/-- A node on a cycle starts walks of every length. -/
theorem hasWalk_of_reach {E : List (String × String)} {a : String} (ha : Reach E a a) :
    ∀ n x, Reach E x a → HasWalk E n x := by
  intro n
  induction n with
  | zero => intro x _; exact HasWalk.zero x
  | succ n ih =>
    intro x hx
    cases hx with
    | single h => exact HasWalk.succ h (ih a ha)
    | cons h h' => exact HasWalk.succ h (ih _ h')

/-- A walk of `n` edges, as a list of the `n` nodes after its start, each the target of an
    edge. -/
theorem walk_of_hasWalk {E : List (String × String)} :
    ∀ {n : Nat} {a : String}, HasWalk E n a →
      ∃ t : List String, t.length = n ∧ IsWalk E (a :: t) ∧ ∀ y ∈ t, y ∈ E.map Prod.snd := by
  intro n a h
  induction h with
  | zero a => exact ⟨[], rfl, trivial, by simp⟩
  | @succ n a b hab _ ih =>
    obtain ⟨t, hl, hw, hm⟩ := ih
    refine ⟨b :: t, by simp [hl], ⟨hab, hw⟩, ?_⟩
    intro y hy
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact List.mem_map.2 ⟨(a, y), hab, rfl⟩
    · exact hm y hy

theorem reach_of_isWalk_mem {E : List (String × String)} :
    ∀ (t : List String) (x y : String), IsWalk E (x :: t) → y ∈ t → Reach E x y := by
  intro t
  induction t with
  | nil => intro _ _ _ hy; simp at hy
  | cons b t ih =>
    intro x y hw hy
    simp only [IsWalk] at hw
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact Reach.single hw.1
    · exact Reach.cons hw.1 (ih b y hw.2 hy)

theorem cycle_of_isWalk_not_nodup {E : List (String × String)} :
    ∀ l : List String, IsWalk E l → ¬ l.Nodup → Cycle E := by
  intro l
  induction l with
  | nil => intro _ h; exact absurd List.nodup_nil h
  | cons x t ih =>
    intro hw hnd
    by_cases hx : x ∈ t
    · exact ⟨x, reach_of_isWalk_mem t x x hw hx⟩
    · have hnd' : ¬ t.Nodup := by
        intro ht; exact hnd (List.nodup_cons.2 ⟨hx, ht⟩)
      cases t with
      | nil => exact absurd List.nodup_nil hnd'
      | cons b t => exact ih hw.2 hnd'

/-- The pigeonhole principle for lists: a list without duplicates whose elements all occur in
    `m` is not longer than `m`. -/
theorem length_le_of_nodup_subset {α : Type} [DecidableEq α] :
    ∀ (l m : List α), l.Nodup → (∀ x ∈ l, x ∈ m) → l.length ≤ m.length := by
  intro l
  induction l with
  | nil => intros; simp
  | cons a t ih =>
    intro m hnd hsub
    have ha : a ∈ m := hsub a (by simp)
    have hnd' := List.nodup_cons.1 hnd
    have hsub' : ∀ x ∈ t, x ∈ m.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hnd'.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (by simp [hx]))
    have := ih (m.erase a) hnd'.2 hsub'
    rw [List.length_erase_of_mem ha] at this
    have hpos : 0 < m.length := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

/-- `hasCycle` decides `Cycle` (sec-orderreactivestatements step 3). -/
theorem hasCycle_iff (E : List (String × String)) : hasCycle E = true ↔ Cycle E := by
  unfold hasCycle
  constructor
  · intro h
    have hne : walkers E (E.length + 1) ≠ [] := by
      intro he; simp [he] at h
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hne
    have hw := (mem_walkers_succ E E.length a).1 ha
    obtain ⟨t, hl, hiw, hm⟩ := walk_of_hasWalk hw
    have htw : IsWalk E t := by
      cases t with
      | nil => trivial
      | cons b t => exact hiw.2
    by_cases hnd : t.Nodup
    · have := length_le_of_nodup_subset t (E.map Prod.snd) hnd hm
      simp only [List.length_map] at this
      omega
    · exact cycle_of_isWalk_not_nodup t htw hnd
  · rintro ⟨a, ha⟩
    have hw := hasWalk_of_reach ha (E.length + 1) a ha
    have hm := (mem_walkers_succ E E.length a).2 hw
    cases hwk : walkers E (E.length + 1) with
    | nil => rw [hwk] at hm; simp at hm
    | cons _ _ => rfl

/-- `Cycle` is decidable, by `hasCycle` (sec-orderreactivestatements step 3). -/
instance (E : List (String × String)) : Decidable (Cycle E) :=
  decidable_of_iff _ (hasCycle_iff E)

end SvelteLegacy
