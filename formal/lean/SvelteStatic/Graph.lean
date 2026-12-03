/-
  Annex D.3 (SvelteStatic): cycles in a finite directed graph whose vertices are names, for step 3
  of OrderReactiveStatements (sec-orderreactivestatements, legacy.reactive.cycle: "if the graph
  whose edges are edges (each binding identified by its name) contains a cycle").

  `hasCycle` decides the property by saturating the edge list into its transitive closure, one new
  pair at a time; `hasCycle_iff` proves that it decides exactly `∃ a, TransGen (Edge E) a a`, the
  existence of a non-empty path from a vertex to itself. See spec/93-annex-d-formal/05-static.md.
-/
import SvelteCore

namespace SvelteStatic.Graph

/-- The edges of a graph whose vertices are names (sec-orderreactivestatements step 2). -/
abbrev Edges := List (String × String)

/-- The edge relation of `E`. -/
def Edge (E : Edges) (a b : String) : Prop := (a, b) ∈ E

/-- A pair `(p.1, q.2)` with `p ∈ R`, `q ∈ E`, `q.1 = p.2`, that is not in `R`, if there is one:
    one step of the transitive closure that `R` lacks. -/
def findNew (E R : Edges) : Option (String × String) :=
  R.findSome? (fun p => E.findSome? (fun q =>
    if q.1 == p.2 && !R.contains (p.1, q.2) then some (p.1, q.2) else none))

/-- Adds the pairs of `findNew` to `R`, one at a time, at most `fuel` times. -/
def saturate (E : Edges) : Nat → Edges → Edges
  | 0, R => R
  | fuel + 1, R =>
    match findNew E R with
    | none => R
    | some x => saturate E fuel (R ++ [x])

/-- The vertices of `E`: the names at either end of an edge. -/
def vertices (E : Edges) : List String := E.map (·.1) ++ E.map (·.2)

/-- All pairs of vertices of `E`. -/
def allPairs (E : Edges) : Edges := (vertices E).flatMap (fun a => (vertices E).map (a, ·))

/-- The edges of `E` without repetitions. -/
def uniq : Edges → Edges
  | [] => []
  | a :: l => if (uniq l).contains a then uniq l else a :: uniq l

/-- The transitive closure of `E`, as a list of pairs. -/
def closure (E : Edges) : Edges := saturate E ((allPairs E).length + 1) (uniq E)

/-- Whether the graph `E` contains a cycle (sec-orderreactivestatements step 3). -/
def hasCycle (E : Edges) : Bool := (closure E).any (fun p => p.1 == p.2)

/-! ## Proofs -/

theorem mem_uniq {l : Edges} {x : String × String} : x ∈ uniq l ↔ x ∈ l := by
  induction l with
  | nil => simp [uniq]
  | cons a l ih =>
    simp only [uniq]
    split
    · rename_i h
      rw [ih]
      simp only [List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | h')
        · exact ih.mp (List.contains_iff_mem.mp h)
        · exact h'
    · simp [ih]

theorem nodup_uniq (l : Edges) : (uniq l).Nodup := by
  induction l with
  | nil => simp [uniq]
  | cons a l ih =>
    simp only [uniq]
    split
    · exact ih
    · rename_i h
      refine List.nodup_cons.mpr ⟨?_, ih⟩
      intro hm
      exact h (List.contains_iff_mem.mpr hm)

/-- A list without duplicates whose elements are in `L` is not longer than `L`. -/
theorem length_le_of_nodup {α : Type} [DecidableEq α] :
    ∀ {l L : List α}, l.Nodup → (∀ x ∈ l, x ∈ L) → l.length ≤ L.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l, L, hn, hs => by
    have ha : a ∈ L := hs a (by simp)
    have hn' := List.nodup_cons.mp hn
    have hsub : ∀ x ∈ l, x ∈ L.erase a := by
      intro x hx
      have hxa : x ≠ a := fun e => hn'.1 (e ▸ hx)
      exact (List.mem_erase_of_ne hxa).mpr (hs x (by simp [hx]))
    have ih := length_le_of_nodup hn'.2 hsub
    rw [List.length_erase_of_mem ha] at ih
    have hpos : 0 < L.length := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

theorem findNew_none {E R : Edges} (h : findNew E R = none) :
    ∀ p ∈ R, ∀ q ∈ E, q.1 = p.2 → (p.1, q.2) ∈ R := by
  intro p hp q hq he
  simp only [findNew, List.findSome?_eq_none_iff] at h
  have h2 := h p hp q hq
  apply Classical.byContradiction
  intro hn
  simp [he] at h2
  exact hn h2

theorem findNew_some {E R : Edges} {x : String × String} (h : findNew E R = some x) :
    x ∉ R ∧ ∃ p ∈ R, ∃ q ∈ E, q.1 = p.2 ∧ x = (p.1, q.2) := by
  simp only [findNew] at h
  obtain ⟨p, hp, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨q, hq, h⟩ := List.exists_of_findSome?_eq_some h
  split at h
  · rename_i hc
    cases h
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
    refine ⟨fun hm => ?_, p, hp, q, hq, hc.1, rfl⟩
    have : R.contains (p.1, q.2) = true := List.contains_iff_mem.mpr hm
    rw [hc.2] at this
    cases this
  · cases h

/-- Every pair of `saturate` is a path of the graph, when every pair of the start is. -/
theorem saturate_sound (E : Edges) :
    ∀ (fuel : Nat) (R : Edges), (∀ p ∈ R, Relation.TransGen (Edge E) p.1 p.2) →
      ∀ p ∈ saturate E fuel R, Relation.TransGen (Edge E) p.1 p.2
  | 0, R, h => by simpa [saturate] using h
  | fuel + 1, R, h => by
    simp only [saturate]
    split
    · exact h
    · rename_i x hx
      apply saturate_sound E fuel
      intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact h p hp
      · simp only [List.mem_singleton] at hp
        subst hp
        obtain ⟨_, p', hp', q, hq, he, rfl⟩ := findNew_some hx
        refine Relation.TransGen.tail (h p' hp') ?_
        obtain ⟨q1, q2⟩ := q
        simp only at he ⊢
        subst he
        exact hq

theorem mem_vertices_fst {E : Edges} {q : String × String} (h : q ∈ E) : q.1 ∈ vertices E := by
  simp only [vertices, List.mem_append, List.mem_map]
  exact Or.inl ⟨q, h, rfl⟩

theorem mem_vertices_snd {E : Edges} {q : String × String} (h : q ∈ E) : q.2 ∈ vertices E := by
  simp only [vertices, List.mem_append, List.mem_map]
  exact Or.inr ⟨q, h, rfl⟩

theorem mem_allPairs {E : Edges} {x : String × String} (h1 : x.1 ∈ vertices E)
    (h2 : x.2 ∈ vertices E) : x ∈ allPairs E := by
  simp only [allPairs, List.mem_flatMap, List.mem_map]
  exact ⟨x.1, h1, x.2, h2, rfl⟩

/-- With enough fuel, `saturate` stops at a list closed under one more step of the graph. -/
theorem saturate_closed (E : Edges) :
    ∀ (fuel : Nat) (R : Edges), R.Nodup → (∀ p ∈ R, p ∈ allPairs E) →
      (allPairs E).length < fuel + R.length →
      findNew E (saturate E fuel R) = none
  | 0, R, hn, hs, hl => by
    have := length_le_of_nodup hn hs
    omega
  | fuel + 1, R, hn, hs, hl => by
    simp only [saturate]
    split
    · assumption
    · rename_i x hx
      obtain ⟨hxR, p, hp, q, hq, _, rfl⟩ := findNew_some hx
      apply saturate_closed E fuel
      · exact List.nodup_append.mpr ⟨hn, by simp, by
          intro a ha b hb
          simp only [List.mem_singleton] at hb
          subst hb
          exact fun e => hxR (e ▸ ha)⟩
      · intro y hy
        rcases List.mem_append.mp hy with hy | hy
        · exact hs y hy
        · simp only [List.mem_singleton] at hy
          subst hy
          have hp' := hs p hp
          simp only [allPairs, List.mem_flatMap, List.mem_map] at hp'
          obtain ⟨a, ha, b, _, he⟩ := hp'
          exact mem_allPairs (by rw [← he]; exact ha) (mem_vertices_snd (q := q) hq)
      · simp only [List.length_append, List.length_singleton]
        omega

/-- `saturate` only adds pairs. -/
theorem subset_saturate (E : Edges) :
    ∀ (fuel : Nat) (R : Edges), ∀ p ∈ R, p ∈ saturate E fuel R
  | 0, R, p, h => by simpa [saturate] using h
  | fuel + 1, R, p, h => by
    simp only [saturate]
    split
    · exact h
    · exact subset_saturate E fuel _ p (List.mem_append_left _ h)

/-- Every path of the graph is a pair of a list that contains the edges and is closed under one
    more step. -/
theorem transGen_mem {E R : Edges} (hE : ∀ q ∈ E, q ∈ R)
    (hc : ∀ p ∈ R, ∀ q ∈ E, q.1 = p.2 → (p.1, q.2) ∈ R) {a b : String}
    (h : Relation.TransGen (Edge E) a b) : (a, b) ∈ R := by
  induction h with
  | single h => exact hE _ h
  | tail _ hbc ih => exact hc _ ih _ hbc rfl

/-- The pairs of `closure E` are exactly the pairs related by the transitive closure of the edges. -/
theorem mem_closure (E : Edges) (a b : String) :
    (a, b) ∈ closure E ↔ Relation.TransGen (Edge E) a b := by
  constructor
  · intro h
    exact saturate_sound E _ (uniq E) (fun p hp => Relation.TransGen.single (by
      show (p.1, p.2) ∈ E
      exact mem_uniq.mp hp)) (a, b) h
  · intro h
    have hc := saturate_closed E ((allPairs E).length + 1) (uniq E) (nodup_uniq E)
      (fun p hp => by
        have hp := mem_uniq.mp hp
        exact mem_allPairs (mem_vertices_fst hp) (mem_vertices_snd hp))
      (by omega)
    exact transGen_mem (fun q hq => subset_saturate E _ _ q (mem_uniq.mpr hq))
      (findNew_none hc) h

/-- **Cycle detection is correct** (sec-orderreactivestatements step 3, legacy.reactive.cycle):
    `hasCycle E` holds exactly when some vertex has a non-empty path to itself. -/
theorem hasCycle_iff (E : Edges) :
    hasCycle E = true ↔ ∃ a, Relation.TransGen (Edge E) a a := by
  simp only [hasCycle, List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨a, b⟩, hm, he⟩
    simp only at he
    subst he
    exact ⟨a, (mem_closure E a a).mp hm⟩
  · rintro ⟨a, h⟩
    exact ⟨(a, a), (mem_closure E a a).mpr h, rfl⟩

end SvelteStatic.Graph
