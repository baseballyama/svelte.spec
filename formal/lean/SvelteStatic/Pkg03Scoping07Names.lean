/-
  Annex D.5 (SvelteStatic), package 03-scoping-07: the generated names of `emit` are different from the
  names of the component, and from each other (scope.hygiene, scope.hygiene-globals), when the
  component has no name that sec-dollar-prefix reserves.

  See spec/93-annex-d-formal/05-static.md.
-/
import SvelteStatic.Pkg03Scoping07Eval

namespace SvelteStatic.Pkg03Scoping07

open SvelteCore

theorem length_le_sum {l : List String} {s : String} (h : s ∈ l) : s.length ≤ (l.map String.length).sum := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

theorem freshName_not_mem (used : List String) (n : String) : freshName used n ∉ used := by
  unfold freshName
  cases h : ((List.range (used.length + 1)).map (candidate n)).find? (fun x => !used.contains x) with
  | some x =>
    have := List.find?_some h
    simpa using this
  | none =>
    simp only [Option.getD_none]
    intro hm
    have := length_le_sum hm
    simp [longName, String.length_append] at this
    omega

theorem assignNames_spec : ∀ (ws : List (ScopeKey × String)) (used : List String),
    (∀ x ∈ assignNames used ws, x.2 ∉ used) ∧ ((assignNames used ws).map (·.2)).Nodup
  | [], _ => ⟨fun _ h => (List.not_mem_nil h).elim, List.nodup_nil⟩
  | (k, n) :: ws, used => by
    obtain ⟨h1, h2⟩ := assignNames_spec ws (freshName used n :: used)
    refine ⟨fun x hx => ?_, ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact freshName_not_mem used n
      · exact fun h => h1 x hx (List.mem_cons_of_mem _ h)
    · simp only [assignNames, List.map_cons, List.nodup_cons]
      refine ⟨fun h => ?_, h2⟩
      obtain ⟨x, hx, he⟩ := List.mem_map.mp h
      exact h1 x hx (by rw [he]; exact List.mem_cons_self)

theorem fixed_reserved (m : Nat) : ∀ n ∈ (fixedNames m).map (·.2), reserved n = true := by
  have : ∀ n ∈ ["$", "$$anchor", "$$props"], reserved n = true := by decide
  simpa [fixedNames] using this

/-- The names of the table of a component: none is a name of the component, and no two are equal. -/
theorem nameTable_spec (m : Nat) {u : CompUnit} (h : ∀ n ∈ userNames u, reserved n = false) :
    (∀ x ∈ nameTable m u, x.2 ∉ userNames u) ∧ ((nameTable m u).map (·.2)).Nodup := by
  obtain ⟨h1, h2⟩ := assignNames_spec (wants m u) ((fixedNames m).map (·.2) ++ userNames u)
  constructor
  · intro x hx hu
    rcases List.mem_append.mp hx with hx | hx
    · have := fixed_reserved m x.2 (List.mem_map.mpr ⟨x, hx, rfl⟩)
      rw [h _ hu] at this; cases this
    · exact h1 x hx (List.mem_append_right _ hu)
  · unfold nameTable
    rw [List.map_append]
    refine List.nodup_append.mpr ⟨by simp [fixedNames], h2, ?_⟩
    rintro a ha _ hb rfl
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
    exact h1 x hx (List.mem_append_left _ ha)

theorem key_of_name {l : List (ScopeKey × String)} (h : (l.map (·.2)).Nodup) {k k' : ScopeKey} {n : String}
    (h1 : (k, n) ∈ l) (h2 : (k', n) ∈ l) : k = k' := by
  induction l with
  | nil => cases h1
  | cons x l ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at h
    rcases List.mem_cons.mp h1 with h1 | h1 <;> rcases List.mem_cons.mp h2 with h2 | h2
    · exact (Prod.mk.inj (h1.trans h2.symm)).1
    · exact (h.1 _ h2 (by rw [← h1])).elim
    · exact (h.1 _ h1 (by rw [← h2])).elim
    · exact ih h.2 h1 h2

theorem mem_emit {p : Program} {k : ScopeKey} {n : String} (h : n ∈ emit p k) :
    ∃ u, p[k.comp]? = some u ∧ (k, n) ∈ nameTable k.comp u := by
  unfold emit genOf at h
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
  obtain ⟨h1, h2⟩ := List.mem_filter.mp hx
  have h2 : x.1 = k := by simpa using h2
  subst h2
  cases hu : p[x.1.comp]? with
  | none =>
    rw [List.getElem?_map, List.getElem?_zipIdx, hu] at h1
    simp at h1
  | some u =>
    rw [List.getElem?_map, List.getElem?_zipIdx, hu] at h1
    simp only [Option.map_some, Option.getD_some, Nat.zero_add] at h1
    exact ⟨u, rfl, h1⟩

/-- No component of the program has a name that is reserved for the implementation (sec-dollar-prefix). -/
def NoReserved (p : Program) : Prop := ∀ u ∈ p, ∀ n ∈ userNames u, reserved n = false

/-- **The generated names satisfy `Hygienic`**: whatever names a component declares and references, if
    none is reserved for the implementation. -/
theorem emit_hygienic {p : Program} (h : NoReserved p) : Hygienic (emit p) p where
  fresh m u hu k hk n hn := by
    subst hk
    obtain ⟨u', h1, h2⟩ := mem_emit hn
    rw [hu] at h1; cases h1
    exact (nameTable_spec _ (h u (List.mem_of_getElem? hu))).1 _ h2
  single k k' hk n hn hn' := by
    obtain ⟨u, h1, h2⟩ := mem_emit hn
    obtain ⟨u', h3, h4⟩ := mem_emit hn'
    rw [← hk, h1] at h3; cases h3
    rw [← hk] at h4
    exact key_of_name (nameTable_spec _ (h u (List.mem_of_getElem? h1))).2 h2 h4

end SvelteStatic.Pkg03Scoping07
