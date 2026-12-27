/-
  Annex D.6 (SvelteRender), package 10-template-tags-11: LegacyTagOrder (sec-legacytagorder).

  * `legacyOrder_sound`: the result has each const tag once, and each const tag after those that its initializer
    references;
  * `legacyOrder_cycle`: it fails only if the const tags have a cyclic dependency, which is a compile error
    (const.cycle).

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg10TemplateTags11

namespace SvelteRender.Pkg10TemplateTags11

set_option autoImplicit false

/-- The initializer of tag number `i` references a binding of tag number `j`, directly or through other tags. -/
inductive Path (tags : List Tag) : Nat → Nat → Prop
  | one {i j : Nat} : j ∈ tagDeps tags i → Path tags i j
  | step {i j k : Nat} : j ∈ tagDeps tags i → Path tags j k → Path tags i k

/-- The const tags have a cyclic dependency (const.cycle). -/
def Cyclic (tags : List Tag) : Prop := ∃ i, Path tags i i

section
variable {tags : List Tag}

theorem Path.trans {i j k : Nat} (h : Path tags i j) (h' : Path tags j k) : Path tags i k := by
  induction h with
  | one h => exact .step h h'
  | step h _ ih => exact .step h (ih h')

theorem tagDeps_lt {i j : Nat} (h : j ∈ tagDeps tags i) : j < tags.length := by
  unfold tagDeps at h
  split at h
  · obtain ⟨x, _, h⟩ := List.mem_filterMap.mp h
    exact (List.findIdx?_eq_some_iff_getElem.mp h).1
  · cases h

/-- A result so far: each tag once, after those that it references. -/
structure Sorted (tags : List Tag) (l : List Nat) : Prop where
  nodup : l.Nodup
  lt : ∀ i ∈ l, i < tags.length
  before : ∀ pre i post, l = pre ++ i :: post → ∀ j ∈ tagDeps tags i, j ∈ pre

/-- `r` is the result `res` with more tags, which are not in `path`. -/
def Extends (path res r : List Nat) : Prop := (∃ l, r = res ++ l) ∧ ∀ x ∈ r, x ∈ res ∨ x ∉ path

theorem Extends.trans {path r1 r2 r3 : List Nat} (h : Extends path r1 r2) (h' : Extends path r2 r3) :
    Extends path r1 r3 := by
  obtain ⟨⟨l1, h1⟩, h2⟩ := h
  obtain ⟨⟨l2, h3⟩, h4⟩ := h'
  refine ⟨⟨l1 ++ l2, by rw [h3, h1, List.append_assoc]⟩, fun x hx => ?_⟩
  rcases h4 x hx with h5 | h5
  · exact h2 x h5
  · exact .inr h5

theorem sorted_snoc {l : List Nat} {i : Nat} (h : Sorted tags l) (hi : i ∉ l) (hlt : i < tags.length)
    (hd : ∀ j ∈ tagDeps tags i, j ∈ l) : Sorted tags (l ++ [i]) := by
  refine ⟨?_, fun j hj => ?_, fun pre j post he k hk => ?_⟩
  · rw [List.nodup_append]
    refine ⟨h.nodup, by simp, fun a ha b hb => ?_⟩
    cases List.mem_singleton.mp hb
    exact fun he => hi (he ▸ ha)
  · rcases List.mem_append.mp hj with hj | hj
    · exact h.lt j hj
    · cases List.mem_singleton.mp hj; exact hlt
  · rcases List.append_eq_append_iff.mp he with ⟨as, h1, h2⟩ | ⟨bs, h1, h2⟩
    · cases as with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at h2
        obtain ⟨rfl, _⟩ := h2
        rw [h1, List.append_nil]
        exact hd k hk
      | cons a as => simp at h2
    · cases bs with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at h2
        rw [List.append_nil] at h1
        rw [← h1]
        exact hd k (h2.1 ▸ hk)
      | cons b bs =>
        simp only [List.cons_append, List.cons.injEq] at h2
        rw [← h2.1] at h1
        exact h.before pre j bs h1 k hk

theorem visit_spec : ∀ (n : Nat) (path res : List Nat) (i : Nat) (r : List Nat), Sorted tags res →
    i < tags.length → visit tags n path res i = some r → Sorted tags r ∧ Extends path res r ∧ i ∈ r
  | 0, _, _, _, _, _, _, h => by cases h
  | n + 1, path, res, i, r, hs, hlt, h => by
    rw [visit] at h
    split at h
    · cases h; exact ⟨hs, ⟨⟨[], by simp⟩, fun _ h => .inl h⟩, ‹_›⟩
    · split at h
      · cases h
      · rename_i h1 h2
        have hfold : ∀ (ds res r : List Nat), Sorted tags res → (∀ j ∈ ds, j < tags.length) →
            ds.foldlM (visit tags n (i :: path)) res = some r →
            Sorted tags r ∧ Extends (i :: path) res r ∧ ∀ j ∈ ds, j ∈ r := by
          intro ds
          induction ds with
          | nil => intro res r hs _ h; cases h; exact ⟨hs, ⟨⟨[], by simp⟩, fun _ h => .inl h⟩, fun _ h => by cases h⟩
          | cons d ds ih =>
            intro res r hs hd h
            simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
            obtain ⟨r1, h3, h4⟩ := h
            obtain ⟨h5, h6, h7⟩ := visit_spec n (i :: path) res d r1 hs (hd d (.head _)) h3
            obtain ⟨h8, h9, h10⟩ := ih r1 r h5 (fun j hj => hd j (.tail _ hj)) h4
            refine ⟨h8, h6.trans h9, fun j hj => ?_⟩
            rcases List.mem_cons.mp hj with rfl | hj
            · obtain ⟨l, rfl⟩ := h9.1; exact List.mem_append_left _ h7
            · exact h10 j hj
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨r', h3, rfl⟩ := h
        obtain ⟨h4, ⟨⟨l, h5⟩, h6⟩, h7⟩ := hfold _ _ _ hs (fun _ hj => tagDeps_lt hj) h3
        have hi : i ∉ r' := fun hm => (h6 i hm).elim h1 (fun h => h (.head _))
        refine ⟨sorted_snoc h4 hi hlt h7, ⟨⟨l ++ [i], by rw [h5, List.append_assoc]⟩, fun x hx => ?_⟩, by simp⟩
        rcases List.mem_append.mp hx with hx | hx
        · exact (h6 x hx).imp id (fun h h' => h (.tail _ h'))
        · cases List.mem_singleton.mp hx; exact .inr h2

/-- **[const.legacy-order]** LegacyTagOrder gives each const tag of the fragment exactly once, after all const tags
    whose bindings its initializer references. -/
theorem legacyOrder_sound {l : List Nat} (h : legacyOrder tags = some l) :
    l.Nodup ∧ (∀ i, i ∈ l ↔ i < tags.length) ∧
    ∀ pre i post, l = pre ++ i :: post → ∀ j ∈ tagDeps tags i, j ∈ pre := by
  have hfold : ∀ (ds res r : List Nat), Sorted tags res → (∀ j ∈ ds, j < tags.length) →
      ds.foldlM (visit tags (tags.length + 1) []) res = some r →
      Sorted tags r ∧ (∀ j ∈ res, j ∈ r) ∧ ∀ j ∈ ds, j ∈ r := by
    intro ds
    induction ds with
    | nil => intro res r hs _ h; cases h; exact ⟨hs, fun _ h => h, fun _ h => by cases h⟩
    | cons d ds ih =>
      intro res r hs hd h
      simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨r1, h3, h4⟩ := h
      obtain ⟨h5, ⟨⟨l1, h6⟩, _⟩, h7⟩ := visit_spec _ _ res d r1 hs (hd d (.head _)) h3
      obtain ⟨h8, h9, h10⟩ := ih r1 r h5 (fun j hj => hd j (.tail _ hj)) h4
      refine ⟨h8, fun j hj => h9 j (h6 ▸ List.mem_append_left _ hj), fun j hj => ?_⟩
      rcases List.mem_cons.mp hj with rfl | hj
      · exact h9 _ h7
      · exact h10 j hj
  obtain ⟨h1, _, h2⟩ := hfold _ [] l ⟨List.nodup_nil, by simp, by simp⟩
    (fun j hj => List.mem_range.mp hj) h
  exact ⟨h1.nodup, fun i => ⟨h1.lt i, fun hi => h2 i (List.mem_range.mpr hi)⟩, h1.before⟩

/-- The tags of `path` are being visited because the first one references `i`, the second one the first one, and so
    on. -/
inductive Chain (tags : List Tag) : Nat → List Nat → Prop
  | nil (i : Nat) : Chain tags i []
  | cons {i j : Nat} {path : List Nat} : i ∈ tagDeps tags j → Chain tags j path → Chain tags i (j :: path)

theorem Chain.path {i : Nat} {path : List Nat} (h : Chain tags i path) : ∀ k ∈ path, Path tags k i := by
  induction h with
  | nil => exact fun _ h => by cases h
  | cons h _ ih =>
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact .one h
    · exact (ih k hk).trans (.one h)

theorem visit_cycle : ∀ (n : Nat) (path res : List Nat) (i : Nat), i < tags.length → Chain tags i path →
    path.Nodup → (∀ j ∈ path, j < tags.length) → tags.length + 1 ≤ n + path.length →
    visit tags n path res i = none → Cyclic tags
  | 0, path, _, _, _, _, hn, hlt, hlen, _ => by
    have := hn.length_le_of_subset (l₂ := List.range tags.length) fun j hj => List.mem_range.mpr (hlt j hj)
    simp only [List.length_range] at this
    omega
  | n + 1, path, res, i, hi, hc, hn, hlt, hlen, h => by
    rw [visit] at h
    split at h
    · cases h
    · split at h
      · exact ⟨i, hc.path i ‹_›⟩
      · rename_i _ h2
        simp only [Option.map_eq_none_iff] at h
        have hfold : ∀ (ds res : List Nat), (∀ j ∈ ds, j ∈ tagDeps tags i) →
            ds.foldlM (visit tags n (i :: path)) res = none → Cyclic tags := by
          intro ds
          induction ds with
          | nil => intro _ _ h; cases h
          | cons d ds ih =>
            intro res hd h
            simp only [List.foldlM_cons, Option.bind_eq_bind] at h
            cases h3 : visit tags n (i :: path) res d with
            | none =>
              refine visit_cycle n (i :: path) res d (tagDeps_lt (hd d (.head _))) (.cons (hd d (.head _)) hc)
                (List.nodup_cons.mpr ⟨h2, hn⟩) (fun j hj => ?_) (by simp only [List.length_cons]; omega) h3
              rcases List.mem_cons.mp hj with rfl | hj
              · exact hi
              · exact hlt j hj
            | some r => rw [h3] at h; exact ih r (fun j hj => hd j (.tail _ hj)) h
        exact hfold _ _ (fun _ h => h) h

/-- **[const.legacy-order]** LegacyTagOrder exists for the const tags of every fragment without a cyclic
    dependency, which is a compile error (const.cycle). -/
theorem legacyOrder_cycle (h : ¬ Cyclic tags) : ∃ l, legacyOrder tags = some l := by
  cases h1 : legacyOrder tags with
  | some l => exact ⟨l, rfl⟩
  | none =>
    have hfold : ∀ (ds res : List Nat), (∀ j ∈ ds, j < tags.length) →
        ds.foldlM (visit tags (tags.length + 1) []) res = none → Cyclic tags := by
      intro ds
      induction ds with
      | nil => intro _ _ h; cases h
      | cons d ds ih =>
        intro res hd h
        simp only [List.foldlM_cons, Option.bind_eq_bind] at h
        cases h3 : visit tags (tags.length + 1) [] res d with
        | none =>
          exact visit_cycle _ [] res d (hd d (.head _)) (.nil d) List.nodup_nil (by simp) (by simp) h3
        | some r => rw [h3] at h; exact ih r (fun j hj => hd j (.tail _ hj)) h
    exact absurd (hfold _ _ (fun j hj => List.mem_range.mp hj) h1) h

end

end SvelteRender.Pkg10TemplateTags11
