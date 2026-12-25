/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-05): EachCollectionBindings computes exactly
  the bindings of the collection expression and what is reached from them through implicitly
  declared reactive bindings (sec-eachcollectionbindings).
  See spec/93-annex-d-formal/11-legacy.md.
-/
import SvelteLegacy.Pkg91AnnexBLegacy05

namespace SvelteLegacy.Pkg91AnnexBLegacy05

/-- `Follows next a b`: `b` is reached from `a` by zero or more steps of `next` (the recursion of
    Add, sec-eachcollectionbindings step 2). -/
inductive Follows {α : Type} (next : α → List α) : α → α → Prop where
  | refl (a : α) : Follows next a a
  | tail {a b c : α} : Follows next a b → c ∈ next b → Follows next a c

section
variable {α : Type} [DecidableEq α] (next : α → List α)

omit [DecidableEq α] in
theorem Follows.head {a b c : α} (h : b ∈ next a) (hf : Follows next b c) : Follows next a c := by
  induction hf with
  | refl => exact .tail (.refl a) h
  | tail _ hc ih => exact .tail ih hc

/-- The number of elements of `U` that are not in `res`. -/
def missing (U res : List α) : Nat := (U.filter fun x => decide (x ∉ res)).length

theorem missing_mono (U : List α) {res res' : List α} (h : ∀ x ∈ res, x ∈ res') :
    missing U res' ≤ missing U res := by
  unfold missing
  induction U with
  | nil => simp
  | cons u U ih =>
    by_cases h1 : u ∈ res
    · simpa [List.filter_cons, h1, h u h1] using ih
    · by_cases h2 : u ∈ res'
      · simp [h1, h2]; simp at ih; omega
      · simpa [List.filter_cons, h1, h2] using ih

theorem missing_lt (U : List α) {res : List α} {b : α} (hb : b ∈ U) (hn : b ∉ res) :
    missing U (res ++ [b]) < missing U res := by
  induction U with
  | nil => simp at hb
  | cons u U ih =>
    have hm : missing U (res ++ [b]) ≤ missing U res :=
      missing_mono U (fun x hx => List.mem_append_left _ hx)
    unfold missing at hm ih ⊢
    by_cases hu : u = b
    · subst hu
      simp only [List.filter_cons, hn, List.mem_append, List.mem_singleton, or_true,
        not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, not_false_eq_true,
        decide_true, List.length_cons]
      simp only [List.mem_append, List.mem_singleton] at hm
      omega
    · have hb' : b ∈ U := by
        rcases List.mem_cons.mp hb with h | h
        · exact absurd h.symm hu
        · exact h
      have := ih hb'
      by_cases h1 : u ∈ res
      · simpa [List.filter_cons, h1] using this
      · simpa [List.filter_cons, h1, hu] using this

/-- What a call of Add, or a sequence of calls for the elements of `L`, does to the list `res`:
    it keeps its elements, adds those of `L` and only what is reached from them, and every added
    element has all its successors in the result. -/
def AddSpec (L res r : List α) : Prop :=
  (∀ x ∈ res, x ∈ r) ∧ (∀ l ∈ L, l ∈ r) ∧
    (∀ x ∈ r, x ∈ res ∨ ∃ l ∈ L, Follows next l x) ∧
    (∀ x ∈ r, x ∉ res → ∀ y ∈ next x, y ∈ r)

theorem fold_spec {U : List α} {k : Nat}
    (hk : ∀ res b, b ∈ U → missing U res < k → AddSpec next [b] res (addB next k res b)) :
    ∀ (L res : List α), (∀ l ∈ L, l ∈ U) → missing U res < k →
      AddSpec next L res (L.foldl (addB next k) res) := by
  intro L
  induction L with
  | nil =>
    intro res _ _
    exact ⟨fun x h => h, by simp, fun x h => Or.inl h, fun x h hn => absurd h hn⟩
  | cons l L ih =>
    intro res hL hm
    obtain ⟨a1, a2, a3, a4⟩ := hk res l (hL l (by simp)) hm
    obtain ⟨b1, b2, b3, b4⟩ := ih (addB next k res l) (fun x hx => hL x (by simp [hx]))
      (Nat.lt_of_le_of_lt (missing_mono U a1) hm)
    simp only [List.foldl_cons]
    refine ⟨fun x h => b1 x (a1 x h), ?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact b1 _ (a2 _ (by simp))
      · exact b2 x hx
    · intro x hx
      rcases b3 x hx with h | ⟨l', hl', hf⟩
      · rcases a3 x h with h | ⟨l', hl', hf⟩
        · exact Or.inl h
        · exact Or.inr ⟨l', by simp at hl'; simp [hl'], hf⟩
      · exact Or.inr ⟨l', by simp [hl'], hf⟩
    · intro x hx hn y hy
      by_cases h : x ∈ addB next k res l
      · exact b1 y (a4 x h hn y hy)
      · exact b4 x hx h y hy

/-- **Add with enough fuel** (sec-eachcollectionbindings step 2). When `U` contains `b` and is
    closed under `next`, a fuel above the number of elements of `U` that are not yet in the list
    suffices: the result satisfies `AddSpec`. -/
theorem addB_spec {U : List α} (hU : ∀ x ∈ U, ∀ y ∈ next x, y ∈ U) :
    ∀ (k : Nat) (res : List α) (b : α), b ∈ U → missing U res < k →
      AddSpec next [b] res (addB next k res b) := by
  intro k
  induction k with
  | zero => intro res b _ h; omega
  | succ k ih =>
    intro res b hb hm
    unfold addB
    by_cases hr : b ∈ res
    · simp only [hr, ↓reduceIte]
      exact ⟨fun x h => h, by simp [hr], fun x h => Or.inl h, fun x h hn => absurd h hn⟩
    · simp only [hr, ↓reduceIte]
      have hlt := missing_lt U hb hr
      obtain ⟨b1, b2, b3, b4⟩ := fold_spec next ih (next b) (res ++ [b]) (hU b hb) (by omega)
      refine ⟨fun x h => b1 x (by simp [h]), ?_, ?_, ?_⟩
      · intro l hl; simp at hl; subst hl; exact b1 _ (by simp)
      · intro x hx
        rcases b3 x hx with h | ⟨l, hl, hf⟩
        · rcases List.mem_append.mp h with h | h
          · exact Or.inl h
          · simp at h; subst h; exact Or.inr ⟨x, by simp, .refl x⟩
        · exact Or.inr ⟨b, by simp, hf.head next hl⟩
      · intro x hx hn y hy
        by_cases h : x ∈ res ++ [b]
        · have : x = b := by
            rcases List.mem_append.mp h with h | h
            · exact absurd h hn
            · simpa using h
          subst this
          exact b2 y hy
        · exact b4 x hx h y hy

/-- A sequence of calls of Add from the empty list computes exactly what is reached from `L`. -/
theorem mem_addAll_iff {U : List α} (hU : ∀ x ∈ U, ∀ y ∈ next x, y ∈ U) (L : List α)
    (hL : ∀ l ∈ L, l ∈ U) (k : Nat) (hk : U.length < k) (b : α) :
    b ∈ L.foldl (addB next k) [] ↔ ∃ l ∈ L, Follows next l b := by
  have hm : missing U [] < k := by
    have : missing U ([] : List α) ≤ U.length := List.length_filter_le _ _
    omega
  obtain ⟨_, h2, h3, h4⟩ := fold_spec next (fun res b hb h => addB_spec next hU k res b hb h) L []
    hL hm
  constructor
  · intro h
    rcases h3 b h with h | h
    · simp at h
    · exact h
  · rintro ⟨l, hl, hf⟩
    induction hf with
    | refl => exact h2 l hl
    | tail _ hc ih => exact h4 _ ih (by simp) _ hc

end

theorem mem_dedup : ∀ (l : List String) (a : String), a ∈ dedup l ↔ a ∈ l := by
  intro l
  induction l with
  | nil => intro a; simp [dedup]
  | cons b t ih =>
    intro a
    by_cases h : a = b <;> simp [dedup, ih, h]

/-- An implicitly declared binding is assigned by a statement and not declared
    (sec-legacy-reactive-implicit). -/
theorem implicit_spec (c : Comp) (n : String) (h : c.implicit n = true) :
    n ∈ c.lhs ∧ c.declared n = false := by
  simp only [Comp.implicit, implicitDeclarations, List.contains_iff_mem, mem_dedup,
    List.mem_filter, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  exact ⟨h.1, h.2.2⟩

/-- **EachCollectionBindings is the transitive closure** (sec-eachcollectionbindings,
    legacy.state.each-item-transitive). A binding is an element of EachCollectionBindings of a
    block exactly when it is reached from a binding that the collection expression references
    (other than a function declaration) by zero or more steps, each from an implicitly declared
    binding to a dependency of the last statement that assigns it. -/
theorem mem_eachCollectionBindings_iff (c : Comp) (f : SFrame) (outer : List SFrame) (b : Bind) :
    b ∈ c.eachCollectionBindings f outer ↔
      ∃ a ∈ c.direct f outer, Follows c.follow a b := by
  unfold Comp.eachCollectionBindings
  apply mem_addAll_iff c.follow
    (U := c.direct f outer ++ c.lhs.flatMap fun x => (c.lastDeps x).map Bind.inst)
  · intro x _ y hy
    cases x with
    | ctx => simp [Comp.follow] at hy
    | inst n =>
      simp only [Comp.follow] at hy
      split at hy
      · rename_i h
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨n, (implicit_spec c n h).1, hy⟩)
      · simp at hy
  · intro l hl; exact List.mem_append_left _ hl
  · unfold Comp.fuel; omega

/-- **A declared binding is not followed** (legacy.state.each-item-transitive: a binding declared
    with `let` and assigned by a reactive statement MUST NOT be followed). Everything reached from
    a binding that the instance script declares is that binding. -/
theorem follows_declared (c : Comp) (x : String) (hd : c.declared x = true) (b : Bind)
    (h : Follows c.follow (.inst x) b) : b = .inst x := by
  induction h with
  | refl => rfl
  | tail _ hc ih =>
    subst ih
    simp only [Comp.follow] at hc
    split at hc
    · rename_i hi
      rw [(implicit_spec c x hi).2] at hd; exact absurd hd (by decide)
    · simp at hc

/-- The elements of step 3 of LegacyEachItemAssign (sec-legacyeachitemassign): those of
    EachCollectionBindings of the block or of a block that encloses it. -/
theorem mem_itemBindings_iff (c : Comp) (b : Bind) : ∀ (sc : List SFrame),
    b ∈ c.itemBindings sc ↔ ∃ f outer, (f :: outer) <:+ sc ∧ b ∈ c.eachCollectionBindings f outer
  | [] => by simp [Comp.itemBindings]
  | g :: sc => by
    simp only [Comp.itemBindings, List.mem_append, mem_itemBindings_iff c b sc]
    constructor
    · rintro (h | ⟨f, outer, hs, h⟩)
      · exact ⟨g, sc, List.suffix_refl _, h⟩
      · exact ⟨f, outer, hs.trans (List.suffix_cons _ _), h⟩
    · rintro ⟨f, outer, hs, h⟩
      rcases List.suffix_cons_iff.mp hs with h' | h'
      · simp only [List.cons.injEq] at h'
        obtain ⟨rfl, rfl⟩ := h'
        exact Or.inl h
      · exact Or.inr ⟨f, outer, h', h⟩

end SvelteLegacy.Pkg91AnnexBLegacy05
