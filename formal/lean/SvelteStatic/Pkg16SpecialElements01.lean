/-
  Annex D.3 (SvelteStatic), package 16-special-elements-01: the placement, the uniqueness and the
  content of `svelte:window`, `svelte:document`, `svelte:body` and `svelte:head`
  (sec-special-elements-early-errors), stated for `check`, the function that the subcommand
  `check` of `svelte-model` runs. Every theorem has the element as a parameter `k`, and holds for
  every component, all options (so both modes) and all answers of the oracles.

  * svelte-window.duplicate, svelte-document.duplicate, svelte-body.duplicate,
    svelte-head.duplicate: `duplicate`, `duplicate_iff`, `duplicate_at_iff`
  * svelte-window.placement, svelte-document.placement, svelte-body.placement,
    svelte-head.placement: `placement`, `placement_iff`, `placement_at_iff`, `nested_inside`
  * svelte-window.no-content, svelte-document.no-content, svelte-body.no-content: `no_content`,
    `no_content_iff`, `no_content_at_iff`; which source texts give an empty content is in
    `Pkg16SpecialElements01Build.lean`
  * svelte-window.top-level-ok: `top_level_ok`, `top_level_element_ok`

  The positions of a template (`ElemAt`) do not mention the walk of the model
  (Pkg16SpecialElements01Pos.lean).
-/
import SvelteStatic.Pkg16SpecialElements01Pos
import SvelteStatic.Pkg16SpecialElements01Clean

namespace SvelteStatic.Pkg16SpecialElements01

open SvelteCore

/-! ## The notions of the requirements -/

/-- The **root-only special elements** (sec-special-elements-syntax) other than `svelte:options`,
    whose rules are options.element.duplicate and options.element.placement. -/
def RootOnly (k : SpecialKind) : Prop := k = .window ∨ k = .document ∨ k = .body ∨ k = .head

/-- The **childless special elements** (sec-special-elements-syntax). -/
def Childless (k : SpecialKind) : Prop := k = .window ∨ k = .document ∨ k = .body

theorem Childless.rootOnly {k : SpecialKind} (h : Childless k) : RootOnly k := by
  rcases h with h | h | h <;> simp [RootOnly, h]

/-- "a component contains more than one `svelte:window` element, wherever they are"
    (svelte-window.duplicate; the same for the other `k`): there is an element of that form at each
    of two different positions of the template. -/
def MoreThanOne (c : Component) (k : SpecialKind) : Prop :=
  ∃ p q e e', p ≠ q ∧ ElemAt c.fragment p e ∧ ElemAt c.fragment q e' ∧
    e.form = .special k ∧ e'.form = .special k

/-- "a `svelte:window` element is not at the top level of the component's template"
    (svelte-window.placement): there is one at a position below a node of the root fragment. -/
def Misplaced (c : Component) (k : SpecialKind) : Prop :=
  ∃ p e, ElemAt c.fragment p e ∧ e.form = .special k ∧ 1 < p.length

/-- "a `svelte:window` element has any content: any node" (svelte-window.no-content). -/
def HasContent (c : Component) (k : SpecialKind) : Prop :=
  ∃ p e, ElemAt c.fragment p e ∧ e.form = .special k ∧ e.children ≠ []

/-- Where a `svelte:options` element is: `inl i` for number `i` of the `<svelte:options>`
    elements at the top level (`Component.options`), `inr p` for a position of the template, which
    has the misplaced ones (sec-svelte-options-early-errors). -/
def OptionsAt (c : Component) : Nat ⊕ List Nat → Element → Prop
  | .inl i, e => c.options[i]? = some e
  | .inr p, e => ElemAt c.fragment p e ∧ e.form = .options

/-- There is more than one `svelte:options` element (options.element.duplicate). -/
def MoreThanOneOptions (c : Component) : Prop :=
  ∃ l l' e e', l ≠ l' ∧ OptionsAt c l e ∧ OptionsAt c l' e'

/-- **svelte-window.placement**, "for example inside an element, a component, a block, a snippet
    block or a `svelte:boundary`": an element of the template is not at the top level exactly when
    it is at some position of a fragment nested in an element (of any form) or a block that is a
    node of the root fragment. -/
theorem nested_inside {c : Component} {p : List Nat} {e : Element} :
    (ElemAt c.fragment p e ∧ 1 < p.length) ↔
      ∃ i n k fs q, p = i :: k :: q ∧ c.fragment[i]? = some n ∧ (subFragments n)[k]? = some fs ∧
        ElemAt fs q e ∧
        ((∃ e, n = .element e) ∨ (∃ b, n = .ifBlock b) ∨ (∃ b, n = .eachBlock b) ∨
          (∃ b, n = .awaitBlock b) ∨ (∃ b, n = .keyBlock b) ∨ ∃ b, n = .snippetBlock b) := by
  rw [← nestedAt_iff]
  constructor
  · rintro ⟨i, n, q, rfl, h1, k, fs, q, rfl, h2, h3⟩
    exact ⟨i, n, k, fs, q, rfl, h1, h2, h3, subFragments_ne_nil (List.mem_of_getElem? h2)⟩
  · rintro ⟨i, n, k, fs, q, rfl, h1, h2, h3, -⟩
    exact ⟨i, n, _, rfl, h1, k, fs, q, rfl, h2, h3⟩

/-! ## The rules of one element -/

/-- The diagnostics with a watched code that the rules give for one element; `nested` says that it
    is not a node of the root fragment. -/
inductive Reported (nested : Prop) (e : Element) : Diagnostic → Prop where
  /-- svelte-window.no-content, svelte-document.no-content, svelte-body.no-content -/
  | content {k : SpecialKind} : e.form = .special k → Childless k → e.children ≠ [] →
      Reported nested e (diag .svelte_meta_invalid_content e.span)
  /-- svelte-window.placement, svelte-document.placement, svelte-body.placement,
      svelte-head.placement -/
  | placement {k : SpecialKind} : e.form = .special k → RootOnly k → nested →
      Reported nested e (diag .svelte_meta_invalid_placement e.span)
  /-- options.element.placement -/
  | options : e.form = .options →
      Reported nested e (diag .svelte_meta_invalid_placement e.span)

theorem mem_ite {p : Prop} [Decidable p] {d a : Diagnostic} :
    d ∈ (if p then [a] else []) ↔ p ∧ d = a := by
  split <;> simp_all

theorem mem_ite' {p : Prop} [Decidable p] {d a : Diagnostic} :
    d ∈ (if p then [] else [a]) ↔ ¬ p ∧ d = a := by
  split <;> simp_all

/-- The derived equality test of fragment kinds recognizes the root fragment. -/
theorem kind_beq_root (k : FragKind) : (k == .root) = true ↔ k = .root := by
  cases k <;> constructor <;> intro h <;> first | rfl | cases h

/-- **The rules of one element, both directions**: a diagnostic with one of the three codes is
    among those of `Ctx.elementDiags` exactly when `Reported` gives it. -/
theorem mem_elementDiags_iff (x : Ctx) (v : FragVisit) (ign : List String) (e : Element)
    (d : Diagnostic) (hw : watched d.code = true) :
    d ∈ x.elementDiags v ign e ↔ Reported (v.kind ≠ .root) e d := by
  have no : ∀ {l : List Diagnostic}, Clean l → d ∈ l → False := fun h hd => by
    have := h d hd; rw [hw] at this; cases this
  have hdir := clean_directiveDiags e
  have hleg := clean_legacyElementDiags x v ign e
  unfold Ctx.elementDiags
  dsimp only
  constructor
  · intro hd
    iterate 11
      rcases List.mem_append.mp hd with hd | hd
      rotate_left
      · exact (no (by clean) hd).elim
    rcases List.mem_append.mp hd with hd | hd
    · -- the restrictions of each special element
      split at hd
      · rename_i hf
        rcases List.mem_append.mp hd with hd | hd
        · exact (no (by clean) hd).elim
        · obtain ⟨hc, rfl⟩ := mem_ite'.mp hd
          exact .content hf (.inl rfl) (by simpa using hc)
      · rename_i hf
        rcases List.mem_append.mp hd with hd | hd
        · exact (no (by clean) hd).elim
        · obtain ⟨hc, rfl⟩ := mem_ite'.mp hd
          exact .content hf (.inr (.inl rfl)) (by simpa using hc)
      · rename_i hf
        rcases List.mem_append.mp hd with hd | hd
        · exact (no (by clean) hd).elim
        · obtain ⟨hc, rfl⟩ := mem_ite'.mp hd
          exact .content hf (.inr (.inr rfl)) (by simpa using hc)
      all_goals exact (no (by clean) hd).elim
    · -- the placement
      split at hd
      case h_5 hf => simp only [List.mem_singleton] at hd; subst hd; exact .options hf
      case h_6 => cases hd
      all_goals
        rename_i hf
        obtain ⟨hc, rfl⟩ := mem_ite'.mp hd
        exact .placement hf (by simp [RootOnly]) (fun h => hc ((kind_beq_root _).mpr h))
  · intro h
    iterate 11 refine List.mem_append_left _ ?_
    cases h with
    | content hf hk hc =>
      refine List.mem_append_left _ ?_
      have hc' : ¬ (e.children.isEmpty = true) := by simpa using hc
      rcases hk with rfl | rfl | rfl <;> rw [hf] <;>
        exact List.mem_append_right _ (mem_ite'.mpr ⟨hc', rfl⟩)
    | placement hf hk hn =>
      refine List.mem_append_right _ ?_
      have hn' : ¬ ((v.kind == .root) = true) := fun h => hn ((kind_beq_root _).mp h)
      rcases hk with rfl | rfl | rfl | rfl <;> rw [hf] <;> exact mem_ite'.mpr ⟨hn', rfl⟩
    | options hf =>
      refine List.mem_append_right _ ?_
      rw [hf]; exact List.mem_singleton.mpr rfl

/-! ## The rules of the component as a whole -/

/-- The derived equality test of the element forms decides equality. -/
theorem form_beq (f g : ElementForm) : (f == g) = true ↔ f = g := by
  constructor
  · intro h
    cases f <;> cases g <;> first
      | rfl
      | (cases h; done)
      | (rename_i a b; cases a <;> cases b <;> first | rfl | (cases h; done))
  · rintro rfl
    cases f <;> first
      | rfl
      | (rename_i a; cases a <;> rfl)

/-- The occurrences of the elements of form `.special k`, in the order of the walk. -/
def ofKind (x : Ctx) (k : SpecialKind) : List Element :=
  (elemsOf x.visits).filter (·.form == .special k)

/-- The `svelte:options` elements: those at the top level, then the misplaced ones. -/
def allOptions (x : Ctx) : List Element :=
  x.c.options ++ (elemsOf x.visits).filter (·.form == .options)

/-- **The rules of the component as a whole, both directions**: a watched code is reported for the
    elements of one form other than the first of the walk, and for a top-level `<svelte:options>`
    with content (svelte-window.duplicate, options.element.duplicate, options.element.content). -/
theorem mem_componentWide_iff (x : Ctx) (d : Diagnostic) (hw : watched d.code = true) :
    d ∈ x.checkComponentWide ↔
      (∃ k, RootOnly k ∧ ∃ e ∈ (ofKind x k).drop 1, d = diag .svelte_meta_duplicate e.span) ∨
      (∃ e ∈ (allOptions x).drop 1, d = diag .svelte_meta_duplicate e.span) ∨
      ∃ e ∈ x.c.options, e.children ≠ [] ∧ d = diag .svelte_meta_invalid_content e.span := by
  have no : ∀ {l : List Diagnostic}, Clean l → d ∈ l → False := fun h hd => by
    have := h d hd; rw [hw] at this; cases this
  have dup : ∀ l : List Element, d ∈ (l.drop 1).map (fun e => diag .svelte_meta_duplicate e.span) ↔
      ∃ e ∈ l.drop 1, d = diag .svelte_meta_duplicate e.span := by
    intro l; simp only [List.mem_map, eq_comm]
  have cont : d ∈ x.c.options.filterMap (fun e => if e.children.isEmpty then none else
        some (diag .svelte_meta_invalid_content e.span)) ↔
      ∃ e ∈ x.c.options, e.children ≠ [] ∧ d = diag .svelte_meta_invalid_content e.span := by
    simp only [List.mem_filterMap, Option.ite_none_left_eq_some, Option.some.injEq,
      List.isEmpty_iff, eq_comm (a := d), ne_eq]
  have e1 : d ∈ x.checkComponentWide ↔
      ((((((d ∈ ((ofKind x .window).drop 1).map (fun e => diag .svelte_meta_duplicate e.span) ∨
        d ∈ ((ofKind x .document).drop 1).map (fun e => diag .svelte_meta_duplicate e.span)) ∨
        d ∈ ((ofKind x .body).drop 1).map (fun e => diag .svelte_meta_duplicate e.span)) ∨
        d ∈ ((ofKind x .head).drop 1).map (fun e => diag .svelte_meta_duplicate e.span)) ∨
        d ∈ ((allOptions x).drop 1).map (fun e => diag .svelte_meta_duplicate e.span)) ∨
        d ∈ x.c.options.filterMap (fun e => if e.children.isEmpty then none else
          some (diag .svelte_meta_invalid_content e.span)))) := by
    constructor
    · intro h
      unfold Ctx.checkComponentWide at h
      rcases List.mem_append.mp h with h | h
      · simp only [List.mem_append] at h; exact h
      · exact (no (by clean) h).elim
    · intro h
      unfold Ctx.checkComponentWide
      refine List.mem_append_left _ ?_
      simp only [List.mem_append]; exact h
  rw [e1, dup, dup, dup, dup, dup, cont]
  constructor
  · rintro (((((h | h) | h) | h) | h) | h)
    · exact .inl ⟨_, .inl rfl, h⟩
    · exact .inl ⟨_, .inr (.inl rfl), h⟩
    · exact .inl ⟨_, .inr (.inr (.inl rfl)), h⟩
    · exact .inl ⟨_, .inr (.inr (.inr rfl)), h⟩
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  · rintro (⟨k, rfl | rfl | rfl | rfl, h⟩ | h | h)
    · exact .inl (.inl (.inl (.inl (.inl h))))
    · exact .inl (.inl (.inl (.inl (.inr h))))
    · exact .inl (.inl (.inl (.inr h)))
    · exact .inl (.inl (.inr h))
    · exact .inl (.inr h)
    · exact .inr h

/-! ## From the rules to `check` -/

/-- The groups of rules (`Ctx.base`) give a watched code only by the rules of the elements of the
    visited fragments and those of the component as a whole (sec-diagnostic-codes). -/
theorem mem_base_iff (x : Ctx) (d : Diagnostic) (hw : watched d.code = true) :
    d ∈ x.base ↔ (∃ v ∈ x.visits, ∃ e, Node.element e ∈ v.nodes ∧
      Reported (v.kind ≠ .root) e d) ∨ d ∈ x.checkComponentWide := by
  have no : ∀ {l : List Diagnostic}, Clean l → d ∈ l → False := fun h hd => by
    have := h d hd; rw [hw] at this; cases this
  have h1 : d ∈ x.base ↔ d ∈ x.visits.flatMap x.fragmentDiags ∨ d ∈ x.checkComponentWide := by
    simp only [Ctx.base, Ctx.checkTemplate, List.mem_append]
    constructor
    · intro h
      rcases h with (((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) |
        (h | h)) | h) | h) | h) | h) | h
      · exact (no (clean_checkDuplicates x) h).elim
      · exact (no (clean_checkDollarNames x) h).elim
      · exact (no (clean_checkGlobalRefs x) h).elim
      · exact (no (clean_checkArguments x) h).elim
      · exact (no (clean_checkStores x) h).elim
      · exact (no (clean_checkDollarSnippets x) h).elim
      · exact (no (clean_checkImportsExports x) h).elim
      · exact (no (clean_checkMode x) h).elim
      · exact (no (clean_checkBinds x) h).elim
      · exact (no (clean_checkAwait x) h).elim
      · exact (no (clean_checkRunes x) h).elim
      · exact (no (clean_checkProps x) h).elim
      · exact (no (clean_checkAssignments x) h).elim
      · exact .inl h
      · exact .inr h
      · exact (no (clean_checkScriptWarnings x) h).elim
      · exact (no (clean_checkNonReactive x) h).elim
      · exact (no (clean_checkLegacy x) h).elim
      · exact (no (clean_checkAttributeDuplicates x) h).elim
      · exact (no (clean_checkOptionsElement x) h).elim
    · rintro (h | h) <;> simp only [h, true_or, or_true]
  rw [h1]
  refine or_congr ?_ Iff.rfl
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨v, hv, h⟩
    refine ⟨v, hv, ?_⟩
    unfold Ctx.fragmentDiags at h
    dsimp only at h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨⟨n, i⟩, hn, h⟩ := List.mem_flatMap.mp h
      have hn' : n ∈ v.nodes := (List.mem_zipIdx' hn).2 ▸ List.getElem_mem _
      cases n with
      | element e => exact ⟨e, hn', (mem_elementDiags_iff x v _ e d hw).mp h⟩
      | _ => exact (no (by dsimp only; clean) h).elim
    · exact (no (by clean) h).elim
  · rintro ⟨v, hv, e, he, h⟩
    refine ⟨v, hv, ?_⟩
    unfold Ctx.fragmentDiags
    refine List.mem_append_left _ (List.mem_flatMap.mpr ?_)
    obtain ⟨i, hi, hg⟩ := List.mem_iff_getElem.mp he
    refine ⟨(.element e, i), ?_, (mem_elementDiags_iff x v _ e d hw).mpr h⟩
    rw [List.mem_zipIdx_iff_getElem?]
    simp only [List.getElem?_eq_getElem hi, hg]

theorem severity_of_watched {d : Diagnostic} (hw : watched d.code = true) :
    d.severity = .error := by
  unfold Diagnostic.severity
  cases h : d.code <;> rw [h] at hw <;> first | rfl | (cases hw; done)

/-- The rules for the name of a class expression (scope.dollar.class-expression) give a watched
    code only if the groups of rules give it: the rules of root-only elements do not depend on the
    references of the component or on its mode. -/
theorem mem_checkClassNames (x : Ctx) (d : Diagnostic) (hw : watched d.code = true)
    (h : d ∈ x.checkClassNames) : d ∈ x.base := by
  unfold Ctx.checkClassNames at h
  obtain ⟨r, -, h⟩ := List.mem_flatMap.mp h
  unfold Ctx.classNameDiags at h
  dsimp only at h
  split at h
  · simp only [List.mem_singleton] at h
    subst h; cases hw
  · have h := (List.mem_filter.mp h).1
    rw [mem_base_iff _ d hw, mem_componentWide_iff _ d hw] at h
    rw [mem_base_iff _ d hw, mem_componentWide_iff _ d hw]
    exact h

/-- **The three codes, both directions and for the whole of `check`**
    (sec-special-elements-early-errors), by positions of the template: `check` reports one of them
    exactly for the content of a childless element, a root-only element below the root fragment, a
    `svelte:options` element in the template (options.element.placement), an element of a form that
    has another position, and a top-level `svelte:options` with content. -/
theorem mem_check_iff (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (d : Diagnostic) (hw : watched d.code = true) :
    d ∈ check syn st o c ↔
      (∃ p e, ElemAt c.fragment p e ∧ Reported (1 < p.length) e d) ∨
      (∃ k, RootOnly k ∧ ∃ e ∈ (ofKind (mkCtx syn st o c) k).drop 1,
        d = diag .svelte_meta_duplicate e.span) ∨
      (∃ e ∈ (allOptions (mkCtx syn st o c)).drop 1, d = diag .svelte_meta_duplicate e.span) ∨
      ∃ e ∈ c.options, e.children ≠ [] ∧ d = diag .svelte_meta_invalid_content e.span := by
  have hs := severity_of_watched hw
  have h1 : d ∈ check syn st o c ↔ d ∈ (mkCtx syn st o c).base := by
    have : d ∈ check syn st o c ↔
        d ∈ (mkCtx syn st o c).base ∨ d ∈ (mkCtx syn st o c).checkClassNames := by
      simp [check, suppressed_error _ d hs]
    rw [this]
    exact ⟨fun h => h.elim id (mem_checkClassNames _ d hw), .inl⟩
  rw [h1, mem_base_iff _ d hw, mem_componentWide_iff _ d hw]
  refine or_congr ?_ Iff.rfl
  have all : ∀ e, (∃ v ∈ fragVisits st c, .element e ∈ v.nodes) ↔ ∃ p, ElemAt c.fragment p e := by
    intro e; rw [← mem_elemsOf, (rep_fragVisits st c).mem]
  show (∃ v ∈ fragVisits st c, _) ↔ _
  constructor
  · rintro ⟨v, hv, e, he, h⟩
    cases h with
    | content hf hk hc =>
      obtain ⟨p, hp⟩ := (all e).mp ⟨v, hv, he⟩
      exact ⟨p, e, hp, .content hf hk hc⟩
    | placement hf hk hn =>
      obtain ⟨p, hp, hl⟩ := (nested_iff_visit st c e).mp ⟨v, hv, hn, he⟩
      exact ⟨p, e, hp, .placement hf hk hl⟩
    | options hf =>
      obtain ⟨p, hp⟩ := (all e).mp ⟨v, hv, he⟩
      exact ⟨p, e, hp, .options hf⟩
  · rintro ⟨p, e, hp, h⟩
    cases h with
    | content hf hk hc =>
      obtain ⟨v, hv, he⟩ := (all e).mpr ⟨p, hp⟩
      exact ⟨v, hv, e, he, .content hf hk hc⟩
    | placement hf hk hn =>
      obtain ⟨v, hv, hn, he⟩ := (nested_iff_visit st c e).mpr ⟨p, hp, hn⟩
      exact ⟨v, hv, e, he, .placement hf hk hn⟩
    | options hf =>
      obtain ⟨v, hv, he⟩ := (all e).mpr ⟨p, hp⟩
      exact ⟨v, hv, e, he, .options hf⟩

/-- `ofKind` has one entry for each position of an element of the form. -/
theorem rep_ofKind (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (k : SpecialKind) : Rep (fun p e => ElemAt c.fragment p e ∧ e.form = .special k)
      (ofKind (mkCtx syn st o c) k) :=
  ((rep_fragVisits st c).filter (·.form == .special k)).congr (fun p e => by simp only [form_beq])

/-- `allOptions` has one entry for each place of a `svelte:options` element. -/
theorem rep_allOptions (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component) :
    Rep (OptionsAt c) (allOptions (mkCtx syn st o c)) := by
  have h1 : Rep (fun (i : Nat) e => c.options[i]? = some e) c.options := by
    refine ⟨c.options.zipIdx.map (fun x => (x.2, x.1)), ?_, ?_, ?_⟩
    · rw [List.map_map]; exact List.zipIdx_map_fst 0 c.options
    · rw [List.map_map]
      show (c.options.zipIdx.map (·.2)).Nodup
      rw [List.zipIdx_map_snd]; exact List.nodup_range'
    · intro p e
      simp only [List.mem_map, Prod.mk.injEq, Prod.exists, List.mem_zipIdx_iff_getElem?]
      constructor
      · rintro ⟨a, b, h, rfl, rfl⟩; exact h
      · intro h; exact ⟨e, p, h, rfl, rfl⟩
  have h2 := ((rep_fragVisits st c).filter (·.form == .options)).map
    (Sum.inr : List Nat → Nat ⊕ List Nat) (fun _ _ h => Sum.inr.inj h)
  refine ((h1.map (Sum.inl : Nat → Nat ⊕ List Nat) (fun _ _ h => Sum.inl.inj h)).append h2
    ?_).congr ?_
  · rintro p e e' ⟨i, rfl, -⟩ ⟨q, h, -⟩; cases h
  · intro l e
    cases l with
    | inl i => simp [OptionsAt]
    | inr p => simp [OptionsAt, form_beq]

/-! ## svelte-window.duplicate, svelte-document.duplicate, svelte-body.duplicate, svelte-head.duplicate -/

/-- **svelte-window.duplicate, svelte-document.duplicate, svelte-body.duplicate and
    svelte-head.duplicate**, the error: if there is a `svelte:window` (or the other `k`) at each of
    two different positions of the template, wherever they are (also one nested in the content of
    the other), `check` reports `svelte_meta_duplicate` at one of the two. So at most one element of
    each form has no `svelte_meta_duplicate`. -/
theorem duplicate (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    {k : SpecialKind} (hk : RootOnly k) {p q : List Nat} {e e' : Element} (hne : p ≠ q)
    (hp : ElemAt c.fragment p e) (hq : ElemAt c.fragment q e') (hf : e.form = .special k)
    (hf' : e'.form = .special k) :
    diag .svelte_meta_duplicate e.span ∈ check syn st o c ∨
      diag .svelte_meta_duplicate e'.span ∈ check syn st o c := by
  refine ((rep_ofKind syn st o c k).two ⟨hp, hf⟩ ⟨hq, hf'⟩ hne).imp (fun h => ?_) (fun h => ?_) <;>
    exact (mem_check_iff syn st o c _ rfl).mpr (.inr (.inl ⟨k, hk, _, h, rfl⟩))

/-- Where `svelte_meta_duplicate` is reported: at an element of one of the four forms that also has
    another position, or at a `svelte:options` element of which there is another. -/
theorem duplicate_source (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (sp : Span) (h : diag .svelte_meta_duplicate sp ∈ check syn st o c) :
    (∃ k, RootOnly k ∧ ∃ p q e e', p ≠ q ∧ ElemAt c.fragment p e ∧ ElemAt c.fragment q e' ∧
      e.form = .special k ∧ e'.form = .special k ∧ e.span = sp) ∨
    ∃ l l' e e', l ≠ l' ∧ OptionsAt c l e ∧ OptionsAt c l' e' ∧ e.span = sp := by
  rcases (mem_check_iff syn st o c _ rfl).mp h with ⟨p, e, -, h⟩ | ⟨k, hk, e, he, h⟩ | ⟨e, he, h⟩ |
    ⟨e, -, -, h⟩
  · generalize hd : diag Code.svelte_meta_duplicate sp = d at h
    cases h <;> cases hd
  · cases h
    obtain ⟨p, q, e', hne, ⟨hp, hf⟩, hq, hf'⟩ := (rep_ofKind syn st o c k).of_drop he
    exact .inl ⟨k, hk, p, q, e, e', hne, hp, hq, hf, hf', rfl⟩
  · cases h
    obtain ⟨p, q, e', hne, hp, hq⟩ := (rep_allOptions syn st o c).of_drop he
    exact .inr ⟨p, q, e, e', hne, hp, hq, rfl⟩
  · cases h

/-- **The four `duplicate` requirements, both directions**: `check` reports
    `svelte_meta_duplicate` exactly when the component contains more than one element of one of the
    four forms, or more than one `svelte:options` (options.element.duplicate). One of each form is
    not a duplicate: the tag names are tracked separately. -/
theorem duplicate_iff (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component) :
    (∃ d ∈ check syn st o c, d.code = .svelte_meta_duplicate) ↔
      (∃ k, RootOnly k ∧ MoreThanOne c k) ∨ MoreThanOneOptions c := by
  constructor
  · rintro ⟨⟨code, sp⟩, hd, rfl⟩
    rcases duplicate_source syn st o c sp hd with ⟨k, hk, p, q, e, e', h1, h2, h3, h4, h5, -⟩ |
      ⟨l, l', e, e', h1, h2, h3, -⟩
    · exact .inl ⟨k, hk, p, q, e, e', h1, h2, h3, h4, h5⟩
    · exact .inr ⟨l, l', e, e', h1, h2, h3⟩
  · rintro (⟨k, hk, p, q, e, e', h1, h2, h3, h4, h5⟩ | ⟨l, l', e, e', h1, h2, h3⟩)
    · rcases duplicate syn st o c hk h1 h2 h3 h4 h5 with h | h <;> exact ⟨_, h, rfl⟩
    · rcases (rep_allOptions syn st o c).two h2 h3 h1 with h | h <;>
        exact ⟨_, (mem_check_iff syn st o c (diag .svelte_meta_duplicate _) rfl).mpr
          (.inr (.inr (.inl ⟨_, h, rfl⟩))), rfl⟩

/-! ## svelte-window.placement, svelte-document.placement, svelte-body.placement, svelte-head.placement -/

/-- **svelte-window.placement, svelte-document.placement, svelte-body.placement and
    svelte-head.placement**, the error: `check` reports `svelte_meta_invalid_placement` at every
    `svelte:window` (or the other `k`) that is not at the top level of the template, at any depth;
    `nested_inside` says inside which nodes it can be. -/
theorem placement (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    {k : SpecialKind} (hk : RootOnly k) {p : List Nat} {e : Element} (hp : ElemAt c.fragment p e)
    (hf : e.form = .special k) (hl : 1 < p.length) :
    diag .svelte_meta_invalid_placement e.span ∈ check syn st o c :=
  (mem_check_iff syn st o c _ rfl).mpr (.inl ⟨p, e, hp, .placement hf hk hl⟩)

/-- Where `svelte_meta_invalid_placement` is reported: at an element of one of the four forms that
    is not at the top level, or at a `svelte:options` element of the template (which has only those
    that are not at the top level, options.element.placement). -/
theorem placement_source (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (sp : Span) (h : diag .svelte_meta_invalid_placement sp ∈ check syn st o c) :
    ∃ p e, ElemAt c.fragment p e ∧ e.span = sp ∧
      ((∃ k, RootOnly k ∧ e.form = .special k ∧ 1 < p.length) ∨ e.form = .options) := by
  rcases (mem_check_iff syn st o c _ rfl).mp h with ⟨p, e, hp, h⟩ | ⟨k, hk, e, he, h⟩ | ⟨e, he, h⟩ |
    ⟨e, -, -, h⟩
  · generalize hd : diag Code.svelte_meta_invalid_placement sp = d at h
    cases h with
    | content => cases hd
    | placement hf hk hn => cases hd; exact ⟨p, e, hp, rfl, .inl ⟨_, hk, hf, hn⟩⟩
    | options hf => cases hd; exact ⟨p, e, hp, rfl, .inr hf⟩
  all_goals cases h

/-- **The four `placement` requirements, both directions**: `check` reports
    `svelte_meta_invalid_placement` exactly when an element of one of the four forms is not at the
    top level, or a `svelte:options` element is not (options.element.placement). -/
theorem placement_iff (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component) :
    (∃ d ∈ check syn st o c, d.code = .svelte_meta_invalid_placement) ↔
      (∃ k, RootOnly k ∧ Misplaced c k) ∨ ∃ p e, ElemAt c.fragment p e ∧ e.form = .options := by
  constructor
  · rintro ⟨⟨code, sp⟩, hd, rfl⟩
    obtain ⟨p, e, hp, -, ⟨k, hk, hf, hl⟩ | hf⟩ := placement_source syn st o c sp hd
    · exact .inl ⟨k, hk, p, e, hp, hf, hl⟩
    · exact .inr ⟨p, e, hp, hf⟩
  · rintro (⟨k, hk, p, e, hp, hf, hl⟩ | ⟨p, e, hp, hf⟩)
    · exact ⟨_, placement syn st o c hk hp hf hl, rfl⟩
    · exact ⟨_, (mem_check_iff syn st o c (diag .svelte_meta_invalid_placement e.span) rfl).mpr
        (.inl ⟨p, e, hp, .options hf⟩), rfl⟩

/-! ## svelte-window.no-content, svelte-document.no-content, svelte-body.no-content -/

/-- **svelte-window.no-content, svelte-document.no-content and svelte-body.no-content**, the
    error: `check` reports `svelte_meta_invalid_content` at every `svelte:window` (or the other `k`)
    whose content has a node of any kind, wherever the element is. A white space text and a comment
    are nodes of the content (`Pkg16SpecialElements01Build.lean`). -/
theorem no_content (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    {k : SpecialKind} (hk : Childless k) {p : List Nat} {e : Element} (hp : ElemAt c.fragment p e)
    (hf : e.form = .special k) {n : Node} (hn : n ∈ e.children) :
    diag .svelte_meta_invalid_content e.span ∈ check syn st o c :=
  (mem_check_iff syn st o c _ rfl).mpr
    (.inl ⟨p, e, hp, .content hf hk (List.ne_nil_of_mem hn)⟩)

/-- Where `svelte_meta_invalid_content` is reported: at a childless special element with content, or
    at a top-level `svelte:options` with content (options.element.content). -/
theorem no_content_source (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (sp : Span) (h : diag .svelte_meta_invalid_content sp ∈ check syn st o c) :
    (∃ k, Childless k ∧ ∃ p e, ElemAt c.fragment p e ∧ e.form = .special k ∧ e.children ≠ [] ∧
      e.span = sp) ∨ ∃ e ∈ c.options, e.children ≠ [] ∧ e.span = sp := by
  rcases (mem_check_iff syn st o c _ rfl).mp h with ⟨p, e, hp, h⟩ | ⟨k, hk, e, he, h⟩ | ⟨e, he, h⟩ |
    ⟨e, he, hc, h⟩
  · generalize hd : diag Code.svelte_meta_invalid_content sp = d at h
    cases h with
    | content hf hk hc => cases hd; exact .inl ⟨_, hk, p, e, hp, hf, hc, rfl⟩
    | _ => cases hd
  · cases h
  · cases h
  · cases h; exact .inr ⟨e, he, hc, rfl⟩

/-- **The three `no-content` requirements, both directions**: `check` reports
    `svelte_meta_invalid_content` exactly when a childless special element has a node in its
    content, or a top-level `svelte:options` has (options.element.content). -/
theorem no_content_iff (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component) :
    (∃ d ∈ check syn st o c, d.code = .svelte_meta_invalid_content) ↔
      (∃ k, Childless k ∧ HasContent c k) ∨ ∃ e ∈ c.options, e.children ≠ [] := by
  constructor
  · rintro ⟨⟨code, sp⟩, hd, rfl⟩
    rcases no_content_source syn st o c sp hd with ⟨k, hk, p, e, hp, hf, hc, -⟩ | ⟨e, he, hc, -⟩
    · exact .inl ⟨k, hk, p, e, hp, hf, hc⟩
    · exact .inr ⟨e, he, hc⟩
  · rintro (⟨k, hk, p, e, hp, hf, hc⟩ | ⟨e, he, hc⟩)
    · obtain ⟨n, hn⟩ := List.exists_mem_of_ne_nil _ hc
      exact ⟨_, no_content syn st o c hk hp hf hn, rfl⟩
    · exact ⟨_, (mem_check_iff syn st o c (diag .svelte_meta_invalid_content e.span) rfl).mpr
        (.inr (.inr (.inr ⟨e, he, hc, rfl⟩))), rfl⟩

/-! ## The same, for one element -/

/-- Two different elements of the component (positions of the template and top-level
    `svelte:options` elements) do not have the same span, as in every abstract syntax that comes
    from a source text. `check` reports a code at a span, so the converse for one element needs
    this; the theorems above do not. -/
def DistinctSpans (c : Component) : Prop :=
  (∀ p q e e', ElemAt c.fragment p e → ElemAt c.fragment q e' → e.span = e'.span → p = q) ∧
    ∀ p e, ElemAt c.fragment p e → ∀ e' ∈ c.options, e.span ≠ e'.span

/-- **The four `duplicate` requirements for one form**: a `svelte:window` (or the other `k`) with
    `svelte_meta_duplicate` exists exactly when there is more than one. -/
theorem duplicate_at_iff (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (hd : DistinctSpans c) {k : SpecialKind} (hk : RootOnly k) :
    (∃ p e, ElemAt c.fragment p e ∧ e.form = .special k ∧
      diag .svelte_meta_duplicate e.span ∈ check syn st o c) ↔ MoreThanOne c k := by
  constructor
  · rintro ⟨p, e, hp, hf, h⟩
    rcases duplicate_source syn st o c e.span h with ⟨k', -, p1, q1, e1, e1', hne, h1, h2, h3, h4, hs⟩ |
      ⟨l, l', e1, e1', -, h1, -, hs⟩
    · have := hd.1 _ _ _ _ h1 hp hs
      subst this
      have := h1.unique hp
      subst this
      rw [hf] at h3; cases h3
      exact ⟨p1, q1, e1, e1', hne, h1, h2, hf, h4⟩
    · cases l with
      | inl i => exact absurd hs.symm (hd.2 p e hp e1 (List.mem_of_getElem? h1))
      | inr q =>
        have := hd.1 _ _ _ _ h1.1 hp hs
        subst this
        have := h1.1.unique hp
        subst this
        have h1' := h1.2
        rw [hf] at h1'; cases h1'
  · rintro ⟨p, q, e, e', h1, h2, h3, h4, h5⟩
    rcases duplicate syn st o c hk h1 h2 h3 h4 h5 with h | h
    · exact ⟨p, e, h2, h4, h⟩
    · exact ⟨q, e', h3, h5, h⟩

/-- **The four `placement` requirements for one element**: the element has the error exactly when
    it is not at the top level. -/
theorem placement_at_iff (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (hd : DistinctSpans c) {k : SpecialKind} (hk : RootOnly k) {p : List Nat} {e : Element}
    (hp : ElemAt c.fragment p e) (hf : e.form = .special k) :
    diag .svelte_meta_invalid_placement e.span ∈ check syn st o c ↔ 1 < p.length := by
  constructor
  · intro h
    obtain ⟨q, e', hq, hs, ⟨k', -, -, hl⟩ | hf'⟩ := placement_source syn st o c e.span h
    · exact hd.1 _ _ _ _ hq hp hs ▸ hl
    · have := hd.1 _ _ _ _ hq hp hs
      subst this
      rw [hq.unique hp, hf] at hf'; cases hf'
  · intro hl; exact placement syn st o c hk hp hf hl

/-- **The three `no-content` requirements for one element**: the element has the error exactly when
    its content is not empty. -/
theorem no_content_at_iff (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (hd : DistinctSpans c) {k : SpecialKind} (hk : Childless k) {p : List Nat} {e : Element}
    (hp : ElemAt c.fragment p e) (hf : e.form = .special k) :
    diag .svelte_meta_invalid_content e.span ∈ check syn st o c ↔ e.children ≠ [] := by
  constructor
  · intro h
    rcases no_content_source syn st o c e.span h with ⟨_, _, q, e', hq, _, hc, hs⟩ | ⟨e', he, _, hs⟩
    · have := hd.1 _ _ _ _ hq hp hs
      subst this
      have := hq.unique hp
      subst this
      exact hc
    · exact absurd hs.symm (hd.2 p e hp e' he)
  · intro h
    obtain ⟨n, hn⟩ := List.exists_mem_of_ne_nil _ h
    exact no_content syn st o c hk hp hf hn

/-! ## svelte-window.top-level-ok -/

/-- **svelte-window.top-level-ok**: if every `svelte:window`, `svelte:document`, `svelte:body` and
    `svelte:head` is a node of the root fragment and there is at most one of each, and there is at
    most one `svelte:options` and none in the template, then `check` reports neither
    `svelte_meta_duplicate` nor `svelte_meta_invalid_placement`: whatever their order, whatever the
    other nodes before, between and after them, and whatever the scripts and style sheets. -/
theorem top_level_ok (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (htop : ∀ p e k, ElemAt c.fragment p e → e.form = .special k → RootOnly k → p.length = 1)
    (hone : ∀ p q e e' k, ElemAt c.fragment p e → ElemAt c.fragment q e' → RootOnly k →
      e.form = .special k → e'.form = .special k → p = q)
    (hopt : c.options.length ≤ 1) (hopt' : ∀ p e, ElemAt c.fragment p e → e.form ≠ .options) :
    ∀ d ∈ check syn st o c,
      d.code ≠ .svelte_meta_duplicate ∧ d.code ≠ .svelte_meta_invalid_placement := by
  intro d hd
  constructor
  · intro hc
    rcases (duplicate_iff syn st o c).mp ⟨d, hd, hc⟩ with
      ⟨k, hk, p, q, e, e', hne, h1, h2, h3, h4⟩ | ⟨l, l', e, e', hne, h1, h2⟩
    · exact hne (hone p q e e' k h1 h2 hk h3 h4)
    · cases l with
      | inr p => exact hopt' p e h1.1 h1.2
      | inl i =>
        cases l' with
        | inr p => exact hopt' p e' h2.1 h2.2
        | inl j =>
          have h1 := (List.getElem?_eq_some_iff.mp h1).1
          have h2 := (List.getElem?_eq_some_iff.mp h2).1
          exact hne (congrArg _ (by omega))
  · intro hc
    rcases (placement_iff syn st o c).mp ⟨d, hd, hc⟩ with ⟨k, hk, p, e, hp, hf, hl⟩ | ⟨p, e, hp, hf⟩
    · have := htop p e k hp hf hk; omega
    · exact hopt' p e hp hf

/-- **svelte-window.top-level-ok**, the element itself: a root-only element without attributes at
    the top level, without content unless it is `svelte:head`, gets no error and no warning of any
    code from the rules of elements, whatever the component around it. (The nodes in the content of
    a `svelte:head` have their own rules.) -/
theorem top_level_element_ok (x : Ctx) (v : FragVisit) (hv : v.kind = .root)
    (ign : List String) {k : SpecialKind} (hk : RootOnly k) (e : Element) (hf : e.form = .special k)
    (ha : e.attributes = []) (hc : Childless k → e.children = []) : x.elementDiags v ign e = [] := by
  obtain ⟨form, name, nsp, attrs, children, ending, sp⟩ := e
  obtain ⟨kind, nodes, env, anc, ig⟩ := v
  simp only at hf ha hc hv
  subst hf; subst ha; subst hv
  have hb : ∀ f g : ElementForm, (f == g) = decide (f = g) := by
    intro f g; rw [Bool.eq_iff_iff, form_beq, decide_eq_true_iff]
  have hr : ((FragKind.root == .root) = true) := rfl
  rcases hk with rfl | rfl | rfl | rfl
  all_goals first
    | rw [hc (.inl rfl)]
    | rw [hc (.inr (.inl rfl))]
    | rw [hc (.inr (.inr rfl))]
    | skip
  all_goals
    simp [Ctx.elementDiags, Ctx.legacyElementDiags, Ctx.directiveDiags, hb, hr, bne,
      Ctx.isSlotElement, Ctx.isComponentForm, Ctx.isTitleElement, Ctx.isComponentLike,
      Ctx.isRegularLike]

end SvelteStatic.Pkg16SpecialElements01
