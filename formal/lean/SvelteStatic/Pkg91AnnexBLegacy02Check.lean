/-
  Annex D.3 (SvelteStatic), package 91-annex-b-legacy-02: the early errors and warnings of slot
  elements, `slot` attributes, `svelte:fragment`, `svelte:component` and `svelte:self`, stated for
  `check`. The subcommand `check-slots` of `svelte-model` runs `checkSlots`
  (`Pkg91AnnexBLegacy02Slots.lean`), which is `check` with `slot_default_duplicate` and
  `slot_attribute_invalid_placement` computed again.

  * legacy.slot.early.name: `slot_name_iff`
  * legacy.slot.early.name-default: `slot_name_default_iff`
  * legacy.slot.early.attribute: `slot_item_iff`
  * legacy.slot.early.snippet-conflict: `conflict_iff`, `conflict_rejected`, `refersToSlots_iff`
  * legacy.slot.deprecated: `slot_deprecated_iff`
  * legacy.slot-attr.early.static: `slot_static_iff`
  * for legacy.slot-attr.early.placement, `check_placement_iff`: `check` applies the rule also to
    `svelte:component` and `svelte:self`; `slot_placement_iff` is about `checkSlots`
  * legacy.slot-attr.early.duplicate: `slot_duplicate_iff`
  * legacy.fragment.early.placement: `fragment_placement_iff`
  * legacy.fragment.early.attribute: `fragment_item_iff`
  * legacy.svelte-component.early.missing-this: `missing_this_iff`
  * legacy.svelte-component.early.invalid-this: `invalid_this_iff`,
    `not_oneExpression_iff`
  * the three warnings when the template has no `svelte-ignore` comment: `deprecated_each`
  * legacy.svelte-component.deprecated: `component_deprecated_iff`
  * legacy.svelte-self.early.placement: `self_placement_iff`, `self_placement_other`
  * legacy.svelte-self.deprecated: `self_deprecated_iff`

  The theorems hold for every component, all options (so both modes) and all answers of the
  oracles. An `_iff` theorem says at which spans a code is reported: exactly at the spans of the
  elements of the template that satisfy the condition of the requirement, wherever they are.
  legacy.slot-attr.slot-element, legacy.slot-attr.early.placement,
  legacy.slot-attr.early.default-duplicate and the statements about one element are in
  `Pkg91AnnexBLegacy02Slots.lean`.
-/
import SvelteStatic.Pkg91AnnexBLegacy02
import SvelteStatic.Pkg03Scoping01Scripts

namespace SvelteStatic.Pkg91AnnexBLegacy02

open SvelteCore
open SvelteStatic.Pkg15Components02 (ComponentLike form_beq mem_ite)

/-! ## The component -/

/-- The node `n` occurs in the template of `c`, at any depth (sec-fragments). -/
def InTree (c : Component) (n : Node) : Prop := ∃ up ns, FragAt c up ns ∧ n ∈ ns

/-- The component is a **custom element**: the `customElement` compile option is true, or
    `<svelte:options>` has a `customElement` attribute whose value is not the literal `null`
    (sec-custom-elements). -/
def CustomElement (syn : JsSyntax) (o : CheckOptions) (c : Component) : Prop :=
  o.customElement = true ∨ ∃ oe ∈ c.options, ∃ a, .attribute a ∈ oe.attributes ∧
    a.name = "customElement" ∧
    ∀ e sp rest, a.value.chunkList = .expression e sp :: rest → syn.bareShape e ≠ .literal .null

/-- The component contains a reference to `$$slots` that is not shadowed
    (legacy.slot.early.snippet-conflict, sec-legacy-dollar-slots); `refersToSlots_iff` says where
    such a reference can stand. -/
def RefersToSlots (syn : JsSyntax) (st : JsStatic) (c : Component) : Prop :=
  ∃ r ∈ refOccs syn st c, r.name = "$$slots" ∧ r.binding = none

/-- A `svelte-ignore` comment of the template suppresses the warning `code` for the element after the
    siblings `l` in the nodes `up`: a comment before the element or before a node around it
    (sec-svelte-ignore-scope). -/
def IgnoredAt (runes : Bool) (up : List Step) (l : List Node) (code : Code) : Prop :=
  ∃ x, (IgnoreData l x ∨ ∃ s ∈ up, IgnoreData s.before x) ∧ code.name ∈ Ctx.ignoreCodes runes x

/-- A `svelte-ignore` comment of the template or of a script suppresses the warning (sec-svelte-ignore,
    markup.ignore.script). -/
def Ignored (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component) (up : List Step)
    (l : List Node) (e : Element) (code : Code) : Prop :=
  IgnoredAt true up l code ∨ code.name ∈ (mkCtx syn st o c).scriptIgnoreCodes e.span

theorem literal_null (s : ExprShape) : (s != .literal .null) = true ↔ s ≠ .literal .null := by
  cases s with
  | literal l => cases l <;> simp <;> first | rfl | decide | (intro h; cases h)
  | _ => exact ⟨(fun _ h => by cases h), (fun _ => rfl)⟩

theorem isCustomElement_iff (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component) :
    (mkCtx syn st o c).isCustomElement = true ↔ CustomElement syn o c := by
  unfold Ctx.isCustomElement CustomElement
  simp only [mkCtx, Bool.or_eq_true, List.any_eq_true]
  refine or_congr Iff.rfl (exists_congr fun oe => and_congr_right fun _ => ?_)
  constructor
  · rintro ⟨i, hi, h⟩
    cases i with
    | «attribute» a =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      refine ⟨a, hi, h.1, ?_⟩
      intro e sp rest hc
      have h2 := h.2
      rw [hc] at h2
      exact (literal_null _).mp h2
    | _ => cases h
  · rintro ⟨a, ha, hn, h⟩
    refine ⟨_, ha, ?_⟩
    simp only [Bool.and_eq_true, beq_iff_eq]
    refine ⟨hn, ?_⟩
    cases hc : a.value.chunkList with
    | nil => rfl
    | cons ch rest =>
      cases ch with
      | text => rfl
      | expression e sp => exact (literal_null _).mpr (h e sp rest hc)

/-! ## From the rules of one element to `check` -/

theorem nodeIgnores_iff (x : Ctx) {up : List Step} {v : FragVisit} (hk : Knows up v) {l r : List Node}
    {n : Node} (hv : v.nodes = l ++ n :: r) (code : Code) :
    code.name ∈ x.nodeIgnores v l.length ↔ IgnoredAt x.runes up l code := by
  unfold Ctx.nodeIgnores IgnoredAt
  have ht : v.nodes.take l.length = l := by rw [hv]; simp
  rw [ht]
  simp only [List.mem_flatMap, List.mem_append]
  refine exists_congr fun d => and_congr_left' ?_
  rw [hk.ignores d, or_comm]
  exact or_congr (own_ignores l d) Iff.rfl

/-- The diagnostics of a rule about one element of the template: `Reported` with the place of the
    element. -/
def Found (c : Component) (runes : Bool) (custom : Prop) (d : Diagnostic) : Prop :=
  ∃ up l e, Occurs c up l e ∧
    Reported (runes = true) custom (IgnoredAt runes up l) (nodesOf up) e d

theorem Reported.congr {r c r' c' : Prop} {s s' : Code → Prop} {a : List Node} {e : Element}
    {d : Diagnostic} (hr : r ↔ r') (hc : c ↔ c') (hs : ∀ k, s k ↔ s' k) (h : Reported r c s a e d) :
    Reported r' c' s' a e d := by
  obtain rfl : r = r' := propext hr
  obtain rfl : c = c' := propext hc
  obtain rfl : s = s' := funext fun k => propext (hs k)
  exact h

/-- For an error, the condition does not depend on the mode, on whether the component is a custom
    element, or on `svelte-ignore` comments. -/
theorem Reported.error {r c : Prop} {s : Code → Prop} {a : List Node} {e : Element}
    {d : Diagnostic} (h : Reported r c s a e d) (hs : d.severity = .error) (r' c' : Prop)
    (s' : Code → Prop) : Reported r' c' s' a e d := by
  cases h with
  | name h1 h2 h3 => exact .name h1 h2 h3
  | nameDefault h1 h2 h3 => exact .nameDefault h1 h2 h3
  | item h1 h2 h3 => exact .item h1 h2 h3
  | slotStatic h1 h2 h3 h4 h5 => exact .slotStatic h1 h2 h3 h4 h5
  | slotPlacement h1 h2 h3 h4 h5 h6 => exact .slotPlacement h1 h2 h3 h4 h5 h6
  | slotDuplicate h1 h2 h3 h4 => exact .slotDuplicate h1 h2 h3 h4
  | fragmentPlacement h1 h2 => exact .fragmentPlacement h1 h2
  | fragmentItem h1 h2 h3 => exact .fragmentItem h1 h2 h3
  | missingThis h1 h2 => exact .missingThis h1 h2
  | invalidThis h1 h2 h3 => exact .invalidThis h1 h2 h3
  | selfPlacement h1 h2 => exact .selfPlacement h1 h2
  | slotDeprecated => cases hs
  | componentDeprecated => cases hs
  | selfDeprecated => cases hs

/-- The element rules of the visited fragments give a watched code exactly when `Found` does. -/
theorem mem_elements_iff (x : Ctx) (st : JsStatic) (c : Component) (hv : x.visits = fragVisits st c)
    (d : Diagnostic) (hw : watched d.code = true) :
    d ∈ x.visits.flatMap x.fragmentDiags ↔ Found c x.runes (x.isCustomElement = true) d := by
  have no : ∀ {l : List Diagnostic}, Clean l → d ∈ l → False := fun h hd => by
    have := h d hd; rw [hw] at this; cases this
  rw [hv, List.mem_flatMap]
  constructor
  · rintro ⟨v, hv, h⟩
    obtain ⟨up, hf, hk⟩ := fragVisits_place hv
    unfold Ctx.fragmentDiags at h
    dsimp only at h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨⟨n, i⟩, hn, h⟩ := List.mem_flatMap.mp h
      rw [List.mem_zipIdx_iff_getElem?] at hn
      cases n with
      | element e =>
        obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hn
        have hs : v.nodes = v.nodes.take i ++ .element e :: v.nodes.drop (i + 1) := by
          have he' : v.nodes[i] = .element e := he
          rw [← he', List.getElem_cons_drop, List.take_append_drop]
        have hl : (v.nodes.take i).length = i := by simp; omega
        refine ⟨up, v.nodes.take i, e, ⟨_, hs ▸ hf⟩, ?_⟩
        refine ((mem_elementDiags_iff x hk _ e d hw).mp h).congr Iff.rfl Iff.rfl (fun k => ?_)
        rw [← nodeIgnores_iff x hk hs k, hl]
      | _ => exact (no (by dsimp only; clean92) h).elim
    · exact (no (by clean92) h).elim
  · rintro ⟨up, l, e, ⟨r, hf⟩, h⟩
    obtain ⟨v, hv, hn, hk⟩ := place_fragVisits st hf
    refine ⟨v, hv, ?_⟩
    unfold Ctx.fragmentDiags
    refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨(.element e, l.length), ?_, ?_⟩)
    · rw [List.mem_zipIdx_iff_getElem?, hn]; simp
    · refine (mem_elementDiags_iff x hk _ e d hw).mpr (h.congr Iff.rfl Iff.rfl (fun k => ?_))
      exact (nodeIgnores_iff x hk hn k).symm

/-- The groups of rules (`Ctx.base`) give a watched code exactly for an element of the template that
    `Reported` lists, and for `slot_snippet_conflict` of `Ctx.checkLegacy`. -/
theorem mem_base_iff (x : Ctx) (d : Diagnostic) (hw : watched d.code = true) :
    d ∈ x.base ↔ d ∈ x.visits.flatMap x.fragmentDiags ∨ d ∈ x.checkLegacy := by
  have no : ∀ {l : List Diagnostic}, Clean l → d ∈ l → False := fun h hd => by
    have := h d hd; rw [hw] at this; cases this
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
    · exact (no (clean_checkComponentWide x) h).elim
    · exact (no (clean_checkScriptWarnings x) h).elim
    · exact (no (clean_checkNonReactive x) h).elim
    · exact .inr h
    · exact (no (clean_checkAttributeDuplicates x) h).elim
    · exact (no (clean_checkOptionsElement x) h).elim
  · rintro (h | h) <;> simp only [h, true_or, or_true]

/-- The spans of the render tags, in the order of the walk. -/
def renderSpans (x : Ctx) : List Span :=
  x.visits.flatMap (fun v => v.nodes.filterMap (fun | .renderTag t => some t.span | _ => none))

/-- `Ctx.checkLegacy` gives the watched code `slot_snippet_conflict` at the first render tag, under
    the condition of legacy.slot.early.snippet-conflict, and no other watched code. -/
theorem mem_checkLegacy_iff (x : Ctx) (d : Diagnostic) (hw : watched d.code = true) :
    d ∈ x.checkLegacy ↔
      ((∃ r ∈ x.refs, r.name = "$$slots" ∧ r.binding = none) ∨
        ¬ x.isCustomElement = true ∧
          ∃ v ∈ x.visits, ∃ e, .element e ∈ v.nodes ∧ Ctx.isSlotElement v.ancestors e = true) ∧
      ∃ sp ∈ (renderSpans x).take 1, d = diag .slot_snippet_conflict sp := by
  have no : ∀ {l : List Diagnostic}, Clean l → d ∈ l → False := fun h hd => by
    have := h d hd; rw [hw] at this; cases this
  have hcond : (x.refs.any (fun r => r.name == "$$slots" && r.binding.isNone) ||
      (!x.isCustomElement && x.visits.any (fun v => v.nodes.any (fun
        | .element e => Ctx.isSlotElement v.ancestors e | _ => false)))) = true ↔
      ((∃ r ∈ x.refs, r.name = "$$slots" ∧ r.binding = none) ∨
        ¬ x.isCustomElement = true ∧
          ∃ v ∈ x.visits, ∃ e, .element e ∈ v.nodes ∧ Ctx.isSlotElement v.ancestors e = true) := by
    rw [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true]
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none]
    refine or_congr Iff.rfl (and_congr_right fun _ => exists_congr fun v => and_congr_right fun _ => ?_)
    constructor
    · rintro ⟨n, hn, h⟩
      cases n with
      | element e => exact ⟨e, hn, h⟩
      | _ => cases h
    · rintro ⟨e, he, h⟩; exact ⟨_, he, h⟩
  have key : d ∈ (if !(renderSpans x).isEmpty &&
        (x.refs.any (fun r => r.name == "$$slots" && r.binding.isNone) ||
          (!x.isCustomElement && x.visits.any (fun v => v.nodes.any (fun
            | .element e => Ctx.isSlotElement v.ancestors e | _ => false)))) then
        ((renderSpans x).take 1).map (diag .slot_snippet_conflict) else []) ↔
      ((∃ r ∈ x.refs, r.name = "$$slots" ∧ r.binding = none) ∨
        ¬ x.isCustomElement = true ∧
          ∃ v ∈ x.visits, ∃ e, .element e ∈ v.nodes ∧ Ctx.isSlotElement v.ancestors e = true) ∧
      ∃ sp ∈ (renderSpans x).take 1, d = diag .slot_snippet_conflict sp := by
    constructor
    · intro h
      split at h
      · rename_i hc
        rw [Bool.and_eq_true, hcond] at hc
        obtain ⟨sp, hsp, rfl⟩ := List.mem_map.mp h
        exact ⟨hc.2, sp, hsp, rfl⟩
      · cases h
    · rintro ⟨hc, sp, hsp, rfl⟩
      rw [ite_eq_left]
      · exact List.mem_map.mpr ⟨sp, hsp, rfl⟩
      · rw [Bool.and_eq_true, hcond]
        refine ⟨?_, hc⟩
        cases h : renderSpans x with
        | nil => rw [h] at hsp; cases hsp
        | cons => rfl
  rw [← key]
  unfold Ctx.checkLegacy
  dsimp only
  constructor
  · intro h
    split at h
    · exact h
    · simp only [List.mem_append] at h
      rcases h with (((h | h) | h) | h) | h
      · exact h
      · exact (no (by clean92) h).elim
      · exact (no (by clean92) h).elim
      · exact (no (by clean92) h).elim
      · exact (no (by clean92) h).elim
  · intro h
    split
    · exact h
    · iterate 4 refine List.mem_append_left _ ?_
      exact h

theorem mem_renderSpans (x : Ctx) (st : JsStatic) (c : Component) (hv : x.visits = fragVisits st c)
    (sp : Span) : sp ∈ renderSpans x ↔ ∃ t, InTree c (.renderTag t) ∧ t.span = sp := by
  unfold renderSpans
  rw [hv]
  simp only [List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨v, hv, n, hn, h⟩
    obtain ⟨up, hf, _⟩ := fragVisits_place hv
    split at h
    · cases h; exact ⟨_, ⟨up, _, hf, hn⟩, rfl⟩
    · cases h
  · rintro ⟨t, ⟨up, ns, hf, hn⟩, rfl⟩
    obtain ⟨v, hv, rfl, _⟩ := place_fragVisits st hf
    exact ⟨v, hv, _, hn, rfl⟩

theorem slotElements_iff (x : Ctx) (st : JsStatic) (c : Component) (hv : x.visits = fragVisits st c) :
    (∃ v ∈ x.visits, ∃ e, .element e ∈ v.nodes ∧ Ctx.isSlotElement v.ancestors e = true) ↔
      ∃ up l e, Occurs c up l e ∧ SlotElement (nodesOf up) e := by
  rw [hv]
  constructor
  · rintro ⟨v, hv, e, he, h⟩
    obtain ⟨up, hf, hk⟩ := fragVisits_place hv
    obtain ⟨l, r, hs⟩ := List.append_of_mem he
    rw [hk.ancestors, slotElement_iff] at h
    exact ⟨up, l, e, ⟨r, hs ▸ hf⟩, h⟩
  · rintro ⟨up, l, e, ⟨r, hf⟩, h⟩
    obtain ⟨v, hv, hn, hk⟩ := place_fragVisits st hf
    refine ⟨v, hv, e, by rw [hn]; simp, ?_⟩
    rw [hk.ancestors]; exact slotElement_iff.mpr h

/-- A watched diagnostic for the name of a class expression is an error of the groups of rules for
    the component with one more reference. -/
theorem mem_checkClassNames (x : Ctx) (d : Diagnostic) (hw : watched d.code = true)
    (h : d ∈ x.checkClassNames) : d.severity = .error ∧
      ∃ r ∈ x.classRefs, d ∈ (x.withRef r).base ∧ d.span = r.ref.span := by
  unfold Ctx.checkClassNames at h
  obtain ⟨r, hr, h⟩ := List.mem_flatMap.mp h
  unfold Ctx.classNameDiags at h
  dsimp only at h
  split at h
  · obtain rfl := List.mem_singleton.mp h; cases hw
  · simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨by simpa using h.2.1, r, hr, h.1, h.2.2⟩

section
variable (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)

/-- **The errors of the package about one element, both directions and for the whole of `check`**:
    `check` reports one of them at a span exactly when an element of the template has the condition
    that `Reported` lists. The mode, custom elements and `svelte-ignore` comments do not matter. -/
theorem mem_check_iff (d : Diagnostic) (hw : watched d.code = true) (hs : d.severity = .error)
    (hc : d.code ≠ .slot_snippet_conflict) :
    d ∈ check syn st o c ↔ ∃ up l e, Occurs c up l e ∧
      Reported True False (fun _ => False) (nodesOf up) e d := by
  have key : ∀ x : Ctx, x.visits = fragVisits st c →
      (d ∈ x.base ↔ ∃ up l e, Occurs c up l e ∧
        Reported True False (fun _ => False) (nodesOf up) e d) := by
    intro x hv
    rw [mem_base_iff x d hw, mem_elements_iff x st c hv d hw, mem_checkLegacy_iff x d hw]
    constructor
    · rintro (⟨up, l, e, ho, h⟩ | ⟨_, sp, _, rfl⟩)
      · exact ⟨up, l, e, ho, h.error hs _ _ _⟩
      · exact absurd rfl hc
    · rintro ⟨up, l, e, ho, h⟩; exact .inl ⟨up, l, e, ho, h.error hs _ _ _⟩
  have h1 : d ∈ check syn st o c ↔
      d ∈ (mkCtx syn st o c).base ∨ d ∈ (mkCtx syn st o c).checkClassNames := by
    simp [check, suppressed_error _ d hs]
  rw [h1, ← key (mkCtx syn st o c) rfl]
  constructor
  · rintro (h | h)
    · exact h
    · obtain ⟨_, r, _, h, _⟩ := mem_checkClassNames _ d hw h
      exact (key (mkCtx syn st o c) rfl).mpr ((key ((mkCtx syn st o c).withRef r) rfl).mp h)
  · exact .inl

/-- **The warnings of the package, both directions and for the whole of `check`.** -/
theorem mem_check_warning (d : Diagnostic) (hw : watched d.code = true)
    (hs : d.severity = .warning) (hp : Ctx.parseWarning d.code = false) :
    d ∈ check syn st o c ↔
      (∃ up l e, Occurs c up l e ∧ Reported (determineMode syn st o c = .runes)
        (CustomElement syn o c) (IgnoredAt (mkCtx syn st o c).runes up l) (nodesOf up) e d) ∧
      d.code.name ∉ (mkCtx syn st o c).scriptIgnoreCodes d.span := by
  have hcl : d ∉ (mkCtx syn st o c).checkClassNames := by
    intro h; have := (mem_checkClassNames _ d hw h).1; rw [hs] at this; cases this
  have hsup : (mkCtx syn st o c).suppressed d = true ↔
      d.code.name ∈ (mkCtx syn st o c).scriptIgnoreCodes d.span := by
    simp [Ctx.suppressed, hs, hp]
  have hleg : d ∉ (mkCtx syn st o c).checkLegacy := by
    rw [mem_checkLegacy_iff _ d hw]; rintro ⟨_, _, _, rfl⟩; cases hs
  have hr : (mkCtx syn st o c).runes = true ↔ determineMode syn st o c = .runes := by
    simp [Ctx.runes, mkCtx]
  unfold check
  dsimp only
  rw [List.mem_filter, List.mem_append, Bool.not_eq_true', ← Bool.not_eq_true, hsup,
    mem_base_iff _ d hw, mem_elements_iff _ st c rfl d hw]
  simp only [hcl, hleg, or_false]
  refine and_congr_left' (exists_congr fun up => exists_congr fun l => exists_congr fun e =>
    and_congr_right fun _ => ?_)
  exact ⟨fun h => h.congr hr (isCustomElement_iff ..) (fun _ => Iff.rfl),
    fun h => h.congr hr.symm (isCustomElement_iff ..).symm (fun _ => Iff.rfl)⟩

variable (sp : Span)

/-! ## Slot elements -/

/-- **legacy.slot.early.name**: `slot_element_invalid_name` is reported exactly for the slot elements
    whose `name` attribute has no value or a value that is not text. -/
theorem slot_name_iff : diag .slot_element_invalid_name sp ∈ check syn st o c ↔
    ∃ up l e v, Occurs c up l e ∧ e.span = sp ∧ SlotElement (nodesOf up) e ∧ AttrIs e "name" v ∧
      ¬ ∃ t, IsText v t := by
  rw [mem_check_iff syn st o c _ rfl rfl (by simp [diag])]
  constructor
  · rintro ⟨up, l, e, ho, h⟩
    generalize hdg : diag _ sp = dg at h
    cases h <;> cases hdg
    rename_i v h1 h2 h3
    exact ⟨up, l, e, v, ho, rfl, h1, h2, h3⟩
  · rintro ⟨up, l, e, v, ho, rfl, h1, h2, h3⟩; exact ⟨up, l, e, ho, .name h1 h2 h3⟩

/-- **legacy.slot.early.name-default**: `slot_element_invalid_name_default` is reported exactly for the
    slot elements whose `name` attribute is the text `default`. -/
theorem slot_name_default_iff :
    diag .slot_element_invalid_name_default sp ∈ check syn st o c ↔
    ∃ up l e v, Occurs c up l e ∧ e.span = sp ∧ SlotElement (nodesOf up) e ∧ AttrIs e "name" v ∧
      IsText v "default" := by
  rw [mem_check_iff syn st o c _ rfl rfl (by simp [diag])]
  constructor
  · rintro ⟨up, l, e, ho, h⟩
    generalize hdg : diag _ sp = dg at h
    cases h <;> cases hdg
    rename_i v h1 h2 h3
    exact ⟨up, l, e, v, ho, rfl, h1, h2, h3⟩
  · rintro ⟨up, l, e, v, ho, rfl, h1, h2, h3⟩; exact ⟨up, l, e, ho, .nameDefault h1 h2 h3⟩

/-- **legacy.slot.early.attribute**: `slot_element_invalid_attribute` is reported exactly for the slot
    elements that have an item other than an attribute, a spread attribute or a `let:` directive. -/
theorem slot_item_iff : diag .slot_element_invalid_attribute sp ∈ check syn st o c ↔
    ∃ up l e i, Occurs c up l e ∧ e.span = sp ∧ SlotElement (nodesOf up) e ∧ i ∈ e.attributes ∧
      BadSlotItem i := by
  rw [mem_check_iff syn st o c _ rfl rfl (by simp [diag])]
  constructor
  · rintro ⟨up, l, e, ho, h⟩
    generalize hdg : diag _ sp = dg at h
    cases h <;> cases hdg
    rename_i i h1 h2 h3
    exact ⟨up, l, e, i, ho, rfl, h1, h2, h3⟩
  · rintro ⟨up, l, e, i, ho, rfl, h1, h2, h3⟩; exact ⟨up, l, e, ho, .item h1 h2 h3⟩

/-- The items that legacy.slot.early.attribute rejects, one by one: every directive other than
    `let:`, and the attach tags. -/
theorem badSlotItem_cases (i : AttrItem) : BadSlotItem i ↔
    (∃ d, i = .directive d ∧ (d.kind = .bind ∨ d.kind = .on ∨ d.kind = .class_ ∨ d.kind = .style ∨
      d.kind = .use ∨ d.kind = .transition ∨ d.kind = .in_ ∨ d.kind = .out ∨ d.kind = .animate)) ∨
    ∃ ex s, i = .attach ex s := by
  cases i with
  | directive d => cases hk : d.kind <;> simp [BadSlotItem, hk]
  | _ => simp [BadSlotItem]

/-- **legacy.slot.deprecated**: the warning is reported exactly in runes mode, in a component that is
    not a custom element, for each slot element, unless a `svelte-ignore` comment suppresses it. -/
theorem slot_deprecated_iff : diag .slot_element_deprecated sp ∈ check syn st o c ↔
    determineMode syn st o c = .runes ∧ ¬ CustomElement syn o c ∧
      ∃ up l e, Occurs c up l e ∧ e.span = sp ∧ SlotElement (nodesOf up) e ∧
        ¬ Ignored syn st o c up l e .slot_element_deprecated := by
  have hr : determineMode syn st o c = .runes → (mkCtx syn st o c).runes = true := by
    intro h; simp [Ctx.runes, mkCtx, h]
  rw [mem_check_warning syn st o c _ rfl rfl rfl]
  constructor
  · rintro ⟨⟨up, l, e, ho, h⟩, hi⟩
    generalize hdg : diag _ sp = dg at h
    cases h <;> cases hdg
    rename_i h1 h2 h3 h4
    rw [hr h1] at h4
    exact ⟨h1, h2, up, l, e, ho, rfl, h3, fun h => h.elim h4 hi⟩
  · rintro ⟨h1, h2, up, l, e, ho, rfl, h3, h4⟩
    exact ⟨⟨up, l, e, ho, .slotDeprecated h1 h2 h3 (by rw [hr h1]; exact fun h => h4 (.inl h))⟩,
      fun h => h4 (.inr h)⟩

/-! ## The `slot` attribute -/

/-- **legacy.slot-attr.early.static**: `slot_attribute_invalid` is reported exactly for the elements
    (other than slot elements) whose parent is a component, `svelte:component`, `svelte:self` or
    snippet block and whose `slot` attribute has no value or a value that is not text. -/
theorem slot_static_iff : diag .slot_attribute_invalid sp ∈ check syn st o c ↔
    ∃ up l e v, Occurs c up l e ∧ e.span = sp ∧ TakesSlot e ∧ ¬ SlotElement (nodesOf up) e ∧
      ParentIs (nodesOf up) (fun n => ComponentNode n ∨ SnippetNode n) ∧ AttrIs e "slot" v ∧
      ¬ ∃ t, IsText v t := by
  rw [mem_check_iff syn st o c _ rfl rfl (by simp [diag])]
  constructor
  · rintro ⟨up, l, e, ho, h⟩
    generalize hdg : diag _ sp = dg at h
    cases h <;> cases hdg
    rename_i v h1 h2 h3 h4 h5
    exact ⟨up, l, e, v, ho, rfl, h1, h2, h3, h4, h5⟩
  · rintro ⟨up, l, e, v, ho, rfl, h1, h2, h3, h4, h5⟩
    exact ⟨up, l, e, ho, .slotStatic h1 h2 h3 h4 h5⟩

/-- `slot_attribute_invalid_placement` in `check`: reported exactly for the elements with a `slot`
    attribute, other than slot elements and components, whose parent is not a snippet block and whose
    owner does not exist or is a component, `svelte:component` or `svelte:self` that is not the
    parent. `check` does not except `svelte:component` and `svelte:self` elements, although their
    `slot` attribute is a prop as for a component; `slot_placement_iff`
    (`Pkg91AnnexBLegacy02Slots.lean`) is the statement of legacy.slot-attr.early.placement. -/
theorem check_placement_iff : diag .slot_attribute_invalid_placement sp ∈ check syn st o c ↔
    ∃ up l e, Occurs c up l e ∧ e.span = sp ∧ TakesSlot e ∧ ¬ SlotElement (nodesOf up) e ∧
      e.form ≠ .component ∧ ¬ ParentIs (nodesOf up) SnippetNode ∧ HasAttr e "slot" ∧
      Misplaced (nodesOf up) := by
  rw [mem_check_iff syn st o c _ rfl rfl (by simp [diag])]
  constructor
  · rintro ⟨up, l, e, ho, h⟩
    generalize hdg : diag _ sp = dg at h
    cases h <;> cases hdg
    rename_i h1 h2 h3 h4 h5 h6
    exact ⟨up, l, e, ho, rfl, h1, h2, h3, h4, h5, h6⟩
  · rintro ⟨up, l, e, ho, rfl, h1, h2, h3, h4, h5, h6⟩
    exact ⟨up, l, e, ho, .slotPlacement h1 h2 h3 h4 h5 h6⟩

/-- The cases in which "the `slot` attribute is an ordinary attribute"
    (legacy.slot-attr.early.placement): the owner is a `svelte:element` or a custom element, or the
    owner is the parent. -/
theorem not_misplaced {around near : List Node} {o' : Element} (h : Owner around near o')
    (h' : ¬ ComponentLike o' ∨ near = []) : ¬ Misplaced around := by
  rintro (hn | ⟨near', o'', ho, h1, h2⟩)
  · exact hn ⟨_, _, h⟩
  · obtain ⟨rfl, rfl⟩ := owner_unique ho h
    exact h'.elim (fun h => h h1) h2

/-- **legacy.slot-attr.early.duplicate**: `slot_attribute_duplicate` is reported exactly when two
    direct children of the same component element have `slot` attributes with the same text (at the
    later one). `SlotText` leaves out slot elements (legacy.slot-attr.slot-element). -/
theorem slot_duplicate_iff : diag .slot_attribute_duplicate sp ∈ check syn st o c ↔
    ∃ up l e a n m n' r t sp', Occurs c up l e ∧ ComponentLike e ∧
      e.children = a ++ n :: (m ++ n' :: r) ∧ SlotText (.element e :: nodesOf up) n t sp' ∧
      SlotText (.element e :: nodesOf up) n' t sp := by
  rw [mem_check_iff syn st o c _ rfl rfl (by simp [diag])]
  constructor
  · rintro ⟨up, l, e, ho, h⟩
    generalize hdg : diag _ sp = dg at h
    cases h <;> cases hdg
    rename_i h1 h2 h3 h4
    exact ⟨up, l, e, _, _, _, _, _, _, _, ho, h1, h2, h3, h4⟩
  · rintro ⟨up, l, e, a, n, m, n', r, t, sp', ho, h1, h2, h3, h4⟩
    exact ⟨up, l, e, ho, .slotDuplicate h1 h2 h3 h4⟩

/-! ## `svelte:fragment` -/

/-- **legacy.fragment.early.placement**: `svelte_fragment_invalid_placement` is reported exactly for
    the `svelte:fragment` elements whose parent is not a component or `svelte:component`. -/
theorem fragment_placement_iff : diag .svelte_fragment_invalid_placement sp ∈ check syn st o c ↔
    ∃ up l e, Occurs c up l e ∧ e.span = sp ∧ e.form = .special .fragment ∧
      ¬ ParentIs (nodesOf up) (fun n => ∃ p, n = .element p ∧
        (p.form = .component ∨ p.form = .special .component)) := by
  rw [mem_check_iff syn st o c _ rfl rfl (by simp [diag])]
  constructor
  · rintro ⟨up, l, e, ho, h⟩
    generalize hdg : diag _ sp = dg at h
    cases h <;> cases hdg
    rename_i h1 h2
    exact ⟨up, l, e, ho, rfl, h1, h2⟩
  · rintro ⟨up, l, e, ho, rfl, h1, h2⟩; exact ⟨up, l, e, ho, .fragmentPlacement h1 h2⟩

/-- **legacy.fragment.early.attribute**: `svelte_fragment_invalid_attribute` is reported exactly for the
    `svelte:fragment` elements that have an item other than an attribute or a `let:` directive. -/
theorem fragment_item_iff : diag .svelte_fragment_invalid_attribute sp ∈ check syn st o c ↔
    ∃ up l e i, Occurs c up l e ∧ e.span = sp ∧ e.form = .special .fragment ∧ i ∈ e.attributes ∧
      BadFragmentItem i := by
  rw [mem_check_iff syn st o c _ rfl rfl (by simp [diag])]
  constructor
  · rintro ⟨up, l, e, ho, h⟩
    generalize hdg : diag _ sp = dg at h
    cases h <;> cases hdg
    rename_i i h1 h2 h3
    exact ⟨up, l, e, i, ho, rfl, h1, h2, h3⟩
  · rintro ⟨up, l, e, i, ho, rfl, h1, h2, h3⟩; exact ⟨up, l, e, ho, .fragmentItem h1 h2 h3⟩

/-- The items that legacy.fragment.early.attribute rejects: those that a slot element rejects, and
    the spread attributes. -/
theorem badFragmentItem_cases (i : AttrItem) :
    BadFragmentItem i ↔ BadSlotItem i ∨ ∃ ex s, i = .spread ex s := by
  cases i <;> simp [BadFragmentItem, BadSlotItem]

/-! ## `svelte:component` and `svelte:self` -/

/-- **legacy.svelte-component.early.missing-this**: `svelte_component_missing_this` is reported exactly
    for the `svelte:component` elements without an attribute named `this`. -/
theorem missing_this_iff : diag .svelte_component_missing_this sp ∈ check syn st o c ↔
    ∃ up l e, Occurs c up l e ∧ e.span = sp ∧ e.form = .special .component ∧ ¬ HasAttr e "this" := by
  rw [mem_check_iff syn st o c _ rfl rfl (by simp [diag])]
  constructor
  · rintro ⟨up, l, e, ho, h⟩
    generalize hdg : diag _ sp = dg at h
    cases h <;> cases hdg
    rename_i h1 h2
    exact ⟨up, l, e, ho, rfl, h1, h2⟩
  · rintro ⟨up, l, e, ho, rfl, h1, h2⟩; exact ⟨up, l, e, ho, .missingThis h1 h2⟩

/-- **legacy.svelte-component.early.invalid-this**: `svelte_component_invalid_this` is reported exactly
    for the `svelte:component` elements whose `this` attribute has no value or a value that is not
    a single expression. -/
theorem invalid_this_iff : diag .svelte_component_invalid_this sp ∈ check syn st o c ↔
    ∃ up l e v, Occurs c up l e ∧ e.span = sp ∧ e.form = .special .component ∧ AttrIs e "this" v ∧
      ¬ OneExpression v := by
  rw [mem_check_iff syn st o c _ rfl rfl (by simp [diag])]
  constructor
  · rintro ⟨up, l, e, ho, h⟩
    generalize hdg : diag _ sp = dg at h
    cases h <;> cases hdg
    rename_i v h1 h2 h3
    exact ⟨up, l, e, v, ho, rfl, h1, h2, h3⟩
  · rintro ⟨up, l, e, v, ho, rfl, h1, h2, h3⟩; exact ⟨up, l, e, ho, .invalidThis h1 h2 h3⟩

/-- The values that legacy.svelte-component.early.invalid-this rejects, one by one: no value, a
    value with a text chunk, and a value with no chunk or several chunks; a quoted single expression
    is not one of them. -/
theorem not_oneExpression_iff (v : AttrValue) : ¬ OneExpression v ↔
    v = .boolean ∨ ∃ q cs, v = .chunks q cs ∧ (cs.length ≠ 1 ∨ ∃ r d s, .text r d s ∈ cs) := by
  cases v with
  | boolean => simp [OneExpression]
  | expression => simp [OneExpression]
  | chunks q cs =>
    have hr : (AttrValue.chunks q cs = .boolean ∨ ∃ q' cs', AttrValue.chunks q cs = .chunks q' cs' ∧
        (cs'.length ≠ 1 ∨ ∃ r d s, .text r d s ∈ cs')) ↔
        (cs.length ≠ 1 ∨ ∃ r d s, .text r d s ∈ cs) := by
      constructor
      · rintro (h | ⟨_, _, h, h'⟩)
        · cases h
        · cases h; exact h'
      · exact fun h => .inr ⟨q, cs, rfl, h⟩
    rw [hr]
    match cs with
    | [] => simp [OneExpression]
    | [.text r d s] => simp [OneExpression]
    | [.expression e s] => simp [OneExpression]
    | _ :: _ :: _ => simp [OneExpression]

/-- **legacy.svelte-self.early.placement**: `svelte_self_invalid_placement` is reported exactly for the
    `svelte:self` elements that have no ancestor that is an if block, an each block, a snippet block
    or a component element. -/
theorem self_placement_iff : diag .svelte_self_invalid_placement sp ∈ check syn st o c ↔
    ∃ up l e, Occurs c up l e ∧ e.span = sp ∧ e.form = .special .self ∧
      ∀ n ∈ nodesOf up, ¬ SelfOk n := by
  rw [mem_check_iff syn st o c _ rfl rfl (by simp [diag])]
  constructor
  · rintro ⟨up, l, e, ho, h⟩
    generalize hdg : diag _ sp = dg at h
    cases h <;> cases hdg
    rename_i h1 h2
    exact ⟨up, l, e, ho, rfl, h1, h2⟩
  · rintro ⟨up, l, e, ho, rfl, h1, h2⟩; exact ⟨up, l, e, ho, .selfPlacement h1 h2⟩

/-- "A key block, an await block, `svelte:boundary` or a regular element alone does not make the
    placement valid" (legacy.svelte-self.early.placement). -/
theorem self_placement_other (n : Node) (h : (∃ b, n = .keyBlock b) ∨ (∃ b, n = .awaitBlock b) ∨
    ∃ e, n = .element e ∧ (e.form = .special .boundary ∨ e.form = .regular)) : ¬ SelfOk n := by
  rcases h with ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨e, rfl, h⟩
  · rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h, _⟩) <;> cases h
  · rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h, _⟩) <;> cases h
  · rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h', h''⟩)
    · cases h
    · cases h
    · cases h
    cases h'
    rcases h with h | h <;> rcases h'' with h'' | h'' | h'' <;> rw [h] at h'' <;> cases h''

/-- **legacy.svelte-component.deprecated**: the warning is reported exactly in runes mode for each
    `svelte:component` element, unless a `svelte-ignore` comment suppresses it. -/
theorem component_deprecated_iff : diag .svelte_component_deprecated sp ∈ check syn st o c ↔
    determineMode syn st o c = .runes ∧
      ∃ up l e, Occurs c up l e ∧ e.span = sp ∧ e.form = .special .component ∧
        ¬ Ignored syn st o c up l e .svelte_component_deprecated := by
  have hr : determineMode syn st o c = .runes → (mkCtx syn st o c).runes = true := by
    intro h; simp [Ctx.runes, mkCtx, h]
  rw [mem_check_warning syn st o c _ rfl rfl rfl]
  constructor
  · rintro ⟨⟨up, l, e, ho, h⟩, hi⟩
    generalize hdg : diag _ sp = dg at h
    cases h <;> cases hdg
    rename_i h1 h2 h3
    rw [hr h1] at h3
    exact ⟨h1, up, l, e, ho, rfl, h2, fun h => h.elim h3 hi⟩
  · rintro ⟨h1, up, l, e, ho, rfl, h2, h3⟩
    exact ⟨⟨up, l, e, ho, .componentDeprecated h1 h2 (by rw [hr h1]; exact fun h => h3 (.inl h))⟩,
      fun h => h3 (.inr h)⟩

/-- **legacy.svelte-self.deprecated**: the warning is reported exactly in runes mode for each
    `svelte:self` element, unless a `svelte-ignore` comment suppresses it. -/
theorem self_deprecated_iff : diag .svelte_self_deprecated sp ∈ check syn st o c ↔
    determineMode syn st o c = .runes ∧
      ∃ up l e, Occurs c up l e ∧ e.span = sp ∧ e.form = .special .self ∧
        ¬ Ignored syn st o c up l e .svelte_self_deprecated := by
  have hr : determineMode syn st o c = .runes → (mkCtx syn st o c).runes = true := by
    intro h; simp [Ctx.runes, mkCtx, h]
  rw [mem_check_warning syn st o c _ rfl rfl rfl]
  constructor
  · rintro ⟨⟨up, l, e, ho, h⟩, hi⟩
    generalize hdg : diag _ sp = dg at h
    cases h <;> cases hdg
    rename_i h1 h2 h3
    rw [hr h1] at h3
    exact ⟨h1, up, l, e, ho, rfl, h2, fun h => h.elim h3 hi⟩
  · rintro ⟨h1, up, l, e, ho, rfl, h2, h3⟩
    exact ⟨⟨up, l, e, ho, .selfDeprecated h1 h2 (by rw [hr h1]; exact fun h => h3 (.inl h))⟩,
      fun h => h3 (.inr h)⟩

/-! ## The warnings without `svelte-ignore` comments -/

/-- The siblings before a node around a fragment of the template are nodes of the template. -/
theorem step_inTree {up : List Step} {ns : List Node} (h : FragAt c up ns) :
    ∀ s ∈ up, ∀ n ∈ s.before, InTree c n := by
  induction h with
  | root => simp
  | @nested up l r ms n hf _ ih =>
    intro s hs m hm
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ⟨up, _, hf, List.mem_append_left _ hm⟩
    · exact ih s hs m hm

/-- What can suppress a warning: a `svelte-ignore` comment of the template, or a comment of a script
    that contains the element (which no element of a source text is in). -/
theorem ignored_cause {up : List Step} {l : List Node} {e : Element} {code : Code}
    (ho : Occurs c up l e) (h : Ignored syn st o c up l e code) :
    (∃ cm, InTree c (.comment cm) ∧ isIgnoreComment cm.data = true) ∨ st.ignores e.span ≠ [] ∨
      ∃ s ∈ c.scripts, s.content.span.contains e.span = true := by
  obtain ⟨r, hf⟩ := ho
  have hd : ∀ {k : List Node} {x : String}, IgnoreData k x →
      ∃ cm, Node.comment cm ∈ k ∧ isIgnoreComment cm.data = true := by
    rintro k x ⟨a, cm, b, rfl, _, h, _⟩; exact ⟨cm, by simp, h⟩
  rcases h with ⟨x, h | ⟨s, hs, h⟩, _⟩ | h
  · obtain ⟨cm, h1, h2⟩ := hd h
    exact .inl ⟨cm, ⟨up, _, hf, List.mem_append_left _ h1⟩, h2⟩
  · obtain ⟨cm, h1, h2⟩ := hd h
    exact .inl ⟨cm, step_inTree c hf s hs _ h1, h2⟩
  · unfold Ctx.scriptIgnoreCodes at h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨x, hx, _⟩ := List.mem_flatMap.mp h
      exact .inr (.inl (List.ne_nil_of_mem hx))
    · obtain ⟨s, hs, _⟩ := List.mem_flatMap.mp h
      obtain ⟨h1, h2⟩ := List.mem_filter.mp hs
      exact .inr (.inr ⟨s, h1, h2⟩)

/-- **legacy.slot.deprecated, legacy.svelte-component.deprecated, legacy.svelte-self.deprecated**, "for
    each": in runes mode, when the component has no `svelte-ignore` comment, every slot element
    (unless the component is a custom element), every `svelte:component` and every `svelte:self` gets
    its warning. -/
theorem deprecated_each (hr : determineMode syn st o c = .runes)
    (hi : ∀ cm, InTree c (.comment cm) → isIgnoreComment cm.data = false)
    {up : List Step} {l : List Node} {e : Element} (ho : Occurs c up l e)
    (hj : st.ignores e.span = []) (hs : ∀ s ∈ c.scripts, s.content.span.contains e.span = false) :
    (¬ CustomElement syn o c → SlotElement (nodesOf up) e →
      diag .slot_element_deprecated e.span ∈ check syn st o c) ∧
    (e.form = .special .component →
      diag .svelte_component_deprecated e.span ∈ check syn st o c) ∧
    (e.form = .special .self → diag .svelte_self_deprecated e.span ∈ check syn st o c) := by
  have hn : ∀ code, ¬ Ignored syn st o c up l e code := by
    intro code h
    rcases ignored_cause syn st o c ho h with ⟨cm, h1, h2⟩ | h1 | ⟨s, h1, h2⟩
    · rw [hi cm h1] at h2; cases h2
    · exact h1 hj
    · rw [hs s h1] at h2; cases h2
  exact ⟨fun h1 h2 => (slot_deprecated_iff ..).mpr ⟨hr, h1, up, l, e, ho, rfl, h2, hn _⟩,
    fun h => (component_deprecated_iff ..).mpr ⟨hr, up, l, e, ho, rfl, h, hn _⟩,
    fun h => (self_deprecated_iff ..).mpr ⟨hr, up, l, e, ho, rfl, h, hn _⟩⟩

/-! ## Render tags next to slots -/

/-- The places of a reference to `$$slots` (legacy.slot.early.snippet-conflict: "contains a reference
    to `$$slots`"): a statement of the module script, a statement of the instance script, or a tag
    of the template, at any depth, with the scope in which `$$slots` is not declared. -/
theorem refersToSlots_iff : RefersToSlots syn st c ↔
    (∃ it ∈ itemsOf (moduleScript c), ∃ r ∈ syn.references (fragOccs.itemCode it),
      r.name = "$$slots" ∧ resolve (Pkg03Scoping01.moduleScope syn st c) "$$slots" = none) ∨
    (∃ it ∈ itemsOf (instanceScript c), ∃ r ∈ syn.references (fragOccs.itemCode it),
      r.name = "$$slots" ∧ resolve (instanceEnv st c) "$$slots" = none) ∨
    ∃ F env s, Pkg03Scoping01.InTemplate st c F ∧ Pkg03Scoping01.RefAt syn st F env "$$slots" s ∧
      resolve env "$$slots" = none := by
  unfold RefersToSlots
  constructor
  · rintro ⟨r, hr, hn, hb⟩
    unfold RefOcc.binding at hb
    unfold RefOcc.name at hn
    rw [hn] at hb
    cases hp : r.occ.place with
    | moduleScript =>
      obtain ⟨it, h1, h2, h3⟩ := (Pkg03Scoping01.script_references r).1.mp ⟨hr, hp⟩
      rw [h3] at hb; exact .inl ⟨it, h1, r.ref, h2, hn, hb⟩
    | instanceScript =>
      obtain ⟨it, h1, h2, h3⟩ := (Pkg03Scoping01.script_references r).2.mp ⟨hr, hp⟩
      rw [h3] at hb; exact .inr (.inl ⟨it, h1, r.ref, h2, hn, hb⟩)
    | template =>
      obtain ⟨F, h1, h2⟩ := (Pkg03Scoping01.template_references syn st c r.occ.env "$$slots"
        r.ref.span).mp ⟨r, hr, hp, rfl, hn, rfl⟩
      exact .inr (.inr ⟨F, _, _, h1, h2, hb⟩)
  · rintro (⟨it, h1, r, h2, hn, hb⟩ | ⟨it, h1, r, h2, hn, hb⟩ | ⟨F, env, s, h1, h2, hb⟩)
    · obtain ⟨h, _⟩ := (Pkg03Scoping01.script_references ⟨r, _⟩).1.mpr ⟨it, h1, h2, rfl⟩
      exact ⟨_, h, hn, by unfold RefOcc.binding; simp only; rw [hn]; exact hb⟩
    · obtain ⟨h, _⟩ := (Pkg03Scoping01.script_references ⟨r, _⟩).2.mpr ⟨it, h1, h2, rfl⟩
      exact ⟨_, h, hn, by unfold RefOcc.binding; simp only; rw [hn]; exact hb⟩
    · obtain ⟨r, h, _, rfl, hn, _⟩ :=
        (Pkg03Scoping01.template_references syn st c env "$$slots" s).mpr ⟨F, h1, h2⟩
      exact ⟨r, h, hn, by unfold RefOcc.binding; rw [hn]; exact hb⟩

/-- No render tag has the span of the name of a class expression that starts with `$` (in a source
    text a render tag is never inside such a name; scope.dollar.class-expression). -/
def ClassNamesApart : Prop :=
  ∀ r ∈ classRefOccs syn st c, ∀ t, InTree c (.renderTag t) → t.span ≠ r.ref.span

theorem conflict_base (x : Ctx) (hv : x.visits = fragVisits st c) (hr : x.refs = refOccs syn st c)
    (hcu : x.isCustomElement = true ↔ CustomElement syn o c) :
    diag .slot_snippet_conflict sp ∈ x.base ↔ sp ∈ (renderSpans x).take 1 ∧
      (RefersToSlots syn st c ∨ ¬ CustomElement syn o c ∧
        ∃ up l e, Occurs c up l e ∧ SlotElement (nodesOf up) e) := by
  rw [mem_base_iff x _ rfl, mem_elements_iff x st c hv _ rfl, mem_checkLegacy_iff x _ rfl,
    slotElements_iff x st c hv, hr, hcu]
  constructor
  · rintro (⟨up, l, e, ho, h⟩ | ⟨h, s, hs, hd⟩)
    · generalize hdg : diag _ sp = dg at h
      cases h <;> cases hdg
    · cases hd; exact ⟨hs, h⟩
  · rintro ⟨hs, h⟩; exact .inr ⟨h, sp, hs, rfl⟩

/-- **legacy.slot.early.snippet-conflict**: `slot_snippet_conflict` is reported exactly when the
    component contains a render tag and either contains a reference to `$$slots`, or is not a
    custom element and contains a slot element. Snippet blocks do not matter. -/
theorem conflict_iff (ha : ClassNamesApart syn st c) :
    (∃ sp, diag .slot_snippet_conflict sp ∈ check syn st o c) ↔
      (∃ t, InTree c (.renderTag t)) ∧
        (RefersToSlots syn st c ∨ ¬ CustomElement syn o c ∧
          ∃ up l e, Occurs c up l e ∧ SlotElement (nodesOf up) e) := by
  have hb := fun sp => conflict_base syn st o c sp (mkCtx syn st o c) rfl rfl
    (isCustomElement_iff syn st o c)
  have h1 : ∀ sp, diag .slot_snippet_conflict sp ∈ check syn st o c ↔
      diag .slot_snippet_conflict sp ∈ (mkCtx syn st o c).base := by
    intro sp
    have h2 : diag .slot_snippet_conflict sp ∉ (mkCtx syn st o c).checkClassNames := by
      intro h
      obtain ⟨_, r, hr, h, hsp⟩ := mem_checkClassNames _ _ rfl h
      rw [mem_base_iff _ _ rfl, mem_elements_iff _ st c rfl _ rfl, mem_checkLegacy_iff _ _ rfl] at h
      rcases h with ⟨up, l, e, ho, h⟩ | ⟨_, s, hs, hd⟩
      · generalize hdg : diag _ sp = dg at h
        cases h <;> cases hdg
      · cases hd
        obtain ⟨t, ht, rfl⟩ := (mem_renderSpans _ st c rfl sp).mp (List.mem_of_mem_take hs)
        exact ha r hr t ht hsp
    simp [check, suppressed_error _ (diag .slot_snippet_conflict sp) rfl, h2]
  simp only [h1, hb, exists_and_right]
  refine and_congr_left' ⟨?_, ?_⟩
  · rintro ⟨s, hs⟩
    obtain ⟨t, ht, _⟩ := (mem_renderSpans _ st c rfl s).mp (List.mem_of_mem_take hs)
    exact ⟨t, ht⟩
  · rintro ⟨t, ht⟩
    have := (mem_renderSpans (mkCtx syn st o c) st c rfl t.span).mpr ⟨t, ht, rfl⟩
    cases h : renderSpans (mkCtx syn st o c) with
    | nil => rw [h] at this; cases this
    | cons s l => exact ⟨s, by simp⟩

/-- `slot_snippet_conflict` is only reported at a render tag of the component, without a hypothesis on
    spans: "Snippet blocks without render tags do not cause the error"
    (legacy.slot.early.snippet-conflict). -/
theorem conflict_at_render (h : diag .slot_snippet_conflict sp ∈ check syn st o c) :
    ∃ t, InTree c (.renderTag t) ∧ t.span = sp := by
  have key : ∀ x : Ctx, x.visits = fragVisits st c → diag .slot_snippet_conflict sp ∈ x.base →
      ∃ t, InTree c (.renderTag t) ∧ t.span = sp := by
    intro x hv h
    rw [mem_base_iff x _ rfl, mem_elements_iff x st c hv _ rfl, mem_checkLegacy_iff x _ rfl] at h
    rcases h with ⟨up, l, e, ho, h⟩ | ⟨_, s, hs, hd⟩
    · generalize hdg : diag _ sp = dg at h
      cases h <;> cases hdg
    · cases hd; exact (mem_renderSpans x st c hv sp).mp (List.mem_of_mem_take hs)
  have h1 : diag .slot_snippet_conflict sp ∈ (mkCtx syn st o c).base ∨
      diag .slot_snippet_conflict sp ∈ (mkCtx syn st o c).checkClassNames := by
    simpa [check, suppressed_error _ (diag .slot_snippet_conflict sp) rfl] using h
  rcases h1 with h1 | h1
  · exact key _ rfl h1
  · obtain ⟨_, r, _, h1, _⟩ := mem_checkClassNames _ _ rfl h1
    exact key ((mkCtx syn st o c).withRef r) rfl h1

/-- The error half of legacy.slot.early.snippet-conflict without a hypothesis on spans. -/
theorem conflict_rejected {t : RenderTag} (ht : InTree c (.renderTag t))
    (h : RefersToSlots syn st c ∨ ¬ CustomElement syn o c ∧
      ∃ up l e, Occurs c up l e ∧ SlotElement (nodesOf up) e) :
    ∃ sp, diag .slot_snippet_conflict sp ∈ check syn st o c := by
  have := (mem_renderSpans (mkCtx syn st o c) st c rfl t.span).mpr ⟨t, ht, rfl⟩
  cases hr : renderSpans (mkCtx syn st o c) with
  | nil => rw [hr] at this; cases this
  | cons s l =>
    exact ⟨s, mem_check_of_base ((conflict_base syn st o c s (mkCtx syn st o c) rfl rfl
      (isCustomElement_iff syn st o c)).mpr ⟨by rw [hr]; simp, h⟩) rfl⟩

end

end SvelteStatic.Pkg91AnnexBLegacy02
