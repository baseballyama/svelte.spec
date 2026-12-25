/-
  Annex D.3 (SvelteStatic), package 15-components-02: the early errors of component elements
  (sec-component-elements-early-errors), stated for `check`, the function that the subcommand
  `check` of `svelte-model` runs.

  * component.directive.invalid: `component_directive_invalid`, `component_items_allowed`
  * component.on.modifiers: `component_on_modifiers`
  * component.attr.sequence-expression: `component_sequence_runes`, `component_unquoted_runes`,
    `component_sequence_rejected`, `component_unquoted_rejected`, `attribute_legacy`,
    `sequence_iff_legacy`
  * component.attr.sequence-expression.attach: `component_attach_sequence`,
    `component_attach_rejected`, `element_attach_allowed`

  The complete statement is `mem_check_iff`: which items of which elements of the template get one
  of the four codes, in both directions, for every component, all options and all answers of the
  oracles. `InTemplate` does not mention the walk of the model (Pkg15Components02Walk.lean).
-/
import SvelteStatic.Pkg15Components02Walk
import SvelteStatic.Pkg15Components02Clean

namespace SvelteStatic.Pkg15Components02

open SvelteCore

/-! ## The notions of the requirements -/

/-- A component element, `svelte:component` or `svelte:self` (sec-component-elements,
    sec-special-elements-legacy): the elements to which component.directive.invalid,
    component.on.modifiers and component.attr.sequence-expression.attach apply
    (legacy.svelte-component.early.directive, attach.component.sequence). -/
def ComponentLike (e : Element) : Prop :=
  e.form = .component ∨ e.form = .special .component ∨ e.form = .special .self

/-- A regular element or `svelte:element` (sec-attributes-early-errors). -/
def RegularLike (e : Element) : Prop := e.form = .regular ∨ e.form = .special .element

/-- "a directive other than a `bind:`, `on:` or `let:` directive" (component.directive.invalid).
    `otherDirective_iff` proves that these are the seven kinds that the requirement lists. -/
def OtherDirective (k : DirectiveKind) : Prop := k ≠ .bind ∧ k ≠ .on ∧ k ≠ .let_

/-- "a modifier other than `once`, or more than one modifier" (component.on.modifiers). -/
def BadModifiers (ms : List String) : Prop := (∃ m ∈ ms, m ≠ "once") ∨ ms.length > 1

/-- The expression is a sequence expression that is not parenthesized: its shape is `sequence`; a
    parenthesized expression has the shape `paren` (sec-external-syntax,
    component.attr.sequence-expression). -/
def Unparenthesized (syn : JsSyntax) (e : Js) : Prop := ∃ ops, syn.shape e = .sequence ops

/-- The value of the attribute is one expression, quoted or not, that is an unparenthesized
    sequence expression (component.attr.sequence-expression, attr.sequence-expression). -/
def SequenceValue (syn : JsSyntax) (v : AttrValue) : Prop :=
  ∃ ex, v.singleExpression? = some ex ∧ Unparenthesized syn ex

/-- The value is unquoted and consists of more than one chunk
    (component.attr.sequence-expression, attr.unquoted-sequence). -/
def UnquotedChunks (v : AttrValue) : Prop := ∃ cs, v = .chunks .unquoted cs ∧ cs.length > 1

/-- `a` is (at the span of) the `this` attribute of `svelte:element` or `svelte:component`: the
    first attribute named `this`, which is the tag or component expression and not one of the
    attributes that have the rules for values (sec-svelte-element-static-semantics,
    sec-legacy-svelte-component). A second attribute named `this`, and an attribute named `this` of
    a component element or `svelte:self`, are attributes like any other. -/
def IsThis (e : Element) (a : Attribute) : Prop :=
  (e.form = .special .element ∨ e.form = .special .component) ∧
    ∃ l r t, e.attributes = l ++ .attribute t :: r ∧ t.name = "this" ∧
      (∀ a', .attribute a' ∈ l → a'.name ≠ "this") ∧ t.span = a.span

/-- component.directive.invalid: the directives other than `bind:`, `on:` and `let:` are `class:`,
    `style:`, `use:`, `transition:`, `in:`, `out:` and `animate:`. -/
theorem otherDirective_iff (k : DirectiveKind) :
    OtherDirective k ↔ k = .class_ ∨ k = .style ∨ k = .use ∨ k = .transition ∨ k = .in_ ∨
      k = .out ∨ k = .animate := by
  cases k <;> simp [OtherDirective]

/-- component.attr.sequence-expression ("quoted or not"): the values that `SequenceValue` covers
    are exactly `{e}` (also the shorthand) and a quoted or unquoted value whose only chunk is
    `{e}`, with `e` an unparenthesized sequence expression. -/
theorem sequenceValue_iff (syn : JsSyntax) (v : AttrValue) :
    SequenceValue syn v ↔ ∃ ex, Unparenthesized syn ex ∧
      ((∃ sh sp, v = .expression ex sh sp) ∨ ∃ q sp, v = .chunks q [.expression ex sp]) := by
  constructor
  · rintro ⟨ex, h, hs⟩
    refine ⟨ex, hs, ?_⟩
    unfold AttrValue.singleExpression? at h
    split at h
    · cases h; exact .inl ⟨_, _, rfl⟩
    · cases h; exact .inr ⟨_, _, rfl⟩
    · cases h
  · rintro ⟨ex, hs, ⟨sh, sp, rfl⟩ | ⟨q, sp, rfl⟩⟩ <;> exact ⟨ex, rfl, hs⟩

/-! ## The rules of one element -/

/-- The diagnostics with a watched code that the rules give for one element, by the item of its
    start tag that causes them (sec-component-elements-early-errors, attr.sequence-expression,
    attr.unquoted-sequence). -/
inductive Reported (syn : JsSyntax) (runes : Bool) (e : Element) : Diagnostic → Prop where
  /-- component.directive.invalid -/
  | directive {d : Directive} : ComponentLike e → .directive d ∈ e.attributes →
      OtherDirective d.kind → Reported syn runes e (diag .component_invalid_directive d.span)
  /-- component.on.modifiers -/
  | modifiers {d : Directive} : ComponentLike e → .directive d ∈ e.attributes →
      d.kind = .on → BadModifiers d.modifiers →
      Reported syn runes e (diag .event_handler_invalid_component_modifier d.span)
  /-- component.attr.sequence-expression, attr.unquoted-sequence -/
  | unquoted {a : Attribute} : runes = true → RegularLike e ∨ ComponentLike e →
      .attribute a ∈ e.attributes → ¬ IsThis e a → UnquotedChunks a.value →
      Reported syn runes e (diag .attribute_unquoted_sequence a.span)
  /-- component.attr.sequence-expression, attr.sequence-expression -/
  | sequence {a : Attribute} : runes = true → RegularLike e ∨ ComponentLike e →
      .attribute a ∈ e.attributes → ¬ IsThis e a → SequenceValue syn a.value →
      Reported syn runes e (diag .attribute_invalid_sequence_expression a.span)
  /-- component.attr.sequence-expression.attach -/
  | attach {ex : Js} {sp : Span} : ComponentLike e → .attach ex sp ∈ e.attributes →
      Unparenthesized syn ex →
      Reported syn runes e (diag .attribute_invalid_sequence_expression sp)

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

theorem isComponentLike_iff (e : Element) : Ctx.isComponentLike e = true ↔ ComponentLike e := by
  simp only [Ctx.isComponentLike, ComponentLike, Bool.or_eq_true, form_beq, or_assoc]

theorem isRegularLike_iff (e : Element) : Ctx.isRegularLike e = true ↔ RegularLike e := by
  simp only [Ctx.isRegularLike, RegularLike, Bool.or_eq_true, form_beq]

/-- The first attribute that satisfies a test, on the list of the items of a start tag. -/
theorem find_attribute (p : Attribute → Bool) (t : Attribute) : ∀ l : List AttrItem,
    ((l.filterMap (fun | .attribute a => some a | _ => none)).find? p = some t ↔
      ∃ l1 r, l = l1 ++ .attribute t :: r ∧ p t = true ∧ ∀ a', .attribute a' ∈ l1 → p a' = false) := by
  intro l
  rw [List.find?_eq_some_iff_append]
  constructor
  · rintro ⟨hp, as, bs, h, hn⟩
    obtain ⟨l1, l2, rfl, h1, h2⟩ := List.filterMap_eq_append_iff.mp h
    obtain ⟨m1, i, m2, rfl, hm, hi, h3⟩ := List.filterMap_eq_cons_iff.mp h2
    split at hi
    · cases hi
      refine ⟨l1 ++ m1, m2, by simp, hp, fun a' ha' => ?_⟩
      rcases List.mem_append.mp ha' with ha' | ha'
      · have : a' ∈ as := h1 ▸ List.mem_filterMap.mpr ⟨_, ha', rfl⟩
        simpa using hn a' this
      · have := hm _ ha'; cases this
    · cases hi
  · rintro ⟨l1, r, rfl, hp, hn⟩
    refine ⟨hp, _, _, by rw [List.filterMap_append, List.filterMap_cons], fun a' ha' => ?_⟩
    obtain ⟨i, hi, h⟩ := List.mem_filterMap.mp ha'
    split at h
    · cases h; simpa using hn _ hi
    · cases h

theorem isThis_iff (e : Element) (a : Attribute) :
    (Ctx.thisAttribute? e).any (fun t => decide (t.span = a.span)) = false ↔ ¬ IsThis e a := by
  rw [← Bool.not_eq_true]
  refine not_congr ?_
  unfold Ctx.thisAttribute? IsThis
  simp only [Option.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨t, ht, hs⟩
    split at ht
    · rename_i hf
      simp only [Bool.or_eq_true, form_beq] at hf
      obtain ⟨l, r, h, hn, hl⟩ := (find_attribute _ t _).mp ht
      exact ⟨hf, l, r, t, h, by simpa using hn, fun a' ha' => by simpa using hl a' ha', hs⟩
    · cases ht
  · rintro ⟨hf, l, r, t, h, hn, hl, hs⟩
    refine ⟨t, ?_, hs⟩
    rw [ite_eq_left (by simpa only [Bool.or_eq_true, form_beq] using hf)]
    exact (find_attribute _ t _).mpr ⟨l, r, h, by simpa using hn, fun a' ha' => by simpa using hl a' ha'⟩

/-- Every attribute of a component element or `svelte:self`, also one named `this`, has the rules
    for values (component.attr.sequence-expression). -/
theorem not_isThis {e : Element} (h : e.form = .component ∨ e.form = .special .self)
    (a : Attribute) : ¬ IsThis e a := by
  rintro ⟨h' | h', -⟩ <;> rcases h with h | h <;> rw [h] at h' <;> cases h'

/-- `¬ IsThis` for an attribute that is not named `this`, if the items of the element have
    different spans (sec-legacy-svelte-component: "its other attributes"). -/
theorem not_isThis_of_name {e : Element} {a : Attribute}
    (hn : a.name ≠ "this") (hd : ∀ a', .attribute a' ∈ e.attributes → a'.span = a.span → a' = a) :
    ¬ IsThis e a := by
  rintro ⟨-, l, r, t, h, ht, -, hs⟩
  exact hn (hd t (by simp [h]) hs ▸ ht)

theorem badModifiers_iff (ms : List String) :
    BadModifiers ms ↔ (ms.isEmpty || ms == ["once"]) = false := by
  unfold BadModifiers
  match ms with
  | [] => simp
  | [m] => simp
  | m :: m' :: ms => simp

theorem mem_ite {p : Prop} [Decidable p] {d a : Diagnostic} :
    d ∈ (if p then [a] else []) ↔ p ∧ d = a := by
  split <;> simp_all

theorem mem_attrs {e : Element} {a : Attribute} :
    a ∈ e.attributes.filterMap (fun | .attribute a => some a | _ => none) ↔
      AttrItem.attribute a ∈ e.attributes := by
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨i, hi, h⟩
    split at h
    · cases h; exact hi
    · cases h
  · intro h; exact ⟨_, h, rfl⟩

theorem mem_dirs {e : Element} {d : Directive} :
    d ∈ e.attributes.filterMap (fun | .directive d => some d | _ => none) ↔
      AttrItem.directive d ∈ e.attributes := by
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨i, hi, h⟩
    split at h
    · cases h; exact hi
    · cases h
  · intro h; exact ⟨_, h, rfl⟩

/-- **The rules of one element, both directions**: a diagnostic with one of the four codes is among
    those of `Ctx.elementDiags` exactly when `Reported` gives it. -/
theorem mem_elementDiags_iff (x : Ctx) (v : FragVisit) (ign : List String) (e : Element)
    (d : Diagnostic) (hw : watched d.code = true) :
    d ∈ x.elementDiags v ign e ↔ Reported x.syn x.runes e d := by
  have no : ∀ {l : List Diagnostic}, Clean l → d ∈ l → False := fun h hd => by
    have := h d hd; rw [hw] at this; cases this
  have hdir := clean_directiveDiags e
  have hleg := clean_legacyElementDiags x v ign e
  unfold Ctx.elementDiags
  dsimp only
  constructor
  · intro hd
    rcases List.mem_append.mp hd with hd | hd
    rotate_left
    · exact (no hleg hd).elim
    rcases List.mem_append.mp hd with hd | hd
    rotate_left
    · exact (no hdir hd).elim
    rcases List.mem_append.mp hd with hd | hd
    rotate_left
    · exact (no (by clean) hd).elim
    rcases List.mem_append.mp hd with hd | hd
    rotate_left
    · exact (no (by clean) hd).elim
    rcases List.mem_append.mp hd with hd | hd
    rotate_left
    · exact (no (by clean) hd).elim
    rcases List.mem_append.mp hd with hd | hd
    rotate_left
    · -- attach tags
      split at hd
      · rename_i hc
        obtain ⟨i, hi, h⟩ := List.mem_filterMap.mp hd
        split at h
        · rename_i ex asp
          split at h
          · rename_i ops hs
            cases h
            exact .attach ((isComponentLike_iff e).mp hc) hi ⟨ops, hs⟩
          · cases h
        · cases h
      · cases hd
    rcases List.mem_append.mp hd with hd | hd
    rotate_left
    · -- attributes
      obtain ⟨a, ha, h⟩ := List.mem_flatMap.mp hd
      replace ha := mem_attrs.mp ha
      rcases List.mem_append.mp h with h | h
      rotate_left
      · exact (no (by clean) h).elim
      rcases List.mem_append.mp h with h | h
      rotate_left
      · exact (no (by clean) h).elim
      rcases List.mem_append.mp h with h | h
      rotate_left
      · exact (no (by clean) h).elim
      rcases List.mem_append.mp h with h | h
      · obtain ⟨hc, rfl⟩ := mem_ite.mp h
        rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', isThis_iff,
          Bool.or_eq_true, isRegularLike_iff, isComponentLike_iff] at hc
        obtain ⟨⟨⟨hr, hu⟩, ht⟩, hf⟩ := hc
        refine .unquoted hr hf ha ht ?_
        split at hu
        · rename_i cs hv; exact ⟨cs, hv, by simpa using hu⟩
        · cases hu
      · obtain ⟨hc, rfl⟩ := mem_ite.mp h
        rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', isThis_iff,
          Bool.or_eq_true, isRegularLike_iff, isComponentLike_iff] at hc
        obtain ⟨⟨⟨hr, hu⟩, ht⟩, hf⟩ := hc
        refine .sequence hr hf ha ht ?_
        split at hu
        · rename_i ex hv
          split at hu
          · rename_i ops hs; exact ⟨ex, hv, ops, hs⟩
          · cases hu
        · cases hu
    rcases List.mem_append.mp hd with hd | hd
    rotate_left
    · exact (no (by clean) hd).elim
    rcases List.mem_append.mp hd with hd | hd
    rotate_left
    · exact (no (by clean) hd).elim
    rcases List.mem_append.mp hd with hd | hd
    · exact (no (by clean) hd).elim
    · -- directives
      split at hd
      · rename_i hc
        rw [isComponentLike_iff] at hc
        obtain ⟨dr, hdr, h⟩ := List.mem_filterMap.mp hd
        replace hdr := mem_dirs.mp hdr
        cases hk : dr.kind <;> simp only [hk] at h
        case on =>
          split at h
          · cases h
          · rename_i hm
            cases h
            exact .modifiers hc hdr hk ((badModifiers_iff _).mpr (by simpa using hm))
        all_goals first
          | (cases h; done)
          | (cases h; exact .directive hc hdr (by rw [hk]; simp [OtherDirective]))
      · cases hd
  · intro h
    cases h with
    | @directive dr hc hdr hk =>
      iterate 9 refine List.mem_append_left _ ?_
      refine List.mem_append_right _ ?_
      rw [ite_eq_left ((isComponentLike_iff e).mpr hc)]
      refine List.mem_filterMap.mpr ⟨dr, mem_dirs.mpr hdr, ?_⟩
      rw [otherDirective_iff] at hk
      rcases hk with h | h | h | h | h | h | h <;> simp only [h]
    | @modifiers dr hc hdr hk hm =>
      iterate 9 refine List.mem_append_left _ ?_
      refine List.mem_append_right _ ?_
      rw [ite_eq_left ((isComponentLike_iff e).mpr hc)]
      refine List.mem_filterMap.mpr ⟨dr, mem_dirs.mpr hdr, ?_⟩
      simp only [hk]
      rw [ite_eq_right (by rw [(badModifiers_iff _).mp hm]; simp)]
    | @unquoted a hr hf ha ht hu =>
      iterate 6 refine List.mem_append_left _ ?_
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨a, mem_attrs.mpr ha, ?_⟩)
      iterate 4 refine List.mem_append_left _ ?_
      obtain ⟨cs, hv, hl⟩ := hu
      rw [ite_eq_left (by
        simp only [hr, hv, (isThis_iff e a).mpr ht, Bool.not_false, Bool.and_true, Bool.true_and,
          Bool.and_eq_true, Bool.or_eq_true, isRegularLike_iff, isComponentLike_iff,
          decide_eq_true_eq]
        exact ⟨hl, hf⟩)]
      exact List.mem_singleton.mpr rfl
    | @sequence a hr hf ha ht hs =>
      iterate 6 refine List.mem_append_left _ ?_
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨a, mem_attrs.mpr ha, ?_⟩)
      iterate 3 refine List.mem_append_left _ ?_
      refine List.mem_append_right _ ?_
      obtain ⟨ex, hv, ops, hs⟩ := hs
      rw [ite_eq_left (by
        simp only [hr, hv, hs, (isThis_iff e a).mpr ht, Bool.not_false, Bool.true_and, Bool.or_eq_true, isRegularLike_iff,
          isComponentLike_iff]
        exact hf)]
      exact List.mem_singleton.mpr rfl
    | @attach ex sp hc ha hs =>
      iterate 5 refine List.mem_append_left _ ?_
      refine List.mem_append_right _ ?_
      obtain ⟨ops, hs⟩ := hs
      rw [ite_eq_left ((isComponentLike_iff e).mpr hc)]
      exact List.mem_filterMap.mpr ⟨_, ha, by simp only [hs]⟩

/-! ## From the rules of one element to `check` -/

/-- The groups of rules (`Ctx.base`) give a watched code exactly for the elements of the visited
    fragments, by `Reported` (sec-diagnostic-codes). -/
theorem mem_base_iff (x : Ctx) (d : Diagnostic) (hw : watched d.code = true) :
    d ∈ x.base ↔ ∃ v ∈ x.visits, ∃ e, Node.element e ∈ v.nodes ∧ Reported x.syn x.runes e d := by
  have no : ∀ {l : List Diagnostic}, Clean l → d ∈ l → False := fun h hd => by
    have := h d hd; rw [hw] at this; cases this
  have h1 : d ∈ x.base ↔ d ∈ x.visits.flatMap x.fragmentDiags := by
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
      · exact h
      · exact (no (clean_checkComponentWide x) h).elim
      · exact (no (clean_checkScriptWarnings x) h).elim
      · exact (no (clean_checkNonReactive x) h).elim
      · exact (no (clean_checkLegacy x) h).elim
      · exact (no (clean_checkAttributeDuplicates x) h).elim
      · exact (no (clean_checkOptionsElement x) h).elim
    · intro h; simp only [h, true_or, or_true]
  rw [h1]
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

/-- The diagnostics for the name of a class expression that are a watched code come from the
    groups of rules, at the span of the name (scope.dollar.class-expression). -/
theorem mem_checkClassNames_iff (x : Ctx) (d : Diagnostic) (hw : watched d.code = true) :
    d ∈ x.checkClassNames ↔ ∃ r ∈ x.classRefs, d ∈ (x.withRef r).base ∧ d.span = r.ref.span := by
  have hs := severity_of_watched hw
  unfold Ctx.checkClassNames
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨r, hr, h⟩
    refine ⟨r, hr, ?_⟩
    unfold Ctx.classNameDiags at h
    dsimp only at h
    split at h
    · simp only [List.mem_singleton] at h
      subst h; cases hw
    · simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1, h.2.2⟩
  · rintro ⟨r, hr, h, hsp⟩
    refine ⟨r, hr, ?_⟩
    unfold Ctx.classNameDiags
    have hm : d ∈ ((x.withRef r).base).filter
        (fun d => d.severity == .error && decide (d.span = r.ref.span)) := by
      simp [h, hs, hsp]
    dsimp only
    rw [ite_eq_right (by intro he; rw [List.isEmpty_iff.mp he] at hm; cases hm)]
    exact hm

/-- **The four codes of component elements, both directions and for the whole of `check`**
    (sec-component-elements-early-errors): `check` reports one of them exactly when an element
    that occurs in the template has an item that `Reported` lists. (The second case is the
    context of a class expression whose name starts with `$`, whose errors are those of the
    rules with the name as an additional reference, scope.dollar.class-expression; it needs such
    a name at the span of the item, which `NoClassNameAt` excludes.) -/
theorem mem_check_iff (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (d : Diagnostic) (hw : watched d.code = true) :
    d ∈ check syn st o c ↔
      (∃ e, InTemplate c e ∧ Reported syn (determineMode syn st o c == .runes) e d) ∨
      ∃ r ∈ classRefOccs syn st c, r.ref.span = d.span ∧
        ∃ e, InTemplate c e ∧ Reported syn ((mkCtx syn st o c).withRef r).runes e d := by
  have hs := severity_of_watched hw
  have key : ∀ runes, (∃ v ∈ fragVisits st c, ∃ e, Node.element e ∈ v.nodes ∧
      Reported syn runes e d) ↔ ∃ e, InTemplate c e ∧ Reported syn runes e d := by
    intro runes
    constructor
    · rintro ⟨v, hv, e, he, h⟩
      exact ⟨e, (mem_fragVisits_iff st c e).mp ⟨v, hv, he⟩, h⟩
    · rintro ⟨e, he, h⟩
      obtain ⟨v, hv, he⟩ := (mem_fragVisits_iff st c e).mpr he
      exact ⟨v, hv, e, he, h⟩
  have h1 : d ∈ check syn st o c ↔
      d ∈ (mkCtx syn st o c).base ∨ d ∈ (mkCtx syn st o c).checkClassNames := by
    simp [check, suppressed_error _ d hs]
  rw [h1, mem_base_iff _ d hw, mem_checkClassNames_iff _ d hw]
  refine or_congr (key _) ?_
  constructor
  · rintro ⟨r, hr, h, hsp⟩
    exact ⟨r, hr, hsp.symm, (key _).mp ((mem_base_iff _ d hw).mp h)⟩
  · rintro ⟨r, hr, hsp, h⟩
    exact ⟨r, hr, (mem_base_iff _ d hw).mpr ((key _).mpr h), hsp.symm⟩

/-- For a code that does not depend on the mode, `check` reports it exactly for the items that
    `Reported` lists. -/
theorem mem_check_iff_of_mode (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (d : Diagnostic) (hw : watched d.code = true)
    (hm : ∀ r r' e, Reported syn r e d → Reported syn r' e d) :
    d ∈ check syn st o c ↔ ∃ e, InTemplate c e ∧ Reported syn true e d := by
  rw [mem_check_iff syn st o c d hw]
  constructor
  · rintro (⟨e, he, h⟩ | ⟨_, _, _, e, he, h⟩) <;> exact ⟨e, he, hm _ _ e h⟩
  · rintro ⟨e, he, h⟩; exact .inl ⟨e, he, hm _ _ e h⟩

/-! ## component.directive.invalid -/

/-- **component.directive.invalid**, for every component, all options (so both modes) and all
    answers of the oracles: `check` reports `component_invalid_directive` at a span exactly when
    a component element (or `svelte:component` or `svelte:self`,
    legacy.svelte-component.early.directive) that occurs anywhere in the template has, at that
    span, a directive other than a `bind:`, `on:` or `let:` directive. `otherDirective_iff` lists
    these directives. -/
theorem component_directive_invalid (syn : JsSyntax) (st : JsStatic) (o : CheckOptions)
    (c : Component) (sp : Span) :
    diag .component_invalid_directive sp ∈ check syn st o c ↔
      ∃ e, InTemplate c e ∧ ComponentLike e ∧
        ∃ d, .directive d ∈ e.attributes ∧ OtherDirective d.kind ∧ d.span = sp := by
  have hm : ∀ r r' e, Reported syn r e (diag .component_invalid_directive sp) →
      Reported syn r' e (diag .component_invalid_directive sp) := by
    intro r r' e h
    generalize hd : diag Code.component_invalid_directive sp = d at h
    cases h <;> cases hd
    rename_i h1 h2 h3
    exact .directive h1 h2 h3
  rw [mem_check_iff_of_mode syn st o c _ rfl hm]
  constructor
  · rintro ⟨e, he, h⟩
    refine ⟨e, he, ?_⟩
    generalize hd : diag Code.component_invalid_directive sp = d at h
    cases h <;> cases hd
    rename_i h1 h2 h3
    exact ⟨h1, _, h2, h3, rfl⟩
  · rintro ⟨e, he, hc, d, hd, hk, rfl⟩
    exact ⟨e, he, .directive hc hd hk⟩

/-- **component.directive.invalid, last sentence**: if the start tags of the component elements of
    the template consist of attributes, spread attributes, attach tags and `bind:`, `on:` and
    `let:` directives, `check` never reports `component_invalid_directive`. -/
theorem component_items_allowed (syn : JsSyntax) (st : JsStatic) (o : CheckOptions)
    (c : Component)
    (h : ∀ e, InTemplate c e → ComponentLike e → ∀ i ∈ e.attributes,
      (∃ a, i = .attribute a) ∨ (∃ ex sp, i = .spread ex sp) ∨ (∃ ex sp, i = .attach ex sp) ∨
      ∃ d, i = .directive d ∧ (d.kind = .bind ∨ d.kind = .on ∨ d.kind = .let_)) :
    ∀ d ∈ check syn st o c, d.code ≠ .component_invalid_directive := by
  rintro ⟨code, sp⟩ hd rfl
  obtain ⟨e, he, hc, d, hd, hk, -⟩ := (component_directive_invalid syn st o c sp).mp hd
  rcases h e he hc _ hd with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨d', h, hk'⟩ <;> cases h
  obtain ⟨h1, h2, h3⟩ := hk
  rcases hk' with h | h | h
  · exact h1 h
  · exact h2 h
  · exact h3 h

/-! ## component.on.modifiers -/

/-- **component.on.modifiers**, for every component, all options (so both modes) and all answers
    of the oracles: `check` reports `event_handler_invalid_component_modifier` at a span exactly
    when a component element (or `svelte:component` or `svelte:self`,
    legacy.on.early.component-modifier) that occurs anywhere in the template has, at that span, an
    `on:` directive with a modifier other than `once`, or with more than one modifier. -/
theorem component_on_modifiers (syn : JsSyntax) (st : JsStatic) (o : CheckOptions)
    (c : Component) (sp : Span) :
    diag .event_handler_invalid_component_modifier sp ∈ check syn st o c ↔
      ∃ e, InTemplate c e ∧ ComponentLike e ∧
        ∃ d, .directive d ∈ e.attributes ∧ d.kind = .on ∧
          ((∃ m ∈ d.modifiers, m ≠ "once") ∨ d.modifiers.length > 1) ∧ d.span = sp := by
  have hm : ∀ r r' e, Reported syn r e (diag .event_handler_invalid_component_modifier sp) →
      Reported syn r' e (diag .event_handler_invalid_component_modifier sp) := by
    intro r r' e h
    generalize hd : diag Code.event_handler_invalid_component_modifier sp = d at h
    cases h <;> cases hd
    rename_i h1 h2 h3 h4
    exact .modifiers h1 h2 h3 h4
  rw [mem_check_iff_of_mode syn st o c _ rfl hm]
  constructor
  · rintro ⟨e, he, h⟩
    refine ⟨e, he, ?_⟩
    generalize hd : diag Code.event_handler_invalid_component_modifier sp = d at h
    cases h <;> cases hd
    rename_i h1 h2 h3 h4
    exact ⟨h1, _, h2, h3, h4, rfl⟩
  · rintro ⟨e, he, hc, d, hd, hk, hb, rfl⟩
    exact ⟨e, he, .modifiers hc hd hk hb⟩

/-! ## component.attr.sequence-expression and component.attr.sequence-expression.attach -/

/-- The span of an item of a start tag (sec-attributes-syntax). -/
def itemSpan : AttrItem → Span
  | .attribute a => a.span
  | .spread _ sp => sp
  | .directive d => d.span
  | .attach _ sp => sp

/-- Two items of start tags of the template at the same span are the same item of the same
    element, as in every abstract syntax that comes from a source text (sec-attributes-syntax:
    each item is a match of `StartTagItem` at its own position). `check` reports a code at a
    span, so a statement about one item needs this. -/
def DistinctItems (c : Component) : Prop :=
  ∀ e e', InTemplate c e → InTemplate c e' → ∀ i ∈ e.attributes, ∀ i' ∈ e'.attributes,
    itemSpan i = itemSpan i' → e = e' ∧ i = i'

/-- No class expression of the component has its name (starting with `$`) at the span `sp`
    (scope.dollar.class-expression). In a source text this holds for the span of every attribute:
    a class name is a proper part of an attribute, of a script or of a tag. Without it, the rules
    for the name of a class expression, which look at the errors of a runes mode context at the
    span of the name, would have to be excluded in the statements for legacy mode. -/
def NoClassNameAt (syn : JsSyntax) (st : JsStatic) (c : Component) (sp : Span) : Prop :=
  ∀ r ∈ classRefOccs syn st c, r.ref.span ≠ sp

/-- **component.attr.sequence-expression and .attach, runes mode, by span**: `check` reports
    `attribute_invalid_sequence_expression` at a span exactly when there is, at that span, an
    attribute of a component element (or of a regular element or `svelte:element`,
    attr.sequence-expression), other than the `this`
    attribute of `svelte:element` or `svelte:component`, whose value is an unparenthesized sequence
    expression, quoted or not, or an attach tag of a component element with such an expression. -/
theorem sequence_iff_runes (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (hr : determineMode syn st o c = .runes) (sp : Span) :
    diag .attribute_invalid_sequence_expression sp ∈ check syn st o c ↔
      ∃ e, InTemplate c e ∧
        ((RegularLike e ∨ ComponentLike e) ∧
          (∃ a, .attribute a ∈ e.attributes ∧ SequenceValue syn a.value ∧ a.span = sp ∧
            ¬ IsThis e a) ∨
        ComponentLike e ∧ ∃ ex, .attach ex sp ∈ e.attributes ∧ Unparenthesized syn ex) := by
  have inv : ∀ r e, Reported syn r e (diag .attribute_invalid_sequence_expression sp) →
      ((RegularLike e ∨ ComponentLike e) ∧
          (∃ a, .attribute a ∈ e.attributes ∧ SequenceValue syn a.value ∧ a.span = sp ∧
            ¬ IsThis e a) ∨
        ComponentLike e ∧ ∃ ex, .attach ex sp ∈ e.attributes ∧ Unparenthesized syn ex) := by
    intro r e h
    generalize hd : diag Code.attribute_invalid_sequence_expression sp = d at h
    cases h with
    | sequence _ hf ha ht hs => cases hd; exact .inl ⟨hf, _, ha, hs, rfl, ht⟩
    | attach hc ha hs => cases hd; exact .inr ⟨hc, _, ha, hs⟩
    | _ => cases hd
  rw [mem_check_iff syn st o c _ rfl, hr]
  constructor
  · rintro (⟨e, he, h⟩ | ⟨_, _, _, e, he, h⟩) <;> exact ⟨e, he, inv _ e h⟩
  · rintro ⟨e, he, ⟨hf, a, ha, hs, rfl, ht⟩ | ⟨hc, ex, ha, hs⟩⟩
    · exact .inl ⟨e, he, .sequence rfl hf ha ht hs⟩
    · exact .inl ⟨e, he, .attach hc ha hs⟩

/-- **component.attr.sequence-expression, runes mode**: for an attribute of a component element,
    `svelte:self` or `svelte:component` (other than the `this` attribute of `svelte:component`,
    sec-legacy-svelte-component), at any depth of the template, `check` reports
    `attribute_invalid_sequence_expression` exactly when the value, quoted or not, is a sequence
    expression that is not parenthesized (`sequenceValue_iff`). `not_isThis`: on a component
    element and `svelte:self` this is every attribute. -/
theorem component_sequence_runes (syn : JsSyntax) (st : JsStatic) (o : CheckOptions)
    (c : Component) (hr : determineMode syn st o c = .runes) (hd : DistinctItems c)
    (e : Element) (he : InTemplate c e) (hc : ComponentLike e) (a : Attribute)
    (ha : .attribute a ∈ e.attributes) :
    diag .attribute_invalid_sequence_expression a.span ∈ check syn st o c ↔
      SequenceValue syn a.value ∧ ¬ IsThis e a := by
  rw [sequence_iff_runes syn st o c hr]
  constructor
  · rintro ⟨e', he', ⟨_, a', ha', hs, hsp, ht⟩ | ⟨_, ex, ha', _⟩⟩
    · obtain ⟨rfl, h⟩ := hd e' e he' he _ ha' _ ha hsp
      cases h; exact ⟨hs, ht⟩
    · obtain ⟨-, h⟩ := hd e' e he' he _ ha' _ ha rfl
      cases h
  · rintro ⟨hs, ht⟩
    exact ⟨e, he, .inl ⟨.inr hc, a, ha, hs, rfl, ht⟩⟩

/-- **component.attr.sequence-expression, runes mode, the error half without hypotheses on
    spans**. -/
theorem component_sequence_rejected (syn : JsSyntax) (st : JsStatic) (o : CheckOptions)
    (c : Component) (hr : determineMode syn st o c = .runes)
    (e : Element) (he : InTemplate c e) (hc : e.form = .component ∨ e.form = .special .self)
    (a : Attribute) (ha : .attribute a ∈ e.attributes) (hs : SequenceValue syn a.value) :
    diag .attribute_invalid_sequence_expression a.span ∈ check syn st o c :=
  (sequence_iff_runes syn st o c hr _).mpr
    ⟨e, he, .inl ⟨.inr (hc.elim .inl (.inr ∘ .inr)), a, ha, hs, rfl, not_isThis hc a⟩⟩

/-- **component.attr.sequence-expression, runes mode, by span**: `check` reports
    `attribute_unquoted_sequence` at a span exactly when there is, at that span, an attribute of a
    component element, `svelte:component` or `svelte:self` (or of a regular element or
    `svelte:element`, attr.unquoted-sequence), other than the `this` attribute of `svelte:element`
    or `svelte:component`, with an unquoted value of more than one chunk. -/
theorem unquoted_iff_runes (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (hr : determineMode syn st o c = .runes) (sp : Span) :
    diag .attribute_unquoted_sequence sp ∈ check syn st o c ↔
      ∃ e, InTemplate c e ∧ (RegularLike e ∨ ComponentLike e) ∧
        ∃ a, .attribute a ∈ e.attributes ∧ UnquotedChunks a.value ∧ a.span = sp ∧
          ¬ IsThis e a := by
  have inv : ∀ r e, Reported syn r e (diag .attribute_unquoted_sequence sp) →
      (RegularLike e ∨ ComponentLike e) ∧
        ∃ a, .attribute a ∈ e.attributes ∧ UnquotedChunks a.value ∧ a.span = sp ∧
          ¬ IsThis e a := by
    intro r e h
    generalize hd : diag Code.attribute_unquoted_sequence sp = d at h
    cases h with
    | unquoted _ hf ha ht hs => cases hd; exact ⟨hf, _, ha, hs, rfl, ht⟩
    | _ => cases hd
  rw [mem_check_iff syn st o c _ rfl, hr]
  constructor
  · rintro (⟨e, he, h⟩ | ⟨_, _, _, e, he, h⟩) <;> exact ⟨e, he, inv _ e h⟩
  · rintro ⟨e, he, hf, a, ha, hs, rfl, ht⟩
    exact .inl ⟨e, he, .unquoted rfl hf ha ht hs⟩

/-- **component.attr.sequence-expression, runes mode**: for an attribute of a component element,
    `svelte:self` or `svelte:component` (other than the `this` attribute of `svelte:component`), at
    any depth of the template, `check` reports `attribute_unquoted_sequence` exactly when the
    value is unquoted and consists of more than one chunk. -/
theorem component_unquoted_runes (syn : JsSyntax) (st : JsStatic) (o : CheckOptions)
    (c : Component) (hr : determineMode syn st o c = .runes) (hd : DistinctItems c)
    (e : Element) (he : InTemplate c e) (hc : ComponentLike e) (a : Attribute)
    (ha : .attribute a ∈ e.attributes) :
    diag .attribute_unquoted_sequence a.span ∈ check syn st o c ↔
      UnquotedChunks a.value ∧ ¬ IsThis e a := by
  rw [unquoted_iff_runes syn st o c hr]
  constructor
  · rintro ⟨e', he', _, a', ha', hs, hsp, ht⟩
    obtain ⟨rfl, h⟩ := hd e' e he' he _ ha' _ ha hsp
    cases h; exact ⟨hs, ht⟩
  · rintro ⟨hs, ht⟩
    exact ⟨e, he, .inr hc, a, ha, hs, rfl, ht⟩

/-- **component.attr.sequence-expression, runes mode, the error half without hypotheses on
    spans**. -/
theorem component_unquoted_rejected (syn : JsSyntax) (st : JsStatic) (o : CheckOptions)
    (c : Component) (hr : determineMode syn st o c = .runes)
    (e : Element) (he : InTemplate c e) (hc : e.form = .component ∨ e.form = .special .self)
    (a : Attribute) (ha : .attribute a ∈ e.attributes) (hs : UnquotedChunks a.value) :
    diag .attribute_unquoted_sequence a.span ∈ check syn st o c :=
  (unquoted_iff_runes syn st o c hr _).mpr
    ⟨e, he, .inr (hc.elim .inl (.inr ∘ .inr)), a, ha, hs, rfl, not_isThis hc a⟩

/-- **component.attr.sequence-expression, legacy mode, by span**, without `DistinctItems`:
    `attribute_unquoted_sequence` is reported nowhere, and `attribute_invalid_sequence_expression`
    exactly for the attach tags of component elements with an unparenthesized sequence expression
    (component.attr.sequence-expression.attach). The span must not be that of the `$`-prefixed
    name of a class expression. -/
theorem sequence_iff_legacy (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (hl : determineMode syn st o c = .legacy) (sp : Span) (hn : NoClassNameAt syn st c sp) :
    diag .attribute_unquoted_sequence sp ∉ check syn st o c ∧
      (diag .attribute_invalid_sequence_expression sp ∈ check syn st o c ↔
        ∃ e, InTemplate c e ∧ ComponentLike e ∧ ∃ ex, .attach ex sp ∈ e.attributes ∧
          Unparenthesized syn ex) := by
  constructor
  · rw [mem_check_iff syn st o c _ rfl, hl]
    rintro (⟨e, he, h⟩ | ⟨r, hr, hsp, _⟩)
    · generalize hdg : diag Code.attribute_unquoted_sequence sp = d at h
      cases h with
      | unquoted hr => cases hr
      | _ => cases hdg
    · exact hn r hr hsp
  · rw [mem_check_iff syn st o c _ rfl, hl]
    constructor
    · rintro (⟨e, he, h⟩ | ⟨r, hr, hsp, _⟩)
      · generalize hdg : diag Code.attribute_invalid_sequence_expression sp = d at h
        cases h with
        | sequence hr => cases hr
        | attach hc ha hs => cases hdg; exact ⟨e, he, hc, _, ha, hs⟩
        | _ => cases hdg
      · exact (hn r hr hsp).elim
    · rintro ⟨e, he, hc, ex, ha, hs⟩
      exact .inl ⟨e, he, .attach hc ha hs⟩

/-- **component.attr.sequence-expression, legacy mode**: neither
    `attribute_invalid_sequence_expression` nor `attribute_unquoted_sequence` is reported for an
    attribute, of a component element or of any other element, whatever its value is. -/
theorem attribute_legacy (syn : JsSyntax) (st : JsStatic) (o : CheckOptions)
    (c : Component) (hl : determineMode syn st o c = .legacy) (hd : DistinctItems c)
    (e : Element) (he : InTemplate c e) (a : Attribute) (ha : .attribute a ∈ e.attributes)
    (hn : NoClassNameAt syn st c a.span) :
    diag .attribute_invalid_sequence_expression a.span ∉ check syn st o c ∧
      diag .attribute_unquoted_sequence a.span ∉ check syn st o c := by
  constructor
  · rw [mem_check_iff syn st o c _ rfl, hl]
    rintro (⟨e', he', h⟩ | ⟨r, hr, hsp, _⟩)
    · generalize hdg : diag Code.attribute_invalid_sequence_expression a.span = d at h
      cases h with
      | sequence hr => cases hr
      | @attach ex sp _ ha' _ =>
        obtain ⟨-, h⟩ := hd e' e he' he _ ha' _ ha (by cases hdg; rfl)
        cases h
      | _ => cases hdg
    · exact hn r hr hsp
  · rw [mem_check_iff syn st o c _ rfl, hl]
    rintro (⟨e', he', h⟩ | ⟨r, hr, hsp, _⟩)
    · generalize hdg : diag Code.attribute_unquoted_sequence a.span = d at h
      cases h with
      | unquoted hr => cases hr
      | _ => cases hdg
    · exact hn r hr hsp

/-- **component.attr.sequence-expression.attach**, in runes mode and in legacy mode (there is no
    hypothesis on the mode): for an attach tag of a component element (or `svelte:component` or
    `svelte:self`, attach.component.sequence), at any depth of the template, `check` reports
    `attribute_invalid_sequence_expression` exactly when its expression is a sequence expression
    that is not parenthesized. -/
theorem component_attach_sequence (syn : JsSyntax) (st : JsStatic) (o : CheckOptions)
    (c : Component) (hd : DistinctItems c) (e : Element) (he : InTemplate c e)
    (hc : ComponentLike e) (ex : Js) (sp : Span) (ha : .attach ex sp ∈ e.attributes) :
    diag .attribute_invalid_sequence_expression sp ∈ check syn st o c ↔
      Unparenthesized syn ex := by
  have inv : ∀ r e', InTemplate c e' →
      Reported syn r e' (diag .attribute_invalid_sequence_expression sp) →
      Unparenthesized syn ex := by
    intro r e' he' h
    generalize hdg : diag Code.attribute_invalid_sequence_expression sp = d at h
    cases h with
    | sequence _ _ ha' _ _ =>
      obtain ⟨-, h⟩ := hd e' e he' he _ ha' _ ha (by cases hdg; rfl)
      cases h
    | attach _ ha' hs =>
      obtain ⟨-, h⟩ := hd e' e he' he _ ha' _ ha (by cases hdg; rfl)
      cases h; exact hs
    | _ => cases hdg
  rw [mem_check_iff syn st o c _ rfl]
  constructor
  · rintro (⟨e', he', h⟩ | ⟨_, _, _, e', he', h⟩) <;> exact inv _ e' he' h
  · intro hs; exact .inl ⟨e, he, .attach hc ha hs⟩

/-- **component.attr.sequence-expression.attach, the error half without hypotheses on spans**: an
    attach tag of a component element with an unparenthesized sequence expression is rejected in
    both modes. -/
theorem component_attach_rejected (syn : JsSyntax) (st : JsStatic) (o : CheckOptions)
    (c : Component) (e : Element) (he : InTemplate c e)
    (hc : ComponentLike e) (ex : Js) (sp : Span) (ha : .attach ex sp ∈ e.attributes)
    (hs : Unparenthesized syn ex) :
    diag .attribute_invalid_sequence_expression sp ∈ check syn st o c :=
  (mem_check_iff syn st o c _ rfl).mpr (.inl ⟨e, he, .attach hc ha hs⟩)

/-- **component.attr.sequence-expression.attach, the remark** (attach.element.sequence): an attach
    tag of an element that is not a component element, `svelte:component` or `svelte:self` is not
    rejected with `attribute_invalid_sequence_expression`, whatever its expression is. -/
theorem element_attach_allowed (syn : JsSyntax) (st : JsStatic) (o : CheckOptions)
    (c : Component) (hd : DistinctItems c) (e : Element) (he : InTemplate c e)
    (hc : ¬ ComponentLike e) (ex : Js) (sp : Span) (ha : .attach ex sp ∈ e.attributes) :
    diag .attribute_invalid_sequence_expression sp ∉ check syn st o c := by
  have inv : ∀ r e', InTemplate c e' →
      ¬ Reported syn r e' (diag .attribute_invalid_sequence_expression sp) := by
    intro r e' he' h
    generalize hdg : diag Code.attribute_invalid_sequence_expression sp = d at h
    cases h with
    | sequence _ _ ha' _ _ =>
      obtain ⟨-, h⟩ := hd e' e he' he _ ha' _ ha (by cases hdg; rfl)
      cases h
    | attach hc' ha' _ =>
      obtain ⟨h, -⟩ := hd e' e he' he _ ha' _ ha (by cases hdg; rfl)
      exact hc (h ▸ hc')
    | _ => cases hdg
  rw [mem_check_iff syn st o c _ rfl]
  rintro (⟨e', he', h⟩ | ⟨_, _, _, e', he', h⟩) <;> exact inv _ e' he' h

end SvelteStatic.Pkg15Components02
