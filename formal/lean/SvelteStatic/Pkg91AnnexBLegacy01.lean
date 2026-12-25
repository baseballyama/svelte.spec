/-
  Annex D.3 (SvelteStatic), package 91-annex-b-legacy-01: the diagnostics of the `on:` and `let:`
  directives (sec-on-directive-early-errors, sec-on-directive-warnings,
  sec-let-directive-early-errors), stated for `check`, the function that the subcommand `check`
  of `svelte-model` runs.

  * legacy.on.early.missing-name, legacy.let.early.missing-name: `missing_name_iff`
  * legacy.on.early.value, legacy.let.early.value: `invalid_value_iff`, `contains_text_iff`
  * legacy.on.early.modifier: `on_modifier_iff`, `on_modifier_host`
  * legacy.on.early.passive: `on_passive_iff`
  * legacy.on.early.component-modifier: `on_component_modifier_iff`
  * legacy.svelte-component.early.directive: `svelte_component_directive_iff`,
    `on_component_modifier_iff`
  * legacy.on.deprecated: `on_deprecated_iff`, `on_deprecated_each`, `on_deprecated_never`
  * legacy.let.early.placement: `let_placement_iff`, `let_placement_forms`, `let_placement_own_codes`

  The complete statement is `mem_check_iff`: which items of which elements of the template get one
  of the codes, in both directions, for every component, all options and all answers of the oracles.
  `InTemplate` (package 15-components-02) is defined on the structure of the template and does not
  mention the walk of the model.
-/
import SvelteStatic.Pkg15Components02
import SvelteStatic.Pkg91AnnexBLegacy01Clean

namespace SvelteStatic.Pkg91AnnexBLegacy01

open SvelteCore
open SvelteStatic.Pkg15Components02 (InTemplate ComponentLike RegularLike DistinctItems itemSpan
  form_beq isRegularLike_iff mem_ite mem_dirs mem_fragVisits_iff NoClassNameAt)

/-! ## The notions of the requirements -/

/-- "the directive value contains text: an unquoted text value, an empty quoted value, or a quoted
    value that contains anything besides one expression tag", or an unquoted value of two or more
    expression tags (legacy.on.early.value, legacy.let.early.value): the value has a text chunk (an
    empty quoted value is one empty text chunk, sec-attributes-syntax), or its chunks are not one
    expression tag. -/
def ContainsText (v : AttrValue) : Prop :=
  ∃ q cs, v = .chunks q cs ∧
    ((∃ raw data sp, Chunk.text raw data sp ∈ cs) ∨
      ¬ ∃ e sp, cs = [.expression e sp])

/-- "the modifier `passive` together with `preventDefault` or `nonpassive`, in any order"
    (legacy.on.early.passive). -/
def PassiveConflict (ms : List String) : Prop :=
  "passive" ∈ ms ∧ ("preventDefault" ∈ ms ∨ "nonpassive" ∈ ms)

/-- "a modifier that is not one of `preventDefault`, ..." (legacy.on.early.modifier). -/
def UnknownModifier (ms : List String) : Prop :=
  ∃ m ∈ ms, m ∉ ["preventDefault", "stopPropagation", "stopImmediatePropagation", "capture",
    "once", "passive", "nonpassive", "self", "trusted"]

/-- `svelte:window`, `svelte:document` or `svelte:body` (sec-special-elements). -/
def HostElement (e : Element) : Prop :=
  e.form = .special .window ∨ e.form = .special .document ∨ e.form = .special .body

/-- The element has a `let:` directive (sec-let-directive). -/
def HasLet (e : Element) : Prop := ∃ d, .directive d ∈ e.attributes ∧ d.kind = .let_

/-- The diagnostics with a watched code that the rules give for one element whose ignored codes are
    `ign`, by the item of its start tag that causes them. -/
inductive Reported (runes : Bool) (ign : List String) (e : Element) : Diagnostic → Prop where
  /-- legacy.on.early.missing-name, legacy.let.early.missing-name (every directive) -/
  | name {d : Directive} : .directive d ∈ e.attributes → d.name = "" →
      Reported runes ign e (diag .directive_missing_name d.span)
  /-- legacy.on.early.value, legacy.let.early.value (`invalid_iff`), and the same code for the
      other kinds of directives -/
  | value {d : Directive} : .directive d ∈ e.attributes → Ctx.invalidDirectiveValue d = true →
      Reported runes ign e (diag .directive_invalid_value d.span)
  /-- legacy.on.early.modifier -/
  | modifier {d : Directive} : RegularLike e → .directive d ∈ e.attributes → d.kind = .on →
      UnknownModifier d.modifiers →
      Reported runes ign e (diag .event_handler_invalid_modifier d.span)
  /-- legacy.on.early.passive -/
  | passive {d : Directive} : RegularLike e → .directive d ∈ e.attributes → d.kind = .on →
      PassiveConflict d.modifiers →
      Reported runes ign e (diag .event_handler_invalid_modifier_combination d.span)
  /-- legacy.let.early.placement -/
  | placement : HostElement e → HasLet e →
      Reported runes ign e (diag .let_directive_invalid_placement e.span)
  /-- legacy.on.deprecated -/
  | deprecated {d : Directive} : runes = true → RegularLike e → .directive d ∈ e.attributes →
      d.kind = .on → Code.event_directive_deprecated.name ∉ ign →
      Reported runes ign e (diag .event_directive_deprecated d.span)

/-! ## The conditions of the model are those of the requirements -/

theorem kind_beq (a b : DirectiveKind) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> simp <;> rfl

/-- For `on:` and `let:` directives (and `bind:`), `directive_invalid_value` is given exactly for a
    value that contains text (legacy.on.early.value, legacy.let.early.value). -/
theorem invalid_iff {d : Directive} (hk : d.kind = .on ∨ d.kind = .let_) :
    Ctx.invalidDirectiveValue d = true ↔ ∃ v, d.value = some v ∧ ContainsText v := by
  have key : ∀ v, (Ctx.valueHasText v ||
      (match v with | .chunks _ cs => cs.length != 1 | _ => false)) = true ↔
      ContainsText v := by
    intro v
    unfold ContainsText Ctx.valueHasText
    cases v with
    | boolean => simp
    | expression => simp
    | chunks q cs =>
      simp only [Bool.or_eq_true, List.any_eq_true, bne_iff_ne, ne_eq,
        AttrValue.chunks.injEq]
      constructor
      · rintro (⟨x, hx, h⟩ | h2)
        · refine ⟨q, cs, ⟨rfl, rfl⟩, .inl ?_⟩
          cases x with
          | text r da sp => exact ⟨r, da, sp, hx⟩
          | expression => cases h
        · exact ⟨q, cs, ⟨rfl, rfl⟩, .inr (by rintro ⟨e, sp, rfl⟩; exact h2 rfl)⟩
      · rintro ⟨_, _, ⟨rfl, rfl⟩, ⟨r, da, sp, h⟩ | h2⟩
        · exact .inl ⟨_, h, rfl⟩
        · match cs, h2 with
          | [], _ => exact .inr (by simp)
          | [.text r da sp], _ => exact .inl ⟨_, List.mem_cons_self, rfl⟩
          | [.expression e sp], h2 => exact absurd ⟨e, sp, rfl⟩ h2
          | _ :: _ :: _, _ => exact .inr (by simp)
  unfold Ctx.invalidDirectiveValue
  cases hv : d.value with
  | none => simp
  | some v =>
    simp only [Option.some.injEq, exists_eq_left']
    rcases hk with hk | hk <;> simp only [hk] <;> exact key v

theorem unknown_iff (ms : List String) :
    ms.any (fun m => !Ctx.eventModifiers.contains m) = true ↔ UnknownModifier ms := by
  unfold UnknownModifier Ctx.eventModifiers
  simp only [List.any_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem]

theorem conflict_iff (ms : List String) :
    (ms.contains "passive" && (ms.contains "preventDefault" || ms.contains "nonpassive")) = true ↔
      PassiveConflict ms := by
  unfold PassiveConflict
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem]

theorem name_empty (s : String) : s.isEmpty = true ↔ s = "" := by
  rw [String.isEmpty_iff]

theorem hasLet_iff (e : Element) :
    e.attributes.any (fun | .directive d => d.kind == .let_ | _ => false) = true ↔ HasLet e := by
  unfold HasLet
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨i, hi, h⟩
    split at h
    · rename_i d; exact ⟨d, hi, (kind_beq _ _).mp h⟩
    · cases h
  · rintro ⟨d, hd, hk⟩; exact ⟨_, hd, (kind_beq _ _).mpr hk⟩

theorem mem_warn {ign : List String} {code : Code} {sp : Span} {d : Diagnostic} :
    d ∈ Ctx.warn ign code sp ↔ code.name ∉ ign ∧ d = diag code sp := by
  unfold Ctx.warn
  by_cases h : code.name ∈ ign <;> simp [h]

/-! ## The rules of one element -/

theorem mem_directiveDiags_iff (e : Element) (d : Diagnostic) :
    d ∈ Ctx.directiveDiags e ↔ ∃ dr, AttrItem.directive dr ∈ e.attributes ∧
      ((dr.name = "" ∧ d = diag .directive_missing_name dr.span) ∨
       (Ctx.invalidDirectiveValue dr = true ∧ d = diag .directive_invalid_value dr.span) ∨
       (dr.kind = .on ∧ RegularLike e ∧
        ((UnknownModifier dr.modifiers ∧ d = diag .event_handler_invalid_modifier dr.span) ∨
         (PassiveConflict dr.modifiers ∧
          d = diag .event_handler_invalid_modifier_combination dr.span)))) := by
  unfold Ctx.directiveDiags
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨i, hi, h⟩
    split at h
    · rename_i dr
      refine ⟨dr, hi, ?_⟩
      rcases List.mem_append.mp h with h | h
      · rcases List.mem_append.mp h with h | h
        · obtain ⟨h1, h2⟩ := mem_ite.mp h; exact .inl ⟨(name_empty _).mp h1, h2⟩
        · obtain ⟨h1, h2⟩ := mem_ite.mp h; exact .inr (.inl ⟨h1, h2⟩)
      · split at h
        · rename_i hc
          rw [Bool.and_eq_true, kind_beq, isRegularLike_iff] at hc
          refine .inr (.inr ⟨hc.1, hc.2, ?_⟩)
          rcases List.mem_append.mp h with h | h
          · obtain ⟨h1, h2⟩ := mem_ite.mp h; exact .inl ⟨(unknown_iff _).mp h1, h2⟩
          · obtain ⟨h1, h2⟩ := mem_ite.mp h; exact .inr ⟨(conflict_iff _).mp h1, h2⟩
        · cases h
    · cases h
  · rintro ⟨dr, hi, h⟩
    refine ⟨_, hi, ?_⟩
    simp only [List.mem_append]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h⟩
    · exact .inl (.inl (mem_ite.mpr ⟨(name_empty _).mpr h1, h2⟩))
    · exact .inl (.inr (mem_ite.mpr ⟨h1, h2⟩))
    · refine .inr ?_
      rw [ite_eq_left (by rw [Bool.and_eq_true, kind_beq, isRegularLike_iff]; exact ⟨h1, h2⟩)]
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact List.mem_append_left _ (mem_ite.mpr ⟨(unknown_iff _).mpr h1, h2⟩)
      · exact List.mem_append_right _ (mem_ite.mpr ⟨(conflict_iff _).mpr h1, h2⟩)

theorem clean_dups : ∀ (l : List (String × Span)) (seen : List String),
    Clean (Ctx.legacyElementDiags.dups l seen)
  | [], _ => by unfold Ctx.legacyElementDiags.dups; clean91
  | (t, s) :: rest, seen => by
    have ih := clean_dups rest
    unfold Ctx.legacyElementDiags.dups; clean91
    all_goals exact ih _

theorem host_iff (e : Element) :
    (e.form == .special .window || e.form == .special .document || e.form == .special .body) =
      true ↔ HostElement e := by
  unfold HostElement
  simp only [Bool.or_eq_true, form_beq, or_assoc]

theorem mem_legacyElementDiags_iff (x : Ctx) (v : FragVisit) (ign : List String) (e : Element)
    (d : Diagnostic) (hw : watched d.code = true) :
    d ∈ x.legacyElementDiags v ign e ↔
      HostElement e ∧ HasLet e ∧ d = diag .let_directive_invalid_placement e.span := by
  have no : ∀ {l : List Diagnostic}, Clean l → d ∈ l → False := fun h hd => by
    have := h d hd; rw [hw] at this; cases this
  have hdup := clean_dups
  unfold Ctx.legacyElementDiags
  dsimp only
  constructor
  · intro hd
    rcases List.mem_append.mp hd with hd | hd
    rotate_left
    · exact (no (by clean91) hd).elim
    rcases List.mem_append.mp hd with hd | hd
    rotate_left
    · exact (no (by clean91) hd).elim
    rcases List.mem_append.mp hd with hd | hd
    rotate_left
    · exact (no (by clean91) hd).elim
    rcases List.mem_append.mp hd with hd | hd
    rotate_left
    · obtain ⟨h1, h2⟩ := mem_ite.mp hd
      rw [Bool.and_eq_true] at h1
      exact ⟨(host_iff e).mp h1.2, (hasLet_iff e).mp h1.1, h2⟩
    · refine (no ?_ hd).elim
      clean91
      all_goals exact hdup _ _
  · rintro ⟨h1, h2, h3⟩
    iterate 3 refine List.mem_append_left _ ?_
    refine List.mem_append_right _ (mem_ite.mpr ⟨?_, h3⟩)
    rw [Bool.and_eq_true]
    exact ⟨(hasLet_iff e).mpr h2, (host_iff e).mpr h1⟩

/-- **The rules of one element, both directions**: a diagnostic with one of the watched codes is
    among those of `Ctx.elementDiags` exactly when `Reported` gives it. -/
theorem mem_elementDiags_iff (x : Ctx) (v : FragVisit) (ign : List String) (e : Element)
    (d : Diagnostic) (hw : watched d.code = true) :
    d ∈ x.elementDiags v ign e ↔ Reported x.runes ign e d := by
  have no : ∀ {l : List Diagnostic}, Clean l → d ∈ l → False := fun h hd => by
    have := h d hd; rw [hw] at this; cases this
  unfold Ctx.elementDiags
  dsimp only
  constructor
  · intro hd
    rcases List.mem_append.mp hd with hd | hd
    rotate_left
    · obtain ⟨h1, h2, rfl⟩ := (mem_legacyElementDiags_iff x v ign e d hw).mp hd
      exact .placement h1 h2
    rcases List.mem_append.mp hd with hd | hd
    rotate_left
    · obtain ⟨dr, hdr, h⟩ := (mem_directiveDiags_iff e d).mp hd
      rcases h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, h2, ⟨h3, rfl⟩ | ⟨h3, rfl⟩⟩
      · exact .name hdr h1
      · exact .value hdr h1
      · exact .modifier h2 hdr h1 h3
      · exact .passive h2 hdr h1 h3
    rcases List.mem_append.mp hd with hd | hd
    rotate_left
    · exact (no (by clean91) hd).elim
    rcases List.mem_append.mp hd with hd | hd
    rotate_left
    · exact (no (by clean91) hd).elim
    rcases List.mem_append.mp hd with hd | hd
    rotate_left
    · -- the warning
      split at hd
      · rename_i hc
        rw [Bool.and_eq_true, isRegularLike_iff] at hc
        obtain ⟨dr, hdr, h⟩ := List.mem_flatMap.mp hd
        split at h
        · rename_i hk
          obtain ⟨h1, rfl⟩ := mem_warn.mp h
          exact .deprecated hc.1 hc.2 (mem_dirs.mp hdr) ((kind_beq _ _).mp hk) h1
        · cases h
      · cases hd
    · exact (no (by clean91) hd).elim
  · intro h
    cases h with
    | name hdr h => exact List.mem_append_left _ (List.mem_append_right _ ((mem_directiveDiags_iff e _).mpr ⟨_, hdr, .inl ⟨h, rfl⟩⟩))
    | value hdr h => exact List.mem_append_left _ (List.mem_append_right _ ((mem_directiveDiags_iff e _).mpr ⟨_, hdr, .inr (.inl ⟨h, rfl⟩)⟩))
    | modifier hf hdr hk h =>
      exact List.mem_append_left _ (List.mem_append_right _ ((mem_directiveDiags_iff e _).mpr ⟨_, hdr, .inr (.inr ⟨hk, hf, .inl ⟨h, rfl⟩⟩)⟩))
    | passive hf hdr hk h =>
      exact List.mem_append_left _ (List.mem_append_right _ ((mem_directiveDiags_iff e _).mpr ⟨_, hdr, .inr (.inr ⟨hk, hf, .inr ⟨h, rfl⟩⟩)⟩))
    | placement h1 h2 =>
      exact List.mem_append_right _ ((mem_legacyElementDiags_iff x v ign e _ hw).mpr ⟨h1, h2, rfl⟩)
    | @deprecated dr hr hf hdr hk hi =>
      iterate 4 refine List.mem_append_left _ ?_
      refine List.mem_append_right _ ?_
      rw [ite_eq_left (by rw [Bool.and_eq_true, isRegularLike_iff]; exact ⟨hr, hf⟩)]
      refine List.mem_flatMap.mpr ⟨dr, mem_dirs.mpr hdr, ?_⟩
      rw [ite_eq_left ((kind_beq _ _).mpr hk)]
      exact mem_warn.mpr ⟨hi, rfl⟩

/-! ## From the rules of one element to `check` -/

/-- The element `e` is the node at index `i` of the fragment `v` of the template
    (sec-fragments). -/
def At (v : FragVisit) (i : Nat) (e : Element) : Prop := v.nodes[i]? = some (.element e)

/-- The groups of rules (`Ctx.base`) give a watched code exactly for the elements of the visited
    fragments, by `Reported`, and for the items of `<svelte:options>` elements. -/
theorem mem_base_iff (x : Ctx) (d : Diagnostic) (hw : watched d.code = true) :
    d ∈ x.base ↔ (∃ v ∈ x.visits, ∃ i e, At v i e ∧ Reported x.runes (x.nodeIgnores v i) e d) ∨
      d ∈ x.checkOptionsElement := by
  have no : ∀ {l : List Diagnostic}, Clean l → d ∈ l → False := fun h hd => by
    have := h d hd; rw [hw] at this; cases this
  have h1 : d ∈ x.base ↔ d ∈ x.visits.flatMap x.fragmentDiags ∨ d ∈ x.checkOptionsElement := by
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
      · exact (no (clean_checkLegacy x) h).elim
      · exact (no (clean_checkAttributeDuplicates x) h).elim
      · exact .inr h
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
      rw [List.mem_zipIdx_iff_getElem?] at hn
      cases n with
      | element e => exact ⟨i, e, hn, (mem_elementDiags_iff x v _ e d hw).mp h⟩
      | _ => exact (no (by dsimp only; clean91) h).elim
    · exact (no (by clean91) h).elim
  · rintro ⟨v, hv, i, e, he, h⟩
    refine ⟨v, hv, ?_⟩
    unfold Ctx.fragmentDiags
    refine List.mem_append_left _ (List.mem_flatMap.mpr ?_)
    exact ⟨(.element e, i), List.mem_zipIdx_iff_getElem?.mpr he,
      (mem_elementDiags_iff x v _ e d hw).mpr h⟩

theorem severity_of_watched {d : Diagnostic} (hw : watched d.code = true) :
    d.severity = .error ∨ d.code = .event_directive_deprecated := by
  unfold Diagnostic.severity
  cases h : d.code <;> rw [h] at hw <;> first | exact .inr rfl | exact .inl rfl | (cases hw; done)

theorem mem_checkClassNames_iff (x : Ctx) (d : Diagnostic) (hw : watched d.code = true) :
    d ∈ x.checkClassNames ↔ d.severity = .error ∧
      ∃ r ∈ x.classRefs, d ∈ (x.withRef r).base ∧ d.span = r.ref.span := by
  unfold Ctx.checkClassNames
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨r, hr, h⟩
    unfold Ctx.classNameDiags at h
    dsimp only at h
    split at h
    · simp only [List.mem_singleton] at h
      subst h; cases hw
    · simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨by simpa using h.2.1, r, hr, h.1, h.2.2⟩
  · rintro ⟨hs, r, hr, h, hsp⟩
    refine ⟨r, hr, ?_⟩
    unfold Ctx.classNameDiags
    have hm : d ∈ ((x.withRef r).base).filter
        (fun d => d.severity == .error && decide (d.span = r.ref.span)) := by
      simp [h, hs, hsp]
    dsimp only
    rw [ite_eq_right (by intro he; rw [List.isEmpty_iff.mp he] at hm; cases hm)]
    exact hm

/-- For an error, `Reported` does not depend on the mode or on the ignored codes. -/
theorem Reported.error {r : Bool} {ign : List String} {e : Element} {d : Diagnostic}
    (h : Reported r ign e d) (hs : d.severity = .error) (r' : Bool) (ign' : List String) :
    Reported r' ign' e d := by
  cases h with
  | name h1 h2 => exact .name h1 h2
  | value h1 h2 => exact .value h1 h2
  | modifier h1 h2 h3 h4 => exact .modifier h1 h2 h3 h4
  | passive h1 h2 h3 h4 => exact .passive h1 h2 h3 h4
  | placement h1 h2 => exact .placement h1 h2
  | deprecated => cases hs

theorem inTemplate_iff (st : JsStatic) (c : Component) (e : Element) :
    InTemplate c e ↔ ∃ v ∈ fragVisits st c, ∃ i, At v i e := by
  rw [← mem_fragVisits_iff st c e]
  constructor
  · rintro ⟨v, hv, h⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp h
    exact ⟨v, hv, i, hi⟩
  · rintro ⟨v, hv, i, h⟩
    exact ⟨v, hv, List.mem_iff_getElem?.mpr ⟨i, h⟩⟩

/-- The rules of the `<svelte:options>` elements report at the span of an item of such an element
    (sec-svelte-options). -/
theorem options_span (x : Ctx) {d : Diagnostic} (h : d ∈ x.checkOptionsElement) :
    ∃ oe ∈ x.c.options, ∃ i ∈ oe.attributes, d.span = itemSpan i := by
  unfold Ctx.checkOptionsElement at h
  obtain ⟨oe, hoe, h⟩ := List.mem_flatMap.mp h
  obtain ⟨i, hi, h⟩ := List.mem_flatMap.mp h
  refine ⟨oe, hoe, i, hi, ?_⟩
  cases i with
  | «attribute» a =>
    dsimp only at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (simp only [List.mem_singleton] at h; subst h; rfl)
  | directive dr =>
    -- one diagnostic, or (with the rules of the directives themselves) several at the same span
    first
      | (obtain rfl := List.mem_singleton.mp h; rfl)
      | (repeat' (rcases List.mem_append.mp h with h | h)
         all_goals first
          | (obtain rfl := List.mem_singleton.mp h; rfl)
          | (obtain ⟨_, rfl⟩ := mem_ite.mp h; rfl))
  | spread _ _ => simp only [List.mem_singleton] at h; subst h; rfl
  | attach _ _ => simp only [List.mem_singleton] at h; subst h; rfl

/-- No item of a `<svelte:options>` element has the span `sp`. Such an element is not part of the
    template (sec-svelte-options), and its directives are errors of their own
    (`options_directive_rejected`); in a source text two items never have the same span. -/
def NoOptionsItemAt (c : Component) (sp : Span) : Prop :=
  ∀ oe ∈ c.options, ∀ i ∈ oe.attributes, itemSpan i ≠ sp

/-- **The errors of the `on:` and `let:` directives, both directions and for the whole of
    `check`** (sec-on-directive-early-errors, sec-let-directive-early-errors): `check` reports one
    of the watched errors at a span exactly when an element that occurs in the template, at any
    depth, has an item that `Reported` lists. The mode does not matter. -/
theorem mem_check_iff (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (d : Diagnostic) (hw : watched d.code = true) (hs : d.severity = .error)
    (hn : NoOptionsItemAt c d.span) :
    d ∈ check syn st o c ↔ ∃ e, InTemplate c e ∧ Reported true [] e d := by
  have opt : ∀ x : Ctx, x.c = c → d ∉ x.checkOptionsElement := by
    intro x hx h
    obtain ⟨oe, h1, i, h2, h3⟩ := options_span x h
    exact hn oe (hx ▸ h1) i h2 h3.symm
  have key : ∀ x : Ctx, x.c = c → x.visits = fragVisits st c →
      (d ∈ x.base ↔ ∃ e, InTemplate c e ∧ Reported true [] e d) := by
    intro x hx hv
    rw [mem_base_iff x d hw, hv]
    constructor
    · rintro (⟨v, hv, i, e, ha, h⟩ | h)
      · exact ⟨e, (inTemplate_iff st c e).mpr ⟨v, hv, i, ha⟩, h.error hs _ _⟩
      · exact absurd h (opt x hx)
    · rintro ⟨e, he, h⟩
      obtain ⟨v, hv, i, ha⟩ := (inTemplate_iff st c e).mp he
      exact .inl ⟨v, hv, i, e, ha, h.error hs _ _⟩
  have h1 : d ∈ check syn st o c ↔
      d ∈ (mkCtx syn st o c).base ∨ d ∈ (mkCtx syn st o c).checkClassNames := by
    simp [check, suppressed_error _ d hs]
  rw [h1, mem_checkClassNames_iff _ d hw, key _ rfl rfl]
  constructor
  · rintro (h | ⟨_, r, _, h, _⟩)
    · exact h
    · exact (key _ rfl rfl).mp h
  · exact .inl

/-- The error half needs nothing about spans. -/
theorem mem_check_of (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    {d : Diagnostic} (hw : watched d.code = true) (hs : d.severity = .error) {e : Element}
    (he : InTemplate c e) (h : Reported true [] e d) : d ∈ check syn st o c := by
  obtain ⟨v, hv, i, ha⟩ := (inTemplate_iff st c e).mp he
  exact mem_check_of_base ((mem_base_iff _ d hw).mpr (.inl ⟨v, hv, i, e, ha, h.error hs _ _⟩)) hs

section
variable (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)

/-! ## legacy.on.early.missing-name, legacy.let.early.missing-name -/

/-- **legacy.on.early.missing-name, legacy.let.early.missing-name**, for every component, all
    options (so both modes) and all answers of the oracles: for a directive of an element at any
    depth of the template (an `on:` directive with its event type, a `let:` directive with its slot
    prop name; the modifiers and the value do not matter), `check` reports
    `directive_missing_name` exactly when the name is empty. The names of `on:`, `on:={h}` and
    `on:|once={h}` are empty (`SvelteSyntax.Pkg91AnnexBLegacy01.unnamed`, and the generated tests). -/
theorem missing_name_iff (hd : DistinctItems c) {e : Element} (he : InTemplate c e)
    {d : Directive} (hi : .directive d ∈ e.attributes) (hn : NoOptionsItemAt c d.span) :
    diag .directive_missing_name d.span ∈ check syn st o c ↔ d.name = "" := by
  constructor
  · intro h
    obtain ⟨e', he', h⟩ := (mem_check_iff syn st o c _ rfl rfl hn).mp h
    generalize hdg : diag Code.directive_missing_name d.span = dg at h
    cases h with
    | name hi' h =>
      obtain ⟨-, h'⟩ := hd e' e he' he _ hi' _ hi (congrArg Diagnostic.span hdg).symm
      cases h'; exact h
    | _ => cases hdg
  · exact fun h => mem_check_of syn st o c rfl rfl he (.name hi h)

/-- The error half without hypotheses on spans: an `on:` or `let:` directive without a name is
    rejected, on every element of the template. -/
theorem missing_name_rejected {e : Element} (he : InTemplate c e) {d : Directive}
    (hi : .directive d ∈ e.attributes) (h : d.name = "") :
    diag .directive_missing_name d.span ∈ check syn st o c :=
  mem_check_of syn st o c rfl rfl he (.name hi h)

/-! ## legacy.on.early.value, legacy.let.early.value -/

/-- **legacy.on.early.value, legacy.let.early.value**: for an `on:` or `let:` directive of an
    element at any depth of the template, in both modes, `check` reports `directive_invalid_value`
    exactly when it has a value that contains text (`ContainsText`). -/
theorem invalid_value_iff (hd : DistinctItems c) {e : Element} (he : InTemplate c e)
    {d : Directive} (hi : .directive d ∈ e.attributes) (hk : d.kind = .on ∨ d.kind = .let_)
    (hn : NoOptionsItemAt c d.span) :
    diag .directive_invalid_value d.span ∈ check syn st o c ↔
      ∃ v, d.value = some v ∧ ContainsText v := by
  rw [← invalid_iff hk]
  constructor
  · intro h
    obtain ⟨e', he', h⟩ := (mem_check_iff syn st o c _ rfl rfl hn).mp h
    generalize hdg : diag Code.directive_invalid_value d.span = dg at h
    cases h with
    | value hi' h =>
      obtain ⟨-, h'⟩ := hd e' e he' he _ hi' _ hi (congrArg Diagnostic.span hdg).symm
      cases h'; exact h
    | _ => cases hdg
  · exact fun h => mem_check_of syn st o c rfl rfl he (.value hi h)

/-- The error half without hypotheses on spans. -/
theorem invalid_value_rejected {e : Element} (he : InTemplate c e) {d : Directive}
    (hi : .directive d ∈ e.attributes) (hk : d.kind = .on ∨ d.kind = .let_) {v : AttrValue}
    (hv : d.value = some v) (h : ContainsText v) :
    diag .directive_invalid_value d.span ∈ check syn st o c :=
  mem_check_of syn st o c rfl rfl he (.value hi ((invalid_iff hk).mpr ⟨v, hv, h⟩))

/-- The values that are not errors:
    `{e}` and `"{e}"` are the values that are not errors. -/
theorem contains_text_iff (v : AttrValue) (hb : v ≠ .boolean) :
    ¬ ContainsText v ↔ (∃ e s sp, v = .expression e s sp) ∨
      ∃ q e sp, v = .chunks q [.expression e sp] := by
  cases v with
  | boolean => exact absurd rfl hb
  | expression e s sp => simp [ContainsText]
  | chunks q cs =>
    constructor
    · intro h
      by_cases h2 : ∃ e sp, cs = [.expression e sp]
      · obtain ⟨e, sp, rfl⟩ := h2; exact .inr ⟨q, e, sp, rfl⟩
      · exact absurd ⟨q, cs, rfl, .inr h2⟩ h
    · rintro (⟨e, s, sp, h⟩ | ⟨q', e, sp, h⟩) ⟨q'', cs'', h', h2⟩
      · cases h
      · cases h; cases h'
        rcases h2 with ⟨r, da, sp', h2⟩ | h2
        · simp at h2
        · exact h2 ⟨_, _, rfl⟩

/-! ## legacy.on.early.modifier, legacy.on.early.passive -/

/-- **legacy.on.early.modifier**: for an `on:` directive of an element at any depth of the
    template, in both modes, `check` reports `event_handler_invalid_modifier` exactly when the
    element is a regular element or `svelte:element` and the directive has a modifier that is not
    one of the nine that the requirement lists. -/
theorem on_modifier_iff (hd : DistinctItems c) {e : Element} (he : InTemplate c e)
    {d : Directive} (hi : .directive d ∈ e.attributes) (hk : d.kind = .on)
    (hn : NoOptionsItemAt c d.span) :
    diag .event_handler_invalid_modifier d.span ∈ check syn st o c ↔
      RegularLike e ∧ UnknownModifier d.modifiers := by
  constructor
  · intro h
    obtain ⟨e', he', h⟩ := (mem_check_iff syn st o c _ rfl rfl hn).mp h
    generalize hdg : diag Code.event_handler_invalid_modifier d.span = dg at h
    cases h with
    | modifier hf hi' _ h =>
      obtain ⟨rfl, h'⟩ := hd e' e he' he _ hi' _ hi (congrArg Diagnostic.span hdg).symm
      cases h'; exact ⟨hf, h⟩
    | _ => cases hdg
  · exact fun ⟨hf, h⟩ => mem_check_of syn st o c rfl rfl he (.modifier hf hi hk h)

/-- **legacy.on.early.modifier, last sentence**: the modifiers of an `on:` directive on
    `svelte:window`, `svelte:document` or `svelte:body` are not validated: whatever they are, `check`
    reports none of the three codes for modifiers at the directive. -/
theorem on_modifier_host (hd : DistinctItems c) {e : Element} (he : InTemplate c e)
    {d : Directive} (hi : .directive d ∈ e.attributes) (hk : d.kind = .on) (hh : HostElement e)
    (hn : NoOptionsItemAt c d.span) :
    diag .event_handler_invalid_modifier d.span ∉ check syn st o c ∧
      diag .event_handler_invalid_modifier_combination d.span ∉ check syn st o c ∧
      diag .event_handler_invalid_component_modifier d.span ∉ check syn st o c := by
  have hf : ¬ RegularLike e := by
    rintro (h | h) <;> rcases hh with h' | h' | h' <;> rw [h] at h' <;> cases h'
  refine ⟨fun h => hf ((on_modifier_iff syn st o c hd he hi hk hn).mp h).1, fun h => ?_, fun h => ?_⟩
  · obtain ⟨e', he', h⟩ := (mem_check_iff syn st o c _ rfl rfl hn).mp h
    generalize hdg : diag Code.event_handler_invalid_modifier_combination d.span = dg at h
    cases h with
    | passive hf' hi' _ _ =>
      obtain ⟨rfl, _⟩ := hd e' e he' he _ hi' _ hi (congrArg Diagnostic.span hdg).symm
      exact hf hf'
    | _ => cases hdg
  · obtain ⟨e', he', hc, d', hd', _, _, hsp⟩ :=
      (Pkg15Components02.component_on_modifiers syn st o c d.span).mp h
    obtain ⟨rfl, _⟩ := hd e' e he' he _ hd' _ hi hsp
    rcases hc with h | h | h <;> rcases hh with h' | h' | h' <;> rw [h] at h' <;> cases h'

/-- **legacy.on.early.passive**: for an `on:` directive of an element at any depth of the
    template, in both modes, `check` reports `event_handler_invalid_modifier_combination` exactly
    when the element is a regular element or `svelte:element` and the modifiers contain `passive`
    and one of `preventDefault` and `nonpassive`. Membership does not depend on the order. -/
theorem on_passive_iff (hd : DistinctItems c) {e : Element} (he : InTemplate c e)
    {d : Directive} (hi : .directive d ∈ e.attributes) (hk : d.kind = .on)
    (hn : NoOptionsItemAt c d.span) :
    diag .event_handler_invalid_modifier_combination d.span ∈ check syn st o c ↔
      RegularLike e ∧ PassiveConflict d.modifiers := by
  constructor
  · intro h
    obtain ⟨e', he', h⟩ := (mem_check_iff syn st o c _ rfl rfl hn).mp h
    generalize hdg : diag Code.event_handler_invalid_modifier_combination d.span = dg at h
    cases h with
    | passive hf hi' _ h =>
      obtain ⟨rfl, h'⟩ := hd e' e he' he _ hi' _ hi (congrArg Diagnostic.span hdg).symm
      cases h'; exact ⟨hf, h⟩
    | _ => cases hdg
  · exact fun ⟨hf, h⟩ => mem_check_of syn st o c rfl rfl he (.passive hf hi hk h)

/-! ## legacy.on.early.component-modifier, legacy.svelte-component.early.directive -/

/-- **legacy.on.early.component-modifier**, and the last clause of
    legacy.svelte-component.early.directive: for an `on:` directive of an element at any depth of
    the template, in both modes, `check` reports `event_handler_invalid_component_modifier` exactly
    when the element is a component, `svelte:component` or `svelte:self` and the directive has more
    than one modifier or a modifier other than `once`; that is, when the modifiers are neither none
    nor the single modifier `once`. -/
theorem on_component_modifier_iff (hd : DistinctItems c) {e : Element} (he : InTemplate c e)
    {d : Directive} (hi : .directive d ∈ e.attributes) (hk : d.kind = .on) :
    (diag .event_handler_invalid_component_modifier d.span ∈ check syn st o c ↔
      ComponentLike e ∧ (d.modifiers.length > 1 ∨ ∃ m ∈ d.modifiers, m ≠ "once")) ∧
    ((d.modifiers.length > 1 ∨ ∃ m ∈ d.modifiers, m ≠ "once") ↔
      d.modifiers ≠ [] ∧ d.modifiers ≠ ["once"]) := by
  refine ⟨?_, ?_⟩
  · rw [Pkg15Components02.component_on_modifiers]
    constructor
    · rintro ⟨e', he', hc, d', hi', _, h, hsp⟩
      obtain ⟨rfl, h'⟩ := hd e' e he' he _ hi' _ hi hsp
      cases h'; exact ⟨hc, h.symm⟩
    · exact fun ⟨hc, h⟩ => ⟨e, he, hc, d, hi, hk, h.symm, rfl⟩
  · match d.modifiers with
    | [] => simp
    | [m] => simp
    | m :: m' :: ms => simp

/-- **legacy.svelte-component.early.directive**: for a directive of a `svelte:component` element at
    any depth of the template, in both modes, `check` reports `component_invalid_directive` exactly
    when the directive is not one that is allowed on a component element: a `bind:`, `on:` or `let:`
    directive (component.directive.invalid). The same holds for a component element, so the
    directives allowed on the two are the same. -/
theorem svelte_component_directive_iff (hd : DistinctItems c) {e : Element} (he : InTemplate c e)
    (hf : e.form = .special .component ∨ e.form = .component) {d : Directive}
    (hi : .directive d ∈ e.attributes) :
    diag .component_invalid_directive d.span ∈ check syn st o c ↔
      ¬ (d.kind = .bind ∨ d.kind = .on ∨ d.kind = .let_) := by
  rw [Pkg15Components02.component_directive_invalid]
  constructor
  · rintro ⟨e', he', _, d', hi', h, hsp⟩
    obtain ⟨rfl, h'⟩ := hd e' e he' he _ hi' _ hi hsp
    cases h'
    obtain ⟨h1, h2, h3⟩ := h
    rintro (h | h | h)
    · exact h1 h
    · exact h2 h
    · exact h3 h
  · intro h
    exact ⟨e, he, hf.elim (fun h => .inr (.inl h)) .inl, d, hi,
      ⟨fun h' => h (.inl h'), fun h' => h (.inr (.inl h')), fun h' => h (.inr (.inr h'))⟩, rfl⟩

/-! ## legacy.on.deprecated -/

/-- An `svelte-ignore` comment of the template or of a script suppresses the warning
    `event_directive_deprecated` for the node at index `i` of the fragment `v`, at the span `sp`
    (sec-svelte-ignore, markup.ignore.suppress, markup.ignore.script). -/
def Ignored (x : Ctx) (v : FragVisit) (i : Nat) (sp : Span) : Prop :=
  Code.event_directive_deprecated.name ∈ x.nodeIgnores v i ∨
    Code.event_directive_deprecated.name ∈ x.scriptIgnoreCodes sp

/-- **legacy.on.deprecated, both directions**: for every component, all options and all answers of
    the oracles, `check` reports `event_directive_deprecated` at a span exactly when the component
    is in runes mode and an `on:` directive of a regular element or `svelte:element` of the
    template has that span, unless a `svelte-ignore` comment suppresses the warning for that
    element. -/
theorem on_deprecated_iff (sp : Span) (hn : NoOptionsItemAt c sp) :
    diag .event_directive_deprecated sp ∈ check syn st o c ↔
      determineMode syn st o c = .runes ∧
      ∃ v ∈ fragVisits st c, ∃ i e, At v i e ∧ RegularLike e ∧
        ∃ d, .directive d ∈ e.attributes ∧ d.kind = .on ∧ d.span = sp ∧
          ¬ Ignored (mkCtx syn st o c) v i sp := by
  have hr : (mkCtx syn st o c).runes = true ↔ determineMode syn st o c = .runes := by
    simp [Ctx.runes, mkCtx]
  have hc : diag .event_directive_deprecated sp ∈ check syn st o c ↔
      diag .event_directive_deprecated sp ∈ (mkCtx syn st o c).base ∧
        Code.event_directive_deprecated.name ∉ (mkCtx syn st o c).scriptIgnoreCodes sp := by
    have h2 : diag .event_directive_deprecated sp ∉ (mkCtx syn st o c).checkClassNames := by
      rw [mem_checkClassNames_iff _ _ rfl]
      rintro ⟨h, _⟩; cases h
    have h3 : (mkCtx syn st o c).suppressed (diag .event_directive_deprecated sp) =
        ((mkCtx syn st o c).scriptIgnoreCodes sp).contains Code.event_directive_deprecated.name := rfl
    simp only [check, List.mem_filter, List.mem_append, h2, or_false, h3, Bool.not_eq_true',
      ← Bool.not_eq_true, List.contains_iff_mem]
  rw [hc, mem_base_iff _ _ rfl]
  constructor
  · rintro ⟨⟨v, hv, i, e, ha, h⟩ | h, hs⟩
    · generalize hdg : diag Code.event_directive_deprecated sp = dg at h
      cases h with
      | deprecated h1 h2 h3 h4 h5 =>
        cases hdg
        exact ⟨hr.mp h1, v, hv, i, e, ha, h2, _, h3, h4, rfl, fun h => h.elim h5 hs⟩
      | _ => cases hdg
    · obtain ⟨oe, h1, i, h2, h3⟩ := options_span _ h
      exact absurd h3.symm (hn oe h1 i h2)
  · rintro ⟨h1, v, hv, i, e, ha, h2, d, h3, h4, rfl, h5⟩
    exact ⟨.inl ⟨v, hv, i, e, ha, .deprecated (hr.mpr h1) h2 h3 h4 (fun h => h5 (.inl h))⟩,
      fun h => h5 (.inr h)⟩

/-- **legacy.on.deprecated, "for each"**: in runes mode every `on:` directive of a regular element
    or `svelte:element`, at any depth of the template, gets the warning, unless a `svelte-ignore`
    comment suppresses it. -/
theorem on_deprecated_each (hr : determineMode syn st o c = .runes) {v : FragVisit}
    (hv : v ∈ fragVisits st c) {i : Nat} {e : Element} (ha : At v i e) (hf : RegularLike e)
    {d : Directive} (hi : .directive d ∈ e.attributes) (hk : d.kind = .on)
    (hn : NoOptionsItemAt c d.span) (h : ¬ Ignored (mkCtx syn st o c) v i d.span) :
    diag .event_directive_deprecated d.span ∈ check syn st o c :=
  (on_deprecated_iff syn st o c _ hn).mpr ⟨hr, v, hv, i, e, ha, hf, d, hi, hk, rfl, h⟩

/-- **legacy.on.deprecated, the "MUST NOT" half**: the warning is not emitted at an `on:` directive
    of a component, `svelte:component`, `svelte:self`, `svelte:window`, `svelte:document` or
    `svelte:body` (or of any element that is not a regular element or `svelte:element`), and in
    legacy mode it is emitted nowhere. -/
theorem on_deprecated_never (hd : DistinctItems c) {e : Element} (he : InTemplate c e)
    {d : Directive} (hi : .directive d ∈ e.attributes) (hn : NoOptionsItemAt c d.span)
    (h : ¬ RegularLike e ∨ determineMode syn st o c = .legacy) :
    diag .event_directive_deprecated d.span ∉ check syn st o c := by
  rw [on_deprecated_iff syn st o c _ hn]
  rintro ⟨hr, v, hv, i, e', ha, hf, d', hi', _, hsp, _⟩
  rcases h with h | h
  · obtain ⟨rfl, _⟩ :=
      hd e' e ((inTemplate_iff st c e').mpr ⟨v, hv, i, ha⟩) he _ hi' _ hi hsp
    exact h hf
  · rw [hr] at h; cases h

/-! ## legacy.let.early.placement -/

/-- **legacy.let.early.placement**: `check` reports `let_directive_invalid_placement` exactly when
    a `svelte:window`, `svelte:document` or `svelte:body` element of the template has a `let:`
    directive (the diagnostic has the span of the element). `let_placement_forms` proves that these
    are the elements of the requirement. -/
theorem let_placement_iff (sp : Span) (hn : NoOptionsItemAt c sp) :
    diag .let_directive_invalid_placement sp ∈ check syn st o c ↔
      ∃ e, InTemplate c e ∧ HostElement e ∧ HasLet e ∧ e.span = sp := by
  rw [mem_check_iff syn st o c _ rfl rfl hn]
  constructor
  · rintro ⟨e, he, h⟩
    refine ⟨e, he, ?_⟩
    generalize hdg : diag Code.let_directive_invalid_placement sp = dg at h
    cases h with
    | placement h1 h2 => cases hdg; exact ⟨h1, h2, rfl⟩
    | _ => cases hdg
  · rintro ⟨e, he, h1, h2, rfl⟩
    exact ⟨e, he, .placement h1 h2⟩

/-- The elements that "accept no directives" and "report their own codes"
    (legacy.let.early.placement, sec-special-elements): `svelte:head`, `svelte:boundary` and
    `svelte:options`, and elements with an unknown `svelte:` name (sec-special-elements-syntax). -/
def OwnCode (e : Element) : Prop :=
  e.form = .special .head ∨ e.form = .special .boundary ∨ e.form = .options ∨
    e.form = .special .unknown

/-- "an element other than a component, a regular element, a slot element, a `svelte:element`,
    `svelte:component`, `svelte:self` or `svelte:fragment`" (legacy.let.early.placement): apart from
    the elements that report their own codes, exactly `svelte:window`, `svelte:document` and
    `svelte:body`. A slot element is a regular element of the abstract syntax. -/
theorem let_placement_forms (e : Element) :
    ¬ (e.form = .component ∨ e.form = .regular ∨ e.form = .special .element ∨
        e.form = .special .component ∨ e.form = .special .self ∨ e.form = .special .fragment) ↔
      HostElement e ∨ OwnCode e := by
  unfold HostElement OwnCode
  cases e.form with
  | regular | component | options => simp
  | special k => cases k <;> simp

/-- **legacy.let.early.placement, the parenthesis**: a `let:` directive (or any other directive) on
    `svelte:head` or `svelte:boundary` is an error with the code of that element. -/
theorem let_placement_own_codes {e : Element} (he : InTemplate c e) {d : Directive}
    (hi : .directive d ∈ e.attributes) :
    (e.form = .special .head → diag .svelte_head_illegal_attribute e.span ∈ check syn st o c) ∧
    (e.form = .special .boundary →
      diag .svelte_boundary_invalid_attribute e.span ∈ check syn st o c) := by
  obtain ⟨v, hv, i, ha⟩ := (inTemplate_iff st c e).mp he
  have up : ∀ {D : Diagnostic}, D.severity = .error →
      (∀ ign, D ∈ (mkCtx syn st o c).elementDiags v ign e) → D ∈ check syn st o c := by
    intro D hs h
    refine mem_check_of_base ?_ hs
    have h1 : D ∈ (mkCtx syn st o c).checkTemplate := by
      refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨v, hv, ?_⟩)
      unfold Ctx.fragmentDiags
      refine List.mem_append_left _ (List.mem_flatMap.mpr ?_)
      exact ⟨(.element e, i), List.mem_zipIdx_iff_getElem?.mpr ha, h _⟩
    simp only [Ctx.base, List.mem_append, h1, true_or, or_true]
  constructor
  · intro hf
    refine up rfl (fun ign => ?_)
    unfold Ctx.elementDiags
    iterate 12 refine List.mem_append_left _ ?_
    simp only [hf]
    rw [ite_eq_right (by intro h; rw [List.isEmpty_iff.mp h] at hi; cases hi)]
    exact List.mem_singleton.mpr rfl
  · intro hf
    refine up rfl (fun ign => ?_)
    unfold Ctx.elementDiags
    iterate 12 refine List.mem_append_left _ ?_
    simp only [hf]
    refine List.mem_append_left _ (mem_ite.mpr ⟨?_, rfl⟩)
    exact List.any_eq_true.mpr ⟨_, hi, rfl⟩

/-- The same for a `title` element of `svelte:head` (title.attributes): any directive is
    `title_illegal_attribute`. It is a regular element of the abstract syntax, on which
    `let_directive_invalid_placement` is not reported. -/
theorem let_placement_title {v : FragVisit} (hv : v ∈ fragVisits st c) {i : Nat} {e : Element}
    (ha : At v i e) (ht : Ctx.isTitleElement v.ancestors e = true) {d : Directive}
    (hi : .directive d ∈ e.attributes) : diag .title_illegal_attribute e.span ∈ check syn st o c := by
  refine mem_check_of_base ?_ rfl
  have h : diag .title_illegal_attribute e.span ∈ (mkCtx syn st o c).elementDiags v
      ((mkCtx syn st o c).nodeIgnores v i) e := by
    unfold Ctx.elementDiags
    iterate 10 refine List.mem_append_left _ ?_
    refine List.mem_append_right _ ?_
    rw [ite_eq_left ht, ite_eq_right (by intro h; rw [List.isEmpty_iff.mp h] at hi; cases hi)]
    exact List.mem_append_left _ (List.mem_singleton.mpr rfl)
  have h1 : diag .title_illegal_attribute e.span ∈ (mkCtx syn st o c).checkTemplate := by
    refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨v, hv, ?_⟩)
    unfold Ctx.fragmentDiags
    refine List.mem_append_left _ (List.mem_flatMap.mpr ?_)
    exact ⟨(.element e, i), List.mem_zipIdx_iff_getElem?.mpr ha, h⟩
  simp only [Ctx.base, List.mem_append, h1, true_or, or_true]

/-- Every directive of a `<svelte:options>` element, also an `on:` or `let:` directive, is an error
    with the code of that element (legacy.let.early.placement: "report their own codes",
    options.element.attribute-kind). -/
theorem options_directive_rejected {oe : Element} (ho : oe ∈ c.options) {d : Directive}
    (hi : .directive d ∈ oe.attributes) :
    diag .svelte_options_invalid_attribute d.span ∈ check syn st o c := by
  refine mem_check_of_base ?_ rfl
  have h1 : diag .svelte_options_invalid_attribute d.span ∈ (mkCtx syn st o c).checkOptionsElement := by
    unfold Ctx.checkOptionsElement
    refine List.mem_flatMap.mpr ⟨oe, ho, List.mem_flatMap.mpr ⟨_, hi, ?_⟩⟩
    first
      | exact List.mem_singleton.mpr rfl
      | exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  simp only [Ctx.base, List.mem_append, h1, or_true]

end

end SvelteStatic.Pkg91AnnexBLegacy01
