/-
  Annex D.3 (SvelteStatic), package 16-special-elements-02: what `svelte:window`,
  `svelte:document`, `svelte:body`, `svelte:boundary` and `svelte:element` accept.

  A requirement that something "MUST be accepted" is stated in two ways:

  * for the rules of the element, in every context (any component, mode, scopes, ignored codes,
    fragment and content): `special_errors` lists every error of any code that they give for a
    `svelte:window`, `svelte:document`, `svelte:body` or `svelte:boundary`, and `host_items_ok`,
    `boundary_items_ok` and `bind_this_adds_nothing` say that the accepted items cause none;
  * for the whole of `check`, on a component whose template is that element: `host_check` and
    `boundary_check` list all errors, and `host_accepted`, `boundary_accepted` and
    `bind_this_accepted` say that there are none.

  * svelte-window.event-attributes-allowed: `event_attribute_accepted`, `host_items_ok`,
    `host_accepted`
  * svelte-window.directives-allowed, svelte-document.directives-allowed,
    svelte-body.directives-allowed: `host_items_ok`, `host_check`, `host_accepted`
  * svelte-boundary.attributes-ok: `boundary_items_ok`, `boundary_accepted`
  * svelte-element.bind-this-ok: `bind_this_adds_nothing`, `bind_this_no_duplicate`,
    `bind_this_accepted`, `bind_this_next_to_this`
-/
import SvelteStatic.Pkg16SpecialElements02
import SvelteStatic.Pkg16SpecialElements02Calm
import SvelteStatic.Pkg11Bindings01Check
import SvelteStatic.CodesTheorems

namespace SvelteStatic.Pkg16SpecialElements02

open SvelteCore
open SvelteStatic.Pkg14ElementDirectives01 (SingleExpression BadStyleModifiers styleTest_iff
  isNone_iff_notSingle)
open SvelteStatic.Pkg15Components02 (form_beq mem_ite mem_dirs ComponentLike RegularLike
  isRegularLike_iff)
open SvelteStatic.Pkg91AnnexBLegacy01 (PlainName PlainExpr HostElement HasLet hasLet_iff host_iff
  ContainsText Accepted Site SiteVisit site_visit attrFrags_js visit_exists kind_beq withItems filterMap_skip
  any_skip findSome_skip filter_skip mem_warn mem_directiveDiags_iff invalid_iff UnknownModifier
  PassiveConflict)

/-! ## The rules of one element, all codes -/

/-- The value of the directive is one that sec-element-directives does not accept: for `bind:`,
    `on:` and `let:`, a value that contains text or several chunks; for the other kinds except
    `style:`, a value that is not a single expression. -/
def BadDirectiveValue (d : Directive) : Prop :=
  ∃ v, d.value = some v ∧
    (((d.kind = .bind ∨ d.kind = .on ∨ d.kind = .let_) ∧ ContainsText v) ∨
      (d.kind ≠ .bind ∧ d.kind ≠ .on ∧ d.kind ≠ .let_ ∧ d.kind ≠ .style ∧ ¬ SingleExpression v))

theorem badDirectiveValue_iff (d : Directive) :
    Ctx.invalidDirectiveValue d = true ↔ BadDirectiveValue d := by
  unfold BadDirectiveValue
  by_cases h : d.kind = .bind ∨ d.kind = .on ∨ d.kind = .let_
  · have h' : ∀ v, (((d.kind = .bind ∨ d.kind = .on ∨ d.kind = .let_) ∧ ContainsText v) ∨
        (d.kind ≠ .bind ∧ d.kind ≠ .on ∧ d.kind ≠ .let_ ∧ d.kind ≠ .style ∧ ¬ SingleExpression v)) ↔
        ContainsText v := by
      intro v
      constructor
      · rintro (h1 | ⟨h1, h2, h3, -⟩)
        · exact h1.2
        · rcases h with h | h | h <;> contradiction
      · intro h1; exact .inl ⟨h, h1⟩
    simp only [h']
    rcases h with h | h | h
    · -- the rule reads only the value, and the same way for `bind:` and `on:`
      have hon := invalid_iff (d := { d with kind := .on }) (.inl rfl)
      rw [← hon]
      unfold Ctx.invalidDirectiveValue
      simp only [h]
    · exact invalid_iff (.inl h)
    · exact invalid_iff (.inr h)
  · simp only [not_or] at h
    obtain ⟨h1, h2, h3⟩ := h
    simp only [h1, h2, h3, false_or, false_and, ne_eq, not_false_eq_true, true_and]
    unfold Ctx.invalidDirectiveValue
    cases hv : d.value with
    | none => simp
    | some v =>
      cases hk : d.kind <;> first
        | exact absurd hk h1
        | exact absurd hk h2
        | exact absurd hk h3
        | (simp only [Option.some.injEq, exists_eq_left', reduceCtorEq, not_false_eq_true,
            not_true_eq_false, false_and, true_and]; exact isNone_iff_notSingle v)
        | simp

/-- The code for an illegal attribute of a host element (svelte-window.attributes,
    svelte-document.attributes, svelte-body.attributes). -/
def illegalCode (e : Element) : Code :=
  if e.form = .special .body then .svelte_body_illegal_attribute else .illegal_element_attribute

/-- **All errors, of any code**, that the rules of elements give for a `svelte:window`,
    `svelte:document`, `svelte:body` or `svelte:boundary` in a fragment of the kind `kind`. -/
inductive SpecialError (kind : FragKind) (e : Element) : Diagnostic → Prop where
  /-- svelte-window.attributes, svelte-document.attributes, svelte-body.attributes -/
  | illegal : HostElement e → HasIllegalAttribute e →
      SpecialError kind e (diag (illegalCode e) e.span)
  /-- svelte-window.no-content, svelte-document.no-content, svelte-body.no-content -/
  | content : HostElement e → e.children ≠ [] →
      SpecialError kind e (diag .svelte_meta_invalid_content e.span)
  /-- svelte-window.placement, svelte-document.placement, svelte-body.placement -/
  | placement : HostElement e → kind ≠ .root →
      SpecialError kind e (diag .svelte_meta_invalid_placement e.span)
  /-- svelte-boundary.invalid-attribute -/
  | foreign : e.form = .special .boundary → HasForeignItem e →
      SpecialError kind e (diag .svelte_boundary_invalid_attribute e.span)
  /-- svelte-boundary.invalid-attribute-value -/
  | value : e.form = .special .boundary →
      (∃ a, .attribute a ∈ e.attributes ∧ ¬ SingleExpression a.value) →
      SpecialError kind e (diag .svelte_boundary_invalid_attribute_value e.span)
  /-- bind.early.missing-name, use.name.missing, legacy.on.early.missing-name and so on -/
  | directiveName {d : Directive} : .directive d ∈ e.attributes → d.name = "" →
      SpecialError kind e (diag .directive_missing_name d.span)
  /-- bind.early.text-value, use.value.invalid, legacy.on.early.value and so on -/
  | directiveValue {d : Directive} : .directive d ∈ e.attributes → BadDirectiveValue d →
      SpecialError kind e (diag .directive_invalid_value d.span)
  /-- style.modifier.invalid -/
  | styleModifier {d : Directive} : .directive d ∈ e.attributes → d.kind = .style →
      BadStyleModifiers d.modifiers →
      SpecialError kind e (diag .style_directive_invalid_modifier d.span)
  /-- legacy.let.early.placement -/
  | letPlacement : HostElement e → HasLet e →
      SpecialError kind e (diag .let_directive_invalid_placement e.span)

theorem not_warn {ign : List String} {code : Code} {sp : Span} {D : Diagnostic}
    (hs : D.severity = .error) (hc : code.severity = .warning) (h : D ∈ Ctx.warn ign code sp) :
    False := by
  obtain ⟨-, rfl⟩ := mem_warn.mp h
  unfold Diagnostic.severity diag at hs
  simp only at hs
  rw [hc] at hs; cases hs

theorem if_false_nil {α : Type} {b : Bool} {l : List α} (h : b = false) :
    (if b = true then l else []) = [] := by simp [h]

/-- **The errors of `svelte:window`, `svelte:document`, `svelte:body` and `svelte:boundary`, both
    directions, for every code and in every context** (svelte-window.directives-allowed,
    svelte-document.directives-allowed, svelte-body.directives-allowed,
    svelte-boundary.attributes-ok). -/
theorem special_errors (x : Ctx) (v : FragVisit) (ign : List String) (e : Element)
    (hf : HostElement e ∨ e.form = .special .boundary) {D : Diagnostic}
    (hs : D.severity = .error) : D ∈ x.elementDiags v ign e ↔ SpecialError v.kind e D := by
  have hr : Ctx.isRegularLike e = false := by
    rcases hf with (h | h | h) | h <;> simp only [Ctx.isRegularLike, h] <;> rfl
  have hc : Ctx.isComponentLike e = false := by
    rcases hf with (h | h | h) | h <;> simp only [Ctx.isComponentLike, h] <;> rfl
  have hcf : Ctx.isComponentForm e.form = false := hc
  have ht : Ctx.isTitleElement v.ancestors e = false := by
    rcases hf with (h | h | h) | h <;> simp only [Ctx.isTitleElement, h] <;> rfl
  have hsl : Ctx.isSlotElement v.ancestors e = false := by
    rcases hf with (h | h | h) | h <;> simp only [Ctx.isSlotElement, h] <;> rfl
  have hreg : (e.form == .regular) = false := by
    rcases hf with (h | h | h) | h <;> simp only [h] <;> rfl
  have hel : (e.form == .special .element) = false := by
    rcases hf with (h | h | h) | h <;> simp only [h] <;> rfl
  have hco : (e.form == .component) = false := by
    rcases hf with (h | h | h) | h <;> simp only [h] <;> rfl
  have hsc : (e.form == .special .component) = false := by
    rcases hf with (h | h | h) | h <;> simp only [h] <;> rfl
  have hse : (e.form == .special .self) = false := by
    rcases hf with (h | h | h) | h <;> simp only [h] <;> rfl
  have hfr : (e.form == .special .fragment) = false := by
    rcases hf with (h | h | h) | h <;> simp only [h] <;> rfl
  have hroot : (v.kind == .root) = true ↔ v.kind = .root := by
    cases v.kind <;> constructor <;> intro h <;> first | rfl | cases h
  have hbn : ∀ h : HostElement e, ¬ e.form = .special .boundary := by
    rintro (h | h | h) h' <;> rw [h] at h' <;> cases h'
  -- the rules of Annex B
  have hleg : D ∈ x.legacyElementDiags v ign e ↔
      HostElement e ∧ HasLet e ∧ D = diag .let_directive_invalid_placement e.span := by
    unfold Ctx.legacyElementDiags
    simp only [hsl, hcf, hreg, hel, hco, hsc, hse, hfr, Bool.not_false, ite_true, Bool.or_self,
      Bool.false_and, bne, List.nil_append, List.append_nil, Bool.false_eq_true, ite_false]
    rw [mem_ite, Bool.and_eq_true, host_iff]
    exact ⟨fun h => ⟨h.1.2, (hasLet_iff e).mp h.1.1, h.2⟩,
      fun h => ⟨⟨(hasLet_iff e).mpr h.2.1, h.1⟩, h.2.2⟩⟩
  unfold Ctx.elementDiags
  dsimp only
  simp only [hr, hc, ht, hreg, Bool.and_false, Bool.false_and, Bool.or_self,
    Bool.false_eq_true, ite_false, List.append_nil, List.nil_append]
  constructor
  · intro hd
    rcases List.mem_append.mp hd with hd | hd
    rotate_left
    · obtain ⟨h1, h2, rfl⟩ := hleg.mp hd; exact .letPlacement h1 h2
    rcases List.mem_append.mp hd with hd | hd
    rotate_left
    · obtain ⟨d, hdm, ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨-, h, -⟩⟩ := (mem_directiveDiags_iff e D).mp hd
      · exact .directiveName hdm h
      · exact .directiveValue hdm ((badDirectiveValue_iff d).mp h)
      · rw [← isRegularLike_iff, hr] at h; cases h
    rcases List.mem_append.mp hd with hd | hd
    rotate_left
    · -- the rules for attribute values give one warning at most
      obtain ⟨a, -, h⟩ := List.mem_flatMap.mp hd
      split at h
      · split at h
        · split at h
          · exact (not_warn hs rfl h).elim
          · cases h
        · cases h
      · cases h
    rcases List.mem_append.mp hd with hd | hd
    rotate_left
    · obtain ⟨d, hdm, h⟩ := List.mem_filterMap.mp hd
      split at h
      · rename_i hc
        cases h
        rw [Bool.and_eq_true, kind_beq, styleTest_iff] at hc
        exact .styleModifier (mem_dirs.mp hdm) hc.1 hc.2
      · cases h
    rcases List.mem_append.mp hd with hd | hd
    · rcases hf with (h | h | h) | h
      · rw [h] at hd
        rcases List.mem_append.mp hd with hd | hd
        · obtain ⟨hi, rfl⟩ := mem_ite.mp hd
          have := SpecialError.illegal (kind := v.kind) (.inl h) ((illegalAttribute_iff
            (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)).mp hi)
          simpa [illegalCode, h] using this
        · obtain ⟨hi, rfl⟩ := mem_ite'.mp hd
          exact .content (.inl h) (by simpa using hi)
      · rw [h] at hd
        rcases List.mem_append.mp hd with hd | hd
        · obtain ⟨hi, rfl⟩ := mem_ite.mp hd
          have := SpecialError.illegal (kind := v.kind) (.inr (.inl h)) ((illegalAttribute_iff
            (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)).mp hi)
          simpa [illegalCode, h] using this
        · obtain ⟨hi, rfl⟩ := mem_ite'.mp hd
          exact .content (.inr (.inl h)) (by simpa using hi)
      · rw [h] at hd
        rcases List.mem_append.mp hd with hd | hd
        · obtain ⟨hi, rfl⟩ := mem_ite.mp hd
          have := SpecialError.illegal (kind := v.kind) (.inr (.inr h)) ((illegalAttribute_iff
            (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)).mp hi)
          simpa [illegalCode, h] using this
        · obtain ⟨hi, rfl⟩ := mem_ite'.mp hd
          exact .content (.inr (.inr h)) (by simpa using hi)
      · rw [h] at hd
        rcases List.mem_append.mp hd with hd | hd
        · obtain ⟨hi, rfl⟩ := mem_ite.mp hd
          exact .foreign h ((foreign_iff (fun _ => rfl)
            (fun i hi => by cases i <;> first | rfl | exact absurd rfl (hi _))).mp hi)
        · obtain ⟨hi, rfl⟩ := mem_ite.mp hd
          exact .value h ((badValue_iff e).mp hi)
    · rcases hf with h' | h
      · rcases id h' with h | h | h <;> rw [h] at hd <;>
          (obtain ⟨hi, rfl⟩ := mem_ite'.mp hd
           exact .placement h' (fun hk => hi (hroot.mpr hk)))
      · rw [h] at hd; cases hd
  · intro h
    cases h with
    | illegal hh hi =>
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ ?_))))
      rcases hh with h | h | h <;> rw [h] <;> refine List.mem_append_left _ (mem_ite.mpr
        ⟨(illegalAttribute_iff (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
          (fun _ _ => rfl)).mpr hi, ?_⟩) <;> simp [illegalCode, h]
    | content hh hi =>
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ ?_))))
      rcases hh with h | h | h <;> rw [h] <;>
        exact List.mem_append_right _ (mem_ite'.mpr ⟨by simpa using hi, rfl⟩)
    | placement hh hi =>
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _ ?_))))
      rcases hh with h | h | h <;> rw [h] <;> exact mem_ite'.mpr ⟨fun h => hi (hroot.mp h), rfl⟩
    | foreign h hi =>
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ ?_))))
      rw [h]
      exact List.mem_append_left _ (mem_ite.mpr ⟨(foreign_iff (fun _ => rfl)
        (fun i hi => by cases i <;> first | rfl | exact absurd rfl (hi _))).mpr hi, rfl⟩)
    | value h hi =>
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ ?_))))
      rw [h]
      exact List.mem_append_right _ (mem_ite.mpr ⟨(badValue_iff e).mpr hi, rfl⟩)
    | directiveName hd h =>
      exact List.mem_append_left _ (List.mem_append_right _
        ((mem_directiveDiags_iff e _).mpr ⟨_, hd, .inl ⟨h, rfl⟩⟩))
    | directiveValue hd h =>
      exact List.mem_append_left _ (List.mem_append_right _
        ((mem_directiveDiags_iff e _).mpr ⟨_, hd, .inr (.inl ⟨(badDirectiveValue_iff _).mpr h, rfl⟩)⟩))
    | styleModifier hd hk h =>
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_filterMap.mpr ⟨_, mem_dirs.mpr hd, ?_⟩))))
      rw [ite_eq_left' (by rw [Bool.and_eq_true, kind_beq, styleTest_iff]; exact ⟨hk, h⟩)]
    | letPlacement h1 h2 => exact List.mem_append_right _ (hleg.mpr ⟨h1, h2, rfl⟩)

/-! ## The accepted items -/

/-- An item that `svelte:window`, `svelte:document` and `svelte:body` accept: an event attribute, an
    attachment, or a `bind:`, `use:` or legacy `on:` directive (any modifiers) with a name and a
    value of the form that its own clause gives (svelte-window.event-attributes-allowed,
    svelte-window.directives-allowed, svelte-document.directives-allowed,
    svelte-body.directives-allowed). -/
inductive HostItem : AttrItem → Prop where
  | event {a : Attribute} : EventAttribute a → HostItem (.attribute a)
  | attach {ex : Js} {sp : Span} : HostItem (.attach ex sp)
  | use {d : Directive} : d.kind = .use → d.name ≠ "" →
      (∀ v, d.value = some v → SingleExpression v) → HostItem (.directive d)
  | on {d : Directive} : d.kind = .on → d.name ≠ "" →
      (∀ v, d.value = some v → ¬ ContainsText v) → HostItem (.directive d)
  | bind {d : Directive} : d.kind = .bind → d.name ≠ "" →
      (∀ v, d.value = some v → ¬ ContainsText v) → HostItem (.directive d)

/-- An item that a boundary accepts (svelte-boundary.attributes-ok). -/
def BoundaryItem (i : AttrItem) : Prop :=
  ∃ a, i = .attribute a ∧ BoundaryName a.name ∧ SingleExpression a.value

/-- **svelte-window.event-attributes-allowed**, the attribute: any name that starts with `on` (also
    `on` itself, and `onkeydowncapture`), with a value written `{ex}`, `"{ex}"`, `'{ex}'` or as a
    shorthand, is an event attribute, so it is not an illegal attribute. -/
theorem event_attribute_accepted (rest : List Char) (nsp sp : Span) (ex : Js) :
    (∀ shorthand vsp, HostItem (.attribute
      ⟨String.ofList ('o' :: 'n' :: rest), nsp, .expression ex shorthand vsp, sp⟩)) ∧
    ∀ q vsp, HostItem (.attribute
      ⟨String.ofList ('o' :: 'n' :: rest), nsp, .chunks q [.expression ex vsp], sp⟩) :=
  ⟨fun _ _ => .event ⟨⟨rest, String.toList_ofList⟩, ex, _, rfl⟩,
    fun _ _ => .event ⟨⟨rest, String.toList_ofList⟩, ex, _, rfl⟩⟩

theorem hostItem_noError {kind : FragKind} {e : Element} (hf : HostElement e)
    (hk : kind = .root) (hch : e.children = []) (hi : ∀ i ∈ e.attributes, HostItem i)
    (D : Diagnostic) : ¬ SpecialError kind e D := by
  have hbn : ¬ e.form = .special .boundary := by
    intro h'; rcases hf with h | h | h <;> rw [h] at h' <;> cases h'
  intro h
  cases h with
  | illegal _ h =>
    rcases h with ⟨ex, sp, h⟩ | ⟨a, ha, h⟩
    · have := hi _ h; cases this
    · have := hi _ ha
      cases this with
      | event h' => exact h h'
  | content _ h => exact h hch
  | placement _ h => exact h hk
  | foreign h _ => exact hbn h
  | value h _ => exact hbn h
  | directiveName hd h =>
    cases hi _ hd with
    | use _ hn _ | on _ hn _ | bind _ hn _ => exact hn h
  | directiveValue hd h =>
    obtain ⟨v, hv, ⟨hk', ht⟩ | ⟨h1, h2, h3, h4, hns⟩⟩ := h
    · cases hi _ hd with
      | use hk _ _ => rcases hk' with h | h | h <;> rw [hk] at h <;> cases h
      | on _ _ hv' => exact hv' v hv ht
      | bind _ _ hv' => exact hv' v hv ht
    · cases hi _ hd with
      | use _ _ hv' => exact hns (hv' v hv)
      | on hk => exact h2 hk
      | bind hk => exact h1 hk
  | styleModifier hd hk' _ =>
    cases hi _ hd with
    | use hk _ _ | on hk _ _ | bind hk _ _ => rw [hk] at hk'; cases hk'
  | letPlacement _ h =>
    obtain ⟨d, hd, hk'⟩ := h
    cases hi _ hd with
    | use hk _ _ | on hk _ _ | bind hk _ _ => rw [hk] at hk'; cases hk'

/-- **svelte-window.event-attributes-allowed, svelte-window.directives-allowed,
    svelte-document.directives-allowed, svelte-body.directives-allowed, the rules of the element**:
    a top-level `svelte:window`, `svelte:document` or `svelte:body` without content whose start tag
    has any number of the accepted items, in any order, gets no error of any code from the rules of
    elements, whatever the component around it is. The remaining rules about these items are those
    of the binding expressions and names (sec-bindings) and of the names of the attributes
    (attr.duplicate): `host_check`. -/
theorem host_items_ok (x : Ctx) (v : FragVisit) (hv : v.kind = .root) (ign : List String)
    (e : Element) (hf : HostElement e) (hch : e.children = [])
    (hi : ∀ i ∈ e.attributes, HostItem i) :
    ∀ D ∈ x.elementDiags v ign e, D.severity ≠ .error := fun D hD hs =>
  hostItem_noError hf hv hch hi D ((special_errors x v ign e (.inl hf) hs).mp hD)

theorem boundaryItem_noError {kind : FragKind} {e : Element} (hf : e.form = .special .boundary)
    (hi : ∀ i ∈ e.attributes, BoundaryItem i) (D : Diagnostic) : ¬ SpecialError kind e D := by
  have hh : ¬ HostElement e := by
    rintro (h | h | h) <;> rw [hf] at h <;> cases h
  have hd : ∀ d, .directive d ∉ e.attributes := fun d h => by
    obtain ⟨a, h, -⟩ := hi _ h; cases h
  intro h
  cases h with
  | illegal h | content h | placement h | letPlacement h => exact hh h
  | directiveName h | directiveValue h | styleModifier h => exact hd _ h
  | value _ h =>
    obtain ⟨a, ha, h⟩ := h
    obtain ⟨a', h', -, hs⟩ := hi _ ha
    cases h'; exact h hs
  | foreign _ h =>
    rcases h with ⟨ex, sp, h⟩ | ⟨d, h⟩ | ⟨ex, sp, h⟩ | ⟨a, ha, h⟩
    · obtain ⟨a, h, -⟩ := hi _ h; cases h
    · exact hd _ h
    · obtain ⟨a, h, -⟩ := hi _ h; cases h
    · obtain ⟨a', h', hn, -⟩ := hi _ ha
      cases h'; exact h hn

/-- **svelte-boundary.attributes-ok, the rules of the element**: a boundary whose items are
    attributes named `onerror`, `failed` or `pending`, each with a single expression value (or that
    has no items), gets no error of any code from the rules of elements, whatever its content is and
    wherever it is. -/
theorem boundary_items_ok (x : Ctx) (v : FragVisit) (ign : List String) (e : Element)
    (hf : e.form = .special .boundary) (hi : ∀ i ∈ e.attributes, BoundaryItem i) :
    ∀ D ∈ x.elementDiags v ign e, D.severity ≠ .error := fun D hD hs =>
  boundaryItem_noError hf hi D ((special_errors x v ign e (.inr hf) hs).mp hD)

/-! ## `bind:this` next to the `this` attribute -/

/-- **svelte-element.bind-this-ok, the rules of the element**: writing a `bind:this` directive
    anywhere in the start tag of a `svelte:element`, before or after its `this` attribute, changes
    no error and no warning of the rules of elements: `bind:this` is not taken for the `this`
    attribute, and the `this` attribute stays the first attribute of that name. In every context,
    for every value of the directive that is one expression chunk (or none). -/
theorem bind_this_adds_nothing (x : Ctx) (v : FragVisit) (ign : List String) (e : Element)
    (hf : e.form = .special .element) (l r : List AttrItem) (d : Directive) (hk : d.kind = .bind)
    (hn : d.name = "this") (hv : ∀ v, d.value = some v → ¬ ContainsText v) :
    x.elementDiags v ign (withItems e (l ++ .directive d :: r)) =
      x.elementDiags v ign (withItems e (l ++ r)) := by
  have ho : (withItems e (l ++ .directive d :: r)).attributes = l ++ .directive d :: r := rfl
  have hn' : (withItems e (l ++ r)).attributes = l ++ r := rfl
  have h1 : ∀ i, (withItems e i).form = .special .element := fun _ => hf
  have h2 : ∀ i, (withItems e i).span = e.span := fun _ => rfl
  have h3 : ∀ i, (withItems e i).children = e.children := fun _ => rfl
  have h4 : ∀ i, (withItems e i).name = e.name := fun _ => rfl
  have h5 : ∀ i, Ctx.isTitleElement v.ancestors (withItems e i) = false := fun _ => by
    simp only [Ctx.isTitleElement, h1]; rfl
  have h6 : ∀ i, Ctx.isComponentLike (withItems e i) = false := fun _ => by
    simp only [Ctx.isComponentLike, h1]; rfl
  have h7 : ∀ i, Ctx.isRegularLike (withItems e i) = true := fun _ => by
    simp only [Ctx.isRegularLike, h1]; rfl
  have h9 : ∀ i, Ctx.isSlotElement v.ancestors (withItems e i) = false := fun _ => by
    simp only [Ctx.isSlotElement, h1]; rfl
  have h8 : Ctx.thisAttribute? (withItems e (l ++ .directive d :: r)) =
      Ctx.thisAttribute? (withItems e (l ++ r)) := by
    unfold Ctx.thisAttribute?
    rw [ho, hn', filterMap_skip _ rfl]; rfl
  have hdir : Ctx.directiveDiags (withItems e (l ++ .directive d :: r)) =
      Ctx.directiveDiags (withItems e (l ++ r)) := by
    have hbad : Ctx.invalidDirectiveValue d = false := by
      rw [← Bool.not_eq_true, badDirectiveValue_iff]
      rintro ⟨w, hw, ⟨-, h⟩ | ⟨h, -⟩⟩
      · exact hv w hw h
      · exact h hk
    have hon : (d.kind == .on) = false := by rw [hk]; rfl
    have hem : d.name.isEmpty = false := by rw [hn]; decide +kernel
    unfold Ctx.directiveDiags
    rw [ho, hn', List.flatMap_append, List.flatMap_append, List.flatMap_cons]
    simp only [hbad, hon, hem, Bool.false_and, Bool.false_eq_true, ite_false, List.append_nil,
      List.nil_append]
    rfl
  have hval : ∀ n, Ctx.attrValueOf (l ++ .directive d :: r) n = Ctx.attrValueOf (l ++ r) n :=
    fun _ => findSome_skip _ rfl
  have hnames : attrNames (l ++ .directive d :: r) = attrNames (l ++ r) := by
    simp [attrNames, List.filterMap_append]
  have hleg : x.legacyElementDiags v ign (withItems e (l ++ .directive d :: r)) =
      x.legacyElementDiags v ign (withItems e (l ++ r)) := by
    have hcf : Ctx.isComponentForm (.special .element) = false := rfl
    have hw : ((ElementForm.special .element) == .special .window ||
        (ElementForm.special .element) == .special .document ||
        (ElementForm.special .element) == .special .body) = false := rfl
    have hfr : ((ElementForm.special .element) == .special .fragment) = false := rfl
    unfold Ctx.legacyElementDiags
    simp only [ho, hn', h1, h2, h3, h4, h9, hval, hnames, hcf, hw, hfr, bne, Bool.not_false, ite_true,
      Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false]
  unfold Ctx.elementDiags
  dsimp only
  rw [hdir, hleg]
  simp only [ho, hn', h1, h2, h3, h4, h5, h6, h7, h8]
  rw [filterMap_skip (α := Attribute) _ rfl]
  rw [filter_skip rfl (fun d => d.kind == .transition) (by rw [hk]; rfl),
    filter_skip rfl (fun d => d.kind == .in_) (by rw [hk]; rfl),
    filter_skip rfl (fun d => d.kind == .out) (by rw [hk]; rfl),
    filter_skip rfl (fun d => d.kind == .animate) (by rw [hk]; rfl)]
  have hst : ∀ g : AttrItem → Option Directive, g (.directive d) = some d →
      ((l ++ .directive d :: r).filterMap g).filterMap (fun d =>
        if (d.kind == .style && (decide (d.modifiers.length > 1) ||
          d.modifiers.any (· != "important"))) = true then
          some (diag .style_directive_invalid_modifier d.span) else none) =
      ((l ++ r).filterMap g).filterMap (fun d =>
        if (d.kind == .style && (decide (d.modifiers.length > 1) ||
          d.modifiers.any (· != "important"))) = true then
          some (diag .style_directive_invalid_modifier d.span) else none) := by
    intro g hg
    rw [List.filterMap_filterMap, List.filterMap_filterMap]
    refine filterMap_skip _ ?_
    simp only [hg, Option.bind_some, hk]; rfl
  have hdep : ∀ g : AttrItem → Option Directive, g (.directive d) = some d →
      ((l ++ .directive d :: r).filterMap g).flatMap (fun d =>
        if (d.kind == .on) = true then Ctx.warn ign .event_directive_deprecated d.span else []) =
      ((l ++ r).filterMap g).flatMap (fun d =>
        if (d.kind == .on) = true then Ctx.warn ign .event_directive_deprecated d.span else []) := by
    intro g hg
    have hon : (d.kind == .on) = false := by rw [hk]; rfl
    simp [List.filterMap_append, hg, hon]
  rw [hst _ rfl, hdep _ rfl]
  rfl

/-- **svelte-element.bind-this-ok, attr.duplicate**: neither an attribute named `this` nor a
    `bind:this` directive is compared with the other items of the start tag, so the `this`
    attribute and `bind:this` are not an `attribute_duplicate`, in both orders, whatever the other
    items are. -/
theorem bind_this_no_duplicate (l m r : List AttrItem) (a : Attribute) (d : Directive)
    (ha : a.name = "this") (hk : d.kind = .bind) (hn : d.name = "this") :
    (l ++ .attribute a :: m ++ .directive d :: r).filterMap Ctx.attrKey =
        (l ++ m ++ r).filterMap Ctx.attrKey ∧
      (l ++ .directive d :: m ++ .attribute a :: r).filterMap Ctx.attrKey =
        (l ++ m ++ r).filterMap Ctx.attrKey := by
  have h1 : Ctx.attrKey (.attribute a) = none := by simp [Ctx.attrKey, ha]
  have h2 : Ctx.attrKey (.directive d) = none := by simp [Ctx.attrKey, hk, hn]
  constructor <;> simp [List.filterMap_append, h1, h2]

/-! ## The names of the bindings (the rules of `check-codes`) -/

/-- **svelte-window.directives-allowed, `bind:`**: ValidateBindTarget rejects none of the binding
    names of the table of sec-createwindowbinding, and not `this`, on a `svelte:window`
    (sec-validatebindtarget; `check-codes` runs this rule, not `check`). -/
theorem window_binding_names (d : Directive) (e : Element)
    (h : d.name ∈ ["innerWidth", "innerHeight", "outerWidth", "outerHeight", "scrollX", "scrollY",
      "online", "devicePixelRatio", "this"]) :
    XCtx.validateBindTarget d e "svelte:window" = none := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h <;> simp [XCtx.validateBindTarget, h, bindTable]

/-- **svelte-document.directives-allowed, `bind:`**: the same for `svelte:document` and its binding
    names. -/
theorem document_binding_names (d : Directive) (e : Element)
    (h : d.name ∈ ["activeElement", "fullscreenElement", "pointerLockElement", "visibilityState",
      "this"]) :
    XCtx.validateBindTarget d e "svelte:document" = none := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h <;> simp [XCtx.validateBindTarget, h, bindTable]

/-! ## The whole of `check`, on a component whose template is the element -/

/-- The names of the references that a directive itself makes, outside its expressions
    (sec-identifier-resolution): the first segment of the name of a `use:`, `transition:`, `in:`,
    `out:` or `animate:` directive, and the name of a shorthand `bind:`, `class:` or `style:`. -/
def RefersTo (d : Directive) (n : String) : Prop :=
  ((d.kind = .use ∨ d.kind = .transition ∨ d.kind = .in_ ∨ d.kind = .out ∨ d.kind = .animate) ∧
    n = firstSegment d.name) ∨
  ((d.kind = .bind ∨ d.kind = .class_ ∨ d.kind = .style) ∧ d.value = none ∧ n = d.name)

/-- An element without content whose expressions and names no rule about JavaScript rejects
    (`PlainExpr`, `PlainName`: chapters 03, 04 and 08), without two items of the same name
    (attr.duplicate). Nothing is assumed about which items it has. -/
structure PlainTag (syn : JsSyntax) (st : JsStatic) (e : Element) : Prop where
  children : e.children = []
  exprs : ∀ i ∈ e.attributes, ∀ f ∈ attrFrags [] [] i, PlainExpr syn st f.js
  names : ∀ d, .directive d ∈ e.attributes → ∀ n, RefersTo d n → PlainName n
  arrows : ∀ d, .directive d ∈ e.attributes → d.kind = .bind → NoArrowAwait syn st d
  tag : e.form = .component → PlainName (firstSegment e.name)
  lets : Ctx.frameDuplicates (contentFrame st e.form e.attributes []) = []
  attrs : Ctx.laterDuplicates (e.attributes.filterMap Ctx.attrKey) = []

section
variable {syn : JsSyntax} {st : JsStatic} (o : CheckOptions) {p : Site} {src : String} {ts : Bool}
  {e : Element}

theorem tag_frag (he : PlainTag syn st e) (hp : p.Plain syn st src) {f : FragOcc}
    (hocc : f ∈ fragOccs st (p.component src ts e)) :
    PlainExpr syn st f.js ∧ (∀ n, resolve f.env n = none) ∧ f.role ≠ .declaration ∧
      f.place ≠ .moduleScript := by
  have h0 : fragOccs st (p.component src ts e) = (fragVisits st (p.component src ts e)).flatMap
      (fun v => v.nodes.flatMap (nodeFrags st v.env v.ancestors)) := rfl
  obtain ⟨v, hv, hf⟩ := List.mem_flatMap.mp (h0 ▸ hocc)
  clear h0
  cases site_visit he.children hv with
  | element _ hn _ hr _ =>
    rw [hn, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hf
    obtain ⟨i, hi, hf⟩ := List.mem_flatMap.mp hf
    obtain ⟨⟨g, hg, hj⟩, henv, hrole⟩ := attrFrags_js hf
    refine ⟨hj ▸ he.exprs i hi g hg, by rw [henv]; exact hr, hrole, ?_⟩
    cases i with
    | «attribute» a => obtain ⟨x, _, rfl⟩ := List.mem_map.mp hf; intro h; cases h
    | spread a s => cases List.mem_singleton.mp hf; intro h; cases h
    | attach a s => cases List.mem_singleton.mp hf; intro h; cases h
    | directive d =>
      unfold attrFrags at hf
      dsimp only at hf
      split at hf
      · cases hf
      · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hf
        intro h; cases h
  | content hn => rw [hn] at hf; cases hf
  | block hs _ hn hr _ =>
    subst hs
    rw [hn] at hf
    cases List.mem_singleton.mp hf
    exact ⟨hp.1, hr, (by intro h; cases h), by intro h; cases h⟩

theorem tag_ref (he : PlainTag syn st e) (hp : p.Plain syn st src) {r : RefOcc}
    (hr : r ∈ refOccs syn st (p.component src ts e)) : PlainName r.name ∧ r.binding = none := by
  unfold refOccs at hr
  dsimp only at hr
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨f, hf, hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨h1, h2, _, h4⟩ := tag_frag he hp hf
    have : ¬ (f.place == .moduleScript) = true := by
      intro h; apply h4; revert h; cases f.place <;> intro h <;> first | rfl | cases h
    rw [ite_eq_right this] at hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    exact ⟨h1.names x hx, h2 _⟩
  · obtain ⟨v, hv, hr⟩ := List.mem_flatMap.mp hr
    cases site_visit he.children hv with
    | content hn => rw [nameRefs, hn] at hr; cases hr
    | block _ _ hn => rw [nameRefs, hn] at hr; cases hr
    | element _ hn _ hres _ =>
      rw [nameRefs, hn] at hr
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hr
      rcases hr with hr | hr
      · split at hr
        · rename_i hc
          cases List.mem_singleton.mp hr
          exact ⟨he.tag ((form_beq _ _).mp hc), hres _⟩
        · cases hr
      · obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
        cases i with
        | directive d =>
          have hnm := he.names d hi
          have short : ∀ {q : RefOcc}, r ∈ (if d.value.isNone = true then [q] else []) →
              d.value = none ∧ r = q := by
            intro q h
            split at h
            · rename_i hv; exact ⟨by simpa using hv, List.mem_singleton.mp h⟩
            · cases h
          cases hk : d.kind <;> simp only [hk] at hr
          case on | let_ => cases hr
          case use | transition | in_ | out | animate =>
            cases List.mem_singleton.mp hr
            exact ⟨hnm _ (.inl ⟨by simp [hk], rfl⟩), hres _⟩
          case bind | class_ | style =>
            obtain ⟨hv, rfl⟩ := short hr
            exact ⟨hnm _ (.inr ⟨by simp [hk], hv, rfl⟩), hres _⟩
        | _ => cases hr

/-- A component whose template is one plain element is calm. -/
theorem tag_calm (he : PlainTag syn st e) (hp : p.Plain syn st src) :
    Calm syn st (p.component src ts e) where
  scripts := rfl
  styles := rfl
  options := rfl
  names r hr := (tag_ref he hp hr).1
  assigned r hr _ := (tag_ref he hp hr).2
  declared f hf := (tag_frag he hp hf).1.declared
  once f hf := (tag_frag he hp hf).1.once
  await f hf := (tag_frag he hp hf).1.await
  classes f hf := (tag_frag he hp hf).1.classes
  labels f hf := (tag_frag he hp hf).1.labels
  roles f hf := (tag_frag he hp hf).2.2.1
  root := by cases p <;> (intro b hb; cases hb)
  arrows v hv e' hn d hd := by
    cases site_visit he.children hv with
    | content h => rw [h] at hn; cases hn
    | block _ _ h => rw [h] at hn; cases List.mem_singleton.mp hn
    | element _ h => rw [h] at hn; cases List.mem_singleton.mp hn; exact he.arrows d hd
  frames v hv fr hfr := by
    cases site_visit he.children hv with
    | content _ h => rw [h fr hfr]; exact he.lets
    | block _ _ _ _ h => unfold Ctx.frameDuplicates; rw [h fr hfr]; rfl
    | element _ _ _ _ h => unfold Ctx.frameDuplicates; rw [h fr hfr]; rfl
  contexts v hv b hn := by
    cases site_visit he.children hv with
    | content h => rw [h] at hn; cases hn
    | block _ _ h => rw [h] at hn; cases List.mem_singleton.mp hn
    | element _ h => rw [h] at hn; cases List.mem_singleton.mp hn
  renders v hv t hn := by
    cases site_visit he.children hv with
    | content h => rw [h] at hn; cases hn
    | block _ _ h => rw [h] at hn; cases List.mem_singleton.mp hn
    | element _ h => rw [h] at hn; cases List.mem_singleton.mp hn
  attributes v hv e' hn := by
    cases site_visit he.children hv with
    | content h => rw [h] at hn; cases hn
    | block _ _ h => rw [h] at hn; cases List.mem_singleton.mp hn
    | element _ h => rw [h] at hn; cases List.mem_singleton.mp hn; exact he.attrs
end

/-- The two syntaxes for event handlers are not mixed (event.early.mixed): if the element is a
    regular element or `svelte:element`, it does not have both an event attribute and an `on:`
    directive. `svelte:window`, `svelte:document` and `svelte:body` may have both. -/
def NotMixed (e : Element) : Prop :=
  RegularLike e → (∀ a, .attribute a ∈ e.attributes → ¬ EventAttribute a) ∨
    ∀ d, .directive d ∈ e.attributes → d.kind ≠ .on

section
variable (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) {p : Site} {src : String} {ts : Bool}
  {e : Element}

/-- The rules of the whole template report nothing for one element. -/
theorem tag_wide (hch : e.children = []) (hm : NotMixed e) (hopt : e.form ≠ .options) :
    (mkCtx syn st o (p.component src ts e)).checkComponentWide = [] := by
  have hel : ∀ f : Node → Option Element, (f (.element e) = some e) →
      (∀ b, f (.ifBlock b) = none) →
      (mkCtx syn st o (p.component src ts e)).visits.flatMap (fun v => v.nodes.filterMap f) = [e] := by
    intro f h1 h2
    obtain ⟨form, name, nsp, attrs, children, ending, sp⟩ := e
    cases hch
    cases p with
    | top =>
      change ([[.element _], []] : List (List Node)).flatMap (fun l => l.filterMap f) = _
      simp [h1]
    | inIf t b s =>
      change ([[.ifBlock _], [.element _], []] : List (List Node)).flatMap (fun l => l.filterMap f) = _
      simp [h1, h2]
  have hdrop : ∀ q : Element → Bool, ([e].filter q).drop 1 = [] := by
    intro q; cases h : q e <;> simp [h]
  unfold Ctx.checkComponentWide
  dsimp only
  rw [hel _ rfl (fun _ => rfl)]
  have ho : (mkCtx syn st o (p.component src ts e)).c.options = [] := rfl
  have hmix : ∀ (f : AttrItem → Bool) (g : AttrItem → Option Span),
      (∀ a, f (.attribute a) = Ctx.isEventAttribute a) →
      (∀ i, (∀ a, i ≠ .attribute a) → f i = false) →
      (∀ d, g (.directive d) = if (d.kind == .on) = true then some d.span else none) →
      (∀ i, (∀ d, i ≠ .directive d) → g i = none) →
      (if ([e].filter Ctx.isRegularLike).any (fun e => e.attributes.any f) = true then
        ((([e].filter Ctx.isRegularLike).flatMap (fun e => e.attributes.filterMap g)).take 1).map
          (diag .mixed_event_handler_syntaxes) else []) = [] := by
    intro f g h1 h2 h3 h4
    cases hr : Ctx.isRegularLike e with
    | false => simp [hr]
    | true =>
      rcases hm ((isRegularLike_iff e).mp hr) with h | h
      · refine ite_eq_right ?_
        intro ha
        obtain ⟨e', he', ha⟩ := List.any_eq_true.mp ha
        cases List.mem_singleton.mp (List.mem_filter.mp he').1
        obtain ⟨i, hi, ha⟩ := List.any_eq_true.mp ha
        cases i with
        | «attribute» a => rw [h1] at ha; exact h a hi ((isEventAttribute_iff a).mp ha)
        | _ => rw [h2 _ (by intro a h; cases h)] at ha; cases ha
      · have hg : e.attributes.filterMap g = [] := by
          refine List.filterMap_eq_nil_iff.mpr fun i hi => ?_
          cases i with
          | directive d =>
            rw [h3, ite_eq_right]
            rw [kind_beq]; exact h d hi
          | _ => exact h4 _ (by intro a h; cases h)
        simp [hr, hg]
  simp only [ho, hdrop, List.nil_append, List.map_nil, List.filterMap_nil]
  exact hmix _ _ (fun _ => rfl) (fun i hi => by cases i <;> first | rfl | exact absurd rfl (hi _))
    (fun _ => rfl) (fun i hi => by cases i <;> first | rfl | exact absurd rfl (hi _))

theorem mem_fragmentDiags_one (x : Ctx) (v : FragVisit) (hv : v.nodes = [.element e])
    (D : Diagnostic) : D ∈ x.fragmentDiags v ↔ D ∈ x.elementDiags v (x.nodeIgnores v 0) e := by
  unfold Ctx.fragmentDiags
  dsimp only
  rw [hv]
  cases v.kind.isClause <;> simp [List.zipIdx]

/-- **The errors of `check` on a component whose template is one element** (plain in the sense of
    `PlainTag`) are the errors of the rules of that element and those of its binding expressions,
    and nothing else (sec-diagnostic-codes). The element is at the top level or in an if block. -/
theorem tag_check (he : PlainTag syn st e) (hp : p.Plain syn st src) (hm : NotMixed e)
    (hopt : e.form ≠ .options) {D : Diagnostic} (hs : D.severity = .error) :
    D ∈ check syn st o (p.component src ts e) ↔
      (∃ v ∈ fragVisits st (p.component src ts e), v.kind = p.kind ∧ v.ancestors = p.ancestors ∧
        D ∈ (mkCtx syn st o (p.component src ts e)).elementDiags v
          ((mkCtx syn st o (p.component src ts e)).nodeIgnores v 0) e) ∨
      D ∈ (mkCtx syn st o (p.component src ts e)).checkBinds := by
  constructor
  · intro h
    rcases calm_template o (tag_calm he hp) h with ⟨v, hv, h⟩ | h | h
    · cases site_visit he.children hv with
      | element h1 h2 h3 =>
        exact .inl ⟨v, hv, h1, h3, (mem_fragmentDiags_one _ v h2 D).mp h⟩
      | content h1 _ h3 =>
        unfold Ctx.fragmentDiags at h
        dsimp only at h
        rw [h1, h3] at h
        cases h
      | @block t b s h1 h2 h3 =>
        unfold Ctx.fragmentDiags at h
        dsimp only at h
        rw [h2, h3] at h
        simp only [List.zipIdx, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          FragKind.isClause] at h
        subst h1
        have : Ctx.spaceAfterBrace (mkCtx syn st o ((Site.inIf t b s).component src ts e)) b = false :=
          hp.2
        simp only [List.any_cons, List.any_nil, this, Bool.or_false, Bool.and_false] at h
        cases h
    · rw [tag_wide syn st o he.children hm hopt] at h; cases h
    · exact .inr h
  · intro h
    have hb : D ∈ (mkCtx syn st o (p.component src ts e)).base := by
      rcases h with ⟨v, hv, hk, -, h⟩ | h
      · have hf : D ∈ (mkCtx syn st o (p.component src ts e)).fragmentDiags v := by
          cases site_visit he.children hv with
          | element h1 h2 h3 => exact (mem_fragmentDiags_one _ v h2 D).mpr h
          | content _ _ h3 => rw [h3] at hk; cases p <;> cases hk
          | block h1 h2 => subst h1; rw [h2] at hk; cases hk
        have : D ∈ (mkCtx syn st o (p.component src ts e)).checkTemplate :=
          List.mem_append_left _ (List.mem_flatMap.mpr ⟨v, hv, hf⟩)
        simp only [Ctx.base, List.mem_append, this, true_or, or_true]
      · simp only [Ctx.base, List.mem_append, h, true_or, or_true]
    unfold check
    exact List.mem_filter.mpr ⟨List.mem_append_left _ hb, by simp [suppressed_error _ D hs]⟩

/-- Every occurrence of a `bind:` directive in the component is one of the element's, and no name
    resolves at it (sec-bind-directive, sec-identifier-resolution). -/
theorem tag_binds (hch : e.children = []) {b : Ctx.BindOcc}
    (hb : b ∈ (mkCtx syn st o (p.component src ts e)).binds) :
    .directive b.d ∈ e.attributes ∧ b.d.kind = .bind ∧ ∀ n, resolve b.env n = none := by
  unfold Ctx.binds at hb
  obtain ⟨v, hv, hb⟩ := List.mem_flatMap.mp hb
  obtain ⟨n, hn, hb⟩ := List.mem_flatMap.mp hb
  cases site_visit (st := st) (p := p) (src := src) (ts := ts) hch hv with
  | content h => rw [h] at hn; cases hn
  | block _ _ h => rw [h] at hn; cases List.mem_singleton.mp hn; cases hb
  | element _ h _ hr =>
    rw [h] at hn; cases List.mem_singleton.mp hn
    obtain ⟨i, hi, hb⟩ := List.mem_filterMap.mp hb
    cases i with
    | directive d =>
      dsimp only at hb
      split at hb
      · rename_i hk; cases hb; exact ⟨hi, (kind_beq _ _).mp hk, hr⟩
      · cases hb
    | _ => cases hb

/-- A binding expression that sec-bind-directive-early-errors accepts in a component without
    declarations: a member expression whose chain starts with an identifier (`bind:innerWidth={o.w}`),
    a function binding (`bind:innerWidth={get, set}`, except for `group`), or, for `bind:this`, an
    identifier too (bind.early.expression, bind.early.unresolved, bind.early.function-arity). -/
def TargetOk (syn : JsSyntax) (st : JsStatic) (d : Directive) : Prop :=
  ∃ ex, d.value.bind (·.singleExpression?) = some ex ∧
    ((d.name = "this" ∧ ∃ n, syn.shape (eraseTs syn ex) = .identifier n) ∨
     (∃ a b c, syn.shape (eraseTs syn ex) = .member a b c ∧
       Ctx.memberRoot ⟨syn, st, {}, default, .runes, [], [], [], []⟩ (eraseTs syn ex) ≠ none) ∨
     (d.name ≠ "group" ∧ ∃ f g, syn.shape (eraseTs syn ex) = .sequence [f, g]))

theorem tag_checkBinds (hch : e.children = [])
    (hb : ∀ d, .directive d ∈ e.attributes → d.kind = .bind → TargetOk syn st d) :
    (mkCtx syn st o (p.component src ts e)).checkBinds = [] := by
  unfold Ctx.checkBinds
  refine List.flatMap_eq_nil_iff.mpr fun b hbm => ?_
  obtain ⟨hd, hk, hr⟩ := tag_binds syn st o hch hbm
  obtain ⟨ex, hv, ht⟩ := hb _ hd hk
  dsimp only
  unfold Ctx.bindTarget
  rw [hv]
  dsimp only
  rcases ht with ⟨hn, n, hs⟩ | ⟨a', b', c', hs, hroot⟩ | ⟨hn, f, g, hs⟩
  · rw [show (mkCtx syn st o (p.component src ts e)).syn = syn from rfl, hs]
    simp only [hr, hn]
    rfl
  · rw [show (mkCtx syn st o (p.component src ts e)).syn = syn from rfl, hs]
    dsimp only
    rw [Pkg11Bindings01.memberRoot_syn (mkCtx syn st o (p.component src ts e))
      ⟨syn, st, {}, default, .runes, [], [], [], []⟩ rfl _ _ (Nat.le_refl _)]
    cases hm : Ctx.memberRoot ⟨syn, st, {}, default, .runes, [], [], [], []⟩ (eraseTs syn ex) with
    | none => exact absurd hm hroot
    | some q => simp [hr]
  · rw [show (mkCtx syn st o (p.component src ts e)).syn = syn from rfl, hs]
    simp [hn]

/-- No error is left when neither the element nor its bindings have one. -/
theorem errors_nil (he : PlainTag syn st e) (hp : p.Plain syn st src) (hm : NotMixed e)
    (hopt : e.form ≠ .options)
    (hel : ∀ (x : Ctx) (v : FragVisit) (ign : List String), v.kind = p.kind →
      v.ancestors = p.ancestors → ∀ D ∈ x.elementDiags v ign e, D.severity ≠ .error)
    (hb : ∀ d, .directive d ∈ e.attributes → d.kind = .bind → TargetOk syn st d) :
    errors (check syn st o (p.component src ts e)) = [] := by
  unfold errors
  rw [List.filter_eq_nil_iff]
  intro D hD hs
  have hs : D.severity = .error := by simpa using hs
  rcases (tag_check syn st o he hp hm hopt hs).mp hD with ⟨v, -, h1, h2, h⟩ | h
  · exact hel _ v _ h1 h2 D h hs
  · rw [tag_checkBinds syn st o he.children hb] at h; cases h

theorem host_notMixed (hf : HostElement e) : NotMixed e := by
  rintro (h | h) <;> rcases hf with h' | h' | h' <;> rw [h] at h' <;> cases h'

theorem host_notOptions (hf : HostElement e) : e.form ≠ .options := by
  intro h; rcases hf with h' | h' | h' <;> rw [h] at h' <;> cases h'

/-- **svelte-window.directives-allowed, svelte-document.directives-allowed,
    svelte-body.directives-allowed, the whole of `check`**: on a component whose template is a
    `svelte:window`, `svelte:document` or `svelte:body`, with any items in its start tag (plain in
    the sense of `PlainTag`, a condition on the JavaScript in them and on repeated names), the
    errors of `check` are those of `SpecialError` and those of the binding expressions
    (`checkBinds`: "subject to the binding rules"), in both modes. So `bind:`, `use:`, `on:` and
    attachments cause no error of their own, and neither does an `on:` directive next to an event
    attribute. -/
theorem host_check (he : PlainTag syn st e) (hf : HostElement e) {D : Diagnostic}
    (hs : D.severity = .error) :
    D ∈ check syn st o (Site.top.component src ts e) ↔
      SpecialError .root e D ∨ D ∈ (mkCtx syn st o (Site.top.component src ts e)).checkBinds := by
  rw [tag_check syn st o he (p := .top) trivial (host_notMixed hf) (host_notOptions hf) hs]
  refine or_congr_left ?_
  constructor
  · rintro ⟨v, -, h1, -, h⟩
    have := (special_errors _ v _ e (.inl hf) hs).mp h
    rw [h1] at this; exact this
  · intro h
    obtain ⟨v, hv, h1, h2⟩ := visit_exists (st := st) (p := Site.top) (src := src) (ts := ts)
      he.children
    exact ⟨v, hv, h1, h2, (special_errors _ v _ e (.inl hf) hs).mpr (h1 ▸ h)⟩

/-- **svelte-window.event-attributes-allowed, svelte-window.directives-allowed,
    svelte-document.directives-allowed, svelte-body.directives-allowed, acceptance**: a component
    whose template is a `svelte:window`, `svelte:document` or `svelte:body` with any number of
    event attributes, attachments and `use:`, `on:` and `bind:` directives, in any order, has no
    compile error, in both modes; the expressions of the bindings satisfy the rules of
    sec-bindings (`TargetOk`). -/
theorem host_accepted (he : PlainTag syn st e) (hf : HostElement e)
    (hi : ∀ i ∈ e.attributes, HostItem i)
    (hb : ∀ d, .directive d ∈ e.attributes → d.kind = .bind → TargetOk syn st d) :
    errors (check syn st o (Site.top.component src ts e)) = [] :=
  errors_nil syn st o he (p := .top) trivial (host_notMixed hf) (host_notOptions hf)
    (fun x v ign h1 _ => host_items_ok x v h1 ign e hf he.children hi) hb

theorem boundary_plain (hf : e.form = .special .boundary) : NotMixed e ∧ e.form ≠ .options := by
  constructor
  · rintro (h | h) <;> rw [hf] at h <;> cases h
  · rw [hf]; intro h; cases h

/-- **svelte-boundary.invalid-attribute, svelte-boundary.invalid-attribute-value,
    svelte-boundary.attributes-ok, the whole of `check`**: on a component whose template is a
    boundary without content, at the top level or in an if block, the errors of `check` are those of
    `SpecialError` and of binding expressions. -/
theorem boundary_check (he : PlainTag syn st e) (hp : p.Plain syn st src)
    (hf : e.form = .special .boundary) {D : Diagnostic} (hs : D.severity = .error) :
    D ∈ check syn st o (p.component src ts e) ↔
      SpecialError p.kind e D ∨ D ∈ (mkCtx syn st o (p.component src ts e)).checkBinds := by
  rw [tag_check syn st o he hp (boundary_plain hf).1 (boundary_plain hf).2 hs]
  refine or_congr_left ?_
  constructor
  · rintro ⟨v, -, h1, -, h⟩
    have := (special_errors _ v _ e (.inr hf) hs).mp h
    rw [h1] at this; exact this
  · intro h
    obtain ⟨v, hv, h1, h2⟩ := visit_exists (st := st) (p := p) (src := src) (ts := ts) he.children
    exact ⟨v, hv, h1, h2, (special_errors _ v _ e (.inr hf) hs).mpr (h1 ▸ h)⟩

/-- **svelte-boundary.attributes-ok, acceptance**: a component whose template is a boundary without
    content whose attributes are among `onerror`, `failed` and `pending`, each with a single
    expression value, or that has no attributes, has no compile error, in both modes. -/
theorem boundary_accepted (he : PlainTag syn st e) (hp : p.Plain syn st src)
    (hf : e.form = .special .boundary) (hi : ∀ i ∈ e.attributes, BoundaryItem i) :
    errors (check syn st o (p.component src ts e)) = [] :=
  errors_nil syn st o he hp (boundary_plain hf).1 (boundary_plain hf).2
    (fun x v ign _ _ => boundary_items_ok x v ign e hf hi)
    (fun d hd => by obtain ⟨a, h, -⟩ := hi _ hd; cases h)

/-- **svelte-element.bind-this-ok, the whole of `check`**: writing `bind:this` anywhere in the start
    tag of a `svelte:element` whose other items `l` and `r` are accepted adds no compile error to a
    component whose template is that element, in both modes; the binding expression is one that
    sec-bindings accepts (`TargetOk`). -/
theorem bind_this_accepted {l r : List AttrItem} {d : Directive} (hf : e.form = .special .element)
    (he : PlainTag syn st (withItems e (l ++ .directive d :: r))) (hp : p.Plain syn st src)
    (hm : NotMixed (withItems e (l ++ .directive d :: r))) (hk : d.kind = .bind)
    (hn : d.name = "this") (hrest : Accepted p (withItems e (l ++ r)))
    (hb : ∀ d', .directive d' ∈ l ++ .directive d :: r → d'.kind = .bind → TargetOk syn st d') :
    errors (check syn st o (p.component src ts (withItems e (l ++ .directive d :: r)))) = [] := by
  have hv : ∀ v, d.value = some v → ¬ ContainsText v := by
    rintro v hv ⟨q, cs, rfl, hc⟩
    obtain ⟨ex, h, -⟩ := hb d (by simp) hk
    rw [hv, Option.bind_some] at h
    have hcs : ∃ sp, cs = [.expression ex sp] := by
      unfold AttrValue.singleExpression? at h
      split at h
      · rename_i heq; cases heq
      · rename_i heq; cases heq; cases h; exact ⟨_, rfl⟩
      · cases h
    obtain ⟨sp, rfl⟩ := hcs
    rcases hc with ⟨a, b, s, hc⟩ | hc
    · cases List.mem_singleton.mp hc
    · exact hc ⟨_, _, rfl⟩
  refine errors_nil syn st o he hp hm ?_ (fun x v ign h1 h2 D hD => ?_) hb
  · intro h; have : e.form = .options := h; rw [hf] at this; cases this
  · rw [bind_this_adds_nothing x v ign e hf l r d hk hn hv] at hD
    exact hrest x v ign h1 h2 D hD

/-- A `svelte:element` whose only item is a `this` attribute with a value is accepted: the value may
    be of any form (svelte-element.missing-this, svelte-element.invalid-this-warning: the latter is a
    warning), also an unparenthesized sequence expression. -/
theorem this_accepted (hf : e.form = .special .element) (a : Attribute) (ha : a.name = "this")
    (hv : a.value ≠ .boolean) : Accepted p (withItems e [.attribute a]) := by
  have key : ∀ e' : Element, e'.form = .special .element → e'.attributes = [.attribute a] →
      ∀ (x : Ctx) (v : FragVisit) (ign : List String), ∀ D ∈ x.elementDiags v ign e',
        D.severity ≠ .error := by
    intro e' hf hi x v ign D hD hs
    have ht : Ctx.isTitleElement v.ancestors e' = false := by
      simp only [Ctx.isTitleElement, hf]; rfl
    have hc : Ctx.isComponentLike e' = false := by simp only [Ctx.isComponentLike, hf]; rfl
    have hr : Ctx.isRegularLike e' = true := by simp only [Ctx.isRegularLike, hf]; rfl
    have hsl : Ctx.isSlotElement v.ancestors e' = false := by
      simp only [Ctx.isSlotElement, hf]; rfl
    have hreg : (e'.form == .regular) = false := by rw [hf]; rfl
    have hthis : Ctx.thisAttribute? e' = some a := by
      unfold Ctx.thisAttribute?
      rw [hi, hf]
      have : (ElementForm.special .element == .special .element) = true := rfl
      simp [ha, this]
    have hon : a.name.startsWith "on" = false := by
      rw [ha, String.startsWith_string_eq_false_iff]; decide
    have hev : Ctx.isEventAttribute a = false := by simp [Ctx.isEventAttribute, hon]
    have hslot : Ctx.attrValueOf [.attribute a] "slot" = none := by simp [Ctx.attrValueOf, ha]
    have hleg : x.legacyElementDiags v ign e' = [] := by
      have hcf : Ctx.isComponentForm (.special .element) = false := rfl
      have hw : ((ElementForm.special .element) == .special .window ||
          (ElementForm.special .element) == .special .document ||
          (ElementForm.special .element) == .special .body) = false := rfl
      have hfr : ((ElementForm.special .element) == .special .fragment) = false := rfl
      have hco : ((ElementForm.special .element) == .special .component) = false := rfl
      have hse : ((ElementForm.special .element) == .special .self) = false := rfl
      unfold Ctx.legacyElementDiags
      simp only [hsl, hf, hi, hslot, hcf, hw, hfr, hco, hse, bne, Bool.not_false, ite_true,
        Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false, List.append_nil, ite_self]
    have hdir : Ctx.directiveDiags e' = [] := by simp [Ctx.directiveDiags, hi]
    unfold Ctx.elementDiags at hD
    dsimp only at hD
    rw [hleg, hdir] at hD
    simp only [ht, hc, hreg, hthis, hi, List.filterMap_cons, List.filterMap_nil, Bool.false_and,
      Bool.false_eq_true, ite_false, List.append_nil, List.filter_nil, List.length_nil,
      List.flatMap_nil, List.flatMap_cons, hev, Option.any_some, decide_true, Bool.not_true,
      Bool.and_false, List.nil_append, ha, ite_self] at hD
    rcases List.mem_append.mp hD with hD | hD
    · rcases List.mem_append.mp hD with hD | hD
      · rw [hf] at hD
        rcases List.mem_append.mp hD with hD | hD
        · simp only [List.find?_cons, ha, beq_self_eq_true] at hD
          split at hD
          · cases List.mem_singleton.mp hD; cases hs
          · cases hD
        · cases hD
      · rw [hr] at hD; simp at hD
    · have hon' : ("this" : String).startsWith "on" = false := ha ▸ hon
      have his : ("this" == "is") = false := by decide +kernel
      simp [hon', his] at hD
  intro x v ign _ _
  exact key (withItems e [.attribute a]) hf rfl x v ign

/-- **svelte-element.bind-this-ok**: a component whose template is a `svelte:element` with a `this`
    attribute (with a value of any form) and a `bind:this` directive, in either order, has no compile
    error, in both modes, at the top level or in an if block. -/
theorem bind_this_next_to_this {a : Attribute} {d : Directive} (hf : e.form = .special .element)
    (ha : a.name = "this") (hv : a.value ≠ .boolean) (hk : d.kind = .bind) (hn : d.name = "this")
    (ht : TargetOk syn st d) (hp : p.Plain syn st src) {items : List AttrItem}
    (hi : items = [.attribute a, .directive d] ∨ items = [.directive d, .attribute a])
    (he : PlainTag syn st (withItems e items)) :
    errors (check syn st o (p.component src ts (withItems e items))) = [] := by
  have hm : NotMixed (withItems e items) := fun _ => .inr fun d' hd' => by
    have : d' = d := by
      rcases hi with rfl | rfl <;> simpa [withItems] using hd'
    rw [this, hk]; intro h; cases h
  have hb : ∀ d', .directive d' ∈ items → d'.kind = .bind → TargetOk syn st d' := fun d' hd' _ => by
    have : d' = d := by
      rcases hi with rfl | rfl <;> simpa using hd'
    exact this ▸ ht
  rcases hi with rfl | rfl
  · exact bind_this_accepted syn st o (l := [.attribute a]) (r := []) hf he hp hm hk hn
      (this_accepted hf a ha hv) hb
  · exact bind_this_accepted syn st o (l := []) (r := [.attribute a]) hf he hp hm hk hn
      (this_accepted hf a ha hv) hb

end

end SvelteStatic.Pkg16SpecialElements02
