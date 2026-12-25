/-
  Annex D.3 (SvelteStatic): the rules made once per element that look at names, handlers and static
  values only (sec-a11y-interaction-checks, sec-a11y-element-specific-checks; package
  92-annex-c-diagnostics-03).

  As in SvelteStatic/Pkg92AnnexCDiagnostics02.lean, the condition of each requirement is a
  proposition about the names and values of the source and about the tables of the clause.
  `EmittedFor code Ps` says that the warnings which `elementWarnings` and `a11yCheck` (the function
  of the subcommand `a11y`) list with that code are exactly one for each condition of `Ps` that
  holds: two requirements can share a code, and then both can apply to one element.
  What the rules do not look at (other names of attributes, handlers and elements) is in
  SvelteStatic/Pkg92AnnexCDiagnostics03View.lean.
-/
import SvelteStatic.Pkg92AnnexCDiagnostics02Effective

namespace SvelteStatic.Pkg92AnnexCDiagnostics03

open SvelteCore SvelteStatic.A11y SvelteStatic.Pkg92AnnexCDiagnostics01
  SvelteStatic.Pkg92AnnexCDiagnostics02

/-! ## Once per element and requirement (sec-a11y-element-checks) -/

open Classical in
/-- The number of conditions of `Ps` that hold for an element. -/
noncomputable def holding (Ps : List (JsText → Elem → Prop)) (orc : JsText) (E : Elem) : Nat :=
  Ps.countP (fun P => P orc E)

/-- "The following checks are made once per checked element" (sec-a11y-element-checks), for a code
    that one or more requirements emit, with the conditions `Ps`, one for each requirement. For
    every oracle:
    1. the checks of an element emit the code only at the element, and only if a condition holds;
    2. they emit it once for each condition that holds;
    3. `a11yCheck` (the subcommand `a11y`) reports it for a component, for all compile options that
       do not name a renderer module (a11y.scope.custom-renderer), once for each checked element
       whose `svelte-ignore` comments do not ignore it (a11y.ignore) and each condition that holds
       for that element. -/
def EmittedFor (code : A11yCode) (Ps : List (JsText → Elem → Prop)) : Prop :=
  (∀ orc E r s, r.code = code → (r, s) ∈ elementWarnings orc E → s = .element ∧ ∃ P ∈ Ps, P orc E) ∧
  (∀ orc E, (elementWarnings orc E).countP (fun w => decide (w.1.code = code)) = holding Ps orc E) ∧
  (∀ syn st o orc opt c, (∀ m, rendererModule syn opt c ≠ .module m) →
      (a11yCheck syn st o orc opt c).countP (fun d => decide (d.code = code)) =
        ((checkedElements c).map (fun x =>
          if ignored (determineMode syn st o c == .runes) x.ignores code then 0
          else holding Ps orc x.elem)).sum)

/-- A rule made once per element is reported at the element exactly when its condition holds. -/
theorem elementRule_iff (orc : JsText) (E : Elem) (r : Rule) (hr : r ∈ elementRules) (s : Site) :
    (r, s) ∈ elementWarnings orc E ↔ s = .element ∧ elementHolds orc E r = true := by
  rw [mem_elementWarnings]
  constructor
  · intro h
    cases h with
    | attr h' => exact absurd hr ((by decide : ∀ r ∈ attrRules, r ∉ elementRules) r h')
    | token h' => exact absurd hr ((by decide : ∀ r ∈ tokenRules, r ∉ elementRules) r h')
    | element _ hh => exact ⟨rfl, hh⟩
  · rintro ⟨rfl, h⟩; exact .element hr h

/-- The general form: a code whose rules are the rules `rs`, all made once per element, is emitted
    for the conditions of these rules. -/
theorem emittedFor_rules (code : A11yCode) (rs : List Rule) (C : Rule → JsText → Elem → Prop)
    (hn : rs.Nodup) (h1 : ∀ r ∈ rs, r ∈ elementRules) (h2 : ∀ r : Rule, r.code = code ↔ r ∈ rs)
    (h3 : ∀ r ∈ rs, ∀ orc E, elementHolds orc E r = true ↔ C r orc E) :
    EmittedFor code (rs.map C) := by
  classical
  have hcount : ∀ orc E, (elementWarnings orc E).countP (fun w => decide (w.1.code = code)) =
      holding (rs.map C) orc E := by
    intro orc E
    have hperm : (elementRules.filter (fun r => decide (r.code = code))).Perm rs := by
      rw [List.perm_ext_iff_of_nodup ((by decide : elementRules.Nodup).filter _) hn]
      intro r
      simp only [List.mem_filter, decide_eq_true_eq, h2]
      exact ⟨fun h => h.2, fun h => ⟨h1 r h, h⟩⟩
    have hsplit : (elementWarnings orc E).countP (fun w => decide (w.1.code = code)) =
        elementRules.countP (fun r => elementHolds orc E r && decide (r.code = code)) := by
      unfold elementWarnings
      rw [List.countP_append]
      have e0 : ∀ l : List (Rule × Site), (∀ w ∈ l, w ∈ elementWarnings orc E ∧ w.2 ≠ .element) →
          l.countP (fun w => decide (w.1.code = code)) = 0 := by
        intro l hl
        rw [List.countP_eq_zero]
        rintro ⟨r, s⟩ hw hc
        obtain ⟨h, hs⟩ := hl _ hw
        have := (elementRule_iff orc E r (h1 r ((h2 r).mp (by simpa using hc))) s).mp h
        exact hs this.1
      rw [e0, Nat.zero_add, List.countP_filterMap]
      · apply List.countP_congr
        intro r _
        cases elementHolds orc E r <;> simp
      · intro w hw
        refine ⟨List.mem_append_left _ hw, ?_⟩
        simp only [List.mem_flatMap, List.mem_append, List.mem_filterMap,
          Option.ite_none_right_eq_some, Option.some.injEq] at hw
        obtain ⟨_, _, ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩⟩ := hw <;> simp
    rw [hsplit]
    unfold holding
    rw [List.countP_map, ← hperm.countP_eq, List.countP_filter]
    apply List.countP_congr
    intro r _
    simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨h, hc⟩; exact ⟨(h3 r ((h2 r).mp hc) orc E).mp h, hc⟩
    · rintro ⟨h, hc⟩; exact ⟨(h3 r ((h2 r).mp hc) orc E).mpr h, hc⟩
  refine ⟨?_, hcount, ?_⟩
  · intro orc E r s hc h
    have hr := (h2 r).mp hc
    have := (elementRule_iff orc E r (h1 r hr) s).mp h
    exact ⟨this.1, _, List.mem_map.mpr ⟨r, hr, rfl⟩, (h3 r hr orc E).mp this.2⟩
  · intro syn st o orc opt c hren
    rw [a11yCheck_count code syn st o orc opt c hren]
    simp only [hcount]

/-! ## Interaction rules (sec-a11y-interaction-checks) -/

/-- a11y.mouse-events.mouseover: the element has no spread, `mouseover` is a handler name of it, and
    neither `focus` nor `focusin` is. -/
def MouseoverAlone (E : Elem) : Prop :=
  ¬HasSpread E ∧ HandlerName E "mouseover" ∧ ¬HandlerName E "focus" ∧ ¬HandlerName E "focusin"

/-- a11y.mouse-events.mouseout: the element has no spread, `mouseout` is a handler name of it, and
    neither `blur` nor `focusout` is. -/
def MouseoutAlone (E : Elem) : Prop :=
  ¬HasSpread E ∧ HandlerName E "mouseout" ∧ ¬HandlerName E "blur" ∧ ¬HandlerName E "focusout"

theorem mouseover_holds (orc : JsText) (E : Elem) :
    elementHolds orc E .mouseover = true ↔ MouseoverAlone E := by
  simp only [elementHolds, MouseoverAlone, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    hasSpread_false_iff, ← mem_handlers, ← List.contains_iff_mem, Bool.not_eq_true, and_assoc]

theorem mouseout_holds (orc : JsText) (E : Elem) :
    elementHolds orc E .mouseout = true ↔ MouseoutAlone E := by
  simp only [elementHolds, MouseoutAlone, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    hasSpread_false_iff, ← mem_handlers, ← List.contains_iff_mem, Bool.not_eq_true, and_assoc]

/-- **a11y.mouse-events.mouseover** and **a11y.mouse-events.mouseout**:
    `a11y_mouse_events_have_key_events` is emitted once for each of the two conditions that holds
    for an element, and never otherwise. -/
theorem mouse_events : EmittedFor .a11y_mouse_events_have_key_events
    [fun _ E => MouseoverAlone E, fun _ E => MouseoutAlone E] := by
  refine emittedFor_rules _ [.mouseover, .mouseout]
    (fun r _ E => match r with | .mouseover => MouseoverAlone E | _ => MouseoutAlone E)
    (by decide) (by decide) (by intro r; cases r <;> simp [Rule.code]) ?_
  intro r hr orc E
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact mouseover_holds orc E
  · exact mouseout_holds orc E

/-- **a11y.mouse-events.mouseover**, the rule alone. -/
theorem mouseover_iff (orc : JsText) (E : Elem) (s : Site) :
    (Rule.mouseover, s) ∈ elementWarnings orc E ↔ s = .element ∧ MouseoverAlone E := by
  rw [elementRule_iff orc E _ (by decide), mouseover_holds]

/-- **a11y.mouse-events.mouseout**, the rule alone. -/
theorem mouseout_iff (orc : JsText) (E : Elem) (s : Site) :
    (Rule.mouseout, s) ∈ elementWarnings orc E ↔ s = .element ∧ MouseoutAlone E := by
  rw [elementRule_iff orc E _ (by decide), mouseout_holds]

/-- a11y.mouse-events.mouseout, last sentence: "Both this and a11y.mouse-events.mouseover can apply
    to the same element". An element without a spread that has both handlers and none of `focus`,
    `focusin`, `blur` and `focusout` is reported twice. -/
theorem mouse_events_both (orc : JsText) (E : Elem) (hs : ¬HasSpread E)
    (h1 : HandlerName E "mouseover") (h2 : HandlerName E "mouseout")
    (h : ∀ k ∈ ["focus", "focusin", "blur", "focusout"], ¬HandlerName E k) :
    (elementWarnings orc E).countP
      (fun w => decide (w.1.code = .a11y_mouse_events_have_key_events)) = 2 := by
  rw [mouse_events.2.1]
  have a : MouseoverAlone E := ⟨hs, h1, h _ (by simp), h _ (by simp)⟩
  have b : MouseoutAlone E := ⟨hs, h2, h _ (by simp), h _ (by simp)⟩
  simp [holding, a, b]

/-! ## Element-specific rules (sec-a11y-element-specific-checks) -/

/-- StaticValue of the attribute named `n` is null or the empty String: the attribute is absent,
    dynamic, or has the empty text; an attribute without value is not one (its StaticValue is
    true). -/
def NullOrEmpty (E : Elem) (n : String) : Prop :=
  ∀ a, E.attr n = some a → ¬NoValue a ∧ ∀ s, StaticText a s → s = ""

/-- StaticValue of the attribute named `n` is the String `v`. -/
def ValueIs (E : Elem) (n v : String) : Prop := ∃ a, E.attr n = some a ∧ StaticText a v

/-- *h* of a11y.invalid-attribute: the attribute named `href` if there is one, and otherwise the
    attribute named `xlink:href`. -/
def LinkAttr (E : Elem) (h : Attribute) : Prop :=
  E.attr "href" = some h ∨ (¬HasAttr E "href" ∧ E.attr "xlink:href" = some h)

/-- a11y.invalid-attribute. -/
def InvalidLink (orc : JsText) (E : Elem) : Prop :=
  E.tag = "a" ∧ ∃ h hv, LinkAttr E h ∧ StaticText h hv ∧
    (hv = "" ∨ hv = "#" ∨ orc.javascriptUrl hv = true)

/-- a11y.missing-attribute.href. -/
def MissingHref (E : Elem) : Prop :=
  E.tag = "a" ∧ ¬HasAttr E "href" ∧ ¬HasAttr E "xlink:href" ∧ ¬HasSpread E ∧
    NullOrEmpty E "id" ∧ NullOrEmpty E "name" ∧ ¬ValueIs E "aria-disabled" "true"

/-- a11y.missing-attribute.input-image. -/
def MissingInputImage (E : Elem) : Prop :=
  E.tag = "input" ∧ ValueIs E "type" "image" ∧ ¬HasSpread E ∧
    ∀ n ∈ ["alt", "aria-label", "aria-labelledby"], ¬HasAttr E n

/-- a11y.missing-attribute.required: the tag name has a row in the table of required attributes
    (sec-a11y-element-sets), and the element has none of the attributes of the row. -/
def MissingRequired (E : Elem) : Prop :=
  ¬HasSpread E ∧ E.tag ≠ "a" ∧ ∃ names, (E.tag, names) ∈ requiredAttributes ∧
    ∀ n ∈ names, ¬HasAttr E n

/-- a11y.img-redundant-alt. -/
def RedundantAlt (orc : JsText) (E : Elem) : Prop :=
  E.tag = "img" ∧
  (∃ a s, E.attr "alt" = some a ∧ StaticText a s ∧ s ≠ "" ∧ orc.redundantAltWord s = true) ∧
  (∀ a, E.attr "aria-hidden" = some a → ¬NoValue a ∧ ¬StaticText a "true") ∧ ¬HasSpread E

theorem sv_iff (E : Elem) (n v : String) : E.sv n = .str v ↔ ValueIs E n v := by
  unfold Elem.sv ValueIs
  cases E.attr n with
  | none => simp [staticValue]
  | some a => simp [← staticValue_str]

theorem nullOrEmpty_iff (E : Elem) (n : String) :
    (E.sv n = .null ∨ E.sv n = .str "") ↔ NullOrEmpty E n := by
  unfold Elem.sv NullOrEmpty
  cases E.attr n with
  | none => simp [staticValue]
  | some a =>
    simp only [Option.some.injEq, forall_eq', ← staticValue_str, ← staticValue_boolean]
    cases staticValue (some a) <;> simp

theorem linkAttr_iff (E : Elem) (h : Attribute) :
    (if E.has "href" then E.attr "href" else E.attr "xlink:href") = some h ↔ LinkAttr E h := by
  unfold LinkAttr
  rw [← has_iff_hasAttr]
  have := has_iff_attr E "href"
  cases ha : E.attr "href" with
  | none => rw [ha] at this; simp at this; simp [this]
  | some a => rw [ha] at this; simp at this; simp [this]

theorem invalidAttribute_holds (orc : JsText) (E : Elem) :
    elementHolds orc E .invalidAttribute = true ↔ InvalidLink orc E := by
  have hl := linkAttr_iff E
  simp only [elementHolds, InvalidLink, Bool.and_eq_true, beq_iff_eq, ← hl]
  refine and_congr_right fun _ => ?_
  cases (if E.has "href" then E.attr "href" else E.attr "xlink:href") with
  | none => simp
  | some a =>
    simp only [Option.some.injEq, ← staticValue_str]
    unfold staticTextValue
    cases hv : staticValue (some a) with
    | str s =>
      simp only [invalidHref, Bool.or_eq_true, beq_iff_eq, String.isEmpty_iff]
      constructor
      · intro h; exact ⟨a, s, rfl, hv, by simpa [or_assoc] using h⟩
      · rintro ⟨_, s', rfl, h', h⟩; rw [hv] at h'; cases h'; simpa [or_assoc] using h
    | _ =>
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨_, s', rfl, h', _⟩; rw [hv] at h'; cases h'

theorem missingHref_holds (orc : JsText) (E : Elem) :
    elementHolds orc E .missingHref = true ↔ MissingHref E := by
  simp only [elementHolds, MissingHref, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
    Bool.not_eq_eq_eq_not, Bool.not_true, has_false_iff, hasSpread_false_iff, ← nullOrEmpty_iff,
    ← sv_iff, ne_eq, and_assoc]

theorem missingInputImage_holds (orc : JsText) (E : Elem) :
    elementHolds orc E .missingInputImage = true ↔ MissingInputImage E := by
  simp only [elementHolds, MissingInputImage, ValueIs, ← stv_iff, Bool.and_eq_true, beq_iff_eq,
    Bool.not_eq_eq_eq_not, Bool.not_true, has_false_iff, hasSpread_false_iff, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, and_assoc]

theorem missingRequired_holds (orc : JsText) (E : Elem) :
    elementHolds orc E .missingRequired = true ↔ MissingRequired E := by
  have k : (requiredAttributes.map (·.1)).Nodup := by decide +kernel
  simp only [elementHolds, MissingRequired, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_eq_eq_not,
    Bool.not_true, hasSpread_false_iff, ← lookup_key _ k, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  cases requiredAttributes.lookup E.tag with
  | none => simp
  | some rs => simp [has_false_iff]

theorem imgRedundantAlt_holds (orc : JsText) (E : Elem) :
    elementHolds orc E .imgRedundantAlt = true ↔ RedundantAlt orc E := by
  rw [imgRedundantAlt_iff, hasSpread_false_iff]
  have hh : (E.sv "aria-hidden" ≠ .true_ ∧ E.sv "aria-hidden" ≠ .str "true") ↔
      ∀ a, E.attr "aria-hidden" = some a → ¬NoValue a ∧ ¬StaticText a "true" := by
    unfold Elem.sv
    cases E.attr "aria-hidden" with
    | none => simp [staticValue]
    | some a => simp [← staticValue_str, ← staticValue_boolean]
  have ha : (∃ s, E.stv "alt" = .str s ∧ s ≠ "" ∧ orc.redundantAltWord s = true) ↔
      ∃ a s, E.attr "alt" = some a ∧ StaticText a s ∧ s ≠ "" ∧ orc.redundantAltWord s = true := by
    simp only [stv_iff]
    constructor
    · rintro ⟨s, ⟨a, h1, h2⟩, h⟩; exact ⟨a, s, h1, h2, h⟩
    · rintro ⟨a, s, h1, h2, h⟩; exact ⟨s, ⟨a, h1, h2⟩, h⟩
  unfold RedundantAlt
  rw [← hh, ← ha]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨h1, h5, ⟨h3, h4⟩, h2⟩
  · rintro ⟨h1, h5, ⟨h3, h4⟩, h2⟩; exact ⟨h1, h2, h3, h4, h5⟩

/-- **a11y.invalid-attribute**: `a11y_invalid_attribute` is emitted once for each element whose tag
    name is `a` and whose *h* (`LinkAttr`) has a static text that is empty, is `#`, or matches
    `/^\W*javascript:/i` (the oracle; `invalid_attribute_es` spells the expression out). An element
    with neither attribute, or with another tag name, or a value that is dynamic or missing, is
    never reported. -/
theorem invalid_attribute : OncePerElement .a11y_invalid_attribute InvalidLink :=
  oncePerElement_rule .invalidAttribute _ (by decide) (by intro r; cases r <;> simp [Rule.code])
    invalidAttribute_holds

/-- **a11y.missing-attribute.href**, **a11y.missing-attribute.input-image** and
    **a11y.missing-attribute.required**: `a11y_missing_attribute` is emitted once for each of the
    three conditions that holds for an element (at most one does, `missing_disjoint`), and never
    otherwise. -/
theorem missing_attribute : EmittedFor .a11y_missing_attribute
    [fun _ E => MissingHref E, fun _ E => MissingInputImage E, fun _ E => MissingRequired E] := by
  refine emittedFor_rules _ [.missingHref, .missingInputImage, .missingRequired]
    (fun r _ E => match r with
      | .missingHref => MissingHref E | .missingInputImage => MissingInputImage E
      | _ => MissingRequired E)
    (by decide) (by decide) (by intro r; cases r <;> simp [Rule.code]) ?_
  intro r hr orc E
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact missingHref_holds orc E
  · exact missingInputImage_holds orc E
  · exact missingRequired_holds orc E

/-- The three conditions of `missing_attribute` are for different tag names, so an element is
    reported at most once with `a11y_missing_attribute`. -/
theorem missing_disjoint (orc : JsText) (E : Elem) :
    (elementWarnings orc E).countP (fun w => decide (w.1.code = .a11y_missing_attribute)) ≤ 1 := by
  rw [missing_attribute.2.1]
  have k : ∀ row ∈ requiredAttributes, row.1 ≠ "input" := by decide +kernel
  have h12 : ¬(MissingHref E ∧ MissingInputImage E) := by
    rintro ⟨⟨h, _⟩, h', _⟩; rw [h] at h'; exact absurd h' (by decide)
  have h13 : ¬(MissingHref E ∧ MissingRequired E) := fun h => h.2.2.1 h.1.1
  have h23 : ¬(MissingInputImage E ∧ MissingRequired E) := by
    rintro ⟨⟨h, _⟩, _, _, ns, h', _⟩; exact k _ h' h
  by_cases h1 : MissingHref E <;> by_cases h2 : MissingInputImage E <;>
    by_cases h3 : MissingRequired E <;> simp_all [holding]

/-- **a11y.missing-attribute.href**, the rule alone. -/
theorem missing_href_iff (orc : JsText) (E : Elem) (s : Site) :
    (Rule.missingHref, s) ∈ elementWarnings orc E ↔ s = .element ∧ MissingHref E := by
  rw [elementRule_iff orc E _ (by decide), missingHref_holds]

/-- **a11y.missing-attribute.input-image**, the rule alone. -/
theorem missing_input_image_iff (orc : JsText) (E : Elem) (s : Site) :
    (Rule.missingInputImage, s) ∈ elementWarnings orc E ↔ s = .element ∧ MissingInputImage E := by
  rw [elementRule_iff orc E _ (by decide), missingInputImage_holds]

/-- **a11y.missing-attribute.required**, the rule alone. -/
theorem missing_required_iff (orc : JsText) (E : Elem) (s : Site) :
    (Rule.missingRequired, s) ∈ elementWarnings orc E ↔ s = .element ∧ MissingRequired E := by
  rw [elementRule_iff orc E _ (by decide), missingRequired_holds]

/-- a11y.missing-attribute.href, last sentence: "A dynamic `id` or `name` does not suppress the
    warning; `id` with no value does". Each of the two attributes counts as null or empty exactly
    when it is absent, dynamic or empty. -/
theorem nullOrEmpty_forms (E : Elem) (n : String) (a : Attribute) (h : E.attr n = some a) :
    (Dynamic a → NullOrEmpty E n) ∧ (NoValue a → ¬NullOrEmpty E n) ∧
      (∀ s, StaticText a s → (NullOrEmpty E n ↔ s = "")) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hd
    rw [← nullOrEmpty_iff]
    exact .inl (by unfold Elem.sv; rw [h, staticValue_dynamic a hd])
  · intro hn h'; exact (h' a h).1 hn
  · intro s hs
    rw [← staticValue_str] at hs
    rw [← nullOrEmpty_iff]
    unfold Elem.sv
    rw [h, hs]; simp

/-- **a11y.img-redundant-alt**: `a11y_img_redundant_alt` is emitted once for each element whose tag
    name is `img`, whose attribute named `alt` has a non-empty static text that matches
    `/\b(image|picture|photo)\b/i` (the oracle; `img_redundant_alt_es` spells the expression out),
    whose attribute named `aria-hidden`, if any, has a value and not the text `true`, and that has
    no spread. -/
theorem img_redundant_alt : OncePerElement .a11y_img_redundant_alt RedundantAlt :=
  oncePerElement_rule .imgRedundantAlt _ (by decide) (by intro r; cases r <;> simp [Rule.code])
    imgRedundantAlt_holds

/-- **a11y.distracting**: `a11y_distracting_elements` is emitted once for each element whose tag name
    is `blink` or `marquee`; the condition mentions no attribute. -/
theorem distracting : OncePerElement .a11y_distracting_elements fun _ E =>
    E.tag = "blink" ∨ E.tag = "marquee" := by
  refine oncePerElement_rule .distracting _ (by decide)
    (by intro r; cases r <;> simp [Rule.code]) ?_
  intro orc E
  simp [elementHolds, distractingElements]

/-! ## The two regular expressions (ECMA-262) -/

/-- The word characters of `\b`, `\w` and `\W` without the `u` and `v` flags (ECMA-262
    WordCharacters): the ASCII letters and digits and U+005F. -/
def isWord (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9') || c == '_'

/-- `t` is the ASCII text `w` up to the case of ASCII letters: how the flag `i` compares, without the
    flags `u` and `v` (ECMA-262 Canonicalize maps no other code unit to an ASCII one). -/
def SameLetters (t : List Char) (w : String) : Prop := t.map asciiLowerChar = w.toList

/-- `s` matches `/^\W*javascript:/i` (a11y.invalid-attribute): some characters that are not word
    characters, possibly none, then `javascript:` in any letter case, then anything. -/
def JavascriptUrl (s : String) : Prop :=
  ∃ pre word rest, s.toList = pre ++ word ++ rest ∧ (∀ c ∈ pre, isWord c = false) ∧
    SameLetters word "javascript:"

/-- `s` matches `/\b(image|picture|photo)\b/i` (a11y.img-redundant-alt): one of the three words in
    any letter case, with no word character directly before or after it. -/
def RedundantWord (s : String) : Prop :=
  ∃ pre word rest, s.toList = pre ++ word ++ rest ∧
    (∃ w ∈ ["image", "picture", "photo"], SameLetters word w) ∧
    (∀ c, pre.getLast? = some c → isWord c = false) ∧ (∀ c, rest.head? = some c → isWord c = false)

/-- The oracle answers the two tests of regular expressions as ECMA-262. -/
def MatchesAsEs (orc : JsText) : Prop :=
  (∀ s, orc.javascriptUrl s = true ↔ JavascriptUrl s) ∧
  (∀ s, orc.redundantAltWord s = true ↔ RedundantWord s)

/-- a11y.invalid-attribute with the regular expression spelled out. -/
theorem invalid_attribute_es (orc : JsText) (h : MatchesAsEs orc) (E : Elem) (s : Site) :
    (Rule.invalidAttribute, s) ∈ elementWarnings orc E ↔ s = .element ∧ E.tag = "a" ∧
      ∃ l v, LinkAttr E l ∧ StaticText l v ∧ (v = "" ∨ v = "#" ∨ JavascriptUrl v) := by
  rw [elementRule_iff orc E _ (by decide), invalidAttribute_holds]
  simp only [InvalidLink, h.1]

/-- a11y.img-redundant-alt with the regular expression spelled out. -/
theorem img_redundant_alt_es (orc : JsText) (h : MatchesAsEs orc) (E : Elem) (s : Site) :
    (Rule.imgRedundantAlt, s) ∈ elementWarnings orc E ↔ s = .element ∧ E.tag = "img" ∧
      (∃ a v, E.attr "alt" = some a ∧ StaticText a v ∧ RedundantWord v) ∧
      (∀ a, E.attr "aria-hidden" = some a → ¬NoValue a ∧ ¬StaticText a "true") ∧ ¬HasSpread E := by
  rw [elementRule_iff orc E _ (by decide), imgRedundantAlt_holds]
  have ne : ∀ v, RedundantWord v → v ≠ "" := by
    rintro v ⟨pre, word, rest, h1, ⟨w, hw, h2⟩, _⟩ rfl
    have : word = [] := by simp at h1; exact h1.2.1
    subst this
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> simp [SameLetters] at h2
  simp only [RedundantAlt, h.2]
  constructor
  · rintro ⟨h0, h1, ⟨a, v, h2, h3, _, h4⟩, h5⟩; exact ⟨h0, h1, ⟨a, v, h2, h3, h4⟩, h5⟩
  · rintro ⟨h0, h1, ⟨a, v, h2, h3, h4⟩, h5⟩; exact ⟨h0, h1, ⟨a, v, h2, h3, ne v h4, h4⟩, h5⟩

end SvelteStatic.Pkg92AnnexCDiagnostics03
