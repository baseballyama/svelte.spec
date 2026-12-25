/-
  Annex D.5 (SvelteStatic), package 11-bindings-03: the requirements of sec-bind-targets-early-errors,
  one by one, as "exactly when" theorems on `checkAllScoped`, the function that the subcommand
  `check-codes` of `svelte-model` runs. They hold for every component, all options and all answers of
  the oracles.

  * `reported_iff`: the six codes of ValidateBindTarget, for the whole component;
    `at_directive_iff` for one directive, `one_code`: at most one of them for a directive.
  * bind.target.unknown-name: `unknown_name`, `invalid_name_iff`, `case_sensitive`, `further_colon`
  * bind.target.valid-elements: `valid_elements`, `invalid_target_iff`
  * bind.target.invalid-elements: `invalid_elements_iff`
  * bind.target.general: `general_iff`, `general_accepted`, `this_accepted`, `focused_iff`
  * bind.target.input-type: `input_type_iff`, `input_type_value`, `input_type_this`
  * bind.target.checked-type: `checked_type_iff`; bind.target.files-type: `files_type_iff`
  * bind.target.select-multiple: `select_multiple_iff`
  * bind.target.svg-offset-width: `offset_width_iff`, `other_dimensions`, `offset_width_names`
  * bind.target.contenteditable: `contenteditable_missing_iff`, `contenteditable_dynamic_iff`,
    `contenteditable_static`
  * bind.target.attribute-names: `attribute_names`, `ignored_item`, `ignored_case`, `uppercase_type`
  * bind.target.component: `component_never`, and `component_accepted` in
    `Pkg11Bindings03Accept.lean`.

  A statement about one directive has the hypothesis `DistinctItems` (Pkg15Components02): two items of
  start tags at the same span are the same item, as in every source text.
-/
import SvelteStatic.Pkg11Bindings03Clean
import SvelteStatic.Pkg11Bindings03Rule

namespace SvelteStatic.Pkg11Bindings03

open SvelteCore
open SvelteStatic.Pkg15Components02 (InTemplate DistinctItems itemSpan mem_fragVisits_iff form_beq
  find_attribute)
open SvelteStatic.Pkg91AnnexBLegacy01 (kind_beq)

/-! ## The bound element -/

/-- The element name of a bound element (sec-bind-targets-table): the tag name of a regular element, and
    the name of the four special elements to which the rules apply. The other elements have none, so
    components (bind.target.component) have none. -/
inductive ElementName (e : Element) : String → Prop where
  | regular (h : e.form = .regular) : ElementName e e.name
  | element (h : e.form = .special .element) : ElementName e "svelte:element"
  | window (h : e.form = .special .window) : ElementName e "svelte:window"
  | document (h : e.form = .special .document) : ElementName e "svelte:document"
  | body (h : e.form = .special .body) : ElementName e "svelte:body"

theorem elementName_iff (e : Element) (en : String) :
    XCtx.boundElementName e = some en ↔ ElementName e en := by
  constructor
  · intro h
    unfold XCtx.boundElementName at h
    split at h
    all_goals first | (cases h; done) | skip
    · rename_i hf; cases h; exact .regular hf
    · rename_i hf; cases h; exact .element hf
    · rename_i hf; cases h; exact .window hf
    · rename_i hf; cases h; exact .document hf
    · rename_i hf; cases h; exact .body hf
  · intro h
    unfold XCtx.boundElementName
    cases h with
    | regular h | element h | window h | document h | body h => rw [h]

theorem elementName_unique {e : Element} {en en' : String} (h : ElementName e en)
    (h' : ElementName e en') : en = en' := by
  have := ((elementName_iff e en).mpr h).symm.trans ((elementName_iff e en').mpr h')
  cases this; rfl

/-- `e` is a component: a component element, `svelte:component` or `svelte:self` (sec-bind-targets). -/
def IsComponent (e : Element) : Prop :=
  e.form = .component ∨ e.form = .special .component ∨ e.form = .special .self

theorem component_no_name {e : Element} (h : IsComponent e) (en : String) : ¬ ElementName e en := by
  intro hn
  rcases h with h | h | h <;> cases hn <;> rename_i h' <;> rw [h] at h' <;> cases h'

/-! ## The rule on a component -/

/-- **`XCtx.checkBindings`, both directions** (sec-bind-targets-early-errors): it reports a code of
    ValidateBindTarget at `s` exactly when the template has a `bind:` directive at `s` on a bound
    element for which the rule of that code is broken. -/
theorem mem_checkBindings_iff (y : XCtx) {k : XCode} (hk : k ∈ targetCodes) (s : Span) :
    xdiag k s ∈ y.checkBindings ↔ ∃ v ∈ y.x.visits, ∃ e, Node.element e ∈ v.nodes ∧
      ∃ d, .directive d ∈ e.attributes ∧ d.kind = .bind ∧ d.span = s ∧
        ∃ en, ElementName e en ∧ Violates d.name en e.attributes k := by
  unfold XCtx.checkBindings
  dsimp only
  constructor
  · intro h
    obtain ⟨v, hv, h⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨n, i⟩, hn, h⟩ := List.mem_flatMap.mp h
    have hn' : n ∈ v.nodes := (List.mem_zipIdx' hn).2 ▸ List.getElem_mem _
    dsimp only at h
    split at h
    · rename_i e
      obtain ⟨i, hi, h⟩ := List.mem_flatMap.mp h
      split at h
      · rename_i d
        split at h
        · cases h
        · rename_i hb
          have hb : d.kind = .bind := by
            rw [← kind_beq]
            cases h' : (d.kind == .bind) with
            | true => rfl
            | false => exact absurd (by rw [bne, h']; rfl) hb
          rcases List.mem_append.mp h with h | h
          · split at h
            · rename_i en he
              obtain ⟨c, hc, h⟩ := List.mem_map.mp h
              cases h
              exact ⟨v, hv, e, hn', d, hi, hb, rfl, en, (elementName_iff e en).mp he,
                (validate_iff d e en k).mp (by simpa using hc)⟩
            · cases h
          · exact (not_clean (by names1103) hk s h).elim
      · cases h
    · cases h
  · rintro ⟨v, hv, e, he, d, hd, hb, rfl, en, hen, hvi⟩
    obtain ⟨i, hi⟩ := List.getElem?_of_mem he
    refine List.mem_flatMap.mpr ⟨v, hv, List.mem_flatMap.mpr
      ⟨(.element e, i), List.mem_zipIdx_iff_getElem?.mpr hi, ?_⟩⟩
    refine List.mem_flatMap.mpr ⟨.directive d, hd, ?_⟩
    have hb' : (d.kind != .bind) = false := by rw [hb]; rfl
    dsimp only
    rw [ite_eq_right (by rw [hb']; decide)]
    refine List.mem_append_left _ ?_
    rw [(elementName_iff e en).mpr hen]
    exact List.mem_map.mpr ⟨k, by simp [(validate_iff d e en k).mpr hvi], rfl⟩

section
variable (syn : JsSyntax) (st : JsStatic) (jc : JsCodes) (co : OptValue) (filtered : List String)
  (c : Component)

/-- `check-codes` reports the code `k` at the span `s` for the component `c`
    (sec-annex-d-static-executable). -/
def Reports (k : XCode) (s : Span) : Prop :=
  xdiag k s ∈ checkAllScoped syn st jc co filtered c

/-- **The early errors of sec-bind-targets-early-errors for the whole component**: `check-codes`
    reports one of the six codes at `s` exactly when there is a `bind:` directive at `s`, at any
    depth of the template, on a regular element, `svelte:element`, `svelte:window`, `svelte:document` or
    `svelte:body`, that breaks the rule of the code. No option, no `svelte-ignore` comment and no
    `warningFilter` removes it. -/
theorem reported_iff {k : XCode} (hk : k ∈ targetCodes) (s : Span) :
    Reports syn st jc co filtered c k s ↔ ∃ e d en, InTemplate c e ∧ .directive d ∈ e.attributes ∧
      d.kind = .bind ∧ d.span = s ∧ ElementName e en ∧ Violates d.name en e.attributes k := by
  unfold Reports
  rw [mem_checkAllScoped_iff syn st jc co filtered c hk, mem_checkBindings_iff _ hk]
  constructor
  · rintro ⟨v, hv, e, he, d, hd, hb, hs, en, hen, h⟩
    exact ⟨e, d, en, (mem_fragVisits_iff st c e).mp ⟨v, hv, he⟩, hd, hb, hs, hen, h⟩
  · rintro ⟨e, d, en, he, hd, hb, hs, hen, h⟩
    obtain ⟨v, hv, he⟩ := (mem_fragVisits_iff st c e).mpr he
    exact ⟨v, hv, e, he, d, hd, hb, hs, en, hen, h⟩

variable (hdi : DistinctItems c) {e : Element} (he : InTemplate c e) {d : Directive}
  (hd : .directive d ∈ e.attributes) (hk : d.kind = .bind)
include hdi he hd hk

omit hk in
/-- **bind.target.component**: for a `bind:` directive on a component element, `svelte:component` or
    `svelte:self`, `check-codes` reports none of the six codes, whatever the binding name (a name of
    the table such as `value` or `group`, or any other), the value and the attributes are: the
    rules do not apply. -/
theorem component_never (h : IsComponent e) {k : XCode} (hc : k ∈ targetCodes) :
    ¬ Reports syn st jc co filtered c k d.span := by
  rw [reported_iff syn st jc co filtered c hc]
  rintro ⟨e', d', en, he', hd', _, hs, hen, _⟩
  obtain ⟨rfl, _⟩ := hdi e' e he' he _ hd' _ hd hs
  exact component_no_name h en hen

variable {en : String} (hen : ElementName e en)
include hen

/-- `reported_iff` for one directive (sec-bind-targets-early-errors). -/
theorem at_directive_iff {k : XCode} (hc : k ∈ targetCodes) :
    Reports syn st jc co filtered c k d.span ↔ Violates d.name en e.attributes k := by
  rw [reported_iff syn st jc co filtered c hc]
  constructor
  · rintro ⟨e', d', en', he', hd', _, hs, hen', h⟩
    obtain ⟨rfl, h2⟩ := hdi e' e he' he _ hd' _ hd hs
    cases h2
    exact elementName_unique hen' hen ▸ h
  · exact fun h => ⟨e, d, en, he, hd, hk, rfl, hen, h⟩

/-- At most one of the six codes is reported for a directive (the order of ValidateBindTarget,
    sec-validatebindtarget). -/
theorem one_code {k k' : XCode} (hc : k ∈ targetCodes) (hc' : k' ∈ targetCodes)
    (h : Reports syn st jc co filtered c k d.span) (h' : Reports syn st jc co filtered c k' d.span) :
    k = k' :=
  violates_unique ((at_directive_iff syn st jc co filtered c hdi he hd hk hen hc).mp h)
    ((at_directive_iff syn st jc co filtered c hdi he hd hk hen hc').mp h')

/-! ## bind.target.unknown-name, bind.target.valid-elements, bind.target.invalid-elements -/

/-- **`bind_invalid_name`, both directions** (bind.target.unknown-name, bind.target.invalid-elements):
    it is reported exactly when the name is not in the table, or is one of the rows marked "any, not
    `svelte:window`, `svelte:document`" on one of these two elements. -/
theorem invalid_name_iff : Reports syn st jc co filtered c .bind_invalid_name d.span ↔
    ¬ BindingName d.name ∨ (NotOnWindow d.name ∧ WindowOrDocument en) := by
  rw [at_directive_iff syn st jc co filtered c hdi he hd hk hen (by decide)]
  constructor
  · intro h
    cases h with
    | unknown h => exact .inl h
    | excluded h h' => exact .inr ⟨h, h'⟩
  · rintro (h | ⟨h, h'⟩)
    · exact .unknown h
    · exact .excluded h h'

/-- **bind.target.unknown-name**: a name that is not a binding name of the table is rejected with
    `bind_invalid_name` on every bound element; and outside `svelte:window` and `svelte:document` this
    code means exactly that. -/
theorem unknown_name :
    (¬ BindingName d.name → Reports syn st jc co filtered c .bind_invalid_name d.span) ∧
      (¬ WindowOrDocument en →
        (Reports syn st jc co filtered c .bind_invalid_name d.span ↔ ¬ BindingName d.name)) := by
  rw [invalid_name_iff syn st jc co filtered c hdi he hd hk hen]
  exact ⟨.inl, fun h => ⟨fun h' => h'.elim id fun h' => absurd h'.2 h, .inl⟩⟩

omit hdi he hd hk hen in
/-- No two binding names of the table differ only in case (sec-bind-targets-table). -/
theorem names_lower : ∀ m ∈ names, ∀ n ∈ names,
    m.toList.map Char.toLower = n.toList.map Char.toLower → m = n := by decide +kernel

/-- **bind.target.unknown-name, case**: a name that differs from a binding name `m` of the table only
    in case (`bind:clientwidth`, `bind:VALUE`) is rejected. -/
theorem case_sensitive {m : String} (hm : BindingName m) (hne : d.name ≠ m)
    (hl : d.name.toList.map Char.toLower = m.toList.map Char.toLower) :
    Reports syn st jc co filtered c .bind_invalid_name d.span :=
  (unknown_name syn st jc co filtered c hdi he hd hk hen).1 fun h =>
    hne (names_lower _ ((bindingName_iff _).mp h) _ ((bindingName_iff _).mp hm) hl)

/-- **bind.target.unknown-name, a further colon**: a name that contains a colon (`bind:value:x`) is
    rejected. -/
theorem further_colon (h : ':' ∈ d.name.toList) :
    Reports syn st jc co filtered c .bind_invalid_name d.span :=
  (unknown_name syn st jc co filtered c hdi he hd hk hen).1 fun hn =>
    (by decide +kernel : ∀ n ∈ names, ':' ∉ n.toList) _ ((bindingName_iff _).mp hn) h

/-- **`bind_invalid_target`, both directions** (bind.target.valid-elements, bind.target.checked-type,
    bind.target.files-type, bind.target.svg-offset-width): it is reported exactly in these four
    cases. -/
theorem invalid_target_iff : Reports syn st jc co filtered c .bind_invalid_target d.span ↔
    (∃ l, Restricts d.name l ∧ en ∉ l) ∨
    (en = "input" ∧ d.name = "checked" ∧ OtherType e.attributes "checkbox") ∨
    (en = "input" ∧ d.name = "files" ∧ OtherType e.attributes "file") ∨
    (d.name = "offsetWidth" ∧ en ∈ svgElementNames) := by
  rw [at_directive_iff syn st jc co filtered c hdi he hd hk hen (by decide)]
  constructor
  · intro h
    cases h with
    | restricted h h' => exact .inl ⟨_, h, h'⟩
    | checked h h' h'' => exact .inr (.inl ⟨h', h, h''⟩)
    | files h h' h'' => exact .inr (.inr (.inl ⟨h', h, h''⟩))
    | offsetWidth h h' => exact .inr (.inr (.inr ⟨h, h'⟩))
  · rintro (⟨l, h, h'⟩ | ⟨h', h, h''⟩ | ⟨h', h, h''⟩ | ⟨h, h'⟩)
    · exact .restricted h h'
    · exact .checked h h' h''
    · exact .files h h' h''
    · exact .offsetWidth h h'

/-- **bind.target.valid-elements**: if the table restricts the name to the elements `l`, then
    `bind_invalid_target` is reported when the element name is not in `l`; when it is in `l`, only the
    rules for the type of `checked` and `files` can report it. So a binding restricted to `input` is
    rejected on `svelte:element`, whatever its tag. -/
theorem valid_elements {l : List String} (hr : Restricts d.name l) :
    (en ∉ l → Reports syn st jc co filtered c .bind_invalid_target d.span) ∧
      (d.name ≠ "checked" → d.name ≠ "files" →
        (Reports syn st jc co filtered c .bind_invalid_target d.span ↔ en ∉ l)) := by
  rw [invalid_target_iff syn st jc co filtered c hdi he hd hk hen]
  refine ⟨fun h => .inl ⟨l, hr, h⟩, fun h1 h2 => ⟨?_, fun h => .inl ⟨l, hr, h⟩⟩⟩
  rintro (⟨l', h, h'⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨h, _⟩)
  · exact restricts_unique h hr ▸ h'
  · exact absurd h h1
  · exact absurd h h2
  · have := restricts_table (h ▸ hr); cases this

/-- **bind.target.invalid-elements**: a binding marked "any, not `svelte:window`, `svelte:document`" is
    rejected with `bind_invalid_name` exactly on these two elements. -/
theorem invalid_elements_iff (hn : NotOnWindow d.name) :
    Reports syn st jc co filtered c .bind_invalid_name d.span ↔ WindowOrDocument en := by
  rw [invalid_name_iff syn st jc co filtered c hdi he hd hk hen]
  exact ⟨fun h => h.elim (fun h => absurd (.inr (.inl hn)) h) (·.2), fun h => .inr ⟨hn, h⟩⟩

/-! ## bind.target.general -/

/-- **bind.target.general, "subject to the rules below"**: a binding marked "any", on an element that the
    row does not exclude, whatever its element name is, is rejected only by the rules for the `type`,
    `multiple` and `contenteditable` attributes and for `offsetWidth`; never because of its name. -/
theorem general_iff (hn : (NotOnWindow d.name ∧ ¬ WindowOrDocument en) ∨ OnAny d.name) {k : XCode}
    (hc : k ∈ targetCodes) :
    Reports syn st jc co filtered c k d.span ↔
      (k = .attribute_invalid_type ∧ BadType d.name en e.attributes) ∨
      (k = .attribute_invalid_multiple ∧ BadMultiple d.name en e.attributes) ∨
      (k = .bind_invalid_target ∧ d.name = "offsetWidth" ∧ en ∈ svgElementNames) ∨
      (Content d.name ∧ ¬ BadType d.name en e.attributes ∧ ¬ BadMultiple d.name en e.attributes ∧
        ((k = .attribute_contenteditable_missing ∧ Absent e.attributes "contenteditable") ∨
          (k = .attribute_contenteditable_dynamic ∧
            ∃ a, First e.attributes "contenteditable" a ∧ Dynamic a.value))) := by
  rw [at_directive_iff syn st jc co filtered c hdi he hd hk hen hc, violates_allowed (.inr hn)]
  have h1 : d.name ≠ "checked" ∧ d.name ≠ "files" := by
    constructor <;> intro h <;> rw [h] at hn <;> rcases hn with ⟨hn, _⟩ | hn <;> revert hn <;> decide
  simp only [h1.1, h1.2, false_and, or_self, and_false, false_or]

/-- **bind.target.general, acceptance**: a binding marked "any" other than `innerHTML`, `innerText`,
    `textContent` and `offsetWidth` gives none of the six codes on any bound element that the row does
    not exclude, other than `input` and `select`: `svelte:element`, `svelte:body`, custom elements and SVG
    and MathML elements included. `offsetWidth` is accepted there when the element name is not an SVG
    element name. -/
theorem general_accepted (hn : (NotOnWindow d.name ∧ ¬ WindowOrDocument en) ∨ OnAny d.name)
    (hct : ¬ Content d.name) (hin : en ≠ "input") (hsel : en ≠ "select")
    (hsvg : d.name = "offsetWidth" → en ∉ svgElementNames) {k : XCode} (hc : k ∈ targetCodes) :
    ¬ Reports syn st jc co filtered c k d.span := by
  rw [general_iff syn st jc co filtered c hdi he hd hk hen hn hc]
  rintro (⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, h'⟩ | ⟨h, _⟩)
  · exact hin h
  · exact hsel h
  · exact hsvg h h'
  · exact hct h

/-- **bind.target.general for `this`** (and the exception for `this` in bind.target.input-type and
    bind.target.select-multiple): `bind:this` gives none of the six codes on any bound element, with any
    attributes. -/
theorem this_accepted (hn : d.name = "this") {k : XCode} (hc : k ∈ targetCodes) :
    ¬ Reports syn st jc co filtered c k d.span := by
  rw [general_iff syn st jc co filtered c hdi he hd hk hen (.inr (.inr hn)) hc]
  rintro (⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, h, _⟩ | ⟨h, _⟩)
  · exact h hn
  · exact h hn
  · rw [hn] at h; exact absurd h (by decide)
  · rw [hn] at h; exact absurd h (by decide)

/-- **bind.target.general for `focused`**: `bind:focused` is accepted on every bound element,
    `svelte:window` and `svelte:document` included; only the rules for a dynamic `type` of an `input`
    and a dynamic `multiple` of a `select` reject it. -/
theorem focused_iff (hn : d.name = "focused") {k : XCode} (hc : k ∈ targetCodes) :
    Reports syn st jc co filtered c k d.span ↔
      (k = .attribute_invalid_type ∧ BadType d.name en e.attributes) ∨
      (k = .attribute_invalid_multiple ∧ BadMultiple d.name en e.attributes) := by
  rw [general_iff syn st jc co filtered c hdi he hd hk hen (.inr (.inl hn)) hc]
  have h1 : ¬ d.name = "offsetWidth" := by rw [hn]; decide
  have h2 : ¬ Content d.name := by rw [hn]; decide
  simp only [h1, h2, false_and, and_false, or_false]

/-! ## bind.target.input-type, bind.target.checked-type, bind.target.files-type -/

/-- **bind.target.input-type**: `attribute_invalid_type` is reported exactly for a binding that the table
    accepts on the element, other than `this`, on an `input` whose `type` attribute has no value, or
    has a value that is not static text while the binding is not `value`. (A binding that the table
    rejects on `input` gets the code of the table.) -/
theorem input_type_iff : Reports syn st jc co filtered c .attribute_invalid_type d.span ↔
    TableAllows d.name en ∧ en = "input" ∧ d.name ≠ "this" ∧
      ∃ a, First e.attributes "type" a ∧
        (a.value = .boolean ∨ (Dynamic a.value ∧ d.name ≠ "value")) := by
  rw [at_directive_iff syn st jc co filtered c hdi he hd hk hen (by decide)]
  constructor
  · intro h; cases h with | type h h' => exact ⟨h, h'⟩
  · exact fun ⟨h, h'⟩ => .type h h'

/-- **bind.target.input-type, `bind:value`**: on an `input`, `bind:value` is rejected exactly when the
    `type` attribute has no value; a dynamic `type` is allowed. -/
theorem input_type_value (hi : en = "input") (hn : d.name = "value") :
    Reports syn st jc co filtered c .attribute_invalid_type d.span ↔
      ∃ a, First e.attributes "type" a ∧ a.value = .boolean := by
  rw [input_type_iff syn st jc co filtered c hdi he hd hk hen]
  constructor
  · rintro ⟨_, _, _, a, h, h' | ⟨_, h'⟩⟩
    · exact ⟨a, h, h'⟩
    · exact absurd hn h'
  · rintro ⟨a, h, h'⟩
    have hr : Restricts d.name ["input", "textarea", "select"] := by rw [hn]; exact .value
    exact ⟨.inl ⟨_, hr, by rw [hi]; decide⟩, hi, by rw [hn]; decide, a, h, .inl h'⟩

/-- **bind.target.checked-type**: for `bind:checked` on an `input`, `bind_invalid_target` is reported
    exactly when there is no `type` attribute, or it is static text other than `checkbox`; `radio` and
    `Checkbox` are other texts. -/
theorem checked_type_iff (hi : en = "input") (hn : d.name = "checked") :
    Reports syn st jc co filtered c .bind_invalid_target d.span ↔
      OtherType e.attributes "checkbox" := by
  rw [invalid_target_iff syn st jc co filtered c hdi he hd hk hen]
  constructor
  · rintro (⟨l, h, h'⟩ | ⟨_, _, h⟩ | ⟨_, h, _⟩ | ⟨h, _⟩)
    · cases restricts_unique h (.input (by rw [hn]; decide)); rw [hi] at h'; exact absurd (by decide) h'
    · exact h
    · rw [hn] at h; exact absurd h (by decide)
    · rw [hn] at h; exact absurd h (by decide)
  · exact fun h => .inr (.inl ⟨hi, hn, h⟩)

/-- **bind.target.files-type**: for `bind:files` on an `input`, `bind_invalid_target` is reported exactly
    when there is no `type` attribute, or it is static text other than `file`. -/
theorem files_type_iff (hi : en = "input") (hn : d.name = "files") :
    Reports syn st jc co filtered c .bind_invalid_target d.span ↔ OtherType e.attributes "file" := by
  rw [invalid_target_iff syn st jc co filtered c hdi he hd hk hen]
  constructor
  · rintro (⟨l, h, h'⟩ | ⟨_, h, _⟩ | ⟨_, _, h⟩ | ⟨h, _⟩)
    · cases restricts_unique h (.input (by rw [hn]; decide)); rw [hi] at h'; exact absurd (by decide) h'
    · rw [hn] at h; exact absurd h (by decide)
    · exact h
    · rw [hn] at h; exact absurd h (by decide)
  · exact fun h => .inr (.inr (.inl ⟨hi, hn, h⟩))

/-! ## bind.target.select-multiple, bind.target.svg-offset-width -/

/-- **bind.target.select-multiple**: `attribute_invalid_multiple` is reported exactly for a binding that
    the table accepts on the element, other than `this`, on a `select` whose `multiple` attribute has a
    value with an expression tag. So a valueless or static `multiple` attribute is allowed. -/
theorem select_multiple_iff : Reports syn st jc co filtered c .attribute_invalid_multiple d.span ↔
    TableAllows d.name en ∧ en = "select" ∧ d.name ≠ "this" ∧
      ∃ a, First e.attributes "multiple" a ∧ Dynamic a.value := by
  rw [at_directive_iff syn st jc co filtered c hdi he hd hk hen (by decide)]
  constructor
  · intro h; cases h with | multiple h h' => exact ⟨h, h'⟩
  · exact fun ⟨h, h'⟩ => .multiple h h'

/-- **bind.target.svg-offset-width**: for `bind:offsetWidth`, `bind_invalid_target` is reported exactly
    when the element name is an SVG element name (sec-namespaces), compared case-sensitively. The
    condition is on the name alone: nothing about the ancestors of the element, so nothing about
    its namespace, occurs in it. -/
theorem offset_width_iff (hn : d.name = "offsetWidth") :
    Reports syn st jc co filtered c .bind_invalid_target d.span ↔ en ∈ svgElementNames := by
  rw [invalid_target_iff syn st jc co filtered c hdi he hd hk hen]
  constructor
  · rintro (⟨l, h, h'⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h⟩)
    · have := restricts_table (hn ▸ h); cases this
    · rw [hn] at h; exact absurd h (by decide)
    · rw [hn] at h; exact absurd h (by decide)
    · exact h
  · exact fun h => .inr (.inr (.inr ⟨hn, h⟩))

/-- **bind.target.svg-offset-width, the other dimension bindings**: they, `offsetHeight` included, give
    none of the six codes on an SVG element. -/
theorem other_dimensions (hn : d.name ∈ ["clientWidth", "clientHeight", "offsetHeight", "contentRect",
      "contentBoxSize", "borderBoxSize", "devicePixelContentBoxSize"])
    (hs : en ∈ svgElementNames) {k : XCode} (hc : k ∈ targetCodes) :
    ¬ Reports syn st jc co filtered c k d.span := by
  have hne : ∀ w, w ∉ svgElementNames → en ≠ w := fun w h h' => h (h' ▸ hs)
  have h1 := (by decide : ∀ n ∈ ["clientWidth", "clientHeight", "offsetHeight", "contentRect",
      "contentBoxSize", "borderBoxSize", "devicePixelContentBoxSize"],
      NotOnWindow n ∧ ¬ Content n ∧ n ≠ "offsetWidth") _ hn
  refine general_accepted syn st jc co filtered c hdi he hd hk hen (.inl ⟨h1.1, ?_⟩) h1.2.1
    (hne _ (by decide)) (hne _ (by decide)) (fun h => absurd h h1.2.2) hc
  rintro (h | h)
  · exact hne _ (by decide) h
  · exact hne _ (by decide) h

/-- **bind.target.svg-offset-width, the names of the requirement**: `font` and `unknown` are rejected
    and `a` and `title` are not, wherever the element is. -/
theorem offset_width_names (hn : d.name = "offsetWidth") :
    (en = "font" ∨ en = "unknown" → Reports syn st jc co filtered c .bind_invalid_target d.span) ∧
      (en = "a" ∨ en = "title" → ∀ k ∈ targetCodes, ¬ Reports syn st jc co filtered c k d.span) := by
  constructor
  · intro h
    rw [offset_width_iff syn st jc co filtered c hdi he hd hk hen hn]
    rcases h with rfl | rfl <;> decide
  · intro h k hc
    have h2 : ¬ Content d.name := by rw [hn]; decide
    refine general_accepted syn st jc co filtered c hdi he hd hk hen (.inl ⟨?_, ?_⟩) h2 ?_ ?_
      (fun _ => ?_) hc
    · rw [hn]; decide
    all_goals rcases h with rfl | rfl <;> decide

/-! ## bind.target.contenteditable -/

/-- **bind.target.contenteditable, no attribute**: for `innerHTML`, `innerText` and `textContent` on an
    element other than `svelte:window` and `svelte:document`, `attribute_contenteditable_missing` is
    reported exactly when the start tag has no `contenteditable` attribute, unless an earlier step of
    ValidateBindTarget rejects the directive (a dynamic or valueless `type` of an `input`, a dynamic
    `multiple` of a `select`). Spread attributes do not count (`Absent`). -/
theorem contenteditable_missing_iff (hn : Content d.name) (hw : ¬ WindowOrDocument en)
    (h5 : ¬ BadType d.name en e.attributes) (h6 : ¬ BadMultiple d.name en e.attributes) :
    Reports syn st jc co filtered c .attribute_contenteditable_missing d.span ↔
      Absent e.attributes "contenteditable" := by
  rw [at_directive_iff syn st jc co filtered c hdi he hd hk hen (by decide)]
  constructor
  · intro h; cases h with | missing _ _ _ _ h => exact h
  · exact .missing hn hw h5 h6

/-- **bind.target.contenteditable, a dynamic value**: under the same conditions,
    `attribute_contenteditable_dynamic` is reported exactly when the `contenteditable` attribute has a
    value with an expression tag. -/
theorem contenteditable_dynamic_iff (hn : Content d.name) (hw : ¬ WindowOrDocument en)
    (h5 : ¬ BadType d.name en e.attributes) (h6 : ¬ BadMultiple d.name en e.attributes) :
    Reports syn st jc co filtered c .attribute_contenteditable_dynamic d.span ↔
      ∃ a, First e.attributes "contenteditable" a ∧ Dynamic a.value := by
  rw [at_directive_iff syn st jc co filtered c hdi he hd hk hen (by decide)]
  constructor
  · intro h; cases h with | dynamic _ _ _ _ h h' => exact ⟨_, h, h'⟩
  · rintro ⟨a, h, h'⟩; exact .dynamic hn hw h5 h6 h h'

/-- **bind.target.contenteditable, acceptance**: with a `contenteditable` attribute that has no value or
    is static text, whatever the text is (`false` included), the bindings give none of the six codes. -/
theorem contenteditable_static (hn : Content d.name) (hw : ¬ WindowOrDocument en)
    (h5 : ¬ BadType d.name en e.attributes) (h6 : ¬ BadMultiple d.name en e.attributes)
    {a : Attribute} (ha : First e.attributes "contenteditable" a)
    (hv : a.value = .boolean ∨ ∃ t, StaticText a.value t) {k : XCode} (hc : k ∈ targetCodes) :
    ¬ Reports syn st jc co filtered c k d.span := by
  have hnd : ¬ Dynamic a.value := by
    rcases value_cases a.value with ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, h, _⟩ | ⟨_, _, h, h'⟩
    · exact h
    · exact h
    · rcases hv with hv | ⟨t, hv⟩
      · rw [hv] at h'; cases h'
      · exact absurd hv (h t)
  rw [general_iff syn st jc co filtered c hdi he hd hk hen (.inl ⟨.inl hn, hw⟩) hc]
  rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h, _⟩ | ⟨_, _, _, ⟨_, h⟩ | ⟨_, a', h, h'⟩⟩)
  · exact h5 h
  · exact h6 h
  · rw [h] at hn; revert hn; decide
  · obtain ⟨l, r, hi, hna, _⟩ := ha
    exact h a (hi ▸ by simp) hna
  · rcases attr_cases e "contenteditable" with ⟨_, _, hu⟩ | ⟨b, _, _, hu, _⟩
    · exact hu a ha
    · exact hnd ((hu a' h).trans (hu a ha).symm ▸ h')

end

/-! ## bind.target.attribute-names -/

/-- The attributes that the rules look at (bind.target.attribute-names): those whose names are exactly
    `type`, `multiple` and `contenteditable`. -/
def ruleNames : List String := ["type", "multiple", "contenteditable"]

/-- The attributes of a start tag with one of these names, in order (bind.target.attribute-names). -/
def ruleAttributes (items : List AttrItem) : List Attribute :=
  items.filterMap (fun
    | .attribute a => if a.name ∈ ruleNames then some a else none
    | _ => none)

theorem find_rule (items : List AttrItem) {n : String} (hn : n ∈ ruleNames) :
    (items.filterMap (fun | .attribute a => some a | _ => none)).find? (·.name == n) =
      (ruleAttributes items).find? (·.name == n) := by
  unfold ruleAttributes
  induction items with
  | nil => rfl
  | cons i items ih =>
    cases i with
    | «attribute» a =>
      rw [List.filterMap_cons, List.filterMap_cons]
      dsimp only
      by_cases h : a.name ∈ ruleNames
      · rw [ite_eq_left h]; simp only [List.find?_cons, ih]
      · rw [ite_eq_right h]
        have : (a.name == n) = false := beq_eq_false_iff_ne.mpr fun h' => h (h' ▸ hn)
        simp only [List.find?_cons, this, ih]
    | _ => simpa using ih

theorem first_find (items : List AttrItem) {n : String} (hn : n ∈ ruleNames) (a : Attribute) :
    First items n a ↔ (ruleAttributes items).find? (·.name == n) = some a := by
  rw [← find_rule items hn]
  refine ((find_attribute (·.name == n) a items).trans ?_).symm
  unfold First
  simp only [beq_iff_eq, beq_eq_false_iff_ne]

theorem absent_find (items : List AttrItem) {n : String} (hn : n ∈ ruleNames) :
    Absent items n ↔ ∀ a ∈ ruleAttributes items, a.name ≠ n := by
  unfold Absent ruleAttributes
  constructor
  · intro h a ha
    obtain ⟨i, hi, h'⟩ := List.mem_filterMap.mp ha
    cases i with
    | «attribute» b =>
      dsimp only at h'
      split at h'
      · cases h'; exact h a hi
      · cases h'
    | _ => cases h'
  · intro h a ha hna
    refine h a (List.mem_filterMap.mpr ⟨_, ha, ?_⟩) hna
    dsimp only
    rw [ite_eq_left (hna ▸ hn)]

/-- The rules read a start tag only through `ruleAttributes` (bind.target.attribute-names). -/
theorem violates_names {n en : String} {items items' : List AttrItem}
    (h : ruleAttributes items = ruleAttributes items') (k : XCode) :
    Violates n en items k ↔ Violates n en items' k := by
  have key : ∀ {i i' : List AttrItem}, ruleAttributes i = ruleAttributes i' →
      Violates n en i k → Violates n en i' k := by
    intro i i' h hv
    have hf : ∀ {m}, m ∈ ruleNames → ∀ a, First i m a ↔ First i' m a := fun hm a => by
      rw [first_find i hm, first_find i' hm, h]
    have ha : ∀ {m}, m ∈ ruleNames → (Absent i m ↔ Absent i' m) := fun hm => by
      rw [absent_find i hm, absent_find i' hm, h]
    have ht : BadType n en i ↔ BadType n en i' := by
      unfold BadType; simp only [hf (m := "type") (by decide)]
    have ho : ∀ w, OtherType i w ↔ OtherType i' w := fun w => by
      unfold OtherType; simp only [hf (m := "type") (by decide), ha (m := "type") (by decide)]
    have hm : BadMultiple n en i ↔ BadMultiple n en i' := by
      unfold BadMultiple; simp only [hf (m := "multiple") (by decide)]
    cases hv with
    | unknown h => exact .unknown h
    | restricted h h' => exact .restricted h h'
    | excluded h h' => exact .excluded h h'
    | type h h' => exact .type h (ht.mp h')
    | checked h h' h'' => exact .checked h h' ((ho _).mp h'')
    | files h h' h'' => exact .files h h' ((ho _).mp h'')
    | multiple h h' => exact .multiple h (hm.mp h')
    | offsetWidth h h' => exact .offsetWidth h h'
    | missing h h' h5 h6 h8 =>
      exact .missing h h' (h5 ∘ ht.mpr) (h6 ∘ hm.mpr) ((ha (by decide)).mp h8)
    | dynamic h h' h5 h6 h8 h9 =>
      exact .dynamic h h' (h5 ∘ ht.mpr) (h6 ∘ hm.mpr) ((hf (by decide) _).mp h8) h9
  exact ⟨key h, key h.symm⟩

/-- An item that the rules do not consider: anything but an attribute named exactly `type`, `multiple` or
    `contenteditable` (bind.target.attribute-names). -/
def Ignored (i : AttrItem) : Prop := ∀ a, i = .attribute a → a.name ∉ ruleNames

theorem ruleAttributes_insert {i : AttrItem} (h : Ignored i) (l r : List AttrItem) :
    ruleAttributes (l ++ i :: r) = ruleAttributes (l ++ r) := by
  have : ruleAttributes [i] = [] := by
    cases i with
    | «attribute» a => simp [ruleAttributes, h a rfl]
    | _ => rfl
  unfold ruleAttributes at this ⊢
  rw [List.filterMap_append, List.filterMap_append, show i :: r = [i] ++ r from rfl,
    List.filterMap_append, this, List.nil_append]

section
variable (syn syn' : JsSyntax) (st st' : JsStatic) (jc jc' : JsCodes) (co co' : OptValue)
  (filtered filtered' : List String) {c c' : Component} (hdi : DistinctItems c)
  (hdi' : DistinctItems c') {e e' : Element} (he : InTemplate c e) (he' : InTemplate c' e')
  {d d' : Directive} (hd : .directive d ∈ e.attributes) (hd' : .directive d' ∈ e'.attributes)
  (hk : d.kind = .bind) (hk' : d'.kind = .bind) (hn : d.name = d'.name)
include hdi hdi' he he' hd hd' hk hk' hn

/-- **bind.target.attribute-names**: `check-codes` reports the same of the six codes for two `bind:`
    directives with the same name on elements of the same form and name whose attributes named exactly
    `type`, `multiple` and `contenteditable` are the same, whatever else is in the two start tags, the
    two components, the options and the answers of the oracles. -/
theorem attribute_names (hf : e.form = e'.form) (hen : e.name = e'.name)
    (ha : ruleAttributes e.attributes = ruleAttributes e'.attributes) {k : XCode}
    (hc : k ∈ targetCodes) :
    Reports syn st jc co filtered c k d.span ↔ Reports syn' st' jc' co' filtered' c' k d'.span := by
  have hname : ∀ en, ElementName e en ↔ ElementName e' en := by
    intro en
    rw [← elementName_iff, ← elementName_iff]
    unfold XCtx.boundElementName
    rw [hf, hen]
  by_cases h : ∃ en, ElementName e en
  · obtain ⟨en, h⟩ := h
    rw [at_directive_iff syn st jc co filtered c hdi he hd hk h hc,
      at_directive_iff syn' st' jc' co' filtered' c' hdi' he' hd' hk' ((hname en).mp h) hc,
      violates_names ha, hn]
  · rw [reported_iff _ _ _ _ _ _ hc, reported_iff _ _ _ _ _ _ hc]
    constructor
    · rintro ⟨e2, d2, en, h2, hd2, _, hs, hen2, _⟩
      obtain ⟨rfl, _⟩ := hdi e2 e h2 he _ hd2 _ hd hs
      exact absurd ⟨en, hen2⟩ h
    · rintro ⟨e2, d2, en, h2, hd2, _, hs, hen2, _⟩
      obtain ⟨rfl, _⟩ := hdi' e2 e' h2 he' _ hd2 _ hd' hs
      exact absurd ⟨en, (hname en).mpr hen2⟩ h

/-- **bind.target.attribute-names, one more item**: writing an item that the rules do not consider
    anywhere in the start tag changes none of the six codes: a spread attribute, an attribute such as
    `TYPE`, `MULTIPLE` or `CONTENTEDITABLE` (`ignored_case`), a directive or an attachment. -/
theorem ignored_item {i : AttrItem} {l r : List AttrItem} (hi : Ignored i)
    (hf : e.form = e'.form) (hen : e.name = e'.name) (h : e.attributes = l ++ i :: r)
    (h' : e'.attributes = l ++ r) {k : XCode} (hc : k ∈ targetCodes) :
    Reports syn st jc co filtered c k d.span ↔ Reports syn' st' jc' co' filtered' c' k d'.span :=
  attribute_names syn syn' st st' jc jc' co co' filtered filtered' hdi hdi' he he' hd hd' hk hk' hn hf
    hen (by rw [h, h', ruleAttributes_insert hi]) hc

end

/-- Spread attributes are not considered (bind.target.attribute-names). -/
theorem ignored_spread (x : Js) (s : Span) : Ignored (.spread x s) := fun _ h => by cases h

/-- An attribute whose name differs from `type`, `multiple` or `contenteditable` only in case is not
    considered (bind.target.attribute-names). -/
theorem ignored_case {a : Attribute} {n : String} (hn : n ∈ ruleNames) (hne : a.name ≠ n)
    (hl : a.name.toList.map Char.toLower = n.toList.map Char.toLower) : Ignored (.attribute a) := by
  intro a' h hm
  cases h
  exact hne ((by decide +kernel : ∀ m ∈ ruleNames, ∀ n ∈ ruleNames,
    m.toList.map Char.toLower = n.toList.map Char.toLower → m = n) _ hm _ hn hl)

/-- **bind.target.attribute-names, the example of the requirement**: `<input TYPE="checkbox"
    bind:checked>` is rejected with `bind_invalid_target`, as every `input` with `bind:checked` whose
    other attributes all have names other than `type`. -/
theorem uppercase_type (syn : JsSyntax) (st : JsStatic) (jc : JsCodes) (co : OptValue)
    (filtered : List String) (c : Component) (hdi : DistinctItems c) {e : Element}
    (he : InTemplate c e) {d : Directive} (hd : .directive d ∈ e.attributes) (hk : d.kind = .bind)
    (hf : e.form = .regular) (hen : e.name = "input") (hn : d.name = "checked")
    (ha : ∀ a, .attribute a ∈ e.attributes → a.name ≠ "type") :
    Reports syn st jc co filtered c .bind_invalid_target d.span :=
  (checked_type_iff syn st jc co filtered c hdi he hd hk (.regular hf) hen hn).mpr (.inl ha)

end SvelteStatic.Pkg11Bindings03
