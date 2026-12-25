/-
  Annex D.5 (SvelteStatic): theorems about the rules of the compile codes that `check` does not
  decide (sec-annex-d-static-codes-theorems). Every theorem is listed in
  SvelteStatic/AxiomsCodes.lean.
-/
import SvelteStatic.CodesRules

namespace SvelteStatic

open SvelteCore

/-! ## HTML structure (sec-html-structure) -/

/-- The element names that a start tag can close (the first column of the table of
    sec-closed-by-start-tag). -/
def closableNames : List String :=
  ["li", "dt", "dd", "p", "rt", "rp", "optgroup", "option", "thead", "tbody", "tfoot", "tr", "td", "th"]

/-- `List.lookup` finds an entry of the list. -/
theorem lookup_mem {β : Type} : ∀ (l : List (String × β)) (k : String) (v : β),
    l.lookup k = some v → (k, v) ∈ l
  | [], _, _, h => by simp at h
  | (k', v') :: l, k, v, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i hk
      have : k = k' := by simpa using hk
      subst this; simp at h; subst h; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (lookup_mem l k v h)

/-- **Implicit closing agrees with the content model**: whenever a start tag named `c` closes an
    open element named `p` (ClosesByStartTag(p, c), sec-closesbystarttag), IsValidChild(c, p) is
    false (sec-isvalidchild): the element that the HTML parser would not let `p` contain is never
    made a child of `p` by the supplemental syntax. The two tables of sec-html-structure are
    consistent. -/
theorem closesByStartTag_not_validChild (p c : String) (h : closesByStartTag p c = true) :
    isValidChild c p = false := by
  have hc : c ∈ closers p := by simpa [closesByStartTag] using h
  unfold closers at hc
  cases hl : closersTable.lookup p with
  | none => simp [hl] at hc
  | some l =>
    simp only [hl, Option.getD_some] at hc
    have hm := lookup_mem _ _ _ hl
    have hall : closersTable.all (fun q => q.2.all (fun c => !isValidChild c q.1)) = true := by
      simp [closersTable, isValidChild, contentRule, contentTable, closers, List.lookup,
        tableOnlyNames]
    have h1 := (List.all_eq_true.mp hall) (p, l) hm
    have h2 := (List.all_eq_true.mp h1) c hc
    simpa using h2

/-- The names of html.text-placement contain no `-` and are not `template`. -/
theorem textParents_plain : ∀ p ∈ XCtx.textParents, p.contains '-' = false ∧ p ≠ "template" := by
  simp [XCtx.textParents]

/-- **Text placement is IsValidChild of `#text`** (sec-isvalidchild: "Text is represented by the
    child name `#text`"): IsValidChild(`#text`, p) is false exactly for the names that
    html.text-placement lists. -/
theorem isValidChild_text_iff (p : String) :
    isValidChild "#text" p = false ↔ p ∈ XCtx.textParents := by
  constructor
  · intro h
    unfold isValidChild at h
    have h1 : ("#text".contains '-') = false := by simp
    have h2 : tableOnlyNames.contains "#text" = false := by decide
    cases hr : contentRule p with
    | none => simp [hr, tableOnlyNames] at h
    | some r =>
      have hm := lookup_mem _ _ _ hr
      have hall : contentTable.all (fun q =>
          (if q.2.direct.contains "#text" || q.2.descendant.contains "#text" then false
           else match q.2.only with
             | some l => l.contains "#text"
             | none => !tableOnlyNames.contains "#text") || XCtx.textParents.contains q.1) = true := by
        simp [contentTable, closers, closersTable, List.lookup, tableOnlyNames, XCtx.textParents]
      have hq := (List.all_eq_true.mp hall) (p, r) hm
      by_cases hd : p.contains '-' = true
      · simp [hd] at h
      · by_cases ht : p = "template"
        · subst ht; simp at h
        · have hv : (if r.direct.contains "#text" || r.descendant.contains "#text" then false
              else match r.only with
                | some l => l.contains "#text"
                | none => !tableOnlyNames.contains "#text") = false := by
            have hd' : p.contains '-' = false := by simpa using hd
            have ht' : (p == "template") = false := by simp [ht]
            rw [h1, hd', Bool.false_or, ite_eq_right_of_eq_false _ _ (eq_false (by simp)), ht',
              ite_eq_right_of_eq_false _ _ (eq_false (by simp)), hr] at h
            exact h
          simp only [hv, Bool.false_or] at hq
          simpa using hq
  · intro h
    simp only [XCtx.textParents, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [isValidChild, contentRule, contentTable, List.lookup]

/-- A custom element name never causes the parent check (html.placement.custom-elements). -/
theorem isValidChild_custom_child (c p : String) (h : c.contains '-' = true) :
    isValidChild c p = true := by
  simp [isValidChild, h]

/-- A custom element parent never causes the parent check (html.placement.custom-elements). -/
theorem isValidChild_custom_parent (c p : String) (h : p.contains '-' = true) :
    isValidChild c p = true := by
  simp [isValidChild, h]

/-- The children of a `template` element are not subject to the parent check
    (html.placement.template). -/
theorem isValidChild_template (c : String) : isValidChild c "template" = true := by
  simp [isValidChild]

/-- A custom element name never causes the ancestor check (html.placement.custom-elements). -/
theorem isValidDescendant_custom (c : String) (as : List String) (h : c.contains '-' = true) :
    isValidDescendant c as = true := by
  simp [isValidDescendant, h]

/-- **Blocks only downgrade the placement diagnostics to warnings**
    (html.placement.block-warning): when an `if`, `each`, `await` or `key` block lies between the
    element and every enclosing regular element that the walk reaches, the element gets no
    `node_invalid_placement` error. -/
theorem elementPlacement_blocked (ign : List String) (anc : List Anc) (c : String)
    (sp : Span) (h : ∀ q ∈ XCtx.enclosingRegulars anc false, q.2 = true) :
    xdiag .node_invalid_placement sp ∉ XCtx.elementPlacement ign anc c sp := by
  unfold XCtx.elementPlacement
  split
  · simp
  · rename_i p bp rest heq
    have hb : bp = true := h (p, bp) (by rw [heq]; exact List.mem_cons_self ..)
    intro hm
    simp only [List.mem_append, List.mem_flatMap] at hm
    rcases hm with hm | ⟨⟨⟨_, ba⟩, i⟩, hmem, hm⟩
    · split at hm
      · simp at hm
      · simp [XCtx.placementDiag, hb, XCtx.warn] at hm
        simp [xdiag] at hm
    · have hba : ba = true := h (_, ba) (by
        rw [heq]; exact List.mem_cons_of_mem _ (List.fst_mem_of_mem_zipIdx hmem))
      split at hm
      · simp at hm
      · simp [XCtx.placementDiag, hba, XCtx.warn] at hm
        simp [xdiag] at hm

/-- **html.placement.parent, end to end**: a regular element (not a slot element) of a fragment of
    the template, whose nearest enclosing regular element `p` is reached without a block in
    between and for which IsValidChild(name, p) is false, gets `node_invalid_placement` from
    `checkPlacement`. -/
theorem checkPlacement_parent (y : XCtx) (v : FragVisit) (hv : v ∈ y.x.visits) (e : Element)
    (i : Nat) (hi : v.nodes[i]? = some (.element e)) (hreg : e.form = .regular)
    (hslot : Ctx.isSlotElement v.ancestors e = false) (p : String) (rest : List (String × Bool))
    (henc : XCtx.enclosingRegulars v.ancestors false = (p, false) :: rest)
    (hinv : isValidChild e.name p = false) :
    xdiag .node_invalid_placement e.span ∈ y.checkPlacement := by
  unfold XCtx.checkPlacement
  simp only [List.mem_flatMap]
  refine ⟨v, hv, (.element e, i), ?_, ?_⟩
  · exact List.mem_zipIdx_iff_getElem?.mpr hi
  · simp only [hreg, hslot]
    simp only [Bool.not_false, Bool.and_true]
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide))]
    unfold XCtx.elementPlacement
    rw [henc]
    simp [hinv, XCtx.placementDiag]

/-! ## Bindings (sec-validatebindtarget) -/

/-- bind.target.unknown-name: a name that is not in the table is `bind_invalid_name` (step 2 of
    ValidateBindTarget); in particular, binding names are case-sensitive. -/
theorem validateBindTarget_unknown (d : Directive) (e : Element) (en : String)
    (h : bindTable d.name = none) : XCtx.validateBindTarget d e en = some .bind_invalid_name := by
  simp [XCtx.validateBindTarget, h]

/-- bind.target.general for `this`: `bind:this` is accepted on every bound element (the rules of
    ValidateBindTarget never reject it). -/
theorem validateBindTarget_this (d : Directive) (e : Element) (en : String) (h : d.name = "this") :
    XCtx.validateBindTarget d e en = none := by
  simp [XCtx.validateBindTarget, h, bindTable]

/-- bind.target.checked-type: `bind:checked` on an `input` without a `type` attribute is
    `bind_invalid_target`. -/
theorem validateBindTarget_checked_no_type (d : Directive) (e : Element) (h : d.name = "checked")
    (ht : (XCtx.plainAttrs e).find? (·.name == "type") = none) :
    XCtx.validateBindTarget d e "input" = some .bind_invalid_target := by
  simp [XCtx.validateBindTarget, h, bindTable, ht]

/-- bind.target.contenteditable: `bind:innerHTML` on a bound element other than `svelte:window`
    and `svelte:document` (where the table rejects it), `input` and `select` (whose steps of
    ValidateBindTarget come first) without a `contenteditable` attribute is
    `attribute_contenteditable_missing`. -/
theorem validateBindTarget_contenteditable_missing (d : Directive) (e : Element) (en : String)
    (h : d.name = "innerHTML") (hen : en ≠ "svelte:window" ∧ en ≠ "svelte:document")
    (hin : en ≠ "input") (hsel : en ≠ "select")
    (hc : (XCtx.plainAttrs e).find? (·.name == "contenteditable") = none) :
    XCtx.validateBindTarget d e en = some .attribute_contenteditable_missing := by
  simp [XCtx.validateBindTarget, h, bindTable, hen.1, hen.2, hin, hsel, hc]

/-- bind.target.component: the rules of ValidateBindTarget do not apply to components; a component
    has no element name. -/
theorem boundElementName_component (e : Element) (h : e.form = .component) :
    XCtx.boundElementName e = none := by
  simp [XCtx.boundElementName, h]

/-! ## Custom element names (sec-validatecustomelementtagname) -/

/-- options.ce.empty-tag: the empty tag name is accepted. -/
theorem validateTagName_empty : XCtx.validateTagName (some "") = none := by
  simp [XCtx.validateTagName]

/-- options.ce.tagname: a value that is not a String is `svelte_options_invalid_tagname`. -/
theorem validateTagName_none : XCtx.validateTagName none = some .svelte_options_invalid_tagname := rfl

/-- A tag name that TagNameRegExp matches contains `-` (the *valid custom element name* of HTML
    requires a hyphen). -/
theorem matchesTagName_hyphen (s : String) (h : XCtx.matchesTagName s = true) : '-' ∈ s.toList := by
  unfold XCtx.matchesTagName at h
  split at h
  · rename_i c cs hs
    simp only [Bool.and_eq_true, List.contains_iff_mem] at h
    rw [hs]
    exact List.mem_cons_of_mem _ h.2
  · simp at h

/-- options.ce.reserved: every reserved name is a valid custom element name and is rejected with
    `svelte_options_reserved_tagname` (step 4 of ValidateCustomElementTagName is reached). -/
theorem validateTagName_reserved :
    ∀ s ∈ XCtx.reservedTagNames, XCtx.validateTagName (some s) = some .svelte_options_reserved_tagname := by
  simp [XCtx.reservedTagNames, XCtx.validateTagName, XCtx.matchesTagName, XCtx.isTagNameChar]

/-- options.ce.tagname: an upper-case first letter is rejected (`My-el`). -/
theorem validateTagName_uppercase :
    XCtx.validateTagName (some "My-el") = some .svelte_options_invalid_tagname := by
  simp [XCtx.validateTagName, XCtx.matchesTagName]

/-! ## Compile options (sec-validatecompileoptions) -/

/-- Step 1 of ValidateCompileOptions: a value that is not an ordinary object is
    `options_invalid_value`. -/
theorem validate_not_object (o : OptValue) (h : ∀ ps, o ≠ .object ps) :
    Options.validate o = .error .options_invalid_value := by
  unfold Options.validate
  split
  · rename_i ps; exact absurd rfl (h ps)
  · rfl

/-- **Step 2 precedes step 3** (options.compile.unrecognised): an options object with a property
    whose name is neither an option of the table, nor a removed option name, nor the name of a
    property of %Object.prototype% is `options_unrecognised`, whatever the values of the other
    options are. -/
theorem validate_unrecognised (ps : List OptProp) (p : OptProp) (hp : p ∈ ps)
    (h1 : ¬ ∃ a, (p.key, a) ∈ Options.topRows) (h2 : p.key ∉ Options.removedErrors)
    (h3 : ¬ ∃ c, (p.key, c) ∈ Options.removedWarnings) (h4 : p.key ∉ Options.prototypeNames) :
    Options.validate (.object ps) = .error .options_unrecognised := by
  have hany : ps.any (fun p => !(Options.topRows.any (·.1 == p.key)) &&
      !Options.removedErrors.contains p.key && !(Options.removedWarnings.any (·.1 == p.key)) &&
      !Options.prototypeNames.contains p.key) = true := by
    rw [List.any_eq_true]
    refine ⟨p, hp, ?_⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rintro ⟨k, a⟩ hm rfl; exact h1 ⟨a, hm⟩
    · simpa using h2
    · rintro ⟨k, c⟩ hm rfl; exact h3 ⟨c, hm⟩
    · simpa using h4
  simp only [Options.validate]
  rw [ite_eq_left_of_eq_true _ _ (eq_true hany)]

/-- A function option accepts every function (sec-validatecompileoptions: "The accepted values of
    a function option include every function"); its result is validated when it is called. -/
theorem accepts_function (r : OptValue) :
    Options.accepts .function (.function r) = true ∧ Options.accepts .boolOrFunction (.function r) = true ∧
      Options.accepts .customRenderer (.function r) = true := ⟨rfl, rfl, rfl⟩

/-- options.compile.custom-renderer-value: a relative path is not an accepted
    `experimental.customRenderer`. -/
theorem accepts_customRenderer_relative (s : String) (h : Options.isRelativePath s = true) :
    Options.accepts .customRenderer (.string s) = false := by
  simp [Options.accepts, h]

/-- The undefined value is not defined (sec-validatecompileoptions). -/
@[simp] theorem isDefined_undefined : OptValue.undefined.isDefined = false := rfl

/-- A successful step of the `Except` monad passes its value on. -/
@[simp] theorem except_ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) :
    (Except.ok a >>= f) = f a := rfl

/-- A failed step of the `Except` monad keeps its error. -/
@[simp] theorem except_map_error {ε α β : Type} (e : ε) (f : α → β) :
    (f <$> (Except.error e : Except ε α)) = Except.error e := rfl

/-- options.compile.removed: an options object whose only property is a removed option that is an
    error, with a value other than undefined, is `options_removed`. -/
theorem validate_removed (k : String) (hk : k ∈ Options.removedErrors) (v : OptValue)
    (hv : v.isDefined = true) : Options.validate (.object [⟨k, v⟩]) = .error .options_removed := by
  simp only [Options.removedErrors, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp [Options.validate, Options.topRows, Options.removedErrors, Options.removedWarnings,
      Options.prototypeNames, OptValue.get, Options.checkValue, hv]

/-! ## The words of `svelte-ignore` comments (sec-svelteignorecodes) -/

/-- markup.ignore.unknown-code and markup.ignore.legacy-code never apply to a warning code. -/
theorem ignoreWordCode_warning (w : String) (h : w ∈ warningCodes) : ignoreWordCode w = none := by
  simp [ignoreWordCode, h]

/-- markup.ignore.legacy-code and markup.ignore.legacy-table: every code of the table
    *legacyCodes* is not a warning code, its replacement is the code that the table gives, which is
    a warning code, and in runes mode it gives `legacy_code`. -/
theorem ignoreWordCode_legacy : ∀ p ∈ Ctx.legacyCodes,
    p.1 ∉ warningCodes ∧ ignoreReplacement p.1 = p.2 ∧ p.2 ∈ warningCodes ∧
      ignoreWordCode p.1 = some .legacy_code := by
  decide

/-- markup.ignore.legacy-table in legacy mode: a comment `svelte-ignore w`, for every code `w` of
    the table, ignores the code that the table gives, so the warning with that code is not emitted
    (`Ctx.warn`, markup.ignore.suppress). -/
theorem ignoreCodes_legacyTable : ∀ p ∈ Ctx.legacyCodes,
    p.2 ∈ Ctx.ignoreCodes false (" svelte-ignore " ++ p.1 ++ " ") := by
  decide +kernel

/-! ## Style sheets (sec-style-early-errors-list) -/

/-- Step 3 of IsGlobalRelativeSelector: a relative selector that starts with a bare `:global` is
    global, whatever follows. -/
theorem isGlobalRelative_bare (cmb : Option CssCombinator) (sp sp' : Span)
    (ss : List CssSimpleSelector) :
    Css.isGlobalRelative ⟨cmb, .pseudoClass "global" none sp :: ss, sp'⟩ = true := by
  simp [Css.isGlobalRelative, Css.isGlobalPseudo, Css.isBareGlobal]

/-- A relative selector whose first simple selector is not a `:global` pseudo-class is not global
    (step 2 of IsGlobalRelativeSelector). -/
theorem isGlobalRelative_not_global (cmb : Option CssCombinator) (s : CssSimpleSelector)
    (ss : List CssSimpleSelector) (sp : Span) (h : Css.isGlobalPseudo s = false) :
    Css.isGlobalRelative ⟨cmb, s :: ss, sp⟩ = false := by
  simp [Css.isGlobalRelative, h]

/-- css.selector.leading-combinator: a rule without a parent rule whose first complex selector
    begins with a combinator gets `css_selector_invalid`. -/
theorem ruleDiags_leading (plt : Bool) (l : CssSelectorList) (block : List CssNode) (sp : Span)
    (c : CssComplexSelector) (hc : c ∈ l.selectors) (r : CssRelativeSelector)
    (hr : c.relatives.head? = some r) (hcmb : r.combinator.isSome = true) :
    xdiag .css_selector_invalid r.span ∈ Css.ruleDiags false plt l block sp := by
  unfold Css.ruleDiags
  simp only [List.mem_append]
  left; right
  simp only [Bool.false_eq_true, ↓reduceIte, List.mem_filterMap]
  exact ⟨c, hc, by simp [hr, hcmb]⟩

/-- The early errors of a complex selector (`complexDiags`) never include
    `css_nesting_selector_invalid_placement`: css.nesting.placement is a rule of the selector list
    of a rule (`ruleDiags`), not of a complex selector. -/
theorem complexDiags_no_nesting (c : CssComplexSelector) (inArgs : Bool) (sp : Span) :
    xdiag .css_nesting_selector_invalid_placement sp ∉ Css.complexDiags c inArgs := by
  intro h
  unfold Css.complexDiags at h
  simp only [List.mem_append, List.mem_flatMap] at h
  rcases h with (h | h) | ⟨r, _, ⟨s, i⟩, _, h⟩
  · split at h
    · split at h <;> simp_all [xdiag]
    · simp at h
  · split at h
    · split at h <;> simp_all [xdiag]
    · simp at h
  · split at h
    · simp at h
    · simp only [List.mem_append] at h
      rcases h with (h | h) | h
      · split at h
        · split at h <;> simp_all [xdiag]
        · simp at h
      · split at h <;> simp_all [xdiag]
      · split at h
        · split at h <;> simp_all [xdiag]
        · simp at h

/-- css.nesting.placement: a nesting selector of a rule that has a parent rule (through at-rules)
    is never `css_nesting_selector_invalid_placement`; nested rules may use `&`. -/
theorem ruleDiags_nested_nesting (plt : Bool) (l : CssSelectorList) (block : List CssNode)
    (sp sp' : Span) :
    xdiag .css_nesting_selector_invalid_placement sp' ∉ Css.ruleDiags true plt l block sp := by
  intro h
  unfold Css.ruleDiags at h
  simp only [List.mem_append, Bool.not_true] at h
  rcases h with ((((((h | h) | h) | h) | h) | h) | h)
  · simp only [List.mem_flatMap] at h
    obtain ⟨_, _, _, _, h⟩ := h
    simp only [List.mem_append] at h
    rcases h with ((h | h) | h) | h <;> (try split at h) <;> (try split at h) <;>
      simp_all [xdiag]
  · split at h <;> simp_all [xdiag]
  · split at h <;> simp_all [xdiag]
  · split at h <;> simp_all [xdiag]
  · simp at h
  · simp at h
  · simp only [List.mem_flatMap] at h
    obtain ⟨⟨c, a⟩, _, h⟩ := h
    exact complexDiags_no_nesting c a sp' h

/-! ## TypeScript (sec-typescript-early-errors) -/

/-- ts.invalid.namespace, accepted case: a namespace without `declare` whose body contains only
    interfaces, type aliases and `declare` declarations is not an early error. -/
theorem tsInvalid_namespace_types (all : List TsConstruct) (ms : List TsMember) (sp : Span)
    (amb : Bool) (h : ∀ m ∈ ms, m = .typeDecl ∨ m = .declared) :
    XCtx.tsInvalid all ⟨.namespace false ms, sp, amb⟩ = false := by
  have ht : XCtx.nsTypesOnly all (all.length + 1) ms = true := by
    simp only [XCtx.nsTypesOnly, List.all_eq_true]
    intro m hm
    rcases h m hm with rfl | rfl <;> rfl
  simp [XCtx.tsInvalid, ht]

/-- ts.invalid.namespace, rejected case: a namespace without `declare`, not inside an ambient
    body, whose body has a statement other than a type declaration, a `declare` declaration or a
    nested namespace is an early error. -/
theorem tsInvalid_namespace_other (all : List TsConstruct) (ms : List TsMember) (sp : Span)
    (h : TsMember.other ∈ ms) :
    XCtx.tsInvalid all ⟨.namespace false ms, sp, false⟩ = true := by
  have ht : XCtx.nsTypesOnly all (all.length + 1) ms = false := by
    simp only [XCtx.nsTypesOnly, List.all_eq_false]
    exact ⟨_, h, by simp⟩
  simp [XCtx.tsInvalid, ht]

/-- ts.invalid.namespace is recursive ("nested namespaces that satisfy this rule"): a namespace
    without `declare`, not inside an ambient body, whose body has a nested namespace without
    `declare` that contains a statement other than a type declaration is an early error. -/
theorem tsInvalid_namespace_nested (all : List TsConstruct) (ms ms' : List TsMember)
    (sp sp' : Span) (a' : Bool) (hm : TsMember.namespace sp' ∈ ms)
    (hf : all.find? (·.span == sp') = some ⟨.namespace false ms', sp', a'⟩)
    (ho : TsMember.other ∈ ms') :
    XCtx.tsInvalid all ⟨.namespace false ms, sp, false⟩ = true := by
  have hne : all ≠ [] := by intro h; simp [h] at hf
  obtain ⟨k, hk⟩ : ∃ k, all.length = k + 1 := by
    cases hl : all with
    | nil => exact absurd hl hne
    | cons _ t => exact ⟨t.length, by simp⟩
  have hin : XCtx.nsTypesOnly all (k + 1) ms' = false := by
    simp only [XCtx.nsTypesOnly, List.all_eq_false]
    exact ⟨_, ho, by simp⟩
  have ht : XCtx.nsTypesOnly all (all.length + 1) ms = false := by
    rw [hk]
    simp only [XCtx.nsTypesOnly, List.all_eq_false]
    refine ⟨_, hm, ?_⟩
    simp only [hf]
    simpa [XCtx.nsTypesOnly] using hin
  simp [XCtx.tsInvalid, ht]

/-- sec-typescript-early-errors: a construct inside the body of a `declare namespace`,
    `declare module` or `declare global` declaration is ambient and erased whatever it is. -/
theorem tsInvalid_ambient (all : List TsConstruct) (k : TsKind) (sp : Span) :
    XCtx.tsInvalid all ⟨k, sp, true⟩ = false := by
  simp [XCtx.tsInvalid]

/-! ## Bidirectional control characters (text.warning.bidi-js) -/

/-- text.warning.bidi-js: a string literal or template literal element of a fragment is reported
    exactly when its value contains a bidirectional control character. -/
theorem bidiLiteralSpans_iff (y : XCtx) (f : Js) (sp : Span) :
    sp ∈ y.bidiLiteralSpans f ↔
      ∃ v, (sp, v) ∈ y.jc.stringLiterals f ∧ v.toList.any XCtx.isBidi = true := by
  simp only [XCtx.bidiLiteralSpans, List.mem_filterMap]
  constructor
  · rintro ⟨⟨sp', v⟩, hm, h⟩
    split at h
    · cases h; exact ⟨v, hm, by assumption⟩
    · cases h
  · rintro ⟨v, hm, hb⟩
    exact ⟨(sp, v), hm, by simp [hb]⟩

/-! ## The words of `svelte-ignore` comments (sec-svelte-ignore-evaluation) -/

/-- markup.ignore.unknown-code and markup.ignore.legacy-code apply in runes mode only: in legacy
    mode an evaluation of SvelteIgnoreCodes emits no warning. -/
theorem wordDiags_legacy (y : XCtx) (h : y.x.runes = false) (d : String) (sp : Span) :
    y.wordDiags d sp = [] := by
  simp [XCtx.wordDiags, h]

/-- markup.ignore.no-node: the HTML comments of a fragment that contains only comments and text
    without bidirectional control characters (a comment followed only by text, or at the end of
    a fragment) cause no `unknown_code` or `legacy_code` warning for that fragment. -/
theorem htmlIgnoreDiags_no_node (y : XCtx) (v : FragVisit)
    (h : ∀ n ∈ v.nodes, (∃ cm, n = .comment cm) ∨ (∃ t, n = .text t ∧ XCtx.bidiRuns t.data = 0)) :
    y.htmlIgnoreDiags v = [] := by
  simp only [XCtx.htmlIgnoreDiags, List.flatMap_eq_nil_iff]
  rintro ⟨n, i⟩ hm
  rcases h n (List.fst_mem_of_mem_zipIdx hm) with ⟨cm, rfl⟩ | ⟨t, rfl, ht⟩
  · rfl
  · simp [ht]

/-! ## `checkAll` -/

/-- **The extended model keeps every error of `check`** in a component that is not a custom
    renderer component: the rules of `checkCodes` add diagnostics, and `svelte-ignore` comments and
    `warningFilter` remove warnings only (markup.ignore.script, options.compile.warning-filter). -/
theorem checkAll_keeps_errors (syn : JsSyntax) (st : JsStatic) (jc : JsCodes) (co : OptValue)
    (filtered : List String) (c : Component)
    (hcr : (XCtx.mk (mkCtx syn st (CheckOptions.ofCompile co) c) jc co).isCustomRenderer = false)
    (d : Diagnostic) (hd : d ∈ check syn st (CheckOptions.ofCompile co) c)
    (he : d.severity = .error) :
    XDiagnostic.ofBase d ∈ checkAll syn st jc co filtered c := by
  unfold checkAll
  simp only [hcr, Bool.false_eq_true, ↓reduceIte, List.mem_filter, List.mem_append, List.mem_map]
  refine ⟨Or.inl ⟨d, hd, rfl⟩, ?_⟩
  simp [XDiagnostic.ofBase, XDiagnostic.severity, AnyCode.severity, Diagnostic.severity] at he ⊢
  simp [he]

end SvelteStatic
