/-
  Annex D.3 (SvelteStatic), work package 02-markup-07: the requirements about single elements and
  attributes, for the whole of `checkMarkup` on a component, one equivalence for each code:
  attr.name.invalid, attr.unquoted-sequence, attr.sequence-expression, attr.duplicate,
  attr.warning.illegal-colon, attr.warning.property-name, attr.warning.avoid-is, attr.warning.quoted,
  markup.textarea.value-conflict, markup.warning.self-closing, markup.warning.component-name-lowercase,
  markup.classify.special and markup.classify.slot-shadowroot.
-/
import SvelteStatic.Pkg02Markup07
import SvelteStatic.Pkg02Markup07Source
import SvelteStatic.Pkg02Markup07Rules
import SvelteStatic.Pkg14ElementDirectives01
import SvelteStatic.Pkg91AnnexBLegacy02Check

namespace SvelteStatic.Pkg02Markup07

open SvelteCore SvelteStatic.XCtx SvelteStatic.Pkg15Components02
open SvelteStatic.Pkg02Markup06 (ancOf FragAt checked visits_iff)
open SvelteStatic.Pkg16SpecialElements02 (Regular)

variable (syn : JsSyntax) (st : JsStatic) (jc : JsCodes) (co : OptValue) (filtered : List String) (c : Component)

/-! ## From one element to the component -/

/-- What can keep a diagnostic of the package away, apart from HTML comments: a component of a custom
    renderer is exempt from some codes (renderer.static.no-self-closing-warning,
    renderer.static.no-attribute-name-warnings, renderer.static.textarea), and a comment of a script
    (markup.ignore.script) or the `warningFilter` option (options.compile.warning-filter) can suppress a
    warning. -/
def Allowed (k : AnyCode) (s : Span) : Prop :=
  ((checked syn st jc co c).isCustomRenderer = true → rendererExempt k = false) ∧
  (k.severity = .warning → k.name ∉ (checked syn st jc co c).x.scriptIgnoreCodes s ∧ k.name ∉ filtered)

theorem reports_iff (y : XCtx) (k : AnyCode) (s : Span) : y.reports filtered ⟨k, s⟩ = true ↔
    (y.isCustomRenderer = true → rendererExempt k = false) ∧
    (k.severity = .warning → k.name ∉ y.x.scriptIgnoreCodes s ∧ k.name ∉ filtered) := by
  have sev : (k.severity == .warning) = true ↔ k.severity = .warning := by
    cases k.severity <;> simp <;> rfl
  show (!(y.isCustomRenderer && rendererExempt k) && !(k.severity == .warning &&
    ((y.x.scriptIgnoreCodes s).contains k.name || filtered.contains k.name))) = true ↔ _
  rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', Bool.and_eq_false_iff, Bool.and_eq_false_iff,
    Bool.or_eq_false_iff, ← Bool.not_eq_true (k.severity == .warning), sev]
  simp only [← Bool.not_eq_true, List.contains_iff_mem]
  refine and_congr ?_ ?_
  · cases y.isCustomRenderer <;> simp
  · by_cases h : k.severity = .warning <;> simp [h]

theorem mem_zipIdx_iff {l : List Node} {n : Node} {i : Nat} : (n, i) ∈ l.zipIdx ↔ l[i]? = some n := by
  rw [List.mem_zipIdx_iff_getElem?]

/-- **From the rules of one element to the component**: a code of the package is reported exactly for the
    elements of the template, at any depth, for which a requirement asks for it (`Finding`), if no
    comment and no option keeps it away. -/
theorem mem_checkMarkup {k : AnyCode} (hk : markupCode k = true) (s : Span) :
    (⟨k, s⟩ : XDiagnostic) ∈ checkMarkup syn st jc co filtered c ↔
      Allowed syn st jc co filtered c k s ∧
      ∃ v ∈ fragVisits st c, ∃ i e, v.nodes[i]? = some (.element e) ∧
        Finding (checked syn st jc co c) v.ancestors v.env e k s ∧
        Shown ((checked syn st jc co c).x.nodeIgnores v i) k := by
  unfold checkMarkup XCtx.checkMarkupElements
  rw [List.mem_append, or_iff_right (by rw [List.mem_filter]; simp [hk]), List.mem_filter, reports_iff, and_comm]
  refine and_congr_right fun _ => ?_
  rw [List.mem_flatMap]
  refine exists_congr fun v => and_congr_right fun _ => ?_
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨⟨n, i⟩, hn, h⟩
    cases n with
    | element e => exact ⟨i, e, mem_zipIdx_iff.mp hn, (mem_markupDiags _ _ _ _ _).mp h⟩
    | _ => cases h
  · rintro ⟨i, e, hi, h⟩
    exact ⟨(.element e, i), mem_zipIdx_iff.mpr hi, (mem_markupDiags _ _ _ _ _).mpr h⟩

/-- Every other code is reported as `checkAll` reports it (sec-diagnostic-codes). -/
theorem mem_checkMarkup_other {k : AnyCode} (hk : markupCode k = false) (s : Span) :
    (⟨k, s⟩ : XDiagnostic) ∈ checkMarkup syn st jc co filtered c ↔
      (⟨k, s⟩ : XDiagnostic) ∈ checkAll syn st jc co filtered c := by
  unfold checkMarkup XCtx.checkMarkupElements
  rw [List.mem_append, List.mem_filter, hk, or_iff_left]
  · simp
  · intro h
    obtain ⟨v, -, h⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
    obtain ⟨⟨n, i⟩, -, h⟩ := List.mem_flatMap.mp h
    cases n with
    | element e =>
      have := finding_code ((mem_markupDiags _ _ _ _ _).mp h).1
      rw [hk] at this; cases this
    | _ => cases h

/-- An element of the template with the constructs `anc` around it, innermost first
    (sec-fragments-syntax). -/
def At (anc : List Anc) (e : Element) : Prop := ∃ l, FragAt c anc l ∧ .element e ∈ l

/-- An element of the template as the walk of the model sees it: the visited fragment `v` and its index
    `i` in it (sec-fragments-syntax, sec-svelte-ignore-scope). -/
def Seen (v : FragVisit) (i : Nat) (e : Element) : Prop := v ∈ fragVisits st c ∧ v.nodes[i]? = some (.element e)

/-- The walk sees the elements of the template and no other (sec-fragments-syntax). -/
theorem at_iff (anc : List Anc) (e : Element) : At c anc e ↔ ∃ v i, Seen st c v i e ∧ v.ancestors = anc := by
  unfold At Seen
  constructor
  · rintro ⟨l, hF, he⟩
    obtain ⟨v, hv, rfl, rfl⟩ := (visits_iff st c anc l).mpr hF
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
    exact ⟨v, i, ⟨hv, hi⟩, rfl⟩
  · rintro ⟨v, i, ⟨hv, hi⟩, rfl⟩
    exact ⟨_, (visits_iff st c _ _).mp ⟨v, hv, rfl, rfl⟩, List.mem_of_getElem? hi⟩

/-- An error of the package is reported exactly for the elements that have it, whatever the comments and
    the `warningFilter` option say (markup.ignore.suppress is about warnings). -/
theorem error_iff {k : AnyCode} (hk : markupCode k = true) (he : k.severity = .error) (s : Span)
    {P : List Anc → Element → Prop}
    (hP : ∀ anc env e, Finding (checked syn st jc co c) anc env e k s ↔ P anc e) :
    (⟨k, s⟩ : XDiagnostic) ∈ checkMarkup syn st jc co filtered c ↔
      ((checked syn st jc co c).isCustomRenderer = true → rendererExempt k = false) ∧
      ∃ anc e, At c anc e ∧ P anc e := by
  rw [mem_checkMarkup syn st jc co filtered c hk]
  have hw : ¬ k.severity = .warning := by rw [he]; exact fun h => by cases h
  unfold Allowed Shown
  simp only [hw, false_implies, and_true]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨v, hv, i, e, hi, h⟩
    exact ⟨_, e, (at_iff st c _ _).mpr ⟨v, i, ⟨hv, hi⟩, rfl⟩, (hP _ _ _).mp h⟩
  · rintro ⟨anc, e, h, hp⟩
    obtain ⟨v, i, ⟨hv, hi⟩, rfl⟩ := (at_iff st c _ _).mp h
    exact ⟨v, hv, i, e, hi, (hP _ v.env _).mpr hp⟩

/-- The mode of the component decides the rules for values (sec-mode-determination). -/
theorem runes_iff : (checked syn st jc co c).x.runes = true ↔
    determineMode syn st (CheckOptions.ofCompile co) c = .runes := by
  show (determineMode syn st (CheckOptions.ofCompile co) c == .runes) = true ↔ _
  cases determineMode syn st (CheckOptions.ofCompile co) c <;> decide

/-! ## Errors -/

/-- **attr.name.invalid**: `attribute_invalid_name` is reported at `s` exactly when an attribute at `s` of
    a regular element or a `svelte:element` has a name that starts with an ASCII digit, `-` or `.`, or
    that contains one of the listed characters. No comment, option or mode changes this. -/
theorem attribute_invalid_name_iff (s : Span) :
    xdiag .attribute_invalid_name s ∈ checkMarkup syn st jc co filtered c ↔
      ∃ anc e, At c anc e ∧ Host anc e ∧ ∃ a, .attribute a ∈ e.attributes ∧ InvalidName a.name ∧ a.span = s := by
  refine (error_iff syn st jc co filtered c rfl rfl s fun anc env e => ?_).trans (and_iff_right fun _ => rfl)
  constructor
  · intro h; cases h with | name h1 h2 h3 => exact ⟨h1, _, h2, h3, rfl⟩
  · rintro ⟨h1, a, h2, h3, rfl⟩; exact .name h1 h2 h3

/-- **attr.unquoted-sequence**: `attribute_unquoted_sequence` is reported at `s` exactly when the
    component is in runes mode and an attribute at `s` of a regular element, a `svelte:element` or a
    component has an unquoted value of more than one chunk. In legacy mode it is reported nowhere.
    `IsThis`: the `this` attribute of `svelte:element` and `svelte:component` is not an attribute of the
    element (sec-svelte-element-static-semantics, sec-legacy-svelte-component). -/
theorem attribute_unquoted_sequence_iff (s : Span) :
    (⟨.base .attribute_unquoted_sequence, s⟩ : XDiagnostic) ∈ checkMarkup syn st jc co filtered c ↔
      determineMode syn st (CheckOptions.ofCompile co) c = .runes ∧
      ∃ anc e, At c anc e ∧ (Host anc e ∨ ComponentLike e) ∧
        ∃ a, .attribute a ∈ e.attributes ∧ ¬ IsThis e a ∧ UnquotedChunks a.value ∧ a.span = s := by
  refine (error_iff syn st jc co filtered c (P := fun anc e =>
    determineMode syn st (CheckOptions.ofCompile co) c = .runes ∧ (Host anc e ∨ ComponentLike e) ∧
      ∃ a, .attribute a ∈ e.attributes ∧ ¬ IsThis e a ∧ UnquotedChunks a.value ∧ a.span = s)
    rfl rfl s fun anc env e => ?_).trans ((and_iff_right fun _ => rfl).trans ?_)
  · constructor
    · intro h; cases h with | unquoted h0 h1 h2 h3 h4 => exact ⟨(runes_iff ..).mp h0, h1, _, h2, h3, h4, rfl⟩
    · rintro ⟨h0, h1, a, h2, h3, h4, rfl⟩; exact .unquoted ((runes_iff ..).mpr h0) h1 h2 h3 h4
  · constructor
    · rintro ⟨anc, e, h, h0, h1⟩; exact ⟨h0, anc, e, h, h1⟩
    · rintro ⟨h0, anc, e, h, h1⟩; exact ⟨anc, e, h, h0, h1⟩

/-- **attr.sequence-expression**: `attribute_invalid_sequence_expression` is reported at `s` exactly when
    - the component is in runes mode and the value of an attribute at `s` of a regular element or a
      `svelte:element` (or of a component, component.attr.sequence-expression) is an expression value, or
      a value that consists of exactly one expression chunk, whose expression is an unparenthesized
      sequence expression (`sequenceValue_iff`), or
    - there is an attach tag of a component with such an expression at `s`
      (component.attr.sequence-expression.attach). -/
theorem attribute_invalid_sequence_expression_iff (s : Span) :
    (⟨.base .attribute_invalid_sequence_expression, s⟩ : XDiagnostic) ∈ checkMarkup syn st jc co filtered c ↔
      ∃ anc e, At c anc e ∧
        ((determineMode syn st (CheckOptions.ofCompile co) c = .runes ∧ (Host anc e ∨ ComponentLike e) ∧
          ∃ a, .attribute a ∈ e.attributes ∧ ¬ IsThis e a ∧ SequenceValue syn a.value ∧ a.span = s) ∨
        ComponentLike e ∧ ∃ ex, .attach ex s ∈ e.attributes ∧ Unparenthesized syn ex) := by
  refine (error_iff syn st jc co filtered c rfl rfl s fun anc env e => ?_).trans (and_iff_right fun _ => rfl)
  constructor
  · intro h
    cases h with
    | sequence h0 h1 h2 h3 h4 => exact .inl ⟨(runes_iff ..).mp h0, h1, _, h2, h3, h4, rfl⟩
    | attach h1 h2 h3 => exact .inr ⟨h1, _, h2, h3⟩
  · rintro (⟨h0, h1, a, h2, h3, h4, rfl⟩ | ⟨h1, ex, h2, h3⟩)
    · exact .sequence ((runes_iff ..).mpr h0) h1 h2 h3 h4
    · exact .attach h1 h2 h3

/-- A value with several chunks is not checked: `a="x{y, z}"` is accepted (attr.sequence-expression). -/
theorem several_chunks {q : Quote} {cs : List Chunk} (h : cs.length ≠ 1) :
    ¬ SequenceValue syn (.chunks q cs) := by
  rw [sequenceValue_iff]
  rintro ⟨ex, -, ⟨_, _, h'⟩ | ⟨_, _, h'⟩⟩
  · cases h'
  · cases h'; exact h rfl

/-- **markup.textarea.value-conflict**: `textarea_invalid_content` is reported at `s` exactly when a
    `textarea` element with the span `s` has content (also only white space) and an attribute named
    `value`; not in a component of a custom renderer, for which the elements of HTML have no meaning
    (renderer.static.textarea). -/
theorem textarea_invalid_content_iff (s : Span) :
    (⟨.base .textarea_invalid_content, s⟩ : XDiagnostic) ∈ checkMarkup syn st jc co filtered c ↔
      (checked syn st jc co c).isCustomRenderer = false ∧
      ∃ anc e, At c anc e ∧ e.form = .regular ∧ e.name = "textarea" ∧ e.children ≠ [] ∧
        (∃ a, .attribute a ∈ e.attributes ∧ a.name = "value") ∧ e.span = s := by
  refine (error_iff syn st jc co filtered c rfl rfl s fun anc env e => ?_).trans (and_congr_left' ?_)
  · constructor
    · intro h; cases h with | textarea h1 h2 h3 h4 => exact ⟨((regular_iff _ _).mp h1).1, h2, h3, h4, rfl⟩
    · rintro ⟨h1, h2, h3, h4, rfl⟩
      refine .textarea ((regular_iff _ _).mpr ⟨h1, ?_⟩) h2 h3 h4
      unfold Ctx.isSlotElement Ctx.isTitleElement
      rw [h2]; simp
  · show (_ → true = false) ↔ _
    cases (checked syn st jc co c).isCustomRenderer <;> simp

/-- The error `svelte_meta_invalid_tag` is reported exactly for the elements with the form
    `special unknown` (markup.classify.special); `svelte_meta_invalid_tag_source` says which these are. -/
theorem svelte_meta_invalid_tag_iff (s : Span) :
    xdiag .svelte_meta_invalid_tag s ∈ checkMarkup syn st jc co filtered c ↔
      ∃ anc e, At c anc e ∧ e.form = .special .unknown ∧ e.span = s := by
  refine (error_iff syn st jc co filtered c rfl rfl s fun anc env e => ?_).trans (and_iff_right fun _ => rfl)
  constructor
  · intro h; cases h with | unknown h => exact ⟨h, rfl⟩
  · rintro ⟨h, rfl⟩; exact .unknown h

section
open SvelteSyntax SvelteSyntax.Build SvelteSyntax.Generated
open SvelteSyntax.Pkg02Markup03 (TagAt)
open SvelteSyntax.Pkg02Markup04 (Props Unicode kSvelte)

/-- **markup.classify.special, for every source text**: the abstract syntax `c` of a source text gets the
    error `svelte_meta_invalid_tag` at `s` exactly when an element with the span `s` has a tag name (`w`,
    the code points after `<` at its start) that begins with `svelte:` and is not one of the ten names of
    sec-classifyelement. With `svelte_form`, every other element with a `svelte:` name is the special
    element of its name. -/
theorem svelte_meta_invalid_tag_source {C : Build.Ctx} {X : Ext} {P : Props} {c : Component}
    (hX : ExtSound External.mayBeEmpty C.S X) (hU : Unicode P C.S X) (hP : P.Ok) (h : construct C X = some c)
    (s : Span) :
    xdiag .svelte_meta_invalid_tag s ∈ checkMarkup syn st jc co filtered c ↔
      ∃ anc e w, At c anc e ∧ TagAt C.S e.span.start w ∧ kSvelte <+: w ∧ cpsToString w ∉ specialNames ∧
        e.span = s := by
  rw [svelte_meta_invalid_tag_iff]
  refine exists_congr fun anc => exists_congr fun e => ?_
  constructor
  · rintro ⟨ha, hf, hs⟩
    obtain ⟨l, hF, he⟩ := ha
    obtain ⟨md, ho⟩ := Pkg02Markup06.occurs_of_frag hF _ he
    obtain ⟨i, v, m, ht⟩ := Pkg02Markup04.element_text hX hU hP h ho
    cases ht.begins
    obtain ⟨h1, h2⟩ := unknown_svelte hX hU hP h ho ht.tag hf
    exact ⟨v, ⟨l, hF, he⟩, ht.tag, h1, h2, hs⟩
  · rintro ⟨w, ha, x, h1, h2, hs⟩
    obtain ⟨l, hF, he⟩ := ha
    obtain ⟨md, ho⟩ := Pkg02Markup06.occurs_of_frag hF _ he
    rcases svelte_form hX hU hP h ho x h1 with ⟨h3, -⟩ | ⟨-, h3⟩
    · exact absurd h3 h2
    · exact ⟨⟨l, hF, he⟩, h3, hs⟩

end

/-! ## Warnings -/

/-- A warning of the package is reported exactly for the elements that have it, unless something
    suppresses it. -/
theorem warning_iff {k : XCode} (hk : markupCode (.ext k) = true) (s : Span) :
    xdiag k s ∈ checkMarkup syn st jc co filtered c ↔
      Allowed syn st jc co filtered c (.ext k) s ∧ ∃ v i e, Seen st c v i e ∧
        Finding (checked syn st jc co c) v.ancestors v.env e (.ext k) s ∧
        Shown ((checked syn st jc co c).x.nodeIgnores v i) (.ext k) := by
  refine (mem_checkMarkup syn st jc co filtered c hk s).trans (and_congr_right fun _ => ?_)
  constructor
  · rintro ⟨v, hv, i, e, hi, h⟩; exact ⟨v, i, e, ⟨hv, hi⟩, h⟩
  · rintro ⟨v, i, e, ⟨hv, hi⟩, h⟩; exact ⟨v, hv, i, e, hi, h⟩

/-- **attr.warning.illegal-colon**: `attribute_illegal_colon` is reported at `s` exactly when an attribute
    at `s` of a regular element, `svelte:element`, a component, `svelte:component` or `svelte:self` has a
    name that contains `:` and does not start with `xmlns:`, `xlink:` or `xml:`, unless a comment or the
    `warningFilter` option suppresses the warning. -/
theorem attribute_illegal_colon_iff (s : Span) :
    xdiag .attribute_illegal_colon s ∈ checkMarkup syn st jc co filtered c ↔
      Allowed syn st jc co filtered c (.ext .attribute_illegal_colon) s ∧ ∃ v i e, Seen st c v i e ∧
        (Host v.ancestors e ∨ ComponentLike e) ∧ (∃ a, .attribute a ∈ e.attributes ∧ IllegalColon a.name ∧ a.span = s) ∧
        "attribute_illegal_colon" ∉ (checked syn st jc co c).x.nodeIgnores v i := by
  rw [warning_iff syn st jc co filtered c rfl]
  refine and_congr_right fun _ => exists_congr fun v => exists_congr fun i => exists_congr fun e =>
    and_congr_right fun _ => ?_
  constructor
  · rintro ⟨h, hs⟩; cases h with | colon h1 h2 h3 => exact ⟨h1, ⟨_, h2, h3, rfl⟩, hs rfl⟩
  · rintro ⟨h1, ⟨a, h2, h3, rfl⟩, hs⟩; exact ⟨.colon h1 h2 h3, fun _ => hs⟩

/-- **attr.warning.property-name**: `attribute_invalid_property_name` is reported at `s` exactly when an
    attribute at `s` of a regular element or `svelte:element` is named `className` or `htmlFor`, unless
    the warning is suppressed (a comment, the `warningFilter` option, or a custom renderer,
    renderer.static.no-attribute-name-warnings). -/
theorem attribute_invalid_property_name_iff (s : Span) :
    xdiag .attribute_invalid_property_name s ∈ checkMarkup syn st jc co filtered c ↔
      Allowed syn st jc co filtered c (.ext .attribute_invalid_property_name) s ∧ ∃ v i e, Seen st c v i e ∧
        Host v.ancestors e ∧
        (∃ a, .attribute a ∈ e.attributes ∧ (a.name = "className" ∨ a.name = "htmlFor") ∧ a.span = s) ∧
        "attribute_invalid_property_name" ∉ (checked syn st jc co c).x.nodeIgnores v i := by
  rw [warning_iff syn st jc co filtered c rfl]
  refine and_congr_right fun _ => exists_congr fun v => exists_congr fun i => exists_congr fun e =>
    and_congr_right fun _ => ?_
  constructor
  · rintro ⟨h, hs⟩; cases h with | property h1 h2 h3 => exact ⟨h1, ⟨_, h2, h3, rfl⟩, hs rfl⟩
  · rintro ⟨h1, ⟨a, h2, h3, rfl⟩, hs⟩; exact ⟨.property h1 h2 h3, fun _ => hs⟩

/-- **attr.warning.avoid-is**: `attribute_avoid_is` is reported at `s` exactly when an attribute at `s` of a
    regular element or `svelte:element` is named `is`, unless the warning is suppressed (as for
    `attribute_invalid_property_name`). -/
theorem attribute_avoid_is_iff (s : Span) :
    (⟨.base .attribute_avoid_is, s⟩ : XDiagnostic) ∈ checkMarkup syn st jc co filtered c ↔
      Allowed syn st jc co filtered c (.base .attribute_avoid_is) s ∧ ∃ v i e, Seen st c v i e ∧
        Host v.ancestors e ∧ (∃ a, .attribute a ∈ e.attributes ∧ a.name = "is" ∧ a.span = s) ∧
        "attribute_avoid_is" ∉ (checked syn st jc co c).x.nodeIgnores v i := by
  rw [mem_checkMarkup syn st jc co filtered c rfl]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨v, hv, i, e, hi, h, hs⟩
    cases h with | avoidIs h1 h2 h3 => exact ⟨v, i, e, ⟨hv, hi⟩, h1, ⟨_, h2, h3, rfl⟩, hs rfl⟩
  · rintro ⟨v, i, e, ⟨hv, hi⟩, h1, ⟨a, h2, h3, rfl⟩, hs⟩
    exact ⟨v, hv, i, e, hi, .avoidIs h1 h2 h3, fun _ => hs⟩

/-- **attr.warning.quoted**: `attribute_quoted` is reported at `s` exactly when the component is in runes
    mode and an attribute at `s` of a component, `svelte:component`, `svelte:self` or a custom element (a
    regular element whose name contains `-` or that has an `is` attribute) has a quoted value consisting
    of a single expression chunk, unless the warning is suppressed. -/
theorem attribute_quoted_iff (s : Span) :
    xdiag .attribute_quoted s ∈ checkMarkup syn st jc co filtered c ↔
      determineMode syn st (CheckOptions.ofCompile co) c = .runes ∧
      Allowed syn st jc co filtered c (.ext .attribute_quoted) s ∧ ∃ v i e, Seen st c v i e ∧
        (ComponentLike e ∨ CustomTag e ∧ Regular (ancOf (.element e)) v.ancestors) ∧
        (∃ a, .attribute a ∈ e.attributes ∧ ¬ IsThis e a ∧ QuotedExpression a.value ∧ a.span = s) ∧
        "attribute_quoted" ∉ (checked syn st jc co c).x.nodeIgnores v i := by
  rw [warning_iff syn st jc co filtered c rfl]
  constructor
  · rintro ⟨ha, v, i, e, hv, h, hs⟩
    cases h with
    | quoted h0 h1 h2 h3 h4 =>
      exact ⟨(runes_iff ..).mp h0, ha, v, i, e, hv, h1, ⟨_, h2, h3, h4, rfl⟩, hs rfl⟩
  · rintro ⟨h0, ha, v, i, e, hv, h1, ⟨a, h2, h3, h4, rfl⟩, hs⟩
    exact ⟨ha, v, i, e, hv, .quoted ((runes_iff ..).mpr h0) h1 h2 h3 h4, fun _ => hs⟩

/-- **markup.warning.self-closing**: `element_invalid_self_closing_tag` is reported at `s` exactly when a
    regular element with the span `s` has a self-closing start tag, and its tag name, with every prefix
    matching `[a-zA-Z-]*:` removed (`Unprefixed`), is not a void element name, an SVG element name or a
    MathML element name; unless the warning is suppressed (as for `attribute_invalid_property_name`). -/
theorem element_invalid_self_closing_tag_iff (s : Span) :
    xdiag .element_invalid_self_closing_tag s ∈ checkMarkup syn st jc co filtered c ↔
      Allowed syn st jc co filtered c (.ext .element_invalid_self_closing_tag) s ∧ ∃ v i e, Seen st c v i e ∧
        Regular (ancOf (.element e)) v.ancestors ∧ e.ending = .selfClosing ∧
        (∃ r, Unprefixed e.name r ∧ isVoidName r = false ∧ r ∉ svgElementNames ∧ r ∉ mathmlElementNames) ∧
        e.span = s ∧ "element_invalid_self_closing_tag" ∉ (checked syn st jc co c).x.nodeIgnores v i := by
  rw [warning_iff syn st jc co filtered c rfl]
  refine and_congr_right fun _ => exists_congr fun v => exists_congr fun i => exists_congr fun e =>
    and_congr_right fun _ => ?_
  constructor
  · rintro ⟨h, hs⟩; cases h with | selfClosing h1 h2 h3 => exact ⟨h1, h2, h3, rfl, hs rfl⟩
  · rintro ⟨h1, h2, h3, rfl, hs⟩; exact ⟨.selfClosing h1 h2 h3, fun _ => hs⟩

/-- **markup.warning.component-name-lowercase**: `component_name_lowercase` is reported at `s` exactly when
    the tag name of a regular element with the span `s` resolves, in the scope of the element, to an
    import binding of the instance script or of the module script to which no reference of the component
    refers, unless a comment or the `warningFilter` option suppresses the warning. -/
theorem component_name_lowercase_iff (s : Span) :
    xdiag .component_name_lowercase s ∈ checkMarkup syn st jc co filtered c ↔
      Allowed syn st jc co filtered c (.ext .component_name_lowercase) s ∧ ∃ v i e, Seen st c v i e ∧
        Regular (ancOf (.element e)) v.ancestors ∧
        (∃ b, resolve v.env e.name = some b ∧ b.form = .import_ ∧ (b.scope = .instance ∨ b.scope = .module) ∧
          ∀ r ∈ refOccs syn st c, ∀ b', r.binding = some b' → ¬ (b.name = b'.name ∧ b.span = b'.span)) ∧
        e.span = s ∧ "component_name_lowercase" ∉ (checked syn st jc co c).x.nodeIgnores v i := by
  rw [warning_iff syn st jc co filtered c rfl]
  refine and_congr_right fun _ => exists_congr fun v => exists_congr fun i => exists_congr fun e =>
    and_congr_right fun _ => ?_
  constructor
  · rintro ⟨h, hs⟩; cases h with | lowercase h1 h2 => exact ⟨h1, h2, rfl, hs rfl⟩
  · rintro ⟨h1, h2, rfl, hs⟩; exact ⟨.lowercase h1 h2, fun _ => hs⟩

open SvelteSyntax in
/-- For the abstract syntax of a source text, no comment of a script suppresses a warning at an element
    of the template (markup.ignore.script): only the `warningFilter` option and a custom renderer count
    in `Allowed`. (`hj`: no JavaScript comment precedes an element of the template.) -/
theorem allowed_source {C : Build.Ctx} {X : Ext} {c : Component} (h : Build.construct C X = some c)
    (hX : ExtSound External.mayBeEmpty C.S X)
    (hj : ∀ anc l e, FragAt c anc l → .element e ∈ l → st.ignores e.span = []) {anc : List Anc} {e : Element}
    (ha : At c anc e) (k : AnyCode) :
    Allowed syn st jc co filtered c k e.span ↔
      ((checked syn st jc co c).isCustomRenderer = true → rendererExempt k = false) ∧
      (k.severity = .warning → k.name ∉ filtered) := by
  obtain ⟨l, hF, he⟩ := ha
  unfold Allowed
  rw [Pkg02Markup06.element_not_ignored syn st jc co h hX hj hF he]
  simp

/-! ## Codes that `checkAll` reports -/

/-- A code of `check`, other than those of the package and the two about compile options, is reported
    where `check` reports it; a warning only if the `warningFilter` option keeps it
    (sec-diagnostic-codes, options.compile.warning-filter). -/
theorem mem_base {k : Code} (h1 : baseCode k = false) (h2 : Rules.ok (.base k) = false)
    (h3 : rendererExempt (.base k) = false) (s : Span) :
    (⟨.base k, s⟩ : XDiagnostic) ∈ checkMarkup syn st jc co filtered c ↔
      diag k s ∈ check syn st (CheckOptions.ofCompile co) c ∧ (k.severity = .warning → k.name ∉ filtered) := by
  rw [mem_checkMarkup_other syn st jc co filtered c (show markupCode (.base k) = false from h1)]
  have sev : (k.severity == .warning) = true ↔ k.severity = .warning := by cases k.severity <;> simp <;> rfl
  have inner : ∀ p : XDiagnostic → Bool, (⟨.base k, s⟩ : XDiagnostic) ∈
      (check syn st (CheckOptions.ofCompile co) c).map XDiagnostic.ofBase ++ (checked syn st jc co c).rules.filter p ↔
      diag k s ∈ check syn st (CheckOptions.ofCompile co) c := by
    intro p
    rw [List.mem_append, or_iff_left, List.mem_map]
    · constructor
      · rintro ⟨⟨k', s'⟩, h, he⟩; cases he; exact h
      · intro h; exact ⟨_, h, rfl⟩
    · intro h
      have := Rules.rules_clean _ _ (List.mem_filter.mp h).1
      rw [h2] at this; cases this
  unfold checkAll
  dsimp only
  rw [List.mem_filter]
  refine and_congr ?_ ?_
  · split
    · rw [List.mem_filter]
      refine (and_iff_left ?_).trans (inner _)
      show (!rendererExempt (.base k)) = true
      rw [h3]; rfl
    · exact inner _
  · show (!(k.severity == .warning && filtered.contains k.name)) = true ↔ _
    rw [Bool.not_eq_true', Bool.and_eq_false_iff, ← Bool.not_eq_true, sev, ← Bool.not_eq_true, List.contains_iff_mem]
    by_cases h : k.severity = .warning <;> simp [h]

/-! ## Duplicate attributes -/

/-- **attr.duplicate**: `attribute_duplicate` is reported at `s` exactly when, in the start tag of an
    element of the template or of `<svelte:options>`, an item at `s` repeats an item before it
    (`Repeats`, `SameKey`): both are attributes or `bind:` directives, or both are `class:`
    directives, or both are `style:` directives, with the same name other than `this`; the
    names are compared case-sensitively, and spread attributes and other directives do not count. The
    start tags of top-level `script` and `style` elements have the same rule (`StaticRepeats`,
    source.static-attribute.duplicate). -/
theorem attribute_duplicate_iff (s : Span) :
    (⟨.base .attribute_duplicate, s⟩ : XDiagnostic) ∈ checkMarkup syn st jc co filtered c ↔
      (∃ e i, (InTemplate c e ∨ e ∈ c.options) ∧ Pkg14ElementDirectives01.Repeats e i ∧ itemSpan i = s) ∨
      Pkg14ElementDirectives01.StaticRepeats c s := by
  rw [mem_base syn st jc co filtered c rfl rfl rfl, and_iff_left (fun h => by cases h),
    Pkg14ElementDirectives01.mem_check_iff _ _ _ _ _ rfl]
  constructor
  · intro h
    generalize hd : diag .attribute_duplicate s = d at h
    cases h with
    | item _ hr => cases hr <;> cases hd
    | await => cases hd
    | arrow => cases hd
    | optionName => cases hd
    | optionValue => cases hd
    | duplicate he hr => cases hd; exact .inl ⟨_, _, he, hr, rfl⟩
    | static hr => cases hd; exact .inr hr
  · rintro (⟨e, i, he, hr, rfl⟩ | h)
    · exact .duplicate he hr
    · exact .static h

/-- An element is in the template when some constructs are around it (sec-fragments-syntax). -/
theorem inTemplate_at (st : JsStatic) (e : Element) : InTemplate c e ↔ ∃ anc, At c anc e := by
  rw [← mem_fragVisits_iff st c e]
  constructor
  · rintro ⟨v, hv, he⟩
    exact ⟨_, _, (visits_iff _ c _ _).mp ⟨v, hv, rfl, rfl⟩, he⟩
  · rintro ⟨anc, l, hF, he⟩
    obtain ⟨v, hv, rfl, rfl⟩ := (visits_iff _ c _ _).mpr hF
    exact ⟨v, hv, he⟩

/-! ## `slot` in a declarative shadow root -/

/-- **markup.classify.slot-shadowroot, the class**: an element named `slot` is a regular element exactly
    when some ancestor is a regular element with an attribute named `shadowrootmode`. `Regular` is the
    only relation that agrees with ClassifyElement (`Pkg16SpecialElements02.regular_unique`). -/
theorem slot_regular_iff {anc : List Anc} {e : Element} (hf : e.form = .regular) (hn : e.name = "slot") :
    Regular (ancOf (.element e)) anc ↔ ∃ inner n as outer, anc = inner ++ .element .regular n as :: outer ∧
      "shadowrootmode" ∈ as ∧ Regular (.element .regular n as) outer := by
  rw [Pkg16SpecialElements02.regular_classifies (ancOf (.element e)) anc]
  rw [show ancOf (.element e) = .element .regular "slot" (attrNames e.attributes) from by
    show Anc.element e.form e.name _ = _; rw [hf, hn]]
  constructor
  · rintro ⟨n, as, h, -, h2⟩
    cases h
    exact Classical.byContradiction fun h => h2 ⟨rfl, h⟩
  · intro h
    exact ⟨_, _, rfl, fun h => absurd h.1 (by decide), fun h' => h'.2 h⟩

/-- The codes about slot elements (legacy.slot.deprecated, legacy.slot.early.name,
    legacy.slot.early.name-default, legacy.slot.early.attribute). -/
def slotCodes : List Code :=
  [.slot_element_deprecated, .slot_element_invalid_name, .slot_element_invalid_name_default,
   .slot_element_invalid_attribute]

theorem fragAt_nodes {up : List Pkg91AnnexBLegacy02.Step} {l : List Node} (h : Pkg91AnnexBLegacy02.FragAt c up l) :
    FragAt c ((Pkg91AnnexBLegacy02.nodesOf up).map Pkg91AnnexBLegacy02.ancOf) l := by
  induction h with
  | root => exact .root
  | @nested up l r ms n _ hm ih =>
    have h1 : Pkg91AnnexBLegacy02.ancOf n = ancOf n := by
      cases n <;> first | rfl | (cases hm; done)
    show FragAt c (Pkg91AnnexBLegacy02.ancOf n :: _) ms
    rw [h1]
    refine .inside ih (n := n) (by simp) ?_
    cases n <;> simp_all [Pkg16SpecialElements01.subFragments, childFragments]

/-- **markup.classify.slot-shadowroot, no report**: a code about slot elements is reported only at an
    element named `slot` that has no regular element with an attribute named `shadowrootmode` around it. So
    a `slot` element in a declarative shadow root is not reported as a slot element, and the rules for
    regular elements apply to it (`slot_regular_iff` with the theorems above). -/
theorem slot_not_reported {k : Code} (hk : k ∈ slotCodes) {s : Span}
    (h : (⟨.base k, s⟩ : XDiagnostic) ∈ checkMarkup syn st jc co filtered c) :
    ∃ anc e, At c anc e ∧ e.span = s ∧ e.form = .regular ∧ e.name = "slot" ∧
      ¬ ∃ inner n as outer, anc = inner ++ .element .regular n as :: outer ∧
        "shadowrootmode" ∈ as ∧ Regular (.element .regular n as) outer := by
  have key : ∃ up l e, Pkg91AnnexBLegacy02.Occurs c up l e ∧ e.span = s ∧
      Pkg91AnnexBLegacy02.SlotElement (Pkg91AnnexBLegacy02.nodesOf up) e := by
    simp only [slotCodes, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl
    all_goals have h := ((mem_base syn st jc co filtered c rfl rfl rfl s).mp h).1
    · obtain ⟨-, -, up, l, e, h1, h2, h3, -⟩ := (Pkg91AnnexBLegacy02.slot_deprecated_iff ..).mp h
      exact ⟨up, l, e, h1, h2, h3⟩
    · obtain ⟨up, l, e, _, h1, h2, h3, -⟩ := (Pkg91AnnexBLegacy02.slot_name_iff ..).mp h
      exact ⟨up, l, e, h1, h2, h3⟩
    · obtain ⟨up, l, e, _, h1, h2, h3, -⟩ := (Pkg91AnnexBLegacy02.slot_name_default_iff ..).mp h
      exact ⟨up, l, e, h1, h2, h3⟩
    · obtain ⟨up, l, e, _, h1, h2, h3, -⟩ := (Pkg91AnnexBLegacy02.slot_item_iff ..).mp h
      exact ⟨up, l, e, h1, h2, h3⟩
  obtain ⟨up, l, e, ⟨r, ho⟩, h2, h3⟩ := key
  refine ⟨_, e, ⟨_, fragAt_nodes c ho, by simp⟩, h2, h3.1, h3.2.1, fun hs => ?_⟩
  have h4 := Pkg91AnnexBLegacy02.slotElement_iff.mpr h3
  have h5 := ((regular_iff _ _).mp ((slot_regular_iff h3.1 h3.2.1).mpr hs)).2
  rw [Bool.or_eq_false_iff] at h5
  rw [h5.1] at h4
  cases h4

end SvelteStatic.Pkg02Markup07
