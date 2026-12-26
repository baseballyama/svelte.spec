/-
  Annex D.3 (SvelteStatic), work package 12-events-06: the static rules of event attributes
  (sec-event-attributes-static-semantics, sec-event-attributes-early-errors,
  sec-event-attributes-warnings) and the subcommand `check-events` of `svelte-model`.

  `check` decides the three codes of these clauses with three inaccuracies: it takes slot elements
  and title elements for regular elements, although ClassifyElement (sec-classifyelement) does not;
  it looks through one pair of parentheses only around a handler expression and not through
  TypeScript wrappers, which are erased first (sec-typescript-erasure); and the start tag of an
  element with `let:` directives does not see their names (sec-let-directive-scoping). `checkEvents`
  is `check` with these three codes computed by the rules of this file (`templateRules`,
  `mixedRule`).

  * event.early.invalid-handler: `invalid_handler_iff`, `no_expression_iff`
  * event.early.mixed: `mixed_iff`, `mixed_at`
  * event.warn.global-reference: `global_reference_iff`, `undeclared_iff`, `declared_scope`,
    `declared_let`, `global_reference_name`
  * event.attr.case-sensitive: `isEvent_iff`, `other_case`, `other_case_rules`
  * event.component.prop, the static half: `event_code_cause`
  * `checkEvents_other`: every other code is reported exactly when `check` reports it.

  The `_iff` theorems hold for every component, all options (so both modes) and all answers of the
  oracles; the elements are at any place of the template (`Occurs`, `PlaceAt`).
  See spec/93-annex-d-formal/05-static.md.
-/
import SvelteStatic.Pkg12Events06Walk
import SvelteStatic.Pkg91AnnexBLegacy01Scope
import SvelteStatic.Pkg91AnnexBLegacy02Slots
import SvelteStatic.Pkg09ControlFlow04
import SvelteStatic.Pkg10TemplateTags05Snippets
import SvelteStatic.EsCodesCommand

namespace SvelteStatic.Pkg12Events06

open SvelteCore
open SvelteStatic.Pkg15Components02 (ComponentLike form_beq mem_ite mem_attrs)
open SvelteStatic.Pkg11Bindings02 (Bare)
open SvelteStatic.Pkg91AnnexBLegacy01 (nodeEnv tagLets slotEnv hideLets namedSlot Slotless Slotted)
open SvelteStatic.Pkg91AnnexBLegacy02

/-! ## The definitions that `check-events` runs -/

/-- Whether an element is a regular element, which slot elements and title elements are not
    (sec-classifyelement), or a `svelte:element`. `anc` are its ancestors. -/
def isElement (anc : List Anc) (e : Element) : Bool :=
  (e.form == .regular && !Ctx.isSlotElement anc e && !Ctx.isTitleElement anc e) ||
    e.form == .special .element

/-- Whether an element is `svelte:window`, `svelte:document` or `svelte:body`
    (sec-event-special-elements). -/
def isTarget (e : Element) : Bool :=
  e.form == .special .window || e.form == .special .document || e.form == .special .body

/-- The codes of sec-event-attributes-early-errors and sec-event-attributes-warnings. -/
def EventCode (k : Code) : Bool :=
  k == .attribute_invalid_event_handler || k == .mixed_event_handler_syntaxes ||
    k == .attribute_global_event_reference

/-- Whether a value is unquoted and has several chunks (attr.unquoted-sequence), such as
    `{a}{b}`. -/
def severalUnquoted : AttrValue → Bool
  | .chunks .unquoted cs => decide (cs.length > 1)
  | _ => false

/-- event.early.invalid-handler for the attribute `a` of `e`. In runes mode an unquoted value with
    several chunks has the error of attr.unquoted-sequence, which is checked first. -/
def invalidHandler (runes : Bool) (anc : List Anc) (e : Element) (a : Attribute) : List Diagnostic :=
  if isElement anc e && a.name.startsWith "on" && decide (a.name.length > 2) &&
      a.value.singleExpression?.isNone && !(runes && severalUnquoted a.value) then
    [diag .attribute_invalid_event_handler a.span] else []

/-- event.warn.global-reference for the attribute `a` of `e`, whose start tag has the scopes `env`;
    `ign` are the codes that `svelte-ignore` comments suppress. -/
def globalReference (syn : JsSyntax) (env : Env) (ign : List String) (anc : List Anc) (e : Element)
    (a : Attribute) : List Diagnostic :=
  if Ctx.isEventAttribute a && (isTarget e || isElement anc e && decide (a.name.length > 2)) &&
      a.value.singleExpression?.any (fun ex => referenceName syn ex == some a.name) &&
      (resolve env a.name).isNone then
    Ctx.warn ign .attribute_global_event_reference a.span else []

/-- The rules of one attribute of the element `e`, which is the node `i` of the fragment `v`. -/
def attributeRules (x : Ctx) (v : FragVisit) (i : Nat) (e : Element) (a : Attribute) :
    List Diagnostic :=
  invalidHandler x.runes v.ancestors e a ++
    globalReference x.syn (nodeEnv x.st v (.element e)) (x.nodeIgnores v i) v.ancestors e a

/-- The attributes of a start tag. -/
def attrsOf (e : Element) : List Attribute :=
  e.attributes.filterMap (fun | .attribute a => some a | _ => none)

/-- The rules of the attributes of every element of the template. -/
def templateRules (x : Ctx) : List Diagnostic :=
  x.visits.flatMap (fun v => v.nodes.zipIdx.flatMap (fun p => match p.1 with
    | .element e => (attrsOf e).flatMap (attributeRules x v p.2 e)
    | _ => []))

/-- The regular elements and `svelte:element`s of the template, in the order of the walk. -/
def elementsOf (x : Ctx) : List Element :=
  x.visits.flatMap (fun v => v.nodes.filterMap (fun
    | .element e => if isElement v.ancestors e then some e else none
    | _ => none))

/-- The positions of the `on:` directives of an element (Annex B). -/
def onSpans (e : Element) : List Span :=
  e.attributes.filterMap (fun
    | .directive d => if d.kind == .on then some d.span else none
    | _ => none)

/-- event.early.mixed, at the first `on:` directive. -/
def mixedRule (x : Ctx) : List Diagnostic :=
  if (elementsOf x).any (fun e => (attrsOf e).any Ctx.isEventAttribute) then
    (((elementsOf x).flatMap onSpans).take 1).map (diag .mixed_event_handler_syntaxes)
  else []

/-- The diagnostics of a component: `check`, with the codes of event attributes computed by
    `templateRules` and `mixedRule`. The subcommand `check-events` runs this function. -/
def checkEvents (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component) :
    List Diagnostic :=
  (check syn st o c).filter (fun d => !EventCode d.code) ++
    (templateRules (mkCtx syn st o c) ++ mixedRule (mkCtx syn st o c)).filter
      (!(mkCtx syn st o c).suppressed ·)

/-- The subcommand `check-events` (sec-annex-d-core-executable). -/
def checkEventsCommand : Command where
  name := "check-events"
  summary := "static semantics: check, with the codes of event attributes as " ++
    "sec-event-attributes-early-errors and sec-event-attributes-warnings define them " ++
    "(input and output of check)"
  run := Es.runEach (runOne checkEvents)

/-! ## The notions of the requirements -/

/-- The name starts with the two code points `on`, and `t` are the code points after them
    (sec-iseventattribute). -/
def OnName (n : String) (t : List Char) : Prop := n.toList = 'o' :: 'n' :: t

/-- IsEventAttribute (sec-iseventattribute): the name starts with `on`, and the value is a single
    expression, `{e}`, `"{e}"` or `'{e}'`, or a shorthand (`OneExpression`). -/
def EventAttribute (a : Attribute) : Prop := (∃ t, OnName a.name t) ∧ OneExpression a.value

/-- "a regular element or a `svelte:element`" in the nodes `around`; slot elements and title
    elements are no regular elements (`RegularElement`, sec-classifyelement). -/
def PlainElement (around : List Node) (e : Element) : Prop :=
  RegularElement e around ∨ e.form = .special .element

/-- `svelte:window`, `svelte:document` or `svelte:body`. -/
def TargetElement (e : Element) : Prop :=
  e.form = .special .window ∨ e.form = .special .document ∨ e.form = .special .body

/-- An unquoted value with several chunks, such as `{a}{b}` (attr.unquoted-sequence). -/
def UnquotedSequence (v : AttrValue) : Prop :=
  ∃ c d cs, v = .chunks .unquoted (c :: d :: cs)

/-- The **handler expression** of a value (sec-event-attributes-syntax): the expression that is the
    whole value. -/
def HandlerExpression (v : AttrValue) (ex : Js) : Prop :=
  (∃ sh sp, v = .expression ex sh sp) ∨ ∃ q sp, v = .chunks q [.expression ex sp]

/-- The expression is the identifier `n`, in any number of parentheses; TypeScript wrappers are
    erased before (sec-typescript-erasure). -/
def IsIdentifier (syn : JsSyntax) (ex : Js) (n : String) : Prop :=
  ∃ f, Bare syn ex f ∧ syn.shape f = .identifier n

/-- The scopes of the start tag of `e`, an element in the nodes `up` whose fragment has the scopes
    `env` (sec-let-directive-scoping): `env`, and in front the `let:` directives of `e`. -/
def tagScopes (st : JsStatic) (up : List Step) (env : Env) (e : Element) : Env :=
  nodeEnv st ⟨.root, [], env, (nodesOf up).map ancOf, []⟩ (.element e)

/-! ## The functions compute these notions -/

theorem onName_iff (n : String) : n.startsWith "on" = true ↔ ∃ t, OnName n t := by
  rw [String.startsWith_string_iff]
  constructor
  · rintro ⟨t, h⟩; exact ⟨t, h.symm⟩
  · rintro ⟨t, h⟩; exact ⟨t, h.symm⟩

theorem onName_length {n : String} {t : List Char} (h : OnName n t) : n.length > 2 ↔ t ≠ [] := by
  rw [← String.length_toList, h]
  cases t <;> simp

/-- **IsEventAttribute** (sec-iseventattribute, event.attr.case-sensitive, event.attr.quoted). -/
theorem isEvent_iff (a : Attribute) : Ctx.isEventAttribute a = true ↔ EventAttribute a := by
  unfold Ctx.isEventAttribute EventAttribute
  rw [Bool.and_eq_true, onName_iff, oneExpression_iff]

theorem severalUnquoted_iff (v : AttrValue) : severalUnquoted v = true ↔ UnquotedSequence v := by
  unfold UnquotedSequence
  constructor
  · intro h
    unfold severalUnquoted at h
    split at h
    · rename_i cs
      match cs, h with
      | c :: d :: cs, _ => exact ⟨c, d, cs, rfl⟩
    · cases h
  · rintro ⟨c, d, cs, rfl⟩; simp [severalUnquoted]

theorem handler_iff (v : AttrValue) (ex : Js) :
    v.singleExpression? = some ex ↔ HandlerExpression v ex := by
  unfold HandlerExpression AttrValue.singleExpression?
  constructor
  · intro h
    split at h
    · cases h; exact .inl ⟨_, _, rfl⟩
    · cases h; exact .inr ⟨_, _, rfl⟩
    · cases h
  · rintro (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) <;> rfl

theorem target_iff (e : Element) : isTarget e = true ↔ TargetElement e := by
  simp only [isTarget, TargetElement, Bool.or_eq_true, form_beq, or_assoc]

theorem isElement_iff (around : List Node) (e : Element) :
    isElement (around.map ancOf) e = true ↔ PlainElement around e := by
  unfold isElement PlainElement RegularElement Pkg16SpecialElements02.Regular
  simp only [Bool.or_eq_true, Bool.and_eq_true, form_beq, Bool.not_eq_true', ← Bool.not_eq_true]
  refine or_congr ?_ Iff.rfl
  simp only [Ctx.isSlotElement, Ctx.isTitleElement, Bool.and_eq_true, form_beq, beq_iff_eq, ancOf,
    Anc.element.injEq, Bool.not_eq_true', ← Bool.not_eq_true]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨_, _, ⟨h1, rfl, rfl⟩, fun h => h3 ⟨⟨h1, h.1⟩, h.2⟩, fun h => h2 ⟨⟨h1, h.1⟩, h.2⟩⟩
  · rintro ⟨n, as, ⟨h1, rfl, rfl⟩, h2, h3⟩
    exact ⟨⟨h1, fun h => h3 ⟨h.1.2, h.2⟩⟩, fun h => h2 ⟨h.1.2, h.2⟩⟩

theorem mem_attrsOf {e : Element} {a : Attribute} : a ∈ attrsOf e ↔ .attribute a ∈ e.attributes :=
  mem_attrs

theorem mem_onSpans {e : Element} {sp : Span} :
    sp ∈ onSpans e ↔ ∃ d, .directive d ∈ e.attributes ∧ d.kind = .on ∧ d.span = sp := by
  unfold onSpans
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨i, hi, h⟩
    split at h
    · split at h
      · rename_i d hk
        cases h
        exact ⟨d, hi, (Pkg10TemplateTags05.kind_beq _ _).mp hk, rfl⟩
      · cases h
    · cases h
  · rintro ⟨d, hd, hk, rfl⟩
    exact ⟨_, hd, by simp [hk]; rfl⟩

theorem mem_warn {ign : List String} {k : Code} {sp : Span} {d : Diagnostic} :
    d ∈ Ctx.warn ign k sp ↔ k.name ∉ ign ∧ d = diag k sp := by
  unfold Ctx.warn
  rw [mem_ite_nil, List.contains_iff_mem, List.mem_singleton]

theorem mem_invalidHandler {runes : Bool} {around : List Node} {e : Element} {a : Attribute}
    {d : Diagnostic} : d ∈ invalidHandler runes (around.map ancOf) e a ↔
      (PlainElement around e ∧ (∃ t, OnName a.name t ∧ t ≠ []) ∧ ¬ OneExpression a.value ∧
        ¬ (runes = true ∧ UnquotedSequence a.value)) ∧
      d = diag .attribute_invalid_event_handler a.span := by
  unfold invalidHandler
  rw [mem_ite]
  refine and_congr_left' ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq, isElement_iff, onName_iff, oneExpression_none,
    Bool.not_eq_true', ← Bool.not_eq_true, severalUnquoted_iff, and_assoc]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨⟨t, h⟩, hl, h'⟩; exact ⟨⟨t, h, (onName_length h).mp hl⟩, h'⟩
  · rintro ⟨⟨t, h, hl⟩, h'⟩; exact ⟨⟨t, h⟩, (onName_length h).mpr hl, h'⟩

theorem mem_globalReference {syn : JsSyntax} {env : Env} {ign : List String} {around : List Node}
    {e : Element} {a : Attribute} {d : Diagnostic} :
    d ∈ globalReference syn env ign (around.map ancOf) e a ↔
      ((∃ t, OnName a.name t ∧ (TargetElement e ∨ PlainElement around e ∧ t ≠ [])) ∧
        (∃ ex, HandlerExpression a.value ex ∧ IsIdentifier syn ex a.name) ∧
        resolve env a.name = none ∧ Code.attribute_global_event_reference.name ∉ ign) ∧
      d = diag .attribute_global_event_reference a.span := by
  unfold globalReference
  split
  · rename_i h
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, isElement_iff, target_iff,
      isEvent_iff, Option.any_eq_true, beq_iff_eq, Pkg09ControlFlow04.referenceName_iff,
      handler_iff, Option.isNone_iff_eq_none] at h
    obtain ⟨⟨⟨⟨⟨t, ht⟩, _⟩, h1⟩, h2⟩, h3⟩ := h
    rw [mem_warn]
    refine and_congr_left' ⟨fun h => ⟨⟨t, ht, ?_⟩, h2, h3, h⟩, fun h => h.2.2.2⟩
    exact h1.imp id (fun h => ⟨h.1, (onName_length ht).mp h.2⟩)
  · rename_i h
    simp only [List.not_mem_nil, false_iff]
    rintro ⟨⟨⟨t, ht, h1⟩, h2, h3, _⟩, _⟩
    refine h ?_
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, isElement_iff, target_iff,
      isEvent_iff, Option.any_eq_true, beq_iff_eq, Pkg09ControlFlow04.referenceName_iff,
      handler_iff, Option.isNone_iff_eq_none]
    refine ⟨⟨⟨⟨⟨t, ht⟩, ?_⟩, h1.imp id (fun h => ⟨h.1, (onName_length ht).mpr h.2⟩)⟩, h2⟩, h3⟩
    obtain ⟨ex, hx, _⟩ := h2
    rw [← oneExpression_iff, (handler_iff _ _).mpr hx]; rfl

/-! ## From one attribute to the component -/

section
variable (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)

/-- The attribute `a` of an element `e` of the template: `e` stands in the nodes `up` after the
    nodes `l`, in a fragment with the scopes `env`. -/
def AttributeAt (up : List Step) (l : List Node) (env : Env) (e : Element) (a : Attribute) : Prop :=
  ∃ r, PlaceAt st c up (l ++ .element e :: r) env ∧ .attribute a ∈ e.attributes

/-- A diagnostic of `templateRules` is one of an attribute of an element of the template. -/
theorem mem_templateRules (d : Diagnostic) : d ∈ templateRules (mkCtx syn st o c) ↔
    ∃ up l env e a, AttributeAt st c up l env e a ∧
      (((PlainElement (nodesOf up) e ∧ (∃ t, OnName a.name t ∧ t ≠ []) ∧ ¬ OneExpression a.value ∧
          ¬ (determineMode syn st o c = .runes ∧ UnquotedSequence a.value)) ∧
        d = diag .attribute_invalid_event_handler a.span) ∨
       ((∃ t, OnName a.name t ∧ (TargetElement e ∨ PlainElement (nodesOf up) e ∧ t ≠ [])) ∧
          (∃ ex, HandlerExpression a.value ex ∧ IsIdentifier syn ex a.name) ∧
          resolve (tagScopes st up env e) a.name = none ∧
          ¬ IgnoredAt (mkCtx syn st o c).runes up l .attribute_global_event_reference) ∧
        d = diag .attribute_global_event_reference a.span) := by
  have hr : (mkCtx syn st o c).runes = true ↔ determineMode syn st o c = .runes := by
    simp [Ctx.runes, mkCtx]
  have key : ∀ {v up l r e a}, Knows up v → v.nodes = l ++ .element e :: r →
      (d ∈ attributeRules (mkCtx syn st o c) v l.length e a ↔ _) := fun {v up l r e a} hk hn => by
    unfold attributeRules
    rw [List.mem_append, hk.ancestors, mem_invalidHandler, mem_globalReference, hr,
      nodeIgnores_iff _ hk hn]
  unfold templateRules
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨v, hv, h⟩
    obtain ⟨up, hp, hk⟩ := visits_place hv
    obtain ⟨⟨n, i⟩, hn, h⟩ := List.mem_flatMap.mp h
    rw [List.mem_zipIdx_iff_getElem?] at hn
    cases n with
    | element e =>
      obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hn
      have hs : v.nodes = v.nodes.take i ++ .element e :: v.nodes.drop (i + 1) := by
        have he' : v.nodes[i] = .element e := he
        rw [← he', List.getElem_cons_drop, List.take_append_drop]
      have hl : (v.nodes.take i).length = i := by simp; omega
      obtain ⟨a, ha, h⟩ := List.mem_flatMap.mp h
      have h' := (key (a := a) hk hs).mp (by rw [hl]; exact h)
      refine ⟨up, v.nodes.take i, v.env, e, a, ⟨_, hs ▸ hp, mem_attrsOf.mp ha⟩, ?_⟩
      unfold tagScopes
      rw [← hk.ancestors]
      exact h'
    | _ => cases h
  · rintro ⟨up, l, env, e, a, ⟨r, hp, ha⟩, h⟩
    obtain ⟨v, hv, hn, he, hk⟩ := place_visits hp
    refine ⟨v, hv, List.mem_flatMap.mpr ⟨(.element e, l.length), ?_, ?_⟩⟩
    · rw [List.mem_zipIdx_iff_getElem?, hn]; simp
    · refine List.mem_flatMap.mpr ⟨a, mem_attrsOf.mpr ha, (key hk hn).mpr ?_⟩
      unfold tagScopes at h
      rw [← hk.ancestors, ← he] at h
      exact h

/-- The elements that `mixedRule` looks at are the regular elements and `svelte:element`s of the
    template. -/
theorem mem_elementsOf (e : Element) : e ∈ elementsOf (mkCtx syn st o c) ↔
    ∃ up l, Occurs c up l e ∧ PlainElement (nodesOf up) e := by
  unfold elementsOf
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨v, hv, h⟩
    obtain ⟨up, hf, hk⟩ := fragVisits_place hv
    obtain ⟨n, hn, h⟩ := List.mem_filterMap.mp h
    split at h
    · split at h
      · rename_i e' hp
        cases h
        obtain ⟨l, r, hs⟩ := List.append_of_mem hn
        rw [hk.ancestors, isElement_iff] at hp
        exact ⟨up, l, ⟨r, hs ▸ hf⟩, hp⟩
      · cases h
    · cases h
  · rintro ⟨up, l, ⟨r, hf⟩, hp⟩
    obtain ⟨v, hv, hn, hk⟩ := place_fragVisits st hf
    refine ⟨v, hv, List.mem_filterMap.mpr ⟨.element e, by rw [hn]; simp, ?_⟩⟩
    rw [hk.ancestors]
    exact ite_eq_left ((isElement_iff _ _).mpr hp)

/-- The template contains an event attribute on a regular element or `svelte:element`
    (event.early.mixed). -/
def HasEventAttribute : Prop :=
  ∃ up l e a, Occurs c up l e ∧ PlainElement (nodesOf up) e ∧ .attribute a ∈ e.attributes ∧
    EventAttribute a

/-- The template contains, at `sp`, an `on:` directive on a regular element or `svelte:element`
    (event.early.mixed). -/
def OnDirectiveAt (sp : Span) : Prop :=
  ∃ up l e d, Occurs c up l e ∧ PlainElement (nodesOf up) e ∧ .directive d ∈ e.attributes ∧
    d.kind = .on ∧ d.span = sp

theorem mem_mixedRule (d : Diagnostic) : d ∈ mixedRule (mkCtx syn st o c) ↔
    HasEventAttribute c ∧ ∃ sp ∈ ((elementsOf (mkCtx syn st o c)).flatMap onSpans).take 1,
      d = diag .mixed_event_handler_syntaxes sp := by
  have he : (elementsOf (mkCtx syn st o c)).any (fun e => (attrsOf e).any Ctx.isEventAttribute) =
      true ↔ HasEventAttribute c := by
    simp only [List.any_eq_true, mem_elementsOf, mem_attrsOf, isEvent_iff]
    constructor
    · rintro ⟨e, ⟨up, l, h1, h2⟩, a, h3, h4⟩; exact ⟨up, l, e, a, h1, h2, h3, h4⟩
    · rintro ⟨up, l, e, a, h1, h2, h3, h4⟩; exact ⟨e, ⟨up, l, h1, h2⟩, a, h3, h4⟩
  unfold mixedRule
  split
  · rename_i h
    rw [he] at h
    rw [List.mem_map]
    exact ⟨fun ⟨sp, h1, h2⟩ => ⟨h, sp, h1, h2.symm⟩, fun ⟨_, sp, h1, h2⟩ => ⟨sp, h1, h2.symm⟩⟩
  · rename_i h
    rw [he] at h
    exact ⟨(fun h' => by cases h'), fun h' => absurd h'.1 h⟩

theorem mem_onDirectives (sp : Span) :
    sp ∈ (elementsOf (mkCtx syn st o c)).flatMap onSpans ↔ OnDirectiveAt c sp := by
  simp only [List.mem_flatMap, mem_elementsOf, mem_onSpans]
  constructor
  · rintro ⟨e, ⟨up, l, h1, h2⟩, d, h3, h4, h5⟩; exact ⟨up, l, e, d, h1, h2, h3, h4, h5⟩
  · rintro ⟨up, l, e, d, h1, h2, h3, h4, h5⟩; exact ⟨e, ⟨up, l, h1, h2⟩, d, h3, h4, h5⟩

theorem rule_codes {d : Diagnostic}
    (h : d ∈ templateRules (mkCtx syn st o c) ++ mixedRule (mkCtx syn st o c)) :
    EventCode d.code = true := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨_, _, _, _, _, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := (mem_templateRules syn st o c d).mp h <;> rfl
  · obtain ⟨_, _, _, rfl⟩ := (mem_mixedRule syn st o c d).mp h; rfl

/-- **Every other code** is reported by `checkEvents` exactly when `check` reports it. -/
theorem checkEvents_other {d : Diagnostic} (h : EventCode d.code = false) :
    d ∈ checkEvents syn st o c ↔ d ∈ check syn st o c := by
  unfold checkEvents
  simp only [List.mem_append, List.mem_filter, h, Bool.not_false, and_true, or_iff_left_iff_imp]
  intro h'
  rw [rule_codes syn st o c (List.mem_append.mpr h'.1)] at h; cases h

/-- What `checkEvents` reports with one of the three codes. -/
theorem mem_event {d : Diagnostic} (h : EventCode d.code = true) :
    d ∈ checkEvents syn st o c ↔
      (d ∈ templateRules (mkCtx syn st o c) ∨ d ∈ mixedRule (mkCtx syn st o c)) ∧
        (mkCtx syn st o c).suppressed d = false := by
  unfold checkEvents
  simp only [List.mem_append, List.mem_filter, h, Bool.not_true, Bool.false_eq_true, and_false,
    false_or, Bool.not_eq_true']

variable (sp : Span)

/-! ## event.early.invalid-handler -/

/-- **event.early.invalid-handler**, both directions, in every component and both modes:
    `attribute_invalid_event_handler` is reported at `sp` exactly when `sp` is an attribute of a
    regular element or of a `svelte:element`, at any place of the template, whose name starts with
    `on` and has more code points, and whose value is not a single expression. The only exception is
    the unquoted value with several chunks in runes mode (`onclick={a}{b}`), for which
    attr.unquoted-sequence gives an error of its own. `no_expression_iff` lists the values. -/
theorem invalid_handler_iff : diag .attribute_invalid_event_handler sp ∈ checkEvents syn st o c ↔
    ∃ up l e a, Occurs c up l e ∧ PlainElement (nodesOf up) e ∧ .attribute a ∈ e.attributes ∧
      a.span = sp ∧ (∃ t, OnName a.name t ∧ t ≠ []) ∧ ¬ OneExpression a.value ∧
      ¬ (determineMode syn st o c = .runes ∧ UnquotedSequence a.value) := by
  rw [mem_event _ _ _ _ rfl, suppressed_error _ _ rfl, mem_templateRules]
  simp only [and_true]
  constructor
  · rintro (⟨up, l, env, e, a, ⟨r, hp, ha⟩, h⟩ | h)
    · rcases h with ⟨⟨h1, h2, h3, h4⟩, h⟩ | ⟨_, h⟩
      · cases h; exact ⟨up, l, e, a, ⟨r, hp.frag⟩, h1, ha, rfl, h2, h3, h4⟩
      · cases h
    · obtain ⟨_, _, _, h⟩ := (mem_mixedRule syn st o c _).mp h; cases h
  · rintro ⟨up, l, e, a, ⟨r, hf⟩, h1, ha, rfl, h2, h3, h4⟩
    obtain ⟨env, hp⟩ := place_of_frag (st := st) hf
    exact .inl ⟨up, l, env, e, a, ⟨r, hp, ha⟩, .inl ⟨⟨h1, h2, h3, h4⟩, rfl⟩⟩

/-- **event.early.invalid-handler, "the attribute does not have an expression value"**: it has no
    value, or it is a list of chunks with a text chunk (a text, or text and expressions), or one
    with no or several expressions. -/
theorem no_expression_iff (v : AttrValue) : ¬ OneExpression v ↔ v = .boolean ∨
    ∃ q cs, v = .chunks q cs ∧ ((∃ raw t s, .text raw t s ∈ cs) ∨ cs.length ≠ 1) := by
  cases v with
  | boolean => simp [OneExpression]
  | expression e sh s => simp [OneExpression]
  | chunks q cs =>
    simp only [OneExpression, reduceCtorEq, exists_false, false_or, AttrValue.chunks.injEq]
    constructor
    · intro h
      refine ⟨q, cs, ⟨rfl, rfl⟩, ?_⟩
      match cs with
      | [] => exact .inr (by simp)
      | [.text raw t s] => exact .inl ⟨raw, t, s, by simp⟩
      | [.expression e s] => exact absurd ⟨q, e, s, rfl, rfl⟩ h
      | _ :: _ :: _ => exact .inr (by simp)
    · rintro ⟨q', cs', ⟨rfl, rfl⟩, h⟩ ⟨_, e, s, _, rfl⟩
      rcases h with ⟨raw, t, s', h⟩ | h
      · simp at h
      · simp at h

/-! ## event.early.mixed -/

/-- **event.early.mixed**, both directions, in every component and both modes: the error is
    reported exactly when the template contains an event attribute (one named `on` included) on a
    regular element or `svelte:element` and an `on:` directive on a regular element or
    `svelte:element`, each at any place. So event attributes and `on:` directives of components, of
    `svelte:window`, `svelte:document` and `svelte:body`, are not counted (`plain_not_other`). -/
theorem mixed_iff : (∃ sp, diag .mixed_event_handler_syntaxes sp ∈ checkEvents syn st o c) ↔
    HasEventAttribute c ∧ ∃ sp, OnDirectiveAt c sp := by
  have key : ∀ sp, diag .mixed_event_handler_syntaxes sp ∈ checkEvents syn st o c ↔
      HasEventAttribute c ∧ sp ∈ ((elementsOf (mkCtx syn st o c)).flatMap onSpans).take 1 := by
    intro sp
    rw [mem_event _ _ _ _ rfl, suppressed_error _ _ rfl, mem_templateRules, mem_mixedRule]
    simp only [and_true]
    constructor
    · rintro (⟨_, _, _, _, _, _, h⟩ | ⟨h, sp', h1, h2⟩)
      · rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
      · cases h2; exact ⟨h, h1⟩
    · rintro ⟨h, h1⟩; exact .inr ⟨h, sp, h1, rfl⟩
  constructor
  · rintro ⟨sp, h⟩
    obtain ⟨h1, h2⟩ := (key sp).mp h
    exact ⟨h1, sp, (mem_onDirectives syn st o c sp).mp (List.mem_of_mem_take h2)⟩
  · rintro ⟨h1, sp, h2⟩
    have h2 := (mem_onDirectives syn st o c sp).mpr h2
    cases hl : (elementsOf (mkCtx syn st o c)).flatMap onSpans with
    | nil => rw [hl] at h2; cases h2
    | cons s l => exact ⟨s, (key s).mpr ⟨h1, by rw [hl]; simp⟩⟩

/-- event.early.mixed: the error is at one of the `on:` directives that are counted. -/
theorem mixed_at (h : diag .mixed_event_handler_syntaxes sp ∈ checkEvents syn st o c) :
    OnDirectiveAt c sp := by
  rw [mem_event _ _ _ _ rfl, mem_templateRules, mem_mixedRule] at h
  obtain ⟨⟨_, _, _, _, _, _, h⟩ | ⟨_, sp', h1, h2⟩, _⟩ := h
  · rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  · cases h2; exact (mem_onDirectives syn st o c sp).mp (List.mem_of_mem_take h1)

/-- A regular element or `svelte:element` is no component element and none of `svelte:window`,
    `svelte:document` and `svelte:body` (sec-classifyelement). -/
theorem plain_not_other {around : List Node} {e : Element} (h : PlainElement around e) :
    ¬ ComponentLike e ∧ ¬ TargetElement e := by
  have hf : e.form = .regular ∨ e.form = .special .element := by
    rcases h with ⟨n, as, h, _⟩ | h
    · simp only [ancOf, Anc.element.injEq] at h; exact .inl h.1
    · exact .inr h
  constructor
  · rintro (h' | h' | h') <;> rcases hf with h | h <;> rw [h] at h' <;> cases h'
  · rintro (h' | h' | h') <;> rcases hf with h | h <;> rw [h] at h' <;> cases h'

/-! ## event.warn.global-reference -/

/-- **event.warn.global-reference**, both directions, in every component and both modes:
    `attribute_global_event_reference` is reported at `sp` exactly when `sp` is an attribute whose
    name starts with `on`, of `svelte:window`, `svelte:document` or `svelte:body`, or, with more than
    two code points, of a regular element or `svelte:element`; its handler expression is the
    identifier with this name, in parentheses or not; and ResolveBinding finds no declaration of the
    name in the scopes of the start tag. A `svelte-ignore` comment of the template or of a script
    suppresses the warning (sec-svelte-ignore). `undeclared_iff` says what "no declaration" means. -/
theorem global_reference_iff :
    diag .attribute_global_event_reference sp ∈ checkEvents syn st o c ↔
    ∃ up l env e a, AttributeAt st c up l env e a ∧ a.span = sp ∧
      (∃ t, OnName a.name t ∧ (TargetElement e ∨ PlainElement (nodesOf up) e ∧ t ≠ [])) ∧
      (∃ ex, HandlerExpression a.value ex ∧ IsIdentifier syn ex a.name) ∧
      resolve (tagScopes st up env e) a.name = none ∧
      ¬ IgnoredAt (mkCtx syn st o c).runes up l .attribute_global_event_reference ∧
      Code.attribute_global_event_reference.name ∉ (mkCtx syn st o c).scriptIgnoreCodes sp := by
  have hs : (mkCtx syn st o c).suppressed (diag .attribute_global_event_reference sp) = false ↔
      Code.attribute_global_event_reference.name ∉ (mkCtx syn st o c).scriptIgnoreCodes sp := by
    rw [← Bool.not_eq_true]
    simp [Ctx.suppressed, Ctx.parseWarning, diag, Diagnostic.severity, Code.severity]
  rw [mem_event _ _ _ _ rfl, hs, mem_templateRules]
  constructor
  · rintro ⟨⟨up, l, env, e, a, ha, h⟩ | h, hi⟩
    · rcases h with ⟨_, h⟩ | ⟨⟨h1, h2, h3, h4⟩, h⟩
      · cases h
      · cases h; exact ⟨up, l, env, e, a, ha, rfl, h1, h2, h3, h4, hi⟩
    · obtain ⟨_, _, _, h⟩ := (mem_mixedRule syn st o c _).mp h; cases h
  · rintro ⟨up, l, env, e, a, ha, rfl, h1, h2, h3, h4, hi⟩
    exact ⟨.inl ⟨up, l, env, e, a, ha, .inr ⟨⟨h1, h2, h3, h4⟩, rfl⟩⟩, hi⟩

/-! ## event.component.prop, the static half -/

/-- **None of the three codes is about an attribute or directive of a component** ("the value is not
    restricted to expressions", event.component.prop; "the warning is not emitted for attributes of
    components"): each is reported at an attribute whose name starts with `on`, or at an `on:`
    directive, of an element of the template that is no component element. -/
theorem event_code_cause {d : Diagnostic} (hd : d ∈ checkEvents syn st o c)
    (h : EventCode d.code = true) : ∃ up l e, Occurs c up l e ∧ ¬ ComponentLike e ∧
      ((∃ a t, .attribute a ∈ e.attributes ∧ a.span = d.span ∧ OnName a.name t) ∨
       ∃ dir, .directive dir ∈ e.attributes ∧ dir.span = d.span ∧ dir.kind = .on) := by
  rw [mem_event _ _ _ _ h, mem_templateRules] at hd
  obtain ⟨⟨up, l, env, e, a, ⟨r, hp, ha⟩, h⟩ | hm, _⟩ := hd
  · rcases h with ⟨⟨h1, ⟨t, h2, _⟩, _⟩, rfl⟩ | ⟨⟨⟨t, h2, h1⟩, _⟩, rfl⟩
    · exact ⟨up, l, e, ⟨r, hp.frag⟩, (plain_not_other h1).1, .inl ⟨a, t, ha, rfl, h2⟩⟩
    · refine ⟨up, l, e, ⟨r, hp.frag⟩, ?_, .inl ⟨a, t, ha, rfl, h2⟩⟩
      rcases h1 with h1 | h1
      · rintro (h' | h' | h') <;> rcases h1 with h | h | h <;> rw [h] at h' <;> cases h'
      · exact (plain_not_other h1.1).1
  · obtain ⟨_, sp, h1, rfl⟩ := (mem_mixedRule syn st o c d).mp hm
    obtain ⟨up, l, e, dir, h2, h3, h4, h5, h6⟩ :=
      (mem_onDirectives syn st o c sp).mp (List.mem_of_mem_take h1)
    exact ⟨up, l, e, h2, (plain_not_other h3).1, .inr ⟨dir, h4, h6, h5⟩⟩

/-! ## event.attr.case-sensitive -/

/-- **event.attr.case-sensitive**: an attribute whose name starts with `On`, `ON` or `oN` is not an
    event attribute, whatever its value is. -/
theorem other_case {a : Attribute} {c1 c2 : Char} {t : List Char} (hn : a.name.toList = c1 :: c2 :: t)
    (h : (c1, c2) = ('O', 'n') ∨ (c1, c2) = ('O', 'N') ∨ (c1, c2) = ('o', 'N')) :
    ¬ EventAttribute a ∧ ¬ ∃ t', OnName a.name t' := by
  have : ¬ ∃ t', OnName a.name t' := by
    rintro ⟨t', h'⟩
    unfold OnName at h'
    rw [hn] at h'
    simp only [List.cons.injEq] at h'
    obtain ⟨rfl, rfl, _⟩ := h'
    revert h; decide
  exact ⟨fun h => this h.1, this⟩

/-- event.attr.case-sensitive, "it is subject to the rules of ordinary attributes": an attribute
    whose name does not start with `on` has none of the rules of event attributes (its value can be a
    text, `ONCLICK="..."`), on any element; that it is not counted for event.early.mixed is
    `mixed_iff` with `other_case`. -/
theorem other_case_rules (x : Ctx) (v : FragVisit) (i : Nat) (e : Element) {a : Attribute}
    (h : ¬ ∃ t, OnName a.name t) : attributeRules x v i e a = [] := by
  have h' : a.name.startsWith "on" = false := by
    rw [← Bool.not_eq_true, onName_iff]; exact h
  simp [attributeRules, invalidHandler, globalReference, Ctx.isEventAttribute, h']

end

/-! ## Declarations of the component -/

/-- **"that identifier does not resolve to a declaration of the component in the scope of the
    attribute"**: no scope around the start tag declares the name (scope.resolution). -/
theorem undeclared_iff (env : Env) (n : String) :
    resolve env n = none ↔ ∀ fr ∈ env, ∀ b ∈ fr.bindings, b.name ≠ n := by
  rw [resolve_eq_none_iff]
  refine forall_congr' fun fr => imp_congr_right fun _ => ?_
  unfold Frame.lookup
  rw [List.find?_eq_none]
  simp only [beq_iff_eq]

/-- Every scope of the fragment is a scope of the start tag, up to bindings of `let:` directives. -/
theorem mem_hideLets {hide : Bool} {env : Env} {fr : Frame} (h : fr ∈ env) {b : Binding}
    (hb : b ∈ fr.bindings) (hf : b.form ≠ .letDirective) :
    ∃ fr' ∈ hideLets hide env, b ∈ fr'.bindings := by
  cases env with
  | nil => cases h
  | cons f env =>
    cases hide with
    | false => exact ⟨fr, h, hb⟩
    | true =>
      rcases List.mem_cons.mp h with rfl | h
      · refine ⟨_, List.mem_cons_self, List.mem_filter.mpr ⟨hb, ?_⟩⟩
        revert hf; cases b.form <;> first | (intro h; exact absurd rfl h) | (intro _; rfl)
      · exact ⟨fr, List.mem_cons_of_mem _ h, hb⟩

theorem mem_slotEnv {b : Binding} (hf : b.form ≠ .letDirective) : ∀ (anc : List Anc) (env : Env)
    (fr : Frame), fr ∈ env → b ∈ fr.bindings → ∃ fr' ∈ slotEnv anc env, b ∈ fr'.bindings
  | [], env, fr, h, hb => ⟨fr, by unfold slotEnv; exact h, hb⟩
  | [_], env, fr, h, hb => ⟨fr, by unfold slotEnv; exact h, hb⟩
  | a :: a' :: anc, [], fr, h, hb => by cases h
  | a :: a' :: anc, f :: env, fr, h, hb => by
    unfold slotEnv
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨fr, List.mem_cons_self, hb⟩
    · obtain ⟨f1, h1, hb1⟩ := mem_hideLets (hide := Slotted a && Slotless a') h hb hf
      obtain ⟨f2, h2, hb2⟩ := mem_slotEnv hf (a' :: anc) _ f1 h1 hb1
      exact ⟨f2, List.mem_cons_of_mem _ h2, hb2⟩

/-- **"Declarations introduced by template constructs … and declarations of the module script count
    as declarations of the component"**: a name that any scope around the element declares, in a
    script (`rootEnv`: the template, the instance and the module scope) or by a construct of the
    template (`opened`: an each item or index, a snippet parameter, a `{@const}` tag, a declaration
    tag, a snippet, an await pattern), resolves in its start tag. `declared_let` is about `let:`
    directives, whose names are not visible in the whole content of a component. -/
theorem declared_scope {st : JsStatic} (up : List Step) {env : Env} (e : Element) {n : String}
    {fr : Frame} (h : fr ∈ env) {b : Binding} (hb : b ∈ fr.bindings) (hn : b.name = n)
    (hf : b.form ≠ .letDirective) : resolve (tagScopes st up env e) n ≠ none := by
  intro hr
  rw [undeclared_iff] at hr
  obtain ⟨f1, h1, hb1⟩ := mem_slotEnv hf ((nodesOf up).map ancOf) env fr h hb
  obtain ⟨f2, h2, hb2⟩ := mem_hideLets
    (hide := namedSlot (attrNames e.attributes) && ((nodesOf up).map ancOf).head?.any Slotless)
    h1 hb1 hf
  exact hr f2 (List.mem_cons_of_mem _ h2) b hb2 hn

/-- The scopes of a place contain the scopes of the scripts and the scope of every fragment around
    it, with the bindings of the construct that opens it. -/
theorem place_scopes {st : JsStatic} {c : Component} {up : List Step} {ns : List Node} {env : Env}
    (h : PlaceAt st c up ns env) : (∀ fr ∈ rootEnv st c, fr ∈ env) ∧
      ∀ s ∈ up, ∃ x ∈ opened st s.node, x.2.1 ∈ env := by
  induction h with
  | root => exact ⟨fun _ h => h, fun _ h => by cases h⟩
  | nested _ hx ih =>
    refine ⟨fun fr h => List.mem_cons_of_mem _ (ih.1 fr h), fun s hs => ?_⟩
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ⟨_, hx, List.mem_cons_self⟩
    · obtain ⟨x, h1, h2⟩ := ih.2 s hs; exact ⟨x, h1, List.mem_cons_of_mem _ h2⟩

/-- **`let:` directives count as declarations** (event.warn.global-reference,
    sec-let-directive-scoping): a name that a `let:` directive of the element itself declares
    resolves in its start tag, unless the element is a component without a `slot` attribute. -/
theorem declared_let {st : JsStatic} (up : List Step) (env : Env) {e : Element}
    (hs : ¬ Pkg91AnnexBLegacy01.DefaultOnly e) {d : Directive} (hd : .directive d ∈ e.attributes)
    (hk : d.kind = .let_) {n : String} (hn : Pkg91AnnexBLegacy01.Declares st d n) :
    resolve (tagScopes st up env e) n ≠ none := by
  obtain ⟨b, hb, _⟩ := Pkg91AnnexBLegacy01.let_resolves_tag hs
    ⟨.root, [], env, (nodesOf up).map ancOf, []⟩ hd hk hn
  unfold tagScopes; rw [hb]; simp

end SvelteStatic.Pkg12Events06
