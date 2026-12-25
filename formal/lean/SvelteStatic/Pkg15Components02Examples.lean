/-
  Annex D.3 (SvelteStatic), package 15-components-02: the hypotheses of the theorems of
  `Pkg15Components02.lean` can be satisfied together, in both modes, on a component with an
  attribute of each kind, an attach tag and a class expression whose name starts with `$`:

    <C x={a, b} {@attach a, b} y=p{q} z={class $k {}} on:e|self={f} use:g />

  Every example applies a theorem of the package, so that it also shows what the theorem decides.
-/
import SvelteStatic.Pkg15Components02

namespace SvelteStatic.Pkg15Components02.Examples

open SvelteCore SvelteStatic.A11y

/-- An expression fragment of the example. -/
def js (a b : Nat) (t : String) : Js := ⟨.expression, ⟨a, b⟩, t⟩

/-- `x={a, b}` (component.attr.sequence-expression). -/
def attrX : Attribute := ⟨"x", ⟨3, 4⟩, .expression (js 6 10 "a, b") false ⟨5, 11⟩, ⟨3, 11⟩⟩
/-- `y=p{q}` (component.attr.sequence-expression). -/
def attrY : Attribute :=
  ⟨"y", ⟨27, 28⟩, .chunks .unquoted [.text "p" "p" ⟨29, 30⟩, .expression (js 31 32 "q") ⟨30, 33⟩],
    ⟨27, 33⟩⟩
/-- `z={class $k {}}` (scope.dollar.class-expression). -/
def attrZ : Attribute := ⟨"z", ⟨34, 35⟩, .expression (js 37 48 "class $k {}") false ⟨36, 49⟩, ⟨34, 49⟩⟩
/-- `on:e|self={f}` (component.on.modifiers). -/
def onE : Directive :=
  ⟨.on, "e", ["self"], some (.expression (js 61 62 "f") false ⟨60, 63⟩), ⟨53, 54⟩, ⟨50, 63⟩⟩
/-- `use:g` (component.directive.invalid). -/
def useG : Directive := ⟨.use, "g", [], none, ⟨68, 69⟩, ⟨64, 69⟩⟩

/-- The component element of the example (sec-component-elements-syntax). -/
def elem : Element where
  form := .component
  name := "C"
  nameSpan := ⟨1, 2⟩
  attributes := [.attribute attrX, .attach (js 21 25 "a, b") ⟨12, 26⟩, .attribute attrY,
    .attribute attrZ, .directive onE, .directive useG]
  children := []
  ending := .selfClosing
  span := ⟨0, 72⟩

/-- The component of the example (sec-component-structure). -/
def comp : Component :=
  { source := "<C x={a, b} {@attach a, b} y=p{q} z={class $k {}} on:e|self={f} use:g />"
    ts := false, scripts := [], styles := [], options := [], fragment := [.element elem] }

/-- Syntax oracle answers for the example: `a, b` is a sequence expression. -/
def syn : JsSyntax where
  external _ _ _ _ := none
  shape f := if f.text = "a, b" then .sequence [js 0 0 "a", js 0 0 "b"] else .other
  declarations _ := []
  references _ := []
  topLevelAwait _ := false
  topLevel _ := []

/-- Static oracle answers for the example: the class expression is named `$k`. -/
def st : JsStatic where
  boundNames _ := []
  site _ := ⟨[], .root, false, false⟩
  classNames f := if f.text = "class $k {}" then [⟨"$k", ⟨43, 45⟩⟩] else []

/-- No element occurs in an empty fragment. -/
theorem not_elemIn_nil {anc a : List Anc} {e : Element} : ¬ ElemIn anc [] e a := by
  intro h
  cases h <;> contradiction

/-- In a template that is one element without content, that element is the only one. -/
theorem single {c : Component} {e0 : Element} (hf : c.fragment = [.element e0])
    (hc : e0.children = []) (e : Element) : InTemplate c e ↔ e = e0 := by
  constructor
  · rintro ⟨anc, h⟩
    rw [hf] at h
    cases h with
    | here hm => simpa using hm
    | inElement hm h =>
      simp only [List.mem_singleton, Node.element.injEq] at hm
      subst hm
      rw [hc] at h
      exact (not_elemIn_nil h).elim
    | _ => simp_all
  · rintro rfl; exact ⟨[], .here (by simp [hf])⟩

theorem inTemplate_iff (e : Element) : InTemplate comp e ↔ e = elem := single rfl rfl e

theorem distinct : DistinctItems comp := by
  intro e e' he he' i hi i' hi' hs
  rw [inTemplate_iff] at he he'
  subst he; subst he'
  refine ⟨rfl, ?_⟩
  simp only [elem, List.mem_cons, List.not_mem_nil, or_false] at hi hi'
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | (exact absurd hs (by decide))

theorem noClassName (c : Component) {sp : Span} (h : sp ≠ ⟨43, 45⟩) : NoClassNameAt syn st c sp := by
  intro r hr he
  unfold classRefOccs at hr
  obtain ⟨f, _, hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
  have hi := (List.mem_filter.mp hi).1
  have key : ∀ f : Js, ∀ i ∈ st.classNames f, i.span = ⟨43, 45⟩ := by
    intro f i hi
    simp only [st] at hi
    by_cases ht : f.text = "class $k {}"
    · simp only [ht, ↓reduceIte, List.mem_singleton] at hi
      rw [hi]
    · simp only [ht, ↓reduceIte, List.not_mem_nil] at hi
  exact h (he.symm.trans (key _ i hi))

theorem seq : Unparenthesized syn (js 21 25 "a, b") := ⟨_, by simp [syn, js]; rfl⟩

/-- Runes mode: `x={a, b}` is rejected (component.attr.sequence-expression). -/
example : diag .attribute_invalid_sequence_expression ⟨3, 11⟩ ∈
    check syn st { runes := some true } comp :=
  (component_sequence_runes syn st { runes := some true } comp rfl distinct elem ((inTemplate_iff _).mpr rfl)
    (.inl rfl) attrX (by simp [elem])).mpr
    ⟨⟨js 6 10 "a, b", rfl, _, by simp [syn, js]; rfl⟩, not_isThis (.inl rfl) _⟩

/-- Runes mode: `y=p{q}` is rejected with the other code, and `x={a, b}` is not
    (component.attr.sequence-expression). -/
example : diag .attribute_unquoted_sequence ⟨27, 33⟩ ∈ check syn st { runes := some true } comp ∧
    diag .attribute_unquoted_sequence ⟨3, 11⟩ ∉ check syn st { runes := some true } comp := by
  have h := component_unquoted_runes syn st { runes := some true } comp rfl distinct elem
    ((inTemplate_iff _).mpr rfl) (.inl rfl)
  refine ⟨(h attrY (by simp [elem])).mpr ⟨⟨_, rfl, by decide⟩, not_isThis (.inl rfl) _⟩, fun hc => ?_⟩
  obtain ⟨⟨cs, hv, _⟩, _⟩ := (h attrX (by simp [elem])).mp hc
  cases hv

/-- Legacy mode, with a class expression named `$k` in the component: neither attribute is
    rejected (component.attr.sequence-expression). -/
example : diag .attribute_invalid_sequence_expression ⟨3, 11⟩ ∉
      check syn st { runes := some false } comp ∧
    diag .attribute_unquoted_sequence ⟨27, 33⟩ ∉ check syn st { runes := some false } comp :=
  have h := attribute_legacy syn st { runes := some false } comp rfl distinct elem ((inTemplate_iff _).mpr rfl)
  ⟨(h attrX (by simp [elem]) (noClassName _ (by decide))).1,
    (h attrY (by simp [elem]) (noClassName _ (by decide))).2⟩

/-- Both modes: `{@attach a, b}` is rejected (component.attr.sequence-expression.attach). -/
example (o : CheckOptions) :
    diag .attribute_invalid_sequence_expression ⟨12, 26⟩ ∈ check syn st o comp :=
  (component_attach_sequence syn st o comp distinct elem ((inTemplate_iff _).mpr rfl) (.inl rfl) _ _
    (by simp [elem])).mpr seq

/-- Both modes: `use:g` and `on:e|self` are rejected (component.directive.invalid,
    component.on.modifiers). -/
example (o : CheckOptions) :
    diag .component_invalid_directive ⟨64, 69⟩ ∈ check syn st o comp ∧
      diag .event_handler_invalid_component_modifier ⟨50, 63⟩ ∈ check syn st o comp :=
  ⟨(component_directive_invalid syn st o comp _).mpr ⟨elem, (inTemplate_iff _).mpr rfl, .inl rfl, useG,
      by simp [elem], by simp [OtherDirective, useG], rfl⟩,
    (component_on_modifiers syn st o comp _).mpr ⟨elem, (inTemplate_iff _).mpr rfl, .inl rfl, onE,
      by simp [elem], rfl, .inl ⟨"self", by simp [onE], by decide⟩, rfl⟩⟩

/-- The same element without its directives, `on:e` and an attach tag that is parenthesized
    (component.directive.invalid, last sentence). -/
def allowed : Component :=
  { comp with fragment := [.element { elem with
      attributes := [.attribute attrX, .spread (js 0 1 "r") ⟨0, 4⟩, .attach (js 21 27 "(a, b)") ⟨12, 28⟩] }] }

example (o : CheckOptions) : ∀ d ∈ check syn st o allowed, d.code ≠ .component_invalid_directive := by
  refine component_items_allowed syn st o allowed ?_
  intro e he _ i hi
  rw [single (c := allowed) rfl rfl] at he
  subst he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl <;> simp

/-! `<svelte:component this={a, b} x={a, b} this={a, b} />`: the first attribute named `this` is the
    component expression, the other two are attributes (sec-legacy-svelte-component). -/

/-- An attribute with the value `{a, b}` at the given position. -/
def seqAttr (n : String) (p : Nat) : Attribute :=
  ⟨n, ⟨p, p + n.length⟩, .expression (js 0 0 "a, b") false ⟨p, p⟩, ⟨p, p + 9⟩⟩

def dyn : Element := { elem with
  form := .special .component, name := "svelte:component"
  attributes := [.attribute (seqAttr "this" 20), .attribute (seqAttr "x" 40),
    .attribute (seqAttr "this" 60)] }
def dynComp : Component := { comp with fragment := [.element dyn] }

theorem dyn_iff (e : Element) : InTemplate dynComp e ↔ e = dyn := single rfl rfl e

theorem dyn_distinct : DistinctItems dynComp := by
  intro e e' he he' i hi i' hi' hs
  rw [dyn_iff] at he he'
  subst he; subst he'
  refine ⟨rfl, ?_⟩
  simp only [dyn, List.mem_cons, List.not_mem_nil, or_false] at hi hi'
  rcases hi with rfl | rfl | rfl <;> rcases hi' with rfl | rfl | rfl <;>
    first | rfl | (exact absurd hs (by decide))

theorem seqAttr_value (n : String) (p : Nat) : SequenceValue syn (seqAttr n p).value :=
  ⟨_, rfl, _, by simp [syn, js]; rfl⟩

example : diag .attribute_invalid_sequence_expression ⟨20, 29⟩ ∉
      check syn st { runes := some true } dynComp ∧
    diag .attribute_invalid_sequence_expression ⟨40, 49⟩ ∈
      check syn st { runes := some true } dynComp ∧
    diag .attribute_invalid_sequence_expression ⟨60, 69⟩ ∈
      check syn st { runes := some true } dynComp := by
  have h := component_sequence_runes syn st { runes := some true } dynComp rfl dyn_distinct dyn
    ((dyn_iff _).mpr rfl) (.inr (.inl rfl))
  have no : ∀ p, p ≠ 20 → ¬ IsThis dyn (seqAttr "this" p) ∧ ¬ IsThis dyn (seqAttr "x" p) := by
    intro p hp
    have key : ∀ a : Attribute, a.span.start = p → ¬ IsThis dyn a := by
      intro a ha
      rw [← isThis_iff]
      have : Ctx.thisAttribute? dyn = some (seqAttr "this" 20) := by decide
      rw [this]
      simp only [Option.any_some, decide_eq_false_iff_not]
      intro hs
      exact hp (by rw [← ha, ← hs]; rfl)
    exact ⟨key _ rfl, key _ rfl⟩
  refine ⟨fun hc => ?_, ?_, ?_⟩
  · exact ((h (seqAttr "this" 20) (by simp [dyn])).mp hc).2
      ⟨.inr rfl, [], _, seqAttr "this" 20, rfl, rfl, by simp, rfl⟩
  · exact (h (seqAttr "x" 40) (by simp [dyn])).mpr ⟨seqAttr_value _ _, (no 40 (by decide)).2⟩
  · exact (h (seqAttr "this" 60) (by simp [dyn])).mpr ⟨seqAttr_value _ _, (no 60 (by decide)).1⟩

end SvelteStatic.Pkg15Components02.Examples
