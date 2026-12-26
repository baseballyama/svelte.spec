/-
  Annex D.3 (SvelteStatic), package 14-element-directives-01: the hypotheses of the theorems of
  `Pkg14ElementDirectives01Rules.lean` and `Pkg14ElementDirectives01Scope.lean` can be satisfied
  together, on

    <div style:color style:COLOR style="p" use:a={await b} {@attach c} style:color|x class:n="t"></div>

  and on an each block whose context, a snippet block whose parameter and a fragment whose const
  tag shadow a binding named like the action. The examples apply the theorems, so that they also
  show what the theorems decide.
-/
import SvelteStatic.Pkg14ElementDirectives01Rules
import SvelteStatic.Pkg14ElementDirectives01Scope
import SvelteStatic.Pkg15Components02Examples

namespace SvelteStatic.Pkg14ElementDirectives01.Examples

open SvelteCore
open SvelteStatic.Pkg15Components02 (InTemplate DistinctItems itemSpan)
open SvelteStatic.Pkg15Components02.Examples (js single)

/-- `style:color` (style.duplicate). -/
def color : Directive := ⟨.style, "color", [], none, ⟨11, 16⟩, ⟨5, 16⟩⟩
/-- `style:COLOR` (style.duplicate). -/
def upper : Directive := ⟨.style, "COLOR", [], none, ⟨23, 28⟩, ⟨17, 28⟩⟩
/-- `style="p"` (style.duplicate). -/
def attr : Attribute := ⟨"style", ⟨29, 34⟩, .chunks .double [.text "p" "p" ⟨36, 37⟩], ⟨29, 38⟩⟩
/-- `await b`, the parameter expression (use.await). -/
def param : Js := js 46 53 "await b"
/-- `use:a={await b}` (use.await). -/
def useA : Directive := ⟨.use, "a", [], some (.expression param false ⟨45, 54⟩), ⟨43, 44⟩, ⟨39, 54⟩⟩
/-- `c`, the attachment expression (attach.await). -/
def att : Js := js 64 65 "c"
/-- `style:color|x` (style.duplicate, style.modifier.invalid). -/
def again : Directive := ⟨.style, "color", ["x"], none, ⟨73, 78⟩, ⟨67, 80⟩⟩
/-- `class:n="t"` (class.value.invalid). -/
def classN : Directive :=
  ⟨.class_, "n", [], some (.chunks .double [.text "t" "t" ⟨90, 91⟩]), ⟨87, 88⟩, ⟨81, 92⟩⟩

/-- The element of the example
    (sec-element-directives). -/
def elem : Element where
  form := .regular
  name := "div"
  nameSpan := ⟨1, 4⟩
  attributes := [.directive color, .directive upper, .attribute attr, .directive useA,
    .attach att ⟨55, 66⟩, .directive again, .directive classN]
  children := []
  ending := .endTag
  span := ⟨0, 99⟩

/-- The component of the example
    (sec-component-structure). -/
def comp : Component :=
  { source := "", ts := false, scripts := [], styles := [], options := [], fragment := [.element elem] }

/-- Syntax oracle answers for the example (only the trees matter for `await`)
    (sec-annex-d-core-javascript). -/
def syn : JsSyntax where
  external _ _ _ _ := none
  shape _ := .other
  declarations _ := []
  references _ := []
  topLevelAwait _ := false
  topLevel _ := []

/-- Static oracle answers for the examples: the bound name of a pattern is its text
    (sec-annex-d-static-javascript). -/
def st : JsStatic where
  boundNames f := [⟨f.text, f.span⟩]
  site _ := ⟨[], .root, false, false⟩

/-- The syntax trees: `await b` is an `await` expression outside functions, `c` a reference
    (sec-annex-d-static-es). -/
def trees (e : Js) : List Es.Es :=
  if e = param then [.await (.ident "b" ⟨52, 53⟩) ⟨46, 53⟩] else [.ident "c" ⟨64, 65⟩]

theorem inTemplate_iff (e : Element) : InTemplate comp e ↔ e = elem := single rfl rfl e

theorem distinct : DistinctItems comp := by
  intro e e' he he' i hi i' hi' hs
  rw [inTemplate_iff] at he he'
  subst he; subst he'
  refine ⟨rfl, ?_⟩
  simp only [elem, List.mem_cons, List.not_mem_nil, or_false] at hi hi'
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | (exact absurd hs (by decide))

theorem notTop (i : AttrItem) : NotAtTopLevelTag comp i :=
  ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩

theorem inT : InTemplate comp elem := (inTemplate_iff _).mpr rfl

/-- The expressions of the example where `await` is forbidden are at different positions. -/
theorem onlyAt (s : JsSyntax) (ex : Js) (h : ex = param ∨ ex = att) : OnlyAt s st comp ex := by
  constructor
  · intro e he i hi ex' hp hs
    rw [inTemplate_iff] at he; subst he
    have key : ex' = param ∨ ex' = att := by
      simp only [elem, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hp with ⟨sp, rfl⟩ | ⟨d, v, rfl, hk, hv, hx⟩
      · right; simp_all
      · left
        simp only [AttrItem.directive.injEq, reduceCtorEq, false_or] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl
        · cases hv
        · cases hv
        · cases hv; simpa [valueExprs, AttrValue.chunkList, eq_comm] using hx
        · cases hv
        · simp [classN, AwaitForbidden] at hk
    rcases h with rfl | rfl <;> rcases key with rfl | rfl <;>
      first | rfl | exact absurd hs (by decide)
  · intro e he i hi
    rw [inTemplate_iff] at he; subst he
    rintro ⟨d, _, _, rfl, hk, _⟩
    simp only [elem, List.mem_cons, AttrItem.directive.injEq, reduceCtorEq, List.not_mem_nil,
      false_or, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> cases hk

/-- The later `style:color|x` is rejected, although its modifiers differ, and `style:COLOR` is not
    (style.duplicate). -/
example : diag .attribute_duplicate ⟨67, 80⟩ ∈ check syn st {} comp ∧
    diag .attribute_duplicate ⟨17, 28⟩ ∉ check syn st {} comp := by
  refine ⟨style_duplicate syn st {} comp inT (d := again) (d' := color)
    (l := [.directive color, .directive upper, .attribute attr, .directive useA, .attach att ⟨55, 66⟩])
    (r := [.directive classN]) rfl (by simp) rfl rfl rfl (by decide), ?_⟩
  refine style_case syn st {} comp distinct inT (d := upper) (by simp [elem]) rfl (notTop _) ?_ ?_
  · intro d' hd' _ hne
    simp only [elem, List.mem_cons, AttrItem.directive.injEq, reduceCtorEq, List.not_mem_nil,
      false_or, or_false] at hd'
    rcases hd' with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | decide
  · intro l r hs hm
    cases l with
    | nil => cases hm
    | cons a l =>
      simp only [elem, List.cons_append, List.cons.injEq] at hs
      obtain ⟨rfl, hs⟩ := hs
      cases l with
      | nil => simp [color, upper] at hm
      | cons b l =>
        simp only [List.cons_append, List.cons.injEq] at hs
        obtain ⟨_, hs⟩ := hs
        have hx : AttrItem.directive upper ∈ [.attribute attr, .directive useA,
            .attach att ⟨55, 66⟩, .directive again, .directive classN] := by rw [hs]; simp
        simp [upper, useA, again, classN] at hx

/-- The `style` attribute is not rejected for the `style:` directives (style.duplicate). -/
example : diag .attribute_duplicate ⟨29, 38⟩ ∉ check syn st {} comp := by
  refine style_attribute_no_conflict syn st {} comp distinct inT (a := attr) (by simp [elem])
    (notTop _) ?_ ?_
  · intro i hi hne
    simp only [elem, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact not_plain_style rfl _
    · exact not_plain_style rfl _
    · exact absurd rfl hne
    all_goals simp [Plain, useA, again, classN]
  · intro l r hs hm
    match l with
    | [] => cases hm
    | [a] => simp only [elem, List.cons_append, List.cons.injEq] at hs; simp at hs
    | [a, b] =>
      simp only [elem, List.cons_append, List.cons.injEq] at hs
      obtain ⟨rfl, rfl, _⟩ := hs; simp at hm
    | a :: b :: c :: l =>
      simp only [elem, List.cons_append, List.cons.injEq] at hs
      obtain ⟨_, _, _, hs⟩ := hs
      have hx : AttrItem.attribute attr ∈ [.directive useA, .attach att ⟨55, 66⟩, .directive again,
          .directive classN] := by rw [hs]; simp
      simp at hx

/-- Names and modifiers: `style:color|x` is rejected for its modifier, `style:color` is not, and
    neither has an empty name (style.modifier.invalid, style.name.missing). -/
example : diag .style_directive_invalid_modifier ⟨67, 80⟩ ∈ check syn st {} comp ∧
    diag .style_directive_invalid_modifier ⟨5, 16⟩ ∉ check syn st {} comp ∧
    diag .directive_missing_name ⟨5, 16⟩ ∉ check syn st {} comp :=
  ⟨(style_modifier_iff syn st {} comp distinct inT (d := again) (by simp [elem]) rfl).mpr (by decide),
    fun h => (style_modifier_iff syn st {} comp distinct inT (d := color) (by simp [elem]) rfl).mp h
      (.inl rfl),
    fun h => absurd ((missing_name_iff syn st {} comp distinct inT (d := color) (by simp [elem])
      (notTop _)).mp h)
      (by decide)⟩

/-- Values: `class:n="t"` is rejected, `use:a={await b}` is not (class.value.invalid,
    use.value.invalid); on a regular element neither is a `component_invalid_directive`
    (class.component). -/
example : diag .directive_invalid_value ⟨81, 92⟩ ∈ check syn st {} comp ∧
    diag .directive_invalid_value ⟨39, 54⟩ ∉ check syn st {} comp ∧
    diag .component_invalid_directive ⟨81, 92⟩ ∉ check syn st {} comp := by
  refine ⟨(invalid_value_iff syn st {} comp distinct inT (d := classN) (by simp [elem]) (notTop _)
      (.inr rfl)).mpr ⟨_, rfl, (notSingle_iff _ (by simp [AttrValue.chunkList])).mpr
        (.inl ⟨"t", "t", _, List.mem_singleton.mpr rfl⟩)⟩, fun h => ?_, fun h => ?_⟩
  · obtain ⟨v, hv, hs⟩ := (invalid_value_iff syn st {} comp distinct inT (d := useA)
      (by simp [elem]) (notTop _) (.inl rfl)).mp h
    cases hv; exact hs ⟨_, _, rfl⟩
  · rcases (on_component_iff syn st {} comp distinct inT (d := classN) (by simp [elem])
      (.inr (.inl rfl))).mp h with h | h | h <;> cases h

/-- Await: with `experimental.async` the parameter `await b` is rejected and the attachment
    expression `c` is not (use.await, attach.await). -/
example : diag .illegal_await_expression ⟨46, 53⟩ ∈
      check (withTrees syn trees) st { experimentalAsync := true } comp ∧
    diag .illegal_await_expression ⟨64, 65⟩ ∉
      check (withTrees syn trees) st { experimentalAsync := true } comp := by
  constructor
  · exact (use_await syn st { experimentalAsync := true } comp trees rfl inT (d := useA)
      (by simp [elem]) rfl rfl (ex := param) rfl (onlyAt _ _ (.inl rfl))).mpr
      ⟨_, List.mem_singleton.mpr rfl, _, .here⟩
  · intro h
    obtain ⟨t, ht, s, ha⟩ := (attach_await syn st { experimentalAsync := true } comp trees rfl inT
      (ex := att) (sp := ⟨55, 66⟩) (by simp [elem]) (onlyAt _ _ (.inr rfl))).mp h
    simp only [trees, att, param, js, Js.mk.injEq, Span.mk.injEq, true_and] at ht
    simp only [show ¬ (64 = 46 ∧ 65 = 53) by decide, false_and, ↓reduceIte, List.mem_singleton] at ht
    subst ht
    cases ha with
    | child _ hc _ => simp [Unified.children] at hc

/-! ## use.name.scope -/

/-- `<p use:a.b></p>` (use.name.scope). -/
def useAB : Directive := ⟨.use, "a.b", [], none, ⟨50, 53⟩, ⟨46, 53⟩⟩

/-- The element of the scope examples
    (use.name.scope). -/
def host : Element := ⟨.regular, "p", ⟨44, 45⟩, [.directive useAB], [], .endTag, ⟨43, 58⟩⟩

/-- `{#each xs as a}<p use:a.b></p>{/each}`
    (use.name.scope). -/
def eachB : EachBlock := ⟨js 7 9 "xs", some (js 13 14 "a"), none, none, [.element host], none, ⟨0, 70⟩⟩

/-- An outer binding with the name of the action
    (use.name.scope). -/
def outer : Env := [⟨.instance, [{ name := "a", span := ⟨90, 91⟩, form := .let_, scope := .instance }]⟩]

/-- The action of an element in the body of the each block is its context and not the outer
    binding (use.name.scope). -/
example : ScopeIn st outer [.eachBlock eachB] host (eachFrame st eachB :: outer) ∧
    ∃ i ∈ st.boundNames (js 13 14 "a"), i.name = "a" ∧
      resolve (eachFrame st eachB :: outer) (firstSegment useAB.name) =
        some { name := "a", span := i.span, form := .eachItem, scope := .each } := by
  refine ⟨.inEach (List.mem_singleton.mpr rfl) (.here (List.mem_singleton.mpr rfl)), ?_⟩
  obtain ⟨i, hi, hn, hr⟩ := each_context_shadows st eachB (js 13 14 "a") rfl outer "a"
    ⟨⟨"a", ⟨13, 14⟩⟩, List.mem_singleton.mpr rfl, rfl⟩
  refine ⟨i, hi, hn, ?_⟩
  rw [show firstSegment useAB.name = "a" by decide, hr, hn]

/-- The hypothesis of `snippet_parameter_shadows` (use.name.scope). -/
example : ∃ i ∈ st.boundNames (js 10 11 "a"), i.name = "a" :=
  ⟨⟨"a", ⟨10, 11⟩⟩, List.mem_singleton.mpr rfl, rfl⟩

/-- A const tag that declares the name of the action, in a fragment inside `outer`
    (use.name.scope). -/
example : resolve (plainFrame st .fragment []
      [.constTag ⟨js 8 9 "a", js 12 13 "x", ⟨0, 14⟩⟩, .element host] :: outer) "a" =
    some { name := "a", span := ⟨8, 9⟩, form := .constTag, scope := .fragment } := by
  refine const_shadows st .fragment _ _ ((fragDecls_frames st).1 _ _ _) ⟨js 8 9 "a", js 12 13 "x", ⟨0, 14⟩⟩
    List.mem_cons_self outer ⟨"a", ⟨8, 9⟩⟩ (List.mem_singleton.mpr rfl) ?_
  intro b hb b' hb' _
  simp only [plainFrame, fragDecls, nodeDecls, identBindings, st, List.nil_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil, List.mem_singleton] at hb hb'
  rw [hb, hb']

end SvelteStatic.Pkg14ElementDirectives01.Examples
