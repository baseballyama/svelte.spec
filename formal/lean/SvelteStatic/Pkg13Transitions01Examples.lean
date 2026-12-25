/-
  Annex D.3 (SvelteStatic), package 13-transitions-01: the hypotheses of the theorems of
  `Pkg13Transitions01.lean`, `Pkg13Transitions01Await.lean`, `Pkg13Transitions01Trees.lean`,
  `Pkg13Transitions01Order.lean` and `Pkg13Transitions01Else.lean` can be satisfied. Every example applies a theorem of the package, so
  that it also shows what the theorem decides.
-/
import SvelteStatic.Pkg13Transitions01Order
import SvelteStatic.Pkg13Transitions01Await
import SvelteStatic.Pkg13Transitions01Else
import SvelteStatic.Pkg15Components02Examples

namespace SvelteStatic.Pkg13Transitions01.Examples

open SvelteCore SvelteStatic.A11y
open SvelteStatic.Pkg15Components02 (DistinctItems InTemplate)
open SvelteStatic.Pkg15Components02.Examples (single js)

/-- An element without content that has the given items, at the span `sp`
    (sec-attributes-syntax). -/
def elem (form : ElementForm) (name : String) (attributes : List AttrItem) (sp : Span) : Element :=
  { form, name, nameSpan := sp, attributes, children := [], ending := .selfClosing, span := sp }

/-- A component with the given template (sec-component-structure). -/
def comp (source : String) (fragment : List Node) : Component :=
  { source, ts := false, scripts := [], styles := [], options := [], fragment }

/-- `in:a=x{b}` (transition.value.invalid). -/
def inA : Directive :=
  ⟨.in_, "a", [], some (.chunks .unquoted [.text "x" "x" ⟨8, 9⟩, .expression (js 10 11 "b") ⟨9, 12⟩]),
    ⟨6, 7⟩, ⟨3, 12⟩⟩
/-- `out:={await f}` (transition.name.missing, transition.await). -/
def outB : Directive :=
  ⟨.out, "", [], some (.expression (js 19 26 "await f") false ⟨18, 27⟩), ⟨17, 17⟩, ⟨13, 27⟩⟩
/-- `animate:c` (sec-animate-directive). -/
def animC : Directive := ⟨.animate, "c", [], none, ⟨36, 37⟩, ⟨28, 37⟩⟩

/-- Syntax oracle answers for the examples: `await f` contains a suspending `await`. -/
def syn : JsSyntax where
  external _ _ _ _ := none
  shape _ := .other
  declarations _ := []
  references _ := []
  topLevelAwait f := f.text = "await f"
  topLevel _ := []

/-- Static oracle answers for the examples. -/
def st : JsStatic where
  boundNames _ := []
  site _ := ⟨[], .root, false, false⟩

/-- `<p in:a=x{b} out:={await f} />`. -/
def p : Element := elem .regular "p" [.directive inA, .directive outB] ⟨0, 30⟩
/-- The component whose template is `p`. -/
def compP : Component := comp "<p in:a=x{b} out:={await f} />" [.element p]
/-- `<C in:a=x{b} out:={await f} />`. -/
def compC : Component :=
  comp "<C in:a=x{b} out:={await f} />" [.element { p with form := .component, name := "C" }]

theorem inTemplate_p (e : Element) : InTemplate compP e ↔ e = p := single rfl rfl e

/-- The hypothesis of `value_invalid`. -/
theorem distinct_p : DistinctDirectives compP := by
  intro e e' he he' d d' hd hd' hs
  have hc : ∀ e, InComponent compP e → e = p := by
    rintro e (h | h)
    · exact (inTemplate_p e).mp h
    · exact absurd h (by simp [compP, comp])
  cases hc e he; cases hc e' he'
  simp only [p, elem, List.mem_cons, AttrItem.directive.injEq, List.not_mem_nil, or_false] at hd hd'
  rcases hd with rfl | rfl <;> rcases hd' with rfl | rfl <;>
    first | rfl | (exact absurd hs (by decide))

/-- The hypothesis of `component_transition_iff`. -/
theorem distinct_items : DistinctItems compC := by
  intro e e' he he' i hi i' hi' hs
  replace he := (single (c := compC) rfl rfl e).mp he
  replace he' := (single (c := compC) rfl rfl e').mp he'
  subst he; subst he'
  refine ⟨rfl, ?_⟩
  simp only [p, elem, List.mem_cons, List.not_mem_nil, or_false] at hi hi'
  rcases hi with rfl | rfl <;> rcases hi' with rfl | rfl <;>
    first | rfl | (exact absurd hs (by decide))

/-- transition.value.invalid: `in:a=x{b}` is rejected and `out:={await f}` has a valid value. -/
example : diag .directive_invalid_value ⟨3, 12⟩ ∈ check syn st {} compP ∧
    diag .directive_invalid_value ⟨13, 27⟩ ∉ check syn st {} compP := by
  have hp : InComponent compP p := .inl ((inTemplate_p p).mpr rfl)
  constructor
  · refine (value_invalid syn st {} compP distinct_p p hp inA (by simp [p, elem])
      (.inl (.inr (.inl rfl)))).mpr ⟨_, rfl, ?_⟩
    rintro ⟨ex, sp, h⟩
    simp [AttrValue.chunkList] at h
  · intro h
    obtain ⟨v, hv, hn⟩ := (value_invalid syn st {} compP distinct_p p hp outB (by simp [p, elem])
      (.inl (.inr (.inr rfl)))).mp h
    cases hv
    exact hn ⟨_, _, rfl⟩

/-- transition.name.missing: `out:={await f}` has no name. -/
example : diag .directive_missing_name ⟨13, 27⟩ ∈ check syn st {} compP :=
  name_missing syn st {} compP p (.inl ((inTemplate_p p).mpr rfl)) outB (by simp [p, elem])
    (.inl (.inr (.inr rfl))) rfl

/-- transition.component: the same directives on a component element. -/
example : diag .component_invalid_directive ⟨3, 12⟩ ∈ check syn st {} compC :=
  (component_transition_iff syn st {} compC distinct_items _ ((single rfl rfl _).mpr rfl) inA
    (by simp [p, elem]) (.inl (.inr (.inl rfl)))).mpr (.inl rfl)

/-- transition.await: the parameters expression `await f`, with and without the option. -/
example : diag .illegal_await_expression ⟨19, 26⟩ ∈
      check syn st { experimentalAsync := true } compP ∧
    diag .experimental_async ⟨19, 26⟩ ∈ check syn st {} compP :=
  ⟨params_await syn st { experimentalAsync := true } compP rfl p ((inTemplate_p p).mpr rfl) outB
      (by simp [p, elem]) (.inl (.inr (.inr rfl))) _ rfl (js 19 26 "await f") rfl (by simp [syn, js]),
    params_await_without_option syn st {} compP rfl p ((inTemplate_p p).mpr rfl) outB
      (by simp [p, elem]) (.inl (.inr (.inr rfl))) _ rfl (js 19 26 "await f") rfl
      (by simp [syn, js])⟩

/-- The hypothesis of `params_await_iff`: `<p out:={await f} />` has only a transition directive with
    a single expression. -/
example : ∃ sp, diag .illegal_await_expression sp ∈ check syn st { experimentalAsync := true }
    (comp "<p out:={await f} />" [.element (elem .regular "p" [.directive outB] ⟨0, 30⟩)]) := by
  have h1 := fun e => single (c := comp "<p out:={await f} />"
    [.element (elem .regular "p" [.directive outB] ⟨0, 30⟩)]) rfl rfl e
  refine (params_await_iff syn st { experimentalAsync := true } _ rfl ?_).mpr
    ⟨_, outB, _, js 19 26 "await f", (h1 _).mpr rfl, List.mem_singleton.mpr rfl, rfl, rfl, by simp [syn, js]⟩
  intro e he i hi
  rw [h1] at he; subst he
  simp only [elem, List.mem_singleton] at hi
  subst hi
  refine ⟨?_, by simp⟩
  intro d hd
  cases hd
  refine ⟨.inl (.inr (.inr rfl)), fun v hv => ?_⟩
  cases hv
  exact ⟨_, rfl⟩

/-- `<q animate:c />`, an element with one animate directive. -/
def q : Element := elem .regular "q" [.directive animC] ⟨25, 40⟩
/-- `{#each xs as x (x)}<q animate:c />{:else}<q animate:c /><q animate:c />{/each}`
    (animate.else-fallback). The spans do not matter for the theorems. -/
def block : EachBlock :=
  { expression := js 7 9 "xs", context := some (js 13 14 "x"), index := none,
    key := some (js 16 17 "x"), body := [.element q],
    fallback := some [.element q, .element q], span := ⟨0, 80⟩ }
/-- The component whose template is `block`. -/
def compE : Component := comp "" [.eachBlock block]

/-- The fragments of `compE`. -/
theorem frags {o : Owner} {ns : List Node} (h : Frag compE o ns) :
    (o = .root ∧ ns = [.eachBlock block]) ∨ (OfEach o block ∧ ∀ n ∈ ns, n = .element q) ∨ ns = [] := by
  induction h with
  | root => exact .inl ⟨rfl, rfl⟩
  | nested _ hn hs ih =>
    rcases ih with ⟨_, rfl⟩ | ⟨_, ih⟩ | rfl
    · rw [List.mem_singleton] at hn; subst hn
      cases hs with
      | eachBody => exact .inr (.inl ⟨.inl rfl, by simp [block]⟩)
      | eachElse hf => cases hf; exact .inr (.inl ⟨.inr rfl, by simp⟩)
    · have := ih _ hn; subst this
      cases hs
      exact .inr (.inr rfl)
    · simp at hn

/-- animate.else-fallback: the component is accepted by the rules of `animate:`, although its
    `{:else}` fragment has two nodes; the hypothesis of `animate_else_no_diagnostic` holds. -/
example : ∀ y ∈ check syn st {} compE, y.code ≠ .animation_invalid_placement ∧
    y.code ≠ .animation_missing_key ∧ y.code ≠ .animation_duplicate := by
  refine animate_else_no_diagnostic syn st {} compE ?_
  rintro ow e ⟨ns, hf, he⟩ _ _
  rcases frags hf with ⟨_, rfl⟩ | ⟨ho, h⟩ | rfl
  · simp at he
  · cases h _ he
    refine ⟨?_, block, ho, by simp [block], ?_⟩
    · rw [← count_gt_one]; decide
    · rw [← moreThanOne_iff]; decide
  · simp at he

/-- The hypotheses of `animate_else_accepted`, for the element `q` in the `{:else}` fragment. -/
example (x : Ctx) (v : FragVisit) (hv : v.kind = .eachElse true 1) (ha : v.ancestors = [])
    (ign : List String) :
    x.elementDiags v ign q = x.elementDiags v ign (elem .regular "q" [] ⟨25, 40⟩) :=
  animate_else_accepted x v ign q (.inl rfl) (by rw [ha]; rfl) (by rfl) [] [] animC rfl rfl
    (by simp) (by decide) (by simp [animC]) 1 (.inl hv) (Nat.le_refl _)

/-- The hypothesis of `misplaced_before_duplicate`: the root fragment. Two animate directives there
    have the code of the placement error. -/
example : firstError .root (elem .regular "p" [.directive animC, .directive animC] ⟨0, 30⟩) =
    some .animation_invalid_placement := by decide
example : placeError .root ≠ none := by decide
/-- transition.duplicate, transition.conflict: `in: transition: transition:` conflicts first. -/
example : firstError .root (elem .regular "p" [.directive inA,
    .directive { inA with kind := .transition }, .directive { inA with kind := .transition }] ⟨0, 30⟩) =
    some .transition_conflict := by decide

/-! ### The syntax trees -/

open SvelteStatic.Es SvelteStatic.Unified in
/-- The syntax tree of `await f`, and that of `async () => await f` in the same place
    (sec-annex-d-static-es). -/
def direct : List PlacedGroup :=
  [⟨[.await (.ident "f" ⟨25, 26⟩) ⟨19, 26⟩], ⟨19, 26⟩, .template⟩]

open SvelteStatic.Es in
@[inherit_doc direct]
def inFunction : List PlacedGroup :=
  [⟨[.func .arrow [] [] [.await (.ident "f" ⟨25, 26⟩) ⟨20, 26⟩] true ⟨19, 26⟩], ⟨19, 26⟩, .template⟩]

/-- `<p out:={await f} />`. -/
def compO : Component :=
  comp "<p out:={await f} />" [.element (elem .regular "p" [.directive outB] ⟨0, 30⟩)]

/-- The hypotheses of `params_await_trees`, for every list of trees with one in the expression. -/
theorem trees_iff (gs : List Es.PlacedGroup) (h : treesIn gs (js 19 26 "await f") ≠ []) :
    (∃ sp, diag .illegal_await_expression sp ∈
      check (treeSyn gs syn) st { experimentalAsync := true } compO) ↔
      ContainsAwait gs (js 19 26 "await f") := by
  have h1 := fun e => single (c := compO) rfl rfl e
  rw [params_await_trees gs syn st { experimentalAsync := true } compO rfl ?_]
  · constructor
    · rintro ⟨e, d, v, ex, he, hd, hv, hx, h⟩
      rw [h1] at he; subst he
      simp only [elem, List.mem_singleton, AttrItem.directive.injEq] at hd
      subst hd; cases hv; cases hx; exact h
    · intro h
      exact ⟨_, outB, _, _, (h1 _).mpr rfl, List.mem_singleton.mpr rfl, rfl, rfl, h⟩
  · intro e he i hi
    rw [h1] at he; subst he
    simp only [elem, List.mem_singleton] at hi
    subst hi
    refine ⟨?_, by simp⟩
    intro d hd
    cases hd
    refine ⟨.inl (.inr (.inr rfl)), fun v hv => ?_⟩
    cases hv
    exact ⟨_, rfl, h⟩

/-- transition.await on the trees: `await f` is rejected, whatever the table of answers says, and
    `async () => await f` is not. -/
example : (∃ sp, diag .illegal_await_expression sp ∈
      check (treeSyn direct syn) st { experimentalAsync := true } compO) ∧
    ¬ ∃ sp, diag .illegal_await_expression sp ∈
      check (treeSyn inFunction syn) st { experimentalAsync := true } compO := by
  rw [trees_iff direct (by decide), trees_iff inFunction (by decide)]
  constructor
  · exact ⟨_, List.mem_of_getElem? (i := 0) rfl, _, .here⟩
  · rintro ⟨r, hr, sp, h⟩
    have : r = .func .arrow [] [] [.await (.ident "f" ⟨25, 26⟩) ⟨20, 26⟩] true ⟨19, 26⟩ := by
      simpa [inFunction] using (List.mem_filter.mp hr).1
    subst this
    exact function_no_await rfl sp h

/-- `animate_else_accepted_placed`: the fragment of the `{:else}` clause of `block`. -/
example (x : Ctx) : ∀ v ∈ fragVisits st compE, Matches (.eachElse block) v.kind →
    Ctx.isTitleElement v.ancestors q = false → Ctx.isSlotElement v.ancestors q = false → ∀ ign,
    x.elementDiags v ign q = x.elementDiags v ign (elem .regular "q" [] ⟨25, 40⟩) :=
  (animate_else_accepted_placed x st compE block _
    (.nested .root (List.mem_singleton.mpr rfl) (.eachElse rfl)) (by simp [block])
    (by rw [← moreThanOne_iff]; decide) q (.inl rfl) [] [] animC rfl rfl (by simp) (by decide)
    (by simp [animC])).2

end SvelteStatic.Pkg13Transitions01.Examples
