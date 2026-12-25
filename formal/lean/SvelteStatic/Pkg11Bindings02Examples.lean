/-
  Annex D.3 (SvelteStatic), package 11-bindings-02: the hypotheses of the theorems of
  `Pkg11Bindings02Rules.lean` can be satisfied together, on a component in legacy mode with
  `const k` in its instance script and the element

    <input value="x" bind:this bind:this={(u)} bind:value={k} bind:group={((a, b, c))}
      bind:group={u.a} bind:files="" bind: bind:x={u} class:value>

  and on a snippet block with the parameter `p` and `<input bind:group={p.a} bind:group={p}>`. The
  examples apply the theorems, so that they also show what the theorems decide.
-/
import SvelteStatic.Pkg11Bindings02Rules
import SvelteStatic.Pkg11Bindings02Lets
import SvelteStatic.Pkg15Components02Examples
import SvelteStatic.Pkg08Async01Examples

namespace SvelteStatic.Pkg11Bindings02.Examples

open SvelteCore
open SvelteStatic.Pkg15Components02 (InTemplate DistinctItems itemSpan)
open SvelteStatic.Pkg15Components02.Examples (js single)
open SvelteStatic.Pkg14ElementDirectives01 (NotAtTopLevelTag ScopeIn)

/-- A `bind:` directive with the expression `e` (sec-bind-directive-syntax). -/
def dir (a b : Nat) (n : String) (e : Js) : Directive :=
  ⟨.bind, n, [], some (.expression e false e.span), ⟨a + 5, a + 5⟩, ⟨a, b⟩⟩

/-- `value="x"` (bind.early.duplicate). -/
def attr : Attribute := ⟨"value", ⟨7, 12⟩, .chunks .double [.text "x" "x" ⟨14, 15⟩], ⟨7, 16⟩⟩
/-- `bind:this` (bind.early.expression). -/
def this1 : Directive := ⟨.bind, "this", [], none, ⟨22, 26⟩, ⟨17, 26⟩⟩
/-- `(u)`: an identifier in parentheses that does not resolve (bind.early.unresolved). -/
def parenU : Js := js 38 41 "(u)"
/-- `bind:this={(u)}` (bind.early.unresolved). -/
def this2 : Directive := dir 27 42 "this" parenU
/-- `k`, a constant (bind.early.assignment). -/
def jsK : Js := js 55 56 "k"
/-- `bind:value={k}` (bind.early.assignment). -/
def value : Directive := dir 43 57 "value" jsK
/-- `((a, b, c))` (bind.early.parens). -/
def seq : Js := js 70 81 "((a, b, c))"
/-- `bind:group={((a, b, c))}` (bind.early.parens, bind.early.function-arity,
    bind.early.group-function). -/
def group1 : Directive := dir 58 82 "group" seq
/-- `u.a` (bind.early.unresolved). -/
def mem : Js := js 95 98 "u.a"
/-- `bind:group={u.a}` (bind.early.unresolved). -/
def group2 : Directive := dir 83 99 "group" mem
/-- `bind:files=""` (bind.early.text-value). -/
def files : Directive := ⟨.bind, "files", [], some (.chunks .double []), ⟨105, 110⟩, ⟨100, 113⟩⟩
/-- `bind:` (bind.early.missing-name). -/
def noName : Directive := ⟨.bind, "", [], none, ⟨119, 119⟩, ⟨114, 119⟩⟩
/-- `bind:x={u}` (bind.early.unresolved). -/
def bindX : Directive := dir 120 130 "x" (js 128 129 "u")
/-- `class:value` (bind.early.duplicate). -/
def classV : Directive := ⟨.class_, "value", [], none, ⟨137, 142⟩, ⟨131, 142⟩⟩

/-- The items of the start tag of the example (sec-attributes-syntax). -/
def items : List AttrItem :=
  [.attribute attr, .directive this1, .directive this2, .directive value, .directive group1,
    .directive group2, .directive files, .directive noName, .directive bindX, .directive classV]

/-- The element of the example (sec-bind-directive). -/
def elem : Element := ⟨.regular, "input", ⟨1, 6⟩, items, [], .void, ⟨0, 143⟩⟩

/-- The instance script `const k = 1` (scope.assign.const). -/
def script : Script :=
  ⟨⟨200, 240⟩, [], ⟨.program, ⟨208, 220⟩, "const k = 1;"⟩,
    [.variableDecl .const_ [⟨js 214 215 "k", [⟨"k", ⟨214, 215⟩⟩], some (js 218 219 "1")⟩] false
      ⟨.statement, ⟨208, 220⟩, "const k = 1;"⟩]⟩

/-- The component of the example (sec-component-structure). -/
def comp : Component :=
  { source := "", ts := false, scripts := [script], styles := [], options := [],
    fragment := [.element elem] }

/-- Syntax oracle answers for the example: the shapes of its expressions
    (sec-annex-d-core-javascript). -/
def syn : JsSyntax where
  external _ _ _ _ := none
  shape e := match e.text with
    | "k" => .identifier "k"
    | "u" => .identifier "u"
    | "p" => .identifier "p"
    | "(u)" => .paren (js 39 40 "u")
    | "u.a" => .member (js 95 96 "u") (.name "a") false
    | "p.a" => .member (js 5 6 "p") (.name "a") false
    | "((a, b, c))" => .paren (js 71 80 "(a, b, c)")
    | "(a, b, c)" => .paren (js 72 79 "a, b, c")
    | "a, b, c" => .sequence [js 72 73 "a", js 75 76 "b", js 78 79 "c"]
    | _ => .other
  declarations _ := []
  references _ := []
  topLevelAwait _ := false
  topLevel _ := []

/-- Static oracle answers for the examples: the bound name of a pattern is its text
    (sec-annex-d-static-javascript). -/
def st : JsStatic where
  boundNames f := [⟨f.text, f.span⟩]
  site _ := ⟨[], .root, false, false⟩

/-! ## The hypotheses -/

theorem inTemplate_iff (e : Element) : InTemplate comp e ↔ e = elem := single rfl rfl e

theorem inT : InTemplate comp elem := (inTemplate_iff _).mpr rfl

theorem distinct : DistinctItems comp := by
  intro e e' he he' i hi i' hi' hs
  rw [inTemplate_iff] at he he'
  subst he; subst he'
  refine ⟨rfl, ?_⟩
  simp only [elem, items, List.mem_cons, List.not_mem_nil, or_false] at hi hi'
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | (exact absurd hs (by decide))

theorem notTop (i : AttrItem) : NotAtTopLevelTag comp i :=
  ⟨fun _ h => (nomatch h), by
    intro as has a ha
    simp only [comp, script, List.map_cons, List.map_nil, List.append_nil, List.mem_singleton] at has
    subst has; cases ha⟩

theorem value_dir (a b : Nat) (n : String) (e : Js) : ValueExpression (dir a b n e) e :=
  ⟨_, e.span, rfl, rfl⟩

theorem bare_u : Bare syn parenU (js 39 40 "u") :=
  .paren rfl (by decide) (.here (by intro e h; cases h) (by intro e h; cases h))

theorem bare_seq : Bare syn seq (js 72 79 "a, b, c") :=
  .paren rfl (by decide) (.paren rfl (by decide)
    (.here (by intro e h; cases h) (by intro e h; cases h)))

theorem bare_mem : Bare syn mem mem := .here (by intro e h; cases h) (by intro e h; cases h)

theorem group1_seq :
    Sequence syn group1 [js 72 73 "a", js 75 76 "b", js 78 79 "c"] :=
  ⟨seq, _, value_dir .., bare_seq, rfl⟩

theorem group2_member : Member syn group2 "u" :=
  ⟨mem, mem, _, _, _, value_dir .., bare_mem, rfl, .member rfl (by decide) (.here rfl)⟩

theorem this2_reference : Reference syn this2 "u" ⟨39, 40⟩ :=
  .inr ⟨parenU, _, value_dir .., bare_u, rfl, rfl⟩

theorem value_reference : Reference syn value "k" ⟨55, 56⟩ :=
  .inr ⟨jsK, jsK, value_dir .., .here (by intro e h; cases h) (by intro e h; cases h), rfl, rfl⟩

theorem bindX_reference : Reference syn bindX "u" ⟨128, 129⟩ :=
  .inr ⟨js 128 129 "u", js 128 129 "u", value_dir ..,
    .here (by intro e h; cases h) (by intro e h; cases h), rfl, rfl⟩

/-- The scope of the element is the root scope (sec-scope-tree). -/
theorem scope : Pkg14ElementDirectives01.ElementScope st comp elem (rootEnv st comp) :=
  .here (List.mem_singleton.mpr rfl)

/-! ## The theorems on the example -/

/-- bind.early.missing-name, bind.early.text-value -/
example : diag .directive_missing_name ⟨114, 119⟩ ∈ check syn st {} comp ∧
    diag .directive_missing_name ⟨43, 57⟩ ∉ check syn st {} comp ∧
    diag .directive_invalid_value ⟨100, 113⟩ ∈ check syn st {} comp ∧
    diag .directive_invalid_value ⟨58, 82⟩ ∉ check syn st {} comp := by
  refine ⟨(missing_name_iff syn st {} comp distinct inT (d := noName) (by simp [elem, items]) rfl
      (notTop _)).mpr rfl,
    fun h => absurd ((missing_name_iff syn st {} comp distinct inT (d := value)
      (by simp [elem, items]) rfl (notTop _)).mp h) (by decide),
    (text_value_iff syn st {} comp distinct inT (d := files) (by simp [elem, items]) rfl
      (notTop _)).mpr ⟨_, rfl, by simp, .inr (.inr rfl)⟩, fun h => ?_⟩
  obtain ⟨v, hv, _, h⟩ := (text_value_iff syn st {} comp distinct inT (d := group1)
    (by simp [elem, items]) rfl (notTop _)).mp h
  cases hv
  rcases h with ⟨_, _, _, h⟩ | h | h
  · simp [AttrValue.chunkList] at h
  · simp [AttrValue.chunkList] at h
  · simp [AttrValue.chunkList] at h

/-- bind.early.duplicate: `bind:value` after `value="x"` is rejected; the second `bind:this` and
    `class:value` are not. -/
example : diag .attribute_duplicate ⟨43, 57⟩ ∈ check syn st {} comp ∧
    diag .attribute_duplicate ⟨27, 42⟩ ∉ check syn st {} comp ∧
    diag .attribute_duplicate ⟨131, 142⟩ ∉ check syn st {} comp := by
  refine ⟨duplicate_pair syn st {} comp inT (l := []) (m := [.directive this1, .directive this2])
      (r := [.directive group1, .directive group2, .directive files, .directive noName,
        .directive bindX, .directive classV]) (i := .attribute attr) (j := .directive value) rfl
      (n := "value") (by decide) (.inl ⟨_, rfl, rfl⟩) (.inr ⟨_, rfl, rfl, rfl⟩),
    this_repeated syn st {} comp distinct inT (d := this2) (by simp [elem, items]) rfl rfl (notTop _),
    fun h => ?_⟩
  obtain ⟨l, r, hs, d', hd', hk, _⟩ := (class_style_after syn st {} comp distinct inT (d := classV)
    (by simp [elem, items]) (.inl rfl) (notTop _)).mp h
  have hl : l.length ≤ 9 := by
    have := congrArg List.length hs; simp [elem, items] at this; omega
  have hm : AttrItem.directive d' ∈ items.take 9 := by
    have h1 : items.take l.length = l := by
      rw [show items = l ++ .directive classV :: r from hs]; simp
    rw [← h1] at hd'
    exact (List.take_subset_take_left _ hl) hd'
  simp only [items, List.take, List.mem_cons, AttrItem.directive.injEq, reduceCtorEq,
    List.not_mem_nil, false_or, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hk

/-- bind.early.expression, bind.early.function-arity, bind.early.parens,
    bind.early.group-function -/
example : diag .bind_invalid_expression ⟨17, 26⟩ ∈ check syn st {} comp ∧
    diag .bind_invalid_expression ⟨27, 42⟩ ∉ check syn st {} comp ∧
    diag .bind_invalid_expression ⟨58, 82⟩ ∈ check syn st {} comp ∧
    diag .bind_invalid_parens ⟨58, 82⟩ ∈ check syn st {} comp ∧
    diag .bind_group_invalid_expression ⟨58, 82⟩ ∈ check syn st {} comp ∧
    diag .bind_group_invalid_expression ⟨83, 99⟩ ∉ check syn st {} comp := by
  refine ⟨this_shorthand syn st {} comp distinct inT (d := this1) (by simp [elem, items]) rfl rfl rfl,
    (this_unresolved syn st {} comp distinct inT (d := this2) (by simp [elem, items]) rfl rfl
      this2_reference).2,
    (arity_iff syn st {} comp distinct inT (d := group1) (by simp [elem, items]) rfl
      group1_seq).mpr (by decide),
    (parens_iff syn st {} comp distinct inT (d := group1) (by simp [elem, items]) rfl).mpr
      ⟨⟨_, group1_seq⟩, seq, value_dir .., .here rfl⟩,
    (group_function_iff syn st {} comp distinct inT (d := group1) (by simp [elem, items]) rfl).mpr
      ⟨rfl, _, group1_seq⟩, fun h => ?_⟩
  obtain ⟨_, ops, h⟩ := (group_function_iff syn st {} comp distinct inT (d := group2)
    (by simp [elem, items]) rfl).mp h
  obtain ⟨_, _, _, _, _, hv, hb, hs, _⟩ := group2_member
  have := (sequence_value hv ops).mp h
  rw [((bare_iff _ _).mp hb).1, hs] at this; cases this

/-- bind.early.unresolved: `bind:x={u}` is rejected, `bind:this={(u)}` and `bind:group={u.a}` are
    not. -/
example : diag .bind_invalid_value ⟨120, 130⟩ ∈ check syn st {} comp ∧
    diag .bind_invalid_value ⟨27, 42⟩ ∉ check syn st {} comp ∧
    diag .bind_invalid_value ⟨83, 99⟩ ∉ check syn st {} comp :=
  ⟨(unresolved_iff syn st {} comp distinct inT (d := bindX) (by simp [elem, items]) rfl).mpr
      ⟨by decide, _, _, _, scope, bindX_reference, by decide, fun h => absurd h.1 (by simp [String.startsWith_string_iff])⟩,
    (this_unresolved syn st {} comp distinct inT (d := this2) (by simp [elem, items]) rfl rfl
      this2_reference).1,
    (member_accepted syn st {} comp distinct inT (d := group2) (by simp [elem, items]) rfl
      group2_member).1⟩

/-- bind.early.assignment: `bind:value={k}` for `const k`; nothing else assigns there. -/
example : diag .constant_binding ⟨55, 56⟩ ∈ check syn st {} comp ∧
    NoOtherAt syn st comp ⟨55, 56⟩ := by
  constructor
  · refine (constant_iff syn st {} comp ⟨55, 56⟩).mpr ⟨elem, rootEnv st comp, value, "k", _,
      ⟨scope, by simp [elem, items], rfl⟩, value_reference, rfl, .inl rfl⟩
  · constructor
    · intro r hr h
      have : ∀ r ∈ refOccs syn st comp, r.ref.role ≠ .assign ∧ r.ref.role ≠ .update := by decide
      rcases h with h | h
      · exact absurd h (this r hr).1
      · exact absurd h (this r hr).2
    · intro r hr; cases hr

/-! ### A snippet parameter -/

/-- `<input bind:group={p.a} bind:group={p}>` (bind.early.group-snippet, bind.early.assignment). -/
def inner : Element :=
  ⟨.regular, "input", ⟨1, 6⟩, [.directive (dir 0 9 "group" (js 5 8 "p.a")),
    .directive (dir 10 19 "group" (js 17 18 "p"))], [], .void, ⟨0, 20⟩⟩
/-- `{#snippet s(p)}...{/snippet}` (scope.snippet). -/
def snip : SnippetBlock := ⟨⟨"s", ⟨30, 31⟩⟩, none, js 32 33 "p", [.element inner], ⟨0, 50⟩⟩
/-- The component with the snippet block (sec-component-structure). -/
def comp2 : Component := { comp with scripts := [], fragment := [.snippetBlock snip] }

/-- The member of a snippet parameter with `bind:group` is rejected (bind.early.group-snippet), and
    so is the parameter itself (bind.early.assignment). -/
example : diag .bind_group_invalid_snippet_parameter ⟨0, 9⟩ ∈ check syn st {} comp2 ∧
    diag .snippet_parameter_assignment ⟨17, 18⟩ ∈ check syn st {} comp2 := by
  have hs : Pkg14ElementDirectives01.ElementScope st comp2 inner
      (snippetFrame st snip :: rootEnv st comp2) :=
    .inSnippet (List.mem_singleton.mpr rfl) (.here (List.mem_singleton.mpr rfl))
  constructor
  · refine reported_mem syn st {} comp2 (d := dir 0 9 "group" (js 5 8 "p.a"))
      ⟨hs, by simp [inner], rfl⟩ (.groupSnippet (n := "p") rfl ?_ rfl rfl) rfl
    exact ⟨js 5 8 "p.a", js 5 8 "p.a", _, _, _, value_dir ..,
      .here (by intro e h; cases h) (by intro e h; cases h), rfl, .member rfl (by decide) (.here rfl)⟩
  · refine assignment syn st {} comp2 (d := dir 10 19 "group" (js 17 18 "p"))
      ⟨hs, by simp [inner], rfl⟩ (n := "p") (.inr ⟨js 17 18 "p", js 17 18 "p", value_dir ..,
        .here (by intro e h; cases h) (by intro e h; cases h), rfl, rfl⟩) rfl (.snippetParam rfl)

/-! ### A `let:` directive in the same start tag -/

/-- `let:u` (sec-let-directive-scoping). -/
def letU : Directive := ⟨.let_, "u", [], none, ⟨114, 115⟩, ⟨110, 115⟩⟩
/-- `<p let:u bind:x={u}>` (sec-let-directive-scoping, bind.early.assignment). -/
def elemL : Element :=
  ⟨.regular, "p", ⟨1, 2⟩, [.directive letU, .directive bindX], [], .void, ⟨0, 143⟩⟩
/-- The component with this element (sec-component-structure). -/
def compL : Component := { comp with scripts := [], fragment := [.element elemL] }

theorem inTemplateL (e : Element) : InTemplate compL e ↔ e = elemL := single rfl rfl e

theorem distinctL : DistinctItems compL := by
  intro e e' he he' i hi i' hi' hs
  rw [inTemplateL] at he he'
  subst he; subst he'
  refine ⟨rfl, ?_⟩
  simp only [elemL, List.mem_cons, List.not_mem_nil, or_false] at hi hi'
  rcases hi with rfl | rfl <;> rcases hi' with rfl | rfl <;>
    first | rfl | (exact absurd hs (by decide))

/-- bind.early.assignment, bind.early.unresolved: the name of the `let:` directive is a constant in
    the start tag, so `checkLets` reports `constant_binding`. `check`, which declares the name for the
    content only, reports `bind_invalid_value`; so the theorems on `checkLets` are needed. -/
example : diag .constant_binding ⟨128, 129⟩ ∈ Pkg91AnnexBLegacy01.checkLets syn st {} compL ∧
    diag .bind_invalid_value ⟨120, 130⟩ ∉ Pkg91AnnexBLegacy01.checkLets syn st {} compL ∧
    diag .bind_invalid_value ⟨120, 130⟩ ∈ check syn st {} compL := by
  have hd : AttrItem.directive bindX ∈ elemL.attributes := by simp [elemL]
  obtain ⟨h1, h2⟩ := own_let syn st {} compL distinctL ((inTemplateL _).mpr rfl) (e := elemL)
    (by rintro ⟨h, _⟩; rcases h with h | h | h <;> cases h) (l := letU) (d := bindX)
    (by simp [elemL]) rfl hd rfl bindX_reference (.inr ⟨rfl, rfl⟩)
  exact ⟨h1, h2, (unresolved_iff syn st {} compL distinctL ((inTemplateL _).mpr rfl) hd rfl).mpr
    ⟨by decide, _, _, _, .here (List.mem_singleton.mpr rfl), bindX_reference, by decide,
      fun h => absurd h.1 (by simp [String.startsWith_string_iff])⟩⟩

/-! ### `await` -/

section
open SvelteStatic.Pkg08Async01 SvelteStatic.Unified
open SvelteStatic.Pkg08Async01.Examples (input opts on_true on_false bindJs useJs titleJs accessors getter aw)

/-- The component of `Pkg08Async01Examples.lean`, with `bind:v={async () => await e, (x) => {}}`. -/
abbrev comp3 : Component := Pkg08Async01.Examples.comp

theorem inT3 : InTemplate comp3 Pkg08Async01.Examples.elem := (single rfl rfl _).mpr rfl

theorem soleAt (co : OptValue) : SoleAt (input co) comp3 bindJs := by
  intro v hv n hn js k hp hk hs
  have he : ∀ e, n = .element e → e = Pkg08Async01.Examples.elem := by
    rintro e rfl
    exact (single rfl rfl _).mp ((Pkg15Components02.mem_fragVisits_iff _ _ _).mp ⟨v, hv, hn⟩)
  cases hp with
  | bannedDirective hi hd hv hj =>
    cases he _ rfl
    simp only [Pkg08Async01.Examples.elem, List.mem_cons, AttrItem.directive.injEq, reduceCtorEq,
      List.not_mem_nil, false_or, or_false] at hi
    rcases hi with rfl | rfl
    · cases hv
      simp only [valueExprs, AttrValue.chunkList, List.filterMap_cons, List.filterMap_nil,
        List.mem_singleton] at hj
      subst hj; exact absurd hs (by decide)
    · rcases hd with h | h | h | h | h <;> cases h
  | attach hi =>
    cases he _ rfl
    simp [Pkg08Async01.Examples.elem] at hi
  | bind hi hd hv hj =>
    cases he _ rfl
    simp only [Pkg08Async01.Examples.elem, List.mem_cons, AttrItem.directive.injEq, reduceCtorEq,
      List.not_mem_nil, false_or, or_false] at hi
    rcases hi with rfl | rfl
    · cases hd
    · cases hv
      simp only [valueExprs, AttrValue.chunkList, List.filterMap_cons, List.filterMap_nil,
        List.mem_singleton] at hj
      subst hj; exact ⟨rfl, rfl⟩
  | _ => exact absurd rfl hk

theorem counts (co : OptValue) : Counts (input co) comp3 [⟨getter, .other⟩, ⟨accessors, .other⟩] := by
  refine await_accessor (input co) comp3 (pre := []) (f := ⟨getter, .other⟩) rfl (by simp) ?_
  intro q hq h
  obtain ⟨_, _, _, _, h, _⟩ := h
  simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> cases h

/-- bind.early.await: the `await` in the arrow-function getter is rejected with
    `illegal_await_expression` with the option, and with `experimental_async` without it. -/
example (r : Bool) : (∃ dg ∈ checkAsync (input (opts true r)) comp3,
      dg.code.name = "illegal_await_expression" ∧ dg.span = ⟨150, 180⟩) ∧
    ∃ dg ∈ checkAsync (input (opts false r)) comp3,
      dg.code.name = "experimental_async" ∧ dg.span = ⟨162, 169⟩ := by
  have hat : At accessors [⟨getter, .other⟩, ⟨accessors, .other⟩] (aw "e" 162) :=
    .child (.child (.root _) (by simp [accessors, Pkg08Async01.slots, Unified.children]))
      (by simp [getter, Pkg08Async01.slots, Unified.children])
  have hd : AttrItem.directive Pkg08Async01.Examples.bind ∈ Pkg08Async01.Examples.elem.attributes := by
    simp [Pkg08Async01.Examples.elem]
  have hv : ValueExpression Pkg08Async01.Examples.bind bindJs := ⟨_, _, rfl, rfl⟩
  have ht : ∀ co, accessors ∈ (treesOf (input co).groups).tmpl bindJs := fun co =>
    List.mem_singleton.mpr rfl
  exact ⟨(await_iff _ _ inT3 hd rfl hv (soleAt _)).mpr
      ⟨on_true r, _, ht _, _, _, _, hat, counts _, by simp⟩,
    (await_without_option _ _ (on_false r) inT3 hd rfl hv (ht _) hat (counts _)).1⟩

end

end SvelteStatic.Pkg11Bindings02.Examples
