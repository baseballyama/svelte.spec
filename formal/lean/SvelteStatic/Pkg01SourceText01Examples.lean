/-
  Annex D.3 (SvelteStatic), package 01-source-text-01: the hypotheses of the theorems of
  `Pkg01SourceText01.lean`, `Pkg01SourceText01Mode.lean` and `Pkg01SourceText01Scripts.lean` can
  be satisfied together, on small components: an instance script with one statement and a template with one expression tag

    <script>STATEMENT</script>{EXPRESSION}

  Every example applies a theorem of the package, so that it also shows what the theorem decides.
-/
import SvelteStatic.Pkg01SourceText01Scripts

namespace SvelteStatic.Pkg01SourceText01.Examples

open SvelteCore SvelteStatic SvelteStatic.Es SvelteStatic.Unified

/-! ## The components -/

/-- The expression of the tag (sec-template-expressions). -/
def exprJs : Js := ⟨.expression, ⟨102, 120⟩, "expression"⟩
/-- The statement of the instance script (sec-script-content). -/
def stmtJs : Js := ⟨.statement, ⟨20, 40⟩, "statement"⟩
/-- The content of the instance script (sec-script-content). -/
def programJs : Js := ⟨.program, ⟨10, 90⟩, "statement"⟩

/-- The instance script with the statement `it` (sec-script-element). -/
def script (it : TopLevelItem) : Script := ⟨⟨0, 100⟩, [], programJs, [it]⟩

/-- The component with the statement `it`, one expression tag and the `<svelte:options>` elements
    `os` (sec-component-structure). -/
def comp (it : TopLevelItem) (os : List Element) : Component :=
  { source := "", ts := false, scripts := [script it], styles := [], options := os,
    fragment := [.expressionTag ⟨exprJs, ⟨101, 121⟩⟩] }

/-- The groups of syntax trees: the statement `a` and the expression `e` (sec-annex-d-static-es). -/
def groups (a e : Es) : List PlacedGroup :=
  [⟨[a], ⟨10, 90⟩, .instanceScript⟩, ⟨[e], ⟨102, 120⟩, .template⟩]

/-- The entry of a fragment in the syntax table (sec-annex-d-static-executable). -/
def entry (f : Js) : FragmentEntry := ⟨f.kind, f.span, .other, [], [], false, []⟩

/-- The syntax table of the examples (sec-annex-d-static-executable). -/
def table : SyntaxTable := ⟨[], [entry exprJs, entry stmtJs, entry programJs]⟩
/-- The static table of the examples (sec-annex-d-static-executable). -/
def statics : StaticTable := { bound := [], sites := [] }

/-- `1;` (sec-script-content). -/
def one : Es := .lit (.number "1") ⟨20, 40⟩
/-- `x` (sec-identifier-resolution). -/
def x : Es := .ident "x" ⟨102, 120⟩
/-- `await x`, as an expression with the span `sp` (mode.await-template). -/
def awaitX (sp : Span) : Es := .await (.ident "x" ⟨sp.start + 6, sp.stop⟩) sp
/-- `async () => await x` (mode.await-in-function). -/
def asyncFn : Es := .func .arrow [] [] [awaitX ⟨110, 120⟩] true ⟨102, 120⟩
/-- `($state) => $state` (mode.shadowed). -/
def shadow : Es :=
  .func .arrow [] [.ident "$state" ⟨103, 104⟩] [.ident "$state" ⟨110, 116⟩] true ⟨102, 120⟩
/-- `$state(0)` (mode.rune-reference). -/
def rune (n : String) : Es :=
  .call (.ident n ⟨102, 108⟩) [.lit (.number "0") ⟨109, 110⟩] false ⟨102, 120⟩
/-- `import { NAME } from SOURCE` (mode.store-candidate, mode.derived-store-import). -/
def importTree (n src : String) : Es := .importDecl src [(⟨n, ⟨25, 30⟩⟩, false)] [n] ⟨20, 40⟩
/-- `import { NAME } from SOURCE`, as a statement of the component (scope.import-hoisting). -/
def importItem (n src : String) : TopLevelItem :=
  .importDecl src [.named n ⟨n, ⟨25, 30⟩⟩ false] false stmtJs

/-- The options of the examples (sec-compile-options). -/
def opts : CheckOptions := ⟨none, false, false⟩

/-- `<svelte:options runes={false}>` (options.combine.runes-false-wins). -/
def optionsElement : Element :=
  ⟨.options, "svelte:options", ⟨131, 145⟩,
    [.attribute ⟨"runes", ⟨146, 151⟩, .expression ⟨.expression, ⟨153, 158⟩, "false"⟩ false ⟨152, 159⟩,
      ⟨146, 159⟩⟩], [], .selfClosing, ⟨130, 162⟩⟩

/-- The syntax table with the shape of the literal `false` (sec-staticoptionvalue). -/
def tableFalse : SyntaxTable :=
  ⟨[], ⟨.expression, ⟨153, 158⟩, .literal (.boolean false), [], [], false, []⟩ :: table.fragments⟩

theorem no_options {it : TopLevelItem} : ¬HasRunesAttribute (comp it []) := by
  rintro ⟨e, es, a, h, _⟩
  cases h

/-- The expression of the tag is a fragment of the component. -/
theorem expr_frag (st : JsStatic) (it : TopLevelItem) :
    (⟨exprJs, rootEnv st (comp it []), .template, .expression, []⟩ : FragOcc) ∈
      fragOccs st (comp it []) := by
  simp [fragOccs, fragVisits, nodeFrags, comp, visitNodes, visitNode]

/-- Its syntax tree. -/
theorem expr_tree (a e : Es) (h : e.span = ⟨102, 120⟩) : e ∈ treesAt (groups a e) exprJs := by
  simp [treesAt, groupAt, groups, covers, exprJs, within, h]

/-! ## The option -/

/-- `ElementRunes` and `HasRunesAttribute` hold together (options.combine.runes-false-wins,
    mode.option-function-element): the element wins over `true` and over a function that throws,
    also with a rune call in the template. -/
example : ElementRunes (uSyn (groups one (rune "$state")) tableFalse)
      (comp (.statement stmtJs) [optionsElement]) false ∧
    HasRunesAttribute (comp (.statement stmtJs) [optionsElement]) := by
  refine ⟨⟨optionsElement, [], [], _, [], rfl, rfl, rfl, ?_, ?_⟩, optionsElement, [], _, rfl,
    List.mem_cons_self, rfl⟩
  · intro a h; cases h
  · unfold staticBool
    simp only [uSyn_shape]
    decide +kernel

/-- `¬HasRunesAttribute` (mode.option-function): a function that throws is called once. -/
example (syn : JsSyntax) (st : JsStatic) :
    compileMode syn st opts (comp (.statement stmtJs) []) (.function (fun _ => .error "e")) "f" =
      ([⟨"f"⟩], .error "e") := by
  have h := function_called syn st opts _ (no_options (it := .statement stmtJs))
    (fun _ => .error "e") "f"
  exact Prod.ext h.1 (h.2.1 "e" rfl)

/-! ## `await` -/

/-- `Ready` holds and the hypotheses of `await_template` are satisfiable (mode.await-template):
    `{await x}`. -/
example : (compileMode (uSyn (groups one (awaitX ⟨102, 120⟩)) table)
    (uSt (groups one (awaitX ⟨102, 120⟩)) table statics) opts (comp (.statement stmtJs) [])
      .absent "f").2 = .ok .runes :=
  await_template (r := awaitX ⟨102, 120⟩) (by unfold Ready; decide +kernel) opts
    (undecided_absent _ no_options _) (expr_frag _ _) rfl (expr_tree _ _ rfl) .here

/-- The hypotheses of `await_instance` are satisfiable (mode.await-instance): `await x` in a block
    of the instance script. -/
example : (compileMode (uSyn (groups (.block [awaitX ⟨21, 39⟩] ⟨20, 40⟩) x) table)
    (uSt (groups (.block [awaitX ⟨21, 39⟩] ⟨20, 40⟩) x) table statics) opts
      (comp (.statement stmtJs) []) .absent "f").2 = .ok .runes :=
  await_instance (sc := script (.statement stmtJs)) (r := .block [awaitX ⟨21, 39⟩] ⟨20, 40⟩)
    (sp := ⟨21, 39⟩) (by unfold Ready; decide +kernel) opts (undecided_absent _ no_options _)
    (by decide +kernel)
    (by simp [treesAt, groupAt, groups, covers, script, programJs, within, Es.span])
    (.child (c := awaitX ⟨21, 39⟩) rfl (by simp [children]) .here)

/-- The hypotheses of `function_await_kept` are satisfiable (mode.await-in-function), and the mode is
    the default (mode.default-legacy): `{async () => await x}`. -/
example : Ready (groups one asyncFn) table statics (comp (.statement stmtJs) []) ∧
    componentMode (uSyn (groups one asyncFn) table) (uSt (groups one asyncFn) table statics) opts
      (comp (.statement stmtJs) []) = .legacy := by
  constructor
  · unfold Ready; decide +kernel
  · decide +kernel

/-- `ModuleApart` holds with a module script before the instance script
    (mode.await-module-script). -/
example : ModuleApart (⟨[awaitX ⟨2, 9⟩], ⟨1, 9⟩, .moduleScript⟩ :: groups one x)
    (uSt (⟨[awaitX ⟨2, 9⟩], ⟨1, 9⟩, .moduleScript⟩ :: groups one x) table statics)
    (comp (.statement stmtJs) []) :=
  (moduleApart_iff _ _ _).mp (by decide +kernel)

/-! ## References -/

/-- The hypotheses of `rune_reference` are satisfiable (mode.rune-reference): `{$state(0)}`. -/
example : (compileMode (uSyn (groups one (rune "$state")) table)
    (uSt (groups one (rune "$state")) table statics) opts (comp (.statement stmtJs) [])
      .absent "f").2 = .ok .runes := by
  refine rune_reference (g := ⟨[rune "$state"], ⟨102, 120⟩, .template⟩) (r := rune "$state") (cls := false)
    (n := "$state") (sp := ⟨102, 108⟩) (ps := [])
    (by unfold Ready; decide +kernel) opts (undecided_absent _ no_options _)
    (expr_frag _ _) (by rfl) (expr_tree _ _ rfl) (.inside (ns := []) (ps := []) (q := .eval)
      (k := .ident "$state" ⟨102, 108⟩) (by simp [kids, rune, children, evals]) (.here .ident))
    (by decide) ?_ ?_ ?_
  · decide +kernel
  · rintro ⟨b, hb⟩
    rw [← resolve_iff] at hb
    revert hb
    have : ∀ o : Option Binding, o.isNone = true → o = some b → False := by
      intro o h1 h2; rw [h2] at h1; cases h1
    exact this _ (by decide +kernel)
  · rw [← isStoreCandidate_iff]; decide +kernel

/-- The hypothesis of `param_shadows` is satisfiable with an occurrence (mode.shadowed), and the
    mode is legacy mode: `{($state) => $state}`. -/
example : ¬FreeIn (groups one shadow) exprJs false "$state" := by
  apply param_shadows
  intro r hr sp ps h
  have ht : treesAt (groups one shadow) exprJs = [shadow] := by rfl
  rw [ht] at hr
  cases List.mem_singleton.mp hr
  cases h with
  | here h => cases h
  | inside hk _ =>
    simp only [shadow, kids, boundNamesList, boundNames, List.map_cons, List.map_nil, List.append_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at hk
    rcases hk with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> simp

example : Ready (groups one shadow) table statics (comp (.statement stmtJs) []) ∧
    componentMode (uSyn (groups one shadow) table) (uSt (groups one shadow) table statics) opts
      (comp (.statement stmtJs) []) = .legacy := by
  constructor
  · unfold Ready; decide +kernel
  · decide +kernel

/-- `StoreCandidate` is satisfiable (mode.store-candidate): `import { state } from './stores.js'`
    and `{$state(0)}` give legacy mode. -/
example : StoreCandidate (uSyn (groups (importTree "state" "./stores.js") (rune "$state")) table)
      (uSt (groups (importTree "state" "./stores.js") (rune "$state")) table statics)
      (comp (importItem "state" "./stores.js") []) "$state" ∧
    componentMode (uSyn (groups (importTree "state" "./stores.js") (rune "$state")) table)
      (uSt (groups (importTree "state" "./stores.js") (rune "$state")) table statics) opts
      (comp (importItem "state" "./stores.js") []) = .legacy := by
  constructor
  · rw [← isStoreCandidate_iff]; decide +kernel
  · decide +kernel

/-- The binding `derived` of `import { derived } from 'svelte/store'` (mode.derived-store-import). -/
def derivedBinding : Binding :=
  { name := "derived", span := ⟨25, 30⟩, form := .import_, scope := .module,
    source := some "svelte/store" }

/-- The hypotheses of `derived_store_import` are satisfiable (mode.derived-store-import):
    `import { derived } from 'svelte/store'` and `{$derived(0)}`. -/
example : (compileMode
    (uSyn (groups (importTree "derived" "svelte/store") (rune "$derived")) table)
    (uSt (groups (importTree "derived" "svelte/store") (rune "$derived")) table statics) opts
      (comp (importItem "derived" "svelte/store") []) .absent "f").2 = .ok .runes := by
  have hr : Ready (groups (importTree "derived" "svelte/store") (rune "$derived")) table statics
      (comp (importItem "derived" "svelte/store") []) := by unfold Ready; decide +kernel
  have hf := expr_frag (uSt (groups (importTree "derived" "svelte/store") (rune "$derived")) table
    statics) (importItem "derived" "svelte/store")
  refine derived_store_import (cls := false) (d := derivedBinding) hr opts
    (undecided_absent _ no_options _) hf ?_ ?_ ?_ rfl rfl
  · refine (references_iff hr.legal (hr.frag hf) _).mp ⟨⟨"$derived", ⟨102, 108⟩, .read, 0, false⟩, ?_, rfl⟩
    have : (uSyn (groups (importTree "derived" "svelte/store") (rune "$derived"))
        table).references exprJs = [⟨"$derived", ⟨102, 108⟩, .read, 0, false⟩] := by decide +kernel
    exact this ▸ List.mem_cons_self
  · rintro ⟨b, hb⟩
    rw [← resolve_iff] at hb
    revert hb
    have : ∀ o : Option Binding, o.isNone = true → o = some b → False := by
      intro o h1 h2; rw [h2] at h1; cases h1
    exact this _ (by decide +kernel)
  · rw [← resolve_iff]; decide +kernel

/-! ## The declarations of the scripts -/

/-- The mode without the option (sec-determinecomponentmode). -/
theorem absent_mode {syn : JsSyntax} {st : JsStatic} {o : CheckOptions} {c : Component}
    {f : String} {m : SvelteStatic.Mode} (h : ¬HasRunesAttribute c)
    (hm : componentMode syn st { o with runes := none } c = m) :
    (compileMode syn st o c .absent f).2 = .ok m := by
  unfold compileMode resolveRunes
  rw [runesAttribute_none h, ← hm]; rfl

/-- `{ var state = 1 }` (mode.store-candidate). -/
def nestedVar : Es :=
  .block [.varDecl .var_ [.declarator (.ident "state" ⟨24, 29⟩) [.lit (.number "1") ⟨32, 33⟩]
    ⟨24, 33⟩] ⟨22, 34⟩] ⟨20, 40⟩

/-- The hypotheses of `nested_var_candidate` are satisfiable (mode.store-candidate): with
    `{ var state = 1 }` in the instance script, `{$state(0)}` is a call of a store subscription,
    and the component is in legacy mode. -/
example : StoreCandidate (uSyn (groups nestedVar (rune "$state")) table)
      (uSt (groups nestedVar (rune "$state")) table statics)
      (scopeComponent (groups nestedVar (rune "$state")) (comp (.statement stmtJs) [])) "$state" ∧
    Ready (groups nestedVar (rune "$state")) table statics
      (scopeComponent (groups nestedVar (rune "$state")) (comp (.statement stmtJs) [])) ∧
    (componentCompile (groups nestedVar (rune "$state")) table statics opts
      (comp (.statement stmtJs) []) .absent "f").2 = .ok .legacy := by
  have hs : instanceScript (comp (.statement stmtJs) []) = some (script (.statement stmtJs)) := by
    decide +kernel
  refine ⟨?_, by unfold Ready; decide +kernel, ?_⟩
  · refine nested_var_candidate (d := ⟨"state", ⟨24, 29⟩, .var_, Es.Ctx.root.push ⟨⟨20, 40⟩, .block⟩,
      [.lit (.number "1") ⟨32, 33⟩]⟩) _ hs ?_ rfl rfl (by decide +kernel) ?_
    · show _ ∈ decls (analyze [nestedVar])
      simp [analyze, nestedVar, walk, walkList, walkDecls, decls, Es.varForm]
    · intro b hb
      obtain ⟨hn, _⟩ := resolves_mem hb
      rw [← resolve_iff] at hb
      revert hb
      have : ∀ o : Option Binding, o.all (fun b => (bindingRune
          (uSyn (groups nestedVar (rune "$state")) table) (scopeComponent
            (groups nestedVar (rune "$state")) (comp (.statement stmtJs) [])) b).isNone) = true →
          o = some b → bindingRune (uSyn (groups nestedVar (rune "$state")) table) (scopeComponent
            (groups nestedVar (rune "$state")) (comp (.statement stmtJs) [])) b = none := by
        intro o h1 h2; subst h2; simpa using h1
      exact this _ (by decide +kernel)
  · exact absent_mode (fun h => no_options ((hasRunesAttribute_scope _ _).mp h)) (by decide +kernel)

/-- `import type { state } from "x"` declares nothing (ts.erase.imports): `{$state(0)}` gives runes
    mode, and legacy mode with the import that is no type-only import. -/
example :
    let c (ty : Bool) := comp (.importDecl "x" [.named "state" ⟨"state", ⟨25, 30⟩⟩ ty] false stmtJs) []
    let m (ty : Bool) := (componentCompile (groups (importTree "state" "x") (rune "$state")) table
      statics opts (c ty) .absent "f").2
    m true = .ok .runes ∧ m false = .ok .legacy := by
  constructor <;>
    exact absent_mode (fun h => no_options ((hasRunesAttribute_scope _ _).mp h)) (by decide +kernel)

/-- `for await (x of x) 1` (mode.for-await). -/
def forAwait : Es :=
  .forInOf true (.ident "y" ⟨31, 32⟩) (.ident "z" ⟨34, 35⟩) (.lit (.number "1") ⟨37, 38⟩) ⟨20, 40⟩

/-- The hypotheses of `for_await_rejected` are satisfiable (mode.for-await): a component whose only
    top-level `await` is a `for await` statement is in legacy mode and rejected, with and without
    `experimental.async`. -/
example (a : Bool) :
    let gs := groups forAwait x
    let c := comp (.statement stmtJs) []
    (compileMode (uSyn gs table) (uSt gs table statics) ⟨none, false, a⟩ c .absent "f").2 =
        .ok .legacy ∧
      ∃ sp, diag (if a then .legacy_await_invalid else .experimental_async) sp ∈
        check (uSyn gs table) (uSt gs table statics) ⟨none, false, a⟩ c := by
  intro gs c
  have hr : Ready gs table statics c := by unfold Ready; decide +kernel
  have hu : Undecided (uSyn gs table) c .absent "f" := undecided_absent _ no_options _
  have hl : (compileMode (uSyn gs table) (uSt gs table statics) opts c .absent "f").2 =
      .ok .legacy := absent_mode no_options (by decide +kernel)
  have hn : ¬(AwaitInstance gs c ∨ AwaitTemplate gs (uSt gs table statics) c ∨
      RuneReference gs (uSyn gs table) (uSt gs table statics) c) := by
    intro h
    have := (mode_iff hr opts hu).mpr h
    rw [hl] at this
    cases this
  simp only [not_or] at hn
  have hs : itemsOf (instanceScript c) = [.statement stmtJs] := by decide +kernel
  refine for_await_rejected (it := .statement stmtJs) hr ⟨none, false, a⟩ rfl hu hn.1 hn.2.1 hn.2.2
    (hs ▸ List.mem_cons_self) (l := .ident "y" ⟨31, 32⟩) (r := .ident "z" ⟨34, 35⟩)
    (b := .lit (.number "1") ⟨37, 38⟩) (sp := ⟨20, 40⟩) ?_
  show forAwait ∈ treesAt gs stmtJs
  simp [treesAt, groupAt, gs, groups, covers, within, stmtJs, forAwait, Es.span]

/-! ## The checks -/

/-- The hypotheses of `option_true_checks` are satisfiable (mode.option-true). -/
example (syn : JsSyntax) (st : JsStatic) :
    diag .legacy_reactive_statement_invalid stmtJs.span ∈
      check syn st ⟨some true, false, false⟩ (comp (.labeled "$" stmtJs stmtJs) []) :=
  option_true_checks syn st _ _ (by rw [effectiveRunes_eq, runesAttribute_none no_options])
    (body := stmtJs) (by
      have : itemsOf (instanceScript (comp (.labeled "$" stmtJs stmtJs) [])) =
        [.labeled "$" stmtJs stmtJs] := by decide +kernel
      exact this ▸ List.mem_cons_self)

end SvelteStatic.Pkg01SourceText01.Examples
