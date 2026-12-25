/-
  Annex D.3 (SvelteStatic), package 01-source-text-02: the hypotheses of the theorems of
  `Pkg01SourceText02.lean`, `Pkg01SourceText02Plain.lean` and `Pkg01SourceText02Nested.lean` can be
  satisfied together, on the small components of `Pkg01SourceText01Examples.lean`

    <script>STATEMENT</script>{EXPRESSION}

  Every example applies a theorem of the package, so that it also shows what the theorem decides.
-/
import SvelteStatic.Pkg01SourceText02
import SvelteStatic.Pkg01SourceText02Nested
import SvelteStatic.Pkg01SourceText02Kept
import SvelteStatic.Pkg01SourceText01Examples

namespace SvelteStatic.Pkg01SourceText02.Examples

open SvelteCore SvelteStatic SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Pkg01SourceText01
open SvelteStatic.Pkg01SourceText01.Examples

/-- The input with the tree `a` of the statement, the tree `e` of the expression and the compile
    options `co` (sec-annex-d-static-unified). -/
def input (a e : Es) (co : OptValue) : UInput :=
  { groups := groups a e, «syntax» := table, «static» := statics, codes := CodesTable.toJsCodes {},
    compileOptions := co }

/-- `runes: true` (options.runes). -/
def runesOn : OptValue := .object [⟨"runes", .bool true⟩]
/-- `runes: false` (options.runes). -/
def runesOff : OptValue := .object [⟨"runes", .bool false⟩]

/-- `LABEL: 1;` as a statement of the component (mode.runes.other-labels). -/
def labelItem (l : String) : TopLevelItem := .labeled l stmtJs stmtJs
/-- `LABEL: 1;` as a syntax tree, with whether the label is `$` (mode.runes.other-labels). -/
def labelTree (d : Bool) : Es := .labeled d (.lit (.number "1") ⟨30, 40⟩) ⟨20, 40⟩
/-- `{ $: 1; }` (mode.runes.nested-dollar-label). -/
def nested : Es := .block [.labeled true (.lit (.number "1") ⟨30, 38⟩) ⟨22, 38⟩] ⟨20, 40⟩
/-- `for await (x of x) x;` (source.tla.for-await). -/
def forAwait : Es :=
  .forInOf true (.ident "a" ⟨31, 32⟩) (.ident "b" ⟨33, 34⟩) (.ident "c" ⟨36, 37⟩) ⟨20, 40⟩
/-- `async () => { for await (x of x) x; }` (source.tla.for-await). -/
def forAwaitFn : Es := .func .arrow [] [] [forAwait] false ⟨20, 40⟩

/-- `props_invalid_iff` (mode.runes.props-invalid): `{$$props}` in runes mode is an error, and
    `{x}` is not. -/
example : Reported (input one (.ident "$$props" ⟨102, 120⟩) runesOn) (comp (.statement stmtJs) [])
      .legacy_props_invalid ∧
    ¬Reported (input one x runesOn) (comp (.statement stmtJs) []) .legacy_props_invalid := by
  constructor
  · refine (props_invalid_iff (by unfold Ready; decide +kernel) (by decide +kernel)).mpr
      (.inl ((refs_free (by unfold Ready; decide +kernel) _).mp ?_))
    decide +kernel
  · intro h
    rcases (props_invalid_iff (by unfold Ready; decide +kernel) (by decide +kernel)).mp h with h | h
    · exact absurd ((refs_free (by unfold Ready; decide +kernel) _).mpr h) (by decide +kernel)
    · exact absurd ((classRefs_free (by unfold Ready; decide +kernel) dollar_props).mpr h)
        (by decide +kernel)

/-- `rest_props_invalid_iff` (mode.runes.rest-props-invalid): `{$$restProps}` in runes mode. -/
example : Reported (input one (.ident "$$restProps" ⟨102, 120⟩) runesOn)
    (comp (.statement stmtJs) []) .legacy_rest_props_invalid := by
  refine (rest_props_invalid_iff (by unfold Ready; decide +kernel) (by decide +kernel)).mpr
    (.inl ((refs_free (by unfold Ready; decide +kernel) _).mp ?_))
  decide +kernel

/-- `runes_codes_legacy` (mode.runes.props-invalid): `{$$props}` in legacy mode. -/
example : ¬Reported (input one (.ident "$$props" ⟨102, 120⟩) runesOff) (comp (.statement stmtJs) [])
    .legacy_props_invalid :=
  (runes_codes_legacy (by decide +kernel)).1

/-- `reactive_tree_iff` (mode.runes.reactive-statement, mode.runes.nested-dollar-label): `$: 1;` is an
    error in runes mode, and `{ $: 1; }` is not. -/
example : Reported (input (labelTree true) x runesOn) (comp (labelItem "$") [])
      .legacy_reactive_statement_invalid ∧
    ¬Reported (input nested x runesOn) (comp (.statement stmtJs) [])
      .legacy_reactive_statement_invalid := by
  constructor
  · refine (reactive_tree_iff (by decide +kernel) ?_).mpr
      ⟨_, rfl, .lit (.number "1") ⟨30, 40⟩, ⟨20, 40⟩, ?_⟩
    · intro sc hs; cases hs; decide +kernel
    · simp [treesAt, groupAt, input, groups, covers, script, programJs, within, labelTree, Es.span]
  · intro h
    obtain ⟨b, code, h⟩ := (reactive_iff (by decide +kernel)).mp h
    simp [itemsOf, instanceScript, comp, script, scriptIsModule] at h

/-- `full_plain` (mode.runes.other-labels): `a: 1;` in runes mode has the diagnostics of `1;`. -/
example : checkUnifiedFull (input (labelTree false) x runesOn) (comp (.statement stmtJs) []) =
    checkUnifiedFull (input (labelTree false) x runesOn) (comp (labelItem "a") []) :=
  full_plain (input (labelTree false) x runesOn) (comp (labelItem "a") []) (by decide +kernel)

/-- The hypothesis of `nested_label_kept` (mode.runes.nested-dollar-label), with a tree that
    `relabelRoot` changes: `{ $: 1; }` in runes mode. -/
example : determineMode (uSyn (groups nested x) table) (uSt (groups nested x) table statics)
      (CheckOptions.ofCompile runesOn) (comp (.statement stmtJs) []) = .runes ∧
    relabelRoot nested =
      .block [.labeled false (.lit (.number "1") ⟨30, 38⟩) ⟨22, 38⟩] ⟨20, 40⟩ :=
  ⟨by decide +kernel, by simp [nested, relabelRoot, relabel, relabelL]⟩

/-- `{let a = 1}` (sec-declaration-tag-syntax). -/
def declJs : Js := ⟨.declaration, ⟨102, 120⟩, "let a = 1"⟩
/-- The component with the statement `it` and a declaration tag (mode.unmarked.declaration-tag). -/
def declComp (it : TopLevelItem) : Component :=
  { source := "", ts := false, scripts := [script it], styles := [], options := [],
    fragment := [.declarationTag ⟨declJs, ⟨101, 121⟩⟩] }
/-- The input of `declComp`. -/
def declInput : UInput :=
  { input one x (.object []) with
    «syntax» := ⟨[], [entry declJs, entry stmtJs, entry programJs]⟩ }

/-- `declaration_tag_iff` (mode.unmarked.declaration-tag): a declaration tag in a legacy component
    without a mark is accepted, and with a labelled statement at the top level of the instance
    script it is not. -/
example : ¬Reported declInput (declComp (.statement stmtJs)) .declaration_tag_no_legacy_mode ∧
    Reported declInput (declComp (labelItem "a")) .declaration_tag_no_legacy_mode := by
  constructor
  · intro h
    have hr : Ready declInput.groups declInput.syntax declInput.static (declComp (.statement stmtJs)) := by
      unfold Ready; decide +kernel
    have := (marked_iff hr).mpr ((declaration_tag_iff hr (by decide +kernel)).mp h).1
    exact absurd this (by decide +kernel)
  · refine (declaration_tag_iff (by unfold Ready; decide +kernel) (by decide +kernel)).mpr
      ⟨.label (l := "a") (b := stmtJs) (code := stmtJs) ?_, ⟨declJs, ⟨101, 121⟩⟩, _,
        List.mem_cons_self, List.mem_cons_self⟩
    simp [itemsOf, instanceScript, declComp, script, scriptIsModule, labelItem]

/-- `item_tree`: the tree of the statement is one of the trees of the item. -/
theorem stmt_tree (a : Es) (co : OptValue) (h : a.span = ⟨20, 40⟩) :
    a ∈ treesAt (input a x co).groups (fragOccs.itemCode (.statement stmtJs)) := by
  simp [treesAt, groupAt, input, groups, covers, fragOccs.itemCode, stmtJs, within, h]

/-- The hypotheses of `instance_experimental`, `instance_legacy`, `legacy_await_iff` and
    `await_experimental` (source.tla.instance-experimental, source.tla.instance-legacy,
    source.tla.for-await): a `for await` statement at the top level of the instance script of a
    component in legacy mode is reported with one of the two codes, whatever the value of
    `experimental.async` is. -/
example (co : OptValue) (hc : co = .object [⟨"runes", .bool false⟩]) :
    (asyncOn (input forAwait x co) = false ∧
      Reported (input forAwait x co) (comp (.statement stmtJs) []) .experimental_async) ∨
    (asyncOn (input forAwait x co) = true ∧
      Reported (input forAwait x co) (comp (.statement stmtJs) []) .legacy_await_invalid) := by
  subst hc
  generalize hu : input forAwait x (.object [⟨"runes", .bool false⟩]) = u
  have hg : u.groups = groups forAwait x := by rw [← hu]; rfl
  have hm : modeOf u (comp (.statement stmtJs) []) = .legacy := by rw [← hu]; decide +kernel
  have hr : Ready u.groups u.syntax u.static (comp (.statement stmtJs) []) := by
    rw [← hu]; unfold Ready; decide +kernel
  have hf : ForReady u.groups u.syntax u.static (comp (.statement stmtJs) []) := by
    rw [← hu]; unfold ForReady; decide +kernel
  have hi : TopLevelItem.statement stmtJs ∈ itemsOf (instanceScript (comp (.statement stmtJs) [])) := by
    simp [itemsOf, instanceScript, comp, script, scriptIsModule]
  have ht : TopAwait u.groups (.statement stmtJs) := by
    rw [hg]; exact ⟨_, stmt_tree forAwait (.object []) rfl, _, .inr .here⟩
  cases ha : asyncOn u with
  | false => exact .inl ⟨rfl, _, instance_experimental hr hf ha hi ht⟩
  | true =>
    exact .inr ⟨rfl, instance_legacy hr hf ha hm ⟨_, hi, ht⟩⟩

/-- `tla_allowed` and `await_experimental` (source.tla.instance-allowed): `await x` at the top level of
    the instance script of a component in runes mode is reported without the option and accepted
    with it. -/
example : (asyncOn (input (awaitX ⟨20, 40⟩) x runesOn) = false ∧
      Reported (input (awaitX ⟨20, 40⟩) x runesOn) (comp (.statement stmtJs) []) .experimental_async) ∨
    (asyncOn (input (awaitX ⟨20, 40⟩) x runesOn) = true ∧
      ¬Reported (input (awaitX ⟨20, 40⟩) x runesOn) (comp (.statement stmtJs) [])
        .legacy_await_invalid) := by
  generalize hu : input (awaitX ⟨20, 40⟩) x runesOn = u
  have hg : u.groups = groups (awaitX ⟨20, 40⟩) x := by rw [← hu]; rfl
  have hm : modeOf u (comp (.statement stmtJs) []) = .runes := by rw [← hu]; decide +kernel
  have hr : Ready u.groups u.syntax u.static (comp (.statement stmtJs) []) := by
    rw [← hu]; unfold Ready; decide +kernel
  have hf : ForReady u.groups u.syntax u.static (comp (.statement stmtJs) []) := by
    rw [← hu]; unfold ForReady; decide +kernel
  have hi : TopLevelItem.statement stmtJs ∈ itemsOf (instanceScript (comp (.statement stmtJs) [])) := by
    simp [itemsOf, instanceScript, comp, script, scriptIsModule]
  have ht : TopAwait u.groups (.statement stmtJs) := by
    rw [hg]; exact ⟨_, stmt_tree (awaitX ⟨20, 40⟩) (.object []) rfl, _, .inl .here⟩
  cases ha : asyncOn u with
  | false => exact .inl ⟨rfl, await_experimental hr hf ha (.inl ⟨_, hi, ht⟩)⟩
  | true => exact .inr ⟨rfl, (tla_allowed hr hf ha hm).2⟩

/-- The component with a module script and an instance script (sec-component-structure). -/
def moduleComp : Component :=
  { comp (.statement stmtJs) [] with
    scripts := [⟨⟨130, 170⟩, [⟨"module", none, ⟨131, 137⟩⟩], ⟨.program, ⟨140, 160⟩, "statement"⟩,
      [.statement ⟨.statement, ⟨142, 158⟩, "statement"⟩]⟩, script (.statement stmtJs)] }
/-- The input of `moduleComp`: `await x` in the module script, `for await` in a function of the
    instance script (source.tla.module-script, source.tla.for-await). -/
def moduleInput : UInput :=
  { input forAwaitFn x runesOff with
    groups := ⟨[awaitX ⟨142, 158⟩], ⟨140, 160⟩, .moduleScript⟩ :: groups forAwaitFn x,
    «syntax» := ⟨[], entry ⟨.statement, ⟨142, 158⟩, "statement"⟩ :: table.fragments⟩ }

/-- `module_await_accepted` (source.tla.module-script, source.tla.for-await): `await x` at the top level
    of the module script and a `for await` statement in a function of the instance script are
    accepted in legacy mode, for either value of `experimental.async`. -/
example : ¬Reported moduleInput moduleComp .experimental_async ∧
    ¬Reported moduleInput moduleComp .legacy_await_invalid := by
  have hr : Ready moduleInput.groups moduleInput.syntax moduleInput.static moduleComp := by
    unfold Ready; decide +kernel
  have hf : ForReady moduleInput.groups moduleInput.syntax moduleInput.static moduleComp := by
    unfold ForReady; decide +kernel
  have hm : (moduleInput.ctx moduleComp).runes = false := by decide +kernel
  refine module_await_accepted hr hf ?_ ?_ ?_
  · rw [← awaitSpans_iff hr hf]
    rintro ⟨sp, hs⟩
    have : awaitSpans (moduleInput.ctx moduleComp) = [] := by decide +kernel
    rw [this] at hs; cases hs
  · rintro sp ⟨h, _⟩
    rw [hm] at h; cases h
  · intro r hr'
    have : (moduleInput.ctx moduleComp).classRefs = [] := by decide +kernel
    rw [this] at hr'; cases hr'

/-- `experimental: { async: true }` and `runes: RUNES` (async.enable.option). -/
def asyncOpts (r : Bool) : OptValue :=
  .object [⟨"runes", .bool r⟩, ⟨"experimental", .object [⟨"async", .bool true⟩]⟩]

/-- `asyncOn_iff` (source.tla.instance-experimental): the option is on with `true`, and off with `false`
    and without the option. -/
example : asyncOn (input one x (asyncOpts true)) = true ∧
    asyncOn (input one x (.object [⟨"experimental", .object [⟨"async", .bool false⟩]⟩])) = false ∧
    asyncOn (input one x runesOn) = false := by
  refine ⟨(asyncOn_iff _).mpr rfl, ?_, ?_⟩ <;> rfl

/-- `module_script_accepted` (source.tla.module-script): the hypotheses hold for a component with
    `await x` in the module script, and the rewriting removes it. -/
example : checkAll (uSyn (without .all .moduleScript moduleInput.groups) moduleInput.syntax)
      (uSt (without .all .moduleScript moduleInput.groups) moduleInput.syntax moduleInput.static)
      moduleInput.codes runesOff [] moduleComp =
    checkAll (uSyn moduleInput.groups moduleInput.syntax)
      (uSt moduleInput.groups moduleInput.syntax moduleInput.static) moduleInput.codes runesOff []
      moduleComp ∧
    (without .all .moduleScript moduleInput.groups).map (·.roots) ≠ moduleInput.groups.map (·.roots) := by
  refine ⟨module_script_accepted (by intro b h; cases h) _ _ _ _ _ _ _ (by decide +kernel)
    (by decide +kernel) (by decide +kernel), ?_⟩
  intro h
  have h1 := congrArg List.head? h
  simp [without, stripGroups, moduleInput, awaitX, stripL, strip, Strip.drops,
    show (Es.Place.moduleScript == Es.Place.moduleScript) = true from rfl] at h1

/-- `instance_script_accepted` (source.tla.instance-allowed): the hypotheses hold for `await x` at the
    top level of the instance script, with `experimental.async` and in runes mode. -/
example : allCtx (ctxIn .runes (without .all .instanceScript (groups (awaitX ⟨20, 40⟩) x)) table
      statics (CodesTable.toJsCodes {}) (asyncOpts true) (comp (.statement stmtJs) [])) [] =
    checkAll (uSyn (groups (awaitX ⟨20, 40⟩) x) table) (uSt (groups (awaitX ⟨20, 40⟩) x) table statics)
      (CodesTable.toJsCodes {}) (asyncOpts true) [] (comp (.statement stmtJs) []) :=
  instance_script_accepted (by intro b h; cases h) _ _ _ _ _ _ _ rfl (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

end SvelteStatic.Pkg01SourceText02.Examples
