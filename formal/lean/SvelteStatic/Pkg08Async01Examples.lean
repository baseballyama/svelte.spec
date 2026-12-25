/-
  Annex D.5 (SvelteStatic), package 08-async-01: satisfiability of the hypotheses of
  Pkg08Async01.lean, on one component

    <script>
      await a; async function f() { $derived(await b); }
    </script>
    <p title={await c} use:u={await d} bind:v={async () => await e, (x) => {}}></p>

  with its syntax trees, for both values of the option and in both modes; and evaluations of
  `checkAsync` and `checkAsyncModule` on it.
-/
import SvelteStatic.Pkg08Async01

namespace SvelteStatic.Pkg08Async01.Examples

open SvelteCore SvelteStatic.Es SvelteStatic.Unified

/-- An expression fragment of the example. -/
def js (a b : Nat) (t : String) : Js := ⟨.expression, ⟨a, b⟩, t⟩

/-- `await x` at `a`. -/
def aw (x : String) (a : Nat) : Es := .await (.ident x ⟨a + 6, a + 7⟩) ⟨a, a + 7⟩

/-- `await a;` -/
def stmtA : Es := .node "ExpressionStatement" [aw "a" 10] ⟨10, 18⟩
/-- `$derived(await b)` -/
def derivedCall : Es := .call (.ident "$derived" ⟨40, 48⟩) [aw "b" 49] false ⟨40, 57⟩
/-- `async function f() { $derived(await b); }` -/
def stmtF : Es := .func .declaration [⟨"f", ⟨34, 35⟩⟩] [] [.node "ExpressionStatement" [derivedCall] ⟨40, 58⟩]
  false ⟨19, 60⟩
/-- `async () => await e` -/
def getter : Es := .func .arrow [] [] [aw "e" 162] true ⟨150, 169⟩
/-- `(x) => {}` -/
def setter : Es := .func .arrow [] [.ident "x" ⟨172, 173⟩] [] false ⟨171, 180⟩
/-- `async () => await e, (x) => {}` -/
def accessors : Es := .node "SequenceExpression" [getter, setter] ⟨150, 180⟩

/-- `title={await c}` -/
def titleJs : Js := js 80 87 "await c"
/-- `use:u={await d}` -/
def useJs : Js := js 100 107 "await d"
/-- `bind:v={async () => await e, (x) => {}}` -/
def bindJs : Js := js 150 180 "async () => await e, (x) => {}"

/-- `title={await c}` -/
def title : Attribute := ⟨"title", ⟨73, 78⟩, .expression titleJs false ⟨79, 88⟩, ⟨73, 88⟩⟩
/-- `use:u={await d}` -/
def use : Directive := ⟨.use, "u", [], some (.expression useJs false ⟨99, 108⟩), ⟨93, 94⟩, ⟨89, 108⟩⟩
/-- `bind:v={async () => await e, (x) => {}}` -/
def bind : Directive :=
  ⟨.bind, "v", [], some (.expression bindJs false ⟨149, 181⟩), ⟨145, 146⟩, ⟨140, 181⟩⟩

/-- The `p` element. -/
def elem : Element where
  form := .regular
  name := "p"
  nameSpan := ⟨71, 72⟩
  attributes := [.attribute title, .directive use, .directive bind]
  children := []
  ending := .selfClosing
  span := ⟨70, 190⟩

/-- The component. -/
def comp : Component where
  source := ""
  ts := false
  scripts := [⟨⟨0, 69⟩, [], ⟨.program, ⟨8, 60⟩, ""⟩, [.statement ⟨.statement, ⟨10, 18⟩, "await a;"⟩,
    .functionDecl ⟨"f", ⟨34, 35⟩⟩ true false false ⟨.statement, ⟨19, 60⟩, "f"⟩]⟩]
  styles := []
  options := []
  fragment := [.element elem]

/-- An entry of the syntax table that the scope analysis completes. -/
def entry (k : JsKind) (sp : Span) (shape : ExprShape := .other) : FragmentEntry :=
  ⟨k, sp, shape, [], [], false, []⟩

/-- The input for the compile options `co`. -/
def input (co : OptValue) : UInput where
  groups := [⟨[stmtA, stmtF], ⟨8, 60⟩, .instanceScript⟩, ⟨[aw "c" 80], ⟨80, 87⟩, .template⟩,
    ⟨[aw "d" 100], ⟨100, 107⟩, .template⟩, ⟨[accessors], ⟨150, 180⟩, .template⟩]
  «syntax» := ⟨[], [entry .statement ⟨10, 18⟩, entry .statement ⟨19, 60⟩, entry .expression ⟨80, 87⟩,
    entry .expression ⟨100, 107⟩, entry .expression ⟨150, 180⟩]⟩
  «static» := { bound := [], sites := [⟨⟨40, 48⟩, ⟨[.callee [false] false true], .expressionStatement none, false, false⟩⟩] }
  codes := {}
  compileOptions := co

/-- Compile options with `experimental.async` and `runes`. -/
def opts (a r : Bool) : OptValue :=
  .object [⟨"experimental", .object [⟨"async", .bool a⟩]⟩, ⟨"runes", .bool r⟩]

/-! ## The hypotheses -/

theorem on_true (r : Bool) : asyncOn (input (opts true r)) comp := by cases r <;> rfl
theorem on_false (r : Bool) : ¬asyncOn (input (opts false r)) comp := by
  cases r <;> exact Bool.false_ne_true

theorem mode_runes (a : Bool) : ((input (opts a true)).ctx comp).mode = .runes := by cases a <;> rfl
theorem mode_legacy (a : Bool) : ((input (opts a false)).ctx comp).mode = .legacy := by cases a <;> rfl

/-- The statement `await a;` is a tree of the component with the root `instance`. -/
theorem stmtA_src (co : OptValue) : { root := .instance, tree := stmtA } ∈ srcsOf (input co) comp := by
  simp only [srcsOf, sources, List.mem_append, List.mem_map]
  exact Or.inl (Or.inl ⟨stmtA, by rw [show (treesOf (input co).groups).inst = [stmtA, stmtF] from rfl]; simp, rfl⟩)

theorem at_a : At stmtA [⟨stmtA, .other⟩] (aw "a" 10) := .child (.root _) (by simp [stmtA, slots, children])

/-- `TopLevelAwait` (async.enable.required-tla) holds in the component, for all options. -/
theorem topLevel_example (co : OptValue) :
    TopLevelAwait (runesOf ((input co).ctx comp)) (srcsOf (input co) comp) ⟨10, 17⟩ := by
  refine ⟨_, stmtA_src co, rfl, _, ?_, Or.inl ⟨⟨_, at_a⟩, ?_⟩⟩
  · rw [← topLevelB_iff]; rfl
  · intro q hq h
    simp only [List.mem_singleton] at hq
    subst hq
    obtain ⟨_, _, _, _, h, _⟩ := h
    cases h

/-- Both modes without the option (async.enable.required-tla, async.enable.order). -/
example (r : Bool) : ∃ d ∈ checkAsync (input (opts false r)) comp,
    d.code.name = "experimental_async" ∧ d.span = ⟨10, 17⟩ :=
  required_tla _ _ _ (on_false r) (topLevel_example _)

example (r : Bool) : ∃ d, firstAwait (checkAsync (input (opts false r)) comp) = some d ∧
    d.code.name = "experimental_async" :=
  (order_option_first _ _ (on_false r)).2 ⟨⟨10, 17⟩, (suspending_cases _ _ _ _).mpr (Or.inl (topLevel_example _))⟩

/-- Legacy mode with the option (async.enable.runes-only). -/
example : ∃ d, firstAwait (checkAsync (input (opts true false)) comp) = some d ∧
    d.code.name = "legacy_await_invalid" :=
  runes_only_first _ _ (on_true false) (by rw [mode_legacy]; decide)
    ⟨⟨10, 17⟩, (suspending_cases _ _ _ _).mpr (Or.inl (topLevel_example _))⟩

/-- The positions of the element (async.suspending.positions, async.enable.illegal-directive). -/
example : Position (.element elem) titleJs .allowed :=
  .attribute (a := title) (by simp [elem]) (by simp [title, valueExprs, AttrValue.chunkList])
example : Position (.element elem) useJs .banned :=
  .bannedDirective (d := use) (by simp [elem]) (Or.inl rfl) rfl (by simp [valueExprs, AttrValue.chunkList])
example : Position (.element elem) bindJs .binding :=
  .bind (d := bind) (by simp [elem]) rfl rfl (by simp [valueExprs, AttrValue.chunkList])

/-- `await e` in the async arrow-function getter is suspending (sec-issuspendingawait step 2). -/
example (R : Runes) : At accessors [⟨getter, .other⟩, ⟨accessors, .other⟩] (aw "e" 162) ∧
    Suspending R (.template true) [⟨getter, .other⟩, ⟨accessors, .other⟩] :=
  ⟨.child (.child (.root _) (by simp [accessors, slots, children])) (by simp [getter, slots, children]),
    accessor_suspending R (pre := []) rfl (by simp)⟩

/-- The same arrow function anywhere else is a function like any other
    (async.enable.non-suspending). -/
example (R : Runes) : Listed R (.template false) [⟨getter, .other⟩, ⟨accessors, .other⟩] :=
  .inFunction (pre := []) (Or.inl ⟨_, _, _, _, _, _, rfl⟩) (by rintro b hb ⟨h, _⟩; cases hb; cases h) (by simp)

/-- `$derived(await b)` in an async function: step 1 fails and step 2.b holds
    (async.enable.required-derived). -/
example : InDerivedArg (moduleRunes [stmtA, stmtF]) [⟨derivedCall, .arg⟩, ⟨stmtF, .other⟩] ∧
    ¬TopLevel (moduleRunes [stmtA, stmtF]) [⟨derivedCall, .arg⟩, ⟨stmtF, .other⟩] := by
  rw [← derivedB_iff, ← topLevelB_iff]; decide

/-- `f = async () => await e;`, and nothing else in the component. -/
def onlyFunction (co : OptValue) : UInput :=
  { input co with groups := [⟨[.assign "=" (.ident "f" ⟨140, 141⟩) getter ⟨140, 169⟩], ⟨140, 169⟩, .instanceScript⟩] }

/-- The component without a template. -/
def compF : Component := { comp with fragment := [] }

/-- The only tree of the component. -/
def srcF : Src := { root := .instance, tree := .assign "=" (.ident "f" ⟨140, 141⟩) getter ⟨140, 169⟩ }

/-- The nodes of the tree with their paths. -/
theorem occs_srcF : occsFrom [] srcF.tree = [([], srcF.tree),
    ([⟨srcF.tree, .other⟩], .ident "f" ⟨140, 141⟩), ([⟨srcF.tree, .other⟩], getter),
    ([⟨getter, .other⟩, ⟨srcF.tree, .other⟩], aw "e" 162),
    ([⟨aw "e" 162, .other⟩, ⟨getter, .other⟩, ⟨srcF.tree, .other⟩], .ident "e" ⟨168, 169⟩)] := by
  have leaf : ∀ p n sp, occsFrom p (.ident n sp) = [(p, .ident n sp)] := by
    intro p n sp; rw [occsFrom]; rfl
  have haw : ∀ p, occsFrom p (aw "e" 162) = [(p, aw "e" 162), (⟨aw "e" 162, .other⟩ :: p, .ident "e" ⟨168, 169⟩)] := by
    intro p; rw [occsFrom]
    show _ :: (occsFrom _ (.ident "e" ⟨168, 169⟩) ++ []) = _
    rw [leaf]; rfl
  have hget : ∀ p, occsFrom p getter = (p, getter) :: occsFrom (⟨getter, .other⟩ :: p) (aw "e" 162) := by
    intro p; rw [occsFrom]
    show _ :: (occsFrom _ (aw "e" 162) ++ []) = _
    rw [List.append_nil]
  rw [occsFrom]
  show _ :: (occsFrom _ (.ident "f" ⟨140, 141⟩) ++ (occsFrom _ getter ++ [])) = _
  rw [leaf, hget, haw]; rfl

/-- The hypotheses of `listed_accepted` hold for a component with an `await` in an async arrow
    function of the instance script (async.enable.non-suspending), for all options. -/
example (co : OptValue) : ∀ d ∈ checkAsync (onlyFunction co) compF, isAwaitDiag d = false := by
  have hs : ∀ s ∈ srcsOf (onlyFunction co) compF, s = srcF := by
    intro s h
    rw [show srcsOf (onlyFunction co) compF = [srcF] from rfl] at h
    simpa using h
  refine listed_accepted _ _ ?_ ?_
  · intro s h p sp ha
    rw [hs s h] at ha ⊢
    have h1 := mem_awaits.mpr ha
    rw [awaits, occs_srcF] at h1
    simp [List.filterMap, awaitSpan, srcF, getter, aw] at h1
    obtain ⟨rfl, -⟩ := h1
    refine .inFunction (pre := []) (Or.inl ⟨_, _, _, _, _, _, rfl⟩) ?_ (by simp)
    intro b hb; cases hb
  · intro s h _ p sp ha
    rw [hs s h] at ha
    have h1 := mem_forAwaits.mpr ha
    rw [forAwaits, occs_srcF] at h1
    simp [List.filterMap, forAwaitSpan, srcF, getter, aw] at h1

/-! ## Evaluations -/

/-- The codes of the rules for `await`, with their spans' starts. -/
def codes (u : UInput) : List (String × Nat) :=
  ((checkAsync u comp).filter isAwaitDiag).map (fun d => (d.code.name, d.span.start))

-- without the option, runes mode: the top-level await, `$derived(await b)` and the template
#guard codes (input (opts false true)) = [("experimental_async", 10), ("experimental_async", 49),
  ("experimental_async", 80), ("experimental_async", 100), ("experimental_async", 162)]
-- in legacy mode `$derived` is not a rune
#guard codes (input (opts false false)) = [("experimental_async", 10),
  ("experimental_async", 80), ("experimental_async", 100), ("experimental_async", 162)]
-- with the option, runes mode: only the `use:` and `bind:` directives
#guard codes (input (opts true true)) = [("illegal_await_expression", 100), ("illegal_await_expression", 150)]
#guard codes (input (opts true false)) = [("legacy_await_invalid", 10), ("legacy_await_invalid", 80),
  ("legacy_await_invalid", 100), ("legacy_await_invalid", 162), ("illegal_await_expression", 100),
  ("illegal_await_expression", 150)]

/-- The Svelte module `await a; async function f() { $derived(await b); }`. -/
def modInput : ModuleInput := { roots := [stmtA, stmtF], span := ⟨0, 60⟩, «exports» := [] }

#guard ((checkAsyncModule modInput {} (.object []) []).filter isAwaitDiag).map (·.span.start) = [49]
#guard ((checkAsyncModule modInput {} (.object [⟨"experimental", .object [⟨"async", .bool true⟩]⟩]) []).filter
  isAwaitDiag).isEmpty

/-- `async function f($derived) { $derived(await b); }`: a call of the parameter, not of the rune
    (scope.dollar.params-exempt). -/
def stmtShadow : Es := .func .declaration [⟨"f", ⟨34, 35⟩⟩] [.ident "$derived" ⟨36, 38⟩]
  [.node "ExpressionStatement" [derivedCall] ⟨40, 58⟩] false ⟨19, 60⟩

/-- The callee is a rune reference in the first module and not in the second. -/
example : moduleRunes [stmtA, stmtF] "$derived" ⟨40, 48⟩ = true ∧
    moduleRunes [stmtShadow] "$derived" ⟨40, 48⟩ = false := by decide

/-- The hypothesis of `declared_not_rune` holds in the second module. -/
example : ¬RuneArg (moduleRunes [stmtShadow]) "$derived" ⟨derivedCall, .arg⟩ :=
  declared_not_rune _ (by decide)

#guard ((checkAsyncModule { modInput with roots := [stmtShadow] } {} (.object []) []).filter isAwaitDiag).isEmpty

/-- The hypothesis of `module_iff` holds for the empty options object. -/
example : ∃ ws, validateModule (.object []) = .ok ws := ⟨_, rfl⟩

end SvelteStatic.Pkg08Async01.Examples
