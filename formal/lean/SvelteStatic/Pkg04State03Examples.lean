/-
  Annex D.5 (SvelteStatic), package 04-state-03: sources that satisfy the hypotheses of the theorems
  of the package, with the result of `check` (sec-state-warnings, sec-state-fields-warnings,
  sec-state-dev-assignment-value-stale). The spans identify the nodes; they are in the order of the
  source texts in the comments.
-/
import SvelteStatic.Pkg04State03Other

namespace SvelteStatic.Pkg04State03

open SvelteCore SvelteStatic.Es SvelteStatic.Pkg05DerivedEffects01
open SvelteStatic.Unified hiding mem_nodes_iff

section Examples

/-- An identifier. -/
def exI (n : String) (a : Nat) : Es := .ident n ⟨a, a + 1⟩
/-- A call of the identifier `f`. -/
def exCall (f : String) (a : Nat) (args : List Es) (b : Nat) : Es :=
  .call (.ident f ⟨a, a + 1⟩) args false ⟨a, b⟩
/-- `let x = i;` -/
def exLet (x : String) (a : Nat) (i : List Es) (b : Nat) : Es :=
  .varDecl .let_ [.declarator (exI x (a + 1)) i ⟨a + 1, b⟩] ⟨a, b⟩
/-- An expression statement. -/
def exStmt (e : Es) (a b : Nat) : Es := .node "ExpressionStatement" [e] ⟨a, b⟩
/-- An object literal. -/
def exObj (a : Nat) : Es := .node "ObjectExpression" [] ⟨a, a + 1⟩

/-- A statement of the instance script. -/
def exScript (e : Es) : Frag := ⟨e, .stmt, .instanceScript, ctxOf instanceTop [instanceScope, moduleScope]⟩
/-- An expression of the template. -/
def exTpl (e : Es) (r : Pkg05DerivedEffects01.Role := .expr) : Frag :=
  ⟨e, r, .template, ctxOf templateTop [templateScope, instanceScope, moduleScope]⟩

/-! ### state_referenced_locally -/

/-- `let v = $state(i);`, `export { v };` when `sp` is true, `g(v);` and `h(() => v);`. -/
def exLocal (i : List Es) (sp : Bool) : Source where
  scripts := [exScript (exLet "v" 0 [exCall "$state" 3 i 9] 10)] ++
    (if sp then [exScript (.exportNamed [exI "v" 12] ⟨11, 14⟩)] else []) ++
    [exScript (exStmt (exCall "g" 20 [exI "v" 22] 24) 20 25),
     exScript (exStmt (exCall "h" 30 [.func .arrow [] [] [exI "v" 34] true ⟨32, 35⟩] 36) 30 37)]

/-- A literal argument: the read in the function of the declaration causes the warning, the read in
    the arrow function does not. -/
theorem ex_local : check (exLocal [.lit (.number "1") ⟨5, 6⟩] false) =
    .ok [⟨.es .state_referenced_locally, ⟨22, 23⟩⟩] := by rfl
/-- An object literal: no warning (state.warn.referenced-locally-object). -/
theorem ex_object : check (exLocal [exObj 5] false) = .ok [] := by rfl
/-- An export specifier reassigns the variable (state.variable.reassigned-export-specifier). -/
theorem ex_specifier : check (exLocal [exObj 5] true) =
    .ok [⟨.es .state_referenced_locally, ⟨22, 23⟩⟩] := by rfl

/-- The hypotheses of `referenced_locally_iff` (state.warn.referenced-locally). -/
example (i : List Es) (hr : (exLocal i true).prog.runeAt ⟨3, 4⟩ = true) :
    StateVar (exLocal i true) (exScript (exLet "v" 0 [exCall "$state" 3 i 9] 10)) "v" ⟨1, 2⟩ .let_
      false i [exLet "v" 0 [exCall "$state" 3 i 9] 10] :=
  ⟨_, ⟨_, _, _, _, _, rfl, ⟨.head _, .kid (.head _) (.refl _ _)⟩, .head _⟩,
    ⟨3, 4⟩, _, _, _, rfl, .inl ⟨rfl, rfl⟩, hr⟩
example : (exLocal [exObj 5] true).prog.runeAt ⟨3, 4⟩ = true := by rfl
example : Denotes (exLocal [exObj 5] true).prog ⟨22, 23⟩ ⟨1, 2⟩ :=
  (denotes_iff (by rfl)).mp (by rfl)
example : ¬ BindPos (Role.isPattern .stmt = true) (exI "v" 22)
    [exCall "g" 20 [exI "v" 22] 24, exStmt (exCall "g" 20 [exI "v" 22] 24) 20 25] :=
  fun h => h
/-- The variable is reassigned by the export specifier only. -/
example : Reassigned (exLocal [exObj 5] true) ⟨1, 2⟩ ∧ ¬ Reassigned (exLocal [exObj 5] false) ⟨1, 2⟩ :=
  ⟨(reassigned_iff (by rfl)).mp (by rfl), by rw [← reassigned_iff (by rfl)]; decide⟩
/-- `const c = i; let v = $state(c); g(v);`: IsStaticallyNonProxyable follows the name
    (sec-isstaticallynonproxyable step 4). -/
def exName (i : Es) : Source where
  scripts := [exScript (.varDecl .const_ [.declarator (exI "c" 1) [i] ⟨1, 4⟩] ⟨0, 5⟩),
    exScript (exLet "v" 10 [exCall "$state" 13 [exI "c" 15] 19] 20),
    exScript (exStmt (exCall "g" 20 [exI "v" 22] 24) 20 25)]
theorem ex_name : check (exName (.lit (.number "1") ⟨3, 4⟩)) =
    .ok [⟨.es .state_referenced_locally, ⟨22, 23⟩⟩] ∧ check (exName (exObj 3)) = .ok [] :=
  ⟨by rfl, by rfl⟩
example : NonProxyable (exName (.lit (.number "1") ⟨3, 4⟩)) (exI "c" 15) :=
  (nonProxyable_iff (by rfl)).mp (by rfl)

/-- `let v = $state(1);` and `S(v)` where the read is in the place that `f` gives. -/
def exAt (f : Es) : Source where
  scripts := [exScript (exLet "v" 0 [exCall "$state" 3 [.lit (.number "1") ⟨5, 6⟩] 9] 10), exScript f]
/-- `$inspect(v);` (state.warn.referenced-locally-inspect). -/
theorem ex_inspect : check (exAt (exStmt (exCall "$inspect" 20 [exI "v" 22] 24) 20 25)) = .ok [] := by
  rfl
example : InTrackedArgument (exAt (exStmt (exCall "$inspect" 20 [exI "v" 22] 24) 20 25)).prog
    ⟨22, 23⟩ := (inTrackedArg_iff).mp (by rfl)
/-- `let { a = v } = c();`: with `$props`, no warning (state.warn.referenced-locally-props-fallback);
    with another call, a warning. -/
def exFallback (c : String) : Es :=
  .varDecl .let_ [.declarator (.objectPat [.property [] (.defaultVal (exI "a" 21) (exI "v" 24)
    ⟨21, 25⟩) ⟨21, 25⟩] ⟨20, 26⟩) [exCall c 30 [] 33] ⟨20, 33⟩] ⟨19, 34⟩
theorem ex_fallback : check (exAt (exFallback "$props")) = .ok [] ∧
    check (exAt (exFallback "c")) = .ok [⟨.es .state_referenced_locally, ⟨24, 25⟩⟩] :=
  ⟨by rfl, by rfl⟩
example : InPropsFallback (exAt (exFallback "$props")).prog ⟨24, 25⟩ :=
  (inPropsFallback_iff).mp (by rfl)

/-! ### non_reactive_update -/

/-- `let x = 0;`, `x = 1;` when `w` is true, `export { x };` when `sp` is true, with the template
    `t`, in runes mode. -/
def exUpdate (w sp : Bool) (t : List TFrag) : Source where
  scripts := [exScript (exLet "x" 0 [.lit (.number "0") ⟨5, 6⟩] 9)] ++
    (if w then [exScript (exStmt (.assign "=" (exI "x" 10) (.lit (.number "1") ⟨12, 13⟩) ⟨10, 13⟩) 10 14)]
      else []) ++
    (if sp then [exScript (.exportNamed [exI "x" 20] ⟨18, 22⟩)] else [])
  template := t
  runesOption := some true

/-- `{x}`: a warning when an assignment or an export specifier reassigns the variable. -/
theorem ex_update : check (exUpdate true false [⟨exTpl (exI "x" 40), false, false⟩]) =
      .ok [⟨.base .non_reactive_update, ⟨1, 2⟩⟩] ∧
    check (exUpdate false true [⟨exTpl (exI "x" 40), false, false⟩]) =
      .ok [⟨.base .non_reactive_update, ⟨1, 2⟩⟩] ∧
    check (exUpdate false false [⟨exTpl (exI "x" 40), false, false⟩]) = .ok [] :=
  ⟨by rfl, by rfl, by rfl⟩
/-- `onclick={() => x}` (state.warn.non-reactive-update-handler). -/
theorem ex_handler : check (exUpdate true false
    [⟨exTpl (.func .arrow [] [] [exI "x" 40] true ⟨38, 41⟩), false, true⟩]) = .ok [] := by rfl

/-- The hypotheses of `non_reactive_variable` and `specifier_non_reactive`. -/
example (t : List TFrag) : TopVar (exUpdate true true t) "x" ⟨1, 2⟩ .let_
    [.lit (.number "0") ⟨5, 6⟩] :=
  ⟨_, .head _, rfl, .inr rfl, _, _, _, _, .head _, .head _, .inl rfl⟩
example (t : List TFrag) : NoRune (exUpdate true true t) [.lit (.number "0") ⟨5, 6⟩] := by
  refine ⟨?_, ?_, ?_⟩
  · rintro raw args ⟨_, _, _, _, h, _⟩; cases h
  · rintro ⟨_, _, _, _, _, _, _, h, _⟩; cases h
  · rintro ⟨_, _, _, _, h, _⟩; cases h
example : TemplateRead (exUpdate true true [⟨exTpl (exI "x" 40), false, false⟩]) ⟨1, 2⟩ :=
  (inTemplate_iff (by rfl)).mp (by rfl)

/-- `<script>let x;</script>` with `<p bind:this={x}></p>`, inside `{#if true}` when `b` is true. -/
def exThis : Node := .element ⟨.regular, "p", ⟨0, 0⟩, [.directive ⟨.bind, "this", [],
  some (.expression ⟨.expression, ⟨50, 51⟩, "x"⟩ false ⟨49, 52⟩), ⟨0, 0⟩, ⟨40, 52⟩⟩], [], .endTag,
  ⟨40, 60⟩⟩
def exComponent (b : Bool) : Component where
  source := ""
  ts := false
  scripts := [⟨⟨0, 20⟩, [], ⟨.program, ⟨0, 10⟩, "let x;"⟩, []⟩]
  styles := []
  options := []
  fragment := if b then [.ifBlock ⟨[⟨⟨.expression, ⟨35, 36⟩, "1"⟩, [exThis], ⟨30, 60⟩⟩], none, ⟨30, 65⟩⟩]
    else [exThis]
/-- The syntax trees of its JavaScript fragments. -/
def exTree (j : Js) : List Es :=
  if j.text = "let x;" then [exLet "x" 0 [] 9]
  else if j.text = "x" then [exI "x" 50] else [.lit (.number "1") ⟨35, 36⟩]
/-- state.warn.non-reactive-update-bind-this: a warning only inside the block. -/
theorem ex_this : check (componentSource exTree (some true) (exComponent true)) =
      .ok [⟨.base .non_reactive_update, ⟨1, 2⟩⟩] ∧
    check (componentSource exTree (some true) (exComponent false)) = .ok [] :=
  ⟨by rfl, by rfl⟩
/-- The hypotheses of `bind_this_block`. -/
example : ∃ ch, NodeAt (rootPlace (exComponent true)) true ch exThis :=
  ⟨_, .inside (.head _) (.head _) (.here (.head _))⟩
example : Denotes (componentSource exTree (some true) (exComponent true)).prog ⟨50, 51⟩ ⟨1, 2⟩ :=
  (denotes_iff (by rfl)).mp (by rfl)
/-- `component_topVar`. -/
example (b : Bool) : TopVar (componentSource exTree (some true) (exComponent b)) "x" ⟨1, 2⟩ .let_ [] :=
  component_topVar (sc := ⟨⟨0, 20⟩, [], ⟨.program, ⟨0, 10⟩, "let x;"⟩, []⟩) (.inr rfl)
    (e := exLet "x" 0 [] 9) (.head _) (.head _) (.head _) (.inl rfl)

/-! ### Performance warnings -/

/-- `function f() { class A {} new class {}(); }` at the place `pl`. -/
def exPerf (pl : Es.Place) : Source where
  scripts := [⟨.func .declaration [⟨"f", ⟨1, 2⟩⟩] [] [.cls true [⟨"A", ⟨6, 7⟩⟩] [] [] ⟨5, 9⟩,
    exStmt (.new (.cls false [] [] [] ⟨12, 14⟩) [] ⟨11, 15⟩) 11 16] false ⟨0, 20⟩, .stmt, pl,
    ctxOf instanceTop [instanceScope, moduleScope]⟩]
theorem ex_perf : check (exPerf .instanceScript) = .ok [⟨.es .perf_avoid_nested_class, ⟨5, 9⟩⟩,
      ⟨.es .perf_avoid_inline_class, ⟨11, 15⟩⟩] ∧
    check (exPerf .svelteModule) = .ok [⟨.es .perf_avoid_inline_class, ⟨11, 15⟩⟩] :=
  ⟨by rfl, by rfl⟩

/-- `$: { class A {} }` in the instance script: one warning. -/
def exReactive : Source where
  scripts := [exScript (.labeled true (.block [.cls true [⟨"A", ⟨6, 7⟩⟩] [] [] ⟨5, 9⟩] ⟨3, 10⟩) ⟨0, 10⟩)]
theorem ex_reactive : check exReactive = .ok [⟨.es .perf_avoid_nested_class, ⟨5, 9⟩⟩] := by rfl

/-! ### assignment_value_stale -/

/-- `o.k = {}` at the position `a`. -/
def exAssign (a : Nat) : Es :=
  .assign "=" (.member (exI "o" a) [] (.name "k") ⟨a, a + 2⟩) (exObj (a + 3)) ⟨a, a + 5⟩
/-- `o.k = {};`, `g(o.k = {});` and `onclick={() => (o.k = {})}`. -/
def exStale : Source where
  scripts := [exScript (exStmt (exAssign 0) 0 6), exScript (exStmt (exCall "g" 10 [exAssign 12] 18) 10 19)]
  template := [⟨exTpl (.func .arrow [] [] [exAssign 32] true ⟨30, 38⟩), false, true⟩]
theorem ex_stale_ok : check exStale = .ok [] := by rfl
/-- The three assignments evaluated with `o` a state proxy: only the argument of `g` causes the
    warning, and only in development mode. -/
def exRun : List Exec :=
  [⟨⟨0, 5⟩, true, .nullish, .obj 0⟩, ⟨⟨12, 17⟩, true, .nullish, .obj 1⟩, ⟨⟨32, 37⟩, true, .nullish, .obj 2⟩]
theorem ex_stale : exStale.staleWarnings true exRun = [⟨12, 17⟩] ∧
    exStale.staleWarnings false exRun = [] := ⟨by rfl, by rfl⟩
/-- The hypotheses of `exempt_never_warns`. -/
example : AssignAt exStale ⟨0, 5⟩ "=" False False [exStmt (exAssign 0) 0 6] ∧
    ExemptPos False False [exStmt (exAssign 0) 0 6] :=
  ⟨⟨_, _, _, _, _, .inl ⟨_, .head _, .kid (.head _) (.refl _ _), Iff.rfl, by simp [exScript]⟩⟩,
    .inl ⟨_, _, _, rfl⟩⟩
example : AssignAt exStale ⟨32, 37⟩ "=" True False
      [.func .arrow [] [] [exAssign 32] true ⟨30, 38⟩] ∧
    ExemptPos True False [.func .arrow [] [] [exAssign 32] true ⟨30, 38⟩] :=
  ⟨⟨_, _, _, _, _, .inr ⟨_, .head _, .kid (.head _) (.refl _ _), by simp, by simp [exTpl]⟩⟩,
    .inr (.inl ⟨trivial, _, _, _, _, rfl⟩)⟩

/-- `bind:value={() => 1, (v) => (o.k = {})}` and `bind:value={() => 1, (v) => g(o.k = {})}` and
    `bind:value={o.k}`. -/
def exBind : Source where
  template :=
    [⟨⟨.node "SequenceExpression" [.func .arrow [] [] [.lit (.number "1") ⟨3, 4⟩] true ⟨1, 5⟩,
        .func .arrow [] [] [exAssign 12] true ⟨10, 18⟩] ⟨1, 18⟩, .bind, .template,
        ctxOf templateTop [templateScope, instanceScope, moduleScope]⟩, false, false⟩,
      ⟨⟨.node "SequenceExpression" [.func .arrow [] [] [.lit (.number "1") ⟨33, 34⟩] true ⟨31, 35⟩,
        .func .arrow [] [] [exCall "g" 42 [exAssign 44] 50] true ⟨40, 51⟩] ⟨31, 51⟩, .bind, .template,
        ctxOf templateTop [templateScope, instanceScope, moduleScope]⟩, false, false⟩,
      ⟨⟨.member (exI "o" 60) [] (.name "k") ⟨60, 62⟩, .bind, .template,
        ctxOf templateTop [templateScope, instanceScope, moduleScope]⟩, false, false⟩]
  scripts := []
  runesOption := some true
theorem ex_bind_ok : check exBind = .ok [] := by rfl
/-- With `o` a state proxy, only the argument of `g` causes the warning. -/
theorem ex_bind : exBind.staleWarnings true [⟨⟨12, 17⟩, true, .nullish, .obj 0⟩,
    ⟨⟨44, 49⟩, true, .nullish, .obj 1⟩, ⟨⟨60, 62⟩, true, .nullish, .obj 2⟩] = [⟨44, 49⟩] := by rfl

end Examples

end SvelteStatic.Pkg04State03
