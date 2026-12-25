/-
  Annex D.5 (SvelteStatic), package 06-props-02: the argument, spread and duplicate errors of the
  runes of chapter 06 (`$props()`, `$props.id()`, `$bindable()`, `$host()`, `$inspect()`,
  `$inspect().with()`, `$inspect.trace()`), decided over the ECMAScript syntax trees of a component or
  of a Svelte module.

  The unified check reads the arguments of a rune call of a component from the syntax oracle
  (`JsStatic.site`: the steps outward from the reference). Here they are those of the call node in the
  trees: `argOf` gives the codes of one call from its argument list, `callsOf` lists the calls of one
  rune in document order, and `dupDiags` reports every call after the first. `checkCalls` and
  `checkModuleCalls` are the checks of package 06-props-01 (`checkPlaced`, `checkModulePlaced`, which
  decide the placement over the same trees) with these answers in the place of those of the oracle;
  the command `check-rune-calls` runs them.

  ECMAScript is an external standard: the trees (`Es`) and the other oracles stay parameters.
  See spec/93-annex-d-formal/05-static.md.
-/
import SvelteStatic.Pkg06Props01Refs

namespace SvelteStatic.Pkg06Props02

open SvelteCore SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Pkg06Props01

/-- The rune of chapter 06 that a callee names (sec-getrunename), with its base name and the span of
    the identifier: the runes of `Pkg06Props01.calleeOf`, `$inspect`, and `with` as a member of a call
    of `$inspect` (step 4 of GetRuneName). -/
def calleeOf06 : Es → Option (Rune × String × Span)
  | .ident n s => if n = "$inspect" then some (.inspect, n, s) else calleeOf (.ident n s)
  | .member (.call (.ident n s) _ _ _) [] (.name p) _ =>
    if n = "$inspect" ∧ p = "with" then some (.inspectWith, n, s) else none
  | f => calleeOf f

/-- The codes of the argument rules for a call of the rune `r` with the arguments `args`
    (sec-runes-early-errors): the spread check (props.early.spread, props.id.early.arguments,
    bindable.early.arguments, host.early.arguments, inspect.with.early.arguments,
    inspect.trace.early.arguments; not for `$inspect`, inspect.early.arguments), which hides the
    others for the five runes of props.early.spread-precedence; the runes without arguments
    (props.early.arguments, props.id.early.arguments, host.early.arguments); the number of arguments
    (bindable.early.arguments, inspect.early.arguments, inspect.with.early.arguments,
    inspect.trace.early.arguments). -/
def argCodes (r : Rune) (args : List Es) : List Code :=
  let spread := r != .inspect && args.any isSpreadArg
  if Ctx.spreadPrecedes r && spread then [.rune_invalid_spread]
  else
    (if spread then [.rune_invalid_spread] else []) ++
      (if Ctx.noArguments r && !args.isEmpty then [.rune_invalid_arguments] else []) ++
      (if Ctx.argsAllowed r args.length then [] else [.rune_invalid_arguments_length])

/-- The argument diagnostics of one node: those of `argCodes`, at the name of the rune, when it is a
    call of a rune of chapter 06 (sec-rune-references). -/
def argOf (env : PEnv) : Es × List PathStep → List Diagnostic
  | (.call f args _ _, _) =>
    match calleeOf06 f with
    | some (r, n, s) => if env.rune n s then (argCodes r args).map (fun c => diag c s) else []
    | none => []
  | _ => []

/-- The argument diagnostics of the groups of a component or of a Svelte module. The inner call of
    `$inspect(...).with(...)` is a node of its own (inspect.early.arguments, "including in the `.with`
    form"). -/
def argDiags (env : PEnv) (gs : List PlacedGroup) : List Diagnostic :=
  gs.flatMap (fun g => (g.roots.flatMap (occ [])).flatMap (argOf env))

/-- The span of the name and the arguments, when the node is a call of the rune `r`. -/
def callAt (env : PEnv) (r : Rune) : Es × List PathStep → Option (Span × List Es)
  | (.call f args _ _, _) =>
    match calleeOf06 f with
    | some (r', n, s) => if r' = r ∧ env.rune n s = true then some (s, args) else none
    | none => none
  | _ => none

/-- The calls of the rune `r` in a component, in document order (module script, instance script,
    template): the span of the name and the arguments. -/
def callsOf (env : PEnv) (gs : List PlacedGroup) (r : Rune) : List (Span × List Es) :=
  gs.flatMap (fun g => (g.roots.flatMap (occ [])).filterMap (callAt env r))

/-- props.early.duplicate, props.id.early.duplicate: `props_duplicate` at every call of the rune after
    the first, except that a call with a spread argument has only `rune_invalid_spread`
    (props.early.spread-precedence). -/
def dupDiags (env : PEnv) (gs : List PlacedGroup) (r : Rune) : List Diagnostic :=
  (((callsOf env gs r).drop 1).filter (fun c => !c.2.any isSpreadArg)).map
    (fun c => diag .props_duplicate c.1)

/-- The runes of chapter 06. -/
def runes06 : List Rune :=
  [.props, .propsId, .bindable, .host, .inspect, .inspectWith, .inspectTrace]

/-- The spans of the names of the calls of the runes of chapter 06. -/
def callSpans (env : PEnv) (gs : List PlacedGroup) : List Span :=
  runes06.flatMap (fun r => (callsOf env gs r).map (·.1))

/-- The codes of the argument rules. The runes of chapters 04 and 05 have them too. -/
def isArgCode : Code → Bool
  | .rune_invalid_spread | .rune_invalid_arguments | .rune_invalid_arguments_length => true
  | _ => false

/-- The codes of the rules on rune references and rune calls that never apply to a call of a rune of
    chapter 06: the placement of the state creation runes and of the effects (the runes of chapter 06
    have placement codes of their own, and `$inspect` has none, inspect.early.arguments), and the codes
    of a keypath that is not a rune name or is not called (sec-runes-early-errors). -/
def isForeignCode : Code → Bool
  | .state_invalid_placement | .effect_invalid_placement | .rune_invalid_computed_property
  | .rune_invalid_name | .rune_missing_parentheses | .rune_removed | .rune_renamed => true
  | _ => false

/-- What the trees decide: `props_duplicate`, and, at the calls of the runes of chapter 06, the argument
    codes and the codes that no such call has. -/
def decided (spans : List Span) (d : UDiag) : Bool :=
  match d.code with
  | .base .props_duplicate => true
  | .base c => (isArgCode c || isForeignCode c) && spans.contains d.span
  | _ => false

/-- **The unified check of a component, with the arguments and the duplicates of the runes of chapter
    06 decided over the syntax trees**: the diagnostics of `checkPlaced` without those that the trees
    decide, and `argDiags` and `dupDiags`; `$props()` and `$props.id()` are counted separately
    (props.early.duplicate). -/
def checkCalls (u : UInput) (c : Component) : List UDiag :=
  let env := compEnv u c
  (checkPlaced u c).filter (fun d => !decided (callSpans env u.groups) d) ++
    (argDiags env u.groups ++ (dupDiags env u.groups .props ++ dupDiags env u.groups .propsId)).map
      UDiag.ofBase

/-- **The unified check of a Svelte module, with the arguments of the runes of chapter 06 decided over
    its syntax tree** (as `checkCalls`; props.early.duplicate and props.id.early.duplicate speak of
    components, and a module has no valid `$props()` call); an error of the compile options is the
    only diagnostic (sec-compile-options-errors). -/
def checkModuleCalls (m : ModuleInput) (side : SideTable) (co : OptValue) (filtered : List String) :
    List UDiag :=
  let env := Pkg06Props01.moduleEnv m.roots side
  match validateModule co with
  | .error _ => checkModulePlaced m side co filtered
  | .ok _ =>
    (checkModulePlaced m side co filtered).filter
        (fun d => !decided (callSpans env [moduleGroup m]) d) ++
      (argDiags env [moduleGroup m]).map UDiag.ofBase

end SvelteStatic.Pkg06Props02
