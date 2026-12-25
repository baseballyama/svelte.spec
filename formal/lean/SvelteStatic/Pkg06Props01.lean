/-
  Annex D.5 (SvelteStatic), package 06-props-01: the placement of the runes of chapter 06
  (`$props()`, `$props.id()`, `$bindable()`, `$host()`, `$inspect.trace()`), decided over the
  ECMAScript syntax trees of a component or of a Svelte module.

  Until now the placement rules of a component (`Ctx.placementCode`) read the parent of a rune call,
  its innermost scope and the generator flag from the syntax oracle (`JsStatic.site`). Here they are
  computed from the trees: `occ` lists every node with its path (the ancestors, the parent first,
  each with the index of the child that contains the node), `chainOf` gives the scopes that a path
  crosses (sec-scope-tree; `Pkg06Props01Scope.lean` proves that they are the scopes of the scope
  analysis `walk`), and `placeCode` decides the rules of props.early.placement,
  props.id.early.placement, bindable.early.location, host.early.placement,
  inspect.trace.early.placement and inspect.trace.early.generator on the path. `checkPlaced` and
  `checkModulePlaced` are the unified checks with these answers in the place of those of the oracle;
  the command `check-placement` runs them.

  ECMAScript is an external standard: the trees (`Es`), the list of the generator functions and
  the other oracles stay parameters, never axioms.
  See spec/93-annex-d-formal/05-static.md (sec-annex-d-static-placement).
-/
import SvelteStatic.UnifiedFull
import SvelteStatic.UnifiedWF

namespace SvelteStatic.Pkg06Props01

open SvelteCore SvelteStatic.Es SvelteStatic.Unified

/-! ## Occurrences with their ancestors -/

/-- One step of the path of a node: an ancestor and the index, among its children in source order
    (`Unified.children`), of the child that is the node or contains it. -/
structure PathStep where
  parent : Es
  idx : Nat

/-- `At roots e path`: the node `e` occurs in the statements `roots`, and `path` lists its ancestors,
    the parent first. It reads only the children of each node. (sec-annex-d-static-es) -/
inductive At (roots : List Es) : Es → List PathStep → Prop
  | root {e : Es} : e ∈ roots → At roots e []
  | kid {p x : Es} {i : Nat} {path : List PathStep} :
      At roots p path → (Unified.children p)[i]? = some x → At roots x (⟨p, i⟩ :: path)

/-- Every node of a tree whose own path is `path`, with its path, in preorder. -/
def occ (path : List PathStep) (e : Es) : List (Es × List PathStep) :=
  (e, path) :: (Unified.children e).zipIdx.attach.flatMap
    (fun ⟨(x, i), _⟩ => occ (⟨e, i⟩ :: path) x)
termination_by sizeOf e
decreasing_by
  rename_i h
  exact sizeOf_lt_of_mem_children (List.fst_mem_of_mem_zipIdx h)

/-! ## The scopes that a path crosses (sec-scope-tree) -/

/-- The scopes that a node creates around its child of index `idx`, innermost first (sec-scope-tree
    items 4 and 6): the parameters and the body of a function (with the scope of the name of a
    function expression), a class, a class static block, a block, a `for` statement, a `catch`
    clause, the cases of a `switch` statement. No other node creates a scope: in particular not an
    `if`, `while`, `do` or labelled statement and not an `export` declaration
    (props.early.placement-unbraced); the scope of a reactive statement, which depends on where the
    statement is, is that of `chainOf`. -/
def scopesOf : PathStep → List ScopeId
  | ⟨.func k name params _ _ sp, i⟩ =>
    (if i < params.length then [⟨sp, .fnParams⟩] else [⟨sp, .fnBody⟩, ⟨sp, .fnParams⟩]) ++
      (if k == .expression && !name.isEmpty then [⟨sp, .fnName⟩] else [])
  | ⟨.cls decl name _ _ sp, _⟩ =>
    ⟨sp, .classBody⟩ :: (if !decl && !name.isEmpty then [⟨sp, .classScope⟩] else [])
  | ⟨.staticBlock _ sp, _⟩ => [⟨sp, .staticBlock⟩]
  | ⟨.block _ sp, _⟩ => [⟨sp, .block⟩]
  | ⟨.forStmt _ _ sp, _⟩ => [⟨sp, .forScope⟩]
  | ⟨.forInOf _ _ _ _ sp, _⟩ => [⟨sp, .forScope⟩]
  | ⟨.catchClause _ _ sp, _⟩ => [⟨sp, .catchScope⟩]
  | ⟨.switchStmt _ _ sp, i⟩ => if i = 0 then [] else [⟨sp, .switchScope⟩]
  | _ => []

/-- The scopes between a node and the scope in which its fragment occurs, innermost first
    (sec-scope-tree). For a statement of a script it is empty exactly when the innermost enclosing
    scope of the node is the scope of the script. A statement labelled `$` that no scope encloses
    is a reactive statement and creates a scope (`Es.Ctx.label`). -/
def chainOf : List PathStep → List ScopeId
  | [] => []
  | ⟨.labeled true _ sp, _⟩ :: rest =>
    if (chainOf rest).isEmpty then [⟨sp, .reactive⟩] else chainOf rest
  | st :: rest => scopesOf st ++ chainOf rest

/-- The scope chain of a child, given the chain `ch` of the node: the scopes of the node in front. -/
def chainStep : PathStep → List ScopeId → List ScopeId
  | ⟨.labeled true _ sp, _⟩, ch => if ch == [outerScope] then ⟨sp, .reactive⟩ :: ch else ch
  | st, ch => scopesOf st ++ ch

/-- The scope chain of a node with the path `q` in a node whose chain is `ch`. -/
def chainFrom (ch : List ScopeId) (q : List PathStep) : List ScopeId := q.foldr chainStep ch

theorem chainFrom_append (ch : List ScopeId) (a b : List PathStep) :
    chainFrom ch (a ++ b) = chainFrom (chainFrom ch b) a := by simp [chainFrom]

theorem chainOf_cons (st : PathStep) (rest : List PathStep) : chainOf (st :: rest) =
    match st with
    | ⟨.labeled true _ sp, _⟩ => if (chainOf rest).isEmpty then [⟨sp, .reactive⟩] else chainOf rest
    | st => scopesOf st ++ chainOf rest := by
  split
  · rw [chainOf]
  · rename_i h; rw [chainOf]; exact h

/-- From the scope of the statements, the chain is `chainOf` followed by that scope. -/
theorem chainFrom_outer (q : List PathStep) : chainFrom [outerScope] q = chainOf q ++ [outerScope] := by
  induction q with
  | nil => rfl
  | cons st rest ih =>
    rw [show chainFrom [outerScope] (st :: rest) = chainStep st (chainFrom [outerScope] rest) from rfl,
      ih]
    have hc := chainOf_cons st rest
    rw [hc]
    unfold chainStep
    split
    · have : (chainOf rest ++ [outerScope] == [outerScope]) = (chainOf rest).isEmpty := by
        cases hc : chainOf rest with
        | nil => decide
        | cons a l => simp
      rw [this]
      dsimp only
      split
      · rename_i he; rw [List.isEmpty_iff.mp he]; rfl
      · rfl
    · rename_i hn
      split
      · exact absurd rfl (hn _ _ _)
      · rw [List.append_assoc]

/-! ## The calls of the runes of chapter 06 -/

/-- The rune that a callee names (sec-getrunename), with its base name and the span of the
    identifier: `$props`, `$props.id`, `$bindable`, `$host`, `$inspect.trace`. -/
def calleeOf : Es → Option (Rune × String × Span)
  | .ident n s =>
    if n = "$props" then some (.props, n, s)
    else if n = "$bindable" then some (.bindable, n, s)
    else if n = "$host" then some (.host, n, s)
    else none
  | .member (.ident n s) [] (.name p) _ =>
    if n = "$props" ∧ p = "id" then some (.propsId, n, s)
    else if n = "$inspect" ∧ p = "trace" then some (.inspectTrace, n, s)
    else none
  | _ => none

/-- What the placement rules read besides the trees: whether the component is compiled as a custom
    element (host.early.placement), the spans of the generator functions (ECMA-262 syntax, an answer
    of the oracle), and whether the identifier with a name and a span is a rune reference
    (sec-rune-references). -/
structure PEnv where
  ce : Bool
  gens : List Span
  rune : String → Span → Bool

/-- props.early.placement and the scope part of props.id.early.placement: the parent of the call is a
    declarator of which it is the initializer (a child after the target), in the instance script, and
    no scope lies between the declarator and the script. -/
def propsOk (p : Es.Place) : List PathStep → Bool
  | ⟨.declarator _ _ _, _ + 1⟩ :: rest => p == .instanceScript && (chainOf rest).isEmpty
  | _ => false

/-- The target of the declarator that is the parent is a BindingIdentifier
    (props.id.early.placement). -/
def targetIsIdent : List PathStep → Bool
  | ⟨.declarator (.ident _ _) _ _, _⟩ :: _ => true
  | _ => false

/-- bindable.early.location: the parent is an `AssignmentPattern` of which the call is the default
    value, that pattern is the value of a property of an object pattern, and that object pattern is
    the target of a declarator whose initializer is a `$props()` rune call. -/
def bindableOk (env : PEnv) : List PathStep → Bool
  | ⟨.defaultVal _ _ _, 1⟩ :: ⟨.property ke _ _, j⟩ :: ⟨.objectPat _ _, _⟩ ::
      ⟨.declarator _ [.call (.ident n s) _ _ _] _, 0⟩ :: _ =>
    decide (j = ke.length) && decide (n = "$props") && env.rune n s
  | _ => false

/-- inspect.trace.early.placement: the parent is an expression statement that is the first statement
    of the block body of a function; the result is the span of that function. -/
def traceFn : List PathStep → Option Span
  | ⟨.node t _ _, _⟩ :: ⟨.func _ _ params _ false fsp, j⟩ :: _ =>
    if t = "ExpressionStatement" ∧ j = params.length then some fsp else none
  | _ => none

/-- The placement rules of the runes of chapter 06 for a call with the path `path` in a fragment at
    `p`: props.early.placement, props.id.early.placement, bindable.early.location,
    host.early.placement, inspect.trace.early.placement, inspect.trace.early.generator. -/
def placeCode (env : PEnv) (p : Es.Place) (r : Rune) (path : List PathStep) : Option Code :=
  match r with
  | .props => if propsOk p path then none else some .props_invalid_placement
  | .propsId =>
    if propsOk p path && targetIsIdent path then none else some .props_id_invalid_placement
  | .bindable => if bindableOk env path then none else some .bindable_invalid_location
  | .host =>
    if p == .template || p == .instanceScript || p == .reactiveStatement then
      if env.ce then none else some .host_invalid_placement
    else some .host_invalid_placement
  | .inspectTrace =>
    match traceFn path with
    | some fsp => if env.gens.contains fsp then some .inspect_trace_generator else none
    | none => some .inspect_trace_invalid_placement
  | _ => none

/-- The diagnostic of the placement rules for one node with its path. A call with a spread argument
    is reported with `rune_invalid_spread` (props.early.spread-precedence) and a `$host` call with an
    argument with `rune_invalid_arguments` (host.early.arguments) before the placement is
    considered. -/
def placeOf (env : PEnv) (p : Es.Place) : Es × List PathStep → Option Diagnostic
  | (.call f args _ _, path) =>
    match calleeOf f with
    | some (r, n, s) =>
      if env.rune n s && !args.any isSpreadArg && !(r == .host && !args.isEmpty) then
        (placeCode env p r path).map (fun c => diag c s)
      else none
    | none => none
  | _ => none

/-- The placement diagnostics of the groups of a component or of a Svelte module. -/
def placeDiags (env : PEnv) (gs : List PlacedGroup) : List Diagnostic :=
  gs.flatMap (fun g => (g.roots.flatMap (occ [])).filterMap (placeOf env g.place))

/-! ## The checks -/

/-- The codes that the placement rules decide. -/
def isPlacementCode : Code → Bool
  | .props_invalid_placement | .props_id_invalid_placement | .bindable_invalid_location
  | .host_invalid_placement | .inspect_trace_invalid_placement | .inspect_trace_generator => true
  | _ => false

/-- `isPlacementCode` for the codes of the unified check. -/
def isPlacementU : UCode → Bool
  | .base c => isPlacementCode c
  | .new .inspect_trace_generator => true
  | _ => false

/-- The context of the extended rules (sec-resolvecomponentoptions). -/
def xctx (u : UInput) (c : Component) : XCtx := ⟨u.ctx c, u.codes, u.compileOptions⟩

/-- Whether the value of an attribute is the expression `null` (options.ce.null). -/
def isNullValue (syn : JsSyntax) (a : Attribute) : Bool :=
  match a.value.chunkList.head? with
  | some (.expression e _) => decide (syn.bareShape e = .literal .null)
  | _ => false

/-- isCustomElement of the effective options (sec-resolvecomponentoptions step 7;
    host.early.placement): the `customElement` compile option is, or returns, `true`, or the
    `svelte:options` element has a `customElement` attribute whose value is not `null`
    (ce.compile.null). -/
def isCE (y : XCtx) : Bool :=
  (match y.co.get "customElement" with
    | .bool true | .function (.bool true) => true
    | _ => false) || (y.optionsAttr "customElement").any (fun a => !isNullValue y.x.syn a)

/-- The environment of a component: isCustomElement of its effective options
    (sec-resolvecomponentoptions), the generator functions, and its rune references
    (sec-rune-references: `Ctx.runeRefs` on the oracle of the scope analysis). -/
def compEnv (u : UInput) (c : Component) : PEnv where
  ce := isCE (xctx u c)
  gens := u.side.generators
  rune n s := (u.ctx c).runeRefs.any (fun r => r.name == n && r.ref.span == s)

/-- The environment of a Svelte module: it is never compiled as a custom element, and a reference
    is a rune reference when it resolves to no declaration of the module (sec-rune-references,
    source.module.runes). -/
def moduleEnv (roots : List Es) (side : SideTable) : PEnv where
  ce := false
  gens := side.generators
  rune n s := (refs (analyze roots)).any
    (fun r => r.name == n && r.sp == s && (r.resolved (decls (analyze roots))).isNone)

/-- **The unified check of a component, with the placement of the runes of chapter 06 decided over
    the syntax trees** (props.early.placement, props.id.early.placement, bindable.early.location,
    host.early.placement, inspect.trace.early.placement, inspect.trace.early.generator): the
    diagnostics of `checkUnifiedFull` without the codes of these rules, and `placeDiags`. -/
def checkPlaced (u : UInput) (c : Component) : List UDiag :=
  (checkUnifiedFull u c).filter (fun d => !isPlacementU d.code) ++
    (placeDiags (compEnv u c) u.groups).map UDiag.ofBase

/-- The one group of a Svelte module. -/
def moduleGroup (m : ModuleInput) : PlacedGroup := ⟨m.roots, m.span, .svelteModule⟩

/-- **The unified check of a Svelte module, with the placement of the runes of chapter 06 decided
    over its syntax tree** (as `checkPlaced`); an error of the compile options is the only
    diagnostic (sec-compile-options-errors). -/
def checkModulePlaced (m : ModuleInput) (side : SideTable) (co : OptValue) (filtered : List String) :
    List UDiag :=
  (checkModuleFull m side co filtered).filter (fun d => !isPlacementU d.code) ++
    match validateModule co with
    | .error _ => []
    | .ok _ => (placeDiags (moduleEnv m.roots side) [moduleGroup m]).map UDiag.ofBase

end SvelteStatic.Pkg06Props01
