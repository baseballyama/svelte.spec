/-
  Annex D.5 (SvelteStatic): the placement and arguments of runes in Svelte modules
  (sec-svelte-modules, sec-runes-early-errors, sec-isvalidstateruneplacement, sec-state-placement,
  derived.placement.invalid, effect.placement, props.early.placement, props.id.early.placement,
  bindable.early.location, host.early.placement, inspect.trace.early.placement), decided over the
  ECMAScript syntax tree of the module (`SvelteStatic/EsScope.lean`).

  ECMAScript is an external standard and stays an oracle: the syntax tree of the module (`Es`) is
  a parameter of every definition and theorem, never an axiom. What the component model of
  `SvelteStatic/Checks.lean` reads from the oracle `JsStatic.site` (the member accesses and calls
  that start at a reference, and the parent of the outermost expression so reached) is computed
  here from the tree by `sw`, a walk that follows the scope analysis `walk` of `EsScope.lean`
  (the same scopes, so that a reference resolves in the same scope chain) and records, for every
  identifier in an expression or assignment position, its `SiteRef`. The rules of
  sec-runes-early-errors are then applied to every rune reference of the module (a Svelte module
  is always in runes mode, source.module.runes), with the placement rules of a Svelte module:
  `$props()`, `$props.id()` and `$host()` are never valid there.
  See spec/93-annex-d-formal/05-static.md (sec-annex-d-static-es).
-/
import SvelteStatic.EsCodes

namespace SvelteStatic

open SvelteCore

namespace Es

/-- The parent of the outermost expression reached from a reference by member accesses and calls
    (sec-getrunename, sec-isvalidstateruneplacement), as the rules of the runes read it:
* `other`: any parent that no rule names;
* `argument`: an argument of a call (state.rune.missing-parentheses-argument);
* `chain`: a `ChainExpression` (an optional call, sec-getrunename, state.placement.optional-call);
* `exprStmt first ctor`: the expression of an `ExpressionStatement`; `first` whether that
  statement is the first statement of the block body of a function (inspect.trace.early.placement),
  `ctor` whether it is a statement of the body of a class constructor
  (IsValidStateRunePlacement step 4.e);
* `declInit kind target top`: the initializer of a `VariableDeclarator` of a declaration of kind
  `kind` whose binding target is `target`; `top` whether the declaration is a statement of the
  module (IsValidStateRunePlacement step 2, props.early.placement);
* `classField static computed`: the value of a class field (step 3);
* `assignment op thisMember validKey ctor`: the right operand of an assignment with operator `op`;
  `thisMember` whether the left operand is a member of `this`, `validKey` whether its property is
  a non-computed identifier, a private name or a computed `Literal` (step 4.c, 4.d); `ctor`
  whether the assignment is the expression of an `ExpressionStatement` of a constructor body
  (step 4.e);
* `bindableDefault init`: the default value of an `AssignmentPattern`; `init` is `some i` when
  that pattern is the value of a property of the object pattern that is the target of a
  `VariableDeclarator` with the initializer `i` (bindable.early.location).

The last five constructors are not parents of expressions: they mark where `sw` is in the tree
for the node that receives them, so that `sw` is a structural recursion without nested patterns:
`stmt first ctor` for a statement of a function body (`first` for the first one) or of a class
static block, `ctorFn` for the function of a class constructor, `declTarget init` for the binding
target of a declarator with initializer `init`, `propOf init` for a property of the object pattern
of that target, and `defaultOf init` for the value of such a property. -/
inductive SParent where
  | other
  | argument
  | chain
  | exprStmt (first : Bool) (ctor : Bool)
  | declInit (kind : VarKind) (target : DeclTarget) (top : Bool)
  | classField (isStatic : Bool) (computed : Bool)
  | assignment (op : String) (thisMember : Bool) (validKey : Bool) (ctor : Bool)
  | bindableDefault (init : Option Es)
  | stmt (first : Bool) (ctor : Bool)
  | ctorFn
  | declTarget (init : List Es)
  | propOf (init : List Es)
  | defaultOf (init : List Es)
deriving Repr, Inhabited

/-- How `sw` reads a node: as an expression or statement, as a binding pattern (whose
    identifiers are declarations, not references), or as an assignment target (sec-assignments,
    as `Mode` of `walk`). -/
inductive SMode where
  | expr
  | decl
  | assign
deriving Repr, BEq, DecidableEq, Inhabited

/-- An identifier reference with its site (the syntactic context that `JsStatic.site` gives in the
    component model, sec-getrunename): its name, span and context (the scope chain of `walk`),
    the steps outward from it, and the parent of the outermost expression so reached. -/
structure SiteRef where
  name : String
  sp : Span
  ctx : Ctx
  steps : List RefStep
  parent : SParent
deriving Inhabited

/-- The step of a member access with key `k` (sec-getrunename step 3: a non-computed
    `MemberExpression` with an `Identifier` or `PrivateIdentifier` property, or a computed one). -/
def memberStep : Key → RefStep
  | .name n => .member n
  | .privateName n => .member n
  | _ => .computed

/-- Whether an argument is a `SpreadElement` (state.rune.spread). -/
def isSpreadArg : Es → Bool
  | .rest .. => true
  | _ => false

/-- The binding target of a `VariableDeclarator` (props.id.early.placement). -/
def targetOf : Es → DeclTarget
  | .objectPat .. => .objectPattern
  | .arrayPat .. => .arrayPattern
  | _ => .identifier

/-- Whether an assignment target is a member expression whose object is `this`
    (IsValidStateRunePlacement step 4.c). -/
def isThisMember : Es → Bool
  | .member (.leaf "ThisExpression" _) _ _ _ => true
  | _ => false

/-- Whether the property of a member expression is a non-computed identifier, a private name, or
    a computed `Literal` (IsValidStateRunePlacement step 4.d): a member key `literal` comes only
    from a computed string, numeric or BigInt literal, and a computed literal of another kind
    (`this[true]`, `this[null]`, `this[/a/]`) has the key `computed` and the literal as its
    property expression. -/
def validMemberKey : Es → Bool
  | .member _ _ (.name _) _ | .member _ _ (.privateName _) _ | .member _ _ (.literal _) _ => true
  | .member _ [.lit _ _] .computed _ | .member _ [.leaf "Literal" _] .computed _ => true
  | _ => false

/-- Whether the parent of an assignment is an expression statement of a constructor body
    (IsValidStateRunePlacement step 4.e). -/
def SParent.ctorStmt : SParent → Bool
  | .exprStmt _ ctor => ctor
  | _ => false

/-- The parent that a node of ESTree type `t` gives its children (`ExpressionStatement`,
    `ChainExpression`, or another node). (sec-isvalidstateruneplacement, sec-getrunename) -/
def nodeParent (t : String) : SParent :=
  if t == "ExpressionStatement" then .exprStmt false false
  else if t == "ChainExpression" then .chain else .other

/-- The mode of the elements of a pattern: an object or array pattern in an expression is an
    assignment pattern (sec-assignments). -/
def SMode.pat : SMode → SMode
  | .expr => .assign
  | m => m

/-- The parent of a node itself, for the rules that read it, when `sw` reads the node with the
    steps `st` and the parent `par` of the outermost expression: `par` when the node is that
    outermost expression (`st` is empty); otherwise the node is the object of a member access or
    the callee of a call, a parent that no rule of sec-isvalidstateruneplacement,
    inspect.trace.early.placement or IsValidStateRunePlacement step 4.e names (`other`). Only the
    parents of identifiers are those of the outermost expression (sec-getrunename). -/
def SParent.here (st : List RefStep) (par : SParent) : SParent :=
  if st.isEmpty then par else .other

/-- The parent that a node of ESTree type `t` gives its children when it receives the parent
    `par`: an `ExpressionStatement` that is a statement of a function body gives
    `exprStmt first ctor` (inspect.trace.early.placement, IsValidStateRunePlacement step 4.e). -/
def stmtNodeParent (par : SParent) (t : String) : SParent :=
  match par with
  | .stmt first ctor => if t == "ExpressionStatement" then .exprStmt first ctor else nodeParent t
  | _ => nodeParent t

/-- Whether `sw` is at the function of a class constructor (IsValidStateRunePlacement step 4.e). -/
def SParent.isCtorFn : SParent → Bool
  | .ctorFn => true
  | _ => false

/-- The parent of the properties of an object pattern: those of the binding target of a
    declarator with initializer `init` are `propOf init` (bindable.early.location). -/
def SParent.propsOf (par : SParent) (m : SMode) : SParent :=
  match m, par with
  | .decl, .declTarget i => .propOf i
  | _, _ => .other

/-- The parent of the value of a property: `defaultOf init` for a property of the object pattern
    of a declarator with initializer `init` (bindable.early.location). -/
def SParent.valueOf (par : SParent) (m : SMode) : SParent :=
  match m, par with
  | .decl, .propOf i => .defaultOf i
  | _, _ => .other

/-- The initializer of the declarator whose object pattern has a property whose value is a
    default value, if the default value is such a value (bindable.early.location). -/
def SParent.defaultInit (par : SParent) (m : SMode) : Option Es :=
  match m, par with
  | .decl, .defaultOf i => i.head?
  | _, _ => none

mutual

/-- The sites of the identifier references of a node read in mode `m`, with the steps `st` from
    the node outward and the parent `par` of the outermost expression (sec-getrunename,
    sec-isvalidstateruneplacement), in context `c`. The contexts are those of `walk`
    (sec-scope-tree item 4, item 6): the same scopes are pushed for the same nodes. -/
def sw (m : SMode) (st : List RefStep) (par : SParent) (c : Ctx) : Es → List SiteRef
  | .ident n sp =>
    match m with
    | .decl => []
    | _ => [⟨n, sp, c, st, par⟩]
  | .leaf _ _ => []
  | .lit _ _ => []
  | .node t ks _ =>
    match m with
    | .decl => []
    | _ => swList .expr (stmtNodeParent (par.here st) t) c ks
  | .call callee args opt _ =>
    match m with
    | .decl => []
    | _ =>
      sw .expr (.callee (args.map isSpreadArg) opt false :: st) par c callee ++
        swList .expr .argument (if isTrackedRuneCallee callee then Es.Ctx.tracked c callee else c) args
  | .new callee args _ =>
    match m with
    | .decl => []
    | _ => sw .expr [] .other c callee ++ swList .expr .other c args
  | .member o p k _ =>
    match m with
    | .decl => []
    | _ => sw .expr (memberStep k :: st) par c o ++ swList .expr .other c p
  | .assign op t v _ =>
    match m with
    | .decl => []
    | _ => sw .assign [] .other c t ++
        sw .expr [] (.assignment op (isThisMember t) (validMemberKey t) (par.here st).ctorStmt) c v
  | .update t _ =>
    match m with
    | .decl => []
    | _ => sw .assign [] .other c t
  | .await a _ =>
    match m with
    | .decl => []
    | _ => sw .expr [] .other c a
  | .func k name params body eb sp =>
    match m with
    | .decl => []
    | _ =>
      let c1 := if k == .expression && !name.isEmpty then c.push ⟨sp, .fnName⟩ else c
      let cp := (c1.enterFn sp (k == .arrow)).push ⟨sp, .fnParams⟩
      let cb := cp.enter ⟨sp, .fnBody⟩ (k == .arrow) eb
      swList .decl .other cp params ++
        (if eb then swList .expr .other cb body else swStmts (par.here st).isCtorFn true cb body)
  | .cls decl name sup members sp =>
    match m with
    | .decl => []
    | _ =>
      let c1 := if !decl && !name.isEmpty then c.push ⟨sp, .classScope⟩ else c
      let cb := c1.push ⟨sp, .classBody⟩
      swList .expr .other cb sup ++ swList .expr .other cb members
  | .field s _ ke v _ =>
    match m with
    | .decl => []
    | _ => swList .expr .other c ke ++ swList .expr (.classField s !ke.isEmpty) c v
  | .method kind _ _ ke f _ =>
    match m with
    | .decl => []
    | _ =>
      swList .expr .other c ke ++
        sw .expr [] (if kind == .constructor then .ctorFn else .other) c f
  | .staticBlock body sp =>
    match m with
    | .decl => []
    | _ => swStmts false false (c.enter ⟨sp, .staticBlock⟩ false) body
  | .objectPat ps _ => swList m.pat (par.propsOf m) c ps
  | .arrayPat es _ => swList m.pat .other c es
  | .property ke v _ => swList .expr .other c ke ++ sw m [] (par.valueOf m) c v
  | .defaultVal t v _ => sw m [] .other c t ++ sw .expr [] (.bindableDefault (par.defaultInit m)) c v
  | .rest a _ => sw m [] .other c a
  | .varDecl k ds _ =>
    match m with
    | .decl => []
    | _ => swDecls k false c ds
  | .declarator t i _ =>
    match m with
    | .decl => []
    | _ => sw .decl [] (.declTarget i) c t ++ swList .expr (.declInit .let_ (targetOf t) false) c i
  | .block body sp =>
    match m with
    | .decl => []
    | _ => swList .expr .other (c.push ⟨sp, .block⟩) body
  | .forStmt head body sp =>
    match m with
    | .decl => []
    | _ =>
      let s := c.push ⟨sp, .forScope⟩
      swList .expr .other s head ++ sw .expr [] .other s body
  | .forInOf _ l r body sp =>
    match m with
    | .decl => []
    | _ =>
      let s := c.push ⟨sp, .forScope⟩
      sw .assign [] .other s l ++ sw .expr [] .other s r ++ sw .expr [] .other s body
  | .catchClause ps body sp =>
    match m with
    | .decl => []
    | _ =>
      let s := c.push ⟨sp, .catchScope⟩
      swList .decl .other s ps ++ swList .expr .other s body
  | .switchStmt d cs sp =>
    match m with
    | .decl => []
    | _ => sw .expr [] .other c d ++ swList .expr .other (c.push ⟨sp, .switchScope⟩) cs
  | .labeled dollar body sp =>
    match m with
    | .decl => []
    | _ => sw .expr [] .other (c.label dollar sp) body
  | .importDecl .. => []
  | .exportNamed .. => []

/-- `sw` of each node of a list, with no steps and the parent `par` (sec-getrunename). -/
def swList (m : SMode) (par : SParent) (c : Ctx) : List Es → List SiteRef
  | [] => []
  | e :: es => sw m [] par c e ++ swList m par c es

/-- The statements of a function body (`first` for the first one) or of a class static block;
    `ctor` for the body of a class constructor (inspect.trace.early.placement,
    IsValidStateRunePlacement step 4.e). -/
def swStmts (ctor : Bool) (first : Bool) (c : Ctx) : List Es → List SiteRef
  | [] => []
  | e :: es => sw .expr [] (.stmt first ctor) c e ++ swStmts ctor false c es

/-- The declarators of a declaration of kind `k`; `top` for a statement of the module
    (sec-isvalidstateruneplacement step 2, bindable.early.location). -/
def swDecls (k : VarKind) (top : Bool) (c : Ctx) : List Es → List SiteRef
  | [] => []
  | .declarator t i _ :: ds =>
    sw .decl [] (.declTarget i) c t ++ swList .expr (.declInit k (targetOf t) top) c i ++
      swDecls k top c ds
  | e :: ds => sw .expr [] .other c e ++ swDecls k top c ds

end

/-- The sites of the references of a module: its statements, each walked in the scope of the
    module; a variable declaration that is a statement of the module has `top` declarators
    (sec-svelte-modules, sec-getrunename). -/
def siteRefs : List Es → List SiteRef
  | [] => []
  | e :: es =>
    (match e with
     | .varDecl k ds _ => swDecls k true Ctx.root ds
     | _ => sw .expr [] .other Ctx.root e) ++ siteRefs es

/-! ## The rules of the runes in a Svelte module -/

/-- Whether a node is a `$props()` rune call (GetRuneName, sec-getrunename; a `$`-prefixed name
    cannot be declared in a Svelte module, scope.dollar.runes-declarations). -/
def isPropsCallEs : Option Es → Bool
  | some (.call (.ident "$props" _) _ _ _) => true
  | _ => false

/-- IsValidStateRunePlacement(call) (sec-isvalidstateruneplacement) for the parent of a rune call
    in a Svelte module: step 2 (the initializer of a declarator; a Svelte module has no `{@const}`
    tags), step 3 (a class field that is neither static nor computed), step 4 (an assignment with
    `=` to a member of `this` with a valid key, in an expression statement of a constructor),
    step 5 (anything else). -/
def modValidState : SParent → Bool
  | .declInit .. => true
  | .classField s comp => !s && !comp
  | .assignment op tm vk ctor => op == "=" && tm && vk && ctor
  | _ => false

/-- The placement rules of a rune call with parent `p` in a Svelte module:
    state.placement.invalid, derived.placement.invalid (`state_invalid_placement`),
    effect.placement, props.early.placement and props.id.early.placement (`$props()` and
    `$props.id()` only in the instance script of a component, so never in a module),
    bindable.early.location, host.early.placement (never in a module), and
    inspect.trace.early.placement (the generator case of inspect.trace.early.generator is not
    decided: the syntax tree does not say whether a function is a generator). -/
def modPlacement (r : Rune) (p : SParent) : Option Code :=
  match r with
  | .state | .stateRaw | .derived | .derivedBy =>
    if modValidState p then none else some .state_invalid_placement
  | .effect | .effectPre =>
    match p with
    | .exprStmt .. => none
    | _ => some .effect_invalid_placement
  | .props => some .props_invalid_placement
  | .propsId => some .props_id_invalid_placement
  | .bindable =>
    match p with
    | .bindableDefault i => if isPropsCallEs i then none else some .bindable_invalid_location
    | _ => some .bindable_invalid_location
  | .host => some .host_invalid_placement
  | .inspectTrace =>
    match p with
    | .exprStmt true _ => none
    | _ => some .inspect_trace_invalid_placement
  | _ => none

/-- The codes of the early errors of one call of the rune named `name`, with the steps `rest`
    that follow the call and the parent `par` (sec-runes-early-errors, as `Ctx.callDiags` for
    components): the spread check (state.rune.spread), no arguments (state.rune.no-arguments), the
    number of arguments (the table), the placement; the spread check precedes the others for the
    runes of chapter 06 (props.early.spread-precedence) and the argument check precedes the
    placement of `$host` (host.early.arguments). -/
def modCallCodes (par : SParent) (name : String) (spread : List Bool) (rest : List RefStep) :
    List Code :=
  let inner := match Rune.ofName? name, rest with
    | some .inspect, .member "with" :: .callee _ _ _ :: _ =>
      if Ctx.argsAllowed .inspect spread.length then [] else [Code.rune_invalid_arguments_length]
    | _, _ => []
  let (rune?, spread, rest) := match Rune.ofName? name, rest with
    | some .inspect, .member "with" :: .callee sp2 _ _ :: rest' => (some Rune.inspectWith, sp2, rest')
    | ru, _ => (ru, spread, rest)
  match rune? with
  | none => []
  | some rune =>
    let parent := if rest.isEmpty then par else .other
    let spreadE := if rune != .inspect && spread.any id then [Code.rune_invalid_spread] else []
    let argsE := if Ctx.noArguments rune && !spread.isEmpty then [Code.rune_invalid_arguments] else []
    let lenE := if !Ctx.argsAllowed rune spread.length then [Code.rune_invalid_arguments_length] else []
    let placeE := (modPlacement rune parent).toList
    inner ++
      (if Ctx.spreadPrecedes rune && !spreadE.isEmpty then spreadE
       else if rune == .host && !argsE.isEmpty then spreadE ++ argsE ++ lenE
       else spreadE ++ argsE ++ lenE ++ placeE)

/-- The codes of the keypath rules of sec-runes-early-errors for a name and the steps outward
    from the rune reference: rune_invalid_computed_property (state.rune.computed-property),
    rune_renamed (state.rune.renamed-state-frozen, state.rune.renamed-effect-active), rune_removed
    (state.rune.removed-state-is), rune_invalid_name (state.rune.invalid-name),
    rune_missing_parentheses (state.rune.missing-parentheses,
    state.rune.missing-parentheses-argument), then the rules of the call. -/
def modKeypathCodes (par : SParent) : String → List RefStep → List Code
  | _, .computed :: _ => [.rune_invalid_computed_property]
  | name, .member p :: rest =>
    let n' := name ++ "." ++ p
    if (Rune.ofName? n').isSome then modKeypathCodes par n' rest
    else if n' == "$state.frozen" || n' == "$effect.active" then [.rune_renamed]
    else if n' == "$state.is" then [.rune_removed]
    else [.rune_invalid_name]
  | name, .callee spread _ _ :: rest => modCallCodes par name spread rest
  | _, [] => [.rune_missing_parentheses]

/-- The keypath rules as diagnostics at the reference with span `sp` (sec-runes-early-errors). -/
def modKeypath (sp : Span) (par : SParent) (name : String) (st : List RefStep) : List Diagnostic :=
  (modKeypathCodes par name st).map (fun c => diag c sp)

/-- The early errors of one rune reference of a Svelte module (sec-runes-early-errors). -/
def modRuneDiags (r : SiteRef) : List Diagnostic := modKeypath r.sp r.parent r.name r.steps

/-- Whether a reference of the module is a rune reference (sec-rune-references): its name is a
    base rune name and it does not resolve to a binding of the module; a Svelte module is always
    in runes mode (source.module.runes). -/
def isModRuneRef (ds : List Decl) (r : SiteRef) : Bool :=
  Rune.baseNames.contains r.name && (resolveIn ds r.ctx.chain r.name).isNone

/-- **The early errors of the runes of a Svelte module** (sec-svelte-modules,
    sec-runes-early-errors and the placement rules of the runes): the rules of every rune
    reference of the module, in source order. -/
def moduleRuneDiags (roots : List Es) : List Diagnostic :=
  let ds := decls (analyze roots)
  (siteRefs roots).flatMap (fun r => if isModRuneRef ds r then modRuneDiags r else [])

end Es

end SvelteStatic
