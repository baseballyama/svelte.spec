/-
  Annex D.3 (SvelteStatic): the early errors and warnings that the model decides, and `check`.
  Each check is a function that lists the diagnostics of one group of rules; the doc comment of
  each cites the requirements it models, and its condition transcribes theirs over the analysis
  (SvelteStatic/Analysis.lean). Only some of them have an end-to-end theorem
  (SvelteStatic/Theorems.lean); the others are sampled by the differential test. The
  simplifications are listed in spec/93-annex-d-formal/05-static.md.
-/
import SvelteStatic.Analysis

namespace SvelteStatic

open SvelteCore

/-- Everything the checks read, computed once: the oracles, the options, the component, its mode
    (sec-mode-determination), its JavaScript fragments, its references
    (sec-identifier-resolution) and the fragments of its template (sec-fragments). -/
structure Ctx where
  syn : JsSyntax
  st : JsStatic
  opts : CheckOptions
  c : Component
  mode : Mode
  frags : List FragOcc
  refs : List RefOcc
  visits : List FragVisit

/-- The context of a component (sec-mode-determination for `mode`). -/
def mkCtx (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component) : Ctx :=
  { syn, st, opts := o, c, mode := determineMode syn st o c, frags := fragOccs st c,
    refs := refOccs syn st c, visits := fragVisits st c }

/-- A diagnostic with the code `code` for the node at `sp` (sec-diagnostic-codes). -/
def diag (code : Code) (sp : Span) : Diagnostic := ⟨code, sp⟩

/-- Whether two bindings are the same declaration (sec-scopes). -/
def sameBinding (a b : Binding) : Bool := a.name == b.name && a.span == b.span

namespace Ctx

variable (x : Ctx)

/-- Whether the component is in runes mode (sec-mode-determination). -/
def runes : Bool := x.mode == .runes

/-- The top-level statements of the instance script (sec-script-content). -/
def instItems : List TopLevelItem := itemsOf (instanceScript x.c)
/-- The top-level statements of the module script (sec-script-content). -/
def modItems : List TopLevelItem := itemsOf (moduleScript x.c)

/-! ## Scopes (sec-scopes-early-errors) -/

/-- The bindings of a frame that repeat the name of an earlier binding of the same frame, unless
    one of the two is a `var` (scope.duplicate). -/
def frameDuplicates (fr : Frame) : List Binding :=
  let rec go : List Binding → List Binding → List Binding
    | _, [] => []
    | seen, b :: bs =>
      (if seen.any (fun a => a.name == b.name && a.form != .var_ && b.form != .var_) then [b]
       else []) ++ go (seen ++ [b]) bs
  go [] fr.bindings

/-- scope.duplicate (every scope of the template, and an import of the instance script whose name
    is declared at the top level of the module script), scope.top-level-namespace (a snippet or
    declaration tag of the root fragment whose name the instance script declares at its top
    level), and scope.module-import-conflict (`declaration_duplicate_module_import`). The
    duplicates inside one script are ECMA-262 early errors (`js_parse_error`). -/
def checkDuplicates : List Diagnostic :=
  let tmpl := x.visits.flatMap (fun v => (v.env.head?.elim [] frameDuplicates).map
    (fun b => diag .declaration_duplicate b.span))
  let modDecls := x.modItems.flatMap (itemBindings .module)
  let instImports := (x.instItems.flatMap (itemBindings .module)).filter (·.isImport)
  let importDup := instImports.filterMap (fun b =>
    if modDecls.any (·.name == b.name) then some (diag .declaration_duplicate b.span) else none)
  let inst := (instanceFrame x.c).bindings
  let rootDecls := (fragDecls x.st .template x.c.fragment).filter
    (fun b => b.form == .snippet || b.form == .declLet || b.form == .declConst)
  let ns := rootDecls.filterMap (fun b =>
    if inst.any (·.name == b.name) then some (diag .declaration_duplicate b.span) else none)
  let modImports := modDecls.filter (·.isImport)
  let modImport := x.instItems.flatMap (fun
    | .variableDecl k ds _ _ => (itemBindings .instance (.variableDecl k ds false ⟨.statement, ⟨0, 0⟩, ""⟩)).filterMap
        (fun b => if modImports.any (·.name == b.name) then
          some (diag .declaration_duplicate_module_import b.span) else none)
    | _ => [])
  tmpl ++ importDup ++ ns ++ modImport

/-- CheckDeclaredName (sec-checkdeclaredname): the code for a declared name, if any. -/
def checkDeclaredName (form : DeclForm) (name : String) : Option Code :=
  if form == .parameter || form == .typeImport then none
  else if name == "$" then some .dollar_binding_invalid
  else if name.startsWith "$" then some .dollar_prefix_invalid
  else none

/-- scope.dollar.depth, scope.dollar.runes-declarations: CheckDeclaredName is applied to every
    binding of a script whose declaring scope has FunctionDepth at most 1 (sec-functiondepth: the
    module scope 0, the instance scope 1, plus the function bodies of the fragment), and in runes
    mode to every binding declared by a variable declarator, a function or a class declaration at
    any depth, in the scripts and in the template. Template bindings of
    sec-template-declarations other than declaration tags are not checked (scope.dollar.unchecked);
    the names of class expressions are not modelled (sec-annex-d-static-simplifications). -/
def checkDollarNames : List Diagnostic :=
  x.frags.flatMap (fun f =>
    if f.role == .pattern then [] else
    (x.syn.declarations f.js).filterMap (fun b =>
      let base := match f.place with | .moduleScript => 0 | .instanceScript => 1 | .template => 2
      let declForm := b.form == .var_ || b.form == .let_ || b.form == .const_ ||
        b.form == .function_ || b.form == .class_
      let applies := b.form != .className &&
        ((base + b.depth ≤ 1) || (x.runes && declForm))
      if applies then (checkDeclaredName b.form b.name).map (fun c => diag c b.span) else none))

/-- scope.dollar.global-reference: an unresolved reference named `$` or starting with `$$`, other
    than `$$props`, `$$restProps` and `$$slots`. -/
def checkGlobalRefs : List Diagnostic :=
  x.refs.filterMap (fun r =>
    if r.binding.isNone &&
      (r.name == "$" || (r.name.startsWith "$$" && r.name != "$$props" &&
        r.name != "$$restProps" && r.name != "$$slots"))
    then some (diag .global_reference_invalid r.ref.span) else none)

/-- scope.arguments: a reference `arguments` that is not inside a function declaration or a
    function expression (arrow functions do not count). -/
def checkArguments : List Diagnostic :=
  x.refs.filterMap (fun r =>
    if r.name == "arguments" && r.binding.isNone && !r.ref.inNonArrowFunction then
      some (diag .invalid_arguments_usage r.ref.span) else none)

/-! ## Store subscriptions (sec-classifydollarreferences) -/

/-- Whether the parent node of the reference is a call expression, as callee or as argument
    (ClassifyDollarReferences step g.ii, store.sub.rune-conflict). A `new` expression is not a
    call expression. -/
def parentIsCall (r : RefOcc) : Bool :=
  let s := x.st.site r.ref.span
  match s.steps with
  | .callee .. :: _ => true
  | [] => s.parent == .argument
  | _ => false

/-- Whether the reference is the callee of a call expression (ClassifyDollarReferences step h). -/
def isCallee (r : RefOcc) : Bool :=
  match (x.st.site r.ref.span).steps with
  | .callee .. :: _ => true
  | _ => false

/-- ClassifyDollarReferences steps e-h (sec-classifydollarreferences) for the store subscriptions
    named `n`: store_invalid_scoped_subscription (step e, store.sub.scoped),
    global_reference_invalid (steps f and g.i, store.sub.global), store_rune_conflict (step g.ii,
    store.sub.rune-conflict), and store_invalid_subscription (step h, store.sub.module-script).
    The steps are taken in order and a step that throws ends the algorithm, so the errors of a
    later step are reported only when no earlier step throws; the warnings of step g.ii are
    reported with the errors of step h. -/
def storeDiags (n : String) : List Diagnostic :=
  let subs := x.refs.filter (·.isStoreSub x.syn x.opts x.c)
  (
    let refs := subs.filter (·.name == n)
    let s := dropChars n 1
    let d := resolve (instanceScopeEnv x.c) s
    let e := refs.filterMap (fun r =>
      if (x.st.site r.ref.span).storeNameLocal then
        some (diag .store_invalid_scoped_subscription r.ref.span) else
      match resolve r.occ.env s with
      | some b => if b.scope != .module && b.scope != .instance then
          some (diag .store_invalid_scoped_subscription r.ref.span) else none
      | none => none)
    let f := if !isIdentifierName s then
      refs.take 1 |>.map (fun r => diag .global_reference_invalid r.ref.span) else []
    let runesNotFalse := effectiveRunes x.syn x.opts x.c != some false
    let gi := if runesNotFalse && d.isNone && (s.toList.head?.any isAsciiLower) then
        refs.take 1 |>.map (fun r => diag .global_reference_invalid r.ref.span) else []
    let gii := if runesNotFalse && d.isSome && isBaseRuneName n then
        refs.filterMap (fun r => if x.parentIsCall r then
          some (diag .store_rune_conflict r.ref.span) else none)
      else []
    let h := refs.filterMap (fun r =>
      if r.occ.place == .moduleScript && !(isBaseRuneName n && x.isCallee r) then
        some (diag .store_invalid_subscription r.ref.span) else none)
    if !e.isEmpty then e else if !f.isEmpty then f else if !gi.isEmpty then gi else gii ++ h)

/-- The names of the store subscriptions of the component (sec-classifydollarreferences). -/
def storeNames : List String :=
  ((x.refs.filter (·.isStoreSub x.syn x.opts x.c)).map (·.name)).eraseDups

/-- ClassifyDollarReferences for every store subscription (sec-classifydollarreferences). -/
def checkStores : List Diagnostic := x.storeNames.flatMap x.storeDiags

/-- scope.top-level-snippet-dollar: a snippet of the root fragment named `$n` when `$n` is a store
    subscription of the scripts, whose binding (ClassifyDollarReferences step i) counts as a
    declaration at the top level of the instance script (scope.top-level-namespace). -/
def checkDollarSnippets : List Diagnostic :=
  let rootDecls := (fragDecls x.st .template x.c.fragment).filter (·.form == .snippet)
  -- the binding of step i, declared only when the classification raised no error
  let declared := x.storeNames.filter (fun n =>
    x.refs.any (fun r => r.name == n && r.occ.place != .template && r.isStoreSub x.syn x.opts x.c) &&
    (x.storeDiags n).all (·.severity == .warning))
  let dollarSnippets := rootDecls.filterMap (fun b =>
    if b.form == .snippet && declared.contains b.name then
      some (diag .declaration_duplicate b.span) else none)
  dollarSnippets

/-! ## Assignments (sec-assignments-early-errors) -/

/-- The binding forms that cannot be assigned (scope.assign.const, scope.assign.import). -/
def constantForm (f : BindingForm) : Bool :=
  f == .const_ || f == .constTag || f == .declConst || f == .eachIndex || f == .thenValue ||
  f == .catchError || f == .letDirective || f == .import_

/-- Whether a binding is declared with `let` or `var` by `$props.id()` (scope.assign.props-id). -/
def isLetPropsId (b : Binding) : Bool :=
  (b.form == .let_ || b.form == .var_) && bindingRune x.syn x.c b == some .propsId

/-- The code of an assignment to the binding `b` (scope.assign.const, scope.assign.import,
    scope.assign.binding-const, scope.assign.each-item, scope.assign.snippet-param,
    scope.assign.props-id); `bind` for a `bind:` directive. -/
def assignCode (bind : Bool) (b : Binding) : Option Code :=
  if x.runes && x.isLetPropsId b then some .constant_assignment
  else if constantForm b.form then some (if bind then .constant_binding else .constant_assignment)
  else if b.form == .eachItem && x.runes then some .each_item_invalid_assignment
  else if b.form == .snippetParam then some .snippet_parameter_assignment
  else none

/-- The early errors of the assignments of the JavaScript fragments: every reference that is
    assigned or updated (the names of AssignedNames, sec-assignednames, of the target). -/
def checkAssignments : List Diagnostic :=
  x.refs.filterMap (fun r =>
    if r.ref.role == .assign || r.ref.role == .update then
      r.binding.bind (fun b => (x.assignCode false b).map (fun c => diag c r.ref.span))
    else none)

/-! ## The bind directive (sec-bind-directive-early-errors) -/

/-- A `bind:` directive with the scope chain of its element and the enclosing constructs
    (sec-bind-directive). -/
structure BindOcc where
  d : Directive
  env : Env
  ancestors : List Anc
  element : Element

/-- Every `bind:` directive of the template (sec-bind-directive). -/
def binds : List BindOcc :=
  x.visits.flatMap (fun v => v.nodes.flatMap (fun
    | .element e => e.attributes.filterMap (fun
      | .directive d => if d.kind == .bind then some ⟨d, v.env, v.ancestors, e⟩ else none
      | _ => none)
    | _ => []))

/-- The root identifier of a member chain, through parentheses and TypeScript wrappers, at any
    depth (bind.early.expression; recursion on the length of the source text, as for `eraseTs`). -/
def memberRoot (e : Js) : Option (String × Span) :=
  match x.syn.shape e with
  | .identifier n => some (n, e.span)
  | .member obj _ _ => if obj.text.length < e.text.length then memberRoot obj else none
  | .tsWrapper e' | .paren e' => if e'.text.length < e.text.length then memberRoot e' else none
  | _ => none
termination_by e.text.length

/-- What a binding expression is, after TypeScript erasure (sec-typescript-erasure): an identifier
    (with its span), a member expression (with the root identifier of its chain), a function
    binding (`get, set`: a sequence), a parenthesized sequence, or something else. -/
inductive BindTarget where
  | ident (n : String) (sp : Span)
  | member (root : Option (String × Span))
  | sequence (operands : Nat)
  | parenSequence
  | invalid

/-- The binding target of a `bind:` directive; a directive without a value binds its name
    (sec-bind-directive-syntax). -/
def bindTarget (d : Directive) : BindTarget :=
  match d.value.bind (·.singleExpression?) with
  | none => if d.value.isNone then .ident d.name d.nameSpan else .invalid
  | some e =>
    let e := eraseTs x.syn e
    match x.syn.shape e with
    | .identifier n => .ident n e.span
    | .member _ _ _ => .member (x.memberRoot e)
    | .sequence ops => .sequence ops.length
    | .paren inner =>
      match x.syn.shape (eraseTs x.syn inner) with
      | .sequence _ => .parenSequence
      | .identifier n => .ident n inner.span
      | .member _ _ _ => .member (x.memberRoot inner)
      | _ => .invalid
    | _ => .invalid

/-- bind.early.expression, bind.early.function-arity, bind.early.parens, bind.early.unresolved,
    bind.early.group-function, bind.early.group-snippet, and bind.early.assignment (the early
    errors of sec-assignments for the binding expression; a store subscription `$s` is a
    binding, sec-store-subscriptions). -/
def checkBinds : List Diagnostic :=
  x.binds.flatMap (fun b =>
    let sp := b.d.span
    match x.bindTarget b.d with
    | .invalid => [diag .bind_invalid_expression sp]
    | .parenSequence => [diag .bind_invalid_parens sp]
    | .sequence n =>
      (if n != 2 then [diag .bind_invalid_expression sp] else []) ++
      (if b.d.name == "group" then [diag .bind_group_invalid_expression sp] else [])
    | .member none => [diag .bind_invalid_expression sp]
    | .member (some (n, _)) =>
      if b.d.name == "group" && (resolve b.env n).any (·.form == .snippetParam) then
        [diag .bind_group_invalid_snippet_parameter sp] else []
    | .ident n isp =>
      match resolve b.env n with
      | some bd => (x.assignCode true bd).toList.map (fun c => diag c isp)
      | none =>
        let store := n.startsWith "$" && isStoreSubscription x.syn x.opts x.c n
        if b.d.name != "this" && !store then [diag .bind_invalid_value sp] else [])

/-! ## Mode (sec-mode-early-errors, sec-unmarked-legacy) -/

/-- mode.runes.props-invalid, mode.runes.rest-props-invalid, mode.runes.reactive-statement,
    source.export.let-runes (`legacy_export_invalid`), and decl.legacy
    (`declaration_tag_no_legacy_mode` in a marked legacy component). -/
def checkMode : List Diagnostic :=
  if x.runes then
    x.refs.filterMap (fun r =>
      if r.binding.isNone && r.name == "$$props" then some (diag .legacy_props_invalid r.ref.span)
      else if r.binding.isNone && r.name == "$$restProps" then
        some (diag .legacy_rest_props_invalid r.ref.span)
      else none) ++
    x.instItems.filterMap (fun
      | .labeled "$" _ code => some (diag .legacy_reactive_statement_invalid code.span)
      | .variableDecl .let_ _ true code => some (diag .legacy_export_invalid code.span)
      | _ => none)
  else if isUnmarked x.syn x.st x.opts x.c then []
  else x.frags.filterMap (fun f =>
    if f.role == .declaration then some (diag .declaration_tag_no_legacy_mode f.js.span) else none)

/-! ## Imports and exports (sec-script-imports-early-errors, sec-script-exports-early-errors) -/

/-- Whether a binding is reassigned anywhere in the component: the target of an assignment or
    update expression, or of a `bind:` directive (source.export.state-reassigned). -/
def reassigned (b : Binding) : Bool :=
  x.refs.any (fun r => (r.ref.role == .assign || r.ref.role == .update) &&
    r.binding.any (sameBinding b)) ||
  x.binds.any (fun bo => match x.bindTarget bo.d with
    | .ident n _ => (resolve bo.env n).any (sameBinding b)
    | _ => false)

/-- source.export.default-declaration, source.export.default-specifier,
    source.export.star-as-default, source.import.internal-forbidden,
    source.import.before-after-update, source.export.derived,
    source.export.derived-module-specifier, source.export.state-reassigned,
    source.export.state-module-specifier and source.export.undefined. -/
def checkImportsExports : List Diagnostic :=
  let items := x.modItems ++ x.instItems
  let modBindings := x.modItems.flatMap (itemBindings .module)
  let rootSnippets := x.visits.flatMap (fun v => v.nodes.filterMap (fun
    | .snippetBlock b => some b.name | _ => none))
  let runeOf (b : Binding) := bindingRune x.syn x.c b
  let isDerived (b : Binding) := runeOf b == some .derived || runeOf b == some .derivedBy
  let isState (b : Binding) := runeOf b == some .state || runeOf b == some .stateRaw
  let defaults := items.filterMap (fun
    | .exportDefault _ code => some (diag .module_illegal_default_export code.span)
    | .exportNamed specs _ code =>
      if specs.any (·.exported == "default") then some (diag .module_illegal_default_export code.span)
      else none
    | .exportAll _ (some "default") code => some (diag .module_illegal_default_export code.span)
    | _ => none)
  let imports := if x.runes then items.flatMap (fun
      | .importDecl src specs _ code =>
        (if src.startsWith "svelte/internal" then
          [diag .import_svelte_internal_forbidden code.span] else []) ++
        (if src == "svelte" && specs.any (fun
            | .named imp _ _ => imp == "beforeUpdate" || imp == "afterUpdate"
            | _ => false) then [diag .runes_mode_invalid_import code.span] else [])
      | _ => []) else []
  let exportedDecls := ((x.modItems.flatMap (itemBindings .module)) ++
      (x.instItems.flatMap (itemBindings .instance))).filter (·.exported)
  let declExports := exportedDecls.filterMap (fun b =>
    if isDerived b then some (diag .derived_invalid_export b.span)
    else if isState b && x.reassigned b then some (diag .state_invalid_export b.span)
    else none)
  let specExports := x.modItems.flatMap (fun
    | .exportNamed specs none _ => specs.filterMap (fun sp =>
      match modBindings.find? (·.name == sp.localName) with
      | some b =>
        if isDerived b then some (diag .derived_invalid_export sp.span)
        else if isState b && x.reassigned b then some (diag .state_invalid_export sp.span)
        else none
      | none =>
        if rootSnippets.any (·.name == sp.localName) || sp.typeOnly then none
        else some (diag .export_undefined sp.span))
    | _ => [])
  declExports ++ specExports ++ defaults ++ imports

/-! ## Await (sec-async-enabling-early-errors) -/

/-- async.enable.required-tla, async.enable.required-template (`experimental_async`),
    async.enable.runes-only (`legacy_await_invalid`) and async.enable.illegal-directive
    (`illegal_await_expression`, use.await, transition.await, animate.await, attach.await). The
    rule for `$derived` arguments (async.enable.required-derived) is in `checkRunes`. -/
def checkAwait : List Diagnostic :=
  let instTla := x.instItems.filterMap (fun it =>
    let code := fragOccs.itemCode it
    if x.syn.topLevelAwait code then some code.span else none)
  let tmplTla := x.frags.filter (fun f => f.place == .template && x.syn.topLevelAwait f.js)
  if !x.opts.experimentalAsync then
    (instTla ++ tmplTla.map (·.js.span)).map (diag .experimental_async)
  else
    (if x.mode == .legacy then
      (instTla ++ tmplTla.map (·.js.span)).take 1 |>.map (diag .legacy_await_invalid) else []) ++
    tmplTla.filterMap (fun f => match f.role with
      | .directive .use _ | .directive .transition _ | .directive .in_ _ | .directive .out _
      | .directive .animate _ | .attach => some (diag .illegal_await_expression f.js.span)
      | _ => none)

/-! ## Runes (sec-runes-early-errors and the clauses of the runes) -/

/-- The numbers of arguments that a rune allows (the table of sec-runes-early-errors,
    derived.arguments, effect.arguments, effect.root.arguments, inspect.early.arguments,
    inspect.with.early.arguments, bindable.early.arguments, inspect.trace.early.arguments). The
    runes without arguments are covered by `rune_invalid_arguments` (state.rune.no-arguments). -/
def argsAllowed : Rune → Nat → Bool
  | .state, n | .stateRaw, n | .bindable, n | .inspectTrace, n => n ≤ 1
  | .derived, n | .derivedBy, n | .effect, n | .effectPre, n | .effectRoot, n | .inspectWith, n
  | .stateSnapshot, n | .stateEager, n => n == 1
  | .inspect, n => n ≥ 1
  | _, _ => true

/-- The runes that take no argument (state.rune.no-arguments, props.early.arguments,
    props.id.early.arguments, host.early.arguments). -/
def noArguments (r : Rune) : Bool :=
  r == .props || r == .propsId || r == .host || r == .effectTracking

/-- IsValidStateRunePlacement(call) (sec-isvalidstateruneplacement) for the parent `p` of a rune
    call; `constTag` is whether `p` is the declarator of the declaration of a `{@const}` tag
    (step 2.a). Step 2: the initializer of a declarator, valid unless in a `{@const}` tag; step 3:
    a class field, valid unless static or computed; step 4: an assignment, valid when it is `=`
    to a member of `this` with a valid key in an expression statement of a constructor; step 5:
    anything else, including no parent at all, is not valid. -/
def validStatePlacement (constTag : Bool) : RefParent → Bool
  | .declaratorInit .. => !constTag
  | .classField isStatic computed => !isStatic && !computed
  | .assignment op thisMember validKey ctor => op == "=" && thisMember && validKey && ctor
  | _ => false

/-- The parent of a rune call that is the whole of its fragment (`RefParent.root`), as far as the
    placement rules see it: for the initializer of a `{@const}` tag (`Role.constInit`), the
    declarator of the tag's declaration (`const`, an identifier or a pattern; state.placement.const-tag,
    IsValidStateRunePlacement step 2.a); with whether it is that declarator. Any other parent is
    unchanged. -/
def effectiveParent (f : FragOcc) (p : RefParent) : Bool × RefParent :=
  if f.role == .constInit && p == .root then (true, .declaratorInit .const_ .identifier true)
  else (false, p)

/-- The placement rules of a rune call with parent `p`, in a fragment `f`: state.placement.invalid,
    state.placement.const-tag, derived.placement.invalid (`state_invalid_placement`),
    effect.placement, props.early.placement, props.id.early.placement, bindable.early.location,
    host.early.placement, inspect.trace.early.placement, inspect.trace.early.generator. -/
def placementCode (f : FragOcc) (r : Rune) (p : RefParent) : Option Code :=
  match r with
  | .state | .stateRaw | .derived | .derivedBy =>
    let (constTag, p) := effectiveParent f p
    if validStatePlacement constTag p then none else some .state_invalid_placement
  | .effect | .effectPre =>
    match p with | .expressionStatement _ => none | _ => some .effect_invalid_placement
  | .props =>
    match p with
    | .declaratorInit _ _ true => if f.place == .instanceScript then none else some .props_invalid_placement
    | _ => some .props_invalid_placement
  | .propsId =>
    match p with
    | .declaratorInit _ .identifier true =>
      if f.place == .instanceScript then none else some .props_id_invalid_placement
    | _ => some .props_id_invalid_placement
  | .bindable =>
    match p with
    | .bindableDefault (some init) =>
      if getRuneName x.syn f.env init == some .props then none else some .bindable_invalid_location
    | _ => some .bindable_invalid_location
  | .host =>
    let ce := x.opts.customElement || x.c.options.any (fun e => e.attributes.any (fun
      | .attribute a => a.name == "customElement" | _ => false))
    if f.place == .moduleScript || !ce then some .host_invalid_placement else none
  | .inspectTrace =>
    match p with
    | .expressionStatement (some true) => some .inspect_trace_generator
    | .expressionStatement (some false) => none
    | _ => some .inspect_trace_invalid_placement
  | _ => none

/-- The runes of chapter 06 whose spread check precedes the other checks of a call
    (props.early.spread-precedence). -/
def spreadPrecedes (r : Rune) : Bool :=
  r == .props || r == .propsId || r == .bindable || r == .host || r == .inspectTrace

/-- The early errors of one call of the rune named `name` with the steps that follow the call
    (sec-runes-early-errors): the spread check (state.rune.spread), the absence of arguments
    (state.rune.no-arguments), the number of arguments (the table) and the placement; and
    async.enable.required-derived. For most runes, which of several applicable codes is reported
    is implementation-defined (the NOTE of sec-runes-early-errors), so all are listed; for the
    runes of chapter 06 the spread check precedes the other checks (props.early.spread-precedence),
    and for `$host` the argument check precedes the placement check (host.early.arguments), so
    the later checks are not reported. -/
def callDiags (r : RefOcc) (site : RefSite) (name : String) (spread : List Bool) (aw : Bool)
    (rest : List RefStep) : List Diagnostic :=
  let sp := r.ref.span
  let inner := match Rune.ofName? name, rest with
    | some .inspect, .member "with" :: .callee _ _ _ :: _ =>
      if argsAllowed .inspect spread.length then [] else [diag .rune_invalid_arguments_length sp]
    | _, _ => []
  let (rune?, spread, rest) := match Rune.ofName? name, rest with
    | some .inspect, .member "with" :: .callee sp2 _ _ :: rest' => (some Rune.inspectWith, sp2, rest')
    | ru, _ => (ru, spread, rest)
  match rune? with
  | none => []
  | some rune =>
    let parent := if rest.isEmpty then site.parent else .other
    let spreadE := if rune != .inspect && spread.any id then [diag .rune_invalid_spread sp] else []
    let argsE := if noArguments rune && !spread.isEmpty then [diag .rune_invalid_arguments sp] else []
    let lenE := if !argsAllowed rune spread.length then [diag .rune_invalid_arguments_length sp] else []
    let placeE := (x.placementCode r.occ rune parent).toList.map (fun c => diag c sp)
    let callE :=
      if spreadPrecedes rune && !spreadE.isEmpty then spreadE
      else if rune == .host && !argsE.isEmpty then spreadE ++ argsE ++ lenE
      else spreadE ++ argsE ++ lenE ++ placeE
    inner ++ callE ++
    (if (rune == .derived) && aw && !x.opts.experimentalAsync then
      [diag .experimental_async sp] else [])

/-- The rune keypath rules of sec-runes-early-errors: rune_invalid_computed_property,
    rune_renamed (state.rune.renamed-state-frozen, state.rune.renamed-effect-active),
    rune_removed (state.rune.removed-state-is), rune_invalid_name, rune_missing_parentheses
    (state.rune.missing-parentheses, state.rune.missing-parentheses-argument), then the rules of
    the call. -/
def runeDiags (r : RefOcc) : List Diagnostic :=
  let site := x.st.site r.ref.span
  let sp := r.ref.span
  let rec walk : String → List RefStep → List Diagnostic
    | _, .computed :: _ => [diag .rune_invalid_computed_property sp]
    | name, .member p :: rest =>
      let n' := name ++ "." ++ p
      if (Rune.ofName? n').isSome then walk n' rest
      else if n' == "$state.frozen" || n' == "$effect.active" then [diag .rune_renamed sp]
      else if n' == "$state.is" then [diag .rune_removed sp]
      else [diag .rune_invalid_name sp]
    | name, .callee spread _ aw :: rest => x.callDiags r site name spread aw rest
    | _, [] => [diag .rune_missing_parentheses sp]
  walk r.name site.steps

/-- The rune references of the component (in runes mode; sec-runes-legacy-mode). -/
def runeRefs : List RefOcc :=
  if x.runes then x.refs.filter (·.isRune x.syn x.opts x.c) else []

/-- Whether a rune reference is the callee of a call of the rune `rune` (`$props()` or
    `$props.id()`; props.early.duplicate, props.id.early.duplicate). -/
def callsRune (rune : Rune) (r : RefOcc) : Bool :=
  let steps := (x.st.site r.ref.span).steps
  match rune with
  | .props => r.name == "$props" && (match steps with | .callee .. :: _ => true | _ => false)
  | .propsId => r.name == "$props" &&
      (match steps with | .member "id" :: .callee .. :: _ => true | _ => false)
  | _ => false

/-- The early errors of the rune references (sec-runes-early-errors), props.early.duplicate and
    props.id.early.duplicate (`props_duplicate`), and each.context-rune-name. -/
def checkRunes : List Diagnostic :=
  let rr := x.runeRefs
  let dup (rune : Rune) := (rr.filter (x.callsRune rune)).drop 1 |>.map
    (fun r => diag .props_duplicate r.ref.span)
  let eachCtx := x.visits.flatMap (fun v => v.nodes.flatMap (fun
      | .eachBlock b => match b.context with
        | some p => match x.st.boundNames p with
          | [i] => if (i.name == "$state" || i.name == "$derived") && (trimWs p.text) == i.name then
              [diag .state_invalid_placement p.span] else []
          | _ => []
        | none => []
      | _ => []))
  rr.flatMap x.runeDiags ++ dup .props ++ dup .propsId ++ eachCtx

/-- The target of a property of the pattern form, without its initializer (an `AssignmentPattern`
    has the shape of an assignment with `=`, sec-annex-d-static-javascript). -/
def propTarget (v : Js) : ExprShape :=
  match x.syn.shape v with
  | .assignment "=" t _ => x.syn.shape t
  | sh => sh

/-- The early errors of the props declarations (sec-props-rune-early-errors), on the shape of the
    binding pattern of a declarator initialized by `$props()` (sec-annex-d-static-javascript):
    props.early.identifier (`props_invalid_identifier`), props.early.computed and
    props.early.nested (`props_invalid_pattern`), props.early.illegal-name and
    props.early.illegal-member (`props_illegal_name`, on the rest binding and the identifier-form
    binding). -/
def checkProps : List Diagnostic :=
  if !x.runes then [] else
  let decls := x.instItems.flatMap (fun
    | .variableDecl _ ds _ _ => ds.filter (fun d =>
        d.init.any (fun i => getRuneName x.syn (instanceScopeEnv x.c) i == some .props))
    | _ => [])
  let perDecl := decls.map (fun (d : Declarator) =>
    match x.syn.shape d.pattern with
    | .identifier n => ([n], [])
    | .object props =>
      let rest := props.filterMap (fun (p : JsProperty) => if p.form == JsPropertyForm.spread then
        (match x.syn.shape p.value with | .identifier n => some n | _ => none) else none)
      let errs := props.flatMap (fun (p : JsProperty) =>
        if p.form == JsPropertyForm.spread then [] else
        (match p.key with
          | .computed _ => [diag .props_invalid_pattern p.value.span]
          | .name k | .literal (.string k) =>
            if k.startsWith "$$" then [diag .props_illegal_name p.value.span] else []
          | _ => []) ++
        (match x.propTarget p.value with
          | .identifier _ => []
          | _ => [diag .props_invalid_pattern p.value.span]))
      (rest, errs)
    | .array _ => ([], [diag .props_invalid_identifier d.pattern.span])
    | _ => ([], []))
  let whole := perDecl.flatMap (·.1)
  let members := x.refs.filterMap (fun r =>
    if whole.contains r.name && (r.binding.any (·.scope == .instance)) then
      match (x.st.site r.ref.span).steps with
      | .member p :: _ => if p.startsWith "$$" then some (diag .props_illegal_name r.ref.span) else none
      | _ => none
    else none)
  perDecl.flatMap (·.2) ++ members

/-! ## The template (chapters 09-17) -/

/-- The table *legacyCodes* of sec-svelteignorecodes. -/
def legacyCodes : List (String × String) :=
  [("non-top-level-reactive-declaration", "reactive_declaration_invalid_placement"),
   ("module-script-reactive-declaration", "reactive_declaration_module_script"),
   ("empty-block", "block_empty"), ("avoid-is", "attribute_avoid_is"),
   ("invalid-html-attribute", "attribute_invalid_property_name"),
   ("a11y-structure", "a11y_figcaption_parent"),
   ("illegal-attribute-character", "attribute_illegal_colon"),
   ("invalid-rest-eachblock-binding", "bind_invalid_each_rest"),
   ("unused-export-let", "export_let_unused")]

/-- SvelteIgnoreCodes(text, runes) (sec-svelteignorecodes), restricted to the codes of the
    model: the words of the code list (letters, digits, `_`, `$`, `-`); in runes mode the list
    ends at the first word not immediately followed by `,` (markup.ignore.runes-list); in legacy
    mode a word with `-` also names the code with `_` (markup.ignore.legacy-list). -/
def ignoreCodes (runes : Bool) (data : String) : List String :=
  let isW (c : Char) := c.isAlphanum || c == '_' || c == '$' || c == '-'
  let rest := ((data.toList.dropWhile isJsWhitespace).drop "svelte-ignore".length)
  let rec words (fuel : Nat) (cs : List Char) : List (String × Bool) :=
    match fuel with
    | 0 => []
    | k + 1 =>
      let cs := cs.dropWhile (fun c => !isW c)
      if cs.isEmpty then [] else
      let w := cs.takeWhile isW
      let after := cs.drop w.length
      (String.ofList w, after.head? == some ',') :: words k after
  let ws := words (rest.length + 1) rest
  if runes then
    let rec upto : List (String × Bool) → List String
      | [] => []
      | (w, comma) :: more => w :: (if comma then upto more else [])
    upto ws
  else ws.flatMap (fun (w, _) =>
    [w, match legacyCodes.lookup w with
      | some c => c
      | none => String.ofList (w.toList.map (fun c => if c == '-' then '_' else c))])

/-- The ignored codes of the node at index `i` of a fragment: the inherited codes and those of the
    `svelte-ignore` comments that precede it with only comments and text in between
    (sec-svelte-ignore-scope). -/
def nodeIgnores (v : FragVisit) (i : Nat) : List String :=
  let before := (v.nodes.take i).reverse.takeWhile (fun | .comment _ | .text _ => true | _ => false)
  let own := before.filterMap (fun | .comment cm => if isIgnoreComment cm.data then some cm.data else none
                                   | _ => none)
  (v.ignores ++ own).flatMap (ignoreCodes x.runes)

/-- A warning, unless its code is ignored (markup.ignore.suppress). -/
def warn (ign : List String) (code : Code) (sp : Span) : List Diagnostic :=
  if ign.contains code.name then [] else [diag code sp]

/-- Whether an attribute is an event attribute candidate: IsEventAttribute (sec-iseventattribute). -/
def isEventAttribute (a : Attribute) : Bool := a.name.startsWith "on" && a.value.singleExpression?.isSome

/-- Whether an element is a regular element or `svelte:element` (the attribute rules of
    sec-attributes-early-errors and sec-event-attributes-early-errors). -/
def isRegularLike (e : Element) : Bool := e.form == .regular || e.form == .special .element

/-- Whether an element is a component element: a component, `svelte:component` or `svelte:self`
    (sec-component-elements, sec-special-elements). -/
def isComponentLike (e : Element) : Bool :=
  e.form == .component || e.form == .special .component || e.form == .special .self

/-- Whether a title element (sec-svelte-head-title): an element named `title` whose nearest
    ancestor that is a regular element, a component or `svelte:head` is `svelte:head`. -/
def isTitleElement (anc : List Anc) (e : Element) : Bool :=
  e.form == .regular && e.name == "title" &&
  (anc.find? (fun | .element f _ => f == .regular || f == .component || f == .special .head
                  | _ => false)) == some (.element (.special .head) "svelte:head")

/-- The early errors and warnings of one element (sec-special-elements, sec-attributes,
    sec-event-attributes, sec-component-elements, sec-transition-directive, sec-animate-directive,
    sec-style-directive, sec-snippets-children-early-errors, sec-svelte-boundary, sec-svelte-element,
    sec-svelte-head-title, sec-raw-text-elements, Annex B; svelte-window.placement,
    svelte-document.placement, svelte-body.placement, svelte-head.placement and
    options.element.placement for `svelte_meta_invalid_placement`). -/
def elementDiags (v : FragVisit) (ign : List String) (e : Element) : List Diagnostic :=
  let attrs := e.attributes.filterMap (fun | .attribute a => some a | _ => none)
  let dirs := e.attributes.filterMap (fun | .directive d => some d | _ => none)
  let sp := e.span
  let special := match e.form with
    | .special .window | .special .document =>
      (if e.attributes.any (fun | .spread .. => true | .attribute a => !isEventAttribute a | _ => false)
        then [diag .illegal_element_attribute sp] else []) ++
      (if e.children.isEmpty then [] else [diag .svelte_meta_invalid_content sp])
    | .special .body =>
      (if e.attributes.any (fun | .spread .. => true | .attribute a => !isEventAttribute a | _ => false)
        then [diag .svelte_body_illegal_attribute sp] else []) ++
      (if e.children.isEmpty then [] else [diag .svelte_meta_invalid_content sp])
    | .special .head => if e.attributes.isEmpty then [] else [diag .svelte_head_illegal_attribute sp]
    | .special .boundary =>
      (if e.attributes.any (fun
          | .attribute a => !(a.name == "onerror" || a.name == "failed" || a.name == "pending")
          | _ => true) then [diag .svelte_boundary_invalid_attribute sp] else []) ++
      (if attrs.any (fun a => a.value.singleExpression?.isNone) then
        [diag .svelte_boundary_invalid_attribute_value sp] else [])
    | .special .element =>
      match attrs.find? (·.name == "this") with
      | some a => if a.value.singleExpression?.isNone then [diag .svelte_element_invalid_this sp] else []
      | none => []
    | .special .component => if x.runes then warn ign .svelte_component_deprecated sp else []
    | .special .self => if x.runes then warn ign .svelte_self_deprecated sp else []
    | _ => []
  let placement := match e.form with
    | .special .window | .special .document | .special .body | .special .head =>
      if v.kind == .root then [] else [diag .svelte_meta_invalid_placement sp]
    -- the `<svelte:options>` elements at the top level are `Component.options`, not template nodes
    | .options => [diag .svelte_meta_invalid_placement sp]
    | _ => []
  let title := if isTitleElement v.ancestors e then
      (if e.attributes.isEmpty then [] else [diag .title_illegal_attribute sp]) ++
      (if e.children.all (fun | .text _ | .expressionTag _ => true | _ => false) then []
       else [diag .title_invalid_content sp])
    else []
  let compDirs := if isComponentLike e then
      dirs.filterMap (fun d => match d.kind with
        | .class_ | .style | .use | .transition | .in_ | .out | .animate =>
          some (diag .component_invalid_directive d.span)
        | .on => if d.modifiers.isEmpty || d.modifiers == ["once"] then none
          else some (diag .event_handler_invalid_component_modifier d.span)
        | _ => none)
    else []
  let styleMods := dirs.filterMap (fun d =>
    if d.kind == .style && (d.modifiers.length > 1 || d.modifiers.any (· != "important")) then
      some (diag .style_directive_invalid_modifier d.span) else none)
  let trans := if isRegularLike e then
      let count (k : DirectiveKind) := (dirs.filter (·.kind == k)).length
      (if count .transition > 1 || count .in_ > 1 || count .out > 1 then
        [diag .transition_duplicate sp] else []) ++
      (if count .transition > 0 && (count .in_ > 0 || count .out > 0) then
        [diag .transition_conflict sp] else []) ++
      (if count .animate > 0 then
        match v.kind with
        | .eachBody keyed n | .eachElse keyed n =>
          if !keyed then [diag .animation_missing_key sp]
          else if n > 1 then [diag .animation_invalid_placement sp] else []
        | _ => [diag .animation_invalid_placement sp]
       else []) ++
      (if count .animate > 1 then [diag .animation_duplicate sp] else [])
    else []
  let attrRules := attrs.flatMap (fun a =>
    let unquotedSeq := match a.value with
      | .chunks .unquoted cs => cs.length > 1
      | _ => false
    let seqExpr := match a.value.singleExpression? with
      | some ex => match x.syn.shape ex with | .sequence _ => true | _ => false
      | none => false
    (if x.runes && unquotedSeq && (isRegularLike e || e.form == .component) then
      [diag .attribute_unquoted_sequence a.span] else []) ++
    (if x.runes && seqExpr && (isRegularLike e || isComponentLike e) then
      [diag .attribute_invalid_sequence_expression a.span] else []) ++
    (if isRegularLike e && a.name.startsWith "on" && a.name.length > 2 &&
        a.value.singleExpression?.isNone && !(x.runes && unquotedSeq) then
      [diag .attribute_invalid_event_handler a.span] else []) ++
    (if isRegularLike e && a.name == "is" then warn ign .attribute_avoid_is a.span else []) ++
    (let evt := isEventAttribute a && ((isRegularLike e && a.name.length > 2) ||
        e.form == .special .window || e.form == .special .document || e.form == .special .body)
     match evt, a.value.singleExpression? with
     | true, some ex =>
       let ex := match x.syn.shape ex with | .paren i => i | _ => ex
       match x.syn.shape ex with
       | .identifier n => if n == a.name && (resolve v.env n).isNone then
           warn ign .attribute_global_event_reference a.span else []
       | _ => []
     | _, _ => []))
  let attach := if isComponentLike e then e.attributes.filterMap (fun
      | .attach ex asp => match x.syn.shape ex with
        | .sequence _ => some (diag .attribute_invalid_sequence_expression asp)
        | _ => none
      | _ => none) else []
  let onDeprecated := if x.runes && isRegularLike e then
      dirs.flatMap (fun d => if d.kind == .on then warn ign .event_directive_deprecated d.span else [])
    else []
  let textarea := if e.form == .regular && e.name == "textarea" && attrs.any (·.name == "value") &&
      !e.children.isEmpty then [diag .textarea_invalid_content sp] else []
  let snippets := if isComponentLike e then
      let sn := e.children.filterMap (fun | .snippetBlock b => some b | _ => none)
      (if e.form == .component then sn.filterMap (fun b =>
          if attrs.any (·.name == b.name.name) ||
             dirs.any (fun d => d.kind == .bind && d.name == b.name.name) then
            some (diag .snippet_shadowing_prop b.span) else none) else []) ++
      (if sn.any (·.name.name == "children") && e.children.any (fun
          | .snippetBlock _ | .comment _ => false
          | .text t => !t.data.toList.all (fun c => c == ' ' || c == '\t' || c == '\r' || c == '\n')
          | _ => true) then
        sn.filterMap (fun b => if b.name.name == "children" then some (diag .snippet_conflict b.span) else none)
       else [])
    else []
  special ++ placement ++ title ++ compDirs ++ styleMods ++ trans ++ attrRules ++ attach ++
    onDeprecated ++ textarea ++ snippets

/-- Whether white space follows the `{` at the start of a span of the source text
    (block_unexpected_character, sec-blocks-syntax). -/
def spaceAfterBrace (sp : Span) : Bool := (charAt x.c.source (sp.start + 1)).any isJsWhitespace

/-- Whether a fragment may contain a const tag (const.placement). -/
def constAllowed : FragKind → Bool
  | .root => false
  | .children form _ slot => form == .component || form == .special .component ||
      form == .special .fragment || form == .special .boundary || (slot && (form == .regular || form == .special .element))
  | _ => true

/-- The early errors and warnings of the nodes of one fragment: elements (`elementDiags`), the
    white space after `{` (if.opening-whitespace, each.opening-whitespace,
    key.opening-whitespace, await.opening-whitespace, snippet.opening-whitespace,
    render.special.opening-whitespace), each.key-without-as, const.placement and block.empty. -/
def fragmentDiags (v : FragVisit) : List Diagnostic :=
  let indexed := v.nodes.zipIdx
  let nodes := indexed.flatMap (fun (n, i) =>
    let ign := x.nodeIgnores v i
    match n with
    | .element e => x.elementDiags v ign e
    | .ifBlock b =>
      (if x.runes && b.branches.any (fun br => x.spaceAfterBrace br.span) then
        [diag .block_unexpected_character b.span] else [])
    | .eachBlock b =>
      (if x.spaceAfterBrace b.span then [diag .block_unexpected_character b.span] else []) ++
      (if isKeyedEach b.key b.index && b.context.isNone then [diag .each_key_without_as b.span] else [])
    | .awaitBlock b =>
      if x.runes && (x.spaceAfterBrace b.span || [b.thenClause, b.catchClause].any (fun
          | some cl => cl.pattern.isSome && !cl.inOpeningTag && x.spaceAfterBrace cl.span
          | none => false)) then [diag .block_unexpected_character b.span] else []
    | .keyBlock b | .snippetBlock b =>
      if x.runes && x.spaceAfterBrace b.span then [diag .block_unexpected_character b.span] else []
    | .renderTag t => if x.spaceAfterBrace t.span then [diag .block_unexpected_character t.span] else []
    | .htmlTag t => if x.runes && x.spaceAfterBrace t.span then [diag .block_unexpected_character t.span] else []
    | .debugTag t => if x.runes && x.spaceAfterBrace t.span then [diag .block_unexpected_character t.span] else []
    | .constTag t =>
      (if x.runes && x.spaceAfterBrace t.span then [diag .block_unexpected_character t.span] else []) ++
      (if constAllowed v.kind then [] else [diag .const_tag_invalid_placement t.span])
    | _ => [])
  let empty := match v.kind.isClause, v.nodes with
    | true, [.text t] => if t.raw.toList.all isJsWhitespace then
        warn ((v.ignores).flatMap (ignoreCodes x.runes)) .block_empty t.span else []
    | _, _ => []
  nodes ++ empty

/-- svelte-window.duplicate, svelte-document.duplicate, svelte-body.duplicate,
    svelte-head.duplicate and options.element.duplicate (`svelte_meta_duplicate`, counting the
    `<svelte:options>` elements of the template too, which options.element.placement rejects),
    options.element.content (`svelte_meta_invalid_content`) and event.early.mixed
    (`mixed_event_handler_syntaxes`). -/
def checkComponentWide : List Diagnostic :=
  let elems := x.visits.flatMap (fun v => v.nodes.filterMap (fun | .element e => some e | _ => none))
  let dup (k : SpecialKind) := (elems.filter (·.form == .special k)).drop 1 |>.map
    (fun e => diag .svelte_meta_duplicate e.span)
  let regular := elems.filter isRegularLike
  let hasEvent := regular.any (fun e => e.attributes.any (fun
    | .attribute a => isEventAttribute a | _ => false))
  let onDirs := regular.flatMap (fun e => e.attributes.filterMap (fun
    | .directive d => if d.kind == .on then some d.span else none | _ => none))
  dup .window ++ dup .document ++ dup .body ++ dup .head ++
  ((x.c.options ++ elems.filter (·.form == .options)).drop 1 |>.map
    (fun e => diag .svelte_meta_duplicate e.span)) ++
  (x.c.options.filterMap (fun e => if e.children.isEmpty then none else
    some (diag .svelte_meta_invalid_content e.span))) ++
  (if hasEvent then onDirs.take 1 |>.map (diag .mixed_event_handler_syntaxes) else [])

/-- The early errors and warnings of the template (chapters 09-17, sec-fragments). -/
def checkTemplate : List Diagnostic :=
  x.visits.flatMap x.fragmentDiags ++ x.checkComponentWide

/-! ## Warnings of the scripts and of `<svelte:options>` -/

/-- source.script.unknown-attribute, source.script.context-deprecated,
    options.element.accessors-runes, options.element.immutable-runes. -/
def checkScriptWarnings : List Diagnostic :=
  x.c.scripts.flatMap (fun s => s.attributes.filterMap (fun a =>
    if ["context", "generics", "lang", "module", "server", "client", "worker", "test",
        "default"].contains a.name then none
    else some (diag .script_unknown_attribute a.span))) ++
  (if x.runes then (moduleScript x.c).toList.flatMap (fun s => s.attributes.filterMap (fun a =>
      if a.name == "context" then some (diag .script_context_deprecated a.span) else none))
   else []) ++
  (if x.runes then x.c.options.take 1 |>.flatMap (fun e => e.attributes.filterMap (fun
      | .attribute a =>
        if a.name == "accessors" then some (diag .options_deprecated_accessors a.span)
        else if a.name == "immutable" then some (diag .options_deprecated_immutable a.span)
        else none
      | _ => none))
   else [])

/-- state.warn.non-reactive-update (with state.warn.non-reactive-update-bind-this,
    state.warn.non-reactive-update-handler and state.variable.reassigned-export-specifier): in
    runes mode, a variable declared with `let` or `var` at the top level of a script without a
    rune, reassigned somewhere, and referenced in the template outside any function. -/
def checkNonReactive : List Diagnostic :=
  if !x.runes then [] else
  let exportedNames := x.instItems.flatMap (fun
    | .exportNamed specs none _ => specs.map (·.localName) | _ => [])
  let cands := ((instanceFrame x.c).bindings ++
      (x.modItems.flatMap (itemBindings .module))).filter (fun b =>
    (b.form == .let_ || b.form == .var_) && (bindingRune x.syn x.c b).isNone)
  cands.filterMap (fun b =>
    let reassigned := x.reassigned b || (b.scope == .instance && exportedNames.contains b.name)
    let inTemplate := x.refs.any (fun r =>
      r.occ.place == .template && r.ref.depth == 0 && r.binding.any (sameBinding b) &&
      !(match r.occ.role with
        | .directive .bind "this" => !r.occ.ancestors.any (· == .block false)
        | _ => false))
    if reassigned && inTemplate then some (diag .non_reactive_update b.span) else none)

end Ctx

/-- The diagnostics of a component (sec-diagnostic-codes), in the order of the groups of rules:
    scopes, stores, mode, imports and exports, await, runes, assignments and bindings, the
    template, and the warnings. Every condition is decided by a terminating function of the
    abstract syntax and of the answers of the oracles. -/
def check (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component) : List Diagnostic :=
  let x := mkCtx syn st o c
  x.checkDuplicates ++ x.checkDollarNames ++ x.checkGlobalRefs ++ x.checkArguments ++
  x.checkStores ++ x.checkDollarSnippets ++ x.checkImportsExports ++ x.checkMode ++ x.checkBinds ++ x.checkAwait ++
  x.checkRunes ++ x.checkProps ++ x.checkAssignments ++ x.checkTemplate ++
  x.checkScriptWarnings ++ x.checkNonReactive

/-- The compile errors of `check` (sec-diagnostic-codes-compile-errors). -/
def errors (ds : List Diagnostic) : List Diagnostic := ds.filter (·.severity == .error)

/-- The compile warnings of `check`; when there is an error, the reference reports no warnings
    (sec-diagnostic-codes), so the warnings are those of an accepted component. -/
def warnings (ds : List Diagnostic) : List Diagnostic := ds.filter (·.severity == .warning)

end SvelteStatic
