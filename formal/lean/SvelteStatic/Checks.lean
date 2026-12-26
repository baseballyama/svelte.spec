/-
  Annex D.3 (SvelteStatic): the early errors and warnings that the model decides, and `check`.
  Each check is a function that lists the diagnostics of one group of rules; the doc comment of
  each cites the requirements it models, and its condition transcribes theirs over the analysis
  (SvelteStatic/Analysis.lean). Only some of them have an end-to-end theorem
  (SvelteStatic/Theorems.lean); the others are sampled by the differential test. The
  simplifications are listed in spec/93-annex-d-formal/05-static.md.
-/
import SvelteStatic.Analysis
import SvelteStatic.Graph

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
  classRefs : List RefOcc := []

/-- The context of a component (sec-mode-determination for `mode`). -/
def mkCtx (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component) : Ctx :=
  { syn, st, opts := o, c, mode := determineMode syn st o c, frags := fragOccs st c,
    refs := refOccs syn st c, visits := fragVisits st c, classRefs := classRefOccs syn st c }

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
    one of the two is a `var` (scope.duplicate); the `let:` directives of an element that is not a
    component are in a scope of their own (`contentFrame`). -/
def frameDuplicates (fr : Frame) : List Binding :=
  let rec go : List Binding → List Binding → List Binding
    | _, [] => []
    | seen, b :: bs =>
      (if seen.any (fun a => a.name == b.name && a.scope == b.scope && a.form != .var_ &&
          b.form != .var_) then [b]
       else []) ++ go (seen ++ [b]) bs
  go [] fr.bindings

/-- The elements of `l` that `R` relates an element of `seen` or an earlier element of `l` to,
    in order: the later declaration of each duplicate (scope.duplicate, attr.duplicate). -/
def laterDups {α : Type} (R : α → α → Bool) : List α → List α → List α
  | _, [] => []
  | seen, b :: bs => (if seen.any (R · b) then [b] else []) ++ laterDups R (seen ++ [b]) bs

/-- The bindings of `bs` that a binding before them in `bs` declares in the same scope
    (`scope sp`, the scope of the binding at `sp`) with the same name (scope.duplicate). -/
def scopeDuplicates (scope : Span → Nat) (bs : List JsBinding) : List JsBinding :=
  laterDups (fun a b => a.name == b.name && scope a.span == scope b.span) [] bs

/-- scope.duplicate (every scope of the template, and an import of the instance script whose name
    the module script declares in the module scope, also by a `var` declaration; a type-only
    import declares nothing here, because ts.erase.imports removes it), scope.top-level-namespace (a snippet or
    declaration tag of the root fragment whose name the instance script declares at its top
    level), and scope.module-import-conflict (`declaration_duplicate_module_import`; a hoisted `var` declaration,
    whose names are not in the text of its item, is not at the top level). Inside a
    function body of a fragment (depth at least 1), two bindings of one scope (`JsStatic.declScope`)
    with the same name, neither declared by `var`, are a duplicate (scope.duplicate: "two
    function declarations with the same name at the top level of one function body, although
    ECMA-262 allows them there"); the other duplicates inside one script are ECMA-262 early errors
    (`js_parse_error`). -/
def checkDuplicates : List Diagnostic :=
  let tmpl := x.visits.flatMap (fun v => (v.env.head?.elim [] frameDuplicates).map
    (fun b => diag .declaration_duplicate b.span))
  let modDecls := x.modItems.flatMap (itemBindings .module)
  let instImports := (x.instItems.flatMap (itemBindings .module)).filter (·.form == .import_)
  let importDup := instImports.filterMap (fun b =>
    if modDecls.any (fun a => a.name == b.name && a.form != .typeImport) then
      some (diag .declaration_duplicate b.span) else none)
  let inst := (instanceFrame x.st x.c).bindings
  let rootDecls := (fragDecls x.st .template x.c.fragment).filter
    (fun b => b.form == .snippet || b.form == .declLet || b.form == .declConst)
  let ns := rootDecls.filterMap (fun b =>
    if inst.any (·.name == b.name) then some (diag .declaration_duplicate b.span) else none)
  let modImports := modDecls.filter (·.form == .import_)
  let modImport := x.instItems.flatMap (fun
    | .variableDecl k ds _ code => (itemBindings .instance (.variableDecl k ds false ⟨.statement, ⟨0, 0⟩, ""⟩)).filterMap
        (fun b => if code.span.contains b.span && modImports.any (·.name == b.name) then
          some (diag .declaration_duplicate_module_import b.span) else none)
    | _ => [])
  let fnBody := x.frags.flatMap (fun f =>
    (scopeDuplicates x.st.declScope ((x.syn.declarations f.js).filter
      (fun b => b.depth > 0 && b.form != .var_))).map (fun b => diag .declaration_duplicate b.span))
  tmpl ++ importDup ++ ns ++ modImport ++ fnBody

/-- CheckDeclaredName (sec-checkdeclaredname): the code for a declared name, if any. -/
def checkDeclaredName (form : DeclForm) (name : String) : Option Code :=
  if form == .parameter || form == .typeImport then none
  else if name == "$" then some .dollar_binding_invalid
  else if name.startsWith "$" then some .dollar_prefix_invalid
  else none

/-- Whether the fragment `js` is a reactive statement: a statement labelled `$` at the top level of
    the instance script (sec-legacy-reactive-declarations). Its scope is one of those that increase
    FunctionDepth (sec-functiondepth step 5). -/
def isReactiveStatement (js : Js) : Bool :=
  x.instItems.any (fun | .labeled "$" _ code => decide (code = js) | _ => false)

/-- FunctionDepth of the scope in which the declarations of a fragment outside its function bodies
    are (sec-functiondepth): 0 in the module script, 1 in the instance script, 2 in a reactive
    statement, and (at least) 2 in the template. -/
def baseDepth (f : FragOcc) : Nat :=
  match f.place with
  | .moduleScript => 0
  | .instanceScript => if x.isReactiveStatement f.js then 2 else 1
  | .template => 2

/-- scope.dollar.depth, scope.dollar.runes-declarations: CheckDeclaredName is applied to every
    binding of a script whose declaring scope has FunctionDepth at most 1 (sec-functiondepth:
    `baseDepth`, plus the function bodies of the fragment), and in runes
    mode to every binding declared by a variable declarator, a function or a class declaration at
    any depth, in the scripts and in the template. Template bindings of
    sec-template-declarations other than declaration tags are not checked (scope.dollar.unchecked):
    those are the declarations of a pattern outside the functions that it contains (depth 0).
    The names of class expressions are not bindings of the fragment's scope for this rule; they
    are checked as references by `checkClassNames` (scope.dollar.class-expression). -/
def checkDollarNames : List Diagnostic :=
  x.frags.flatMap (fun f =>
    (x.syn.declarations f.js).filterMap (fun b =>
      let declForm := b.form == .var_ || b.form == .let_ || b.form == .const_ ||
        b.form == .function_ || b.form == .class_
      let applies := b.form != .className && (f.role != .pattern || b.depth > 0) &&
        ((x.baseDepth f + b.depth ≤ 1) || (x.runes && declForm))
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
    function expression (arrow functions do not count), whatever declares the name (a `let:`
    directive can). -/
def checkArguments : List Diagnostic :=
  x.refs.filterMap (fun r =>
    if r.name == "arguments" && !r.ref.inNonArrowFunction then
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
  let subs := x.refs.filter (·.isStoreSub x.syn x.st x.opts x.c)
  (
    let refs := subs.filter (·.name == n)
    let s := dropChars n 1
    let d := resolve (instanceScopeEnv x.st x.c) s
    let e := refs.filterMap (fun r =>
      if (x.st.site r.ref.span).storeNameLocal then
        some (diag .store_invalid_scoped_subscription r.ref.span) else
      match resolve r.occ.env s with
      | some b => if b.scope != .module && b.scope != .instance then
          some (diag .store_invalid_scoped_subscription r.ref.span) else none
      | none => none)
    let f := if !isIdentifierName x.st s then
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
  ((x.refs.filter (·.isStoreSub x.syn x.st x.opts x.c)).map (·.name)).eraseDups

/-- ClassifyDollarReferences for every store subscription (sec-classifydollarreferences). -/
def checkStores : List Diagnostic := x.storeNames.flatMap x.storeDiags

/-- scope.top-level-snippet-dollar: a snippet of the root fragment named `$n` when `$n` is a store
    subscription of the scripts, whose binding (ClassifyDollarReferences step i) counts as a
    declaration at the top level of the instance script (scope.top-level-namespace). -/
def checkDollarSnippets : List Diagnostic :=
  let rootDecls := (fragDecls x.st .template x.c.fragment).filter (·.form == .snippet)
  -- the binding of step i, declared only when the classification raised no error
  let declared := x.storeNames.filter (fun n =>
    x.refs.any (fun r => r.name == n && r.occ.place != .template && r.isStoreSub x.syn x.st x.opts x.c) &&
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

/-- An expression without the parentheses and the TypeScript wrappers around it, at any depth
    (bind.early.expression: "parentheses around an identifier ... are allowed", bind.early.parens;
    recursion on the length of the source text, as for `eraseTs`). -/
def bareExpr (syn : JsSyntax) (e : Js) : Js :=
  match syn.shape e with
  | .tsWrapper e' | .paren e' => if e'.text.length < e.text.length then bareExpr syn e' else e
  | _ => e
termination_by e.text.length

/-- What a binding expression is, after TypeScript erasure (sec-typescript-erasure): an identifier
    (with its span), a member expression (with the root identifier of its chain), a function
    binding (`get, set`: a sequence, with the number of its operands), a parenthesized sequence
    (with the number of its operands), or something else. -/
inductive BindTarget where
  | ident (n : String) (sp : Span)
  | member (root : Option (String × Span))
  | sequence (operands : Nat)
  | parenSequence (operands : Nat)
  | text
  | invalid

/-- Whether a value contains a text chunk (bind.early.text-value). -/
def valueHasText : AttrValue → Bool
  | .chunks _ cs => cs.any (fun | .text .. => true | _ => false)
  | _ => false

/-- The binding target of a `bind:` directive; a directive without a value binds its name
    (sec-bind-directive-syntax), and `this` is not an identifier (bind.early.expression); a value with text is `text` (bind.early.text-value, reported as
    `directive_invalid_value` by `directiveDiags`). -/
def bindTarget (d : Directive) : BindTarget :=
  match d.value.bind (·.singleExpression?) with
  | none =>
    match d.value with
    | none => if d.name == "this" then .invalid else .ident d.name d.nameSpan
    | some _ => .text
  | some e =>
    let e := eraseTs x.syn e
    match x.syn.shape e with
    | .identifier n => .ident n e.span
    | .member _ _ _ => .member (x.memberRoot e)
    | .sequence ops => .sequence ops.length
    | .paren _ =>
      match x.syn.shape (bareExpr x.syn e) with
      | .sequence ops => .parenSequence ops.length
      | .identifier n => .ident n (bareExpr x.syn e).span
      | .member _ _ _ => .member (x.memberRoot e)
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
    | .text => []
    | .parenSequence n =>
      [diag .bind_invalid_parens sp] ++
      (if n != 2 then [diag .bind_invalid_expression sp] else []) ++
      (if b.d.name == "group" then [diag .bind_group_invalid_expression sp] else [])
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
        let store := n.startsWith "$" && n != "$" && !n.startsWith "$$" &&
          isStoreSubscription x.syn x.st x.opts x.c n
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

/-- Whether an import specifier is marked `type` (ts.erase.imports). -/
def isTypeSpecifier : ImportSpecifier → Bool
  | .named _ _ t => t
  | _ => false

/-- Whether ts.erase.imports removes an import declaration entirely: `import type`, or named
    specifiers that are all marked `type`. -/
def isErasedImport (typeOnly : Bool) (specs : List ImportSpecifier) : Bool :=
  typeOnly || (!specs.isEmpty && specs.all isTypeSpecifier)

/-- source.export.default-declaration, source.export.default-specifier,
    source.export.star-as-default, source.import.internal-forbidden,
    source.import.before-after-update, source.export.derived,
    source.export.derived-module-specifier, source.export.state-reassigned,
    source.export.state-module-specifier, source.export.undefined, and source.export.snippet with
    snippet.export.invalid (`snippet_invalid_export`: a snippet block that is not module-visible,
    snippet.export.module-visible). The rules are about the program without its type-only imports,
    exports and specifiers (ts.erase.imports). An export specifier of the module script names a
    binding of the module scope (`moduleFrame`), which holds the imports of both scripts
    (scope.import-hoisting). -/
def checkImportsExports : List Diagnostic :=
  let items := x.modItems ++ x.instItems
  let modBindings := (moduleFrame x.c).bindings
  let allSnippets := x.visits.flatMap (fun v => v.nodes.filterMap (fun
    | .snippetBlock b => some b.name | _ => none))
  let moduleSnippets := (moduleSnippetFrame x.syn x.st x.c).bindings
  let runeOf (b : Binding) := bindingRune x.syn x.c b
  -- in legacy mode `$derived(...)` and `$state(...)` are calls of store subscriptions
  -- (state.rune.legacy-store-subscription), so nothing is a derived or a state variable
  let isDerived (b : Binding) := x.runes && (runeOf b == some .derived || runeOf b == some .derivedBy)
  let isState (b : Binding) := x.runes && (runeOf b == some .state || runeOf b == some .stateRaw)
  let defaults := items.filterMap (fun
    | .exportDefault _ code => some (diag .module_illegal_default_export code.span)
    | .exportNamed specs _ code =>
      if specs.any (fun s => s.exported == "default" && !s.typeOnly) then
        some (diag .module_illegal_default_export code.span)
      else none
    | .exportAll _ (some "default") code => some (diag .module_illegal_default_export code.span)
    | _ => none)
  let imports := if x.runes then items.flatMap (fun
      | .importDecl src specs typeOnly code =>
        if isErasedImport typeOnly specs then [] else
        (if src.startsWith "svelte/internal" then
          [diag .import_svelte_internal_forbidden code.span] else []) ++
        (if src == "svelte" && specs.any (fun
            | .named imp _ t => !t && (imp == "beforeUpdate" || imp == "afterUpdate")
            | _ => false) then [diag .runes_mode_invalid_import code.span] else [])
      | _ => []) else []
  let exportedDecls := ((x.modItems.flatMap (itemBindings .module)) ++
      (x.instItems.flatMap (itemBindings .instance))).filter (·.exported)
  let declExports := exportedDecls.filterMap (fun b =>
    if isDerived b then some (diag .derived_invalid_export b.span)
    else if isState b && x.reassigned b then some (diag .state_invalid_export b.span)
    else none)
  let specExports := x.modItems.flatMap (fun
    | .exportNamed specs none _ => (specs.filter (!·.typeOnly)).filterMap (fun sp =>
      match modBindings.find? (·.name == sp.localName) with
      | some b =>
        if isDerived b then some (diag .derived_invalid_export sp.span)
        else if isState b && x.reassigned b then some (diag .state_invalid_export sp.span)
        else none
      | none =>
        if moduleSnippets.any (·.name == sp.localName) then none
        else if allSnippets.any (·.name == sp.localName) then
          some (diag .snippet_invalid_export sp.span)
        else some (diag .export_undefined sp.span))
    | _ => [])
  declExports ++ specExports ++ defaults ++ imports

/-! ## Await (sec-async-enabling-early-errors) -/

/-- An operand of a function binding without TypeScript wrappers and one pair of parentheses
    (sec-typescript-erasure, sec-bind-directive-syntax). -/
def arrowOperand (o : Js) : Js :=
  let o := eraseTs x.syn o
  match x.syn.shape o with
  | .paren inner => eraseTs x.syn inner
  | _ => o

/-- async.enable.required-tla, async.enable.required-template (`experimental_async`),
    async.enable.runes-only (`legacy_await_invalid`, once, for any suspending await, including one
    directly in an arrow-function getter or setter of a function binding) and async.enable.illegal-directive
    (`illegal_await_expression`, use.await, transition.await, animate.await, attach.await,
    bind.early.await: an `await` in a `bind:` expression outside functions, or directly in the
    body of an arrow-function getter or setter, `JsStatic.arrowBodyAwait`). A top-level
    `for await` statement of the instance script counts as a top-level await
    (source.tla.for-await, `JsStatic.forAwait`) but does not affect the mode (mode.for-await).
    The rule for `$derived` arguments (async.enable.required-derived) is in `checkRunes`. -/
def checkAwait : List Diagnostic :=
  let instTla := x.instItems.filterMap (fun it =>
    let code := fragOccs.itemCode it
    if x.syn.topLevelAwait code || x.st.forAwait code then some code.span else none)
  let tmplTla := x.frags.filter (fun f =>
    f.place == .template && f.role != .pattern && x.syn.topLevelAwait f.js)
  let bindArrow := x.binds.filterMap (fun b =>
    (b.d.value.bind (·.singleExpression?)).bind (fun e =>
      match x.syn.shape (eraseTs x.syn e) with
      | .sequence ops =>
        if ops.any (fun o => x.st.arrowBodyAwait (x.arrowOperand o)) then some e.span else none
      | _ => none))
  if !x.opts.experimentalAsync then
    (instTla ++ tmplTla.map (·.js.span) ++ bindArrow).map (diag .experimental_async)
  else
    (if x.mode == .legacy then
      (instTla ++ tmplTla.map (·.js.span) ++ bindArrow).take 1 |>.map
        (diag .legacy_await_invalid) else []) ++
    tmplTla.filterMap (fun f => match f.role with
      | .directive .use _ | .directive .transition _ | .directive .in_ _ | .directive .out _
      | .directive .animate _ | .directive .bind _ | .attach =>
        some (diag .illegal_await_expression f.js.span)
      | _ => none) ++
    bindArrow.map (diag .illegal_await_expression)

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
      -- `$props` must also not be declared inside the fragment (a parameter named `$props`): it is one
      -- of the references that the fragment leaves free (sec-rune-references)
      if getRuneName x.syn f.env init == some .props && (x.syn.references f.js).any (fun r =>
          r.name == "$props" && init.span.start ≤ r.span.start && r.span.stop ≤ init.span.stop)
      then none else some .bindable_invalid_location
    | _ => some .bindable_invalid_location
  | .host =>
    let ce := x.opts.customElement || x.c.options.any (fun e => e.attributes.any (fun
      | .attribute a => a.name == "customElement" && (match a.value.chunkList.head? with
        | some (.expression v _) => x.syn.bareShape v != .literal .null
        | _ => true)
      | _ => false))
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
  if x.runes then x.refs.filter (·.isRune x.syn x.st x.opts x.c) else []

/-- Whether a rune reference is the callee of a call of the rune `rune` (`$props()` or
    `$props.id()`; props.early.duplicate, props.id.early.duplicate). -/
def callsRune (rune : Rune) (r : RefOcc) : Bool :=
  let steps := (x.st.site r.ref.span).steps
  match rune with
  | .props => r.name == "$props" && (match steps with | .callee .. :: _ => true | _ => false)
  | .propsId => r.name == "$props" &&
      (match steps with | .member "id" :: .callee .. :: _ => true | _ => false)
  | _ => false

/-- Whether the call of `$props` or `$props.id` that a reference makes has a `SpreadElement`
    argument (props.early.spread-precedence). -/
def spreadCall (r : RefOcc) : Bool :=
  match (x.st.site r.ref.span).steps with
  | .callee spread .. :: _ | .member _ :: .callee spread .. :: _ => spread.any id
  | _ => false

/-- The calls of the rune `rune` (`$props` or `$props.id`) among the references `rr` that follow
    another one in the source text. One with a `SpreadElement` argument is not among them: only
    `rune_invalid_spread` is reported for it (props.early.duplicate, props.id.early.duplicate,
    props.early.spread-precedence). -/
def laterCalls (rr : List RefOcc) (rune : Rune) : List RefOcc :=
  let calls := rr.filter (x.callsRune rune)
  calls.filter (fun r => !x.spreadCall r && calls.any (fun q => q.ref.span.start < r.ref.span.start))

/-- Whether a binding pattern is an identifier, with or without a type annotation: every other
    binding pattern starts with `{` or `[` (each.context-rune-name, sec-each-block-syntax). -/
def identifierPattern (p : Js) : Bool :=
  match p.text.toList.dropWhile isJsWhitespace with
  | '{' :: _ | '[' :: _ => false
  | _ => true

/-- The early errors of the rune references (sec-runes-early-errors), props.early.duplicate and
    props.id.early.duplicate (`props_duplicate`), and each.context-rune-name. -/
def checkRunes : List Diagnostic :=
  let rr := x.runeRefs
  let dup (rune : Rune) := (x.laterCalls rr rune).map (fun r => diag .props_duplicate r.ref.span)
  let eachCtx := x.visits.flatMap (fun v => v.nodes.flatMap (fun
      | .eachBlock b => match b.context with
        | some p => match x.st.boundNames p with
          | [i] => if (i.name == "$state" || i.name == "$derived") && identifierPattern p then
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
        d.init.any (fun i => getRuneName x.syn (instanceScopeEnv x.st x.c) i == some .props))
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
   ("module-script-reactive-declaration", "reactive_declaration_module_script_dependency"),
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

/-- What ClassifyElement (sec-classifyelement) reads of the ancestors, nearest first: whether some
    ancestor is a regular element with an attribute named `shadowrootmode` (step 4), and whether the
    nearest ancestor that is a regular element, a component or `svelte:head` is `svelte:head`
    (step 3). An ancestor named `slot` or `title` is itself classified by what encloses it: a legacy
    slot element and a title element are not regular elements. -/
def enclosing : List Anc → Bool × Bool
  | [] => (false, false)
  | .element f n attrs :: rest =>
    let r := enclosing rest
    if f == .regular then
      if n == "slot" && !r.1 || n == "title" && r.2 then r
      else (attrs.contains "shadowrootmode" || r.1, false)
    else if f == .component then (r.1, false)
    else if f == .special .head then (r.1, true)
    else r
  | .block _ :: rest => enclosing rest

/-- Whether a title element (sec-svelte-head-title): an element named `title` whose nearest
    ancestor that is a regular element, a component or `svelte:head` is `svelte:head`
    (ClassifyElement step 3, sec-classifyelement). -/
def isTitleElement (anc : List Anc) (e : Element) : Bool :=
  e.form == .regular && e.name == "title" && (enclosing anc).2

/-! ## Directives and Annex B (sec-annex-b-legacy) -/

/-- Whether the component is a custom element: the `customElement` compile option, or a
    `customElement` attribute of `<svelte:options>` whose value is not `null` (ce.compile.null)
    (sec-custom-elements; host.early.placement,
    legacy.slot.deprecated, legacy.slot.early.snippet-conflict). -/
def isCustomElement : Bool :=
  x.opts.customElement || x.c.options.any (fun e => e.attributes.any (fun
    | .attribute a => a.name == "customElement" && (match a.value.chunkList.head? with
      | some (.expression v _) => x.syn.bareShape v != .literal .null
      | _ => true)
    | _ => false))

/-- The text of a value that consists of text chunks only (none for a boolean attribute or a value
    with an expression): the concatenation of their data (sec-attributes-syntax). -/
def valueText? : AttrValue → Option String
  | .chunks _ cs =>
    if cs.all (fun | .text .. => true | _ => false) then
      some (String.join (cs.filterMap (fun | .text _ d _ => some d | _ => none)))
    else none
  | _ => none

/-- The value of the attribute named `n` of a start tag, if any (sec-attributes-syntax). -/
def attrValueOf (items : List AttrItem) (n : String) : Option AttrValue :=
  items.findSome? (fun | .attribute a => if a.name == n then some a.value else none | _ => none)

/-- A slot element (sec-slot-element, ClassifyElement step 4, sec-classifyelement): a `slot`
    element that is not inside a regular element with an attribute named `shadowrootmode`
    (legacy.slot.shadowroot). -/
def isSlotElement (anc : List Anc) (e : Element) : Bool :=
  e.form == .regular && e.name == "slot" && !(enclosing anc).1

/-- Whether an element is a component element: a component, `svelte:component` or `svelte:self`
    (sec-slot-attribute). -/
def isComponentForm (f : ElementForm) : Bool :=
  f == .component || f == .special .component || f == .special .self

/-- The modifiers of `on:` on a regular element or `svelte:element` (legacy.on.early.modifier). -/
def eventModifiers : List String :=
  ["preventDefault", "stopPropagation", "stopImmediatePropagation", "capture", "once", "passive",
   "nonpassive", "self", "trusted"]

/-- Whether the value of a directive is invalid (`directive_invalid_value`): for `bind:`, `on:`
    and `let:`, a value that contains text or that is not exactly one expression chunk, quoted
    or not (bind.early.text-value, legacy.on.early.value, legacy.let.early.value); for `class:`,
    `use:`, `transition:`, `in:`, `out:` and `animate:`, a value that is not a single expression
    (class.value.invalid, use.value.invalid, transition.value.invalid, animate.value.invalid).
    A `style:` value may be text (sec-style-directive-syntax). -/
def invalidDirectiveValue (d : Directive) : Bool :=
  match d.value with
  | none => false
  | some v =>
    match d.kind with
    | .style => false
    | .bind | .on | .let_ =>
      valueHasText v || (match v with | .chunks _ cs => cs.length != 1 | _ => false)
    | _ => v.singleExpression?.isNone

/-- The early errors of the directives of an element: `directive_missing_name` for a directive
    with an empty name (bind.early.missing-name, class.name.missing, style.name.missing,
    use.name.missing, transition.name.missing, animate.name.missing,
    legacy.on.early.missing-name, legacy.let.early.missing-name), `directive_invalid_value`
    (`invalidDirectiveValue`), and the modifiers of `on:` on a regular element or
    `svelte:element` (legacy.on.early.modifier, legacy.on.early.passive). -/
def directiveDiags (e : Element) : List Diagnostic :=
  e.attributes.flatMap (fun
    | .directive d =>
      (if d.name.isEmpty then [diag .directive_missing_name d.span] else []) ++
      (if invalidDirectiveValue d then [diag .directive_invalid_value d.span] else []) ++
      (if d.kind == .on && isRegularLike e then
        (if d.modifiers.any (fun m => !eventModifiers.contains m) then
          [diag .event_handler_invalid_modifier d.span] else []) ++
        (if d.modifiers.contains "passive" &&
            (d.modifiers.contains "preventDefault" || d.modifiers.contains "nonpassive") then
          [diag .event_handler_invalid_modifier_combination d.span] else [])
       else [])
    | _ => [])

/-- Whether a direct child of a component element has a `slot` attribute with the text `t`, and
    is not a slot element (sec-slot-attribute; the rules of sec-slot-attribute-early-errors do not
    apply to slot elements, legacy.slot-attr.slot-element). -/
def childSlotText (anc : List Anc) : Node → Option (String × Span)
  | .element ch =>
    if isSlotElement anc ch then none else
    match attrValueOf ch.attributes "slot" with
    | some v => (valueText? v).map (·, ch.span)
    | none => none
  | _ => none

/-- The early errors and warnings of Annex B for one element `e` of the fragment `v`: slot elements
    (legacy.slot.early.name, legacy.slot.early.name-default, legacy.slot.early.attribute,
    legacy.slot.deprecated), `slot` attributes (legacy.slot-attr.early.static,
    legacy.slot-attr.early.placement, legacy.slot-attr.early.duplicate,
    legacy.slot-attr.early.default-duplicate), `svelte:fragment`
    (legacy.fragment.early.placement, legacy.fragment.early.attribute), `let:` directives
    (legacy.let.early.placement, snippet.props.let-conflict), `svelte:component`
    (legacy.svelte-component.early.missing-this, legacy.svelte-component.early.invalid-this) and
    `svelte:self` (legacy.svelte-self.early.placement). -/
def legacyElementDiags (v : FragVisit) (ign : List String) (e : Element) : List Diagnostic :=
  let sp := e.span
  let slotEl := isSlotElement v.ancestors e
  let slotElement := if !slotEl then [] else
    (match attrValueOf e.attributes "name" with
      | some val => match valueText? val with
        | none => [diag .slot_element_invalid_name sp]
        | some t => if t == "default" then [diag .slot_element_invalid_name_default sp] else []
      | none => []) ++
    (if e.attributes.any (fun | .attribute _ | .spread .. => false
                              | .directive d => d.kind != .let_ | .attach .. => true) then
      [diag .slot_element_invalid_attribute sp] else []) ++
    (if x.runes && !x.isCustomElement then warn ign .slot_element_deprecated sp else [])
  let parentForm := match v.kind with | .children f _ _ => some f | _ => none
  let parentIsComponent := parentForm.any isComponentForm
  let parentIsSnippet := v.kind == .snippetBody
  let slotAttr := if slotEl then [] else
    if !(e.form == .regular || e.form == .special .element || e.form == .component ||
         e.form == .special .component || e.form == .special .self ||
         e.form == .special .fragment) then [] else
    match attrValueOf e.attributes "slot" with
    | none => []
    | some val =>
      (if (parentIsComponent || parentIsSnippet) && (valueText? val).isNone then
        [diag .slot_attribute_invalid sp] else []) ++
      (if e.form == .component || parentIsSnippet then [] else
        let isOwner (a : Anc) : Bool := match a with
          | .element f n attrs => isComponentForm f || f == .special .element ||
              (f == .regular && (n.contains '-' || attrs.contains "is"))
          | _ => false
        match v.ancestors.find? isOwner with
        | none => [diag .slot_attribute_invalid_placement sp]
        | some (.element f _ _) =>
          let ownerIsParent := parentForm.isSome && (v.ancestors.head?.any isOwner)
          if isComponentForm f && !ownerIsParent then [diag .slot_attribute_invalid_placement sp]
          else []
        | some _ => [])
  let childAnc := Anc.element e.form e.name (attrNames e.attributes) :: v.ancestors
  let children := if !isComponentForm e.form then [] else
    let texts := e.children.filterMap (childSlotText childAnc)
    let rec dups : List (String × Span) → List String → List Diagnostic
      | [], _ => []
      | (t, s) :: rest, seen =>
        (if seen.contains t then [diag .slot_attribute_duplicate s] else []) ++ dups rest (t :: seen)
    let otherDefault := e.children.any (fun
      | .text t => !t.data.toList.all isJsWhitespace
      | .element ch =>
        !((ch.form == .regular && !isSlotElement childAnc ch || ch.form == .special .fragment) &&
          (attrValueOf ch.attributes "slot").isSome)
      | _ => true)
    dups texts [] ++
    (if texts.any (·.1 == "default") && otherDefault then [diag .slot_default_duplicate sp] else [])
  let fragment := if e.form != .special .fragment then [] else
    (if parentForm.any (fun f => f == .component || f == .special .component) then []
     else [diag .svelte_fragment_invalid_placement sp]) ++
    (if e.attributes.any (fun | .attribute _ => false | .directive d => d.kind != .let_ | _ => true)
     then [diag .svelte_fragment_invalid_attribute sp] else [])
  let hasLet := e.attributes.any (fun | .directive d => d.kind == .let_ | _ => false)
  let letPlacement :=
    if hasLet && (e.form == .special .window || e.form == .special .document ||
        e.form == .special .body) then [diag .let_directive_invalid_placement sp] else []
  let letSnippet :=
    if isComponentForm e.form && hasLet && (attrValueOf e.attributes "slot").isNone &&
        e.children.any (fun | .snippetBlock b => b.name.name == "children" | _ => false) then
      [diag .let_directive_snippet_conflict sp] else []
  let svelteComponent := if e.form != .special .component then [] else
    match attrValueOf e.attributes "this" with
    | none => [diag .svelte_component_missing_this sp]
    | some val => if val.singleExpression?.isNone then [diag .svelte_component_invalid_this sp] else []
  let svelteSelf :=
    if e.form == .special .self && !v.ancestors.any (fun
        | .block k => k == .if_ || k == .each || k == .snippet
        | .element f _ _ => isComponentForm f) then
      [diag .svelte_self_invalid_placement sp] else []
  slotElement ++ slotAttr ++ children ++ fragment ++ letPlacement ++ letSnippet ++
    svelteComponent ++ svelteSelf

/-- The `this` attribute of `svelte:element` and `svelte:component`: the first attribute named
    `this`. It is the tag or component expression and not one of the attributes to which the rules
    for attribute values apply (sec-svelte-element-static-semantics, sec-legacy-svelte-component). -/
def thisAttribute? (e : Element) : Option Attribute :=
  if e.form == .special .element || e.form == .special .component then
    (e.attributes.filterMap (fun | .attribute a => some a | _ => none)).find? (·.name == "this")
  else none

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
      | some a => match a.value with
        | .boolean => [diag .svelte_element_missing_this sp]
        | v => if v.singleExpression?.isNone then [diag .svelte_element_invalid_this sp] else []
      | none => [diag .svelte_element_missing_this sp]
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
    let isThis := (thisAttribute? e).any (fun t => decide (t.span = a.span))
    let unquotedSeq := match a.value with
      | .chunks .unquoted cs => cs.length > 1
      | _ => false
    let seqExpr := match a.value.singleExpression? with
      | some ex => match x.syn.shape ex with | .sequence _ => true | _ => false
      | none => false
    (if x.runes && unquotedSeq && !isThis && (isRegularLike e || isComponentLike e) then
      [diag .attribute_unquoted_sequence a.span] else []) ++
    (if x.runes && seqExpr && !isThis && (isRegularLike e || isComponentLike e) then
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
    onDeprecated ++ textarea ++ snippets ++ directiveDiags e ++ x.legacyElementDiags v ign e

/-- Whether white space follows the `{` at the start of a span of the source text
    (block_unexpected_character, sec-blocks-syntax). -/
def spaceAfterBrace (sp : Span) : Bool := (charAt x.c.source (sp.start + 1)).any isJsWhitespace

/-- Whether a fragment may contain a const tag (const.placement). -/
def constAllowed : FragKind → Bool
  | .root => false
  | .children form _ slot => form == .component || form == .special .component ||
      form == .special .fragment || form == .special .boundary || (slot && (form == .regular || form == .special .element))
  | _ => true

/-- Whether the nearest ancestor of a fragment is a slot element or a title element, which are not
    regular elements (ClassifyElement, sec-classifyelement): a const tag is not allowed there, also
    with a `slot` attribute (const.placement). -/
def inSlotOrTitle : List Anc → Bool
  | .element .regular n _ :: outer =>
    n == "slot" && !(enclosing outer).1 || n == "title" && (enclosing outer).2
  | _ => false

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
      (if isKeyedEachBlock x.syn b.key b.index && b.context.isNone then [diag .each_key_without_as b.span] else [])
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
      (if constAllowed v.kind && !inSlotOrTitle v.ancestors then []
        else [diag .const_tag_invalid_placement t.span])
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

/-! ## Attribute names and `<svelte:options>` (sec-attributes-early-errors, sec-svelte-options) -/

/-- What an item of a start tag is compared as, for attr.duplicate: an attribute or a `bind:`
    directive (class 0), a `class:` directive (class 1) or a `style:` directive (class 2), with
    its name; an item named `this`, spread attributes, attachments and the other directives are
    not compared (attr.duplicate, bind.early.duplicate, style.duplicate,
    component.attr.duplicate). -/
def attrKey : AttrItem → Option (Nat × String × Span)
  | .attribute a => if a.name == "this" then none else some (0, a.name, a.span)
  | .directive d =>
    match d.kind with
    | .bind => if d.name == "this" then none else some (0, d.name, d.span)
    | .class_ => if d.name == "this" then none else some (1, d.name, d.span)
    | .style => if d.name == "this" then none else some (2, d.name, d.span)
    | _ => none
  | _ => none

/-- The spans of the keys of `ks` that an earlier key of `ks` equals (the class and the name,
    compared case-sensitively). -/
def laterDuplicates (ks : List (Nat × String × Span)) : List Span :=
  (laterDups (fun a b => a.1 == b.1 && a.2.1 == b.2.1) [] ks).map (·.2.2)

/-- attr.duplicate, bind.early.duplicate, style.duplicate, component.attr.duplicate (every
    element of the template and the `<svelte:options>` elements), and
    source.static-attribute.duplicate (the top-level `script` and `style` elements):
    `attribute_duplicate` at the later of two attributes with the same name. -/
def checkAttributeDuplicates : List Diagnostic :=
  let elems := x.visits.flatMap (fun v => v.nodes.filterMap (fun
    | .element e => some e
    | _ => none)) ++ x.c.options
  (elems.flatMap (fun e => laterDuplicates (e.attributes.filterMap attrKey))).map
    (diag .attribute_duplicate) ++
  ((x.c.scripts.map (·.attributes) ++ x.c.styles.map (·.attributes)).flatMap (fun as =>
    laterDuplicates (as.map (fun a => (0, a.name, a.span))))).map (diag .attribute_duplicate)

/-- The value of StaticOptionValue (sec-staticoptionvalue): `true` for a boolean attribute or an
    empty value, the data of a single text, the value of a single literal expression, and
    `null` (here `none`) otherwise; a literal other than a string or a Boolean is `other`. -/
inductive OptionValue where
  | bool (b : Bool)
  | str (s : String)
  | nullLit
  | other
  | none
deriving BEq

/-- StaticOptionValue(attribute) (sec-staticoptionvalue). -/
def staticOptionValue (v : AttrValue) : OptionValue :=
  match v.chunkList with
  | [] => .bool true
  | [.text _ d _] => .str d
  | [.expression e _] =>
    match x.syn.bareShape e with
    | .literal (.string s) => .str s
    | .literal (.boolean b) => .bool b
    | .literal .null => .nullLit
    | .literal _ => .other
    | _ => .none
  | _ => .none

/-- options.element.boolean, options.element.namespace-value, options.element.css-value and
    options.element.custom-renderer-value: whether the value of the option attribute `a` is
    invalid. -/
def invalidOptionValue (a : Attribute) : Bool :=
  let v := x.staticOptionValue a.value
  if ["runes", "immutable", "accessors", "preserveWhitespace"].contains a.name then
    !(match v with | .bool _ => true | _ => false)
  else if a.name == "namespace" then
    !(match v with
      | .str s => ["html", "svg", "mathml", "http://www.w3.org/2000/svg",
          "http://www.w3.org/1998/Math/MathML"].contains s
      | _ => false)
  else if a.name == "css" then v != .str "injected"
  else if a.name == "customRenderer" then
    match a.value with
    | .boolean => true
    | v => match v.chunkList with
      | [.text ..] => false
      | [.expression e _] =>
        !(match x.syn.bareShape e with | .literal (.string _) | .literal .null => true | _ => false)
      | _ => true
  else false

/-- options.element.attribute-kind (`svelte_options_invalid_attribute`),
    options.element.unknown-attribute, options.element.tag and the rules for the values
    (`invalidOptionValue`), for the `<svelte:options>` elements of the component. The value of a
    `customElement` attribute (sec-svelte-options-custom-element) and the `customRenderer` compile
    option (options.element.custom-renderer-disabled) are not modelled. A directive of such an
    element also has the errors of the directives themselves, which do not depend on the element:
    a missing name and an invalid value (`directiveDiags`; transition.name.missing,
    transition.value.invalid, animate.name.missing, animate.value.invalid). -/
def checkOptionsElement : List Diagnostic :=
  x.c.options.flatMap (fun e => e.attributes.flatMap (fun
    | .attribute a =>
      if !["runes", "namespace", "css", "customElement", "customRenderer", "immutable",
          "accessors", "preserveWhitespace", "tag"].contains a.name then
        [diag .svelte_options_unknown_attribute a.span]
      else if a.name == "tag" then [diag .svelte_options_deprecated_tag a.span]
      else if x.invalidOptionValue a then [diag .svelte_options_invalid_attribute_value a.span]
      else []
    | .spread _ sp | .attach _ sp => [diag .svelte_options_invalid_attribute sp]
    | .directive d =>
      (if d.name.isEmpty then [diag .directive_missing_name d.span] else []) ++
      (if invalidDirectiveValue d then [diag .directive_invalid_value d.span] else []) ++
      [diag .svelte_options_invalid_attribute d.span]))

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

/-- Whether a declarator that is initialized by a call of the rune declares a state, derived or
    props variable; a variable that any other rune initializes is a plain variable
    (sec-state-variables, state.warn.non-reactive-update). `$props.id()` is counted here: an
    assignment to its variable is an error (scope.assign.props-id). -/
def declaresReactive : Rune → Bool
  | .state | .stateRaw | .derived | .derivedBy | .props | .propsId => true
  | _ => false

/-- state.warn.non-reactive-update (with state.warn.non-reactive-update-bind-this,
    state.warn.non-reactive-update-handler and state.variable.reassigned-export-specifier): in
    runes mode, a plain variable declared with `let` or `var` at the top level of a script
    (`declaresReactive`), reassigned somewhere, and referenced in the template outside any function. -/
def checkNonReactive : List Diagnostic :=
  if !x.runes then [] else
  let exportedNames := x.instItems.flatMap (fun
    | .exportNamed specs none _ => specs.map (·.localName) | _ => [])
  let cands := ((instanceFrame x.st x.c).bindings ++
      (x.modItems.flatMap (itemBindings .module))).filter (fun b =>
    (b.form == .let_ || b.form == .var_) && !(bindingRune x.syn x.c b).any declaresReactive)
  cands.filterMap (fun b =>
    let reassigned := x.reassigned b || (b.scope == .instance && exportedNames.contains b.name)
    let inTemplate := x.refs.any (fun r =>
      r.occ.place == .template && r.ref.depth == 0 && r.binding.any (sameBinding b) &&
      !(match r.occ.role with
        | .directive .bind "this" =>
          !r.occ.ancestors.any (fun | .block k => k != .snippet | _ => false)
        | _ => false))
    if reassigned && inTemplate then some (diag .non_reactive_update b.span) else none)

/-! ## Reactive statements, props and slots of legacy mode (sec-annex-b-legacy) -/

/-- The reactive statements: the statements labelled `$` at the top level of the instance script
    (sec-legacy-reactive-declarations), as the fragments of the whole statements. -/
def reactiveStatements : List Js :=
  x.instItems.filterMap (fun | .labeled "$" _ code => some code | _ => none)

/-- The references of a statement of the instance script (sec-identifier-resolution). -/
def stmtRefs (code : Js) : List RefOcc :=
  x.refs.filter (fun r => r.occ.place == .instanceScript && r.occ.js == code)

/-- The dependencies of a reactive statement (sec-legacy-reactive-dependencies), by name: the
    references anywhere in it that resolve to a binding of the component (or are store
    subscriptions, sec-store-subscriptions), except those that are only the target of an `=`
    assignment (`RefSite.eqTarget`). -/
def dependencies (code : Js) : List String :=
  (((x.stmtRefs code).filter (fun r => (r.binding.isSome || r.isDollar) &&
    !(x.st.site r.ref.span).eqTarget)).map (·.name)).eraseDups

/-- The assignments of a reactive statement (sec-legacy-reactive-dependencies), by name: the
    bindings that are targets of its assignment expressions and update expressions anywhere in it,
    including inside nested functions (`JsStatic.assignTargets`). A target that is a free
    reference of the statement counts when it resolves to a binding of the component or is a
    store subscription (not a global); a target that is not a free reference resolves to a
    binding declared inside the statement, which counts by its name (the NOTE of
    sec-orderreactivestatements: `$: { const f = () => { let x; x = 5; }; }` assigns `x`). -/
def assignments (code : Js) : List String :=
  (((x.st.assignTargets code).filter (fun i =>
    match (x.stmtRefs code).find? (fun r => r.ref.span == i.span) with
    | some r => r.binding.isSome || r.isDollar
    | none => true)).map (·.name)).eraseDups

/-- The edges of OrderReactiveStatements step 2 (sec-orderreactivestatements): for each reactive
    statement, each of its assignments `a` and each of its dependencies `d` that is not one of its
    assignments, the pair `(a, d)`. -/
def reactiveEdges : Graph.Edges :=
  x.reactiveStatements.flatMap (fun code =>
    let as := x.assignments code
    let ds := (x.dependencies code).filter (fun d => !as.contains d)
    as.flatMap (fun a => ds.map (a, ·)))

/-- legacy.slot.early.snippet-conflict (`slot_snippet_conflict`, in both modes), and in legacy
    mode: legacy.reactive.cycle (`reactive_declaration_cycle`, OrderReactiveStatements step 3,
    decided by `Graph.hasCycle`), legacy.reactive.invalid-placement (a statement labelled `$` in a
    fragment of the template or in a nested position of a script, and at the top level of the
    module script), legacy.reactive.module-dependency, and legacy.props.unused
    (`export_let_unused`, for the declared props of sec-legacy-props-declarations items 1 and 2). -/
def checkLegacy : List Diagnostic :=
  let renders := x.visits.flatMap (fun v => v.nodes.filterMap (fun
    | .renderTag t => some t.span | _ => none))
  let dollarSlots := x.refs.any (fun r => r.name == "$$slots" && r.binding.isNone)
  let slotElements := x.visits.any (fun v => v.nodes.any (fun
    | .element e => isSlotElement v.ancestors e | _ => false))
  let slotConflict :=
    if !renders.isEmpty && (dollarSlots || (!x.isCustomElement && slotElements)) then
      (renders.take 1).map (diag .slot_snippet_conflict) else []
  if x.runes then slotConflict else
  let cycle := if Graph.hasCycle x.reactiveEdges then
      (x.reactiveStatements.take 1).map (fun c => diag .reactive_declaration_cycle c.span) else []
  let placement := ((x.frags.flatMap (fun f => x.st.dollarLabels f.js)) ++
    x.modItems.filterMap (fun | .labeled "$" _ code => some code.span | _ => none)).map
    (diag .reactive_declaration_invalid_placement)
  let moduleDep := x.reactiveStatements.flatMap (fun code => (x.stmtRefs code).filterMap (fun r =>
    match r.binding with
    | some b => if b.scope == .module && x.reassigned b then
        some (diag .reactive_declaration_module_script_dependency r.ref.span) else none
    | none => none))
  let exportSpans := x.instItems.filterMap (fun | .exportNamed _ none code => some code.span | _ => none)
  let declared := declaredInstanceBindings x.c
  let props := x.instItems.flatMap (fun it => match it with
    | .variableDecl k _ true _ => if k == .const_ then [] else itemBindings .instance it
    | .exportNamed specs none _ => specs.filterMap (fun sp =>
        declared.find? (fun b => b.name == sp.localName && (b.form == .let_ || b.form == .var_)))
    | _ => [])
  let unused := props.filterMap (fun b =>
    let used := x.refs.any (fun r => (r.binding.any (sameBinding b) &&
        !exportSpans.any (·.contains r.ref.span)) || r.name == "$" ++ b.name)
    if used then none else some (diag .export_let_unused b.span))
  slotConflict ++ cycle ++ placement ++ moduleDep ++ unused

/-! ## `svelte-ignore` comments of the scripts (markup.ignore.script, sec-scriptignorecomment) -/

/-- The warnings that the compiler emits while parsing, which `svelte-ignore` comments do not
    suppress (markup.ignore.parse-warnings). -/
def parseWarning (c : Code) : Bool :=
  c == .svelte_element_invalid_this || c == .script_unknown_attribute

/-- The codes that `svelte-ignore` comments of JavaScript suppress for a diagnostic at `sp`: those
    of the comments that precede the node or an enclosing node (markup.ignore.script,
    `JsStatic.ignores`), and, inside the content of a top-level script, those of the comment that
    ScriptIgnoreComment of the script returns (source.script.svelte-ignore,
    markup.ignore.script-element). -/
def scriptIgnoreCodes (sp : Span) : List String :=
  let codes (data : String) := if isIgnoreComment data then ignoreCodes x.runes data else []
  (x.st.ignores sp).flatMap codes ++
  (x.c.scripts.filter (fun s => s.content.span.contains sp)).flatMap (fun s =>
    (scriptIgnoreComment x.c s).elim [] codes)

/-- Whether a diagnostic is a warning that a `svelte-ignore` comment of JavaScript suppresses
    (`scriptIgnoreCodes`); errors and parse warnings are never suppressed. -/
def suppressed (d : Diagnostic) : Bool :=
  d.severity == .warning && !parseWarning d.code && (x.scriptIgnoreCodes d.span).contains d.code.name

/-- The diagnostics for the name of a class expression at the reference `r`, given the
    diagnostics `ds` of the rules for a context whose references include it: the errors of `ds`
    at its span, or `dollar_prefix_invalid` if there are none (scope.dollar.class-expression). -/
def classNameDiags (ds : List Diagnostic) (r : RefOcc) : List Diagnostic :=
  let es := ds.filter (fun d => d.severity == .error && decide (d.span = r.ref.span))
  if es.isEmpty then [diag .dollar_prefix_invalid r.ref.span] else es

/-- The diagnostics of the groups of rules, in their order: scopes, stores, mode, imports and
    exports, await, runes, assignments and bindings, the template, the warnings, and the rules of
    Annex B (sec-diagnostic-codes). -/
def base : List Diagnostic :=
  x.checkDuplicates ++ x.checkDollarNames ++ x.checkGlobalRefs ++ x.checkArguments ++
  x.checkStores ++ x.checkDollarSnippets ++ x.checkImportsExports ++ x.checkMode ++ x.checkBinds ++
  x.checkAwait ++ x.checkRunes ++ x.checkProps ++ x.checkAssignments ++ x.checkTemplate ++
  x.checkScriptWarnings ++ x.checkNonReactive ++ x.checkLegacy ++ x.checkAttributeDuplicates ++
  x.checkOptionsElement

/-- The mode of the component with the additional reference `r` (DetermineComponentMode,
    sec-determinecomponentmode): the `runes` option if there is one, and otherwise runes mode
    when the component is in runes mode or `r` is a free rune reference (sec-freerunereference). -/
def modeWith (r : RefOcc) : Mode :=
  match effectiveRunes x.syn x.opts x.c with
  | some true => .runes
  | some false => .legacy
  | none => if x.mode == .runes || r.isFreeRune x.syn x.st x.c then .runes else .legacy

/-- The component with the additional reference `r` and the mode that it determines
    (scope.dollar.class-expression: "a reference with that name at that position"). -/
def withRef (r : RefOcc) : Ctx := { x with refs := x.refs ++ [r], mode := x.modeWith r }

/-- scope.dollar.class-expression, in a component: the name of a class expression that starts
    with `$` and does not resolve from the scope that contains it (`classRefs`) gets the errors
    that the rules give to a reference with that name at that position: the errors of `base`
    at its span, for the component with that one additional reference (whose mode
    DetermineComponentMode decides with the reference, `modeWith`); if there are none, the code
    is `dollar_prefix_invalid`. -/
def checkClassNames : List Diagnostic :=
  x.classRefs.flatMap (fun r => classNameDiags (x.withRef r).base r)

end Ctx

/-- The diagnostics of a component (sec-diagnostic-codes): those of the groups of rules
    (`Ctx.base`) and of the names of class expressions (`Ctx.checkClassNames`), without the
    warnings that `svelte-ignore` comments of JavaScript suppress (`Ctx.suppressed`). Every
    condition is decided by a terminating function of the abstract syntax and of the answers of
    the oracles. -/
def check (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component) : List Diagnostic :=
  let x := mkCtx syn st o c
  (x.base ++ x.checkClassNames).filter (!x.suppressed ·)

/-- The compile errors of `check` (sec-diagnostic-codes-compile-errors). -/
def errors (ds : List Diagnostic) : List Diagnostic := ds.filter (·.severity == .error)

/-- The compile warnings of `check`; when there is an error, the reference reports no warnings
    (sec-diagnostic-codes), so the warnings are those of an accepted component. -/
def warnings (ds : List Diagnostic) : List Diagnostic := ds.filter (·.severity == .warning)

end SvelteStatic
