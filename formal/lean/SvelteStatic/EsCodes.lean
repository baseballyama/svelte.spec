/-
  Annex D.5 (SvelteStatic): the compile codes that depend on the inside of JavaScript functions
  and classes, decided over the ECMAScript syntax trees of the fragments and their scope analysis
  (`SvelteStatic/EsScope.lean`): `state_referenced_locally` (sec-state-warnings,
  derived.referenced-locally, props.warn.referenced-locally), `perf_avoid_inline_class` and
  `perf_avoid_nested_class` (sec-state-fields-warnings), `duplicate_class_field`,
  `state_field_duplicate` and `state_field_invalid_assignment` (sec-state-fields,
  sec-checkduplicateclassmembers), and the static semantics of Svelte modules
  (sec-svelte-modules-early-errors: `store_invalid_subscription_module`,
  `global_reference_invalid`, `state_invalid_export`, `derived_invalid_export`,
  `invalid_arguments_usage`, and the rules above, which apply to Svelte modules too).
  See spec/93-annex-d-formal/05-static.md (sec-annex-d-static-es).
-/
import SvelteStatic.EsScope
import SvelteStatic.Checks

namespace SvelteStatic

open SvelteCore

namespace Es

/-- The codes of this file (Annex C, sec-diagnostics-catalogue-compile-errors,
    sec-diagnostics-catalogue-compile-warnings). -/
inductive ECode where
  | state_referenced_locally
  | perf_avoid_inline_class
  | perf_avoid_nested_class
  | duplicate_class_field
  | state_field_duplicate
  | state_field_invalid_assignment
  | store_invalid_subscription_module
  | global_reference_invalid
  | state_invalid_export
  | derived_invalid_export
  | invalid_arguments_usage
  | import_svelte_internal_forbidden
  | runes_mode_invalid_import
  | dollar_binding_invalid
  | dollar_prefix_invalid
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- The severity of a code (sec-diagnostics-catalogue). -/
def ECode.severity : ECode → Severity
  | .state_referenced_locally | .perf_avoid_inline_class | .perf_avoid_nested_class => .warning
  | _ => .error

/-- The name of a code as Annex C writes it (sec-diagnostics-catalogue). -/
def ECode.name (c : ECode) : String :=
  match Lean.toJson c with
  | .str s => s
  | _ => ""

/-- A diagnostic of this file: a code and the span of the node it is reported for. -/
structure EDiag where
  code : ECode
  sp : Span
deriving Repr, BEq, Inhabited

/-- The JSON form of a diagnostic, as `check` writes it. (sec-annex-d-core-executable) -/
def EDiag.toJson (d : EDiag) : Lean.Json :=
  Lean.Json.mkObj [("code", Lean.Json.str d.code.name),
    ("severity", Lean.toJson d.code.severity), ("span", Lean.toJson d.sp)]

/-- Where a group of the analysis is (sec-functiondepth, sec-state-fields-warnings): the module
    script of a component, its instance script, its template, or a Svelte module; and, for the
    performance warnings, a reactive statement of the instance script
    (sec-legacy-reactive-declarations). -/
inductive Place where
  | moduleScript
  | instanceScript
  | template
  | svelteModule
  | reactiveStatement
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-! ## Runes in the syntax tree -/

/-- The rune of a call expression from its callee (GetRuneName, sec-getrunename, for the
    identifiers `$state`, `$derived`, `$props`, `$bindable`, `$inspect` and the member expressions
    `$state.raw`, `$derived.by`), reading the syntax tree. A name that starts with `$` cannot be
    declared in runes mode (scope.dollar.runes-declarations), so in runes mode such a callee is a
    free reference and GetRuneName returns its keypath. -/
def calleeRune : Es → Option Rune
  | .ident "$state" _ => some .state
  | .ident "$derived" _ => some .derived
  | .ident "$props" _ => some .props
  | .ident "$bindable" _ => some .bindable
  | .ident "$inspect" _ => some .inspect
  | .member (.ident "$state" _) [] (.name "raw") _ => some .stateRaw
  | .member (.ident "$derived" _) [] (.name "by") _ => some .derivedBy
  | _ => none

/-- The rune of a rune call, and its arguments. (sec-getrunename) -/
def runeCall : Es → Option (Rune × List Es)
  | .call callee args _ _ => (calleeRune callee).map (·, args)
  | _ => none

/-- The rune of the initializer of a declarator (sec-state-variables). -/
def initRune (init : List Es) : Option (Rune × List Es) :=
  match init with
  | [e] => runeCall e
  | _ => none

/-- The name of the callee of `runeCall`: that of the identifier at its root. -/
def calleeName : Es → String
  | .ident n _ => n
  | .member (.ident n _) _ _ _ => n
  | _ => ""

/-- The rune of the initializer of a declaration (sec-state-variables), if the name of the rune
    resolves to no declaration there (state.rune.shadowed, sec-getrunename). -/
def declRune (ds : List Decl) (d : Decl) : Option (Rune × List Es) :=
  match d.init with
  | [.call callee args o sp] =>
    if (resolveIn ds d.ctx.chain (calleeName callee)).isNone then runeCall (.call callee args o sp)
    else none
  | _ => none

/-! ## IsStaticallyNonProxyable -/

/-- IsStaticallyNonProxyable(expression, null) (sec-isstaticallynonproxyable steps 1-3, 5). -/
def nonProxyableShape : Es → Bool
  | .lit .. => true
  | .node t _ _ => t == "TemplateLiteral" || t == "UnaryExpression" || t == "BinaryExpression"
  | .func .expression .. | .func .arrow .. => true
  | .ident "undefined" _ => true
  | _ => false

/-- IsStaticallyNonProxyable(expression, scope) (sec-isstaticallynonproxyable): step 4 follows
    an identifier to the initializer of its binding when the binding is never reassigned and its
    initial value is an expression (`reassignedDecl` says whether a declaration is reassigned). -/
def nonProxyable (ds : List Decl) (reassignedDecl : Decl → Bool) (c : Ctx) : Es → Bool
  | .ident n sp =>
    nonProxyableShape (.ident n sp) ||
    (match resolveIn ds c.chain n with
     | some d =>
       (d.form == .var_ || d.form == .let_ || d.form == .const_) && !reassignedDecl d &&
         (match d.init with
          | [e] => nonProxyableShape e
          | _ => false)
     | none => false)
  | e => nonProxyableShape e

/-! ## state_referenced_locally (sec-state-warnings) -/

/-- Whether a declaration is a binding that `state_referenced_locally` applies to
    (state.warn.referenced-locally, state.warn.referenced-locally-object,
    derived.referenced-locally, props.warn.referenced-locally): a locally referenceable state
    variable (reassigned, or with exactly one argument that is not a spread element and is
    statically non-proxyable), a raw state variable, a derived, or a non-bindable prop, the rest
    binding or the identifier form of a props declaration. -/
def locallyReferenceable (ds : List Decl) (reassignedDecl : Decl → Bool) (d : Decl) : Bool :=
  match declRune ds d with
  | some (.state, args) => reassignedDecl d ||
    (match args with
     | [a] => (match a with | .rest .. => false | _ => true) && nonProxyable ds reassignedDecl d.ctx a
     | _ => false)
  | some (.stateRaw, _) => true
  | some (.derived, _) | some (.derivedBy, _) => true
  | some (.props, _) => true
  | _ => false

/-- The closest enclosing function of a context (state.warn.referenced-locally,
    derived.referenced-locally): the innermost function that contains it syntactically, its
    parameters included (a class static block or a class body is not a function), identified by
    its span and its nesting level; `none` for the top level of the script, which counts as one
    function. -/
def closestFn (c : Ctx) : Option (Span × Nat) := c.encl.head?.map (·.sp, c.encl.length)

/-- Whether a reference reads its binding (state.warn.referenced-locally: "it is not the left
    operand of an assignment nor the operand of an update expression", sec-assignments): it is
    not the operand of an update expression or the target of a compound assignment, and not the
    whole left operand of an assignment with `=`. An identifier inside a destructuring pattern
    that is assigned to, and the left-hand side of a `for`-`in` or `for`-`of` statement, are not
    the left operand of an assignment expression, so they count as reads. The local name of an
    export specifier does not (the reference implementation does not warn; the requirement does
    not say, sec-annex-d-static-es-simplifications). -/
def Ref.reads (r : Ref) : Bool :=
  !(r.role == .update || (r.role == .assign && !r.pat && !r.head) ||
    (r.role == .read && r.head))

/-- state.warn.referenced-locally, state.warn.referenced-locally-closure,
    state.warn.referenced-locally-object, state.warn.referenced-locally-inspect,
    derived.referenced-locally, props.warn.referenced-locally,
    props.warn.referenced-locally-inspect: in runes mode, a reference of a script that reads a
    locally referenceable binding (its role is not that of the target of an assignment or update,
    sec-assignments, `Ref.reads`), that is not inside the arguments of `$derived(...)` or
    `$inspect(...)`, not inside a fallback of a props declaration, and whose closest enclosing
    function is that of the declaration. The bindings of a props declaration are those that are
    not bindable. -/
def refWarns (ds : List Decl) (reassignedDecl : Decl → Bool) (r : Ref) : Bool :=
  if !r.reads || r.ctx.inRuneArg ds || r.ctx.propsDefault then false
  else
  match r.resolved ds with
  | none => false
  | some d =>
    decide (closestFn r.ctx = closestFn d.ctx) && locallyReferenceable ds reassignedDecl d &&
      !d.ctx.bindable

/-- `state_referenced_locally` for the items of a group: one warning for each reference for which
    `refWarns` holds. (state.warn.referenced-locally) -/
def referencedLocally (A : List Item) (reassignedDecl : Decl → Bool) : List EDiag :=
  ((refs A).filter (refWarns (decls A) reassignedDecl)).map (fun r =>
    ⟨.state_referenced_locally, r.sp⟩)

/-- `referencedLocally` for a group of the template: the references in a function. A reference
    outside any function causes no warning (state.warn.referenced-locally-closure) but by the rule
    of declaration tags (`declTagDiags`). -/
def referencedInFunctions (A : List Item) (reassignedDecl : Decl → Bool) : List EDiag :=
  ((refs A).filter (fun r => (closestFn r.ctx).isSome && refWarns (decls A) reassignedDecl r)).map
    (fun r => ⟨.state_referenced_locally, r.sp⟩)

/-! ## Classes (sec-state-fields) -/

/-- The key of a public member with the name `n`: `n`, with `\` before a name that begins with `#`, `@`
    or `\`, so that it is neither the key of a private member nor that of a static method
    (state.field.duplicate-member-distinct-names). -/
def publicName (n : String) : String :=
  match n.toList with
  | '#' :: _ | '@' :: _ | '\\' :: _ => "\\" ++ n
  | _ => n

/-- The key of a member by its name (sec-state-field-declarations): `publicName` of the identifier
    name or of the String value of a literal, and `#` and the name of a private member; none for a
    computed key that is not a literal. Different names have different keys (`Pkg04State04.fieldName_eq_iff`). -/
def Key.fieldName : Key → Option String
  | .privateName n => some ("#" ++ n)
  | .name n | .literal n => some (publicName n)
  | .computed => none

/-- Whether an expression is `this` (ECMA-262 `ThisExpression`). -/
def isThis : Es → Bool
  | .leaf "ThisExpression" _ => true
  | _ => false

/-- Whether a call is a rune call of a state creation rune (sec-rune-names). -/
def isStateCreationCall (e : Es) : Bool :=
  match runeCall e with
  | some (r, _) => r.isStateCreation
  | none => false

/-- The state field declarations of a class body (sec-state-field-declarations item 1): the
    class fields that are not static and not computed, whose value is a rune call of a state
    creation rune; each with its name and span. -/
def bodyStateFields (members : List Es) : List (String × Span) :=
  members.filterMap fun
    | .field false k [] [v] sp =>
      if isStateCreationCall v then k.fieldName.map (·, sp) else none
    | _ => none

/-- The parameters of the constructor of a class body (the `MethodDefinition` of kind
    `"constructor"`), if any. (sec-state-field-declarations item 2) -/
def constructorParams (members : List Es) : List Es :=
  (members.findSome? fun
    | .method .constructor _ _ _ (.func _ _ ps _ _ _) _ => some ps
    | _ => none).getD []

/-- The body of the constructor of a class body (the `MethodDefinition` of kind
    `"constructor"`), if any. (sec-state-field-declarations item 2) -/
def constructorBody (members : List Es) : List Es :=
  (members.findSome? fun
    | .method .constructor _ _ _ (.func _ _ _ body _ _) _ => some body
    | _ => none).getD []

/-- The target name of an assignment to `this.n`, `this.#n` or `this[literal]`. (sec-state-field-declarations item 2) -/
def thisMemberName : Es → Option String
  | .member o _ k _ => if isThis o then k.fieldName else none
  | _ => none

/-- A state field declaration in a statement of the constructor body
    (sec-state-field-declarations item 2): an expression statement whose expression is an
    assignment with `=` to `this.n`, `this.#n` or `this[literal]` whose right operand is a rune
    call of a state creation rune. -/
def ctorStateField : Es → Option (String × Span)
  | .node "ExpressionStatement" [.assign "=" t v sp] _ =>
    if isStateCreationCall v then (thisMemberName t).map (·, sp) else none
  | _ => none

/-- The state field declarations in the constructor body, with the index of their statement. (sec-state-field-declarations item 2) -/
def ctorStateFields (body : List Es) : List (Nat × String × Span) :=
  body.zipIdx.filterMap fun (s, i) => (ctorStateField s).map (fun (n, sp) => (i, n, sp))

mutual

/-- The names of `this` members that are targets of assignment or update expressions in a node,
    not inside nested functions, nor in the initializers and static blocks of a nested class, which
    have another `this` (state.field.invalid-assignment,
    state.field.assignment-in-nested-function). -/
def thisTargets : Es → List (String × Span)
  | .assign _ t v sp => ((thisMemberName t).map (·, sp)).toList ++ thisTargets t ++ thisTargets v
  | .update t sp => ((thisMemberName t).map (·, sp)).toList ++ thisTargets t
  | .func .. | .staticBlock .. => []
  | .cls _ _ sup ms _ => thisTargetsList sup ++ thisTargetsList ms
  | .ident .. | .leaf .. | .lit .. | .importDecl .. => []
  | .node _ ks _ | .exportNamed ks _ | .block ks _ | .objectPat ks _ | .arrayPat ks _
    => thisTargetsList ks
  | .call f as _ _ | .new f as _ => thisTargets f ++ thisTargetsList as
  | .member o p _ _ => thisTargets o ++ thisTargetsList p
  | .await a _ | .rest a _ => thisTargets a
  | .field _ _ ke _ _ => thisTargetsList ke
  | .method _ _ _ ke _ _ => thisTargetsList ke
  | .property ke v _ => thisTargetsList ke ++ thisTargets v
  | .defaultVal t v _ => thisTargets t ++ thisTargets v
  | .varDecl _ ds _ => thisTargetsList ds
  | .declarator t i _ => thisTargets t ++ thisTargetsList i
  | .forStmt h b _ => thisTargetsList h ++ thisTargets b
  | .forInOf _ l r b _ => thisTargets l ++ thisTargets r ++ thisTargets b
  | .catchClause p b _ => thisTargetsList p ++ thisTargetsList b
  | .switchStmt d cs _ => thisTargets d ++ thisTargetsList cs
  | .labeled _ b _ => thisTargets b

/-- `thisTargets` of a list of nodes. (state.field.invalid-assignment) -/
def thisTargetsList : List Es → List (String × Span)
  | [] => []
  | e :: es => thisTargets e ++ thisTargetsList es

end

/-- The entries of CheckDuplicateClassMembers (sec-checkduplicateclassmembers): a key and the
    list of kinds recorded for it. -/
abbrev Kinds := List (String × List String)

/-- CheckStateFieldMember(kinds, n) (sec-checkduplicateclassmembers): whether it throws. -/
def checkStateFieldMember (kinds : Kinds) (n : String) : Bool :=
  match kinds.lookup n with
  | some l => l != ["field"]
  | none => false

/-- The name of a method kind as CheckDuplicateClassMembers records it. (sec-checkduplicateclassmembers) -/
def MethodKind.str : MethodKind → String
  | .method => "method"
  | .get => "get"
  | .set => "set"
  | .constructor => "constructor"

/-- Replaces the entry of `k` in `kinds` (sec-checkduplicateclassmembers step 2.b). -/
def setKinds (kinds : Kinds) (k : String) (l : List String) : Kinds :=
  if (kinds.lookup k).isSome then kinds.map (fun (k', l') => if k' == k then (k', l) else (k', l'))
  else kinds ++ [(k, l)]

/-- Step 2 of CheckDuplicateClassMembers(C) (sec-checkduplicateclassmembers): the scan of the
    class body in source order; `true` when it throws `duplicate_class_field`. Returns the final
    kinds otherwise. -/
def scanMembers : Kinds → List Es → Except Unit Kinds
  | kinds, [] => .ok kinds
  | kinds, .field false k [] v _ :: ms =>
    match k.fieldName with
    | none => scanMembers kinds ms
    | some n =>
      -- step 2.a.i: a state field declaration
      let isState := match v with | [x] => isStateCreationCall x | _ => false
      if isState && checkStateFieldMember kinds n then .error ()
      -- step 2.a.iii
      else if (kinds.lookup n).isSome then .error ()
      -- step 2.a.iv
      else scanMembers (kinds ++ [(n, [if v.isEmpty then "field" else "assigned"])]) ms
  | kinds, .method mk st k [] _ _ :: ms =>
    if mk == .constructor then scanMembers kinds ms else
    match k.fieldName with
    | none => scanMembers kinds ms
    | some n =>
      let key := if st then "@" ++ n else n
      match kinds.lookup key with
      | none => scanMembers (kinds ++ [(key, [mk.str])]) ms
      | some l =>
        if l.contains mk.str || l.contains "field" || l.contains "assigned" then .error ()
        else if (mk == .get && l == ["set"]) || (mk == .set && l == ["get"]) ||
            mk == .method then scanMembers (setKinds kinds key (l ++ [mk.str])) ms
        else .error ()
  | kinds, _ :: ms => scanMembers kinds ms

/-- CheckDuplicateClassMembers(C) (sec-checkduplicateclassmembers): whether it throws
    `duplicate_class_field` (steps 2 and 3). -/
def duplicateMembers (members : List Es) : Bool :=
  match scanMembers [] members with
  | .error () => true
  | .ok kinds => (ctorStateFields (constructorBody members)).any (fun (_, n, _) =>
      checkStateFieldMember kinds n)

/-- The state field declarations of a class, in the body and in the constructor
    (sec-state-field-declarations). -/
def stateFields (members : List Es) : List (String × Span) :=
  bodyStateFields members ++ (ctorStateFields (constructorBody members)).map (·.2)

/-- state.field.duplicate: two state field declarations with the same name. -/
def stateFieldDuplicate (members : List Es) : Bool :=
  let fs := (stateFields members).map (·.1)
  fs.zipIdx.any (fun (n, i) => (fs.take i).contains n)

/-- state.field.invalid-assignment: an assignment or update of `this.n` in the parameters of the
    constructor or in a statement of its body before the constructor's state field declaration of
    `n`, not inside a nested function;
    state.field.invalid-assignment-field: a non-static computed class field with a literal key
    and an initializer that precedes the state field declaration of the same name. -/
def stateFieldInvalidAssignment (members : List Es) : Bool :=
  let body := constructorBody members
  let decls := ctorStateFields body
  let early := decls.any (fun (i, n, _) =>
    (thisTargetsList (constructorParams members ++ body.take i)).any (fun (m, _) => m == n))
  let fields := members.filterMap fun
    | .field false (.literal n) (_ :: _) (_ :: _) sp => some (publicName n, sp)
    | _ => none
  let computedEarly := (stateFields members).any (fun (n, dsp) =>
    fields.any (fun (m, fsp) => m == n && fsp.start < dsp.start))
  early || computedEarly

/-- The class rules (sec-state-fields-early-errors, sec-state-fields-duplicate-members) for one
    class, in runes mode and in Svelte modules. -/
def classDiags (members : List Es) (sp : Span) : List EDiag :=
  (if duplicateMembers members then [⟨.duplicate_class_field, sp⟩] else []) ++
  (if stateFieldDuplicate members then [⟨.state_field_duplicate, sp⟩] else []) ++
  (if stateFieldInvalidAssignment members then [⟨.state_field_invalid_assignment, sp⟩] else [])

/-! ## Performance warnings (sec-state-fields-warnings) -/

/-- The function depth of sec-state-fields-warnings of a context: the enclosing function bodies,
    without the arrow functions whose body is an expression. -/
def perfDepth (c : Ctx) : Nat := (c.fns.filter (fun f => !f.exprBody)).length

/-- The base function depth of a place (sec-state-fields-warnings): 1 for the instance script
    and the template, 0 for the module script and Svelte modules, and 2 for a reactive statement,
    which is in the instance script and counts itself. -/
def Place.base : Place → Nat
  | .reactiveStatement => 2
  | .instanceScript | .template => 1
  | .moduleScript | .svelteModule => 0

/-- state.perf.inline-class and state.perf.nested-class for the items of a group at `p`: a `new`
    expression of a class expression whose function depth is greater than 0, and a class
    declaration whose function depth is greater than 1 in the instance script, the template
    (whose base depth is that of the instance script) or a Svelte module, or greater than 0 in
    the module script of a component. -/
def perfDiags (p : Place) (A : List Item) : List EDiag :=
  A.filterMap fun
    | .newClass sp c => if p.base + perfDepth c > 0 then some ⟨.perf_avoid_inline_class, sp⟩ else none
    | .classNode true _ sp c =>
      let limit := if p == .moduleScript then 0 else 1
      if p.base + perfDepth c > limit then some ⟨.perf_avoid_nested_class, sp⟩ else none
    | _ => none

/-- Whether a class item of the instance script is inside a reactive statement
    (sec-legacy-reactive-declarations): the scope of one is in its scope chain. -/
def inReactive (p : Place) : Item → Bool
  | .newClass _ c | .classNode _ _ _ c => p == .instanceScript && c.chain.any (·.tag == .reactive)
  | _ => false

/-- The performance warnings of a group: `perfDiags`, where a reactive statement of the instance
    script adds 1 to the function depth of what is in it (sec-state-fields-warnings). -/
def groupPerfDiags (p : Place) (A : List Item) : List EDiag :=
  perfDiags p (A.filter (fun it => !inReactive p it)) ++
    perfDiags .reactiveStatement (A.filter (inReactive p))

/-- The class rules for every class of a group (sec-state-fields: runes mode and Svelte
    modules). -/
def classRules (A : List Item) : List EDiag :=
  A.flatMap fun
    | .classNode _ ms sp _ => classDiags ms sp
    | _ => []

/-! ## Components -/

/-- A group of the analysis with its place. (sec-annex-d-static-es, sec-functiondepth) -/
structure PlacedGroup where
  roots : List Es
  span : Span
  place : Place
deriving Lean.FromJson, Lean.ToJson

/-- Whether a declaration of a script group is reassigned (sec-state-variables: the target of an
    assignment or update expression whose target is the binding itself, or of a `bind:`
    directive, anywhere in the component): for a top-level declaration of a script, the
    component's `reassigned` over all references and bindings (with the export specifiers of the
    instance script in runes mode, state.variable.reassigned-export-specifier); otherwise a
    reference of the group with the role of an assignment or update target that resolves to it. -/
def reassignedIn (x : SvelteStatic.Ctx) (p : Place) (A : List Item) (d : Decl) : Bool :=
  let local_ := (refs A).any (fun r => (r.role == .assign || r.role == .update) &&
    (r.resolved (decls A)).any (fun d' => d'.sp == d.sp))
  let top := if d.scope.tag != .outer then false else
    let fr := if p == .moduleScript then moduleFrame x.c else instanceFrame x.st x.c
    let exportedNames := if p == .instanceScript then x.instItems.flatMap (fun
      | .exportNamed specs none _ => specs.map (·.localName) | _ => []) else []
    (fr.bindings.find? (fun b => b.span == d.sp)).any (fun b =>
      x.reassigned b || exportedNames.contains b.name)
  local_ || top

/-- Whether the reference with the span `sp` is a read that is not inside a nested function
    (decl.warn.referenced-locally), by the reference `rs` of the analysis at that place: a class static
    block is no function, the parameters of a function are inside it, and an identifier in the pattern
    of an assignment is a read (`closestFn`, `Ref.reads`). Without such a reference (`fallback`), by the
    facts of the fragment. -/
def topRead (rs : List Ref) (sp : Span) (fallback : Bool) : Bool :=
  match rs.find? (·.sp == sp) with
  | some r => r.reads && (closestFn r.ctx).isNone
  | none => fallback

/-- decl.warn.referenced-locally: in runes mode, a read of a locally referenceable binding B
    declared by a declaration tag D, not inside a nested function nor inside the argument of a
    `$derived` call, in the initializer of a declaration tag that is a direct child of the
    fragment of D (D included), or in the initializer of a const tag anywhere when D is a direct
    child of the root fragment. `allA` are the items of all groups of the component (for the
    initializer of B and the contexts of the reads). -/
def declTagDiags (x : SvelteStatic.Ctx) (allA : List Item) : List EDiag :=
  if !x.runes then [] else
  let ds := decls allA
  let rs := refs allA
  let runeArgAt (sp : Span) := (rs.find? (·.sp == sp)).any (·.ctx.inRuneArg ds)
  x.visits.flatMap fun v =>
    let tags := v.nodes.filterMap (fun | .declarationTag t => some t | _ => none)
    let isRoot := v.kind == .root
    let bs := (v.env.headD ⟨.template, []⟩).bindings.filter (fun b =>
      (b.form == .declLet || b.form == .declConst) &&
        tags.any (fun t => t.declaration.span.contains b.span))
    bs.flatMap fun b =>
      match ds.find? (·.sp == b.span) with
      | none => []
      | some d =>
        if !locallyReferenceable ds (fun d' => d'.sp == b.span && x.reassigned b) d then [] else
        x.refs.filterMap fun r =>
          let inTag := r.occ.role == .declaration &&
            tags.any (fun t => t.declaration.span == r.occ.js.span)
          let inConst := isRoot && r.occ.role == .constInit
          if (inTag || inConst) && topRead rs r.ref.span (r.ref.depth == 0 && r.ref.role != .assign &&
              r.ref.role != .update) && !runeArgAt r.ref.span && r.binding.any (sameBinding b)
          then some ⟨.state_referenced_locally, r.ref.span⟩ else none

/-- The diagnostics of this file for a component (sec-annex-d-static-es): `state_referenced_locally`
    for the groups of the scripts and the template and the declaration tags, the class rules in runes mode, and the
    performance warnings in either mode. -/
def componentDiags (x : SvelteStatic.Ctx) (gs : List PlacedGroup) : List EDiag :=
  (gs.flatMap fun g =>
    let A := analyze g.roots
    let readRules := if !x.runes then [] else
      if g.place == .template then referencedInFunctions A (reassignedIn x g.place A)
      else referencedLocally A (reassignedIn x g.place A)
    readRules ++ (if x.runes then classRules A else []) ++ groupPerfDiags g.place A) ++
  declTagDiags x (gs.flatMap (fun g => analyze g.roots))

/-! ## Svelte modules (sec-svelte-modules-early-errors) -/

/-- The input of the rules of a Svelte module: the statements of its program and the local names
    of its exported bindings (ECMA-262 ExportedBindings of the exported declarations, the export
    specifiers without a `from` clause, and `export default` of an identifier). -/
structure ModuleInput where
  roots : List Es
  span : Span
  exports : List Ident
deriving Lean.FromJson, Lean.ToJson

/-- source.import.internal-forbidden, source.import.before-after-update (applied to Svelte modules
    by source.module.internal-import): an `import` declaration whose module specifier begins
    with `svelte/internal`, and an `import` declaration from `svelte` with an imported name
    `beforeUpdate` or `afterUpdate` written as an identifier. Import declarations occur only at
    the top level of a module (ECMA-262 ModuleItem). -/
def importDiags (roots : List Es) : List EDiag :=
  roots.flatMap fun
    | .importDecl src _ imported sp =>
      (if src.startsWith "svelte/internal" then [⟨.import_svelte_internal_forbidden, sp⟩] else []) ++
      (if src == "svelte" && (imported.contains "beforeUpdate" || imported.contains "afterUpdate")
       then [⟨.runes_mode_invalid_import, sp⟩] else [])
    | _ => []

/-- FunctionDepth of the declaring scope of a declaration of a Svelte module (sec-functiondepth:
    the module scope has depth 0, and each enclosing function body that is a block statement and
    each class static block adds 1; the declaring scope of a `var` declaration is the nearest
    of them, so no body lies between). -/
def declFunctionDepth (d : Decl) : Nat := (d.ctx.fns.filter (fun x => !x.exprBody)).length

/-- CheckDeclaredName in a Svelte module (sec-checkdeclaredname, scope.dollar.depth,
    scope.dollar.runes-declarations, scope.dollar.params-exempt, scope.dollar.type-import-exempt):
    it is applied to every binding declared by a variable declarator, a function declaration, a
    class declaration or an import at any depth, and to the other bindings whose declaring scope
    has FunctionDepth at most 1 (a `catch` parameter, the name of a function expression); never to
    a parameter or a type-only import. The name of a class expression is not a declaration in
    this sense (scope.dollar.class-expression treats it as a reference). -/
def checkDeclaredName (d : Decl) : Option EDiag :=
  let checked := match d.form with
    | .var_ | .let_ | .const_ | .function_ | .class_ | .import_ => true
    | .catchParameter | .functionName => declFunctionDepth d ≤ 1
    | _ => false
  if !checked then none
  else if d.name == "$" then some ⟨.dollar_binding_invalid, d.sp⟩
  else if d.name.startsWith "$" then some ⟨.dollar_prefix_invalid, d.sp⟩
  else none

/-- The rune names that a reference can be (sec-rune-names, the base names). -/
def isRuneRef (n : String) : Bool := Rune.baseNames.contains n

/-- The rules of a Svelte module (sec-svelte-modules-early-errors, scope.arguments,
    sec-state-fields, sec-state-warnings): a Svelte module is always in runes mode
    (source.module.runes) and its top-level declarations are those of the scope in which its
    program occurs (`outerScope`).
* source.module.store-subscription: a reference `$s`, not a rune name, that is not declared and
  whose `s` is declared at the top level, gives `store_invalid_subscription_module`;
* source.module.dollar-dollar: a free reference to `$` or to a name that starts with `$$`, other
  than `$$props`, `$$restProps` and `$$slots`, gives `global_reference_invalid`;
* source.module.state-invalid-export, source.module.derived-invalid-export: an exported binding
  created by `$state` or `$state.raw` that is reassigned, or by `$derived` or `$derived.by`;
* scope.arguments: a free reference `arguments` not contained in a function declaration or
  function expression (its parameters included);
* source.module.internal-import (`importDiags`) and CheckDeclaredName (`checkDeclaredName`);
* the class rules, the performance warnings and `state_referenced_locally`.
The placement and the arguments of the runes (sec-state, sec-props-rune, ...) are not modelled
(sec-annex-d-static-es-simplifications). -/
def moduleDiags (m : ModuleInput) : List EDiag :=
  let A := analyze m.roots
  let ds := decls A
  let reassignedDecl (d : Decl) := (refs A).any (fun r => (r.role == .assign || r.role == .update) &&
    (r.resolved ds).any (fun d' => d'.sp == d.sp))
  let top (n : String) := ds.any (fun d => d.name == n && d.scope.tag == .outer)
  let refDiags := (refs A).filterMap fun r =>
    if (r.resolved ds).isSome then none
    else if r.name == "arguments" then
      if !r.ctx.encl.any (fun f => !f.arrow) then some ⟨.invalid_arguments_usage, r.sp⟩ else none
    else if r.name == "$" || (r.name.startsWith "$$" && r.name != "$$props" &&
        r.name != "$$restProps" && r.name != "$$slots") then
      some ⟨.global_reference_invalid, r.sp⟩
    else if r.name.startsWith "$" && r.name.length > 1 && !isRuneRef r.name &&
        top (dropChars r.name 1) then some ⟨.store_invalid_subscription_module, r.sp⟩
    else none
  -- scope.dollar.class-expression: in a module, the name of a class expression is an error only
  -- if a reference with that name at that position is an error, with the same code
  let classDiags := A.filterMap fun
    | .classExpr n sp c =>
      if (resolveIn ds c.chain n).isSome then none
      else if n == "$" || (n.startsWith "$$" && n != "$$props" && n != "$$restProps" &&
          n != "$$slots") then some ⟨.global_reference_invalid, sp⟩
      else if n.startsWith "$" && n.length > 1 && !isRuneRef n && top (dropChars n 1) then
        some ⟨.store_invalid_subscription_module, sp⟩
      else none
    | _ => none
  let exportDiags := m.exports.filterMap fun i =>
    match ds.find? (fun d => d.name == i.name && d.scope.tag == .outer) with
    | some d => match initRune d.init with
      | some (.state, _) | some (.stateRaw, _) =>
        if reassignedDecl d then some ⟨.state_invalid_export, i.span⟩ else none
      | some (.derived, _) | some (.derivedBy, _) => some ⟨.derived_invalid_export, i.span⟩
      | _ => none
    | none => none
  refDiags ++ classDiags ++ exportDiags ++ importDiags m.roots ++ ds.filterMap checkDeclaredName ++
    classRules A ++ perfDiags .svelteModule A ++ referencedLocally A reassignedDecl

end Es

end SvelteStatic
