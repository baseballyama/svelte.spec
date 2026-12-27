/-
  Annex D.5 (SvelteStatic), package 04-state-03: the compile-time warnings about state
  (sec-state-warnings, sec-state-fields-warnings, state.variable.reassigned-export-specifier) and the
  assignments that never cause `assignment_value_stale` (sec-state-dev-assignment-value-stale), on
  the ECMAScript syntax trees of the fragments of a Svelte module or of a component.

  A source (`Source`) is a program of Pkg05DerivedEffects01Model.lean (fragments with their scope
  chains; references, declarations and ResolveBinding are those of the library) that also says, for
  a fragment of the template, whether it is the value of a `bind:this` directive outside every
  block and whether it is the value of an event attribute. Pkg04State03Component.lean makes one
  from a component. The performance warnings are `perfDiags` (EsCodes.lean).

  The theorems are in Pkg04State03Warn.lean, Pkg04State03NonReactive.lean and
  Pkg04State03Other.lean.
-/
import SvelteStatic.Pkg04State03Tree

namespace SvelteStatic.Pkg04State03

open SvelteCore SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Pkg05DerivedEffects01

/-! ## Sources -/

/-- A fragment of the template, with what the rules read of its place: `bindThis`, whether it is in
    the value of a `bind:this` directive of an element that is not inside an if, each, await or key
    block (state.warn.non-reactive-update-bind-this); `event`, whether it is the value of an event
    attribute (sec-event-attributes-syntax, state.dev.assignment-value-stale-statement). -/
structure TFrag where
  frag : Frag
  bindThis : Bool := false
  event : Bool := false

/-- A Svelte module or a component (sec-svelte-modules, sec-component-structure): the statements of
    its scripts, the fragments of its template, the effective `runes` option, what
    IsStoreSubscription reads (as in `Prog`), and the initial values of the names that const tags
    declare (`tagInits`: the span of a name and the initializer of its tag;
    sec-isstaticallynonproxyable step 4). -/
structure Source where
  scripts : List Frag
  template : List TFrag := []
  isModule : Bool := false
  runesOption : Option Bool := none
  storeChain : Option (List ScopeId) := none
  storeImports : List Span := []
  rootScope : ScopeId := outerScope
  tagInits : List (Span × Es) := []

/-- Whether a fragment has an `await` expression outside every function
    (sec-containstoplevelawait). -/
def topAwait (f : Frag) : Bool :=
  (occs [] f.root).any (fun q => match q.1 with | .await .. => !q.2.any isFunc | _ => false)

/-- The program of a source: its fragments, scripts first. (sec-annex-d-static-es) -/
def Source.prog (u : Source) : Prog where
  frags := u.scripts ++ u.template.map (·.frag)
  runesOff := u.runesOption == some false
  runesOn := u.runesOption.getD ((u.scripts ++ u.template.map (·.frag)).any
    (fun f => decide (f.place ≠ .moduleScript) && topAwait f))
  storeChain := u.storeChain
  storeImports := u.storeImports
  rootScope := u.rootScope

/-- Whether the source is in runes mode (DetermineComponentMode, sec-determinecomponentmode;
    source.module.runes): a Svelte module always; a component by the option, or, without one, when
    the instance script or the template has a top-level `await` or some reference is a rune
    reference. -/
def Source.runes (u : Source) : Bool :=
  u.isModule ||
  match u.runesOption with
  | some b => b
  | none => u.prog.frags.any (fun f => decide (f.place ≠ .moduleScript) && topAwait f) ||
      u.prog.sites.any u.prog.isRune

/-! ## State variables and reassignment -/

/-- The name of a call `$state(...)` or `$state.raw(...)`, and whether it is `$state.raw`
    (sec-state-variables). -/
def stateCallee : Es → Option (Bool × Span)
  | .ident "$state" s => some (false, s)
  | .member (.ident "$state" s) [] (.name "raw") _ => some (true, s)
  | _ => none

/-- If the initializer of a declarator is a rune call of `$state` or `$state.raw`: whether it is
    `$state.raw`, and the arguments (sec-state-variables). -/
def Source.stateInit (u : Source) : List Es → Option (Bool × List Es)
  | [.call f args _ _] =>
    (stateCallee f).bind (fun q => if u.prog.runeAt q.2 then some (q.1, args) else none)
  | _ => none

/-- Whether an initializer is a rune call of `$props` (sec-props-rune). -/
def Source.propsInit (u : Source) : List Es → Bool
  | [.call (.ident "$props" s) _ _ _] => u.prog.runeAt s
  | _ => false

/-- Whether the reference at the span `s` denotes the binding declared at `b`
    (sec-resolvebinding). -/
def Source.denotes (u : Source) (s b : Span) : Bool :=
  (u.prog.lookup s).any (fun d => decide (d.sp = b))

/-- The identifiers that an assignment or update expression assigns, directly or as an element of a
    destructuring assignment pattern (sec-state-variables: "reassigned"). -/
def writeTargets : Es → List (String × Span)
  | .assign _ t _ _ => boundIds t
  | .update (.ident n s) _ => [(n, s)]
  | _ => []

/-- Whether the binding declared at `b` is named by an export specifier of the instance script of a
    component in runes mode (state.variable.reassigned-export-specifier). -/
def Source.specified (u : Source) (b : Span) : Bool :=
  u.runes && u.scripts.any (fun f => decide (f.place = .instanceScript) &&
    match f.root with
    | .exportNamed ls _ => ls.any (fun
      | .ident n _ => (resolveIn u.prog.decls f.ctx.chain n).any (fun d => decide (d.sp = b))
      | _ => false)
    | _ => false)

/-- Whether the binding declared at `b` is **reassigned** (sec-state-variables): the target of an
    assignment or update expression anywhere in the source, the expression of a `bind:` directive,
    or named by an export specifier of the instance script in runes mode. -/
def Source.reassigned (u : Source) (b : Span) : Bool :=
  u.prog.nodes.any (fun x => (writeTargets x).any (fun q => u.denotes q.2 b)) ||
  u.template.any (fun t => decide (t.frag.role = .bind) &&
    match t.frag.root with
    | .ident _ s => u.denotes s b
    | _ => false) ||
  u.specified b

/-! ## state_referenced_locally -/

/-- The initial value of a declaration: the initializer of its declarator, or of its const tag
    (sec-isstaticallynonproxyable step 4.b). -/
def Source.initOf (u : Source) (d : Decl) : List Es :=
  match d.init with
  | [] => (u.tagInits.lookup d.sp).toList
  | i => i

/-- IsStaticallyNonProxyable(expression, scope) (sec-isstaticallynonproxyable), with
    `nonProxyableShape` for IsStaticallyNonProxyable(expression, null). -/
def Source.nonProxyable (u : Source) (e : Es) : Bool :=
  nonProxyableShape e ||
  match e with
  | .ident _ s => (u.prog.lookup s).any (fun d =>
      (decide (d.form = .var_) || decide (d.form = .let_) || decide (d.form = .const_)) &&
      !u.reassigned d.sp &&
      match u.initOf d with
      | [x] => nonProxyableShape x
      | _ => false)
  | _ => false

/-- Whether a state variable, declared at `b` by a rune call with the arguments `args`, is
    **locally referenceable** (sec-state-warnings). -/
def Source.referenceable (u : Source) (raw : Bool) (args : List Es) (b : Span) : Bool :=
  raw || u.reassigned b ||
  match args with
  | [a] => !isSpreadArg a && u.nonProxyable a
  | _ => false

/-- state.warn.referenced-locally: whether the reference `r` of the fragment `f` causes
    `state_referenced_locally` for a state variable. -/
def Source.warns (u : Source) (f : Frag) (r : SiteRef) : Bool :=
  match u.prog.resolve r with
  | none => false
  | some d =>
    match u.stateInit d.init with
    | none => false
    | some (raw, args) =>
      u.referenceable raw args d.sp && !u.prog.written r.sp && !u.prog.inTrackedArg r.sp &&
        !u.prog.inPropsFallback r.sp &&
        decide ((r.ctx.encl.map (·.sp)).head? = (d.ctx.encl.map (·.sp)).head?) &&
        (!decide (f.place = .template) || decide (r.ctx.encl.length > f.ctx.encl.length) ||
          u.prog.tagReads f d)

/-- `state_referenced_locally` for the state variables of a source (state.warn.referenced-locally). -/
def Source.localDiags (u : Source) : List UDiag :=
  u.prog.frags.flatMap (fun f => f.sites.filterMap (fun r =>
    if u.warns f r then some ⟨.es .state_referenced_locally, r.sp⟩ else none))

/-! ## non_reactive_update -/

/-- Whether a declaration is a **plain variable** at the top level of a script of a component
    (sec-state-warnings: "declared with `let` or `var` without a rune"; the scopes of the scripts
    are the module scope and the instance scope). -/
def Source.plain (u : Source) (d : Decl) : Bool :=
  (decide (d.form = .let_) || decide (d.form = .var_)) &&
  (decide (d.scope = moduleScope) || decide (d.scope = instanceScope)) &&
  (u.stateInit d.init).isNone && !u.prog.isDerivedInit d.init && !u.propsInit d.init

/-- The spans of the identifiers of a tree that are outside every function of the tree
    (state.warn.non-reactive-update: "outside any function"). -/
def outsideIdents (e : Es) : List Span :=
  (occs [] e).filterMap (fun q => match q.1 with
    | .ident _ s => if q.2.any isFunc then none else some s
    | _ => none)

/-- Whether the template references the binding declared at `b` outside every function, other than
    in a `bind:this` directive that is not inside a block (state.warn.non-reactive-update,
    state.warn.non-reactive-update-bind-this, state.warn.non-reactive-update-handler). -/
def Source.inTemplate (u : Source) (b : Span) : Bool :=
  u.template.any (fun t => !t.bindThis && (outsideIdents t.frag.root).any (fun s => u.denotes s b))

/-- `non_reactive_update` (state.warn.non-reactive-update), at the name of the variable. -/
def Source.nonReactiveDiags (u : Source) : List UDiag :=
  u.prog.decls.filterMap (fun d =>
    if u.runes && u.plain d && u.reassigned d.sp && u.inTemplate d.sp then
      some ⟨.base .non_reactive_update, d.sp⟩ else none)

/-! ## Performance warnings -/

/-- Where a fragment is, for the function depth of sec-state-fields-warnings: a statement of the
    instance script labelled `$` is a reactive statement (sec-legacy-reactive-declarations; in runes
    mode it is an error of its own). A statement labelled `$` elsewhere is not one. -/
def perfPlace (f : Frag) : Es.Place :=
  match f.place, f.root with
  | .instanceScript, .labeled true _ _ => .reactiveStatement
  | p, _ => p

/-- The performance warnings of a source (sec-state-fields-warnings): `perfDiags` for each
    fragment at its place. -/
def Source.perfDiags (u : Source) : List UDiag :=
  u.prog.frags.flatMap (fun f => (Es.perfDiags (perfPlace f) f.items).map (fun d => ⟨.es d.code, d.sp⟩))

/-! ## assignment_value_stale -/

/-- An assignment expression whose target is a member expression, as the development build of a
    client component treats it (sec-state-dev-assignment-value-stale): its span, its operator, and
    whether it is exempt (state.dev.assignment-value-stale-statement). -/
structure Assign where
  sp : Span
  op : String
  exempt : Bool
deriving Repr

/-- The position of an assignment that never causes the warning, from its ancestors
    (state.dev.assignment-value-stale-statement): the expression of an expression statement, the body
    of an arrow function that is the value of an event attribute (`event`), or the body of an arrow
    function that is the getter or the setter of a `bind:` directive (`bind`), whose expression is
    then a sequence of the two functions (sec-bind-directive-syntax). -/
def exemptAt (event bind : Bool) : List Es → Bool
  | .node "ExpressionStatement" _ _ :: _ => true
  | [.func .arrow _ _ _ true _] => event
  | [.func .arrow _ _ _ true _, .node "SequenceExpression" _ _] => bind
  | _ => false

/-- The assignments of a fragment whose target is a member expression. -/
def assignsOf (event : Bool) (f : Frag) : List Assign :=
  (occs [] f.root).filterMap (fun q => match q.1 with
    | .assign op (.member ..) _ s => some ⟨s, op, exemptAt event (decide (f.role = .bind)) q.2⟩
    | _ => none)

/-- The assignment expressions of a source. (sec-state-dev-assignment-value-stale) -/
def Source.written (u : Source) : List Assign :=
  u.scripts.flatMap (assignsOf false) ++ u.template.flatMap (fun t => assignsOf t.event t.frag)

/-- The assignments that the `bind:` directives of a source perform themselves, when the element or
    the component changes the value (`bind:value={o.x}`), at the member expression of the
    directive; they never cause the warning (state.dev.assignment-value-stale-statement). -/
def Source.bindWrites (u : Source) : List Assign :=
  u.template.filterMap (fun t => match t.frag.role, t.frag.root with
    | .bind, .member _ _ _ s => some ⟨s, "=", true⟩
    | _, _ => none)

/-- The assignments of a source: those that are written in it and those of its bindings.
    (sec-state-dev-assignment-value-stale) -/
def Source.assigns (u : Source) : List Assign := u.written ++ u.bindWrites

/-- A value at run time, as the comparison of state.dev.assignment-value-stale reads it: a primitive
    (nullish, falsy or truthy), a proxyable object, or the state proxy of the object `i`
    (sec-createstateproxy). -/
inductive Val where
  | nullish
  | falsy
  | truthy
  | obj (i : Nat)
  | proxy (i : Nat)
deriving Repr, DecidableEq, Lean.ToJson, Lean.FromJson

/-- One evaluation of the assignment at the span `sp`: whether the object that is assigned to is a
    state proxy, the value of the property before, and the value of the right operand. -/
structure Exec where
  sp : Span
  inProxy : Bool
  cur : Val
  rhs : Val
deriving Lean.ToJson, Lean.FromJson

/-- The value that a property holds after `v` is assigned to it: a state proxy stores the state
    proxy of a proxyable object (state.proxy.set-deep). -/
def store (inProxy : Bool) : Val → Val
  | .obj i => if inProxy then .proxy i else .obj i
  | v => v

/-- Whether an assignment with a logical operator evaluates its right operand and assigns
    (ECMA-262 AssignmentExpression); `=` always assigns. -/
def assignsWhen (op : String) (cur : Val) : Bool :=
  match op, cur with
  | "=", _ => true
  | "??=", .nullish => true
  | "||=", .nullish | "||=", .falsy => true
  | "&&=", .truthy | "&&=", .obj _ | "&&=", .proxy _ => true
  | _, _ => false

/-- The value of an assignment expression, and the value of the property after it
    (state.proxy.set-assignment-value; ECMA-262 AssignmentExpression), for the operators `=`, `??=`,
    `||=` and `&&=`. A compound operator gives a primitive, which is stored as it is. -/
def evalAssign (op : String) (e : Exec) : Val × Val :=
  if ["=", "&&=", "||=", "??="].contains op then
    if assignsWhen op e.cur then (e.rhs, store e.inProxy e.rhs) else (e.cur, e.cur)
  else (.truthy, .truthy)

/-- Whether a value is a state proxy (sec-createstateproxy). -/
def Val.isProxy : Val → Bool
  | .proxy _ => true
  | _ => false

/-- The comparison of state.dev.assignment-value-stale: the value of the property after the
    assignment is a state proxy other than the value of the expression. -/
def stale (op : String) (e : Exec) : Bool :=
  let (value, after) := evalAssign op e
  after.isProxy && decide (after ≠ value)

/-- The assignments that cause `assignment_value_stale` in a run on the client, in order; `dev` is
    whether the source was compiled in development mode
    (state.dev.assignment-value-stale, state.dev.assignment-value-stale-statement). -/
def Source.staleWarnings (u : Source) (dev : Bool) (run : List Exec) : List Span :=
  run.filterMap (fun e =>
    match u.assigns.find? (fun a => decide (a.sp = e.sp)) with
    | some a => if dev && !a.exempt && stale a.op e then some e.sp else none
    | none => none)

/-! ## The check -/

/-- The test of the input (sec-annex-d-static-es): that of Pkg05DerivedEffects01 (`Prog.ok`: trees of
    the shape of parsed trees, whose spans identify references, declarations and functions), and
    that no declared name and no local name of an export specifier has the span of a reference, and
    no two assignments have the same span; a fragment is not inside a function. -/
def Source.ok (u : Source) : Bool :=
  u.prog.ok &&
  u.prog.sites.all (fun r => !spanIn r.sp (u.prog.decls.map (·.sp))) &&
  u.prog.sites.all (fun r => u.prog.nodes.all (fun
    | .exportNamed ls _ => !spanIn r.sp (identSpans ls)
    | _ => true)) &&
  u.prog.frags.all (fun f => f.ctx.fns.isEmpty) &&
  decide (u.assigns.map (·.sp)).Nodup

/-- The diagnostics of the rules of this package (sec-state-warnings, sec-state-fields-warnings). -/
def Source.diags (u : Source) : List UDiag :=
  u.localDiags ++ u.nonReactiveDiags ++ u.perfDiags

/-- **The check of the package** (sec-state-warnings, sec-state-fields-warnings): the warnings of a
    source whose trees have the shape of parsed trees. -/
def check (u : Source) : Except String (List UDiag) :=
  if u.ok then .ok u.diags else .error "the trees do not have the shape of parsed trees"

/-- A Svelte module as a source (sec-svelte-modules). -/
def moduleSource (roots : List Es) : Source where
  scripts := (moduleProg roots).frags
  isModule := true

end SvelteStatic.Pkg04State03
