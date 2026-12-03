/-
  Annex D.3 (SvelteStatic): the inputs of the static semantics besides the abstract syntax.

  * `JsStatic`, a second syntax oracle with the ECMAScript facts that the rune rules need and
    that `SvelteCore.JsSyntax` does not give: the bound names of a pattern, and the syntactic
    context of a free reference (the member accesses and calls it starts, and the parent of the
    outermost one). Like `JsSyntax` it is a parameter of the model, never an axiom, and it has a
    data form (`StaticTable`) for the executable.
  * `CheckOptions`, the compile options that the static semantics reads.
  See spec/93-annex-d-formal/05-static.md (sec-annex-d-static-javascript).
-/
import SvelteCore

namespace SvelteStatic

open SvelteCore

/-- One step outward from a reference (or from the result of the previous step) to its parent,
    after TypeScript-only wrappers are removed (sec-getrunename; the NOTE of sec-rune-names on
    TypeScript): a non-computed member access `.name` (ECMA-262 `MemberExpression` with an
    `IdentifierName` or `PrivateIdentifier` property), a computed member access `[e]`, or a call
    whose callee is the current expression, with, for each argument, whether it is a
    `SpreadElement`, whether the call is optional (`?.()`), and whether an argument contains an
    `await` expression that is not inside a function of the argument (a suspending await,
    sec-async-suspending-positions). -/
inductive RefStep where
  | member (name : String)
  | computed
  | callee (spread : List Bool) (optional : Bool) (awaitInArgs : Bool)
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- The binding target of a `VariableDeclarator`: a `BindingIdentifier`, an
    `ObjectBindingPattern` or an `ArrayBindingPattern` (props.early.identifier,
    props.id.early.placement). -/
inductive DeclTarget where
  | identifier
  | objectPattern
  | arrayPattern
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- The parent of the outermost expression reached by the steps of a `RefSite`, after
    TypeScript-only wrappers are removed:
* `root`: there is none; the outermost expression is the whole fragment (the model knows what
  the fragment is: a template expression, the initializer of a `{@const}` tag, ...).
* `declaratorInit kind target topLevel`: it is the initializer of a `VariableDeclarator` of a
  declaration of kind `kind` with binding target `target`; `topLevel` is whether the declaration
  is not nested in the fragment (the declaration is the fragment, or the declaration of the
  `export` statement that is the fragment), so that its innermost enclosing scope is the scope
  in which the fragment occurs (props.early.placement, props.id.early.placement).
* `classField isStatic computed`: it is the value of a class field (`PropertyDefinition`,
  IsValidStateRunePlacement step 3, sec-isvalidstateruneplacement).
* `assignment op thisMember validKey constructorStatement`: it is the right operand of an
  `AssignmentExpression` with operator `op`; `thisMember` is whether the left operand is a member
  expression whose object is `this`; `validKey` whether its property is a non-computed
  identifier, a private name or a computed `Literal`; `constructorStatement` whether the
  assignment is the expression of an `ExpressionStatement` of the body of a class constructor
  (IsValidStateRunePlacement step 4).
* `expressionStatement firstOfBody`: it is the expression of an `ExpressionStatement`;
  `firstOfBody` is `some g` when that statement is the first statement of the body block of a
  function (declaration, expression, method or arrow function with a block body), `g` being
  whether the function is a generator (effect.placement, inspect.trace.early.placement,
  inspect.trace.early.generator).
* `bindableDefault propsInit`: it is the default value of an `AssignmentPattern`; `propsInit` is
  `some init` when that pattern is the value of a property of an object pattern that is the
  target of a `VariableDeclarator` with the initializer `init`, and `none` otherwise
  (bindable.early.location). This is syntax only: whether `init` is a `$props()` rune call is
  decided by the model (GetRuneName, sec-getrunename, in the scope of the fragment).
* `chain`: it is wrapped by a `ChainExpression` (an optional call, sec-getrunename).
* `argument`: it is an argument of a call (state.rune.missing-parentheses-argument).
* `other`: anything else. -/
inductive RefParent where
  | root
  | declaratorInit (kind : VarKind) (target : DeclTarget) (topLevel : Bool)
  | classField (isStatic : Bool) (computed : Bool)
  | assignment (operator : String) (thisMember : Bool) (validKey : Bool)
      (constructorStatement : Bool)
  | expressionStatement (firstOfBody : Option Bool)
  | bindableDefault (propsInit : Option Js)
  | chain
  | argument
  | other
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- The syntactic context of a free reference: the steps outward from it, as long as the current
    expression is the object of a member access or the callee of a call, and the parent of the
    outermost expression so reached (the rune keypath of sec-getrunename and the placement rules
    of sec-runes-early-errors, sec-state-placement, sec-effects-early-errors,
    sec-props-rune-early-errors, sec-bindable-rune-early-errors, sec-inspect-trace-early-errors;
    the parent of a store subscription for store_rune_conflict, sec-classifydollarreferences
    step g.ii; the member accesses of props.early.illegal-member). For a reference `$s`,
    `storeNameLocal` is whether `s` resolves, at the position of the reference, to a binding
    declared inside the fragment (ECMA-262 scope analysis inside the fragment, for
    store.sub.scoped, ClassifyDollarReferences step e). -/
structure RefSite where
  steps : List RefStep
  parent : RefParent
  storeNameLocal : Bool := false
  /-- Whether the reference is the left-hand side of an assignment with `=`, or is contained in
      it through member expressions only, as the object or as the computed property of each
      member expression of the chain (the references that are not dependencies of a reactive
      statement, sec-legacy-reactive-dependencies). -/
  eqTarget : Bool := false
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- The static facts of `JsStatic`:
* `boundNames f`: ECMA-262 BoundNames of the pattern, parameter list or lexical declaration `f`,
  in source order (the names a context pattern, a snippet parameter list, a `{@const}` pattern or
  a declaration tag declares, sec-template-declarations); for a statement that is an expression
  statement whose expression is an assignment with `=` whose left-hand side is an identifier or a
  destructuring pattern, the identifiers of the left-hand side, not those inside member
  expressions (the candidates of the implicit declarations of a reactive statement,
  sec-legacy-reactive-implicit).
* `site sp`: the context of the free reference whose identifier has the span `sp`.
* `dollarLabels f`: the spans of the statements labelled `$` inside the fragment `f`, other than
  `f` itself (legacy.reactive.invalid-placement).
* `ignores sp`: the data of the JavaScript comments that precede the node with the span `sp`, or
  a node that encloses it inside its fragment, with only white space and other comments in
  between (the comments that markup.ignore.script applies to the node).
* `idStart c`, `idContinue c`: whether the code point `c`, outside ASCII, has the Unicode
  property ID_Start, ID_Continue (the code points that `@UnicodeIDStart` and `@UnicodeIDContinue`
  match, sec-external-unicode). The model decides ASCII itself (`isIdStart`).
* `classNames f`: the names of the class expressions of `f` that do not resolve to a binding
  declared inside `f` from the scope that contains the class expression (ECMA-262 scope analysis
  inside `f`; scope.dollar.class-expression). Whether a name starts with `$`, and its
  resolution in the scopes of the component, are decided by the model.
* `declScope sp`: a number that identifies, within its fragment, the scope that declares the
  binding whose identifier has the span `sp` (ECMA-262 scope analysis; the parameters of a
  function are in a scope of their own, apart from its body, scope.duplicate).
* `arrowBodyAwait f`: for an arrow function `f`, whether its body contains an `await` expression
  that is not inside a function nested in it (bind.early.await, async.enable.illegal-directive).
* `forAwait f`: whether `f` contains a `for await` statement that is not inside a function of
  `f` (source.tla.for-await; a `for await` statement is not an `AwaitExpression`, so
  ContainsTopLevelAwait, `JsSyntax.topLevelAwait`, does not see it, mode.for-await).
* `assignTargets f`: the identifiers, anywhere in `f` (including inside nested functions), that
  are targets of an assignment expression or of an update expression: the identifiers of the
  left-hand side of an assignment expression (with any operator), not those inside member
  expressions; the identifier operand of an update expression, or the root identifier of a member
  expression operand. The left-hand side of a `for`-`in` or `for`-`of` statement is not an
  assignment expression, and a declaration is not an assignment. Each identifier is listed
  whether it is a free reference of `f` or resolves to a binding declared inside `f` (the
  assignments of a reactive statement, sec-legacy-reactive-dependencies, which are matched by
  name, sec-orderreactivestatements).
These are parameters of the model, never axioms. -/
structure JsStatic where
  boundNames : Js → List Ident
  site : Span → RefSite
  dollarLabels : Js → List Span := fun _ => []
  ignores : Span → List String := fun _ => []
  idStart : Nat → Bool := fun _ => true
  idContinue : Nat → Bool := fun _ => true
  classNames : Js → List Ident := fun _ => []
  declScope : Span → Nat := fun _ => 0
  arrowBodyAwait : Js → Bool := fun _ => false
  forAwait : Js → Bool := fun _ => false
  assignTargets : Js → List Ident := fun _ => []

/-- The bound names of one fragment, identified by kind and span (sec-annex-d-static-executable). -/
structure BoundEntry where
  kind : JsKind
  span : Span
  names : List Ident
deriving Repr, BEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- The context of the reference at `span` (sec-annex-d-static-executable). -/
structure SiteEntry where
  span : Span
  site : RefSite
deriving Repr, BEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- The statements labelled `$` inside one fragment (sec-annex-d-static-executable). -/
structure LabelEntry where
  kind : JsKind
  span : Span
  labels : List Span
deriving Repr, BEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- The comments that apply to the node at `span` (sec-annex-d-static-executable). -/
structure IgnoreEntry where
  span : Span
  comments : List String
deriving Repr, BEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- The Unicode properties of one code point outside ASCII (sec-annex-d-static-executable). -/
structure UnicodeEntry where
  code : Nat
  idStart : Bool
  idContinue : Bool
deriving Repr, BEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- The scope of the declaration at `span` (sec-annex-d-static-executable). -/
structure ScopeEntry where
  span : Span
  scope : Nat
deriving Repr, BEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- A fragment, identified by its kind and span (sec-annex-d-static-executable). -/
structure FragKey where
  kind : JsKind
  span : Span
deriving Repr, BEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- `JsStatic` as data, computed outside the model by an ECMAScript parser
    (sec-annex-d-static-executable). -/
structure StaticTable where
  bound : List BoundEntry
  sites : List SiteEntry
  labels : List LabelEntry := []
  ignores : List IgnoreEntry := []
  unicode : List UnicodeEntry := []
  classNames : List BoundEntry := []
  scopes : List ScopeEntry := []
  arrowAwaits : List FragKey := []
  forAwaits : List FragKey := []
  assigns : List BoundEntry := []
deriving Repr, BEq, Inhabited, Lean.ToJson

/-- Reads a table; a field that the input leaves out is empty, so that an input written for fewer
    oracle fields stays valid (sec-annex-d-static-executable). -/
instance : Lean.FromJson StaticTable where
  fromJson? j := do
    let get {α : Type} [Lean.FromJson α] (f : String) : Except String (List α) :=
      match j.getObjVal? f with
      | .ok Lean.Json.null | .error _ => pure []
      | .ok v => Lean.fromJson? v
    return { bound := ← get "bound", sites := ← get "sites", labels := ← get "labels",
             ignores := ← get "ignores", unicode := ← get "unicode",
             classNames := ← get "classNames", scopes := ← get "scopes",
             arrowAwaits := ← get "arrowAwaits", forAwaits := ← get "forAwaits",
             assigns := ← get "assigns" }

/-- The oracle that a table defines (sec-annex-d-static-executable): a fragment that the table
    does not list binds no names, contains no labelled statements, no unresolved class names, no
    `for await` statement, and is not an arrow function with an `await` in its body; a reference
    that it does not list has no steps and the parent `other`; a node that it does not list has
    no comments; a declaration that it does not list is in scope 0; a fragment that it does not
    list has no assignment targets; and a code point that it does not list has neither
    property. -/
def StaticTable.toJsStatic (t : StaticTable) : JsStatic where
  boundNames f := (t.bound.find? (fun e => e.kind == f.kind && e.span == f.span)).elim [] (·.names)
  site sp := (t.sites.find? (fun e => e.span == sp)).elim ⟨[], .other, false, false⟩ (·.site)
  dollarLabels f :=
    (t.labels.find? (fun e => e.kind == f.kind && e.span == f.span)).elim [] (·.labels)
  ignores sp := (t.ignores.find? (fun e => e.span == sp)).elim [] (·.comments)
  idStart c := (t.unicode.find? (·.code == c)).any (·.idStart)
  idContinue c := (t.unicode.find? (·.code == c)).any (·.idContinue)
  classNames f :=
    (t.classNames.find? (fun e => e.kind == f.kind && e.span == f.span)).elim [] (·.names)
  declScope sp := (t.scopes.find? (·.span == sp)).elim 0 (·.scope)
  arrowBodyAwait f := t.arrowAwaits.any (fun e => e.kind == f.kind && e.span == f.span)
  forAwait f := t.forAwaits.any (fun e => e.kind == f.kind && e.span == f.span)
  assignTargets f :=
    (t.assigns.find? (fun e => e.kind == f.kind && e.span == f.span)).elim [] (·.names)

/-- The compile options that the static semantics reads (sec-compile-options): `runes`
    (sec-resolvecomponentoptions step 4, before `<svelte:options>` is applied), `customElement`
    (host.early.placement), and `experimental.async` (sec-async-enabling). -/
structure CheckOptions where
  runes : Option Bool := none
  customElement : Bool := false
  experimentalAsync : Bool := false
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

end SvelteStatic
