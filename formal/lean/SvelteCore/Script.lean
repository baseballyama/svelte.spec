/-
  Annex D.3 (SvelteCore): scripts and their top-level declarations.
  See spec/93-annex-d-formal/03-core.md.
-/
import SvelteCore.Js

namespace SvelteCore

/-- The runes (sec-rune-names, sec-term-rune): `$state`, `$state.raw`, `$state.snapshot`,
    `$state.eager`, `$derived`, `$derived.by`, `$effect`, `$effect.pre`, `$effect.root`,
    `$effect.tracking`, `$effect.pending`, `$props`, `$props.id`, `$bindable`, `$host`,
    `$inspect`, `$inspect().with` and `$inspect.trace`. -/
inductive Rune where
  | state
  | stateRaw
  | stateSnapshot
  | stateEager
  | derived
  | derivedBy
  | effect
  | effectPre
  | effectRoot
  | effectTracking
  | effectPending
  | props
  | propsId
  | bindable
  | host
  | inspect
  | inspectWith
  | inspectTrace
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

namespace Rune

/-- The rune name of a rune, the keypath that GetRuneName returns for it (sec-rune-names,
    sec-getrunename). -/
def name : Rune → String
  | state => "$state"
  | stateRaw => "$state.raw"
  | stateSnapshot => "$state.snapshot"
  | stateEager => "$state.eager"
  | derived => "$derived"
  | derivedBy => "$derived.by"
  | effect => "$effect"
  | effectPre => "$effect.pre"
  | effectRoot => "$effect.root"
  | effectTracking => "$effect.tracking"
  | effectPending => "$effect.pending"
  | props => "$props"
  | propsId => "$props.id"
  | bindable => "$bindable"
  | host => "$host"
  | inspect => "$inspect"
  | inspectWith => "$inspect().with"
  | inspectTrace => "$inspect.trace"

/-- All runes, in the order of the table of sec-rune-names. -/
def all : List Rune :=
  [state, stateRaw, stateSnapshot, stateEager, derived, derivedBy, effect, effectPre, effectRoot,
   effectTracking, effectPending, props, propsId, bindable, host, inspect, inspectWith,
   inspectTrace]

/-- The rune whose rune name is `s`, if any (step 8 of GetRuneName, sec-getrunename). -/
def ofName? (s : String) : Option Rune :=
  all.find? (fun r => r.name == s)

/-- The base rune names: the rune names that are identifiers (sec-rune-names), which are also the
    rune names of FreeRuneReference (sec-freerunereference). -/
def baseNames : List String :=
  ["$state", "$derived", "$effect", "$props", "$bindable", "$inspect", "$host"]

/-- The state creation runes (sec-rune-names). -/
def isStateCreation : Rune → Bool
  | state | stateRaw | derived | derivedBy => true
  | _ => false

end Rune

/-- A static attribute of a top-level `script` or `style` start tag or of a static attribute list
    (sec-script-element): its name (the `ComponentStaticAttributeName` match) and its value,
    absent for a boolean attribute and otherwise the text after quote removal with character
    references decoded. -/
structure StaticAttribute where
  name : String
  value : Option String
  span : Span
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- One declarator of a variable declaration (ECMA-262 `VariableDeclaration` and
    `LexicalBinding`): the binding pattern (`JsKind.pattern`), its bound names in order (ECMA-262
    BoundNames), and the initializer, if any (the "initializer of the declaration" of
    IsStoreSubscriptionCandidate step 4, sec-isstoresubscriptioncandidate; whether it is a rune
    call is GetRuneName of it, sec-getrunename). -/
structure Declarator where
  pattern : Js
  names : List Ident
  init : Option Js
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- The kind of a variable declaration: `var`, `let` or `const` (sec-scopes,
    scope.module-import-conflict). -/
inductive VarKind where
  | var_
  | let_
  | const_
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- An import specifier (ECMA-262 `ImportClause`): a default import, a namespace import, or a
    named import `imported as local`; `typeOnly` for a specifier written `type x`
    (sec-checkdeclaredname step 2, sec-script-imports-early-errors). -/
inductive ImportSpecifier where
  | defaultImport (localName : Ident)
  | namespaceImport (localName : Ident)
  | named (imported : String) (localName : Ident) (typeOnly : Bool)
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- An export specifier `x as n` of `export { ... }` (InstanceExports step 2.d,
    sec-instanceexports): the local name (the module export name when there is a `from` clause)
    and the exported name. -/
structure ExportSpecifier where
  localName : String
  exported : String
  typeOnly : Bool
  span : Span
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- A statement at the top level of a script or a Svelte module, as far as chapters 01-03 need it
    (the top-level declarations of the module and instance scopes, sec-scope-tree; imports,
    sec-script-imports-early-errors, scope.import-hoisting; exports, InstanceExports,
    sec-instanceexports, sec-script-exports-early-errors, sec-component-module-exports; labeled
    statements, sec-unmarked-legacy item 3; rune declarations, sec-isstoresubscriptioncandidate).
    Each item keeps the fragment of the whole statement (`code`). `exported` is true for a
    declaration written after `export`. TypeScript declarations that are erased (`type`,
    `interface`, `declare`, type-only exports) are `typeOnly`. Every other statement is
    `statement`; its declarations at nested levels, its references and its `await` expressions
    are given by the syntax oracle (`JsSyntax`). -/
inductive TopLevelItem where
  | variableDecl (kind : VarKind) (declarators : List Declarator) (exported : Bool) (code : Js)
  | functionDecl (name : Ident) (async : Bool) (generator : Bool) (exported : Bool) (code : Js)
  | classDecl (name : Ident) (exported : Bool) (code : Js)
  | importDecl (source : String) (specifiers : List ImportSpecifier) (typeOnly : Bool) (code : Js)
  | exportNamed (specifiers : List ExportSpecifier) (source : Option String) (code : Js)
  | exportAll (source : String) (exported : Option String) (code : Js)
  | exportDefault (value : Js) (code : Js)
  | labeled (label : String) (body : Js) (code : Js)
  | typeOnly (code : Js)
  | statement (code : Js)
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- A top-level `script` element (sec-script-element): its span, its static attributes in source
    order, its content (the `@Program` match, sec-external-program, `JsKind.program`), and the
    top-level statements of the content in source order. Whether it is the instance script or
    the module script is ScriptElementContext of it (sec-scriptelementcontext). -/
structure Script where
  span : Span
  attributes : List StaticAttribute
  content : Js
  body : List TopLevelItem
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

end SvelteCore
