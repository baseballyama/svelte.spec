/-
  Annex D.3 (SvelteStatic): scopes, bindings and identifier resolution (sec-scopes,
  sec-scope-tree, sec-template-declarations, sec-identifier-resolution).

  A scope is represented by the chain of its frames from the innermost scope to the module scope
  (`Env`, innermost first). Each frame holds the bindings that one scope declares. ResolveBinding
  (sec-resolvebinding) is `resolve`; `Resolves` is its relational form, step by step, and
  `SvelteStatic/Theorems.lean` proves that `resolve` computes exactly `Resolves` and that every
  reference resolves to at most one binding, the one of the innermost scope that declares it.
-/
import SvelteStatic.Syntax

namespace SvelteStatic

open SvelteCore

/-- The declaration form of a binding (sec-scopes): the script forms (`var`, `let`, `const`,
    function and class declarations, imports and type-only imports; sec-scope-tree items 1, 2,
    sec-checkdeclaredname step 2), and the forms of the template declarations of
    sec-template-declarations: each context and index, snippet name and parameter, `{@const}`,
    declaration tags with `let` and `const`, the value of `{:then}` and the error of
    `{:catch}`, and `let:` directives (Annex B). -/
inductive BindingForm where
  | var_ | let_ | const_ | function_ | class_ | import_ | typeImport
  | eachItem | eachIndex | snippet | snippetParam | constTag | declLet | declConst
  | thenValue | catchError | letDirective
deriving Repr, DecidableEq, Inhabited

/-- The scopes that the model creates (sec-scope-tree items 1-3, 5): the module scope, the
    instance scope, the template scope (of the root fragment), the scope of another fragment,
    the each scope (scope.each), the snippet scope (scope.snippet), and the scope of a `{:then}`
    or `{:catch}` branch (scope.await). The scopes that ECMA-262 creates inside a fragment are
    the syntax oracle's (sec-annex-d-core-simplifications). -/
inductive ScopeKind where
  | module | instance | template | fragment | each | snippet | awaitBranch | lets
deriving Repr, DecidableEq, Inhabited

/-- A binding (sec-scopes): its name, the span of its declared identifier, its declaration form,
    the kind of the scope that declares it, and, for a variable of a script, the initializer of
    its declarator (`init`, IsStoreSubscription step 5, sec-isstoresubscription; the rune of a
    state or derived variable, sec-state-variables, sec-derived-variables), the module specifier
    of its import (`source`, IsStoreSubscription step 7), and whether its declaration is
    exported (`exported`, sec-script-exports-early-errors). -/
structure Binding where
  name : String
  span : Span
  form : BindingForm
  scope : ScopeKind
  init : Option Js := none
  source : Option String := none
  exported : Bool := false
deriving Repr, DecidableEq, Inhabited

/-- The bindings that one scope declares, in declaration order (sec-scopes, sec-scope-tree). -/
structure Frame where
  kind : ScopeKind
  bindings : List Binding
deriving Repr, BEq, Inhabited

/-- A scope, as the list of the frames of the scope and of its ancestors, innermost first; the
    last frame is the module scope (sec-scope-tree). -/
abbrev Env := List Frame

/-- The binding that a frame declares for `n`: "if scope declares a binding for name, return
    that binding" (ResolveBinding step 1, sec-resolvebinding). When a scope declares a name twice
    the program is rejected (scope.duplicate); the first declaration is taken. -/
def Frame.lookup (fr : Frame) (n : String) : Option Binding :=
  fr.bindings.find? (fun b => b.name == n)

/-- ResolveBinding(name, scope) (sec-resolvebinding): the binding of the innermost scope of the
    chain that declares `n`, or `none` (**unresolved**). -/
def resolve : Env → String → Option Binding
  | [], _ => none
  | fr :: env, n =>
    match fr.lookup n with
    | some b => some b
    | none => resolve env n

/-- ResolveBinding as a relation, step by step (sec-resolvebinding): step 1 (`here`) and step 2
    (`parent`); a name for which no derivation exists is unresolved (step 3). -/
inductive Resolves : Env → String → Binding → Prop where
  | here {fr : Frame} {env : Env} {n : String} {b : Binding} :
      fr.lookup n = some b → Resolves (fr :: env) n b
  | parent {fr : Frame} {env : Env} {n : String} {b : Binding} :
      fr.lookup n = none → Resolves env n b → Resolves (fr :: env) n b

/-- Whether `n` is declared by a scope of the chain (sec-resolvebinding). -/
def declares (env : Env) (n : String) : Bool :=
  env.any (fun fr => fr.bindings.any (fun b => b.name == n))

end SvelteStatic
