/-
  Annex D.3 (SvelteCore): the JavaScript oracles.

  JavaScript is not formalized. The models take two structures as arguments, which answer every
  question the specification asks about JavaScript text and JavaScript values:

  * `JsSyntax`: the external nonterminals and the static facts of fragments (ECMA-262 parsing and
    scope analysis inside a fragment);
  * `JsOracle V H`: an abstract value domain `V` with an abstract heap `H` and the ECMA-262
    operations the specification refers to (evaluation, Call, ToString, ToBoolean, SameValue,
    ...), generic in the model's monad.

  They are parameters, never axioms: a theorem about a model holds for every oracle (or for every
  oracle that satisfies the hypotheses the theorem states). See
  spec/93-annex-d-formal/03-core.md.
-/
import SvelteCore.Template

namespace SvelteCore

/-! ## Syntax oracle -/

/-- The static facts about JavaScript that the grammar and the static semantics need.

* `external x ts S i` is the end position of the match of the external nonterminal `x` at
  position `i` of the source text `S` with the parse parameter [TS] = `ts`, or `none` if it fails
  (sec-external-nonterminals-conventions: an external either fails or matches `S[i, e)` for
  exactly one `e ≥ i`). Positions are code point offsets.
* `shape f` is the outermost syntactic form of the expression fragment `f` (`ExprShape`);
  `.other` for fragments that are not expressions.
* `declarations f` are the bindings declared inside `f`, with their forms and depths
  (sec-scope-tree item 4, sec-functiondepth, sec-checkdeclaredname), in source order. For a
  pattern, a parameter list or a declaration they are its bound names (ECMA-262 BoundNames)
  followed by the bindings declared in its default values and initializers.
* `references f` are the free references of `f` (`JsReference`, sec-identifier-resolution,
  sec-assignednames), in source order.
* `topLevelAwait f` is whether `f` contains an `AwaitExpression` (or a `for await` statement)
  that is not inside a function of `f` (ContainsTopLevelAwait, sec-containstoplevelawait).
* `topLevel f` are the top-level statements of a program fragment (`TopLevelItem`,
  sec-script-content), in source order. -/
structure JsSyntax where
  external : External → Bool → String → Nat → Option Nat
  shape : Js → ExprShape
  declarations : Js → List JsBinding
  references : Js → List JsReference
  topLevelAwait : Js → Bool
  topLevel : Js → List TopLevelItem

/-- The form of an expression (by `shape`) without the parentheses around it (at most `n` pairs):
    parentheses do not change the value of an expression (ECMA-262, ParenthesizedExpression). -/
def bareShapeN (shape : Js → ExprShape) : Nat → Js → ExprShape
  | 0, e => shape e
  | n + 1, e => match shape e with
    | .paren inner => bareShapeN shape n inner
    | s => s

/-- The form of an expression without the parentheses around it (sec-readcustomelementoption,
    ce.compile.null). An expression has less pairs of parentheses than characters. -/
def JsSyntax.bareShape (syn : JsSyntax) (e : Js) : ExprShape := bareShapeN syn.shape (e.span.stop - e.span.start) e

/-! ## Runtime oracle -/

/-- A location: the identity of one binding of one evaluation of a scope, allocated by the model
    (the variable of a binding, scope.per-instance and scope.resolution, sec-scopes-runtime). A
    function value that the oracle creates refers to the bindings it closes over by location, so
    that a later call reads and writes them through the model, which is how reads of reactive
    bindings are tracked and writes are Set (sec-template-expressions-runtime,
    sec-assignments-runtime). -/
abbrev Loc := Nat

/-- The ECMA-262 language types (ECMA-262 6.1, `Type(v)`, used for example by ToClassValue,
    sec-toclassvalue, and IsThenable, sec-isthenable). -/
inductive JsType where
  | undefined
  | null
  | boolean
  | string
  | symbol
  | number
  | bigint
  | object
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- What the evaluation of JavaScript asks of the model, in the model's monad `m`, for values `V`
    and the oracle's heap `H`:

* `resolve n`: the location of the binding that the free reference `n` denotes at the site of
  the fragment being evaluated (ResolveBinding, sec-resolvebinding), or `none` for a global
  reference (scope.global). The model also resolves store subscriptions `$s`
  (sec-store-subscriptions) and rune names (sec-runes) here, to locations whose reads it defines.
* `read l`, `write l v`: read and assign the binding at `l` (scope.resolution,
  scope.assign.template-runtime). For a reactive binding these are Get and Set (sec-get,
  sec-set).
* `readGlobal n`, `writeGlobal n v`: a global reference, a property of the global object
  (scope.global, scope.hygiene-globals); a missing property throws a `ReferenceError`.
* `hostGet o k`, `hostSet o k v`, `hostCall o this args`: property access and calls on host
  object `o` (a value made by `JsOracle.ofHost`): DOM nodes, events, state proxies, the functions
  of the `svelte` modules, `console`, which the model defines.
* `getHeap`, `setHeap`: the oracle's heap, which the model stores. -/
structure JsHost (m : Type → Type) (V H : Type) where
  resolve : String → Option Loc
  read : Loc → m V
  write : Loc → V → m Unit
  readGlobal : String → m V
  writeGlobal : String → V → m Unit
  hostGet : Nat → String → m V
  hostSet : Nat → String → V → m Unit
  hostCall : Nat → V → List V → m V
  getHeap : m H
  setHeap : H → m Unit

/-- The runtime oracle: an abstract domain `V` of ECMAScript values with a heap `H`, and the
    ECMA-262 operations that the runtime semantics of the specification use. The operations that
    can run user code or throw are generic in the model's monad `m`, which must be able to throw
    a JavaScript value (`MonadExceptOf V m`, the `?` of sec-algorithm-completions); they see the
    model only through a `JsHost`.

* Values: `undefined`, `null`, `ofBool`, `ofString`, `ofNat` (for example the index of an each
  item, sec-each-block-runtime), `ofHost o` (the host object `o`) and `toHost? v` (its inverse),
  `intrinsic n` (the well-known intrinsic `n` of ECMA-262 6.1.7.4, written like `%Array.from%`,
  as EachCollectionToList uses it, sec-eachcollectiontolist).
* Pure tests: `typeOf` (Type), `toBoolean` (ToBoolean), `isStrictlyEqual` (IsStrictlyEqual),
  `sameValue` (SameValue), `sameValueZero` (SameValueZero, sec-eachitemkey), and, given the heap,
  `isCallable` (IsCallable) and `isArray` (IsArray, sec-eachcollectiontolist).
* Evaluation: `evaluate h f` evaluates the expression fragment `f` (Evaluate,
  sec-algorithm-runtime-semantics); `execute h f` evaluates the statement fragment `f`;
  `instantiate h f` returns the value that a function or class declaration `f` binds its name to
  (ECMA-262 InstantiateFunctionObject, ClassDefinitionEvaluation); `bindPattern h p v` destructures
  `v` with the pattern fragment `p` (ECMA-262 BindingInitialization, with default values
  evaluated), returning the bound names with their values in the order of BoundNames;
  `bindParameters h ps args` does the same for a parameter list (snippet parameters,
  sec-rendersnippet).
* Objects: `call h f this args` (Call), `get h v k` (GetV), `set h v k x` (Set with `true`),
  `toStr h v` (ToString, sec-stringifytextvalue), `listFromArrayLike h v` (CreateListFromArrayLike),
  `ownEntries h v` (EnumerableOwnProperties(v, key+value), Clsx, sec-toclassvalue).

  A fragment evaluated with a host resolves its free references with that host's `resolve`; a
  function value created by the evaluation keeps the locations, and a later `call` reads and
  writes them through the host given to `call`. -/
structure JsOracle (V H : Type) where
  undefined : V
  null : V
  ofBool : Bool → V
  ofString : String → V
  ofNat : Nat → V
  ofHost : Nat → V
  toHost? : V → Option Nat
  intrinsic : String → V
  typeOf : V → JsType
  toBoolean : V → Bool
  isStrictlyEqual : V → V → Bool
  sameValue : V → V → Bool
  sameValueZero : V → V → Bool
  isCallable : H → V → Bool
  isArray : H → V → Bool
  evaluate : ∀ {m : Type → Type} [Monad m] [MonadExceptOf V m], JsHost m V H → Js → m V
  execute : ∀ {m : Type → Type} [Monad m] [MonadExceptOf V m], JsHost m V H → Js → m Unit
  instantiate : ∀ {m : Type → Type} [Monad m] [MonadExceptOf V m], JsHost m V H → Js → m V
  bindPattern : ∀ {m : Type → Type} [Monad m] [MonadExceptOf V m],
    JsHost m V H → Js → V → m (List (String × V))
  bindParameters : ∀ {m : Type → Type} [Monad m] [MonadExceptOf V m],
    JsHost m V H → Js → List V → m (List (String × V))
  call : ∀ {m : Type → Type} [Monad m] [MonadExceptOf V m],
    JsHost m V H → V → V → List V → m V
  get : ∀ {m : Type → Type} [Monad m] [MonadExceptOf V m], JsHost m V H → V → String → m V
  set : ∀ {m : Type → Type} [Monad m] [MonadExceptOf V m],
    JsHost m V H → V → String → V → m Unit
  toStr : ∀ {m : Type → Type} [Monad m] [MonadExceptOf V m], JsHost m V H → V → m String
  listFromArrayLike : ∀ {m : Type → Type} [Monad m] [MonadExceptOf V m],
    JsHost m V H → V → m (List V)
  ownEntries : ∀ {m : Type → Type} [Monad m] [MonadExceptOf V m],
    JsHost m V H → V → m (List (String × V))

end SvelteCore
