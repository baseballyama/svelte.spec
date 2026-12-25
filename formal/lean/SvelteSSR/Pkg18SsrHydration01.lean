/-
  Annex D.7 (SvelteSSR), package 18-ssr-hydration-01: the options and the result object of
  `render` (sec-render, sec-render-options, sec-render-result, sec-hydratable-csp).

  `FullApi.lean` models RenderComponent (`Api.renderComponent`) for a rendering that is a
  parameter, `Async` the evaluation of `await` expressions and `FullHydratable.lean` the
  hydratable table and its script. This file puts them together to one `render`:

  * a root component `App`: the props it declares with `$props()`, each with the name of the
    property, a local name and a fallback, with a rest element (or the whole props object), an
    instance script of constants, `await` expressions and calls of `hydratable`, and a template of
    the core language of SvelteRender. A synchronous render leaves the script at its first `await`
    expression, and fails only when the template reads a constant that has no value yet
    (async.ssr.sync-independent-step, async.ssr.sync-invalid). Its instance script also
    reads a counter of its module (`runs`), so two renders of one component can give different
    output: that repeated reads agree is a property of the result object, not of the component;
  * the options `Opts` as the caller gives them: `props`, `idPrefix` and one `csp` option
    whose members are JavaScript values. The checks of `render`, the nonce, the hash and what
    RenderComponent reads (`Opts.api`, `Opts.hydr`) are all functions of it;
  * `render` (sec-render), which throws or creates a render result, and the render result as a
    state machine: `readProp` renders the component when a property is read and keeps the result,
    `thenCall` is the method `then`, and `awaitObj` what `await` does with it.

  Not in the model (Annex D.7 simplifications): the options `context` and `transformError` (the
  second is a field of `SCtx`), `onDestroy` callbacks (`Api.renderComponent` has them), development
  mode, calls of `hydratable` in other components than the root, the identity of the props object,
  and a synchronous read of a component with an `await` expression in the fallback of a prop.
-/
import SvelteSSR.SsrIntRoot
import SvelteSSR.Pkg18SsrHydration01Digest

namespace SvelteSSR.Pkg18SsrHydration01

open SvelteCore SvelteRender SvelteSSR

set_option linter.unusedSectionVars false

/-! ## The root component -/

/-- What the implementation and ECMAScript provide: the abstract operations on values (`S`), the
    `await` expressions (`A`, sec-async-expressions), the hydration markers (`M`), the
    serialization of hydratable values (`Z`, sec-hydratable-serialize), the object with given
    properties (`mkObj`), SHA-256 (`digest`), whether the runtime is in async mode
    (sec-async-enabling), the bound on the nesting of components (sec-annex-d-render-semantics),
    the identifiers that an expression reads (`refs`, sec-async-script-steps), and whether `then`,
    outside async mode, throws the exception of a failed render instead of calling its second
    function with it (`thenThrows`; `await` cannot tell the two apart). -/
structure Host (V K : Type) where
  S : SCtx V
  A : Async.AsyncOracle V
  M : Markers
  Z : Hydratable.Ser V K
  mkObj : List (String × V) → V
  digest : List UInt8 → List UInt8
  asyncMode : Bool
  fuel : Nat
  refs : Js → List String
  thenThrows : Bool

/-- A statement of the instance script of the root (sec-component-instantiation-server): a constant,
    whose initializer may be an `await` expression, or a constant with the result of
    `hydratable(key, () => e)` (sec-hydratable-server). -/
inductive Stm where
  | const (name : String) (e : Js)
  | hydratable (name key : String) (e : Js)

/-- The constant that a statement declares. -/
def Stm.name : Stm → String
  | .const n _ => n
  | .hydratable n _ _ => n

/-- A property of the `$props()` pattern (sec-props-rune): the name of the property of the props
    object, the variable that receives it (`{ key: name = dflt }`), and the fallback expression. -/
structure PropDecl where
  key : String
  name : String
  dflt : Option Js

/-- A root component: the props of its `$props()` pattern (sec-props-rune), the rest element or, without declared props, the identifier that receives the
    whole props object, its script and its template, with the components and snippets it uses. -/
structure App where
  prog : Prog
  props : List PropDecl
  rest : Option String
  script : List Stm
  body : List RNode

variable {V K : Type}

/-- The properties of the props object that the root does not declare (sec-props-rune). -/
def undeclared (a : App) (ps : List (String × V)) : List (String × V) :=
  ps.filter fun p => !(a.props.map (·.key)).contains p.1

/-- The variables of the declared props, in the scope `sc` of what comes before them, for the props
    object with the properties `ps` (sec-props-rune, props.fallback.undefined): the property, unless
    it is absent or undefined; then the value of the fallback expression, which can read the props
    before it, or undefined without one. -/
def rootProps (C : SCtx V) (ps : List (String × V)) : List PropDecl → Scope V → R V (Scope V)
  | [], sc => pure sc
  | d :: ds, sc =>
    match (ps.lookup d.key).filter (fun v => !C.isUndefined v) with
    | some v => rootProps C ps ds ((d.name, .val v) :: sc)
    | none => match d.dflt with
      | some e => do
        let v ← C.eval sc e
        rootProps C ps ds ((d.name, .val v) :: sc)
      | none => rootProps C ps ds ((d.name, .val C.undefined) :: sc)

/-- The scope of the instance script of the root (sec-renderinstance, api.render.props) that
    receives the props object with the properties `ps`: the counter of the module after `w` earlier
    instances, the declared props and the rest element. -/
def rootScope (H : Host V K) (C : SCtx V) (a : App) (ps : List (String × V)) (w : Nat) :
    R V (Scope V) := do
  let s ← rootProps C ps a.props [("runs", .val (C.index (w + 1)))]
  let r : Scope V := match a.rest with
    | some n => [(n, .val (H.mkObj (undeclared a ps)))]
    | none => []
  pure (r ++ s)

/-- The context of a synchronous render (sec-rendercomponent step 6, async.ssr.sync-invalid): an
    `await` expression stops the render with `await_invalid`, which no boundary handles (an
    `Err.model`, which `sNode` never catches); other expressions are evaluated by `S`. -/
def probe (S : SCtx V) (A : Async.AsyncOracle V) : SCtx V :=
  { S with
    eval := fun sc e => if A.isAsync e then throw (.model "await_invalid") else S.eval sc e }

/-- The context of a mode (sec-rendercomponent): `probe` when the result is read, and the context
    in which an `await` expression has the value it settles with when it is awaited. -/
def Host.ctx (H : Host V K) : Api.Mode → SCtx V
  | .sync => probe H.S H.A
  | .async => H.S.awaited H.A

/-- Whether `e` reads one of the names `bl`, and not a variable of the template with that name. -/
def Host.reads (H : Host V K) (bl : List String) (sc : Scope V) (e : Js) : Bool :=
  (H.refs e).any fun n => bl.contains n && (sc.lookup n).isNone

/-- The context of the template (sec-rendercomponent) when the constants `bl` of the script have no
    value yet: an expression that reads one of them stops the render with `await_invalid`
    (async.ssr.sync-invalid). -/
def Host.body (H : Host V K) (m : Api.Mode) (bl : List String) : SCtx V :=
  { H.ctx m with
    eval := fun sc e =>
      if H.reads bl sc e = true then throw (.model "await_invalid") else (H.ctx m).eval sc e }

/-- The instance script of the root (sec-renderinstance): the scope of the template, the
    hydratable table of the render, and the constants that have no value when the template is
    rendered. An awaited render waits for the whole script, and there are none. A synchronous one
    leaves the script at the first `await` expression (sec-async-script-steps,
    async.ssr.sync-independent-step): the constants of that statement and of the later ones have no
    value. Outside async mode, `await` expressions do not compile (`experimental_async`). A call of `hydratable` throws `experimental_async_required` when
    the runtime is not in async mode (sec-hydratable), and `server_context_required` in a
    synchronous render (api.hydratable.server.context). -/
def runScript [DecidableEq K] (H : Host V K) (m : Api.Mode) :
    List Stm → Scope V → Hydratable.Table V K → R V (Scope V × Hydratable.Table V K × List String)
  | [], sc, t => pure (sc, t, [])
  | .const n e :: ss, sc, t =>
    if m = .sync ∧ H.A.isAsync e = true then
      if H.asyncMode = true then pure (sc, t, n :: ss.map Stm.name)
      else throw (.model "experimental_async")
    else do
      let v ← (H.ctx m).eval sc e
      runScript H m ss ((n, .val v) :: sc) t
  | .hydratable n k e :: ss, sc, t =>
    if H.asyncMode = false then throw (.model "experimental_async_required")
    else
      match Hydratable.hydratableSrv H.Z false (match m with | .sync => none | .async => some t) k
          ((H.ctx m).eval sc e) with
      | .ok v t' _ => runScript H m ss ((n, .val v) :: sc) t'
      | .contextRequired => throw (.model "server_context_required")
      | .threw x => throw x
      | .unserializable => throw (.model "the value of hydratable is not serializable")

/-- Whether the fallback of a declared prop is an `await` expression. -/
def App.asyncFallback (H : Host V K) (a : App) : Bool :=
  a.props.any fun d => (d.dflt.map H.A.isAsync).getD false

/-- RenderInstance for the root (sec-renderinstance, sec-rendercomponent step 5): the nodes of the
    body and of the head of the server output (`ssrTree`, sec-ssr-output) and the hydratable
    table, for the props object with the properties `ps`, after `w` earlier instances. A synchronous
    render with an `await` expression in a fallback is not in the model. -/
def runApp [DecidableEq K] (H : Host V K) (a : App) (ps : List (String × V)) (w : Nat)
    (m : Api.Mode) : R V (List (DNode Unit) × List (DNode Unit) × Hydratable.Table V K) :=
  if m = .sync ∧ a.asyncFallback H = true then
    throw (.model "an await expression in the fallback of a prop")
  else do
    let sc ← rootScope H (H.ctx m) a ps w
    let (sc, t, bl) ← runScript H m a.script sc []
    let (b, h) ← ssrTree a.prog (H.body m bl) H.M H.fuel sc a.body
    pure (b, h, t)

/-- The root as the parameter of RenderComponent (`Api.Component`): the HTML of its nodes, without
    `title` and `style` elements of their own. Step 6 of sec-rendercomponent applies when the
    synchronous render reached an `await` expression of the template, or content that reads a
    constant without a value (async.ssr.sync-invalid); a script that is left at an `await`
    expression does not make it fail (async.ssr.sync-independent-step). -/
def component [DecidableEq K] (H : Host V K) (a : App) (ps : List (String × V)) (w : Nat) :
    Api.Component V (Hydratable.Table V K) where
  run m := match runApp H a ps w m with
    | .ok (b, h, t) => .ok { head := [String.ofList (serList h)], body := [String.ofList (serList b)],
                             title := "", styles := [], hydratables := t }
    | .error (.js v) => .error (.user v)
    | .error (.model c) => .error (.svelte c)
  started m := match m, runApp H a ps w m with
    | .sync, .error (.model c) => c == "await_invalid"
    | _, _ => false
  callbacks _ := []

/-! ## Options -/

/-- The `csp` option (sec-render-options): the values of its members, `none` when the object does
    not have the property. -/
structure Csp (V : Type) where
  nonce : Option V := none
  hash : Option V := none

/-- The options of `render` (sec-render-options): the properties of the `props` object, the
    `idPrefix` and the `csp` object, `none` when an option is not given. -/
structure Opts (V : Type) where
  props : Option (List (String × V)) := none
  idPrefix : Option V := none
  csp : Option (Csp V) := none

/-- ToBoolean of a member of an object (ECMA-262 7.1.2): an absent property is undefined. -/
def toBool (S : SCtx V) : Option V → Bool
  | none => false
  | some v => S.truthy v

/-- Whether the `csp` option has a truthy `hash` (sec-render step 2, sec-hydratable-csp). -/
def Opts.hash (S : SCtx V) (o : Opts V) : Bool := toBool S (o.csp.bind (·.hash))

/-- Whether the `csp` option has a truthy `nonce` (sec-render step 2). -/
def Opts.nonceB (S : SCtx V) (o : Opts V) : Bool := toBool S (o.csp.bind (·.nonce))

/-- The nonce of the scripts (sec-hydratable-csp): the String of a truthy `nonce`, and the empty
    String when there is none. -/
def Opts.nonce (S : SCtx V) (o : Opts V) : Str :=
  match o.csp.bind (·.nonce) with
  | some v => if S.truthy v then (match S.text v with | .ok s => s.toList | .error _ => []) else []
  | none => []

/-- The options as RenderComponent reads them (sec-rendercomponent steps 1 and 2). -/
def Opts.api (S : SCtx V) (o : Opts V) : Api.RenderOpts :=
  { idPrefix := o.idPrefix.bind S.string?, cspHash := o.hash S, cspNonce := o.nonceB S }

/-- SerializeHydratables with the attributes and the hash that the `csp` option asks for
    (sec-hydratable-csp). -/
def Opts.hydr (H : Host V K) (o : Opts V) : Api.Hydr (Hydratable.Table V K) :=
  Hydratable.hydrOf H.Z (o.nonce H.S) (o.hash H.S) (cspHash H.digest)

/-- The properties of the props object of the root (sec-rendercomponent step 4). -/
def Opts.propsOf (o : Opts V) : List (String × V) := o.props.getD []

/-! ## The render result -/

/-- The object that awaiting a render result produces (sec-render-result): `html` is what reading
    this property does. -/
structure AObj (V : Type) where
  head : String
  body : String
  html : Except (Api.Exc V) String
  hashes : List String

/-- A render result (sec-render-result): the result of the synchronous render, once a property was
    read, and the outcome of the asynchronous one, once it was awaited. -/
structure RObj (V : Type) where
  sync : Option Api.RenderResult := none
  promise : Option (Except (Api.Exc V) (AObj V)) := none

/-- A call of `render` whose result is in use: the component, the options, the result object and the
    number of instances of the component that were created so far (the counter of its module). -/
structure Session (V : Type) where
  app : App
  opts : Opts V
  obj : RObj V := {}
  runs : Nat

variable [DecidableEq K] (H : Host V K)

/-- RenderComponent(component, options, mode) for the session (sec-rendercomponent), after `w`
    instances. -/
def perform (a : App) (o : Opts V) (w : Nat) (m : Api.Mode) :
    Except (Api.Exc V) Api.RenderResult :=
  (Api.renderComponent (o.hydr H) (component H a o.propsOf w) (o.api H.S) m).1

/-- The number of instances after a RenderComponent: step 1 can throw before the root is
    instantiated (sec-rendercomponent). -/
def nextRuns (o : Opts V) (w : Nat) : Nat :=
  if ((o.api H.S).idPrefix.map Api.hasDashDash).getD false = true then w else w + 1

/-- `render(component, options)` (sec-render) after `w` instances: it throws `invalid_csp` when the
    `csp` option has a truthy `hash` and a truthy `nonce` (step 2), and otherwise returns a new
    render result (step 3); it renders nothing itself. -/
def render (a : App) (o : Opts V) (w : Nat) : Except (Api.Exc V) (Session V) :=
  if o.hash H.S = true ∧ o.nonceB H.S = true then .error (.svelte "invalid_csp")
  else .ok { app := a, opts := o, runs := w }

/-- The properties of a render result whose value is a String (sec-render-result). -/
inductive Key where
  | head
  | body
  | html
deriving Repr, DecidableEq

/-- The value of a property in the result of RenderComponent (sec-render-result): `html` is `body`. -/
def Key.get : Key → Api.RenderResult → String
  | .head, r => r.head
  | .body, r => r.body
  | .html, r => r.body

/-- The result of the synchronous render (sec-render-result): RenderComponent is performed unless a
    previous read succeeded, and its result is kept. -/
def getSync (s : Session V) : Except (Api.Exc V) Api.RenderResult × Session V :=
  match s.obj.sync with
  | some r => (.ok r, s)
  | none =>
    let res := perform H s.app s.opts s.runs .sync
    (res, { s with
      runs := nextRuns H s.opts s.runs
      obj := { s.obj with sync := res.toOption } })

/-- Reading `head`, `body` or `html` of a render result (sec-render-result). -/
def readProp (k : Key) (s : Session V) : Except (Api.Exc V) String × Session V :=
  let (r, s) := getSync H s
  (r.map k.get, s)

/-- The method `then` of a render result (sec-render-result, api.render.thenable): it calls
    `onFulfilled` with an object of the output, or `onRejected` with the exception. When the
    runtime is not in async mode, the output is that of the synchronous render, and the object has
    a property `html`; the exception of a failed render can also be thrown by `then` itself
    (`Host.thenThrows`). In async mode the output is that of the asynchronous render, which is
    performed once, and reading `html` throws `html_deprecated`. -/
def thenCall {α : Type} (onFulfilled : AObj V → α) (onRejected : Api.Exc V → α) (s : Session V) :
    Except (Api.Exc V) α × Session V :=
  let settle : Except (Api.Exc V) (AObj V) → α := fun
    | .ok o => onFulfilled o
    | .error e => onRejected e
  if H.asyncMode = false then
    let (r, s) := getSync H s
    (match r with
      | .ok r => .ok (onFulfilled { head := r.head, body := r.body, html := .ok r.body, hashes := [] })
      | .error e => if H.thenThrows = true then .error e else .ok (onRejected e), s)
  else
    match s.obj.promise with
    | some x => (.ok (settle x), s)
    | none =>
      let x := (perform H s.app s.opts s.runs .async).map fun r =>
        ({ head := r.head, body := r.body, html := .error (.svelte "html_deprecated"),
           hashes := r.hashes } : AObj V)
      (.ok (settle x), { s with
        runs := nextRuns H s.opts s.runs
        obj := { s.obj with promise := some x } })

/-- `await result` (ECMA-262 27.7.5.3, 27.2.1.3.2): the promise of a thenable is settled by calling its
    `then` with the functions that fulfill and reject it, and rejected with what `then` throws. The
    object that a render result gives has no `then`, so the promise is fulfilled with it. -/
def awaitObj (s : Session V) : Except (Api.Exc V) (AObj V) × Session V :=
  let (r, s) := thenCall H .ok .error s
  (match r with
    | .ok x => x
    | .error e => .error e, s)

/-- What a program does with a render result (sec-render-result): it reads one of its properties,
    or awaits it. -/
inductive Op where
  | read (k : Key)
  | await
deriving Repr, DecidableEq

/-- What the program observes: the String of a property, the object, or an exception. -/
inductive Out (V : Type) where
  | str (r : Except (Api.Exc V) String)
  | obj (r : Except (Api.Exc V) (AObj V))

/-- One operation. -/
def step (op : Op) (s : Session V) : Out V × Session V :=
  match op with
  | .read k => let (r, s) := readProp H k s; (.str r, s)
  | .await => let (r, s) := awaitObj H s; (.obj r, s)

/-- A sequence of operations on one render result, with what each of them gives. -/
def steps : List Op → Session V → List (Op × Out V) × Session V
  | [], s => ([], s)
  | op :: ops, s =>
    let (o, s) := step H op s
    let (os, s) := steps ops s
    ((op, o) :: os, s)

end SvelteSSR.Pkg18SsrHydration01
