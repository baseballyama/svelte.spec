/-
  Annex D.7 (SvelteSSR), package 91-annex-b-legacy-15: the Svelte 4 component API in the server build
  (sec-legacy-component-api-option, sec-asclasscomponent, sec-legacy-modifier-functions).

  The components, the store and RenderInstance are those of package 18-ssr-hydration-02
  (`Pkg18SsrHydration02.lean`): templates, instance scripts, contexts, `transformError`, callbacks,
  hydratable values. This file adds

  * `await p` in the script of the root (`AStmt`), for a promise of the program that settles at some time
    (legacy.api.render.async); the component that such a script stands for once the promises have settled
    is `App.at`, and `waitsFor` is the promise for which the rendering waits;
  * the `csp` option (`renderCsp`, sec-hydratable-csp): RenderComponent with the nonce and the hashes of the
    `script` element of hydratable values;
  * a server on which a program calls `render` of `svelte/server`, the static method `render` of a component
    with `componentApi: 4`, and that of a constructor returned by `asClassComponent`, reads the results, calls
    their `then`, and in which promises settle, in any order (`Op`, `step`, `run`). The log has what the
    program observes;
  * the functions of the server build of `svelte/legacy` (`Export`, legacy.api.server-stubs).

  Simplifications (Annex D.7): when a render waits for a promise, what its script did before is not visible
  until the render goes on; `await` expressions occur in the script of the root only, as `const v = await p`,
  and its template begins with something that reads the value of the first of them, so a synchronous read
  throws `await_invalid`; callbacks of a promise run as soon as it settles, without a microtask in between.
-/
import SvelteSSR.Pkg18SsrHydration02Results
import SvelteSSR.Pkg18SsrHydration01Digest

namespace SvelteSSR.Pkg91AnnexBLegacy15

open SvelteRender.Comp (CMap)
open Pkg18SsrHydration02 (Val Expr Param Stmt Node Frag Comp Cfg World Err DN M)

/-- The state of a render (package 18-ssr-hydration-02). -/
abbrev RSt := Pkg18SsrHydration02.St

/-! ## Components with asynchronous work -/

/-- The outcomes of the promises of the program that have settled. -/
abbrev Store := Nat → Option (Except Val Val)

/-- A statement of the script of the root: one that does not wait, or `const v = await p` for the promise
    `p` of the program (sec-async-script-steps). -/
inductive AStmt where
  | sync (s : Stmt)
  | await (p : Nat)

/-- A root component: its props, script, template and injected style sheet, and whether it is compiled with
    `compatibility.componentApi: 4` (sec-legacy-component-api-option). -/
structure App where
  params : List Param
  script : List AStmt
  body : Frag
  css : Option (Nat × String) := none
  api4 : Bool := false

/-- The error of a synchronous render that reaches asynchronous work (async.ssr.sync-invalid). -/
def awaitInvalid : Val := .err "await_invalid"

/-- What the script does when the promises have settled as in `σ`: an `await` gives the value of the promise
    or throws the reason of its rejection. At a promise that has not settled the script stops; for a
    synchronous render this is the error `await_invalid`. -/
def scriptAt (σ : Store) : List AStmt → List Stmt
  | [] => []
  | .sync s :: ss => s :: scriptAt σ ss
  | .await p :: ss =>
    match σ p with
    | some (.ok v) => .letv (.lit v) :: scriptAt σ ss
    | some (.error e) => [.expr (.fail (.lit e))]
    | none => [.expr (.fail (.lit awaitInvalid))]

/-- The component that the root is when the promises have settled as in `σ`. -/
def App.at (a : App) (σ : Store) : Comp := .mk a.params (scriptAt σ a.script) a.body a.css

/-- The first promise that the script awaits and that has not settled, with the statements before it. A
    rejection ends the script, so the promises after it are not awaited. -/
def firstOpen (σ : Store) : List AStmt → Option (List Stmt × Nat)
  | [] => none
  | .sync s :: ss => (firstOpen σ ss).map fun x => (s :: x.1, x.2)
  | .await p :: ss =>
    match σ p with
    | some (.ok v) => (firstOpen σ ss).map fun x => (.letv (.lit v) :: x.1, x.2)
    | some (.error _) => none
    | none => some ([], p)

/-! ## RenderComponent with the `csp` option -/

/-- The `csp` option (sec-render-options): the values of its members, `none` when the object does not have
    the property. -/
structure Csp where
  nonce : Option Val := none
  hash : Option Val := none

/-- ToBoolean of a member: an absent property is undefined. -/
def toBool (v : Option Val) : Bool := (v.map Val.truthy).getD false

/-- The nonce of the `script` element (sec-hydratable-csp): the String of a truthy `nonce`. -/
def nonceOf (c : Option Csp) : Str :=
  match c.bind (·.nonce) with
  | some v => if v.truthy then v.text.toList else []
  | none => []

/-- Whether hashes are asked for (sec-hydratable-csp). -/
def hashOf (c : Option Csp) : Bool := toBool (c.bind (·.hash))

/-- Whether `render` throws `invalid_csp` (sec-render step 2): both members are truthy. -/
def cspInvalid (c : Option Csp) : Bool := hashOf c && toBool (c.bind (·.nonce))

/-- The options of `render` of `svelte/server` that this file models (sec-render-options). -/
structure ROpts where
  props : Option (List (String × Val)) := none
  context : Option (CMap String Val) := none
  csp : Option Csp := none
  transformError : Option (Val → Except Val Val) := none

/-- What the implementation provides: the serialization of hydratable values (sec-hydratable-serialize),
    SHA-256, whether the runtime is in async mode (sec-async-runtime-mode), the bound of
    sec-server-bind-rerender, and whether, outside async mode, `then` throws the exception of a failed render
    instead of calling its second function (the document does not say). -/
structure Host where
  Z : Hydratable.Ser Val String
  digest : List UInt8 → List UInt8
  asyncMode : Bool
  fuel : Nat
  thenThrows : Bool

/-- The configuration of a render (sec-rendercomponent): the `transformError` option of the caller, and the
    mode. -/
def Host.cfg (H : Host) (o : ROpts) (m : Api.Mode) : Cfg :=
  { Z := H.Z, tf := o.transformError, mode := m, asyncMode := H.asyncMode, fuel := H.fuel,
    abortFirst := H.asyncMode }

/-- The options that RenderInstance reads: the props, and whether there is a `context`. -/
def ROpts.base (o : ROpts) : Pkg18SsrHydration02.Opts :=
  { props := o.props.getD [], context := o.context.isSome }

/-- The world of a render: the variables of the modules, and the `Map` of the `context` option. -/
def ROpts.world (o : ROpts) (w : World) : World := { w with context := o.context.getD [] }

/-- The result of RenderComponent (sec-rendercomponent step 14). -/
structure RenderOut where
  head : String
  body : String
  hashes : List String
deriving Repr, DecidableEq

/-- SerializeHydratables with the `csp` option (sec-serializehydratables, sec-hydratable-csp): the `script`
    element, if any, and the hashes. -/
def cspScript (H : Host) (m : Api.Mode) (c : Option Csp) (s : RSt) :
    Except Err (Option DN × List String) :=
  if m = .async then
    match (Hydratable.serializeHydratables H.Z (nonceOf c) (hashOf c) s.hydr).2 with
    | .ok none => .ok (none, [])
    | .ok (some el) => .ok (some el, if hashOf c = true then
        [Pkg18SsrHydration01.cspHash H.digest (String.ofList (Hydratable.scriptText H.Z s.hydr))] else [])
    | .error c => .error (.user (.err c))
  else .ok (none, [])

/-- Steps 5 to 7 and 12 to 14 of RenderComponent (sec-rendercomponent). -/
def completionCsp (H : Host) (o : ROpts) (m : Api.Mode) (c : Comp) (w : World) :
    Except Err RenderOut × RSt :=
  match Pkg18SsrHydration02.content (H.cfg o m) o.base c (o.world w) with
  | (.ok out, s) =>
    (match cspScript H m o.csp s with
      | .ok sc => .ok { head := String.ofList (serList (Pkg18SsrHydration02.headNodes sc.1 out s.styles)),
                        body := String.ofList (serList out.main), hashes := sc.2 }
      | .error e => .error e, s)
  | (.error e, s) => (.error e, s)

/-- RenderComponent(component, options, mode) (sec-rendercomponent) with all of `ROpts`: the result or the
    exception, and the state at the end. The callbacks run as in `Pkg18SsrHydration02.render`. -/
def renderCsp (H : Host) (o : ROpts) (m : Api.Mode) (c : Comp) (w : World) : Except Err RenderOut × RSt :=
  match completionCsp H o m c w with
  | (.ok r, s) =>
    match Pkg18SsrHydration02.runCbs s.cbs none s.outside with
    | (first, s) =>
      (match first with
        | some v => .error (.user v)
        | none => .ok r, s.abort)
  | (.error e, s) =>
    (.error e, (Pkg18SsrHydration02.runCbs s.cbs none (if H.asyncMode then s.outside.abort else s.outside)).2.abort)

/-- An exception as the program sees it. -/
abbrev Exc := Api.Exc Val

/-- The outcome of a render for the program. -/
def outcome (r : Except Err RenderOut) : Except Exc RenderOut := r.mapError Err.exc

/-- One render of the root `a` in the world `w`, when the promises have settled as in `σ`. -/
def perform (H : Host) (o : ROpts) (m : Api.Mode) (a : App) (σ : Store) (w : World) :
    Except Exc RenderOut × World :=
  let r := renderCsp H o m (a.at σ) w
  (outcome r.1, r.2.world)

/-- The promise for which the asynchronous rendering of `a` waits (legacy.api.render.async): the first one
    that the script awaits and that has not settled, if the script gets there; an exception before it ends
    the render. The statements before are run with an empty template. -/
def waitsFor (H : Host) (o : ROpts) (a : App) (σ : Store) (w : World) : Option Nat :=
  match firstOpen σ a.script with
  | none => none
  | some (pre, p) =>
    match (Pkg18SsrHydration02.content (H.cfg o .async) o.base (.mk a.params pre .nil a.css) (o.world w)).1 with
    | .ok _ => some p
    | .error _ => none

/-! ## The three functions that render -/

/-- `render` of `svelte/server`, the static method `render` of a component compiled with `componentApi: 4`
    (legacy.api.v4.server-render), and that of a constructor returned by `asClassComponent` in the server
    build (legacy.api.render). -/
inductive Kind where
  | server
  | v4
  | asClass
deriving DecidableEq, Repr

/-- The second argument of the static methods: an object with these properties. -/
structure LOpts where
  context : Option (CMap String Val) := none
  csp : Option Csp := none
  transformError : Option (Val → Except Val Val) := none

/-- The options with which each function calls `render` of `svelte/server`, for its arguments `props` and
    `options` (`none` when an argument is not given). For `server` they are the options of the caller. The
    method of `componentApi: 4` reads `options.context` only; that of `asClassComponent` also reads `csp` and
    `transformError` (legacy.api.render.options). -/
def Kind.passes (k : Kind) (props : Option (List (String × Val))) (opts : Option LOpts) : ROpts :=
  match k with
  | .v4 => { props, context := opts.bind (·.context) }
  | .server | .asClass =>
    let o := opts.getD {}
    { props, context := o.context, csp := o.csp, transformError := o.transformError }

/-- The value `{ code, map: null }` of the property `css` (legacy.api.render). -/
structure Css where
  code : String
deriving DecidableEq, Repr

/-- The object with which the first function given to `then` is called: its properties, `none` for one that
    it does not have or whose getter throws (`html` of the result of `svelte/server` in async mode,
    api.render.html-deprecated). -/
structure Got where
  html : Option String
  head : String
  css : Option Css
  hashes : Option (List String)
  body : Option String := none
deriving DecidableEq, Repr

/-- The object for the output `r` (sec-render-result, legacy.api.render, legacy.api.render.async). -/
def Kind.payload (k : Kind) (async : Bool) (r : RenderOut) : Got :=
  match k with
  | .server | .v4 => { html := if async then none else some r.body, head := r.head, css := none, hashes := some r.hashes,
                       body := some r.body }
  | .asClass => { html := some r.body, head := r.head, css := some ⟨""⟩, hashes := if async then some r.hashes else none }

/-- The properties of a result object that a program reads. -/
inductive Key where
  | html
  | head
  | css
deriving DecidableEq, Repr

/-- The value of a property. -/
inductive PVal where
  | str (s : String)
  | css (c : Css)
  | undef
deriving DecidableEq, Repr

/-! ## The server -/

/-- The asynchronous render of a result object (api.render.thenable): not started, waiting for a promise with
    the numbers of the calls of `then` so far, or complete. -/
inductive Prom where
  | idle
  | waiting (ks : List Nat)
  | done (r : Except Exc RenderOut)

/-- A result object: which function returned it, the component and the options of its render, the result of
    the synchronous render once a read succeeded, and the asynchronous render. -/
structure Obj where
  kind : Kind
  app : App
  opts : ROpts
  sync : Option RenderOut := none
  prom : Prom := .idle

/-- What the program observes: a call of a `render` function returned the object `i` or threw; a read of a
    property returned a value or threw; the call number `k` of `then`, on the object `i`; the asynchronous
    render of the object `i` completed; the call number `k` of `then` called its first or its second function,
    or threw. -/
inductive Ev where
  | created (i : Nat)
  | threw (e : Exc)
  | read (i : Nat) (key : Key) (r : Except Exc PVal)
  | thenned (i k : Nat)
  | rendered (i : Nat) (r : Except Exc RenderOut)
  | called (i k : Nat) (r : Except Exc Got)
  | thenThrew (i k : Nat) (e : Exc)

/-- The state of the server. -/
structure Srv where
  σ : Store := fun _ => none
  world : World := {}
  objs : List Obj := []
  calls : Nat := 0
  log : List Ev := []

/-- The state in which a program starts. -/
def Srv.init (w : World) : Srv := { world := w }

/-- What the program does: it calls one of the functions that render, reads a property of the object `i`, calls
    its `then` with two functions, or awaits it (`Promise.resolve`, which rejects when `then` throws,
    ECMA-262 27.2.1.3.2); and a promise settles. -/
inductive Op where
  | render (k : Kind) (a : App) (props : Option (List (String × Val))) (opts : Option LOpts)
  | read (i : Nat) (key : Key)
  | then (i : Nat)
  | await (i : Nat)
  | settle (p : Nat) (r : Except Val Val)

/-- More events. -/
def Srv.add (S : Srv) (es : List Ev) : Srv := { S with log := S.log ++ es }

/-- `render(component, options)` of `svelte/server` (sec-render) for the function `k`: it throws `invalid_csp`,
    or returns a new object; it renders nothing. -/
def create (k : Kind) (a : App) (o : ROpts) (S : Srv) : Srv :=
  if cspInvalid o.csp = true then S.add [.threw (.svelte "invalid_csp")]
  else { S with objs := S.objs ++ [{ kind := k, app := a, opts := o }], log := S.log ++ [.created S.objs.length] }

/-- The synchronous render of the object `i` (sec-render-result): it is performed unless a previous one
    succeeded, and its result is kept. -/
def getSync (H : Host) (i : Nat) (ob : Obj) (S : Srv) : Except Exc RenderOut × Srv :=
  match ob.sync with
  | some r => (.ok r, S)
  | none =>
    let r := perform H ob.opts .sync ob.app (fun _ => none) S.world
    (r.1, { S with world := r.2, objs := S.objs.set i { ob with sync := r.1.toOption } })

/-- Reading a property. The `css` of an object of `asClassComponent` does not depend on a render, and the
    other objects do not have it. -/
def readKey (H : Host) (i : Nat) (ob : Obj) (key : Key) (S : Srv) : Except Exc PVal × Srv :=
  match key with
  | .css => (.ok (match ob.kind with
      | .asClass => .css ⟨""⟩
      | _ => .undef), S)
  | .html => let r := getSync H i ob S; (r.1.map fun x => .str x.body, r.2)
  | .head => let r := getSync H i ob S; (r.1.map fun x => .str x.head, r.2)

/-- The asynchronous render of the object `i` goes on (legacy.api.render.async): when it does not wait for a
    promise any more, it completes, and the functions given to the calls `ks` of `then` are called, in order. -/
def advance (H : Host) (i : Nat) (S : Srv) : Srv :=
  match S.objs[i]? with
  | some ob =>
    match ob.prom with
    | .waiting ks =>
      match waitsFor H ob.opts ob.app S.σ S.world with
      | some _ => S
      | none =>
        let r := perform H ob.opts .async ob.app S.σ S.world
        { S with
          world := r.2
          objs := S.objs.set i { ob with prom := .done r.1 }
          log := S.log ++ .rendered i r.1 :: ks.map fun k => .called i k (r.1.map (ob.kind.payload true)) }
    | _ => S
  | none => S

/-- `advance` for the first `n` objects. -/
def advanceAll (H : Host) : Nat → Srv → Srv
  | 0, S => S
  | n + 1, S => advance H n (advanceAll H n S)

/-- The method `then` of the object `i` (sec-render-result, legacy.api.render, legacy.api.render.async). Outside
    async mode it takes the result of the synchronous render and calls the first function at once; `rejects`
    says that an exception is given to the second function. In async mode it starts the asynchronous render,
    once, and its functions are called when it is complete. -/
def thenCall (H : Host) (rejects : Bool) (i : Nat) (ob : Obj) (S : Srv) : Srv :=
  let k := S.calls
  let S := { S with calls := k + 1, log := S.log ++ [.thenned i k] }
  if H.asyncMode = false then
    let r := getSync H i ob S
    r.2.add [match r.1 with
      | .ok x => .called i k (.ok (ob.kind.payload false x))
      | .error e => if rejects = true then .called i k (.error e) else .thenThrew i k e]
  else
    match ob.prom with
    | .done r => S.add [.called i k (r.map (ob.kind.payload true))]
    | .waiting ks => { S with objs := S.objs.set i { ob with prom := .waiting (ks ++ [k]) } }
    | .idle => advance H i { S with objs := S.objs.set i { ob with prom := .waiting [k] } }

/-- One thing happens. A component that is not compiled with `componentApi: 4` has no static method `render`,
    so the call throws a `TypeError`. -/
def step (H : Host) (S : Srv) : Op → Srv
  | .render k a props opts =>
    if k = .v4 ∧ a.api4 = false then S.add [.threw (.user (.str "TypeError"))]
    else create k a (k.passes props opts) S
  | .read i key =>
    match S.objs[i]? with
    | some ob => let r := readKey H i ob key S; r.2.add [.read i key r.1]
    | none => S
  | .then i =>
    match S.objs[i]? with
    | some ob => thenCall H (!H.thenThrows) i ob S
    | none => S
  | .await i =>
    match S.objs[i]? with
    | some ob => thenCall H true i ob S
    | none => S
  | .settle p r =>
    if (S.σ p).isSome then S
    else advanceAll H S.objs.length { S with σ := fun q => if q = p then some r else S.σ q }

/-- The state after a sequence of happenings, from the state `S`. -/
def run (H : Host) (S : Srv) (ops : List Op) : Srv := ops.foldl (step H) S

/-! ## The functions of the server build of `svelte/legacy` -/

/-- An argument of a call: a value, or a function of the program with what a call of it does. -/
inductive Arg where
  | val (v : Val)
  | fn (f : M Val)

/-- What an export of the server build is, among those that components call: a function that does nothing, or
    `run`, which calls its argument (legacy.api.run). -/
inductive Export where
  | noop
  | run
deriving DecidableEq, Repr

/-- The exports of the server build of `svelte/legacy` that components call, by name. -/
def exports : List (String × Export) :=
  [("run", .run), ("handlers", .noop), ("createBubbler", .noop), ("once", .noop), ("preventDefault", .noop),
    ("self", .noop), ("stopImmediatePropagation", .noop), ("stopPropagation", .noop), ("trusted", .noop),
    ("passive", .noop), ("nonpassive", .noop)]

/-- A call of an export, in a state of a render or outside every component. -/
def Export.call : Export → List Arg → M Val
  | .noop, _ => pure .undef
  | .run, .fn f :: _ => do
    let _ ← f
    pure .undef
  | .run, _ => Pkg18SsrHydration02.raise (.str "TypeError")

/-- `import { name } from 'svelte/legacy'; name(...args)` on the server; a name that is not exported is
    undefined, and the call throws a `TypeError`. -/
def callLegacy (name : String) (args : List Arg) : M Val :=
  match exports.lookup name with
  | some e => e.call args
  | none => Pkg18SsrHydration02.raise (.str "TypeError")

/-- The functions of legacy.api.server-stubs. -/
def stubs : List String :=
  ["handlers", "createBubbler", "preventDefault", "stopPropagation", "stopImmediatePropagation", "self",
    "trusted", "once", "passive", "nonpassive"]

end SvelteSSR.Pkg91AnnexBLegacy15
