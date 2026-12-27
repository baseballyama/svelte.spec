/-
  Annex D.7 (SvelteSSR), package 07-reactivity-10: the scheduling functions that `svelte` exports on the server
  (sec-reactivity-server), as functions with results, promises and the abort controllers of renderings.

  The definitions follow the source of the server runtime, not the text of the requirements:

  * the exports of `index-server.js` are the functions `noop` (`flushSync`), `run` (`untrack`), two async functions with
    an empty body (`tick`, `settled`) and `getAbortSignal` (`exports`), and one operation calls them (`Fn.invoke`): an
    empty body completes with undefined, an async function gives a promise for the completion of its body;
  * `getAbortSignal` walks up the chain of the current component context to a context with a renderer and asks the record
    of its rendering for the signal, or creates a controller if there is none (`abortSignal`);
  * the current component context is a global variable, which instantiating components, `render` and the continuations of
    awaits set and restore, also when exceptions pass (`eval`, `runJob`), as in `renderer.js` and `context.js`.

  A server (`run`) is any sequence of happenings (`In`): code that runs outside every rendering, a waiting piece of work
  that goes on, a promise of the host that settles, an awaited rendering that ends. Programs (`Exp`) call the exports
  anywhere: in modules, component scripts, templates, children, boundaries, callbacks of `untrack`, renderings inside
  renderings, `onDestroy` callbacks, before and after awaits, with exceptions that are caught, that a boundary handles at once or
  after an await, or that make the rendering fail. The code of every call belongs to a
  rendering, or to none; this owner is known from the program alone, and is what "inside a server rendering" means.
  The runtime does not have it: that the walk through the contexts finds it is a theorem (`Pkg07Reactivity10Inv.lean`).
-/

namespace SvelteSSR.Pkg07Reactivity10

/-- The JavaScript values of the programs. A signal and a promise are references to `St.signals` and `St.promises`. -/
inductive Val
  | undef
  | bool (b : Bool)
  | num (n : Int)
  | str (s : String)
  | signal (n : Nat)
  | promise (p : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- How a call completes: normally with a value, or with an exception. -/
abbrev Res := Except Val Val

/-- The exports of `svelte` that sec-reactivity-server is about. -/
inductive Export
  | flushSync | untrack | tick | settled | getAbortSignal
  deriving DecidableEq, Repr

/-- The code of modules and components. -/
inductive Exp
  | lit (v : Val)
  | var (x : Nat)
  | set (x : Nat) (e : Exp)
  /-- `a, b`, or the statements `a; b`. -/
  | seq (a b : Exp)
  | add (a b : Exp)
  /-- `console.log(e)`. -/
  | say (e : Exp)
  /-- `e.aborted`. -/
  | aborted (e : Exp)
  | throw (e : Exp)
  /-- `try { a } catch (x) { b }`. -/
  | tryCatch (a : Exp) (x : Nat) (b : Exp)
  /-- `flushSync()`. -/
  | flushSync
  /-- `flushSync(() => fn)`. -/
  | flushSyncWith (fn : Exp)
  /-- `untrack(() => fn)`. -/
  | untrack (fn : Exp)
  | tick
  | settled
  | getAbortSignal
  /-- The instantiation of a component with this code. -/
  | comp (body : Exp)
  /-- A `<svelte:boundary>` with a `failed` snippet. (`transformError`, which the runtime calls in the context of the snippet, is
      code at the start of `failed`.) -/
  | boundary (body : Exp) (x : Nat) (failed : Exp)
  /-- `render(C).body` for a component with this code; `destroy` is the code of its `onDestroy` callbacks. -/
  | render (body destroy : Exp)
  /-- `render(C).then(…)`: an awaited rendering; the value is its promise. -/
  | start (body destroy : Exp)
  /-- Work that waits for the promise `e`. `inside`: the rest of a component after `x = await e` in its script, or an async
      expression of its template. Otherwise the callback of `e.then((x) => body)`, which belongs to no rendering. -/
  | react (inside : Bool) (e : Exp) (x : Nat) (body : Exp)
  deriving Repr, Inhabited

/-- `ssr_context`: the chain of the component contexts, the innermost first. An entry is the rendering of the renderer of
    this context (`context.r.global`), `none` for a context without one (`push` in `context.js`). `[]` is null. -/
abbrev Ctx := List (Option Nat)

/-- The record of a rendering (sec-rendercomponent, step 2; `SSRState` in `renderer.js`). -/
structure Rend where
  /-- [[Controller]], by its signal; the runtime creates it when it is first needed. -/
  controller : Option Nat := none
  aborted : Bool := false
  /-- The promise of an awaited rendering; none for a synchronous one. -/
  result : Option Nat := none
  /-- The first exception of its asynchronous work that no boundary handles. -/
  failed : Option Val := none
  /-- The code of its `onDestroy` callbacks, for an awaited rendering. -/
  destroy : Exp := .lit .undef

/-- A boundary around waiting work (`#boundary` in `renderer.js`): its number, the context in which it was reached, and its
    `failed` snippet with the variable of the exception. -/
structure Handler where
  id : Nat
  ctx : Ctx
  x : Nat
  failed : Exp

/-- A piece of work that waits for the promise `on`. -/
structure Job where
  /-- The rendering whose code it is (known from the program). -/
  owner : Option Nat
  /-- The context that is made current when it goes on. -/
  ctx : Ctx
  on : Nat
  x : Option Nat
  body : Exp
  /-- The boundaries of its rendering around it, the innermost first. -/
  handlers : List Handler := []

/-- What happens, in order. -/
inductive Ev
  | say (o : Option Nat) (v : Val)
  /-- Code of the rendering `o`, or outside every rendering, called an export: how the call completed, and for a signal
      whether it was aborted then. -/
  | call (f : Export) (o : Option Nat) (r : Res) (aborted : Bool)
  /-- The rendering `r` has ended. -/
  | ended (r : Nat)
  deriving Repr

/-- The state of the server. -/
structure St where
  ctx : Ctx := []
  rends : List Rend := []
  /-- [[aborted]] of every AbortSignal that was created. -/
  signals : List Bool := []
  /-- Every promise that was created: none while it is pending. -/
  promises : List (Option Res) := []
  vars : Nat → Val := fun _ => .undef
  jobs : List Job := []
  log : List Ev := []
  /-- The number of boundaries reached so far. -/
  boundaries : Nat := 0
  /-- The boundaries whose content the `failed` snippet has replaced. -/
  replaced : List Nat := []

/-- What sec-reactivity-server leaves open (Annex E): whether `flushSync(fn)` calls fn during server rendering. -/
structure Impl where
  flushCalls : Bool

/-- The choice of the reference implementation. -/
def Impl.reference : Impl := ⟨false⟩

/-! ## Abort signals (`abort-signal.js`, `SSRState`) -/

/-- The loop of `getAbortSignal`: the rendering of the nearest context that has a renderer. -/
def walk : Ctx → Option Nat
  | [] => none
  | some r :: _ => some r
  | none :: c => walk c

/-- `SSRState.get_abort_signal`. -/
def St.rendSignal (s : St) (r : Nat) : Res × St :=
  match s.rends[r]? with
  | none => (.error (.str "TypeError"), s)
  | some rd =>
    match rd.controller with
    | some n => (.ok (.signal n), if rd.aborted then { s with signals := s.signals.set n true } else s)
    | none => (.ok (.signal s.signals.length),
        { s with signals := s.signals ++ [rd.aborted], rends := s.rends.set r { rd with controller := some s.signals.length } })

/-- The body of `getAbortSignal` on the server. -/
def St.abortSignal (s : St) : Res × St :=
  match walk s.ctx with
  | some r => s.rendSignal r
  | none => (.ok (.signal s.signals.length), { s with signals := s.signals ++ [false] })

/-- `this.#controller?.abort(…)`: the signals after it. -/
def abortController : Option Nat → List Bool → List Bool
  | some n, signals => signals.set n true
  | none, signals => signals

/-- `SSRState.abort`, at the end of a rendering (sec-rendercomponent, steps 9 and 10). -/
def St.abort (s : St) (r : Nat) : St :=
  match s.rends[r]? with
  | none => s
  | some rd =>
    if rd.aborted then s else
      { s with
        rends := s.rends.set r { rd with aborted := true }
        signals := abortController rd.controller s.signals
        log := s.log ++ [.ended r] }

/-! ## The exports (`index-server.js`) and their calls -/

/-- The bodies of the exported functions. -/
inductive Body
  /-- `{}` -/
  | empty
  /-- `{ return fn(); }`, `fn` the argument -/
  | callArgument
  /-- the body of `getAbortSignal` in `abort-signal.js` -/
  | abortSignal

structure Fn where
  async : Bool := false
  body : Body

/-- The table of exports of `index-server.js`: `noop as flushSync`, `run as untrack`, `async function tick() {}`,
    `async function settled() {}`, and `getAbortSignal`. -/
def exports : Export → Fn
  | .flushSync => { body := .empty }
  | .untrack => { body := .callArgument }
  | .tick => { async := true, body := .empty }
  | .settled => { async := true, body := .empty }
  | .getAbortSignal => { body := .abortSignal }

/-- The evaluation of a function body: one that ends without a `return` completes with undefined. -/
def Body.run (b : Body) (arg : Option (St → Res × St)) (s : St) : Res × St :=
  match b with
  | .empty => (.ok .undef, s)
  | .callArgument =>
    match arg with
    | some fn => fn s
    | none => (.error (.str "TypeError"), s)
  | .abortSignal => s.abortSignal

/-- A call (ECMA-262 [[Call]]). A call of an async function returns a new promise that is settled with the completion of
    the body. (No async function of the table returns a promise, so the adoption of its state is not modelled.) -/
def Fn.invoke (f : Fn) (arg : Option (St → Res × St)) (s : St) : Res × St :=
  let q := f.body.run arg s
  if f.async then (.ok (.promise q.2.promises.length), { q.2 with promises := q.2.promises ++ [some q.1] }) else q

/-- Whether the signal in a result is aborted. -/
def St.abortedOf (s : St) : Res → Bool
  | .ok (.signal n) => (s.signals[n]?).getD false
  | _ => false

/-- A call of an export by code of `o`, with its entry in the log. -/
def callExport (f : Export) (o : Option Nat) (arg : Option (St → Res × St)) (s : St) : Res × St :=
  let q := (exports f).invoke arg s
  (q.1, { q.2 with log := q.2.log ++ [.call f o q.1 (q.2.abortedOf q.1)] })

/-! ## Programs -/

/-- Go on with the value of a computation; an exception passes. -/
def andThen (q : Res × St) (k : Val → St → Res × St) : Res × St :=
  match q.1 with
  | .ok v => k v q.2
  | .error e => (.error e, q.2)

def St.assign (s : St) (x : Nat) (v : Val) : St := { s with vars := fun y => if y = x then v else s.vars y }

/-- `a + b`, for numbers. -/
def Val.plus : Val → Val → Val
  | .num a, .num b => .num (a + b)
  | _, _ => .undef

/-- `Promise.resolve(v)`: the promise itself, or a new promise that is fulfilled with v. -/
def St.toPromise (s : St) : Val → Nat × St
  | .promise p => (p, s)
  | v => (s.promises.length, { s with promises := s.promises ++ [some (.ok v)] })

/-- The work of `o` that was added after the first `k` pieces is inside the boundaries `hs`. -/
def St.guard (s : St) (k : Nat) (o : Option Nat) (hs : List Handler) : St :=
  { s with jobs := s.jobs.take k ++ (s.jobs.drop k).map fun j => if j.owner = o then { j with handlers := j.handlers ++ hs } else j }

/-- The evaluation of code that belongs to the rendering `o`, or to none. `o` decides nothing about the exports: it is the
    renderer that components get as an argument, and is written to the log.

    * `comp` (`Renderer.component` with `push`, `child` and `pop`): a context without a renderer and one with a renderer are
      made current, and restored if no exception passes.
    * `boundary` (`Renderer.boundary`): the context is restored also when the content throws. The waiting work of the content
      remembers the boundary, which handles its exceptions later (`St.failJob`).
    * `render` (`Renderer.#render`, `#open_render`): a new rendering with a context that has no parent; the context is
      restored in any case, then the `onDestroy` callbacks run, and then the end of the rendering aborts its signal. So the
      callbacks are code of whoever renders (sec-rendercomponent, step 8), not of the rendering.
    * `start` (`Renderer.#render_async`): the component runs in a later microtask.
    * `react`: the rest of a component goes on with the context that was current (`Renderer.run`, `save` in `context.js`);
      a callback of `then` has none. -/
def Exp.eval (I : Impl) : Exp → Option Nat → St → Res × St
  | .lit v, _, s => (.ok v, s)
  | .var x, _, s => (.ok (s.vars x), s)
  | .set x e, o, s => andThen (e.eval I o s) fun v s => (.ok v, s.assign x v)
  | .seq a b, o, s => andThen (a.eval I o s) fun _ s => b.eval I o s
  | .add a b, o, s => andThen (a.eval I o s) fun v s => andThen (b.eval I o s) fun w s => (.ok (v.plus w), s)
  | .say e, o, s => andThen (e.eval I o s) fun v s => (.ok .undef, { s with log := s.log ++ [.say o v] })
  | .aborted e, o, s => andThen (e.eval I o s) fun v s => (.ok (.bool (s.abortedOf (.ok v))), s)
  | .throw e, o, s => andThen (e.eval I o s) fun v s => (.error v, s)
  | .tryCatch a x b, o, s =>
    let q := a.eval I o s
    match q.1 with
    | .ok v => (.ok v, q.2)
    | .error e => b.eval I o (q.2.assign x e)
  | .flushSync, o, s => callExport .flushSync o none s
  | .flushSyncWith fn, o, s =>
    if I.flushCalls then fn.eval I o s else (exports .flushSync).invoke (some (fn.eval I o)) s
  | .untrack fn, o, s => callExport .untrack o (some (fn.eval I o)) s
  | .tick, o, s => callExport .tick o none s
  | .settled, o, s => callExport .settled o none s
  | .getAbortSignal, o, s => callExport .getAbortSignal o none s
  | .comp body, o, s =>
    match o with
    | none => (.error (.str "TypeError"), s)
    | some r =>
      andThen (body.eval I (some r) { s with ctx := some r :: none :: s.ctx }) fun _ t => (.ok .undef, { t with ctx := s.ctx })
  | .boundary body x failed, o, s =>
    match o with
    | none => (.error (.str "TypeError"), s)
    | some r =>
      let q := body.eval I (some r) { s with ctx := some r :: s.ctx, boundaries := s.boundaries + 1 }
      let t := St.guard { q.2 with ctx := s.ctx } s.jobs.length (some r) [⟨s.boundaries, s.ctx, x, failed⟩]
      match q.1 with
      | .ok _ => (.ok .undef, t)
      | .error e => failed.eval I (some r) ({ t with replaced := s.boundaries :: t.replaced }.assign x e)
  | .render body destroy, o, s =>
    let q := body.eval I (some s.rends.length) { s with rends := s.rends ++ [{}], ctx := [some s.rends.length] }
    let d := destroy.eval I o { q.2 with ctx := s.ctx }
    (match q.1 with
      | .ok _ => d.1.map fun _ => .undef
      | .error e => .error e, d.2.abort s.rends.length)
  | .start body destroy, _, s =>
    (.ok (.promise s.promises.length),
      { s with
        rends := s.rends ++ [{ result := some s.promises.length, destroy }]
        promises := s.promises ++ [none, some (.ok .undef)]
        jobs := s.jobs ++ [{ owner := some s.rends.length, ctx := [some s.rends.length], on := s.promises.length + 1,
                             x := none, body }] })
  | .react inside e x body, o, s =>
    andThen (e.eval I o s) fun v s =>
      let q := s.toPromise v
      (.ok .undef,
        { q.2 with jobs := q.2.jobs ++ [{ owner := if inside then o else none, ctx := if inside then q.2.ctx else [],
                                          on := q.1, x := some x, body }] })

/-! ## The server -/

/-- An exception of asynchronous work outside every boundary: the rendering fails. -/
def St.fail (s : St) (o : Option Nat) (e : Val) : St :=
  match o with
  | none => s
  | some r =>
    match s.rends[r]? with
    | none => s
    | some rd => { s with rends := s.rends.set r { rd with failed := rd.failed <|> some e } }

/-- Whether the rendering still needs work inside the boundaries `hs`: no `failed` snippet has replaced it. -/
def St.live (s : St) (hs : List Handler) : Bool := !hs.any fun h => s.replaced.contains h.id

/-- An exception of asynchronous work of `o` inside the boundaries `hs`: the innermost one renders its `failed` snippet, as a later
    piece of work, in the context in which it was reached (`#collect_content_async`); without a boundary the rendering
    fails; an exception in content that was replaced is ignored. -/
def St.failJob (s : St) (o : Option Nat) (hs : List Handler) (e : Val) : St :=
  if s.live hs then
    match hs with
    | [] => s.fail o e
    | h :: hs =>
      { s with
        replaced := h.id :: s.replaced
        promises := s.promises ++ [some (.ok e)]
        jobs := s.jobs ++ [{ owner := o, ctx := h.ctx, on := s.promises.length, x := some h.x, body := h.failed, handlers := hs }] }
  else s

/-- Settle a promise, if it is pending. -/
def St.settle (s : St) (p : Nat) (r : Res) : St :=
  match s.promises[p]? with
  | some none => { s with promises := s.promises.set p (some r) }
  | _ => s

/-- The assignment of the awaited value. -/
def St.assign? (s : St) (x : Option Nat) (v : Val) : St :=
  match x with
  | some x => s.assign x v
  | none => s

/-- The work `j`, the piece `k`, goes on with the value v of its promise: its code is evaluated in its context, with v assigned to its
    variable. What it leaves waiting is inside the same boundaries, and they handle an exception. -/
def St.goOn (I : Impl) (s : St) (k : Nat) (j : Job) (v : Val) : St :=
  let q := j.body.eval I j.owner ({ s with jobs := s.jobs.eraseIdx k, ctx := j.ctx }.assign? j.x v)
  let t := St.guard { q.2 with ctx := s.ctx } (s.jobs.eraseIdx k).length j.owner j.handlers
  match q.1 with
  | .ok _ => t
  | .error e => t.failJob j.owner j.handlers e

/-- The work `k` goes on, if its promise has settled. -/
def St.runJob (I : Impl) (s : St) (k : Nat) : St :=
  match s.jobs[k]? with
  | none => s
  | some j =>
    match s.promises[j.on]? with
    | some (some (.ok v)) => s.goOn I k j v
    | some (some (.error e)) => { s with jobs := s.jobs.eraseIdx k }.failJob j.owner j.handlers e
    | _ => s

/-- The awaited rendering `r` ends, if it has failed or none of its work is left, other than work in replaced content. When a
    failed rendering ends, and which work is left then, is not fixed: it is any later happening. The `onDestroy` callbacks run
    before the abort, or after it if the rendering has failed (`Renderer.#render_async`); they are code of no rendering. -/
def St.finish (I : Impl) (s : St) (r : Nat) : St :=
  match s.rends[r]? with
  | none => s
  | some rd =>
    if rd.aborted then s else
    match rd.result, rd.failed with
    | none, _ => s
    | some p, some e => (rd.destroy.eval I none (s.abort r)).2.settle p (.error e)
    | some p, none =>
      if s.jobs.any fun j => j.owner == some r && s.live j.handlers then s else
        let d := rd.destroy.eval I none s
        (d.2.abort r).settle p (d.1.map fun _ => .undef)

/-- What can happen next on the server. -/
inductive In
  /-- A module or an event of the host runs code outside every rendering. -/
  | code (e : Exp)
  /-- The waiting work `k` goes on. -/
  | job (k : Nat)
  /-- The host settles a promise. -/
  | settle (p : Nat) (r : Res)
  /-- The awaited rendering `r` ends. -/
  | finish (r : Nat)

def step (I : Impl) (s : St) : In → St
  | .code e => (e.eval I none s).2
  | .job k => s.runJob I k
  | .settle p r => s.settle p r
  | .finish r => s.finish I r

/-- The server after these happenings, with `n` promises of the host (the promises 0 to n - 1). -/
def run (I : Impl) (n : Nat) (is : List In) : St :=
  is.foldl (step I) { promises := List.replicate n none }

/-! ## A scheduler for the executable -/

/-- What can happen without the host: the first work whose promise has settled goes on, or else the first awaited rendering
    that can end does. -/
def St.ready (s : St) : Option In :=
  match s.jobs.findIdx? fun j => ((s.promises[j.on]?).getD none).isSome with
  | some k => some (.job k)
  | none =>
    (s.rends.zipIdx.find? fun (rd, r) =>
      rd.result.isSome && !rd.aborted &&
        (rd.failed.isSome || !s.jobs.any fun j => j.owner == some r && s.live j.handlers)).map fun q => .finish q.2

/-- All of it, at most `fuel` happenings. -/
def drive (I : Impl) : Nat → St → St
  | 0, s => s
  | fuel + 1, s =>
    match s.ready with
    | none => s
    | some i => drive I fuel (step I s i)

/-- What the executable computes for an input: the happening, and all that can follow without the host. -/
def react (I : Impl) (fuel : Nat) (s : St) (i : In) : St := drive I fuel (step I s i)

theorem drive_steps (I : Impl) : ∀ (fuel : Nat) (s : St), ∃ is : List In, drive I fuel s = is.foldl (step I) s
  | 0, s => ⟨[], rfl⟩
  | fuel + 1, s => by
    unfold drive
    split
    · exact ⟨[], rfl⟩
    · rename_i i _
      obtain ⟨is, h⟩ := drive_steps I fuel (step I s i)
      exact ⟨i :: is, h⟩

/-- The states of the executable are states of the server, so every theorem about `run` holds for them. -/
theorem react_run (I : Impl) (n fuel : Nat) (is : List In) :
    ∃ js, is.foldl (react I fuel) { promises := List.replicate n none } = run I n js := by
  have : ∀ (is : List In) (s : St), ∃ js : List In, is.foldl (react I fuel) s = js.foldl (step I) s := by
    intro is
    induction is with
    | nil => intro s; exact ⟨[], rfl⟩
    | cons i is ih =>
      intro s
      obtain ⟨js, h⟩ := drive_steps I fuel (step I s i)
      obtain ⟨ks, h'⟩ := ih (react I fuel s i)
      refine ⟨i :: js ++ ks, ?_⟩
      rw [List.foldl_cons, h', List.cons_append, List.foldl_cons, List.foldl_append, ← h]
      rfl
  exact this is _

end SvelteSSR.Pkg07Reactivity10
