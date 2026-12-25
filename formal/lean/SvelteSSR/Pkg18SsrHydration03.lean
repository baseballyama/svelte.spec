/-
  Annex D.7 (SvelteSSR), package 18-ssr-hydration-03: `hydratable` on the server in programs that
  run several renders concurrently (sec-hydratable-server, sec-serializehydratables).

  `FullHydratable.lean` models one call of `hydratable` with the completion of `fn` and the table
  of the current render as parameters, and `HydTable.lean` a list of such calls. Here the calls are
  made by a program, and both parameters are derived:

  * `fn` is a function on a heap (`Fn`), and `callFn` counts the calls of functions, so that
    whether and how often `hydratable` calls `fn` is a fact about the run;
  * the current render of a call is found as the reference finds it (`getRenderContext`): a
    module variable `ctx` that is set while the synchronous part of RenderComponent runs, or else
    the store of the asynchronous execution context (`Frame.als`), which every continuation,
    reaction and nested call inherits. Every frame also carries `path`, a record of how it came to
    run (`Origin`), which the machine never reads; `owner path` is the current render that the
    specification defines (the asynchronous render whose RenderComponent started the evaluation).
    `Pkg18SsrHydration03Inv.lean` proves that both agree (`Inv.context`);
  * a program (`Stm`) can suspend at an `await`, start asynchronous work that nothing awaits
    (`fork`, `react`), create child instances, create functions and call them from anywhere, and
    start asynchronous and synchronous renders. `step n` performs one step; when no code runs, it
    resumes the `n`-th waiting task. A run is any sequence of steps, so theorems about reachable
    states hold for every interleaving;
  * a promise has the time at which it settles. When the last piece of work that the content of a
    render awaits has finished, `complete` performs SerializeHydratables and the comparisons of
    step 3.a of `hydratable`, inside `Api.renderComponent` (sec-rendercomponent).
-/
import SvelteSSR.Rows1822HydRun
import SvelteSSR.FullApi

namespace SvelteSSR.Pkg18SsrHydration03

open SvelteSSR SvelteSSR.Hydratable SvelteSSR.HSer

/-! ## Values with promises that settle at a time -/

/-- A promise in a hydratable value (sec-serializehydratables step 2): the time from which it is
    contained in the value (when every promise around it has been fulfilled, 0 at the top), the
    time at which it settles, and how. -/
structure TProm where
  known : Nat
  settlesAt : Nat
  settle : Settle
deriving Repr, DecidableEq

/-- The promise is contained in the value at time `T` and has not settled
    (api.hydratable.server.unresolved). -/
def TProm.pendingAt (T : Nat) (p : TProm) : Bool := decide (p.known ≤ T) && decide (T < p.settlesAt)

/-- The external components of hydratable values, as `Hydratable.Ser`, with the promises of a value
    given with their times (sec-hydratable-serialize, sec-serializehydratables). -/
structure TSer (V S : Type) where
  ser : V → Option S
  deser : S → V
  enc : List (String × S) → Str
  run : Str → List (String × S)
  proms : V → List TProm

/-- The parameter of `serializeHydratables` for a render whose content is produced at time `T`
    (sec-serializehydratables step 2): a promise counts as settled in time unless it is contained in
    the value and pending at `T`. -/
def TSer.at {V S : Type} (Z : TSer V S) (T : Nat) : Ser V S where
  ser := Z.ser
  deser := Z.deser
  enc := Z.enc
  run := Z.run
  promises v := (Z.proms v).map fun p => ⟨!p.pendingAt T, p.settle⟩

/-! ## Programs -/

/-- The function given to `hydratable` (sec-hydratable): from the time of the call and the heap of
    the program to its completion and the new heap. -/
abbrev Fn (W V E : Type) := Nat → W → Except E V × W

/-- The heap of the program and the number of functions given to `hydratable` that were called. -/
abbrev Heap (W : Type) := W × Nat

/-- Call(fn) (sec-hydratable-server steps 3.a and 4, sec-hydratable-client step 2). -/
def callFn {W V E : Type} (f : Fn W V E) (now : Nat) (h : Heap W) : Except E V × Heap W :=
  let r := f now h.1
  (r.1, (r.2, h.2 + 1))

/-- A render is named by its index, in the order in which the renders are started. -/
abbrev RId := Nat

/-- The statements of a program (sec-hydratable-server, sec-async-server).

    * `call key f caught`: `hydratable(key, f)`, in a `try` statement when `caught`;
    * `await d`: `await` a promise that is fulfilled `d` units of time later;
    * `comp b`: a child component whose instance script and children are `b`;
    * `fork b`: call an asynchronous function whose promise nothing awaits;
    * `react d b`: `b` is a reaction of a promise that is fulfilled `d` units of time later;
    * `render b`: start `render(C)` in async mode, for the component `C` with the code `b`;
    * `join r`: `await` the result of the `r`-th render;
    * `syncRender b`: read the result of `render(C)` in sync mode, in a `try` statement;
    * `define g b`: create a function and store it in the global variable `g`;
    * `invoke g`: call the function in `g`;
    * `throw e`: `throw e`. -/
inductive Stm (W V E : Type) where
  | call (key : String) (f : Fn W V E) (caught : Bool)
  | await (d : Nat)
  | comp (b : List (Stm W V E))
  | fork (b : List (Stm W V E))
  | react (d : Nat) (b : List (Stm W V E))
  | render (b : List (Stm W V E))
  | join (r : RId)
  | syncRender (b : List (Stm W V E))
  | define (g : String) (b : List (Stm W V E))
  | invoke (g : String)
  | throw (e : E)

/-! ## `hydratable` -/

/-- An exception of a program: a value thrown by user code, `none` for the exception of a value
    that is not serializable (which one is implementation-defined, Annex E), or a Svelte runtime
    error. -/
abbrev Err (E : Type) := Api.Exc (Option E)

/-- The hydratable data of a render (sec-hydratable-server): its table, and the pairs of values
    that step 3.a compares when their promises have settled: the value of the entry and that of
    the later call. -/
structure HData (V S : Type) where
  table : Table V S := []
  cmps : List (V × V) := []

section hydratable
variable {W V S E : Type} (Z : TSer V S) (dev : Bool)

/-- `hydratable(key, fn)` on the server (sec-hydratable-server): `cur` is the hydratable data of the
    current render, if there is one. -/
def hydratable (cur : Option (HData V S)) (key : String) (f : Fn W V E) (now : Nat) (h : Heap W) :
    Except (Err E) V × Option (HData V S) × Heap W :=
  match cur with
  | none => (.error (.svelte "server_context_required"), none, h)             -- step 1
  | some d =>
    match d.table.find key with
    | some ent =>
      if dev then                                                              -- step 3.a
        match callFn f now h with
        | (.error e, h') => (.error (.user (some e)), some d, h')
        | (.ok other, h') =>
          match Z.ser other with
          | none => (.error (.user none), some d, h')
          | some _ => (.ok ent.value, some { d with cmps := d.cmps ++ [(ent.value, other)] }, h')
      else (.ok ent.value, some d, h)                                          -- step 3.b
    | none =>
      match callFn f now h with                                                -- step 4
      | (.error e, h') => (.error (.user (some e)), some d, h')
      | (.ok v, h') =>
        match Z.ser v with                                                     -- step 5
        | none => (.error (.user none), some d, h')
        | some s => (.ok v, some { d with table := d.table ++ [(key, ⟨v, s⟩)] }, h')

end hydratable

/-! ## The end of a render -/

section complete
variable {V S E : Type} [DecidableEq S] (Z : TSer V S)

/-- The comparisons of step 3.a (sec-hydratable-server), in the order of the calls: the code of
    the first one that fails. A promise that is rejected, or fulfilled with a value that is not
    serializable, has no serialization (sec-serializehydratables step 4). -/
def compareAll : List (V × V) → Option String
  | [] => none
  | (a, b) :: cs =>
    if (Z.proms a ++ Z.proms b).any (fun p => p.settle != .fulfilled) then
      some "hydratable_serialization_failed"
    else if Z.ser b ≠ Z.ser a then some "hydratable_clobbering"
    else compareAll cs

/-- Step 7 of RenderComponent (sec-rendercomponent) for a render whose content is produced at
    time `T`: the comparisons, then SerializeHydratables of the table. -/
def finishHydr (T : Nat) : Api.Hydr (HData V S) where
  serialize d := match compareAll Z d.cmps with
    | some code => .error code
    | none => (hydrOf (Z.at T) [] false id).serialize d.table
  hash := id

/-- The rendering of the root instance as the parameter of `Api.renderComponent`
    (sec-rendercomponent step 5): the uncaught exception of the component, or its output, of which
    only the hydratable data matters here. -/
def content (err : Option (Err E)) (d : HData V S) : Api.Component (Option E) (HData V S) where
  run _ := match err with
    | some e => .error e
    | none => .ok ⟨[], [], "", [], d⟩
  started _ := false
  callbacks _ := []

/-- The time at which the last promise of the values has settled, and `T` at the earliest
    (sec-serializehydratables step 3). -/
def settledBy (T : Nat) (ps : List TProm) : Nat := ps.foldl (fun t p => max t p.settlesAt) T

/-- The result of an asynchronous render (sec-rendercomponent): `contentAt` is the time at which its
    content was produced, `contentCalls` the number of calls of `hydratable` made until then, and
    `contentTable` its table then; `calls` is the number of calls made until its promises had
    settled (the numbers are only for the theorems); `err` is the first uncaught exception, `at_` the
    time at which its promise settles (at the latest, when it is rejected), `data` its hydratable
    data then, `warnings` the runtime warnings of SerializeHydratables, and `out` its outcome. -/
structure Result (V S E : Type) where
  contentAt : Nat
  contentCalls : Nat
  contentTable : Table V S
  calls : Nat
  err : Option (Err E)
  at_ : Nat
  data : HData V S
  warnings : List String
  out : Except (Err E) Api.RenderResult

/-- The end of an asynchronous render (sec-rendercomponent steps 6 to 14): `T` is the time at which
    the last piece of work that its content awaits has finished, `n₀` the number of calls and `t₀` the
    table then (sec-serializehydratables step 2 warns for its promises), and `d` the hydratable data
    after `n` calls, when the promises have settled (step 3). -/
def complete (T n₀ : Nat) (t₀ : Table V S) (n : Nat) (err : Option (Err E)) (d : HData V S) : Result V S E where
  contentAt := T
  contentCalls := n₀
  contentTable := t₀
  calls := n
  err := err
  at_ := if err.isSome then T else settledBy T
    (d.table.flatMap (fun e => Z.proms e.2.value) ++ d.cmps.flatMap (fun p => Z.proms p.1 ++ Z.proms p.2))
  data := d
  warnings := if err.isSome then [] else (serializeHydratables (L := Unit) (Z.at T) [] false t₀).1
  out := (Api.renderComponent (finishHydr Z T) (content err d) {} .async).1

/-- The result of a render after one more of its calls of `hydratable`, at the time `now` and with the
    data `d` after it. While the render waits for promises, work that nothing awaits can still add
    entries, and the render waits for their promises and transfers them too (sec-serializehydratables
    steps 3 and 5 speak of every entry of the table). A call after the render has settled does not
    change its result (implementation-defined, Annex E). -/
def extend (now n : Nat) (d : HData V S) (y : Result V S E) : Result V S E :=
  if now < y.at_ then complete Z y.contentAt y.contentCalls y.contentTable n y.err d else y

end complete

/-! ## The machine -/

/-- How a piece of code came to run (sec-hydratable-server, "the asynchronous execution context of
    the render"), innermost first: the root of the `r`-th asynchronous render, a synchronous
    render, a child component, the continuation of an `await`, asynchronous work that nothing
    awaits, a promise reaction, or a call of the function in a global variable, with the current
    render of the code that created the function. The machine only records it. -/
inductive Origin where
  | render (r : RId)
  | syncRender
  | comp
  | cont
  | fork
  | react
  | fn (g : String) (createdIn : Option RId)
deriving Repr, DecidableEq

/-- The current render as the specification defines it (sec-hydratable-server): the asynchronous
    render whose RenderComponent started the evaluation, the innermost one when a render started
    another. -/
def owner : List Origin → Option RId
  | [] => none
  | .render r :: _ => some r
  | _ :: p => owner p

/-- What happens at the end of a frame and to an exception that leaves it: the synchronous part of
    RenderComponent (`with_render_context` of the reference); code called by the frame below; a
    piece of asynchronous work; a synchronous render, whose exception is caught. -/
inductive FKind where
  | start
  | inner
  | task
  | sync
deriving Repr, DecidableEq

/-- An activation: the rest of its code, the store of its asynchronous execution context, the
    render whose content awaits it, whether it belongs to a synchronous render (where `await`
    throws `await_invalid`), and its origin. -/
structure Frame (W V E : Type) where
  code : List (Stm W V E)
  kind : FKind
  als : Option RId
  awaitedBy : Option RId
  sync : Bool
  path : List Origin

/-- When a task can continue: at a time, or when the promise of a render has settled. -/
inductive Wait where
  | time (t : Nat)
  | render (r : RId)
deriving Repr, DecidableEq

/-- A function in a global variable: its code and the current render of the code that created it. -/
structure Closure (W V E : Type) where
  name : String
  body : List (Stm W V E)
  createdIn : Option RId

/-- An asynchronous render (sec-hydratable-server): its hydratable data, the number of its pieces
    of work that its content awaits, its first uncaught exception, and its result. -/
structure Render (V S E : Type) where
  data : HData V S := {}
  live : Nat := 1
  err : Option (Err E) := none
  result : Option (Result V S E) := none

/-- A call of `hydratable` in the log: its origin, the render whose table it used, its key and
    function, the time and heap at the call, its outcome, and the heap after it. -/
structure Event (W V E : Type) where
  path : List Origin
  cur : Option RId
  key : String
  f : Fn W V E
  now : Nat
  before : Heap W
  out : Except (Err E) V
  after : Heap W

/-- The state of a program: the time, the module variable `context` of the reference, the running
    frames (the innermost first), the waiting tasks, the renders, the global variables, the heap
    and the log. -/
structure St (W V S E : Type) where
  now : Nat := 0
  ctx : Option RId := none
  stack : List (Frame W V E) := []
  tasks : List (Wait × Frame W V E) := []
  renders : List (Render V S E) := []
  globals : List (Closure W V E) := []
  heap : Heap W
  log : List (Event W V E) := []

/-- The state before a program runs: its code, outside any render. -/
def init {W V S E : Type} (prog : List (Stm W V E)) (w : W) : St W V S E :=
  { stack := [⟨prog, .task, none, none, false, []⟩], heap := (w, 0) }

section machine
variable {W V S E : Type} [DecidableEq S] (Z : TSer V S) (dev : Bool)

/-- One more piece of work that the content of the render awaits. -/
def retain (r : Option RId) (rs : List (Render V S E)) : List (Render V S E) :=
  match r with
  | none => rs
  | some r => rs.modify r fun x => { x with live := x.live + 1 }

/-- A piece of work that the content of the render awaits has finished, with an exception or not;
    when it was the last one, the content has been produced (sec-rendercomponent step 6). -/
def release (now calls : Nat) (r : Option RId) (e : Option (Err E)) (rs : List (Render V S E)) :
    List (Render V S E) :=
  match r with
  | none => rs
  | some r => rs.modify r fun x =>
    let err := x.err.or e
    { x with live := x.live - 1, err := err,
             result := if x.live = 1 then some (complete Z now calls x.data.table calls err x.data) else x.result }

/-- The module variable `context` after a frame of this kind has ended or suspended: the `finally`
    clause of `with_render_context`. -/
def leave (k : FKind) (ctx : Option RId) : Option RId := if k = .start then none else ctx

/-- An exception leaves the running frames (innermost first): through the code that the frame
    below called, to a piece of asynchronous work, the start of a render or a synchronous
    render. -/
def raise (e : Err E) : List (Frame W V E) → St W V S E → St W V S E
  | [], s => { s with stack := [] }
  | fr :: fs, s =>
    let s := { s with ctx := leave fr.kind s.ctx, stack := fs,
                      renders := release Z s.now s.log.length fr.awaitedBy (some e) s.renders }
    if fr.kind = .inner then raise e fs s else s

/-- `context ?? als.getStore()` (sec-hydratable-server, the current render of a call). -/
def getRenderContext (s : St W V S E) (fr : Frame W V E) : Option RId := s.ctx.or fr.als

/-- The call of `hydratable` by the frame `fr`, whose code after it is `rest`. -/
def doCall (s : St W V S E) (fr : Frame W V E) (fs : List (Frame W V E)) (rest : List (Stm W V E))
    (key : String) (f : Fn W V E) (caught : Bool) : St W V S E :=
  let cur := getRenderContext s fr
  let r := hydratable Z dev ((cur.bind (s.renders[·]?)).map (·.data)) key f s.now s.heap
  let s' := { s with
    heap := r.2.2
    renders := match cur, r.2.1 with
      | some i, some d => s.renders.modify i fun x =>
          { x with data := d, result := x.result.map (extend Z s.now (s.log.length + 1) d) }
      | _, _ => s.renders
    log := s.log ++ [⟨fr.path, cur, key, f, s.now, s.heap, r.1, r.2.2⟩] }
  match r.1, caught with
  | .error e, false => raise Z e (fr :: fs) s'
  | _, _ => { s' with stack := { fr with code := rest } :: fs }

/-- One statement of the running frame `fr`. -/
def exec (s : St W V S E) (fr : Frame W V E) (fs : List (Frame W V E)) (rest : List (Stm W V E)) :
    Stm W V E → St W V S E
  | .call key f caught => doCall Z dev s fr fs rest key f caught
  | .await d =>
    if fr.sync then raise Z (.svelte "await_invalid") (fr :: fs) s
    else { s with ctx := leave fr.kind s.ctx, stack := fs,
                  tasks := s.tasks ++ [(.time (s.now + d),
                    { fr with code := rest, kind := .task, path := .cont :: fr.path })] }
  | .join r =>
    if fr.sync then raise Z (.svelte "await_invalid") (fr :: fs) s
    else { s with ctx := leave fr.kind s.ctx, stack := fs,
                  tasks := s.tasks ++ [(.render r,
                    { fr with code := rest, kind := .task, path := .cont :: fr.path })] }
  | .comp b =>
    { s with stack := ⟨b, .inner, fr.als, fr.awaitedBy, fr.sync, .comp :: fr.path⟩ ::
               { fr with code := rest } :: fs,
             renders := retain fr.awaitedBy s.renders }
  | .fork b =>
    { s with stack := ⟨b, .task, fr.als, none, false, .fork :: fr.path⟩ :: { fr with code := rest } :: fs }
  | .react d b =>
    { s with stack := { fr with code := rest } :: fs,
             tasks := s.tasks ++ [(.time (s.now + d), ⟨b, .task, fr.als, none, false, .react :: fr.path⟩)] }
  | .render b =>
    { s with stack := { fr with code := rest } :: fs,
             renders := s.renders ++ [{}],
             tasks := s.tasks ++ [(.time s.now, ⟨b, .start, some s.renders.length, some s.renders.length, false,
               .render s.renders.length :: fr.path⟩)] }
  | .syncRender b =>
    { s with stack := ⟨b, .sync, fr.als, none, true, .syncRender :: fr.path⟩ :: { fr with code := rest } :: fs }
  | .define g b =>
    { s with stack := { fr with code := rest } :: fs,
             globals := ⟨g, b, getRenderContext s fr⟩ :: s.globals }
  | .invoke g =>
    match s.globals.find? (·.name == g) with
    | some c => { s with stack := ⟨c.body, .inner, fr.als, none, false, .fn g c.createdIn :: fr.path⟩ ::
                                    { fr with code := rest } :: fs }
    | none => raise Z (.user none) (fr :: fs) s
  | .throw e => raise Z (.user (some e)) (fr :: fs) s

/-- The time at which a waiting task can continue, when it is known. -/
def readyAt (s : St W V S E) : Wait → Option Nat
  | .time t => some t
  | .render r => (s.renders[r]?.bind (·.result)).map (·.at_)

/-- One step of the program: the end of the running frame or its next statement; when no code runs,
    the `n`-th waiting task continues, if it can, and a task that is the start of a render sets the
    module variable. -/
def step (n : Nat) (s : St W V S E) : St W V S E :=
  match s.stack with
  | [] =>
    match s.tasks[n]? with
    | none => s
    | some (w, fr) =>
      match readyAt s w with
      | none => s
      | some t => { s with now := max s.now t, tasks := s.tasks.eraseIdx n, stack := [fr],
                           ctx := if fr.kind = .start then fr.als else s.ctx }
  | fr :: fs =>
    match fr.code with
    | [] => { s with ctx := leave fr.kind s.ctx, stack := fs,
                     renders := release Z s.now s.log.length fr.awaitedBy none s.renders }
    | c :: rest => exec Z dev s fr fs rest c

/-- The states of a program under any interleaving of its tasks. -/
inductive Reach (s₀ : St W V S E) : St W V S E → Prop
  | refl : Reach s₀ s₀
  | step (n : Nat) {s : St W V S E} : Reach s₀ s → Reach s₀ (step Z dev n s)

/-- The waiting task that JavaScript timers continue next: the first one of those with the least
    time. -/
def next (s : St W V S E) : Nat :=
  let ts := s.tasks.map fun t => readyAt s t.1
  let m := ts.foldl (fun a b => match a, b with
    | some x, some y => some (min x y)
    | some x, none => some x
    | none, b => b) none
  match m with
  | none => 0
  | some t => ts.findIdx (· == some t)

/-- `k` steps with the order of timers, the schedule that the generated tests use. -/
def runN : Nat → St W V S E → St W V S E
  | 0, s => s
  | k + 1, s => runN k (step Z dev (next s) s)

/-- The runs of the executable are among those that the theorems speak about. -/
theorem runN_reach (s₀ : St W V S E) : ∀ (k : Nat) (s : St W V S E), Reach Z dev s₀ s →
    Reach Z dev s₀ (runN Z dev k s)
  | 0, _, h => h
  | k + 1, _, h => runN_reach s₀ k _ (.step _ h)

/-- The calls of `hydratable` of the render `r` in a log, in order, as `HSer.Call`: the key and the
    completion that its function has at the time and heap of the call. -/
def callsOf (r : RId) (log : List (Event W V E)) : List (Call V E) :=
  (log.filter (·.cur == some r)).map fun e => ⟨e.key, (e.f e.now e.before.1).1⟩

/-- The outcomes of the calls of the render `r` in a log, in order. -/
def outsOf (r : RId) (log : List (Event W V E)) : List (Except (Err E) V) :=
  (log.filter (·.cur == some r)).map (·.out)

end machine

end SvelteSSR.Pkg18SsrHydration03
