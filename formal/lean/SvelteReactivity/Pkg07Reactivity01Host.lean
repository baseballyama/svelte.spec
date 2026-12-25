/-
  Annex D.1, package 07-reactivity-01: a host around the extended machine, with the microtask queue of
  ECMAScript, promises, and the scheduling functions of `svelte`: `flushSync(fn)`, `tick()` and
  `settled()`.

  The code outside effects (an event handler, a script, the callback of `flushSync`) is a program
  `HP`. It runs to its end (`exec`); what it queues runs afterwards, one microtask at a time and in the
  order of the queue (`microtask`). `await p; rest` is `then_ p (fun _ => rest)`: ECMAScript runs the
  rest in a microtask that is queued when `p` settles, or at once if it is settled.

  Clause references: sec-ensurebatch, sec-microtask-flush, sec-flushbatch, sec-flush, sec-tick,
  sec-settled.
-/
import SvelteReactivity.Pkg07Reactivity01Batch

namespace SvelteReactivity.Pkg07Reactivity01

open SvelteReactivity SvelteReactivity.XM

/-- Code outside effects, over a type `J` of JavaScript values:
  * `ret v`, `throw x`: it returns or throws;
  * `log v`: an observation (`console.log`);
  * `set`, `assign`, `get`: Set, AssignDerived and Get with ActiveReaction null (sec-set,
    sec-assignderived, sec-get);
  * `mount t`: the creation of an effect of template `t` (`mount`, `$effect.root`), which continues
    with its completion; `destroy e`: DestroyEffect;
  * `flushSync a`: `flushSync(a)` for an argument that is absent or is not a function (sec-flush);
    `flushSyncFn fn`: `flushSync(fn)`; both continue with the completion of the call, so a program can
    catch the exception;
  * `micro job`: `queueMicrotask(job)`; `resolved v`: `Promise.resolve(v)`;
  * `tick`, `settled`: the scheduling functions (sec-tick, sec-settled), which continue with a promise;
  * `then_ p f`: `f` is called with the outcome of the promise `p`. -/
inductive HP (V X J : Type) where
  | ret (v : J)
  | throw (x : J)
  | log (v : J) (next : HP V X J)
  | set (i : Nat) (v : V) (next : HP V X J)
  | assign (d : Nat) (v : V) (next : HP V X J)
  | get (s : Sig) (k : Except X V → HP V X J)
  | mount (t : Nat) (k : Except J J → HP V X J)
  | destroy (e : Nat) (next : HP V X J)
  | flushSync (a : Option J) (k : Except J J → HP V X J)
  | flushSyncFn (fn : HP V X J) (k : Except J J → HP V X J)
  | micro (job : HP V X J) (next : HP V X J)
  | resolved (v : J) (k : Nat → HP V X J)
  | tick (k : Nat → HP V X J)
  | settled (k : Nat → HP V X J)
  | then_ (p : Nat) (f : Except J J → HP V X J) (next : HP V X J)

/-- The parameters: the graph and the effects of the program; the JavaScript values `undefined`,
  ToBoolean, the TypeError of a call of a value that is not a function, and the exception with which
  a flush ends (the machine does not distinguish the exceptions of effects); the fuel of the
  operations of the machine; and whether experimental async mode is on (step 1 of sec-tick). -/
structure Cfg (V X R J : Type) where
  g : MG V X R
  undef : J
  truthy : J → Bool
  truthy_undef : truthy undef = false
  typeErr : J
  flushErr : J
  fuel : Nat
  async : Bool := false

/-- The state of a promise: pending, with its reactions, or settled. -/
inductive PS (V X J : Type) where
  | pending (fs : List (Except J J → HP V X J))
  | done (r : Except J J)

/-- A microtask: the flush of batch `b` that EnsureBatch or Flush queued (sec-ensurebatch, step
  3.c.ii of sec-flush), the steps of `tick()` after one microtask turn (step 2 of sec-tick), or a
  job of the program. -/
inductive MT (V X J : Type) where
  | batch (b : Nat)
  | tickGo (p : Nat)
  | job (h : HP V X J)

/-- What a program can observe, in order: the events of effects, the values it logged, the exceptions
  that reached the top of a task; and, as instrumentation, the promise of `settled()` of a batch whose
  processing an exception ended (it never settles). -/
inductive Ev (R J : Type) where
  | m (e : MEv R)
  | out (v : J)
  | uncaught (x : J)
  | lost (p : Nat)

/-- The state of the host: the machine, the microtask queue, the promises (by number), [[Settled]] of
  the current batch, IsFlushingSync, the promises of `tick()` that wait for an animation frame or a
  timeout (async mode), and the log. -/
structure W (V X R J : Type) where
  m : MS V X R
  q : List (MT V X J)
  proms : List (PS V X J)
  settled : Option Nat
  sync : Bool
  timers : List Nat
  log : List (Ev R J)

variable {V X R J : Type}

/-- The initial state. -/
def W.init (vals : Nat → V) : W V X R J := ⟨MS.init vals, [], [], none, false, [], []⟩

/-- A new pending promise; its number is the number of promises so far. -/
def newP (w : W V X R J) : W V X R J := { w with proms := w.proms ++ [.pending []] }

/-- Settles promise `p`: its reactions are queued as microtasks, in order. A settled promise does not
  change. -/
def settleP (p : Nat) (r : Except J J) (w : W V X R J) : W V X R J :=
  match w.proms[p]? with
  | some (.pending fs) => { w with proms := w.proms.set p (.done r), q := w.q ++ fs.map (fun f => .job (f r)) }
  | _ => w

section
variable [Inhabited V] [DecidableEq V] (c : Cfg V X R J)

/-- Step 10 of ProcessBatch (sec-processbatch) for the batch that a flush processed: if its processing
  completed (`ok`), the promise of [[Settled]] resolves with undefined. -/
def closeSettled (ok : Bool) (w : W V X R J) : W V X R J :=
  match w.settled with
  | none => w
  | some p =>
    if ok then settleP p (.ok c.undef) { w with settled := none }
    else { w with settled := none, log := w.log ++ [.lost p] }

/-- Whether the batch that was current in `a` still is in `b`. -/
def sameBatch (a b : MS V X R) : Bool := a.bopen && b.bopen && decide (a.bid = b.bid)

/-- The machine goes from `w.m` to `m'` by an operation of the program. If the current batch of `w` was
  flushed (`ok`: and its processing completed), its [[Settled]] is dealt with. If `m'` has a new
  current batch, EnsureBatch queued the microtask that flushes it, unless IsFlushingSync is true
  (step 1.c of sec-ensurebatch, req batch.microtask). -/
def commit (ok : Bool) (m' : MS V X R) (w : W V X R J) : W V X R J :=
  let w1 := if w.m.bopen && !sameBatch w.m m' then closeSettled c ok w else w
  { w1 with
    m := m'
    log := w1.log ++ (m'.ev.drop w.m.ev.length).map .m
    q := if m'.bopen && !sameBatch w.m m' && !w1.sync then w1.q ++ [.batch m'.bid] else w1.q }

/-- ScheduleEffect ensures the batch (step 2 of sec-scheduleeffect); the machine does it only where a
  source is written. -/
def norm (m : MS V X R) : MS V X R := if m.sched = [] then m else ensureBatch m

/-- Whether an exception that propagates out of an operation that started in `a` came from a flush that
  the operation performed (an effect that is created calls `flushSync()`): a round was in progress
  (`frames`), or the round limit was exceeded, or a round was made and the batch is still current. -/
def flushDied (a S : MS V X R) : Bool :=
  !S.frames.isEmpty || decide (c.g.limit < S.count) || (decide (0 < S.count) && sameBatch a S)

/-- An exception of the function of an effect that is created leaves the current batch as it is: it is
  not an exception of a flush (step 3 of sec-flushbatch does not apply). `held` (instrumentation)
  records the effects that are dirty but not scheduled, as `drop` does. -/
def unwind (S : MS V X R) : MS V X R :=
  { S with held := S.held ++ (List.range S.next).filter (fun e => S.live e && S.dirtyB e && !decide (e ∈ S.sched)),
           frames := [], stk := [], exc := false, count := 0 }

/-- The end of the creation or the destruction of an effect. -/
def endOp (a S : MS V X R) : MS V X R :=
  norm (if S.exc then (if flushDied c a S then drop S else unwind S) else { S with count := 0 })

/-- The creation or the destruction of an effect from outside any reaction. -/
def effOp (t : Task V X) (w : W V X R J) : W V X R J × Except J J :=
  let S := go c.g c.fuel t w.m
  (commit c (!(S.exc && flushDied c w.m S)) (endOp c w.m S) w, if S.exc then .error c.flushErr else .ok c.undef)

/-- Whether the first round of a flush ends without an exception: the processing of the batch
  completes, and step 10 of ProcessBatch is reached (sec-processbatch). An exception of a later round,
  whose batch was created by the user effects of this one, does not matter for [[Settled]]. -/
def firstRound (m : MS V X R) : Bool :=
  match c.fuel with
  | 0 => false
  | n + 1 => if m.sched = [] then true else !decide (c.g.limit < m.count) && !(go c.g n .round (roundStart c.g m)).exc

/-- Flush() (step 4 of sec-flush): if there is a current batch, FlushBatch, which goes on until no batch
  is left; the result is undefined, or the exception that ended the flush. -/
def flushNow (w : W V X R J) : W V X R J × Except J J :=
  if w.m.bopen then
    let S := go c.g c.fuel .flush w.m
    (commit c (firstRound c w.m) (settle S) w, if S.exc then .error c.flushErr else .ok c.undef)
  else (w, .ok c.undef)

/-- Step 3.c.ii of Flush (sec-flush): the batch that the callback leaves behind is flushed in a
  microtask, unless an enclosing `flushSync` will flush it. -/
def requeue (w : W V X R J) : W V X R J :=
  if w.m.bopen && !w.sync then { w with q := w.q ++ [.batch w.m.bid] } else w

/-- Flush(fn) for a truthy `fn` (step 3 of sec-flush); `call` is Call(fn, undefined). -/
def flushCall (call : W V X R J → W V X R J × Except J J) (w : W V X R J) : W V X R J × Except J J :=
  let r1 := flushNow c { w with sync := true }
  match r1.2 with
  | .error x => ({ r1.1 with sync := w.sync }, .error x)
  | .ok _ =>
    let r2 := call r1.1
    match r2.2 with
    | .error x => (requeue { r2.1 with sync := w.sync }, .error x)
    | .ok v =>
      let r3 := flushNow c r2.1
      ({ r3.1 with sync := w.sync }, match r3.2 with | .error x => .error x | .ok _ => .ok v)

/-- ToBoolean of the argument of `flushSync` (step 3 of sec-flush); an absent argument is `undefined`. -/
def argTruthy : Option J → Bool
  | some v => c.truthy v
  | none => c.truthy c.undef

/-- Flush(a) for an argument that is absent or is not a function (sec-flush): step 3 applies if
  ToBoolean(a) is true, and the call then throws a TypeError. -/
def flushArg (a : Option J) (w : W V X R J) : W V X R J × Except J J :=
  if argTruthy c a = true then
    flushCall c (fun w1 => (w1, .error c.typeErr)) w
  else
    let r := flushNow c { w with sync := true }
    ({ r.1 with sync := w.sync }, r.2)

/-- `tick()` (sec-tick): a new promise, resolved by a microtask, or, in async mode, by an animation
  frame or a timeout. -/
def tickW (w : W V X R J) : W V X R J :=
  if c.async then { newP w with timers := w.timers ++ [w.proms.length] }
  else { newP w with q := w.q ++ [.tickGo w.proms.length] }

/-- `settled()` (sec-settled): EnsureBatch, then the promise of its [[Settled]], created if it is
  null. -/
def settledW (w : W V X R J) : W V X R J × Nat :=
  let w1 := commit c true (ensureBatch w.m) w
  match w1.settled with
  | some p => (w1, p)
  | none => ({ newP w1 with settled := some w1.proms.length }, w1.proms.length)

/-- `p.then(f)`: `f` is queued if `p` is settled, and otherwise waits. -/
def thenW (p : Nat) (f : Except J J → HP V X J) (w : W V X R J) : W V X R J :=
  match w.proms[p]? with
  | some (.done r) => { w with q := w.q ++ [.job (f r)] }
  | some (.pending fs) => { w with proms := w.proms.set p (.pending (fs ++ [f])) }
  | none => w

/-- Runs a program to its end; the completion is a value or an exception. -/
def exec : HP V X J → W V X R J → W V X R J × Except J J
  | .ret v, w => (w, .ok v)
  | .throw x, w => (w, .error x)
  | .log v next, w => exec next { w with log := w.log ++ [.out v] }
  | .set i v next, w => exec next (commit c true (wr c.g false w.m i v) w)
  | .assign d v next, w => exec next (commit c true (asgE c.g d v w.m) w)
  | .get s k, w => exec (k (readE c.g false s w.m).2) (commit c true (readE c.g false s w.m).1 w)
  | .mount t k, w => let r := effOp c (.spawn t) w; exec (k r.2) r.1
  | .destroy e next, w => exec next (effOp c (.destroyE e) w).1
  | .flushSync a k, w => let r := flushArg c a w; exec (k r.2) r.1
  | .flushSyncFn fn k, w => let r := flushCall c (exec fn) w; exec (k r.2) r.1
  | .micro job next, w => exec next { w with q := w.q ++ [.job job] }
  | .resolved v k, w => exec (k w.proms.length) { w with proms := w.proms ++ [.done (.ok v)] }
  | .tick k, w => exec (k w.proms.length) (tickW c w)
  | .settled k, w => let r := settledW c w; exec (k r.2) r.1
  | .then_ p f next, w => exec next (thenW p f w)

/-- An exception that reaches the top of a task is reported. -/
def report (r : W V X R J × Except J J) : W V X R J :=
  match r.2 with
  | .error x => { r.1 with log := r.1.log ++ [.uncaught x] }
  | .ok _ => r.1

/-- A task of the program from the top (an event handler, a script). -/
def task (h : HP V X J) (w : W V X R J) : W V X R J := report (exec c h w)

/-- Runs a microtask. The flush of a batch is performed only if the batch has not been flushed by then
  (step 1.c of sec-ensurebatch, req batch.microtask). -/
def runMT : MT V X J → W V X R J → W V X R J
  | .batch b, w => if w.m.bopen && decide (w.m.bid = b) then report (flushNow c w) else w
  | .tickGo p, w => let r := flushNow c w; settleP p r.2 r.1
  | .job h, w => task c h w

/-- The first microtask of the queue runs. -/
def microtask (w : W V X R J) : W V X R J :=
  match w.q with
  | [] => w
  | t :: q => runMT c t { w with q := q }

/-- `n` microtasks run. -/
def microtasks : Nat → W V X R J → W V X R J
  | 0, w => w
  | n + 1, w => microtasks n (microtask c w)

/-- An animation frame callback or a timeout of `tick()` in async mode runs (step 1 of sec-tick). It
  is a task, so the microtask queue is empty when it runs; `i` is the position of the promise. -/
def frame (i : Nat) (w : W V X R J) : W V X R J :=
  match w.q, w.timers[i]? with
  | [], some p => settleP p (.ok c.undef) { w with timers := w.timers.eraseIdx i }
  | _, _ => w

/-- The states that the host reaches between tasks and microtasks: a task of the program can run only
  when the microtask queue is empty, but the theorems do not need it. -/
inductive Reach : W V X R J → Prop
  | init (vals : Nat → V) : Reach (W.init vals)
  | task {w} (h : HP V X J) : Reach w → Reach (task c h w)
  | microtask {w} : Reach w → Reach (microtask c w)
  | frame {w} (i : Nat) : Reach w → Reach (frame c i w)

end

end SvelteReactivity.Pkg07Reactivity01
