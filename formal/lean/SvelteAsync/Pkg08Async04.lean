/-
  Annex D.9 (SvelteAsync), work package 08-async-04: evaluations with suspension points
  (sec-async-dependency-tracking, sec-async-expressions-warnings, sec-async-script-runtime,
  sec-getabortsignal).

  An evaluation of an async expression, of an async derived or of an instance script is a program
  (`EP`) that reads sources, deriveds and async deriveds (`Key`), awaits, calls async functions, awaits their promises (at once, later or
  never, so that functions run concurrently), calls `getAbortSignal()`, creates effects and reads the
  component context; it can catch errors. The expression itself is thread `0`, and every call of an
  async function is a new thread. `exec` runs one synchronous segment of a thread, `resume` continues
  a thread after an `await`. What the evaluation has done is also
  recorded as a trace (`Lab`), which says nothing about reactions: `Walk` defines the traces of a
  program without them. The theorems of `Pkg08Async04Eval.lean` compare what the runtime records
  (dependencies, warnings, errors) with positions of the trace.
-/
import SvelteAsync.ExtSignal

namespace SvelteAsync.Full.Pkg08Async04

open SvelteAsync (Rid)

/-! ## Programs -/

/-- How an `await` of a function is compiled (sec-async-expressions-warnings): `watched` in a component
  or a `.svelte.js` module, `ignored` when a `svelte-ignore await_reactivity_loss` comment covers it
  (async.warn.reactivity-loss-ignore), `foreign` in a plain JavaScript module, which is not compiled. -/
inductive AwK where
  | watched
  | ignored
  | foreign
  deriving DecidableEq, Repr

/-- How state is read (async.warn.reactivity-loss): by the code of the evaluation, inside `untrack`, or
  by a reaction while a batch is being processed (a `flushSync()` that the code calls). -/
inductive How where
  | plain
  | untracked
  | flushing
  deriving DecidableEq, Repr

/-- What needs the context of a component (async.script.function-context-lost): creating an effect
  needs an active effect, `getContext` needs a component context. -/
inductive Use where
  | effect
  | context
  deriving DecidableEq, Repr

/-- The error of a use without a context (async.script.function-context-lost, sec-effects,
  sec-context). -/
def Use.code : Use → String
  | .effect => "effect_orphan"
  | .context => "lifecycle_outside_component"

/-- Places of a `for await` statement (async.warn.reactivity-loss-for-await): `body` starts its body (or
  the code after the statement), `iter m` goes back to the iterator of a statement whose awaits are of
  the kind `m`. -/
inductive Mk where
  | body
  | iter (m : AwK)
  deriving DecidableEq, Repr

/-- The code of an evaluation (sec-async-dependency-tracking). `await m x k` awaits a promise (`x` names
  it); `spawn f k` calls an async function with the code `f`, which runs until its first await, and
  continues with the number of the call; `join h m k` awaits the promise of call `h` with an await of
  kind `m`. What can fail gives its error to the continuation, so that `try`/`catch` is expressible.
  JavaScript is not modelled: the continuations are arbitrary functions. -/
inductive EP (V : Type) where
  | ret (v : V)
  | throw (e : String)
  | read (s : Key) (h : How) (k : V → EP V)
  | getSig (k : Except String Rid → EP V)
  | use (u : Use) (k : Except String Unit → EP V)
  | await (m : AwK) (x : V) (k : Except String V → EP V)
  | spawn (f : EP V) (k : Nat → EP V)
  | join (h : Nat) (m : AwK) (k : Except String V → EP V)
  | mark (b : Mk) (k : EP V)

/-- A continuation without a `catch`: an error is thrown on (sec-async-dependency-tracking). -/
def uncaught {V A : Type} (k : A → EP V) : Except String A → EP V
  | .ok a => k a
  | .error e => .throw e

/-- `await f()` (sec-async-dependency-tracking): call an async function and await its promise at once. -/
def EP.call {V : Type} (f : EP V) (m : AwK) (k : V → EP V) : EP V := .spawn f (fun h => .join h m (uncaught k))

/-- A `for await` statement (async.warn.reactivity-loss-for-await) that makes at most `n` calls of `next`:
  call `i` runs `next i s`, whose result is awaited; the statement ends when `stop` holds for the
  result, and otherwise runs `body` and continues with the new local state. `m` is `ignored` when a
  `svelte-ignore` comment covers the statement. -/
def forAwait {V L : Type} (m : AwK) (next : Nat → L → EP V) (stop : V → Bool) (body : V → L → (L → EP V) → EP V)
    (k : L → EP V) : Nat → Nat → L → EP V
  | 0, _, s => .mark .body (k s)
  | n + 1, i, s =>
    .call (next i s) m (fun v =>
      .mark .body (if stop v then k s else body v s (fun s' => .mark (.iter m) (forAwait m next stop body k n (i + 1) s'))))

/-! ## Traces -/

/-- What an evaluation does, without any notion of reaction (sec-async-dependency-tracking): `rd s h v`
  a read that gave `v`; `sig r`, `use u r` a call that needs the context, with its result; `aw m r` the
  resumption after an await, with the value or the reason; `spawn j` the call `j` of an async
  function. -/
inductive Lab (V : Type) where
  | rd (s : Key) (h : How) (v : V)
  | sig (r : Except String Rid)
  | use (u : Use) (r : Except String Unit)
  | aw (m : AwK) (r : Except String V)
  | spawn (j : Nat)
  | mark (b : Mk)

/-- A trace, the newest label first (sec-async-dependency-tracking): each label with the thread that did
  it, `0` for the code of the expression itself and `j` for call `j` of an async function. -/
abbrev Trace (V : Type) := List (Nat × Lab V)

variable {V : Type}

/-- The resumption after an await (sec-async-dependency-tracking). -/
def Lab.isAw : Lab V → Bool
  | .aw _ _ => true
  | _ => false

/-- The resumption after a compiled await that no comment covers (async.warn.reactivity-loss). -/
def Lab.isWatched : Lab V → Bool
  | .aw .watched _ => true
  | _ => false

/-- The resumption after an await that a comment covers, or the return to the iterator of a `for await`
  statement that a comment covers, whose reads follow the awaits of the statement
  (async.warn.reactivity-loss-ignore, async.warn.reactivity-loss-for-await-ignore). -/
def Lab.isIgnored : Lab V → Bool
  | .aw .ignored _ | .mark (.iter .ignored) => true
  | _ => false

/-- What the label says of the reads that follow it (async.warn.reactivity-loss-ignore,
  async.warn.reactivity-loss-for-await-ignore): `true` if they follow a covered await, `false` if they
  follow a compiled await without a comment, nothing if they follow what the reads before follow. The
  return to the iterator of a `for await` statement counts as the awaits of that statement, whatever
  the awaits of its body were. -/
def Lab.cover : Lab V → Option Bool
  | .aw .ignored _ | .mark (.iter .ignored) => some true
  | .aw .watched _ | .mark (.iter _) => some false
  | _ => none

/-- The start of the body of a `for await` statement (sec-annex-e-async). -/
def Lab.isBody : Lab V → Bool
  | .mark .body => true
  | _ => false

/-- The return to the iterator of a `for await` statement (async.warn.reactivity-loss-for-await). -/
def Lab.isIter : Lab V → Bool
  | .mark (.iter _) => true
  | _ => false

/-- The result of code that has ended (sec-async-dependency-tracking). -/
def EP.res : EP V → Option (Except String V)
  | .ret v => some (.ok v)
  | .throw e => some (.error e)
  | _ => none

/-- The traces of a program `p` (sec-async-dependency-tracking), with the code at which each thread is:
  any thread may do the next step. No rule mentions a reaction, a context or a warning. -/
inductive Walk (p : EP V) : Trace V → List (EP V) → Prop where
  | start : Walk p [] [p]
  | rd {t cs i s h k} (v : V) : Walk p t cs → cs[i]? = some (.read s h k) → Walk p ((i, .rd s h v) :: t) (cs.set i (k v))
  | sig {t cs i k} (r : Except String Rid) : Walk p t cs → cs[i]? = some (.getSig k) →
      Walk p ((i, .sig r) :: t) (cs.set i (k r))
  | use {t cs i u k} (r : Except String Unit) : Walk p t cs → cs[i]? = some (.use u k) →
      Walk p ((i, .use u r) :: t) (cs.set i (k r))
  | aw {t cs i m x k} (r : Except String V) : Walk p t cs → cs[i]? = some (.await m x k) →
      Walk p ((i, .aw m r) :: t) (cs.set i (k r))
  | spawn {t cs i f k} : Walk p t cs → cs[i]? = some (.spawn f k) →
      Walk p ((i, .spawn cs.length) :: t) (cs.set i (k cs.length) ++ [f])
  | join {t cs i j m k c r} : Walk p t cs → cs[i]? = some (.join j m k) → cs[j]? = some c → c.res = some r →
      Walk p ((i, .aw m r) :: t) (cs.set i (k r))
  | mark {t cs i b k} : Walk p t cs → cs[i]? = some (.mark b k) → Walk p ((i, .mark b) :: t) (cs.set i k)

/-! ## The runtime -/

/-- What the runtime knows of a running thread (sec-async-dependency-tracking): whether the reactive
  context is `lost`, whether an await that the compiler marks (`wat`) or one that a comment covers
  (`past`) has been passed, whether the last compiled await is one that a comment covers (`ign`), and
  whether the code is in the body of a `for await` statement: its own (`body`) or one from which it was
  called (`outer`). -/
structure Act where
  lost : Bool := false
  wat : Bool := false
  ign : Bool := false
  past : Bool := false
  body : Bool := false
  outer : Bool := false
  deriving DecidableEq, Repr

/-- The activation of a called function: it runs in the context of its caller until its first await
  (async.expr.function-not-restored, async.script.function-context-lost). -/
def Act.callee (a : Act) : Act := ⟨a.lost, a.wat, a.ign, a.past, false, a.body || a.outer⟩

/-- The activation of thread `i` after a label. An await loses the context, except in the code of the
  expression itself (`i = 0`), where the runtime restores it (sec-async-dependency-tracking). -/
def Act.after (a : Act) (i : Nat) (l : Lab V) : Act :=
  { lost := a.lost || (l.isAw && decide (i ≠ 0))
    wat := a.wat || (l.isWatched && decide (i ≠ 0))
    ign := l.cover.getD a.ign
    past := a.past || l.isIgnored
    body := l.isBody || (a.body && !l.isIter)
    outer := a.outer }

/-- The state that an evaluation reads (sec-async-batch-view): `view` in its reactive context, `glob`
  without one (the last value written to a source). `id` is the evaluation, `dev` development mode. -/
structure World (V : Type) where
  view : Key → V
  glob : Key → V
  id : Rid
  dev : Bool

/-- An evaluation (sec-async-dependency-tracking): its threads, each with its activation and the code at
  which it has stopped, the first one being the expression itself; `sync` until the first await has
  been passed; its recorded dependencies; the number of warnings `await_reactivity_loss` that it
  caused (`warns`), and whether a read occurred for which the warning is implementation-defined
  (`free`, sec-annex-e-async); the number of effects it created; and its trace. -/
structure E (V : Type) where
  ths : List (Act × EP V)
  sync : Bool := true
  deps : List (Key × V) := []
  warns : Nat := 0
  free : Bool := false
  effs : Nat := 0
  tr : Trace V := []

/-- The activation of thread `i`. -/
def E.act (e : E V) (i : Nat) : Act := ((e.ths[i]?).map (·.1)).getD {}

/-- The code at which thread `i` is. -/
def E.code (e : E V) (i : Nat) : Option (EP V) := (e.ths[i]?).map (·.2)

/-- The outcome of an evaluation (sec-settlerun): that of the expression itself. Functions that it has
  called without awaiting them can still run. -/
def E.out (e : E V) : Option (Except String V) := (e.code 0).bind EP.res

/-- Thread `i` has done `l` and goes on with `q` (sec-async-dependency-tracking). -/
def E.move (e : E V) (i : Nat) (l : Lab V) (q : EP V) : E V :=
  { e with ths := e.ths.set i ((e.act i).after i l, q), tr := (i, l) :: e.tr }

/-- Thread `i` has called an async function with the code `f` and goes on with `q`
  (sec-async-dependency-tracking). -/
def E.fork (e : E V) (i : Nat) (f q : EP V) : E V :=
  { e with ths := e.ths.set i (e.act i, q) ++ [((e.act i).callee, f)], tr := (i, .spawn e.ths.length) :: e.tr }

/-- The read of `s` by thread `i` is one that the context loss hides (async.warn.reactivity-loss): a plain
  read, without the context, after a marked await, the last one not covered by a comment, of state that
  is not a dependency. -/
def lossAt (e : E V) (i : Nat) (s : Key) (h : How) : Bool :=
  decide (h = .plain) && (e.act i).lost && (e.act i).wat && !(e.act i).ign && !(e.deps.any (fun d => decide (d.1 = s)))

/-- Record a read of thread `i`, which goes on with `q` (sec-async-dependency-tracking,
  async.warn.reactivity-loss): it is a dependency if it is not in `untrack` and the context is active;
  in development mode, a hidden read warns, at most once per evaluation. For one in the body of a
  `for await` statement, or after an await that started after a covered one, the warning is
  implementation-defined (sec-async-expressions-warnings). -/
def noteRead (W : World V) (i : Nat) (s : Key) (h : How) (v : V) (q : EP V) (e : E V) : E V :=
  let open_ := (e.act i).past || ((e.act i).body || (e.act i).outer)
  { e.move i (.rd s h v) q with
    deps := if h = .plain ∧ (e.act i).lost = false then e.deps ++ [(s, v)] else e.deps
    warns := if W.dev && lossAt e i s h && !open_ then 1 else e.warns
    free := e.free || (W.dev && lossAt e i s h && open_) }

/-- Run a synchronous segment of thread `i` (sec-async-dependency-tracking): until the code awaits,
  returns or throws. The value of a read comes from the view of the batch while the context is active,
  and from the last writes otherwise. A called function runs until its first await before the caller
  goes on. `getAbortSignal` is GetAbortSignal() of `ExtSignal.lean`. -/
def exec (W : World V) : EP V → Nat → E V → E V
  | .read s h k, i, e =>
    let v := if (e.act i).lost then W.glob s else W.view s
    exec W (k v) i (noteRead W i s h v (k v) e)
  | .getSig k, i, e =>
    let r := getAbortSignal (if (e.act i).lost then none else some W.id) e.sync
    exec W (k r) i (e.move i (.sig r) (k r))
  | .use u k, i, e =>
    if (e.act i).lost then exec W (k (.error u.code)) i (e.move i (.use u (.error u.code)) (k (.error u.code)))
    else exec W (k (.ok ())) i
      { e.move i (.use u (.ok ())) (k (.ok ())) with effs := if u = .effect then e.effs + 1 else e.effs }
  | .spawn f k, i, e => exec W (k e.ths.length) i (exec W f e.ths.length (e.fork i f (k e.ths.length)))
  | .mark b k, i, e => exec W k i (e.move i (.mark b) k)
  | _, _, e => e

/-- Start an evaluation (sec-createasyncexpression, step 2.b). -/
def start (W : World V) (p : EP V) : E V := exec W p 0 { ths := [({}, p)] }

/-- Thread `i` is resumed after an await of kind `m` with `r`, and goes on with `q`
  (sec-async-dependency-tracking). -/
def E.wake (W : World V) (e : E V) (i : Nat) (m : AwK) (r : Except String V) (q : EP V) : E V :=
  exec W q i { e.move i (.aw m r) q with sync := false }

/-- Continue thread `i` of an evaluation (sec-async-dependency-tracking): the promise that it awaits has
  settled with `inp`; if it is the promise of a call, the thread is resumed when that call has ended,
  with its result. A thread that does not wait, or whose call has not ended, does not continue. -/
def resume (W : World V) (i : Nat) (inp : Except String V) (e : E V) : E V :=
  match e.code i with
  | some (.await m _ k) => e.wake W i m inp (k inp)
  | some (.join j m k) =>
    match (e.code j).bind EP.res with
    | some r => e.wake W i m r (k r)
    | none => e
  | _ => e

/-- The states of an evaluation of `p` (sec-createasyncexpression): started, and continued any number of
  times, in any thread, in any states of the world and with any settlements. -/
inductive Runs (dev : Bool) (p : EP V) : E V → Prop where
  | start (W : World V) : W.dev = dev → Runs dev p (start W p)
  | resume {e : E V} (W : World V) (i : Nat) (inp : Except String V) : W.dev = dev → Runs dev p e →
      Runs dev p (resume W i inp e)

/-! ## Positions of a trace -/

/-- A label of the trace, with everything before it, satisfies `P` (sec-async-dependency-tracking). -/
def At (P : Trace V → Nat × Lab V → Prop) (t : Trace V) : Prop := ∃ t2 l t1, t = t2 ++ l :: t1 ∧ P t1 l

/-- Every label of the trace, with everything before it, satisfies `P` (sec-async-dependency-tracking). -/
def All (P : Trace V → Nat × Lab V → Prop) (t : Trace V) : Prop := ∀ t2 l t1, t = t2 ++ l :: t1 → P t1 l

/-- At the end of the trace `t`, the code of thread `i` follows a label for which `good` holds
  (async.expr.function-not-restored, async.warn.reactivity-loss-ignore): the thread has done such a
  label itself, or it was called by a thread whose code followed one when it made the call. For the
  code of the expression itself, its own labels count only if `zero` holds. -/
inductive After (zero : Bool) (good : Lab V → Bool) : Trace V → Nat → Prop where
  | own {t t2 l t1 i} : t = t2 ++ (i, l) :: t1 → good l = true → (zero = true ∨ i ≠ 0) → After zero good t i
  | called {t t2 p t1 i} : t = t2 ++ (p, .spawn i) :: t1 → After zero good t1 p → After zero good t i

/-- Thread `i` is an async function that has been resumed after one of its own awaits, for which `good`
  holds, or was called by one that had been (async.expr.function-not-restored). -/
abbrev InFunctionAfter (good : Lab V → Bool) : Trace V → Nat → Prop := After false good

/-- As `InFunctionAfter`, but also for the code of the expression itself
  (async.warn.reactivity-loss-ignore). -/
abbrev InCodeAfter (good : Lab V → Bool) : Trace V → Nat → Prop := After true good

/-- The code of thread `i` follows a covered await, up to its next compiled await
  (async.warn.reactivity-loss-ignore, async.warn.reactivity-loss-for-await-ignore): the last label of the
  thread that says so (`Lab.cover`) says `true`, or there is none and the thread was called by code that
  followed a covered await. -/
inductive Covered : Trace V → Nat → Prop where
  | own {t t2 l t1 i} : t = t2 ++ (i, l) :: t1 → l.cover = some true → (∀ l', (i, l') ∈ t2 → l'.cover = none) → Covered t i
  | called {t t2 p t1 i} : t = t2 ++ (p, .spawn i) :: t1 → (∀ l', (i, l') ∈ t2 → l'.cover = none) → Covered t1 p → Covered t i

/-- Thread `i` is in the body of one of its `for await` statements or after one (sec-annex-e-async): a
  body has started, and the thread has not gone back to an iterator since. -/
def OwnBody (t : Trace V) (i : Nat) : Prop :=
  ∃ t2 t1, t = t2 ++ (i, .mark .body) :: t1 ∧ ∀ l, (i, l) ∈ t2 → l.isIter = false

/-- Thread `i` is in the body of a `for await` statement or after one, or was called from there
  (sec-annex-e-async). -/
inductive InLoopBody : Trace V → Nat → Prop where
  | own {t i} : OwnBody t i → InLoopBody t i
  | called {t t2 p t1 i} : t = t2 ++ (p, .spawn i) :: t1 → InLoopBody t1 p → InLoopBody t i

/-- Thread `i` was called from the body of a `for await` statement (sec-annex-e-async). -/
def CalledInBody (t : Trace V) (i : Nat) : Prop := ∃ t2 p t1, t = t2 ++ (p, .spawn i) :: t1 ∧ InLoopBody t1 p

/-- An await has been passed (sec-getabortsignal). -/
def HasAwait (t : Trace V) : Prop := ∃ l ∈ t, l.2.isAw = true

/-- The expression itself has been resumed after one of its awaits (async.abort.after-await). -/
def OwnAwait (t : Trace V) : Prop := ∃ m r, (0, .aw m r) ∈ t

/-- The context of thread `i` is active at the end of the trace (sec-async-dependency-tracking): it is not
  an async function after one of its awaits, nor called by one that was. -/
def Tracked (t : Trace V) (i : Nat) : Prop := ¬ InFunctionAfter Lab.isAw t i

/-- The label is a read of `s` with the value `v` that is a dependency (async.expr.context-restored). -/
def IsDep (s : Key) (v : V) : Trace V → Nat × Lab V → Prop := fun t1 l => l.2 = .rd s .plain v ∧ Tracked t1 l.1

/-- The label is a read that must warn (async.warn.reactivity-loss): a plain read inside an async
  function after a marked await of the function, not after a covered one (after which the warning is
  forbidden up to the next await, and implementation-defined from then on), not in the body of a
  `for await` statement, of state that the evaluation has not read as a dependency. -/
def IsLoss : Trace V → Nat × Lab V → Prop := fun t1 l =>
  ∃ s v, l.2 = .rd s .plain v ∧ InFunctionAfter Lab.isWatched t1 l.1 ∧ ¬ InCodeAfter Lab.isIgnored t1 l.1 ∧
    ¬ InLoopBody t1 l.1 ∧ ∀ v', ¬ At (IsDep s v') t1

end SvelteAsync.Full.Pkg08Async04
