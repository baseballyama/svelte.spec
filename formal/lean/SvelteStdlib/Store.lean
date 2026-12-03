/-
  Annex D (SvelteStdlib): the stores of `svelte/store` (sec-svelte-store): `writable`,
  `readable`, `derived` (automatic callbacks) and `get`, with the shared store notification
  queue, as a small-step machine. JavaScript is not formalized: the values are an abstract type
  `V`, SafeNotEqual is a parameter, the callbacks of `derived` are functions on `V`, and the
  subscriber callbacks of user code are programs of store actions (`Act`).
-/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace Store

/-- Pointwise update of a function from ids. -/
def upd {α : Type} (f : Nat → α) (i : Nat) (x : α) : Nat → α := fun j => if j = i then x else f j

@[simp] theorem upd_same {α : Type} (f : Nat → α) (i : Nat) (x : α) : upd f i x i = x := by simp [upd]
@[simp] theorem upd_other {α : Type} (f : Nat → α) (i j : Nat) (x : α) (h : j ≠ i) : upd f i x j = f j := by
  simp [upd, h]
theorem upd_apply {α : Type} (f : Nat → α) (i j : Nat) (x : α) : upd f i x j = if j = i then x else f j := rfl

/-- An action of user code: what a subscriber callback (or the program) does.
    * `set st v`: `store.set(v)` on the writable store `st` (sec-store-writable, StoreSet);
    * `subscribe st cb`: `store.subscribe(run)` where `run` is the callback `cb` (StoreSubscribe,
      sec-storesubscribe); the subscription gets the next subscription id;
    * `unsubscribe h`: calls the unsubscriber returned by the `h`-th `subscribe` action (counting
      from 0, in the order in which they ran);
    * `get st`: `get(store)` (sec-store-get). -/
inductive Act (V : Type) where
  | set (st : Nat) (v : V)
  | subscribe (st : Nat) (cb : Nat)
  | unsubscribe (h : Nat)
  | get (st : Nat)
  deriving Repr

/-- The kind of a store.
    * `writable init start stop`: `writable(init, start)` (sec-store-writable) whose start
      function calls `set` synchronously with the values `start`, in order, and returns a stop
      function iff `stop` (a `readable` store is a writable store without `set`,
      sec-store-readable);
    * `derived deps fn`: `derived(deps, fn)` (sec-store-derived) with an automatic callback
      (fewer than two parameters), as a function of the list of the values of the dependencies
      (for a single store, a list of one value). -/
inductive Kind (V : Type) where
  | writable (init : V) (start : List V) (stop : Bool)
  | derived (deps : List Nat) (init : V) (fn : List V → V)

/-- A configuration: the stores (ids `0` to `n - 1`), the subscriber callbacks of user code, and
    SafeNotEqual (sec-safenotequal), a parameter: on JavaScript values it is the negation of
    SafeEquals (sec-safeequals). -/
structure Cfg (V : Type) where
  n : Nat
  kind : Nat → Kind V
  cb : Nat → V → List (Act V)
  safeNeq : V → V → Bool

/-- A configuration is well formed when the dependencies of each derived store were created
    before it (`derived` takes existing stores, so the store graph is acyclic). -/
def Cfg.WF {V : Type} (c : Cfg V) : Prop :=
  ∀ st, st < c.n → ∀ deps init fn, c.kind st = .derived deps init fn → ∀ d ∈ deps, d < st

/-- The kind of a subscription (a subscriber record, sec-store-records): a run callback `cb` of user
    code made by the `h`-th `subscribe` action, the run callback of `get` (sec-store-get), or the run callback of dependency `i` in
    the started period `p` of a derived store (step 7 of DerivedStart, sec-derivedstart). -/
inductive SubKind where
  | user (cb h : Nat)
  | getter
  | dep (p i : Nat)
  deriving DecidableEq, Repr

/-- A subscriber record and the store it is subscribed to. -/
structure Sub where
  store : Nat
  kind : SubKind

/-- One execution of DerivedStart (sec-derivedstart), a **period**: its variables `started`,
    `values` (by index, `none` before the first value), `pending` and `unsubscribers` (the ids of
    the subscriptions to the dependencies), for the derived store `store`. -/
structure Period (V : Type) where
  store : Nat
  started : Bool
  vals : Nat → Option V
  pending : List Nat
  subs : List Nat

/-- A store record (sec-store-records): [[Value]], [[Subscribers]] (subscription ids in order),
    whether it is started ([[Stop]] is not null) and, for a derived store, its current period. -/
structure SSt (V : Type) where
  value : V
  subs : List Nat
  started : Bool
  period : Nat

/-- The observable events: a call of a user run callback (the number of the `subscribe` action,
    callback, value), a
    call of a start function and of a stop function of a writable store, a call of the callback
    of a derived store with its first argument, and the result of `get`. -/
inductive Ev (V : Type) where
  | call (sub cb : Nat) (v : V)
  | start (st : Nat)
  | stop (st : Nat)
  | fn (st : Nat) (args : List V)
  | got (st : Nat) (v : V)
  deriving Repr, DecidableEq

/-- The state: the store records, the subscriptions, the periods, the store notification queue
    (sec-store-notification-queue) with the index of the next notification to deliver, and
    instrumentation: every notification ever enqueued (`enq`) and delivered (`dlv`), and the
    events (`log`). -/
structure St (V : Type) where
  store : Nat → SSt V
  sub : Nat → Sub
  nSubs : Nat
  per : Nat → Period V
  nPer : Nat
  queue : List (Nat × V)
  dIdx : Nat
  enq : List (Nat × V)
  dlv : List (Nat × V)
  log : List (Ev V)
  users : List (Option Nat)

/-- The control stack of the machine: user actions still to run, the delivery loop of step 7 of
    StoreSet (sec-storeset), a call of `sync` of a period (step 7.a.iii of DerivedStart), and the
    return of the `h`-th `subscribe` action, after which user code holds its unsubscriber (the
    run callback is called, and runs its actions, before `subscribe` returns). -/
inductive Ctl (V : Type) where
  | act (a : Act V)
  | deliver
  | sync (p : Nat)
  | bind (h sid : Nat)

variable {V : Type}

/-- The initial state: no subscriptions, no period, every store with its initial value. -/
def init (c : Cfg V) : St V :=
  { store := fun st => ⟨match c.kind st with
      | .writable v _ _ => v
      | .derived _ v _ => v, [], false, 0⟩,
    sub := fun _ => ⟨0, .getter⟩, nSubs := 0,
    per := fun _ => ⟨0, false, fun _ => none, [], []⟩, nPer := 0,
    queue := [], dIdx := 0, enq := [], dlv := [], log := [], users := [] }

/-- Step 6 of StoreSet for one subscriber: its invalidate callback (for a dependency of a period,
    "add i to pending", step 7.b of DerivedStart; nothing for other subscribers), then the
    notification is appended to the queue. -/
def notify (σ : St V) (sid : Nat) (v : V) : St V :=
  let σ := match (σ.sub sid).kind with
    | .dep p i =>
      if i ∈ (σ.per p).pending then σ
      else { σ with per := upd σ.per p { σ.per p with pending := (σ.per p).pending ++ [i] } }
    | _ => σ
  { σ with queue := σ.queue ++ [(sid, v)], enq := σ.enq ++ [(sid, v)] }

/-- StoreSet(S, v) (sec-storeset), steps 1 to 6; the Boolean is `deliver` of step 5, so that the
    caller runs step 7 (the delivery loop) when it is true. -/
def storeSet (c : Cfg V) (σ : St V) (st : Nat) (v : V) : St V × Bool :=
  let s := σ.store st
  if c.safeNeq s.value v then
    let σ := { σ with store := upd σ.store st { s with value := v } }
    if s.started then
      (s.subs.foldl (fun σ sid => notify σ sid v) σ, σ.queue.isEmpty)
    else (σ, false)
  else (σ, false)

/-- The first argument of the callback of a derived store: the values of its dependencies. -/
def args [Inhabited V] (pd : Period V) (deps : List Nat) : List V :=
  (List.range deps.length).map (fun i => (pd.vals i).getD default)

/-- The run callback of dependency `i` of period `p` (step 7.a of DerivedStart): store the value
    and remove `i` from pending. The Boolean says whether `sync` is called (step 7.a.iii: the
    period is started). -/
def depRun (σ : St V) (p i : Nat) (v : V) : St V × Bool :=
  let pd := σ.per p
  let pd' := { pd with vals := upd pd.vals i (some v), pending := pd.pending.erase i }
  ({ σ with per := upd σ.per p pd' }, pd.started)

/-- `sync` of DerivedStart (step 5): if nothing is pending, call the callback and `set` its
    result. The Boolean is `deliver` of the StoreSet. -/
def sync [Inhabited V] (c : Cfg V) (σ : St V) (p : Nat) : St V × Bool :=
  let pd := σ.per p
  if pd.pending = [] then
    match c.kind pd.store with
    | .derived deps _ fn =>
      let a := args pd deps
      storeSet c { σ with log := σ.log ++ [.fn pd.store a] } pd.store (fn a)
    | .writable .. => (σ, false)
  else (σ, false)

/-- The final value of a writable store after its start function calls `set` with each value of
    `vs` while it is not started (StoreSet returns after step 2). -/
def startValue (c : Cfg V) (v : V) : List V → V
  | [] => v
  | w :: ws => startValue c (if c.safeNeq v w then w else v) ws

/-- Steps 2 and 3 of StoreSubscribe (sec-storesubscribe): a new subscriber record, appended to
    [[Subscribers]]. -/
def addSub (σ : St V) (st : Nat) (k : SubKind) : St V :=
  { σ with sub := upd σ.sub σ.nSubs ⟨st, k⟩, nSubs := σ.nSubs + 1,
           store := upd σ.store st { σ.store st with subs := (σ.store st).subs ++ [σ.nSubs] } }

/-- The start function of a writable store (step 4 of StoreSubscribe): it calls `set` with the
    values `vs` while the store is not started, and the store is started. -/
def startWritable (c : Cfg V) (σ : St V) (st : Nat) (vs : List V) : St V :=
  let s := σ.store st
  { σ with store := upd σ.store st { s with value := startValue c s.value vs, started := true },
           log := σ.log ++ [.start st] }

/-- Step 7 of DerivedStart (sec-derivedstart) for dependency `d` with index `i` of period `p`:
    SubscribeToStore (sec-subscribetostore), whose `subscribe` delivers the current value of the
    dependency to the run callback of the period, and the unsubscriber is recorded. `sub` is
    StoreSubscribe for the dependencies (`subscribe` with less fuel); a dependency that was not
    created before the derived store `st` (impossible in a well-formed configuration) is
    skipped. -/
def depStep (sub : St V → Nat → SubKind → St V × Nat) (st p : Nat) (σ : St V) (x : Nat × Nat) : St V :=
  if x.1 < st then
    let r := sub σ x.1 (.dep p x.2)
    let σ := r.1
    let pd := σ.per p
    let σ := { σ with per := upd σ.per p { pd with subs := pd.subs ++ [r.2] } }
    (depRun σ p x.2 (σ.store x.1).value).1
  else σ

/-- Steps 1 to 4 of DerivedStart (sec-derivedstart): a new period of the derived store `st`. -/
def newPeriod (σ : St V) (st : Nat) : St V :=
  { σ with per := upd σ.per σ.nPer ⟨st, false, fun _ => none, [], []⟩, nPer := σ.nPer + 1 }

/-- Step 7 of DerivedStart: the subscriptions to the dependencies, in order. -/
def derivedLoop (sub : St V → Nat → SubKind → St V × Nat) (st p : Nat) (deps : List Nat) (σ : St V) : St V :=
  (deps.zip (List.range deps.length)).foldl (depStep sub st p) σ

/-- Step 8 of DerivedStart: `started` is set to true. -/
def startPeriod (σ : St V) (p : Nat) : St V :=
  { σ with per := upd σ.per p { (σ.per p) with started := true } }

/-- The call of the callback of a derived store is logged. -/
def logFn (σ : St V) (st : Nat) (a : List V) : St V := { σ with log := σ.log ++ [.fn st a] }

/-- Step 4.b of StoreSubscribe for a derived store: it is started, in period `p`. -/
def finishStart (σ : St V) (st p : Nat) : St V :=
  { σ with store := upd σ.store st { (σ.store st) with started := true, period := p } }

/-- The start function of a derived store: DerivedStart (sec-derivedstart) in a new period
    (step 9 calls `sync`, which calls the callback, since nothing is pending), then the store is
    started. -/
def startDerived [Inhabited V] (c : Cfg V) (sub : St V → Nat → SubKind → St V × Nat) (σ : St V) (st : Nat)
    (deps : List Nat) (fn : List V → V) : St V :=
  let p := σ.nPer
  let σ3 := startPeriod (derivedLoop sub st p deps (newPeriod σ st)) p
  let a := args (σ3.per p) deps
  finishStart (storeSet c (logFn σ3 st a) st (fn a)).1 st p

/-- StoreSubscribe (sec-storesubscribe) for subscriptions made by the stores themselves and by
    user code, up to step 4 (the start function); step 5 (the run callback) is made by the
    caller (`depStep`, `callRun`). Returns the state and the id of the new subscription. The
    recursion goes to the dependencies of a derived store, which were created before it; with
    fuel greater than the id of the store, the fuel never runs out (`Cfg.WF`). -/
def subscribe [Inhabited V] (c : Cfg V) : Nat → St V → Nat → SubKind → St V × Nat
  | 0, σ, st, k => (addSub σ st k, σ.nSubs)
  | f + 1, σ, st, k =>
    let σ1 := addSub σ st k
    let σ2 :=
      if (σ.store st).subs.isEmpty then
        match c.kind st with
        | .writable _ vs _ => startWritable c σ1 st vs
        | .derived deps _ fn => startDerived c (subscribe c f) σ1 st deps fn
      else σ1
    (σ2, σ.nSubs)

/-- The stop function of a derived store: step 10 of DerivedStart (unsubscribe from every
    dependency; `started` is set to false first, see sec-annex-d-stdlib-simplifications). `unsub`
    is the unsubscriber (`unsubscribe` with less fuel). -/
def stopDerived (unsub : St V → Nat → St V) (σ : St V) (st p : Nat) : St V :=
  let pd := σ.per p
  let σ := { σ with per := upd σ.per p { pd with started := false } }
  pd.subs.foldl (fun σ sid' => if (σ.sub sid').store < st then unsub σ sid' else σ) σ

/-- The unsubscriber of a subscription (step 6 of StoreSubscribe): remove it, and if it was the
    last one, stop the store (call the stop function of a writable store, or that of
    DerivedStart). -/
def unsubscribe (c : Cfg V) : Nat → St V → Nat → St V
  | fuel, σ, sid =>
    let st := (σ.sub sid).store
    let s := σ.store st
    if sid ∈ s.subs then
      let s := { s with subs := s.subs.erase sid }
      if s.subs = [] ∧ s.started = true then
        let σ := { σ with store := upd σ.store st { s with started := false } }
        match c.kind st with
        | .writable _ _ stop => if stop then { σ with log := σ.log ++ [.stop st] } else σ
        | .derived .. =>
          match fuel with
          | 0 => σ
          | f + 1 => stopDerived (unsubscribe c f) σ st s.period
      else { σ with store := upd σ.store st s }
    else σ

/-- The run callback of a subscription with value `v` (step 7.b.ii of StoreSet, step 5 of
    StoreSubscribe): a user callback is logged and its actions are run next; a dependency of a
    period runs `depRun`, then `sync` if the period is started. -/
def callRun (c : Cfg V) (σ : St V) (sid : Nat) (v : V) : St V × List (Ctl V) :=
  match (σ.sub sid).kind with
  | .user cb h => ({ σ with log := σ.log ++ [.call h cb v] }, (c.cb cb v).map .act)
  | .getter => (σ, [])
  | .dep p i =>
    let r := depRun σ p i v
    (r.1, if r.2 then [.sync p] else [])

/-- A user action. -/
def execAct [Inhabited V] (c : Cfg V) (σ : St V) : Act V → St V × List (Ctl V)
  | .set st v =>
    match c.kind st with
    | .writable .. =>
      let r := storeSet c σ st v
      (r.1, if r.2 then [.deliver] else [])
    | .derived .. => (σ, [])
  | .subscribe st cb =>
    let h := σ.users.length
    let r := subscribe c (st + 1) σ st (.user cb h)
    let r' := callRun c { r.1 with users := r.1.users ++ [none] } r.2 (r.1.store st).value
    (r'.1, r'.2 ++ [.bind h r.2])
  | .unsubscribe h =>
    match σ.users[h]? with
    | some (some sid) => (unsubscribe c ((σ.sub sid).store + 1) σ sid, [])
    | _ => (σ, [])
  | .get st =>
    let r := subscribe c (st + 1) σ st .getter
    let v := (r.1.store st).value
    let σ := unsubscribe c ((r.1.sub r.2).store + 1) r.1 r.2
    ({ σ with log := σ.log ++ [.got st v] }, [])

/-- One step of the machine; `none` when the control stack is empty. The delivery loop takes the
    next notification of the queue, or, when every notification has been delivered, empties the
    queue (step 7.c of StoreSet). -/
def step [Inhabited V] (c : Cfg V) (σ : St V) : List (Ctl V) → Option (St V × List (Ctl V))
  | [] => none
  | .act a :: k =>
    let r := execAct c σ a
    some (r.1, r.2 ++ k)
  | .deliver :: k =>
    match σ.queue[σ.dIdx]? with
    | some (sid, v) =>
      let σ := { σ with dIdx := σ.dIdx + 1, dlv := σ.dlv ++ [(sid, v)] }
      let r := callRun c σ sid v
      some (r.1, r.2 ++ .deliver :: k)
    | none => some ({ σ with queue := [], dIdx := 0 }, k)
  | .sync p :: k =>
    let r := sync c σ p
    some (r.1, (if r.2 then [.deliver] else []) ++ k)
  | .bind h sid :: k => some ({ σ with users := σ.users.set h (some sid) }, k)

/-- Runs the machine for at most `fuel` steps. -/
def run [Inhabited V] (c : Cfg V) : Nat → St V → List (Ctl V) → St V × List (Ctl V)
  | 0, σ, k => (σ, k)
  | f + 1, σ, k =>
    match step c σ k with
    | none => (σ, k)
    | some (σ', k') => run c f σ' k'

/-- The configurations reachable from the initial state and a program (a list of user actions). -/
inductive Reach [Inhabited V] (c : Cfg V) : St V → List (Ctl V) → Prop
  | init (prog : List (Act V)) : Reach c (init c) (prog.map .act)
  | step {σ k σ' k'} : Reach c σ k → step c σ k = some (σ', k') → Reach c σ' k'

end Store
end SvelteStdlib
