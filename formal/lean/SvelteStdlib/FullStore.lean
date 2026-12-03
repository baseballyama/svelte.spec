/-
  Annex D (SvelteStdlib, area "full"): the parts of `svelte/store` that the store machine of
  SvelteStdlib/Store.lean leaves out: invalidate callbacks of user code (steps 6 and 7 of StoreSet,
  sec-storeset), derived stores whose callback sets the value itself (DerivedStart with auto
  false, sec-derivedstart) and their restart, and `toStore` in both variants of step 3.a of its
  client variant and in its server variant (sec-store-tostore). Values are a type `V` with a decidable equality: they stand
  for primitive values other than NaN, for which SafeNotEqual (sec-safenotequal) and the negation
  of IsStrictlyEqual are both inequality (sec-annex-d-stdlib-javascript).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace FullStore

variable {V : Type} [DecidableEq V]

/-! ### Invalidate callbacks (sec-storeset, steps 6 and 7) -/

/-- What the invalidate callback of a subscriber does when it is called: unsubscribe a
    subscriber, or subscribe a new subscriber (whose own invalidate callback does nothing). (sec-storeset steps 6 and 7) -/
inductive IAct where
  | unsub (id : Nat)
  | sub
  deriving DecidableEq, Repr

/-- The observable calls: an invalidate callback, and a run callback with a value. (sec-storeset, sec-storesubscribe) -/
inductive Ev (V : Type) where
  | inv (id : Nat)
  | run (id : Nat) (v : V)
  deriving DecidableEq, Repr

/-- A writable store whose start function does nothing (sec-store-writable): [[Value]], the
    subscriber records in subscription order ([[Subscribers]], each with an id, increasing in
    subscription order, and the actions of its invalidate callback), the next id, and the log. -/
structure WS (V : Type) where
  value : V
  subs : List (Nat × List IAct)
  next : Nat
  log : List (Ev V)

/-- StoreSubscribe (sec-storesubscribe) step 3 and step 5: append a record and call its run
    callback with the value. -/
def subscribe (σ : WS V) (acts : List IAct) : WS V :=
  { σ with subs := σ.subs ++ [(σ.next, acts)], next := σ.next + 1, log := σ.log ++ [.run σ.next σ.value] }

/-- The unsubscriber of a record (step 6.a of StoreSubscribe). (sec-storesubscribe step 6.a) -/
def unsubscribe (σ : WS V) (id : Nat) : WS V := { σ with subs := σ.subs.filter (·.1 != id) }

/-- The actions of an invalidate callback. (sec-storesubscribe) -/
def doActs (σ : WS V) : List IAct → WS V
  | [] => σ
  | .unsub j :: as => doActs (unsubscribe σ j) as
  | .sub :: as => doActs (subscribe σ []) as

/-- Step 6 of StoreSet: the records are visited as `Set.prototype.forEach` visits a set: the next
    record visited is the first one, in subscription order, after the last one visited, so records
    appended during the step are visited and records removed before they are visited are not.
    Each visited record has its invalidate callback called and a notification queued. `fuel`
    bounds the number of visits. -/
def visit : Nat → Option Nat → WS V × List (Nat × V) → WS V × List (Nat × V)
  | 0, _, r => r
  | fuel + 1, last, (σ, q) =>
    match σ.subs.find? (fun r => match last with | none => true | some l => decide (l < r.1)) with
    | none => (σ, q)
    | some (id, acts) =>
      let σ := doActs { σ with log := σ.log ++ [.inv id] } acts
      visit fuel (some id) (σ, q ++ [(id, σ.value)])

/-- StoreSet(S, newValue) (sec-storeset) for a set that is not made during a delivery (the queue is
    empty, so `deliver` is true): step 1 (SafeNotEqual), step 2, step 3 (not started when there is
    no subscriber), step 6 (`visit`) and step 7 (the run callbacks of the queued notifications, in
    order). The fuel of step 6 is the number of records plus the number of subscriptions that
    invalidate callbacks can make. -/
def storeSet (σ : WS V) (v : V) : WS V :=
  if σ.value == v then σ
  else
    let σ := { σ with value := v }
    if σ.subs = [] then σ
    else
      let fuel := σ.subs.length + (σ.subs.map (fun r => r.2.length)).sum + 1
      let (σ, q) := visit fuel none (σ, [])
      { σ with log := σ.log ++ q.map (fun p => Ev.run p.1 p.2) }

/-! ### Derived stores whose callback sets the value (sec-derivedstart, auto false) -/

/-- A derived store `derived(a, fn, initialValue)` over one writable store `a`, whose callback
    `fn` has two or more parameters: when called with the value x of `a`, it calls `set` with
    `setNow x` if that is not none, and returns a cleanup function when `cleanup` is true. (sec-store-derived, sec-derivedstart) -/
structure DCfg (V : Type) where
  setNow : V → Option V
  cleanup : Bool

/-- The observable calls: `fn` with the value of the dependency, the cleanup function, and the run
    callback of a subscriber of the derived store with a value. (sec-derivedstart) -/
inductive DEv (V : Type) where
  | fn (x : V)
  | cleanup
  | run (v : V)
  deriving DecidableEq, Repr

/-- The state: the value of `a`, the value of the derived store, its number of subscribers, whether
    it is started, the cleanup of DerivedStart (step 4, `true` when it is a function returned by
    `fn`), and the log. (sec-derivedstart) -/
structure DS (V : Type) where
  a : V
  d : V
  n : Nat
  started : Bool
  hasCleanup : Bool
  log : List (DEv V)

/-- `sync` of DerivedStart (step 5, with pending empty): call the cleanup (5.b), call `fn` (5.d),
    which may call `set` (StoreSet of the derived store: SafeNotEqual, and a notification of its
    subscribers when it has some), and keep its result as the cleanup (5.f, 5.g). (sec-derivedstart step 5) -/
def sync (c : DCfg V) (σ : DS V) : DS V :=
  let σ := if σ.hasCleanup then { σ with log := σ.log ++ [DEv.cleanup] } else σ
  let σ := { σ with log := σ.log ++ [DEv.fn σ.a] }
  let σ := match c.setNow σ.a with
    | none => σ
    | some v =>
      if σ.d != v then { σ with d := v, log := σ.log ++ List.replicate σ.n (DEv.run v) } else σ
  { σ with hasCleanup := c.cleanup }

/-- A subscription to the derived store (StoreSubscribe): the first one starts it (DerivedStart:
    subscribe to `a`, whose run callback stores the value, then `sync`, steps 7 to 9), then the run
    callback receives the value (step 5). (sec-storesubscribe, sec-derivedstart) -/
def dsub (c : DCfg V) (σ : DS V) : DS V :=
  let σ := if σ.n = 0 then sync c { σ with started := true } else σ
  { σ with n := σ.n + 1, log := σ.log ++ [DEv.run σ.d] }

/-- An unsubscription: the last one stops the derived store (step 10 of DerivedStart:
    unsubscribe from `a`, call the cleanup, started := false). (sec-derivedstart step 10) -/
def dunsub (σ : DS V) : DS V :=
  if σ.n = 0 then σ
  else if σ.n = 1 then
    { σ with n := 0, started := false, hasCleanup := false,
             log := if σ.hasCleanup then σ.log ++ [DEv.cleanup] else σ.log }
  else { σ with n := σ.n - 1 }

/-- `a.set(x)`: StoreSet of `a`; when the derived store is started, the run callback of its
    subscription to `a` stores the value and calls `sync` (step 7.a). (sec-storeset, sec-derivedstart step 7.a) -/
def dset (c : DCfg V) (σ : DS V) (x : V) : DS V :=
  if σ.a == x then σ
  else
    let σ := { σ with a := x }
    if σ.started then sync c σ else σ

/-- The operations: a subscription, an unsubscription, and a `set` of the dependency (sec-storesubscribe, sec-storeset). -/
inductive DOp (V : Type) where
  | sub
  | unsub
  | set (x : V)

/-- One operation (sec-derivedstart). -/
def dstep (c : DCfg V) (σ : DS V) : DOp V → DS V
  | .sub => dsub c σ
  | .unsub => dunsub σ
  | .set x => dset c σ x

/-- A sequence of operations (sec-derivedstart). -/
def drun (c : DCfg V) (σ : DS V) : List (DOp V) → DS V
  | [] => σ
  | o :: os => drun c (dstep c σ o) os

/-- `derived(a, fn, initialValue)` with `a = writable(a0)`. (sec-store-derived) -/
def dinit (a0 init : V) : DS V := ⟨a0, init, 0, false, false, []⟩

/-! ### toStore (sec-store-tostore) -/

/-- The variant of step 3.a: this document compares the value of get with the store's current
    value; the reference implementation with the value get returned when `toStore` was called. (sec-store-tostore step 3.a) -/
inductive TPol where
  | spec
  | ref
  deriving DecidableEq, Repr

/-- The observable calls: a call of get, and the run callback of a subscriber with a value. (sec-store-tostore) -/
inductive TEv (V : Type) where
  | get
  | run (v : V)
  deriving DecidableEq, Repr

/-- `toStore(get)` in the client variant, where get returns the value of one source `g`: the store
    record (its value and number of subscribers), whether the root effect of step 3.d exists
    (`alive`), whether its render effect is dirty (a write to the source since it last ran), the
    value of get when `toStore` was called (`initial`), and the log. (sec-store-tostore) -/
structure TS (V : Type) where
  g : V
  value : V
  n : Nat
  alive : Bool
  dirty : Bool
  initial : V
  log : List (TEv V)

/-- `toStore(get)` (steps 1, 2 and 4): get is called once. (sec-store-tostore steps 1, 2 and 4) -/
def tinit (g : V) : TS V := ⟨g, g, 0, false, false, g, [.get]⟩

/-- StoreSet of the store of `toStore` (sec-storeset) called by the render effect: notify the
    subscribers when the store is started (it has subscribers). -/
def tset (σ : TS V) (v : V) : TS V :=
  if σ.value == v then σ
  else { σ with value := v, log := σ.log ++ List.replicate σ.n (TEv.run v) }

/-- A subscription: the first one calls start (step 3: get is called for `ran`, step 3.a, and by
    the render effect, step 3.d.i.1; the store is not started yet, so its set notifies no one),
    then the run callback receives the store's value. (sec-store-tostore step 3, sec-storesubscribe) -/
def tsub (pol : TPol) (σ : TS V) : TS V :=
  let σ :=
    if σ.n = 0 then
      let cmp := match pol with | .spec => σ.value | .ref => σ.initial
      let ran := cmp != σ.g
      let σ := { σ with log := σ.log ++ [TEv.get, TEv.get], alive := true, dirty := false }
      if ran && σ.value != σ.g then { σ with value := σ.g } else σ
    else σ
  { σ with n := σ.n + 1, log := σ.log ++ [TEv.run σ.value] }

/-- An unsubscription: the last one destroys the root effect (step 3.h). (sec-store-tostore step 3.h) -/
def tunsub (σ : TS V) : TS V :=
  if σ.n = 0 then σ
  else if σ.n = 1 then { σ with n := 0, alive := false, dirty := false }
  else { σ with n := σ.n - 1 }

/-- A write of the source read by get: the render effect becomes dirty if it exists. (sec-store-tostore step 3.d.i) -/
def twrite (σ : TS V) (v : V) : TS V := { σ with g := v, dirty := σ.alive }

/-- A flush (sec-flush): a dirty render effect runs (get, then set of the store). -/
def tflush (σ : TS V) : TS V :=
  if σ.alive && σ.dirty then tset { σ with dirty := false, log := σ.log ++ [TEv.get] } σ.g else σ

/-- The operations of the model (sec-store-tostore). -/
inductive TOp (V : Type) where
  | sub
  | unsub
  | write (v : V)
  | flush

/-- One operation (sec-store-tostore). -/
def tstep (pol : TPol) (σ : TS V) : TOp V → TS V
  | .sub => tsub pol σ
  | .unsub => tunsub σ
  | .write v => twrite σ v
  | .flush => tflush σ

/-- A sequence of operations (sec-store-tostore). -/
def trun (pol : TPol) (σ : TS V) : List (TOp V) → TS V
  | [] => σ
  | o :: os => trun pol (tstep pol σ o) os

/-! ### toStore, server variant (sec-store-tostore) -/

/-- The observable calls of `toStore(get, set)` in the server variant: the run callback of a
    subscriber with a value, and the set argument with a value. (sec-store-tostore, server variant) -/
inductive SEv (V : Type) where
  | run (v : V)
  | setArg (v : V)
  deriving DecidableEq, Repr

/-- The state of the server variant: the value of get now (it may change after `toStore` was
    called), the store record of step 1 (its [[Value]]) and the log. (sec-store-tostore, server variant) -/
structure SS (V : Type) where
  g : V
  value : V
  log : List (SEv V)

/-- Step 1 of the server variant: `writable(get())`. (sec-store-tostore, server variant step 1) -/
def sinit (g : V) : SS V := ⟨g, g, []⟩

/-- The operations: a subscription (StoreSubscribe, sec-storesubscribe: the run callback receives
    [[Value]]), `set(x)` (step 6.a of the client variant: the set argument itself), `update(fn)`
    (step 6.b.i: the set argument with fn applied to the value of get), and a change of what get
    returns. -/
inductive SOp (V : Type) where
  | sub
  | set (x : V)
  | update (f : V → V)
  | write (v : V)

/-- One operation (sec-store-tostore, server variant). -/
def sstep (σ : SS V) : SOp V → SS V
  | .sub => { σ with log := σ.log ++ [.run σ.value] }
  | .set x => { σ with log := σ.log ++ [.setArg x] }
  | .update f => { σ with log := σ.log ++ [.setArg (f σ.g)] }
  | .write v => { σ with g := v }

/-- A sequence of operations (sec-store-tostore, server variant). -/
def srun (σ : SS V) : List (SOp V) → SS V
  | [] => σ
  | o :: os => srun (sstep σ o) os

end FullStore
end SvelteStdlib
