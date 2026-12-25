/-
  Annex D.10 (SvelteStdlib), work package 03-scoping-05: store subscriptions on the client
  (sec-store-subscriptions-client): Subscribe (sec-subscribe), the subscription table of a component
  instance and StoreGet (sec-storeget), with any stores, inside a machine of reactions.

  * A store (`Store`) is any code that calls the functions that `subscribe` received, at any time
    and with any values, keeps a state of its own, reads and writes signals and throws (`SCode`). Its
    `subscribe` returns any result (`Ret`): `undefined` or `null`, or an object that is a function
    or not and has any `unsubscribe` property. `writable` of `svelte/store` is one of them (in
    Pkg03Scoping05Writable.lean).
  * The code of the component (`Code`) reads and writes signals, evaluates store subscriptions,
    calls `store.set`, catches exceptions and logs values. It runs in event handlers and in the
    instance script, in deriveds, in effects and in teardown functions (`Mode`).
  * `runOps` runs a list of operations: handlers, flushes, and the creation and the destruction of
    effects and component instances (`Life`).

  `Cfg.fixed` selects the algorithm: with `true`, StoreGet as the specification writes it (sec-storeget); with
  `false`, the algorithm of svelte 5.59.2, which differs in three places (`passRun`, `openRec`, `readRec`)
  and violates requirements there. The theorems that need the specified algorithm have the hypothesis
  `cfg.fixed = true`; the others hold for both.

  Reactions are found out of date by comparing the versions of their dependencies, as in the
  machines of SvelteReactivity (IsDirty, sec-isdirty).
-/

set_option linter.unusedVariables false

namespace SvelteStdlib
namespace Pkg03Scoping05

/-! ## Values -/

/-- ECMAScript values. An `obj` is an object or a function with an identity; `negz` is -0. -/
inductive Val where
  | undef
  | null
  | bool (b : Bool)
  | num (n : Int)
  | negz
  | nan
  | str (s : String)
  | obj (o : Nat)
deriving DecidableEq, Repr, Inhabited

/-- `undefined` or `null` (steps 1, 3.c and 4 of StoreGet, sec-storeget). -/
def Val.nullish : Val → Bool
  | .undef => true
  | .null => true
  | _ => false

/-- The value 0 with either sign. -/
def Val.zero (v : Val) : Bool := v = .num 0 || v = .negz

/-- IsStrictlyEqual (ECMA-262): NaN is not equal to itself, and 0 is equal to -0. -/
def strictEq (a b : Val) : Bool := (a = b && a ≠ .nan) || (a.zero && b.zero)

/-- SafeEquals (sec-safeequals): NaN is equal to itself, and no object is. SameValue (ECMA-262),
    which step 3 of StoreGet uses, is equality of `Val`. -/
def safeEq (a b : Val) : Bool :=
  match a with
  | .nan => b = .nan
  | .obj _ => false
  | a => strictEq a b

/-- What code throws: a value of its own, a `TypeError`, a runtime error of Svelte with its code
    (sec-diagnostic-codes), or the error of a derived that reads itself. -/
inductive Exn where
  | user (v : Val)
  | typeError
  | code (c : String)
  | cyclic
deriving DecidableEq, Repr

/-- A completion: a value or an exception. -/
inductive Res where
  | ok (v : Val)
  | err (e : Exn)
deriving DecidableEq, Repr

/-! ## Stores -/

/-- The property `unsubscribe` of the object that `subscribe` returned: a value for which ToBoolean
    gives false (also a missing property), a function, or another value for which it gives true. -/
inductive UProp where
  | falsy
  | method
  | truthy
deriving DecidableEq, Repr

/-- An object that `subscribe` returned: whether it is a function, and its property `unsubscribe`. -/
structure RObj where
  fn : Bool
  prop : UProp
deriving DecidableEq, Repr

/-- The result of `subscribe` (sec-store-contract): `undefined` or `null`, or an object. -/
inductive Ret where
  | nullish
  | obj (o : RObj)
deriving DecidableEq, Repr

/-- The code of the methods of a store. A store has a value and a list of subscriptions of its own;
    `run h v` calls the function that the `h`-th call of `subscribe` received. An exception of a
    write or of a call of `run` is passed to the rest of the code. -/
inductive SCode where
  | ret (r : Ret)
  | throw (v : Val)
  | cur (k : Val → SCode)
  | keep (v : Val) (k : SCode)
  | opens (k : List Nat → SCode)
  | hold (l : List Nat) (k : SCode)
  | read (i : Nat) (k : Val → SCode)
  | write (i : Nat) (v : Val) (k : Res → SCode)
  | run (h : Nat) (v : Val) (k : Res → SCode)

/-- A store (sec-store-contract): `subscribe` as the `h`-th call of `subscribe` of the program, the
    unsubscriber (or `unsubscribe` method) that this call returned, and `set`. -/
structure Store where
  subscribe : Nat → SCode
  unsub : Nat → SCode
  set : Val → SCode

/-! ## Code of the component -/

/-- The operations of the code of a component: Get and Set of the signal `i`, a read of the derived
    `d`, the evaluation of the store subscription `n` of instance `i` whose store name has the value
    `v` (sec-storeget), a call of `store.set(v)`, an assignment of `v` to the state variable `k`
    that is the store name of the store subscription `n` of instance `i`, and `console.log(v)`. -/
inductive Act where
  | sig (i : Nat)
  | put (i : Nat) (v : Val)
  | der (d : Nat)
  | store (i n : Nat) (v : Val)
  | set (s : Nat) (v : Val)
  | assign (i n k : Nat) (v : Val)
  | say (v : Val)
deriving DecidableEq, Repr

/-- The code of a function: the rest of the code receives the completion of each operation. -/
inductive Code where
  | ret (v : Val)
  | throw (v : Val)
  | act (a : Act) (k : Res → Code)

/-! ## The state -/

/-- A source: a signal of user code, or [[Source]] of the record of the store subscription `n` of
    instance `i` (sec-store-subscriptions-client). -/
inductive Src where
  | sig (i : Nat)
  | rcd (i n : Nat)
deriving DecidableEq, Repr

/-- The value and the version of a source (sec-reactivity-sources). -/
structure Cell where
  val : Val
  ver : Nat

/-- What a reaction depends on. -/
inductive On where
  | src (x : Src)
  | der (d : Nat)
deriving DecidableEq, Repr

/-- The code that made a read: the code of the component, `subscribe`, an unsubscriber, or `set`. -/
inductive By where
  | code
  | subscribe (h : Nat)
  | unsub (h : Nat)
  | set (s : Nat)
deriving DecidableEq, Repr

/-- A recorded dependency (AddDependency, sec-adddependency), with the version that the read saw
    and the code that made the read. -/
structure Dep where
  on : On
  ver : Nat
  from_ : By
deriving DecidableEq, Repr

/-- The events. For the store subscription `n` of instance `i`: `get v`, StoreGet with the store
    `v` got past step 3.a; `change v`, StoreGet found another store (step 3); `sub h s`, the `h`-th
    call of `subscribe`, on the store `s`; `clear`, step 3.c.i; `assign v` and `drop`, the
    subscription is ended by an assignment of its store name (store.sub.store-change). `run h v`:
    the store passed `v` to the function that the `h`-th call received; `stale h v`: this
    subscription is not the current one of its record; `refused h v`: Set threw; `got h v`: the
    subscription is that of step 4, `peek h s`. `unsub h this`: a call of the function or method
    that ends the subscription `h`, with the object it returned as `this` or without a `this` value.
    `destroy i`, `gone i`: the start and the end of the destruction of the subscriptions of instance
    `i`. The others: evaluations, runs, teardowns, creations and destructions, calls of `set`, logged
    values and exceptions. -/
inductive Ev where
  | get (i n : Nat) (v : Val)
  | change (i n : Nat) (v : Val)
  | sub (h i n s : Nat)
  | clear (i n : Nat)
  | assign (i n : Nat) (v : Val)
  | drop (i n : Nat)
  | run (h i n : Nat) (v : Val)
  | stale (h : Nat) (v : Val)
  | refused (h : Nat) (v : Val)
  | got (h : Nat) (v : Val)
  | peek (h s : Nat)
  | unsub (h : Nat) (this : Option Nat)
  | destroy (i : Nat)
  | gone (i : Nat)
  | evalD (d : Nat)
  | runE (e : Nat)
  | tear (e : Nat)
  | mount (e : Nat)
  | stop (e : Nat)
  | setCall (s : Nat) (v : Val)
  | say (v : Val)
  | threw (e : Exn)
deriving DecidableEq, Repr

/-- A call of `subscribe`: the store, the record that it belongs to, whether it is the one of step 4
    of StoreGet (`tmp`), the variable `first` of step 3.d.i, the last value passed to it in step 4,
    the object that it returned, and the number of times its unsubscriber was called. -/
structure Sub where
  i : Nat
  n : Nat
  s : Nat
  tmp : Bool
  first : Bool
  got : Val
  res : Option RObj
  closed : Nat

/-- A record of a subscription table (sec-store-subscriptions-client): [[Store]]; [[Unsubscribe]],
    the unsubscriber of a subscription or (`none`) a function that does nothing; and the current
    subscription. [[Source]] is `Src.rcd i n`. -/
structure Rec where
  store : Val
  unsub : Option Nat
  cur : Option Nat

/-- The state of a store: its value and its subscriptions. -/
structure Mem where
  cur : Val
  opens : List Nat

/-- A derived (sec-reactivity-deriveds). -/
structure DerS where
  ran : Bool
  res : Res
  ver : Nat
  deps : List Dep

/-- An effect (sec-reactivity-effects): `sched`, it is new; `armed`, its last run left a teardown. -/
structure EffS where
  alive : Bool
  sched : Bool
  armed : Bool
  deps : List Dep

/-- The state. `keys i` is the list of the names of the records of the table of instance `i`, newest
    first; `gone i`, instance `i` has been destroyed; `prev` has the values before the first write
    of each source since the last batch, and `view` those of the teardown view (sec-teardown-view);
    `log` has the events, newest first. -/
structure St where
  cell : Src → Cell
  tbl : Nat → Nat → Rec
  keys : Nat → List Nat
  gone : Nat → Bool
  sub : Nat → Sub
  nsub : Nat
  mem : Nat → Mem
  der : Nat → DerS
  eff : Nat → EffS
  prev : List (Src × Val)
  view : List (Src × Val)
  flushing : Bool
  log : List Ev

/-- What the destruction or creation of a part of the component does: create an effect, destroy an
    effect (its teardown runs), destroy the subscription table of an instance (the end of the
    destruction of the instance), or run code (the instance script). -/
inductive Life where
  | mount (e : Nat)
  | stop (e : Nat)
  | close (i : Nat)
  | code (c : Code)

/-- A program. `dev`: development mode. `eager`: an assignment of a store name ends the previous
    subscription at once, which store.sub.store-change allows. `callable o`: `subscribe` of the
    object `o` is callable, and `sto o` is then the store. Deriveds and effects have code; an effect
    can have a teardown function, and can be a block, whose value creates and destroys (`life`). -/
structure Cfg where
  dev : Bool
  fixed : Bool
  eager : Bool
  callable : Nat → Bool
  sto : Nat → Store
  nDer : Nat
  der : Nat → Code
  nEff : Nat
  eff : Nat → Code
  tear : Nat → Option Code
  life : Nat → Val → List Life
  limit : Nat

/-- Where code runs: whether reads are recorded, whether a derived is evaluated (writes throw,
    sec-checkmutation), and whether a teardown runs (reads see the teardown view). -/
structure Mode where
  tr : Bool
  der : Bool
  tear : Bool
deriving DecidableEq, Repr

def Mode.handler : Mode := ⟨false, false, false⟩
def Mode.effect : Mode := ⟨true, false, false⟩
def Mode.derived : Mode := ⟨true, true, false⟩
def Mode.teardown : Mode := ⟨false, false, true⟩
/-- Untrack (sec-untrack): reads are not recorded, and writes are allowed. -/
def Mode.untrack (md : Mode) : Mode := ⟨false, false, md.tear⟩

/-! ## Updates of the state -/

def upd {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) : α → β := fun x => if x = a then b else f x

def note (e : Ev) (st : St) : St := { st with log := e :: st.log }
def setRec (st : St) (i n : Nat) (r : Rec) : St := { st with tbl := fun i' n' => if i' = i ∧ n' = n then r else st.tbl i' n' }
def setSub (st : St) (h : Nat) (q : Sub) : St := { st with sub := upd st.sub h q }
def dropView (st : St) (x : Src) : St := { st with view := st.view.filter (·.1 ≠ x) }

/-- The value that a read of a source sees: in a teardown, the entry of the teardown view if there
    is one (TeardownValue step 2, sec-teardownvalue). -/
def readSrc (md : Mode) (st : St) (x : Src) : Val :=
  if md.tear then ((st.view.find? (·.1 = x)).map (·.2)).getD (st.cell x).val else (st.cell x).val

/-- The dependency that a read of a source records. -/
def track (md : Mode) (st : St) (x : Src) (b : By) : List Dep :=
  if md.tr then [⟨.src x, (st.cell x).ver, b⟩] else []

/-- "Set the value of the source to v without notifying its dependents" (steps 3.c.i and 3.d.ii of
    StoreGet, sec-storeget). -/
def silent (st : St) (x : Src) (v : Val) : St := { st with cell := upd st.cell x ⟨v, (st.cell x).ver⟩ }

/-- InternalSet with a value that is not equal (sec-internalset): a new version, and
    RecordPreviousValue. -/
def writeSrc (md : Mode) (st : St) (x : Src) (v : Val) : St :=
  let old := (st.cell x).val
  let known := st.prev.any (·.1 = x)
  { st with
    cell := upd st.cell x ⟨v, (st.cell x).ver + 1⟩
    prev := if known then st.prev else (x, old) :: st.prev
    view :=
      if md.tear then st.view.filter (·.1 ≠ x)
      else if st.flushing && !known then (x, old) :: st.view.filter (·.1 ≠ x)
      else st.view }

/-- [[Equals]] of a source: SafeEquals for the source of a store subscription
    (sec-store-subscriptions-client), IsStrictlyEqual for a signal. -/
def srcEq : Src → Val → Val → Bool
  | .sig _, a, b => strictEq a b
  | .rcd _ _, a, b => safeEq a b

/-- Set (sec-set), with CheckMutation (sec-checkmutation): `state_unsafe_mutation` while a derived is
    evaluated. -/
def setSrc (md : Mode) (st : St) (x : Src) (v : Val) : Res × St :=
  if md.der then (.err (.code "state_unsafe_mutation"), st)
  else if srcEq x (st.cell x).val v then (.ok .undef, if md.tear then dropView st x else st)
  else (.ok .undef, writeSrc md st x v)

/-! ## Calls of stores -/

/-- A call, by the store `s`, of the function that the `h`-th call of `subscribe` received: *run* of
    step 3.d.ii of StoreGet (sec-storeget), or the function that keeps the value of step 4. A store
    has only the functions that it received. *run* does nothing when its
    subscription is not the current one of the record (`Cfg.fixed`); in svelte 5.59.2 a store that
    has been replaced can change the value of the store subscription (store.sub.value). -/
def passRun (cfg : Cfg) (md : Mode) (s h : Nat) (v : Val) (st : St) : Res × St :=
  let q := st.sub h
  if h < st.nsub ∧ q.s = s then
    if q.tmp then (.ok .undef, note (.got h v) (setSub st h { q with got := v }))
    else if cfg.fixed ∧ (st.tbl q.i q.n).cur ≠ some h then (.ok .undef, note (.stale h v) st)
    else if q.first then (.ok .undef, note (.run h q.i q.n v) (silent st (.rcd q.i q.n) v))
    else
      match setSrc md st (.rcd q.i q.n) v with
      | (.err e, st) => (.err e, note (.refused h v) st)
      | (.ok w, st) => (.ok w, note (.run h q.i q.n v) st)
  else (.ok .undef, st)

/-- Runs the code of a method of the store `s`: its completion, the dependencies recorded, and the
    state. `b` says which method it is. -/
def sexec (cfg : Cfg) (md : Mode) (b : By) (s : Nat) : SCode → St → Except Exn Ret × List Dep × St
  | .ret r, st => (.ok r, [], st)
  | .throw v, st => (.error (.user v), [], st)
  | .cur k, st => sexec cfg md b s (k (st.mem s).cur) st
  | .keep v k, st => sexec cfg md b s k { st with mem := upd st.mem s { st.mem s with cur := v } }
  | .opens k, st => sexec cfg md b s (k (st.mem s).opens) st
  | .hold l k, st => sexec cfg md b s k { st with mem := upd st.mem s { st.mem s with opens := l } }
  | .read i k, st =>
    let r := sexec cfg md b s (k (readSrc md st (.sig i))) st
    (r.1, track md st (.sig i) b ++ r.2.1, r.2.2)
  | .write i v k, st =>
    let w := setSrc md st (.sig i) v
    sexec cfg md b s (k w.1) w.2
  | .run h v k, st =>
    let w := passRun cfg md s h v st
    sexec cfg md b s (k w.1) w.2

/-- What the unsubscriber that Subscribe returns for the result `o` of the `h`-th call does (steps 2
    to 4 of Subscribe, sec-subscribe): with a property `unsubscribe` for which ToBoolean gives true,
    Invoke(result, "unsubscribe"), which passes `o` as `this`; otherwise a call of `o` itself. `none`:
    the call throws a `TypeError`. -/
def target (h : Nat) (o : RObj) : Option (Option Nat) :=
  match o.prop with
  | .method => some (some h)
  | .truthy => none
  | .falsy => if o.fn then some none else none

/-- A call of the unsubscriber that Subscribe returned for the `h`-th call of `subscribe`. -/
def callUnsub (cfg : Cfg) (md : Mode) (h : Nat) (st : St) : Option Exn × List Dep × St :=
  let q := st.sub h
  let st := setSub st h { q with closed := q.closed + 1 }
  match q.res.bind (target h) with
  | none => (some .typeError, [], st)
  | some this =>
    let r := sexec cfg md (.unsub h) q.s ((cfg.sto q.s).unsub h) (note (.unsub h this) st)
    (match r.1 with | .error e => some e | .ok _ => none, r.2.1, r.2.2)

/-- Subscribe (sec-subscribe) for the `h`-th call: step 1 calls `subscribe` as by Untrack, step 2
    throws a `TypeError` for `undefined` and `null`. The unsubscriber of steps 3 and 4 is
    `callUnsub`. An object without a callable `subscribe` gives a `TypeError` outside development
    mode (Annex E). -/
def subscribeTo (cfg : Cfg) (md : Mode) (h : Nat) (st : St) : Option Exn × List Dep × St :=
  let q := st.sub h
  if cfg.callable q.s then
    let r := sexec cfg md.untrack (.subscribe h) q.s ((cfg.sto q.s).subscribe h) st
    match r.1 with
    | .error e => (some e, r.2.1, r.2.2)
    | .ok .nullish => (some .typeError, r.2.1, r.2.2)
    | .ok (.obj o) => (none, r.2.1, setSub r.2.2 h { r.2.2.sub h with res := some o, first := false })
  else (some .typeError, [], st)

/-! ## StoreGet -/

/-- "Call record.[[Unsubscribe]]()" (step 3.a of StoreGet, sec-storeget), after which
    [[Unsubscribe]] is a function that does nothing. -/
def release (cfg : Cfg) (md : Mode) (i n : Nat) (st : St) : Option Exn × List Dep × St :=
  let r := st.tbl i n
  match r.unsub with
  | none => (none, [], st)
  | some h => callUnsub cfg md h (setRec st i n { r with unsub := none })

/-- A new call of `subscribe` on the store `s`. -/
def newSub (st : St) (i n s : Nat) (tmp : Bool) : St :=
  { st with sub := upd st.sub st.nsub ⟨i, n, s, tmp, true, .undef, none, 0⟩, nsub := st.nsub + 1 }

/-- Steps 3.b, 3.d.i and 3.d.ii of StoreGet (sec-storeget): the record holds the store, and the call
    of `subscribe` begins. The source is first set to `undefined` (`Cfg.fixed`); in svelte 5.59.2 the store
    subscription keeps the value of the previous store (store.sub.async-first-value). -/
def openRec (cfg : Cfg) (i n s : Nat) (st : St) : St :=
  let st := if cfg.fixed then silent st (.rcd i n) .undef else st
  note (.sub st.nsub i n s) (note (.get i n (.obj s)) (setRec (newSub st i n s false) i n ⟨.obj s, none, some st.nsub⟩))

/-- Steps 3.b and 3.c of StoreGet (sec-storeget) for `undefined`, `null` (and, outside development
    mode, any other value that is no object, which has no `subscribe`). -/
def clearRec (i n : Nat) (v : Val) (st : St) : St :=
  note (.clear i n) (note (.get i n v) (setRec (silent st (.rcd i n) .undef) i n ⟨v, none, none⟩))

/-- The record of `n` in the table of instance `i` is created if absent (step 2 of StoreGet). -/
def touch (i n : Nat) (st : St) : St :=
  if n ∈ st.keys i then st else { st with keys := upd st.keys i (n :: st.keys i) }

/-- The object of a value. -/
def Val.object : Val → Option Nat
  | .obj o => some o
  | _ => none

/-- IsCallable(store.subscribe) (step 1 of StoreGet, sec-storeget). -/
def shaped (cfg : Cfg) (v : Val) : Bool :=
  match v.object with
  | some o => cfg.callable o
  | none => false

/-- Step 4 of StoreGet (sec-storeget): subscribe, read the value passed to *run*, unsubscribe. -/
def peek (cfg : Cfg) (md : Mode) (i n s : Nat) (st : St) : Res × List Dep × St :=
  let h := st.nsub
  match subscribeTo cfg md h (note (.peek h s) (newSub st i n s true)) with
  | (some e, ds, st) => (.err e, ds, st)
  | (none, ds, st) =>
    match callUnsub cfg md h st with
    | (some e, ds', st) => (.err e, ds ++ ds', st)
    | (none, ds', st) => (.ok (st.sub h).got, ds ++ ds', st)

/-- Step 5 of StoreGet (sec-storeget): Get(record.[[Source]]), after the dependencies `ds`. The
    result for the store `undefined` or `null` is `undefined` (`Cfg.fixed`); in svelte 5.59.2 a teardown
    gets the value that the previous store had before the batch, and step 5 after the destruction of
    the instance its last value (store.sub.nullish). -/
def readRec (cfg : Cfg) (md : Mode) (i n : Nat) (v : Val) (ds : List Dep) (st : St) : Res × List Dep × St :=
  (.ok (if cfg.fixed && v.nullish then .undef else readSrc md st (.rcd i n)), ds ++ track md st (.rcd i n) .code, st)

/-- Steps 3.b to 3.d and 5 of StoreGet (sec-storeget). -/
def reopen (cfg : Cfg) (md : Mode) (i n : Nat) (v : Val) (ds : List Dep) (st : St) : Res × List Dep × St :=
  match v.object with
  | none =>
    if v.nullish then readRec cfg md i n v ds (clearRec i n v st)
    else (.err .typeError, ds, clearRec i n v st)
  | some s =>
    let h := st.nsub
    match subscribeTo cfg md h (openRec cfg i n s st) with
    | (some e, ds', st) => (.err e, ds ++ ds', st)
    | (none, ds', st) => readRec cfg md i n v (ds ++ ds') (setRec st i n { st.tbl i n with unsub := some h })

/-- StoreGet(instance i, n, v) (sec-storeget), with the runtime error `store_invalid_shape` of step 1. -/
def storeGet (cfg : Cfg) (md : Mode) (i n : Nat) (v : Val) (st : St) : Res × List Dep × St :=
  if cfg.dev && !v.nullish && !shaped cfg v then (.err (.code "store_invalid_shape"), [], st)
  else
    let st := touch i n st
    if st.gone i then
      if v.nullish then readRec cfg md i n v [] st
      else
        match v.object with
        | some s => peek cfg md i n s st
        | none => (.err .typeError, [], st)
    else if (st.tbl i n).store = v then readRec cfg md i n v [] (note (.get i n v) st)
    else
      match release cfg md i n (note (.change i n v) st) with
      | (some e, ds, st) => (.err e, ds, st)
      | (none, ds, st) => reopen cfg md i n v ds st

/-! ## Code -/

/-- `store.set(v)`. -/
def callSet (cfg : Cfg) (md : Mode) (s : Nat) (v : Val) (st : St) : Res × List Dep × St :=
  if cfg.callable s then
    let r := sexec cfg md (.set s) s ((cfg.sto s).set v) (note (.setCall s v) st)
    (match r.1 with | .error e => .err e | .ok _ => .ok .undef, r.2.1, r.2.2)
  else (.err .typeError, [], st)

/-- The end of a subscription by an assignment of its store name: the record holds no store. -/
def dropRec (i n : Nat) (st : St) : St :=
  note (.drop i n) (setRec (silent st (.rcd i n) .undef) i n ⟨.null, none, none⟩)

/-- An assignment of `v` to the store name of a store subscription, a state variable. With
    `Cfg.eager` the previous subscription is unsubscribed at once if the store is another one
    (store.sub.store-change). The record then holds no store, so that the next evaluation
    subscribes also when the previous store has been assigned again. -/
def assignName (cfg : Cfg) (md : Mode) (i n k : Nat) (v : Val) (st : St) : Res × List Dep × St :=
  match setSrc md st (.sig k) v with
  | (.err e, st) => (.err e, [], st)
  | (.ok _, st) =>
    if cfg.eager && !st.gone i && (st.tbl i n).store ≠ v then
      match release cfg md i n (note (.assign i n v) st) with
      | (some e, ds, st) => (.err e, ds, st)
      | (none, ds, st) => (.ok v, ds, dropRec i n st)
    else (.ok v, [], st)

/-- One operation of the code of the component; `rd` reads a derived. -/
def doAct (cfg : Cfg) (rd : Mode → Nat → St → Res × List Dep × St) (md : Mode) : Act → St → Res × List Dep × St
  | .sig i, st => (.ok (readSrc md st (.sig i)), track md st (.sig i) .code, st)
  | .put i v, st => let r := setSrc md st (.sig i) v; (r.1, [], r.2)
  | .der d, st => rd md d st
  | .store i n v, st => storeGet cfg md i n v st
  | .set s v, st => callSet cfg md s v st
  | .assign i n k v, st => assignName cfg md i n k v st
  | .say v, st => (.ok .undef, [], note (.say v) st)

/-- Runs the code of a function: its completion, the dependencies recorded, in order, and the state. -/
def exec (cfg : Cfg) (rd : Mode → Nat → St → Res × List Dep × St) (md : Mode) : Code → St → Res × List Dep × St
  | .ret v, st => (.ok v, [], st)
  | .throw v, st => (.err (.user v), [], st)
  | .act a k, st =>
    let r := doAct cfg rd md a st
    let r' := exec cfg rd md (k r.1) r.2.2
    (r'.1, r.2.1 ++ r'.2.1, r'.2.2)

/-! ## Deriveds -/

/-- IsDirty (sec-isdirty), step by step: whether every dependency has the version that the reaction
    saw. A derived is brought up to date first (`rf`). -/
def depsOk (rf : Nat → St → St) : List Dep → St → Bool × St
  | [], st => (true, st)
  | d :: ds, st =>
    match d.on with
    | .src x => if (st.cell x).ver = d.ver then depsOk rf ds st else (false, st)
    | .der j =>
      let st := rf j st
      if (st.der j).ver = d.ver then depsOk rf ds st else (false, st)

def setDer (st : St) (d : Nat) (s : DerS) : St := { st with der := upd st.der d s }

/-- Whether a new result keeps the version of a derived (SetDerivedValue, sec-setderivedvalue). -/
def sameRes : Res → Res → Bool
  | .ok a, .ok b => strictEq a b
  | _, _ => false

/-- UpdateDerived (sec-updatederived): the result and the dependencies of an evaluation. -/
def commit (st : St) (d : Nat) (r : Res) (ds : List Dep) : St :=
  let o := st.der d
  if o.ran && sameRes o.res r then setDer st d { o with deps := ds }
  else setDer st d ⟨true, r, o.ver + 1, ds⟩

/-- Get of the derived `d` (sec-get), for deriveds below the bound: the function of a derived reads
    only deriveds with smaller numbers, and a read of another one throws. A teardown evaluates the
    function without storing the result (step 3.c of TeardownValue, sec-teardownvalue). -/
def readDer (cfg : Cfg) : Nat → Mode → Nat → St → Res × List Dep × St
  | 0, _, _, st => (.err .cyclic, [], st)
  | b + 1, md, d, st =>
    if d = b then
      if md.tear then
        let r := exec cfg (readDer cfg b) ⟨false, true, true⟩ (cfg.der b) (note (.evalD b) st)
        (r.1, [], r.2.2)
      else
        let c := if (st.der b).ran then depsOk (fun j st => (readDer cfg b .handler j st).2.2) (st.der b).deps st else (false, st)
        let st :=
          if c.1 then c.2
          else
            let r := exec cfg (readDer cfg b) .derived (cfg.der b) (note (.evalD b) c.2)
            commit r.2.2 b r.1 r.2.1
        ((st.der b).res, if md.tr then [⟨.der b, (st.der b).ver, .code⟩] else [], st)
    else readDer cfg b md d st

/-- Runs code that can read every derived. -/
def execAll (cfg : Cfg) (md : Mode) (c : Code) (st : St) : Res × List Dep × St :=
  exec cfg (readDer cfg cfg.nDer) md c st

/-! ## Effects and instances -/

def setEff (st : St) (e : Nat) (s : EffS) : St := { st with eff := upd st.eff e s }

/-- The log entry of an exception that nothing catches. -/
def noteErr (r : Res) (st : St) : St :=
  match r with
  | .ok _ => st
  | .err e => note (.threw e) st

/-- RunTeardown (sec-runteardown). -/
def runTear (cfg : Cfg) (e : Nat) (st : St) : St :=
  if (st.eff e).armed then
    let st := setEff st e { st.eff e with armed := false }
    match cfg.tear e with
    | none => st
    | some c =>
      let r := execAll cfg .teardown c (note (.tear e) st)
      noteErr r.1 r.2.2
  else st

/-- The unsubscriber of every record of the table, in the order in which the records were created. An
    exception does not keep the others from being called. -/
def releaseAll (cfg : Cfg) (i : Nat) : List Nat → St → St
  | [], st => st
  | n :: ns, st =>
    let r := release cfg .teardown i n st
    releaseAll cfg i ns (match r.1 with | none => r.2.2 | some e => note (.threw e) r.2.2)

/-- The destruction of a component instance, after that of its effects: every subscription of its
    table is unsubscribed (store.sub.unsubscribe-destroy). -/
def close (cfg : Cfg) (i : Nat) (st : St) : St :=
  if st.gone i then st
  else
    let st := releaseAll cfg i (st.keys i).reverse (note (.destroy i) st)
    note (.gone i) { st with gone := upd st.gone i true }

/-- One creation or destruction. -/
def doLife (cfg : Cfg) (st : St) : Life → St
  | .mount e => if (st.eff e).alive then st else note (.mount e) (setEff st e ⟨true, true, false, []⟩)
  | .stop e =>
    if (st.eff e).alive then runTear cfg e (note (.stop e) (setEff st e { st.eff e with alive := false }))
    else st
  | .close i => close cfg i st
  | .code c => let r := execAll cfg .handler c st; noteErr r.1 r.2.2

/-- Runs an effect (RunEffect, sec-runeffect): the teardown of its last run, its function, and for a
    block what its value creates and destroys. -/
def runEff (cfg : Cfg) (e : Nat) (st : St) : St :=
  let st := runTear cfg e st
  let r := execAll cfg .effect (cfg.eff e) (note (.runE e) st)
  let st := setEff r.2.2 e { r.2.2.eff e with sched := false, armed := true, deps := r.2.1 }
  match r.1 with
  | .ok v => (cfg.life e v).foldl (doLife cfg) st
  | .err x => note (.threw x) (setEff st e { st.eff e with armed := false })

/-- The visit of an effect by a flush: it runs if it is new or a dependency has changed. -/
def visit (cfg : Cfg) (st : St) (e : Nat) : St :=
  if (st.eff e).alive then
    if (st.eff e).sched then runEff cfg e st
    else
      let c := depsOk (fun j st => (readDer cfg cfg.nDer .handler j st).2.2) (st.eff e).deps st
      if c.1 then c.2 else runEff cfg e c.2
  else st

/-- The number of runs of effects so far. -/
def runs (st : St) : Nat := (st.log.filter fun | .runE _ => true | _ => false).length

/-- One batch (sec-processbatch): the teardown view is made of the values before the writes of the
    batch, and every effect is visited. -/
def batch (cfg : Cfg) (st : St) : St :=
  (List.range cfg.nEff).foldl (visit cfg) { st with view := st.prev, prev := [], flushing := true }

/-- The batches of a flush, until one runs no effect, at most `k`. -/
def rounds (cfg : Cfg) : Nat → St → St
  | 0, st => st
  | k + 1, st =>
    let st' := batch cfg st
    if runs st' = runs st then st' else rounds cfg k st'

/-- Flush (sec-flush). -/
def flush (cfg : Cfg) (st : St) : St :=
  { rounds cfg cfg.limit st with view := [], flushing := false }

/-- An operation of a program: an event handler (or other code outside reactions), a flush, or a
    creation or destruction outside a flush. -/
inductive Op where
  | code (c : Code)
  | flush
  | life (l : Life)

def doOp (cfg : Cfg) (st : St) : Op → St
  | .code c => doLife cfg st (.code c)
  | .flush => flush cfg st
  | .life l => doLife cfg st l

/-- Runs a program. -/
def runOps (cfg : Cfg) (ops : List Op) (st : St) : St := ops.foldl (doOp cfg) st

/-- The start: signals and stores have their initial values; no record, no effect. -/
def init (sig cur : Nat → Val) : St where
  cell := fun | .sig i => ⟨sig i, 0⟩ | .rcd _ _ => ⟨.undef, 0⟩
  tbl _ _ := ⟨.null, none, none⟩
  keys _ := []
  gone _ := false
  sub _ := ⟨0, 0, 0, true, true, .undef, none, 0⟩
  nsub := 0
  mem s := ⟨cur s, []⟩
  der _ := ⟨false, .err .cyclic, 0, []⟩
  eff _ := ⟨false, false, false, []⟩
  prev := []
  view := []
  flushing := false
  log := []

end Pkg03Scoping05
end SvelteStdlib
