/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-09: `writable` and `readable` of
  `svelte/store` (sec-store-writable-readable) as a machine that runs any user code.

  * Functions are objects of a heap: the functions `set`, `update` and `subscribe` of a store, the
    unsubscribers, and functions of user code. The run, invalidate, start, stop and update callbacks
    are arbitrary values that the program passes; the machine calls them with Call.
  * User code (`Code`) is any deterministic program: what a function does depends on its arguments
    and on everything that happened before (the log), and its code can call any function, create
    stores and functions, read properties and own property descriptors, catch exceptions and throw.
  * `run` executes the algorithms StoreSet (sec-storeset), StoreSubscribe (sec-storesubscribe), the unsubscriber and
    `update` step by step. The number `k` bounds the depth of the calls; `run` has no result if it is
    too small, and a result does not depend on it (`run_mono`).
  * The log has every call with the reason for it (`Why`) and the changes of the store records. A set
    is identified by the position of its event `wrote` in the log.

  The command `writable` runs `run`. See spec/93-annex-d-formal/10-stdlib.md.
-/
import SvelteStdlib.Pkg20StdlibReactivity08Objects
import SvelteStdlib.Store

namespace SvelteStdlib
namespace Pkg20StdlibReactivity09

open Pkg03Scoping05 (Val Exn Res safeEq strictEq)
open Pkg20StdlibReactivity08.Objects (toBool)
open Store (upd)

/-- What a function object is: a function that does nothing; a function of user code; `set`, `update` and `subscribe` of
    the store `s` (sec-store-writable, steps 3 to 5); the unsubscriber of the subscriber record `sid` of the
    store `s` (sec-storesubscribe, step 6). -/
inductive Fn where
  | noop
  | user (n : Nat)
  | set (s : Nat)
  | update (s : Nat)
  | subscribe (s : Nat)
  | unsub (s sid : Nat)
deriving DecidableEq, Repr

/-- A property descriptor of a data property (ECMA-262). -/
structure Desc where
  value : Val
  writable : Bool
  enumerable : Bool
  configurable : Bool
deriving DecidableEq, Repr

/-- The property that CreateDataPropertyOrThrow creates (ECMA-262). -/
def dataProp (v : Val) : Desc := ⟨v, true, true, true⟩

/-- An ordinary object with its own properties, and a function if `fn` is not `none`. -/
structure Obj where
  props : List (String × Desc)
  fn : Option Fn
deriving DecidableEq, Repr

/-- The reason for a call: user code calls the function; the start function (sec-storesubscribe step 4.a) or the stop
    function (step 6.b.i) of a store; the run callback of a record called by its own `subscribe` (step 5); the invalidate
    callback, called by the set `t` (sec-storeset step 6.a); the run callback, called to deliver the notification of the set `t`
    (step 7.b.ii); the argument of `update` (sec-store-writable step 4.a). -/
inductive Why where
  | user
  | start (s : Nat)
  | stop (s : Nat)
  | first (sid : Nat)
  | inv (t sid : Nat)
  | deliver (t sid : Nat)
  | upd (s : Nat)
deriving DecidableEq, Repr

/-- The events. `made s v start set update`: the store record `s` was created. `wrote s v`: step 2 of StoreSet.
    `join s sid run inv`, `leave s sid`: a record was added to, or removed from, [[Subscribers]]. `started s sid f`, `stopped s again`:
    [[Stop]] became `f` in the call of `subscribe` that created the record `sid`, or null (`again`: the store has subscribers then). `enq t sid v`: step 6.b of StoreSet for the set `t`.
    `call y f args`: Call(f, undefined, args); `threw y`: that call ended with an exception. -/
inductive Ev where
  | made (s : Nat) (v start set update : Val)
  | wrote (s : Nat) (v : Val)
  | join (s sid : Nat) (run inv : Val)
  | leave (s sid : Nat)
  | started (s sid : Nat) (f : Val)
  | stopped (s : Nat) (again : Bool)
  | enq (t sid : Nat) (v : Val)
  | call (y : Why) (f : Val) (args : List Val)
  | threw (y : Why)
deriving DecidableEq, Repr

/-- A store record (sec-store-records); `subs` are the numbers of the subscriber records, and `setFn`, `updFn` the functions of
    steps 3 and 4 of `writable`. -/
structure Rec where
  value : Val
  start : Val
  stop : Option Val
  subs : List Nat
  setFn : Val
  updFn : Val

/-- A subscriber record (sec-store-records), and the store that it belongs to. -/
structure Sub where
  store : Nat
  run : Val
  inv : Val

/-- The state: the heap and the number of the next object, the store records, the subscriber records, the store
    notification queue (sec-store-notification-queue; each notification with the set that made it) and the log. -/
structure World where
  heap : Nat → Option Obj
  next : Nat
  store : Nat → Rec
  nstore : Nat
  sub : Nat → Sub
  nsub : Nat
  queue : List (Nat × Nat × Val)
  log : List Ev

/-- The object 0 is a function that does nothing. -/
def noopFn : Val := .obj 0

/-- The program: user functions `n < nfn` are the objects `1` to `nfn`. Everything else is created by code. -/
def init (nfn : Nat) : World where
  heap := fun o => if o = 0 then some ⟨[], some .noop⟩ else if o ≤ nfn then some ⟨[], some (.user (o - 1))⟩ else none
  next := nfn + 1
  store := fun _ => ⟨.undef, .undef, none, [], .undef, .undef⟩
  nstore := 0
  sub := fun _ => ⟨0, .undef, .undef⟩
  nsub := 0
  queue := []
  log := []

/-- The code of a function of user code: it returns a value or throws; calls a value with arguments; calls `writable` or `readable`;
    reads a property of an object (`undefined` if there is none); lists the own properties of an object; asks if a value is a function; creates a
    function of user code or an object. The rest of the code receives the result, and what happened. -/
inductive Code where
  | ret (v : Val)
  | throw (e : Exn)
  | call (f : Val) (args : List Val) (k : Res → List Ev → Code)
  | writable (v start : Val) (k : Val → Code)
  | readable (v start : Val) (k : Val → Code)
  | get (o : Val) (key : String) (k : Val → Code)
  | own (o : Val) (k : List (String × Desc) → Code)
  | isFn (v : Val) (k : Bool → Code)
  | fn (n : Nat) (k : Val → Code)
  | object (k : Val → Code)

namespace World

def note (w : World) (e : Ev) : World := { w with log := w.log ++ [e] }

def fnOf (w : World) : Val → Option Fn
  | .obj o => (w.heap o).bind (·.fn)
  | _ => none

def own (w : World) : Val → List (String × Desc)
  | .obj o => ((w.heap o).map (·.props)).getD []
  | _ => []

/-- Get(o, key) for an own data property. -/
def get (w : World) (o : Val) (key : String) : Val := (((w.own o).lookup key).map (·.value)).getD .undef

def alloc (w : World) (x : Obj) : World := { w with heap := upd w.heap w.next (some x), next := w.next + 1 }

/-- Steps 1 to 5 of `writable(value, start)` (sec-store-writable): a new store record and its three functions, which are the objects
    `w.next`, `w.next + 1` and `w.next + 2`. -/
def make (w : World) (v start : Val) : World :=
  let s := w.nstore
  let start := if start = .undef then noopFn else start
  let set := .obj w.next
  let update := .obj (w.next + 1)
  { ((w.alloc ⟨[], some (.set s)⟩).alloc ⟨[], some (.update s)⟩).alloc ⟨[], some (.subscribe s)⟩ with
    store := upd w.store s ⟨v, start, none, [], set, update⟩, nstore := s + 1, log := w.log ++ [.made s v start set update] }

/-- `writable(value, start)` (sec-store-writable), with steps 6 to 9. -/
def writable (w : World) (v start : Val) : Val × World :=
  let w1 := w.make v start
  (.obj w1.next, w1.alloc ⟨[("set", dataProp (.obj w.next)), ("update", dataProp (.obj (w.next + 1))), ("subscribe", dataProp (.obj (w.next + 2)))], none⟩)

/-- `readable(value, start)` (sec-store-readable). -/
def readable (w : World) (v start : Val) : Val × World :=
  let (o, w) := w.writable v start
  (.obj w.next, w.alloc ⟨[("subscribe", dataProp (w.get o "subscribe"))], none⟩)

/-- Step 2 of StoreSet. -/
def write (w : World) (s : Nat) (v : Val) : World :=
  { w with store := upd w.store s { w.store s with value := v }, log := w.log ++ [.wrote s v] }

/-- Steps 2 and 3 of StoreSubscribe. -/
def join (w : World) (s : Nat) (run inv : Val) : World :=
  { w with store := upd w.store s { w.store s with subs := (w.store s).subs ++ [w.nsub] }, sub := upd w.sub w.nsub ⟨s, run, inv⟩,
           nsub := w.nsub + 1, log := w.log ++ [.join s w.nsub run inv] }

/-- Step 6.a of StoreSubscribe. -/
def leave (w : World) (s sid : Nat) : World :=
  if sid ∈ (w.store s).subs then
    { w with store := upd w.store s { w.store s with subs := (w.store s).subs.filter (· ≠ sid) }, log := w.log ++ [.leave s sid] }
  else w

/-- Step 4.b of StoreSubscribe. -/
def begin (w : World) (s sid : Nat) (f : Val) : World :=
  { w with store := upd w.store s { w.store s with stop := some f }, log := w.log ++ [.started s sid f] }

/-- Step 6.b.ii of StoreSubscribe. -/
def halt (w : World) (s : Nat) : World :=
  { w with store := upd w.store s { w.store s with stop := none }, log := w.log ++ [.stopped s (!(w.store s).subs.isEmpty)] }

/-- Step 6.b of StoreSet. -/
def push (w : World) (t sid : Nat) (v : Val) : World := { w with queue := w.queue ++ [(t, sid, v)], log := w.log ++ [.enq t sid v] }

end World

/-- What remains to be done: a call; the steps of a function; user code; StoreSet(s, v); step 6 of StoreSet for the set `t`, where `last` is
    the last record visited; step 7.b with the index `i`; StoreSubscribe; the steps of an unsubscriber. -/
inductive Task where
  | call (y : Why) (f : Val) (args : List Val)
  | body (g : Fn) (args : List Val)
  | code (c : Code)
  | set (s : Nat) (v : Val)
  | visit (s t : Nat) (last : Option Nat)
  | drain (i : Nat)
  | sub (s : Nat) (run inv : Val)
  | unsub (s sid : Nat)

/-- The outcome: `none` if the bound of the depth was too small; otherwise a completion and the state. -/
abbrev Out := Option (Res × World)

/-- `ok v w`: a normal completion. -/
abbrev ok (v : Val) (w : World) : Out := some (.ok v, w)

/-- The `?` of the algorithms: the rest runs only after a normal completion. -/
def Out.andThen (x : Out) (f : Val → World → Out) : Out :=
  match x with
  | none => none
  | some (.err e, w) => some (.err e, w)
  | some (.ok v, w) => f v w

/-- An exception of the call is noted in the log. -/
def finish (y : Why) : Out → Out
  | some (.err e, w) => some (.err e, w.note (.threw y))
  | x => x

/-- The argument `i`, or `undefined`. -/
def arg (args : List Val) (i : Nat) : Val := (args[i]?).getD .undef

/-- The next record of step 6 of StoreSet after the record `last`: as `Set.prototype.forEach` does, records that were added are visited, and
    records that were removed are not. The numbers of the records increase in the order of [[Subscribers]]. -/
def nextSub (subs : List Nat) (last : Option Nat) : Option Nat := subs.find? fun r => match last with | none => true | some l => l < r

variable (H : Nat → List Val → List Ev → Code)

/-- One level of the algorithms of sec-store-writable-readable; `go` performs the calls. `H n args log` is the code of the function `n` of user code. -/
def step (go : Task → World → Out) : Task → World → Out
  | .call y f args, w =>
    let w := w.note (.call y f args)
    finish y <| match w.fnOf f with
      | none => some (.err .typeError, w)
      | some g => go (.body g args) w
  | .body .noop _, w => ok .undef w
  | .body (.user n) args, w => go (.code (H n args w.log)) w
  | .body (.set s) args, w => go (.set s (arg args 0)) w
  | .body (.update s) args, w => (go (.call (.upd s) (arg args 0) [(w.store s).value]) w).andThen fun v w => go (.set s v) w
  | .body (.subscribe s) args, w => go (.sub s (arg args 0) (arg args 1)) w
  | .body (.unsub s sid) _, w => go (.unsub s sid) w
  | .code (.ret v), w => ok v w
  | .code (.throw e), w => some (.err e, w)
  | .code (.call f args k), w => match go (.call .user f args) w with
    | none => none
    | some (r, w) => go (.code (k r w.log)) w
  | .code (.writable v start k), w => go (.code (k (w.writable v start).1)) (w.writable v start).2
  | .code (.readable v start k), w => go (.code (k (w.readable v start).1)) (w.readable v start).2
  | .code (.get o key k), w => go (.code (k (w.get o key))) w
  | .code (.own o k), w => go (.code (k (w.own o))) w
  | .code (.isFn v k), w => go (.code (k (w.fnOf v).isSome)) w
  | .code (.fn n k), w => go (.code (k (.obj w.next))) (w.alloc ⟨[], some (.user n)⟩)
  | .code (.object k), w => go (.code (k (.obj w.next))) (w.alloc ⟨[], none⟩)
  | .set s v, w =>
    if safeEq (w.store s).value v then ok .undef w
    else
      let t := w.log.length
      let w := w.write s v
      if (w.store s).stop = none then ok .undef w
      else
        let deliver := w.queue.isEmpty
        (go (.visit s t none) w).andThen fun _ w => if deliver then go (.drain 0) w else ok .undef w
  | .visit s t last, w => match nextSub (w.store s).subs last with
    | none => ok .undef w
    | some sid => (go (.call (.inv t sid) (w.sub sid).inv []) w).andThen fun _ w =>
        go (.visit s t (some sid)) (w.push t sid (w.store s).value)
  | .drain i, w => match w.queue[i]? with
    | none => ok .undef { w with queue := [] }
    | some (t, sid, v) => (go (.call (.deliver t sid) (w.sub sid).run [v]) w).andThen fun _ w => go (.drain (i + 1)) w
  | .sub s run inv, w =>
    let sid := w.nsub
    let w := w.join s run (if inv = .undef then noopFn else inv)
    Out.andThen
      (if (w.store s).subs.length = 1 then
        (go (.call (.start s) (w.store s).start [(w.store s).setFn, (w.store s).updFn]) w).andThen fun r w =>
          ok .undef (w.begin s sid (if toBool r then r else noopFn))
      else ok .undef w)
      fun _ w => (go (.call (.first sid) run [(w.store s).value]) w).andThen fun _ w =>
        ok (.obj w.next) (w.alloc ⟨[], some (.unsub s sid)⟩)
  | .unsub s sid, w =>
    let w := w.leave s sid
    if (w.store s).subs = [] then match (w.store s).stop with
      | none => ok .undef w
      | some f => (go (.call (.stop s) f []) w).andThen fun _ w => ok .undef (w.halt s)
    else ok .undef w

/-- The algorithms, with calls to the depth `k`. -/
def run : Nat → Task → World → Out
  | 0 => fun _ _ => none
  | k + 1 => step H (run k)

/-- A program: the code of the module, from the first state. -/
def runMain (k nfn : Nat) (c : Code) : Out := run H k (.code c) (init nfn)

end Pkg20StdlibReactivity09
end SvelteStdlib
