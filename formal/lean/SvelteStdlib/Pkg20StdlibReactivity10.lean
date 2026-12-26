/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-10: `derived` of `svelte/store` (sec-store-derived)
  with any user code: the callback `fn` (automatic or manual, with `set`, `update` and a cleanup function), the
  start functions of the dependencies and the subscribers are arbitrary deterministic programs (`Code`).

  * Values are primitives and objects of user code (`Pkg03Scoping05.Val`), functions, stores, and the array `values`
    of a started period of a derived store. A function is named by what it is: `set`, `update` or an unsubscriber, or
    a function of user code, of which there is one for each number.
  * `run` executes StoreSet (sec-storeset), StoreSubscribe (sec-storesubscribe), DerivedStart (sec-derivedstart) and
    its functions sync and stop step by step. The number `k` bounds the depth of the calls; there is no result if
    it is too small, and a result does not depend on it (`run_det`).
  * The log has every call with the reason for it (`Why`), the changes of the stores, and the changes of the variables of
    DerivedStart. The theorems about programs are about their logs.

  The command `derived-stores` runs `run`. See spec/93-annex-d-formal/10-stdlib.md.
-/
import SvelteStdlib.Pkg20StdlibReactivity08Objects
import SvelteStdlib.Store

namespace SvelteStdlib
namespace Pkg20StdlibReactivity10

open Pkg03Scoping05 (Val)
open Store (upd)

/-- What a function is: the function number `n` of user code; `set` and `update` of the store `s` (sec-store-writable,
    steps 3 and 4; those that a derived store passes to its callback, step 5 of sec-store-derived); the unsubscriber of the subscriber
    record `sid` (sec-storesubscribe, step 6). -/
inductive Fn where
  | user (n : Nat)
  | set (s : Nat)
  | update (s : Nat)
  | unsub (sid : Nat)
deriving DecidableEq, Repr, Inhabited

/-- A value: a primitive or an object of user code; a function; the array `values` of the period `p` (step 2 of DerivedStart); a store. -/
inductive Value where
  | data (v : Val)
  | fn (f : Fn)
  | values (p : Nat)
  | store (s : Nat)
deriving DecidableEq, Repr, Inhabited

/-- `undefined`. -/
abbrev Value.undef : Value := .data .undef

/-- ToBoolean. -/
def Value.toBool : Value → Bool
  | .data v => Pkg20StdlibReactivity08.Objects.toBool v
  | _ => true

/-- SafeEquals (sec-safeequals): no object and no function is equal to a new value. SafeNotEqual is its negation. -/
def Value.safeEq : Value → Value → Bool
  | .data a, .data b => Pkg03Scoping05.safeEq a b
  | _, _ => false

/-- A thrown value: one of user code, a `TypeError`, an `Error`. -/
inductive Exn where
  | user (v : Value)
  | typeError
  | error
deriving DecidableEq, Repr

/-- A completion. -/
inductive Res where
  | ok (v : Value)
  | err (e : Exn)
deriving DecidableEq, Repr

/-- A parameter of a function: a plain one, one with a default value, a rest parameter. -/
inductive Param where
  | plain
  | default
  | rest
deriving DecidableEq, Repr

/-- The `length` of a function (ExpectedArgumentCount of ECMA-262): the number of its parameters before the first one with a
    default value or the rest parameter. -/
def length : List Param → Nat
  | .plain :: ps => length ps + 1
  | _ => 0

/-- What a store is: `writable(value, start)` (or `readable`), or a derived store: its dependencies, whether stores was a single
    store, the callback, and whether it is automatic (sec-store-derived-function, steps 1 to 4). -/
inductive Kind where
  | writable (start : Value)
  | derived (deps : List Value) (single : Bool) (fn : Value) (auto : Bool)
deriving DecidableEq, Repr

/-- [[Stop]] when it is not null: a function that does nothing, the function that start returned, the function stop of the
    period `p` of a derived store (step 10 of DerivedStart). -/
inductive Stop where
  | noop
  | fn (v : Value)
  | period (p : Nat)
deriving DecidableEq, Repr

/-- A store record (sec-store-records); `subs` are the numbers of the subscriber records. -/
structure Rec where
  kind : Kind
  value : Value
  stop : Option Stop
  subs : List Nat

/-- The run callback of a subscriber record: a value of user code, or the function run of the dependency `i` of the
    period `p` (step 7.a of DerivedStart; the invalidate callback of such a record is that of step 7.b). -/
inductive Target where
  | user (f : Value)
  | dep (p i : Nat)
deriving DecidableEq, Repr

/-- A subscriber record and its store. `out`: its unsubscriber was returned to user code. -/
structure Sub where
  store : Nat
  tgt : Target
  out : Bool

/-- One performance of DerivedStart (sec-derivedstart), a **period**, of the store `store`: its variables started, values (`none`: no such
    element), pending, unsubscribers (the subscriber records) and cleanup (`none`: the function that does nothing). -/
structure Period where
  store : Nat
  started : Bool
  vals : Nat → Option Value
  pending : Nat → Bool
  unsubs : List Nat
  cleanup : Option Value

/-- The reason for a call: user code calls the function; the start function (sec-storesubscribe step 4.a) or the stop function that it returned
    (step 6.b.i); a run callback of user code, called by its own `subscribe` (step 5) or for a notification (sec-storeset step 7.b.ii); the argument
    of `update` of a store; the callback of a derived store, in the period `p`, when the array values has the elements `vs` (step 5.d of
    DerivedStart); a cleanup function (steps 5.b and 10.b). -/
inductive Why where
  | user
  | start (s : Nat)
  | stop (s : Nat)
  | first (sid : Nat)
  | deliver (sid : Nat)
  | upd (s : Nat)
  | fn (p : Nat) (vs : List (Option Value))
  | cleanup (p : Nat)
deriving DecidableEq, Repr

/-- The events.
    * Stores: `made s k v` the store `s` of the kind `k` was created with the value `v`; `wrote s v live`: step 2 of StoreSet (`live`: the store is started, so that the write notifies);
      `join s sid t`, `leave s sid`: a record was added to, or removed from, [[Subscribers]]; `gave sid`: user code got the unsubscriber of `sid`;
      `again s`: a subscriber comes when the store has none but [[Stop]] is not null, because its stop function is running or threw;
      `halted s other`: [[Stop]] became null (step 6.b.ii of the unsubscriber); `other`: it was not the function that the unsubscriber called, because the store was subscribed again meanwhile.
    * DerivedStart: `opened s p n`: it began for the store `s` with `n` dependencies; `pend p i`: the invalidate callback of the dependency `i` was called (step 7.b); `recv p i v`: its run callback
      was called with `v` (step 7.a); `ready p`: step 8; `sync p`: step 5.a found nothing pending; `began s p`: [[Stop]] became the function stop of `p`; `closing p`: stop was called;
      `over p`: step 10.c.
    * Calls: `call y f args`: Call(f, undefined, args); `ret y v`, `threw y`: that call returned `v`, or threw. -/
inductive Ev where
  | made (s : Nat) (k : Kind) (v : Value)
  | wrote (s : Nat) (v : Value) (live : Bool)
  | join (s sid : Nat) (t : Target)
  | leave (s sid : Nat)
  | gave (sid : Nat)
  | again (s : Nat)
  | halted (s : Nat) (other : Bool)
  | opened (s p n : Nat)
  | pend (p i : Nat)
  | recv (p i : Nat) (v : Value)
  | ready (p : Nat)
  | sync (p : Nat)
  | began (s p : Nat)
  | closing (p : Nat)
  | over (p : Nat)
  | call (y : Why) (f : Value) (args : List Value)
  | ret (y : Why) (v : Value)
  | threw (y : Why)
deriving DecidableEq, Repr

/-- The state: the stores, the subscriber records, the periods, the store notification queue (sec-store-notification-queue) with the index `i` of
    step 7.b of StoreSet (there is one delivery loop at a time), and the log. -/
structure World where
  store : Nat → Rec
  nstore : Nat
  sub : Nat → Sub
  nsub : Nat
  per : Nat → Period
  nper : Nat
  queue : List (Nat × Value)
  idx : Nat
  log : List Ev

/-- The state before a program. -/
def init : World where
  store := fun _ => ⟨.writable .undef, .undef, none, []⟩
  nstore := 0
  sub := fun _ => ⟨0, .user .undef, false⟩
  nsub := 0
  per := fun _ => ⟨0, false, fun _ => none, fun _ => false, [], none⟩
  nper := 0
  queue := []
  idx := 0
  log := []

/-- The argument `stores` of `derived`: a value that is no array, or an array with the elements `l`. -/
inductive Stores where
  | one (v : Value)
  | array (l : List Value)

/-- Step 2 of `derived`: deps. -/
def Stores.deps : Stores → List Value
  | .one v => [v]
  | .array l => l

def Stores.single : Stores → Bool
  | .one _ => true
  | .array _ => false

/-- The code of a function of user code: it returns a value or throws; calls a value; calls `writable(v, start)` or `derived(stores, fn, init)`; calls
    `subscribe(run)` of a store; reads the elements of an array `values`. The rest of the code receives the result, and what happened. -/
inductive Code where
  | ret (v : Value)
  | throw (e : Exn)
  | call (f : Value) (args : List Value) (k : Res → List Ev → Code)
  | writable (v start : Value) (k : Value → Code)
  | derived (stores : Stores) (fn init : Value) (k : Res → Code)
  | subscribe (store run : Value) (k : Res → List Ev → Code)
  | read (v : Value) (k : List (Option Value) → Code)

namespace World

def note (w : World) (e : Ev) : World := { w with log := w.log ++ [e] }

/-- IsCallable. User code has the function `set` or `update` only of a store that exists, and an unsubscriber only if `subscribe` returned it. -/
def callable (w : World) : Value → Bool
  | .fn (.user _) => true
  | .fn (.set s) | .fn (.update s) => s < w.nstore
  | .fn (.unsub sid) => sid < w.nsub && (w.sub sid).out
  | _ => false

/-- The dependencies of the store of the period `p`. -/
def deps (w : World) (p : Nat) : List Value := match (w.store (w.per p).store).kind with
  | .derived deps _ _ _ => deps
  | _ => []

/-- The elements of the array `values` of the period `p`. -/
def elems (w : World) (p : Nat) : List (Option Value) := (List.range (w.deps p).length).map (w.per p).vals

/-- pending of the period `p` is not empty. -/
def isPending (w : World) (p : Nat) : Bool := (List.range (w.deps p).length).any (w.per p).pending

/-- A new store record. -/
def make (w : World) (k : Kind) (v : Value) : World :=
  { w with store := upd w.store w.nstore ⟨k, v, none, []⟩, nstore := w.nstore + 1, log := w.log ++ [.made w.nstore k v] }

/-- `derived(stores, fn, init)` (sec-store-derived-function); `len` gives the `length` of the functions of user code. A
    value that is not a function has no `length`, which gives a manual callback (its call throws), except that reading it from undefined or null throws. -/
def derive (len : Nat → Nat) (w : World) (stores : Stores) (fn init : Value) : Res × World :=
  if stores.deps.any fun d => !d.toBool then (.err .error, w)
  else
    let mk := fun auto => (Res.ok (.store w.nstore), w.make (.derived stores.deps stores.single fn auto) init)
    match fn with
    | .data .undef | .data .null => (.err .typeError, w)
    | .fn (.user n) => mk (len n < 2)
    | .fn _ => mk true
    | _ => mk false

/-- Step 6 of StoreSet for the record `sid`: its invalidate callback (step 7.b of DerivedStart), and the notification. -/
def mark (w : World) (sid : Nat) (v : Value) : World :=
  match (w.sub sid).tgt with
  | .dep p i => { w with per := upd w.per p { w.per p with pending := upd (w.per p).pending i true }, queue := w.queue ++ [(sid, v)], log := w.log ++ [.pend p i] }
  | .user _ => { w with queue := w.queue ++ [(sid, v)] }

/-- Steps 2 to 6 of StoreSet, for a new value. -/
def publish (w : World) (s : Nat) (v : Value) : World :=
  let live := (w.store s).stop.isSome
  let w1 := { w with store := upd w.store s { w.store s with value := v }, log := w.log ++ [.wrote s v live] }
  if live then (w.store s).subs.foldl (fun w sid => w.mark sid v) w1 else w1

/-- Steps 7.a.i and 7.a.ii of DerivedStart. -/
def recv (w : World) (p i : Nat) (v : Value) : World :=
  { w with per := upd w.per p { w.per p with vals := upd (w.per p).vals i (some v), pending := upd (w.per p).pending i false }, log := w.log ++ [.recv p i v] }

/-- The first steps of the run callback of the record `sid`: for a dependency, steps 7.a.i and 7.a.ii of DerivedStart. -/
def reach (w : World) (sid : Nat) (v : Value) : World :=
  match (w.sub sid).tgt with
  | .dep p i => w.recv p i v
  | .user _ => w

/-- Step 7.b.iii of StoreSet; the machine takes it before step ii, when `i` is not read. -/
def pop (w : World) : World := { w with idx := w.idx + 1 }

/-- Step 7.c of StoreSet. -/
def clear (w : World) : World := { w with queue := [], idx := 0 }

/-- Steps 2 and 3 of StoreSubscribe. -/
def join (w : World) (s : Nat) (t : Target) : World :=
  { w with store := upd w.store s { w.store s with subs := (w.store s).subs ++ [w.nsub] }, sub := upd w.sub w.nsub ⟨s, t, false⟩, nsub := w.nsub + 1,
           log := w.log ++ (if (w.store s).subs = [] ∧ (w.store s).stop ≠ none then [.again s] else []) ++ [.join s w.nsub t] }

/-- Step 6 of StoreSubscribe: user code gets the unsubscriber. -/
def give (w : World) (sid : Nat) : World := { w with sub := upd w.sub sid { w.sub sid with out := true }, log := w.log ++ [.gave sid] }

/-- Step 6.a of the unsubscriber. -/
def leave (w : World) (sid : Nat) : World :=
  let s := (w.sub sid).store
  if sid ∈ (w.store s).subs then { w with store := upd w.store s { w.store s with subs := (w.store s).subs.filter (· ≠ sid) }, log := w.log ++ [.leave s sid] } else w

/-- Step 4.b of StoreSubscribe. -/
def begin (w : World) (s : Nat) (f : Stop) : World :=
  { w with store := upd w.store s { w.store s with stop := some f },
           log := w.log ++ (match f with | .period p => [.began s p] | _ => []) }

/-- Step 6.b.ii of the unsubscriber, which called `f`. -/
def halt (w : World) (s : Nat) (f : Stop) : World :=
  { w with store := upd w.store s { w.store s with stop := none }, log := w.log ++ [.halted s ((w.store s).stop ≠ some f)] }

/-- Steps 1 to 6 of DerivedStart. -/
def openPer (w : World) (s : Nat) : World :=
  { w with per := upd w.per w.nper ⟨s, false, fun _ => none, fun _ => false, [], none⟩, nper := w.nper + 1,
           log := w.log ++ [.opened s w.nper (match (w.store s).kind with | .derived deps _ _ _ => deps.length | _ => 0)] }

/-- Step 7.c of DerivedStart: the unsubscriber is kept. -/
def keep (w : World) (p sid : Nat) : World := { w with per := upd w.per p { w.per p with unsubs := (w.per p).unsubs ++ [sid] } }

/-- Step 8 of DerivedStart. -/
def ready (w : World) (p : Nat) : World := { w with per := upd w.per p { w.per p with started := true }, log := w.log ++ [.ready p] }

/-- Step 10.c of DerivedStart. -/
def over (w : World) (p : Nat) : World := { w with per := upd w.per p { w.per p with started := false }, log := w.log ++ [.over p] }

/-- Steps 5.f and 5.g of DerivedStart. -/
def setCleanup (w : World) (p : Nat) (c : Option Value) : World := { w with per := upd w.per p { w.per p with cleanup := c } }

end World

/-- Step 4.b of StoreSubscribe: [[Stop]] for the result `r` of the start function of a store; that of a derived store returns the
    function stop of the period `p` that it began. -/
def stopOf (k : Kind) (r : Value) (p : Nat) : Stop :=
  match k with
  | .writable _ => if r.toBool then .fn r else .noop
  | .derived _ _ _ _ => .period p

/-- What remains to be done: a call; the steps of a function; user code; StoreSet(s, v); step 7.b of StoreSet; the rest of the run callback of a
    record; StoreSubscribe; the call of the start function of a store; step 7 of DerivedStart from the dependency `i`; sync; the steps of an unsubscriber; the function stop of a period, and its
    step 10.a for the records `l`. -/
inductive Task where
  | call (y : Why) (f : Value) (args : List Value)
  | body (g : Fn) (args : List Value)
  | code (c : Code)
  | set (s : Nat) (v : Value)
  | drain
  | fire (y : Why) (sid : Nat) (v : Value)
  | sub (s : Nat) (t : Target)
  | start (s : Nat)
  | loop (p i : Nat)
  | sync (p : Nat)
  | unsub (sid : Nat)
  | stop (p : Nat)
  | drop (l : List Nat)

/-- The outcome: `none` if the bound of the depth was too small; otherwise a completion and the state. -/
abbrev Out := Option (Res × World)

abbrev ok (v : Value) (w : World) : Out := some (.ok v, w)

/-- The `?` of the algorithms: the rest runs only after a normal completion. -/
def Out.andThen (x : Out) (f : Value → World → Out) : Out :=
  match x with
  | none => none
  | some (.err e, w) => some (.err e, w)
  | some (.ok v, w) => f v w

/-- The end of a call is noted in the log. -/
def finish (y : Why) : Out → Out
  | some (.ok v, w) => some (.ok v, w.note (.ret y v))
  | some (.err e, w) => some (.err e, w.note (.threw y))
  | none => none

/-- The argument `i`, or `undefined`. -/
def arg (args : List Value) (i : Nat) : Value := (args[i]?).getD .undef

/-- User code: the parameters of the function `n`, and its code for the arguments and what happened before. -/
structure User where
  params : Nat → List Param
  code : Nat → List Value → List Ev → Code

variable (H : User)

/-- One level of the algorithms of sec-store-writable-readable and sec-store-derived; `go` performs the calls. -/
def step (go : Task → World → Out) : Task → World → Out
  | .call y f args, w =>
    let w := w.note (.call y f args)
    finish y <| if w.callable f then (match f with | .fn g => go (.body g args) w | _ => none) else some (.err .typeError, w)
  | .body (.user n) args, w => go (.code (H.code n args w.log)) w
  | .body (.set s) args, w => go (.set s (arg args 0)) w
  | .body (.update s) args, w => (go (.call (.upd s) (arg args 0) [(w.store s).value]) w).andThen fun v w => go (.set s v) w
  | .body (.unsub sid) _, w => go (.unsub sid) w
  | .code (.ret v), w => ok v w
  | .code (.throw e), w => some (.err e, w)
  | .code (.call f args k), w => match go (.call .user f args) w with
    | none => none
    | some (r, w) => go (.code (k r w.log)) w
  | .code (.writable v start k), w => go (.code (k (.store w.nstore))) (w.make (.writable start) v)
  | .code (.derived stores fn init k), w => go (.code (k (w.derive (fun n => length (H.params n)) stores fn init).1)) (w.derive (fun n => length (H.params n)) stores fn init).2
  | .code (.subscribe s run k), w =>
    match (match s with
      | .store s => if s < w.nstore then go (.sub s (.user run)) w else some (.err .typeError, w)
      | _ => some (.err .typeError, w)) with
    | none => none
    | some (r, w) => go (.code (k r w.log)) w
  | .code (.read v k), w => go (.code (k (match v with | .values p => w.elems p | _ => []))) w
  | .set s v, w =>
    if (w.store s).value.safeEq v then ok .undef w
    else if (w.store s).stop.isSome && w.queue.isEmpty then go .drain (w.publish s v)
    else ok .undef (w.publish s v)
  | .drain, w => match w.queue[w.idx]? with
    | none => ok .undef w.clear
    | some (sid, v) => (go (.fire (.deliver sid) sid v) (w.pop.reach sid v)).andThen fun _ w => go .drain w
  | .fire y sid v, w => match (w.sub sid).tgt with
    | .user f => go (.call y f [v]) w
    | .dep p _ => if (w.per p).started then go (.sync p) w else ok .undef w
  | .sub s t, w =>
    let sid := w.nsub
    let rest : World → Out := fun w => (go (.fire (.first sid) sid (w.store s).value) (w.reach sid (w.store s).value)).andThen fun _ w =>
      match t with
      | .user _ => ok (.fn (.unsub sid)) (w.give sid)
      | .dep _ _ => ok .undef w
    if (w.store s).subs = [] then (go (.start s) (w.join s t)).andThen fun r w' => rest (w'.begin s (stopOf (w.store s).kind r w.nper))
    else rest (w.join s t)
  | .start s, w => match (w.store s).kind with
    | .writable f => if f = .undef then ok .undef w else go (.call (.start s) f [.fn (.set s), .fn (.update s)]) w
    | .derived _ _ _ _ => (go (.loop w.nper 0) (w.openPer s)).andThen fun _ w' => go (.sync w.nper) (w'.ready w.nper)
  | .loop p i, w => match (w.deps p)[i]? with
    | none => ok .undef w
    | some (.store s) =>
      if s < (w.per p).store then
        let sid := w.nsub
        (go (.sub s (.dep p i)) w).andThen fun _ w => go (.loop p (i + 1)) (w.keep p sid)
      else some (.err .typeError, w)
    | some _ => some (.err .typeError, w)
  | .sync p, w =>
    if w.isPending p then ok .undef w
    else match (w.store (w.per p).store).kind with
      | .writable _ => ok .undef w
      | .derived _ single fn auto =>
        let s := (w.per p).store
        (match (w.per p).cleanup with
          | none => ok .undef (w.note (.sync p))
          | some c => go (.call (.cleanup p) c []) (w.note (.sync p))).andThen fun _ w =>
        (go (.call (.fn p (w.elems p)) fn [if single then ((w.per p).vals 0).getD .undef else .values p, .fn (.set s), .fn (.update s)]) w).andThen fun r w =>
          if auto then go (.set s r) w else ok .undef (w.setCleanup p (if w.callable r then some r else none))
  | .unsub sid, w =>
    let s := (w.sub sid).store
    let w := w.leave sid
    if (w.store s).subs = [] then match (w.store s).stop with
      | none => ok .undef w
      | some .noop => ok .undef (w.halt s .noop)
      | some (.fn f) => (go (.call (.stop s) f []) w).andThen fun _ w => ok .undef (w.halt s (.fn f))
      | some (.period p) => (go (.stop p) w).andThen fun _ w => ok .undef (w.halt s (.period p))
    else ok .undef w
  | .stop p, w => (go (.drop (w.per p).unsubs) (w.note (.closing p))).andThen fun _ w =>
      (match (w.per p).cleanup with
        | none => ok .undef w
        | some c => go (.call (.cleanup p) c []) w).andThen fun _ w => ok .undef (w.over p)
  | .drop l, w => match l with
    | [] => ok .undef w
    | sid :: l => (go (.unsub sid) w).andThen fun _ w => go (.drop l) w

/-- The algorithms, with calls to the depth `k`. -/
def run : Nat → Task → World → Out
  | 0 => fun _ _ => none
  | k + 1 => step H (run k)

/-- A program: the code of the module, from the first state. -/
def runMain (k : Nat) (c : Code) : Out := run H k (.code c) init

end Pkg20StdlibReactivity10
end SvelteStdlib
