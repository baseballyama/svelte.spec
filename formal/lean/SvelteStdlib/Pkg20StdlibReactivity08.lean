/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-08: `fromStore` (sec-store-fromstore) in programs with effects
  and deriveds.

  A store is any code: what `subscribe` and `set` do is a tree (`SCode`) that reads and writes signals and variables, passes values to
  the callback that it received, delivers a value to every callback that is subscribed, and throws. `SCode.code` translates it to the
  code of the model of createSubscriber (Pkg20StdlibReactivity06.lean), which runs it. The callbacks that are subscribed to a store are
  registrations of the `Host` of that model (Pkg20StdlibReactivity07Host.lean): the store `t` is the target `.list t`, and a
  subscription ends when its registration is removed. User code (`UCode`) reads and assigns `current` of the objects that
  `fromStore` returned and calls `get`. The command `from-store` runs `runP`.
  See spec/93-annex-d-formal/10-stdlib.md (sec-annex-d-stdlib-pkg-bridges).
-/
import SvelteStdlib.Pkg20StdlibReactivity07Held

namespace SvelteStdlib
namespace Pkg20StdlibReactivity08
namespace From

open Pkg20StdlibReactivity06
open Pkg20StdlibReactivity07 (Host HostOp Target Callback Reg)

/-- The code of the methods of a store. `run v` calls the callback that this call of `subscribe` received (it does nothing in `set`);
    `deliver v` calls every callback that is subscribed when it begins, in the order of the subscriptions, until one throws. The code that
    follows gets the exceptions. -/
inductive SCode where
  | ret
  | throw (n : Nat)
  | ext (x : Nat) (k : Val → SCode)
  | assign (x : Nat) (v : Val) (k : SCode)
  | state (x : Nat) (k : Val → SCode)
  | write (x : Nat) (v : Val) (k : Res → SCode)
  | run (v : Val) (k : SCode)
  | deliver (v : Val) (k : Res → SCode)

/-- A store (sec-store-contract): `subscribe`, which returns a function that ends the subscription, and `set` if it has this
    property. -/
structure Store where
  subscribe : SCode
  set : Option (Val → SCode)

/-- The record of createSubscriber of the `i`-th object that `fromStore` returned (step 3 of sec-store-fromstore). The record 0 is that of
    `tracking`. -/
def bridge (i : Nat) : Nat := i + 1

/-- The calls of the callbacks `rs` with the value `v`. The callback of the record `s` is *run* of sec-store-fromstore step 2.b, after
    `ran` was set to true: it sets the variable `value` of the object (`last s` of the host), and calls *update*. -/
def deliverTo (v : Val) : List Reg → (Res → Code) → Code
  | [], k => k (.ok .undef)
  | r :: rs, k => match r.cb with
    | .update s => .host (.setLast s v) fun _ => .call (.update s) fun
        | .error e => k (.error e)
        | .ok _ => deliverTo v rs k
    | _ => deliverTo v rs k

/-- The steps of the code of a method of the store `t`. `on v` is what the callback of the current call of `subscribe` does with `v`; `a`
    is the last value that was passed to it. -/
def SCode.code (t : Nat) (on : Val → HostOp Val) : SCode → Option Val → (Option Val → Res → Code) → Code
  | .ret, a, k => k a (.ok .undef)
  | .throw n, a, k => k a (.error (.thrown n))
  | .ext x f, a, k => .ext x fun v => (f v).code t on a k
  | .assign x v f, a, k => .assign x v (f.code t on a k)
  | .state x f, a, k => .state x fun v => (f v).code t on a k
  | .write x v f, a, k => .write x v fun r => (f r).code t on a k
  | .run v f, _, k => .host (on v) fun _ => f.code t on (some v) k
  | .deliver v f, a, k => .host (.fire (.list t)) fun h => deliverTo v (h.regs.filter (·.target = .list t)) fun r => (f r).code t on a k

/-- The variant of the library, the stores, and the store of the `i`-th object that `fromStore` returned. -/
structure World where
  variant : Variant
  stores : Nat → Store
  of : Nat → Nat

/-- The store that the record `s` subscribes to. -/
def World.source (W : World) (s : Nat) : Nat := W.of (s - 1)

/-- The start function of the record `s` = `bridge i` (sec-store-fromstore step 2). While `ran` is false, *run* only sets `value`
    (`setLast s`). The result, the function that `subscribe` returned, removes the registration. The start function of the
    record 0 throws. -/
def World.start (W : World) (s : Nat) : Code :=
  if s = 0 then .throw (.thrown 0)
  else (W.stores (W.source s)).subscribe.code (W.source s) (.setLast s) none fun _ r => match r with
    | .error e => .throw e
    | .ok _ => .host (.listen (.list (W.source s)) (.update s)) fun h => .ret (.off [h.next])

/-- IsTrackingContext() (sec-istrackingcontext). The model of createSubscriber has no operation for it, but *subscribe* asks it: *subscribe* of a record whose
    start function throws throws exactly if it is true. (On the server, where createSubscriber does nothing, the answer is always false;
    there `current` calls `get` in every context.) `tracking_exec` is the proof. -/
def tracking (k : Bool → Code) : Code := .subscribe 0 fun r => match r with
  | .error _ => k true
  | .ok _ => k false

/-- `get(store)` (sec-store-get) with SubscribeToStore (sec-subscribetostore): `subscribe` is called in Untrack; its callback sets the variable `value` of `get`; then the function that
    it returned is called. `.watch v` marks a call of this callback with `v`. The registration of the callback is the last one that was made. -/
def World.get (W : World) (t : Nat) (k : Res → Code) : Code :=
  .untrack ((W.stores t).subscribe.code t .watch none fun a r => match r with
    | .error e => .throw e
    | .ok _ => .host (.listen (.list t) .resolution) fun _ => .ret (a.getD .undef)) fun
    | .error e => k (.error e)
    | .ok v => .host .look fun h => .call (.off [h.next - 1]) fun _ => k (.ok v)

/-- The getter `current` of the `i`-th object (sec-store-fromstore step 4, and the server variant). -/
def World.current (W : World) (i : Nat) (k : Res → Code) : Code := tracking fun
  | true => .subscribe (bridge i) fun
      | .error e => k (.error e)
      | .ok _ => .host .look fun h => k (.ok (h.last (bridge i)))
  | false => W.get (W.of i) k

/-- Code of the store `t` called by a program: `store.set(v)`, or what the store does by itself, for example in a timer. -/
def callStore (t : Nat) (c : SCode) (k : Res → Code) : Code := c.code t (fun _ => .look) none fun _ r => k r

/-- An assignment to `current` of the `i`-th object, in strict mode (sec-fromstoreobject step 2): the setter calls `store.set`; without a setter, a TypeError. (Whether
    there is a setter is the subject of `fromStoreObject` in Pkg20StdlibReactivity08Objects.lean.) -/
def World.assign (W : World) (i : Nat) (v : Val) (k : Res → Code) : Code :=
  match (W.stores (W.of i)).set with
  | none => k (.error .typeError)
  | some f => callStore (W.of i) (f v) k

/-- User code. -/
inductive UCode where
  | ret (v : Val)
  | throw (n : Nat)
  | state (x : Nat) (k : Val → UCode)
  | write (x : Nat) (v : Val) (k : Res → UCode)
  | derived (d : Nat) (k : Res → UCode)
  | ext (x : Nat) (k : Val → UCode)
  | assign (x : Nat) (v : Val) (k : UCode)
  | untrack (b : UCode) (k : Res → UCode)
  | current (i : Nat) (k : Res → UCode)
  | setCurrent (i : Nat) (v : Val) (k : Res → UCode)
  | get (t : Nat) (k : Res → UCode)
  | store (t : Nat) (c : SCode) (k : Res → UCode)

/-- The steps of user code. -/
def UCode.code (W : World) : UCode → Code
  | .ret a => .ret a
  | .throw n => .throw (.thrown n)
  | .state x k => .state x fun a => (k a).code W
  | .write x a k => .write x a fun r => (k r).code W
  | .derived d k => .derived d fun r => (k r).code W
  | .ext x k => .ext x fun a => (k a).code W
  | .assign x a k => .assign x a (k.code W)
  | .untrack b k => .untrack (b.code W) fun r => (k r).code W
  | .current i k => W.current i fun r => (k r).code W
  | .setCurrent i v k => W.assign i v fun r => (k r).code W
  | .get t k => W.get t fun r => (k r).code W
  | .store t c k => callStore t c fun r => (k r).code W

/-- A program: a world, the deriveds (with the runes flag), the depth of the call stack and the rounds of a flush. -/
structure Prog extends World where
  nd : Nat
  der : Nat → Bool × UCode
  depth : Nat
  limit : Nat

/-- The environment of the program for the model of createSubscriber. -/
def Prog.env (P : Prog) : Env where
  variant := P.variant
  start := fun s _ => P.start s
  nd := P.nd
  der := fun d => ((P.der d).1, (P.der d).2.code P.toWorld)
  depth := P.depth
  limit := P.limit

inductive UStmt where
  | act (b : UCode)
  | effect (b : UCode)
  | destroy (e : Nat)
  | flush

def UStmt.stmt (W : World) : UStmt → Stmt
  | .act b => .act (b.code W)
  | .effect b => .effect (b.code W)
  | .destroy e => .destroy e
  | .flush => .flush

def Prog.stmts (P : Prog) (p : List UStmt) : List Stmt := p.map (UStmt.stmt P.toWorld)

/-- The state after a program. -/
def runP (P : Prog) (p : List UStmt) : St := run P.env (P.stmts p)

/-- The stores of `svelte/store`, for SafeNotEqual on values that are primitive (sec-safenotequal): `writable` with the value in the variable `x`. -/
def writable (x : Nat) : Store where
  subscribe := .ext x fun v => .run v .ret
  set := some fun v => .ext x fun c => if c = v then .ret else .assign x v (.deliver v fun r => match r with
    | .ok _ => .ret
    | .error _ => .throw 1)

end From
end Pkg20StdlibReactivity08
end SvelteStdlib
