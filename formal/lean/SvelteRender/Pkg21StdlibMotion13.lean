/-
  Annex D.6 (SvelteRender), work package 21-stdlib-motion-13: `on` of `svelte/events`
  (sec-svelte-events).

  `SvelteRender/Pkg12Events01.lean` dispatches an event in a document whose listeners do not change
  while the event is dispatched. Here user code runs during a dispatch, and does what `on` is about:

  * `W` is the world: the document of `Pkg12Events01` with event targets that are not nodes, the remove
    functions that `on` returned, the aborted signals, ActiveReaction and ActiveEffect, the effects with
    their dependencies, and the trace of all calls of functions of user code.
  * `Act` is what a function of user code does: it reads a signal, calls `on`, `addEventListener` or a
    remove function, aborts a signal, or dispatches an event synchronously. Its effect on the running
    dispatch is `Eff`.
  * `addEventListener`, `removeEventListener` and `abort` are those of the DOM, with the options
    `capture`, `once`, `passive` and `signal`. `on` is AddManagedListener (sec-addmanagedlistener): it
    passes the options object to the first, and its result passes it to the second.
  * `wdispatch` is the dispatch of the DOM: the listeners of a target are those that it has when the
    event comes to it, and one that was removed in the meantime is not called. `wddel` is DispatchDelegated
    (sec-dispatchdelegated). `Pkg21StdlibMotion13Static.lean` proves that the calls of a dispatch are
    those of `Pkg12Events01.dispatch` with the listeners that were still there at their turn.

  The theorems of the requirements are in `Pkg21StdlibMotion13Reqs.lean`. JavaScript is not formalized: a
  function is a number, and `Prog` says what it does. See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg12Events02Reqs

namespace SvelteRender.Pkg21StdlibMotion13

open SvelteRender.BindEvents (Lis Call CallKind)
open SvelteRender.Pkg12Events01
open SvelteRender.Pkg12Events02 (defaultPassive isPassiveEventType)

/-! ## Listeners -/

deriving instance DecidableEq for Lis

/-- The options object of `on` (lib.events.on.options), which is that of `addEventListener`
    ([AddEventListenerOptions](https://dom.spec.whatwg.org/#dictdef-addeventlisteneroptions)): an absent
    `passive` is `none`; an AbortSignal is a number. -/
structure Opts where
  capture : Bool := false
  once : Bool := false
  passive : Option Bool := none
  signal : Option Nat := none
  deriving DecidableEq, Repr

/-- What the document holds for a listener or a delegated handler: the identity `uid` of the listener (the
    function L of sec-addmanagedlistener is a new one at each call of `on`), the function `fn` of user code,
    and the options. For a delegated handler (sec-setdelegatedhandler) only `fn` has a meaning. -/
structure Hd where
  uid : Nat := 0
  fn : Nat
  opts : Opts := {}
  deriving DecidableEq, Repr

/-- The identity of a listener; a delegation listener (sec-createdelegationroot) has none. -/
def uidOf : Lis Hd → Option Nat
  | .native _ _ h | .managed _ _ h => some h.uid
  | .root _ => none

/-- The options of a listener. -/
def optsOf : Lis Hd → Opts
  | .native _ _ h | .managed _ _ h => h.opts
  | .root _ => {}

/-- A call of `on(target, type, fn, opts)` (sec-events-on), as its result, the remove function, knows it. -/
structure Reg where
  target : Nat
  type : String
  uid : Nat
  fn : Nat
  opts : Opts
  deriving DecidableEq, Repr

/-! ## User code -/

/-- An event that user code dispatches: `target.dispatchEvent(new Event(type, …))`. -/
structure Ev where
  type : String
  target : Nat
  bubbles : Bool := true
  composed : Bool := true
  cancelable : Bool := true
  deriving DecidableEq, Repr

/-- A statement of user code: it reads the signal `s`; it calls `on(x, t, fn, opts)`,
    `x.addEventListener(t, fn, opts)`, or the function that the call number `i` of `on` returned; it aborts
    a signal; it dispatches a new event, which runs the listeners before the next statement. -/
inductive Act where
  | get (s : Nat)
  | on (x : Nat) (t : String) (fn : Nat) (opts : Opts)
  | listen (x : Nat) (t : String) (fn : Nat) (opts : Opts)
  | off (i : Nat)
  | abort (a : Nat)
  | dispatch (e : Ev)
  deriving DecidableEq, Repr

/-- The functions of user code: the statements of each, what it does to the event that it receives
    (`Eff`: `stopPropagation()`, `stopImmediatePropagation()`, a throw after its statements), and whether it
    calls `preventDefault()`. `top` are the document element and the body, which have other default passive
    values (`defaultPassive`). -/
structure Prog where
  body : Nat → List Act
  fx : Nat → Eff
  prevents : Nat → Bool
  top : List Nat := []

/-! ## The world -/

/-- A call of a function of user code by a listener: the number `ev` and the type of the event; the call,
    with the listener or delegated handler, its node and the node whose listener made it (`Call`); the this
    value and the arguments (events, by number); whether there was an active reaction and an active effect
    (lib.events.on.untracked); and whether the listener that made the call is passive. -/
structure Obs where
  ev : Nat
  type : String
  call : Call Hd
  this : Nat
  args : List Nat
  reaction : Bool
  effect : Bool
  passive : Bool

/-- A dispatch that has ended: its event, the event path, its calls in order, and
    `event.defaultPrevented`. -/
structure Disp where
  ev : Nat
  e : Ev
  path : List PEntry
  own : List Obs
  canceled : Bool

/-- An effect: its body and its dependencies, the signals that its last run read. -/
structure Effect where
  body : List Act
  deps : List Nat
  deriving DecidableEq, Repr

/-- The world (see the header). `other` are the event targets that are not nodes (a `MediaQueryList`, an
    `EventTarget`): they are in no tree. `next` is the next identity of a listener. `act` is ActiveReaction,
    as the list of the signals that it has read so far, `aeff` tells whether ActiveEffect is not null
    (sec-reactivity). `evs` counts the events. `runs` are the runs of effects, in order. `oof`: the depth of
    nested dispatches exceeded the fuel. -/
structure W where
  doc : Doc Hd := Doc.init
  other : List Nat := []
  next : Nat := 1
  regs : List Reg := []
  aborted : List Nat := []
  act : Option (List Nat) := none
  aeff : Bool := false
  effs : List Effect := []
  runs : List Nat := []
  evs : Nat := 0
  trace : List Obs := []
  done : List Disp := []
  oof : Bool := false

/-! ## The operations of the DOM on listeners -/

/-- Removes the listeners `l` of each target `y` with `p y l`; a delegation listener stays. -/
def dropLis (d : Doc Hd) (p : Nat → Lis Hd → Bool) : Doc Hd :=
  { d with nd := fun y => { d.nd y with
      listeners := (d.nd y).listeners.filter fun l => isRootAny l || !p y l } }

/-- Whether a listener has the type, the callback and the capture flag of another one
    ([DOM, add an event listener](https://dom.spec.whatwg.org/#add-an-event-listener) step 5). The callback
    of a native listener is the function of user code; that of a managed one is its own (`uid`). -/
def sameLis : Lis Hd → Lis Hd → Bool
  | .native t c h, .native u k g => t == u && c == k && h.fn == g.fn
  | .managed t c h, .managed u k g => t == u && c == k && h.uid == g.uid
  | _, _ => false

/-- `target.addEventListener(type, callback, opts)`
    ([DOM](https://dom.spec.whatwg.org/#add-an-event-listener)): nothing when the signal is aborted (step 2)
    or when the target has the same listener (step 5). The callback is the function L of AddManagedListener
    if `managed`, and otherwise a function of user code; it gets the next identity. -/
def addEventListener (w : W) (managed : Bool) (x : Nat) (t : String) (fn : Nat) (o : Opts) : W :=
  let h : Hd := ⟨w.next, fn, o⟩
  let l : Lis Hd := if managed then .managed t o.capture h else .native t o.capture h
  if (o.signal.any w.aborted.contains) || (w.doc.nd x).listeners.any (sameLis l) then w else
  { w with doc := step w.doc (if managed then .managed x t o.capture h else .native x t o.capture h)
           next := w.next + 1 }

/-- Whether `l` is the managed listener that `removeEventListener(type, L, opts)` removes: the type, the
    callback and the `capture` member of the options are compared
    ([DOM](https://dom.spec.whatwg.org/#dom-eventtarget-removeeventlistener)). -/
def isReg (r : Reg) : Lis Hd → Bool
  | .managed t c h => t == r.type && h.uid == r.uid && c == r.opts.capture
  | _ => false

/-- `r.target.removeEventListener(r.type, L, r.opts)` for the function L of the call `r` of `on`
    (sec-addmanagedlistener step 3). -/
def removeEventListener (w : W) (r : Reg) : W :=
  { w with doc := dropLis w.doc fun y l => y == r.target && isReg r l }

/-- `on(target, type, fn, opts)` (sec-events-on, sec-addmanagedlistener): the listener L is added with the
    options object, and the function returned remembers the call. The delay of the listeners for the
    pointer, touch and wheel types (event.managed.pointer-timing) is not modelled here. -/
def on (w : W) (x : Nat) (t : String) (fn : Nat) (o : Opts) : W :=
  let w1 := addEventListener w true x t fn o
  { w1 with next := w.next + 1, regs := w.regs ++ [⟨x, t, w.next, fn, o⟩] }

/-- The function that the call number `i` of `on` returned (sec-addmanagedlistener step 3,
    lib.events.on.remove). -/
def off (w : W) (i : Nat) : W := match w.regs[i]? with
  | some r => removeEventListener w r
  | none => w

/-- Whether the listener was added with the signal `a`. -/
def hasSignal (a : Nat) (l : Lis Hd) : Bool := (optsOf l).signal == some a

/-- `controller.abort()`: the listeners that were added with the signal are removed
    ([DOM, add an event listener](https://dom.spec.whatwg.org/#add-an-event-listener) step 6). -/
def abort (w : W) (a : Nat) : W :=
  { w with doc := dropLis w.doc fun _ l => hasSignal a l, aborted := a :: w.aborted }

/-- Get (sec-get): ActiveReaction, if any, records the signal. -/
def getSig (w : W) (s : Nat) : W := { w with act := w.act.map (· ++ [s]) }

/-- Runs statements; `D` dispatches an event. -/
def acts (D : Ev → W → W) : List Act → W → W
  | [], w => w
  | .get s :: as, w => acts D as (getSig w s)
  | .on x t f o :: as, w => acts D as (on w x t f o)
  | .listen x t f o :: as, w => acts D as (addEventListener w false x t f o)
  | .off i :: as, w => acts D as (off w i)
  | .abort a :: as, w => acts D as (abort w a)
  | .dispatch e :: as, w => acts D as (D e w)

/-! ## The dispatch -/

/-- The environment of one dispatch: the functions, the dispatch of a nested event, the number of the
    event, whether it is cancelable, and that of `Pkg12Events01` (the delegated handlers and the `disabled`
    properties, the event path, the type). Its listeners are those before the dispatch and are not used. -/
structure Env1 where
  P : Prog
  D : Ev → W → W
  ev : Nat
  cancelable : Bool
  E : Env Hd

/-- The state of a dispatch: the world, the state of `Pkg12Events01.dispatch`, the calls of this
    dispatch, and `event.defaultPrevented`. -/
structure DS where
  w : W
  base : St Hd
  own : List Obs
  canceled : Bool

/-- Calls the function of user code of `c` with a this value and arguments, in a listener that is passive
    or not: `preventDefault()` has no effect in a passive one
    ([DOM](https://dom.spec.whatwg.org/#set-the-canceled-flag)). The function runs its statements, with
    the reaction and the effect that are active. -/
def userCall (X : Env1) (passive : Bool) (this : Nat) (args : List Nat) (c : Call Hd) (s : DS) : DS :=
  let o : Obs := ⟨X.ev, X.E.type, c, this, args, s.w.act.isSome, s.w.aeff, passive⟩
  { w := acts X.D (X.P.body c.h.fn) { s.w with trace := s.w.trace ++ [o] }
    base := call X.E s.base c
    own := s.own ++ [o]
    canceled := s.canceled || (X.cancelable && X.P.prevents c.h.fn && !passive) }

/-- Runs `f` with ActiveReaction and ActiveEffect null, and restores both
    (sec-addmanagedlistener steps 1.b.i to 1.b.iii, sec-dispatchdelegated steps 10 and 14,
    lib.events.on.untracked). -/
def untracked (f : DS → DS) (s : DS) : DS :=
  let r := f { s with w := { s.w with act := none, aeff := false } }
  { r with w := { r.w with act := s.w.act, aeff := s.w.aeff } }

/-- Step 13.b of DispatchDelegated (sec-dispatchdelegated, `Pkg12Events01.dstep`). -/
def wdstep (X : Env1) (p : Bool) (tgt : Option Nat) (b x : Nat) (s : DS) : DS := match X.E.deleg x with
  | some h => if some x == tgt || !(X.E.nd x).disabled then
      userCall X p x [X.ev] ⟨h, x, b, .delegated, false⟩ s else s
  | none => s

/-- The loop of step 13 of DispatchDelegated (sec-dispatchdelegated, `Pkg12Events01.walk`). -/
def wwalk (X : Env1) (p : Bool) (tgt : Option Nat) (b : Nat) : List Nat → DS → DS
  | [], s => s
  | x :: xs, s => if x = b then s else
    if (wdstep X p tgt b x s).base.stop then wdstep X p tgt b x s
    else wwalk X p tgt b xs (wdstep X p tgt b x s)

/-- Steps 8 to 14 of DispatchDelegated (sec-dispatchdelegated, `Pkg12Events01.dgo`). -/
def wdgo (X : Env1) (p : Bool) (tgt : Option Nat) (cp : List Nat) (b : Nat) (was : Bool) (s : DS)
    (i : Nat) : DS :=
  if cp[i]? = some b then s else
  let s1 := untracked (wwalk X p tgt b (cp.drop i)) s
  { s1 with base := { s1.base with
      stoppedAt := if !was && s1.base.stop then some b else s1.base.stoppedAt, handledAt := some b } }

/-- DispatchDelegated(boundary, event) (sec-dispatchdelegated, `Pkg12Events01.ddel`), in a listener that is
    passive or not. -/
def wddel (X : Env1) (p : Bool) (j b : Nat) (s : DS) : DS :=
  if s.base.stop && s.base.stoppedAt == some b then s else
  let s0 : DS := if s.base.stop then s else { s with base := { s.base with stoppedAt := none } }
  let cp := composedPath X.E.path j
  match s.base.handledAt with
  | none => wdgo X p (tgtAt X.E.path j) cp b s.base.stop s0 0
  | some a =>
    if cp.contains a && isGlobal b then { s0 with base := { s0.base with handledAt := some b } }
    else if !cp.contains b then s0
    else wdgo X p (tgtAt X.E.path j) cp b s.base.stop s0 (startIndex cp b a)

/-- Whether a listener of the target `b` is passive
    ([DOM, add an event listener](https://dom.spec.whatwg.org/#add-an-event-listener) step 4); a delegation
    listener is added with `{ passive: IsPassiveEventType(type) }` (sec-createdelegationroot). -/
def passiveOf (P : Prog) (b : Nat) (t : String) : Lis Hd → Bool
  | .root _ => isPassiveEventType t
  | l => (optsOf l).passive.getD (defaultPassive P.top b t)

/-- The callback of the listener `l` of the target `b`, called by the host with `thisArg` and the event: a
    function of user code; the function L of AddManagedListener (sec-addmanagedlistener step 1); a
    delegation listener. -/
def wcallback (X : Env1) (j b : Nat) (l : Lis Hd) (thisArg : Nat) (args : List Nat) (s : DS) : DS :=
  let p := passiveOf X.P b X.E.type l
  match l with
  | .native _ c h => userCall X p thisArg args ⟨h, b, b, .native, c⟩ s
  | .managed _ c h =>
    if c then untracked (userCall X p thisArg (args.take 1) ⟨h, b, b, .managed, c⟩) s else
    let s1 := wddel X p j b { s with base := { s.base with threw := false } }
    if s1.base.threw || s1.base.stoppedAt == some b then s1
    else untracked (userCall X p thisArg (args.take 1) ⟨h, b, b, .managed, c⟩) s1
  | .root _ => wddel X p j b s

/-- Whether a listener is for the type and the phase. -/
def forPhase (t : String) (cap : Bool) : Lis Hd → Bool
  | .native u c _ | .managed u c _ => u == t && c == cap
  | .root u => u == t && !cap

/-- Whether the listener `l` of the target `b` has not been removed
    ([DOM, removed](https://dom.spec.whatwg.org/#event-listener-removed)): the target still has it. No two
    listeners have the same identity, so another one is not taken for it. -/
def present (w : W) (b : Nat) (l : Lis Hd) : Bool := (w.doc.nd b).listeners.any fun k => decide (k = l)

/-- Removes a listener that is invoked, if it has the option `once`
    ([DOM, inner invoke](https://dom.spec.whatwg.org/#concept-event-listener-inner-invoke) step 2.5). -/
def dropOnce (w : W) (b : Nat) (l : Lis Hd) : W :=
  if (optsOf l).once then { w with doc := dropLis w.doc fun y k => y == b && uidOf k == uidOf l } else w

/-- Invokes the listener `l` of the target `b`, the entry `j` of the path
    ([DOM, inner invoke](https://dom.spec.whatwg.org/#concept-event-listener-inner-invoke)): unless
    `stopImmediatePropagation()` was called, or the listener is for another type or phase, or it has been
    removed since the event came to the target. The this value is the target. -/
def winvoke (X : Env1) (j b : Nat) (cap : Bool) (s : DS) (l : Lis Hd) : DS :=
  if s.base.imm || !forPhase X.E.type cap l || !present s.w b l then s else
  wcallback X j b l b [X.ev] { s with w := dropOnce s.w b l }

/-- Invokes the listeners that the target of the entry `j` has when the event comes to it
    ([DOM, invoke](https://dom.spec.whatwg.org/#concept-event-listener-invoke)). -/
def wnode (X : Env1) (cap : Bool) (s : DS) (j : Nat) : DS :=
  if s.base.stop then s else
  match X.E.path[j]? with
  | some e => (s.w.doc.nd e.node).listeners.foldl (winvoke X j e.node cap) s
  | none => s

/-- The effects of the functions on a dispatch. -/
def fxOf (P : Prog) (h : Hd) : Eff := P.fx h.fn

/-- The environment of the dispatch of `e` in the world `w`; `D` dispatches nested events. -/
def envOf (D : Ev → W → W) (P : Prog) (e : Ev) (w : W) : Env1 :=
  ⟨P, D, w.evs, e.cancelable, w.doc.env (fxOf P) e.type e.composed e.target⟩

/-- The state at the start of the dispatch of a new event. -/
def startOf (w : W) : DS := ⟨{ w with evs := w.evs + 1 }, St.start {}, [], false⟩

/-- The state after the capture phase. -/
def wcapture (X : Env1) (w : W) : DS :=
  (List.range X.E.path.length).reverse.foldl (wnode X true) (startOf w)

/-- The two phases of a dispatch (`Pkg12Events01.dispatch`). -/
def wrun (X : Env1) (bubbles : Bool) (w : W) : DS :=
  (bubbleEntries X.E.path bubbles).foldl (wnode X false) (wcapture X w)

/-- `e.target.dispatchEvent(e)` for a new event, where `D` dispatches nested events. -/
def wdispatch (D : Ev → W → W) (P : Prog) (e : Ev) (w : W) : W :=
  let X := envOf D P e w
  let s := wrun X e.bubbles w
  { s.w with done := s.w.done ++ [⟨w.evs, e, X.E.path, s.own, s.canceled⟩] }

/-- The dispatch of an event with at most `n` levels of dispatches inside it. -/
def disp (P : Prog) : Nat → Ev → W → W
  | 0, _, w => { w with oof := true }
  | n + 1, e, w => wdispatch (disp P n) P e w

/-! ## Effects and the steps of a program -/

/-- Runs an effect (sec-runeffect): its body runs with the effect as ActiveReaction and ActiveEffect, and
    the signals that it reads become its dependencies. -/
def runBody (D : Ev → W → W) (as : List Act) (w : W) : W × List Nat :=
  let r := acts D as { w with act := some [], aeff := true }
  ({ r with act := w.act, aeff := w.aeff }, r.act.getD [])

/-- Runs the effect number `i`. -/
def runEffect (D : Ev → W → W) (w : W) (i : Nat) : W := match w.effs[i]? with
  | some f =>
    let r := runBody D f.body { w with runs := w.runs ++ [i] }
    { r.1 with effs := r.1.effs.set i { f with deps := r.2 } }
  | none => w

/-- A step of a program: an operation on the tree or of the runtime (`Pkg12Events01.Op`): `create` an
    element, `attachShadow`, `insert`, `remove`, `disable`, `register` a delegated type, `mount`, `unmount`,
    and `delegate`, a delegated event attribute (sec-setdelegatedhandler). `target` creates an event target
    that is not a node. `run` is user code outside any reaction, `effect` creates an effect and flushes,
    `set` assigns to a signal and flushes. -/
inductive Step where
  | create
  | target
  | attachShadow (h : Nat) (closed : Bool)
  | insert (x p : Nat)
  | remove (x : Nat)
  | disable (x : Nat) (b : Bool)
  | register (t : String)
  | mount (r : Nat)
  | unmount (r : Nat)
  | delegate (x : Nat) (t : String) (fn : Option Nat)
  | run (as : List Act)
  | effect (as : List Act)
  | set (s : Nat)

/-- An operation on the document. -/
def W.tree (w : W) (o : Op Hd) : W := { w with doc := step w.doc o }

/-- Whether an event target is in no tree. -/
def W.isOther (w : W) (x : Nat) : Bool := w.other.contains x

/-- One step, with the fuel `n` of `disp`. An operation on nodes does nothing for a target that is not a
    node. -/
def wstep (P : Prog) (n : Nat) (w : W) : Step → W
  | .create => w.tree .create
  | .target => { w.tree .create with other := w.doc.size :: w.other }
  | .attachShadow h c => if w.isOther h then w else w.tree (.attachShadow h c)
  | .insert x p => if w.isOther x || w.isOther p then w else w.tree (.insert x p)
  | .remove x => w.tree (.remove x)
  | .disable x b => if w.isOther x then w else w.tree (.disable x b)
  | .register t => w.tree (.register t)
  | .mount r => if w.isOther r then w else w.tree (.mount r)
  | .unmount r => w.tree (.unmount r)
  | .delegate x t f => if w.isOther x then w else w.tree (.delegate x t (f.map fun f => ⟨0, f, {}⟩))
  | .run as => acts (disp P n) as w
  | .effect as => runEffect (disp P n) { w with effs := w.effs ++ [⟨as, []⟩] } w.effs.length
  | .set s => ((List.range w.effs.length).filter fun i =>
      (w.effs[i]?.map (·.deps.contains s)).getD false).foldl (runEffect (disp P n)) w

/-- The world after the steps `os`, each with its fuel, from `w`. -/
def wsteps (P : Prog) (w : W) (os : List (Nat × Step)) : W := os.foldl (fun w o => wstep P o.1 w o.2) w

/-- The worlds that programs produce. -/
def WReach (P : Prog) (w : W) : Prop := ∃ os, w = wsteps P {} os

end SvelteRender.Pkg21StdlibMotion13
