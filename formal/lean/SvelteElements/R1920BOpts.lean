/-
  Annex D.12 (SvelteElements), area "r1920b-opts": the DOM listeners of a custom element host with
  all the options of `addEventListener` (`capture`, `once`, `passive`, `signal`), aborted signals,
  and DOM events whose listeners call `preventDefault()`, `stopPropagation()` and
  `stopImmediatePropagation()` and add or remove listeners of the element while they run, over
  the composed host of sec-annex-d-elements-ext (`xstep`) and its trace of sec-annex-d-elements-r1920b
  (sec-host-addeventlistener, sec-host-removeeventlistener, ce.event.dispatcher,
  ce.event.dom-listener, ce.event.remove; legacy.api.passive and legacy.on.modifier.passive for the
  actions `passive` and `nonpassive` of svelte/legacy). See spec/93-annex-d-formal/12-elements.md
  (sec-annex-d-elements-r1920b-opts).

  DOM is an external standard: its algorithms that this file needs are transcribed with links,
  never taken as axioms ([DOM add an event listener](https://dom.spec.whatwg.org/#add-an-event-listener),
  [remove an event listener](https://dom.spec.whatwg.org/#remove-an-event-listener),
  [dispatch](https://dom.spec.whatwg.org/#concept-event-dispatch) steps 5.13 and 5.14 at the
  target, [invoke](https://dom.spec.whatwg.org/#concept-event-listener-invoke),
  [inner invoke](https://dom.spec.whatwg.org/#concept-event-listener-inner-invoke),
  [preventDefault](https://dom.spec.whatwg.org/#dom-event-preventdefault) with the canceled flag
  and the in passive listener flag, and [AbortSignal](https://dom.spec.whatwg.org/#abortsignal)
  with its abort algorithms). What a listener does when it runs is user code: a parameter `act`.
-/
import SvelteElements.R1920BRegs

namespace SvelteElements.CE.R1920BOpts

open SvelteElements SvelteElements.CE SvelteElements.CE.Full SvelteElements.CE.Ext
open SvelteElements.CE.R19
open SvelteElements.CE.R1920B (OEv proj tstate CompOK)

variable {V : Type}

/-! ## DOM event listeners with their options -/

/-- A DOM event listener of the element ([DOM event listener](https://dom.spec.whatwg.org/#concept-event-listener)):
    type, callback (`l`), capture, once, passive (null resolved to the default passive value,
    which is false for an element that is not the document element or the body, DOM add an event
    listener step 4), signal (`sig`, an abort signal by number), and an identity `uid`: two
    listeners with the same type, callback and capture added at different times are different
    objects (their `removed` flags are distinct, DOM inner invoke step 2.1). -/
structure DL where
  t : String
  l : Nat
  c : Bool
  once : Bool
  passive : Bool
  sig : Option Nat
  uid : Nat
deriving DecidableEq, Repr

/-- The triple by which DOM compares listeners (DOM add an event listener step 5, remove an event
    listener): type, callback and capture. -/
def DL.key (e : DL) : String × Nat × Bool := (e.t, e.l, e.c)

/-- A call that a listener makes on the element while it runs (sec-host-addeventlistener,
    sec-host-removeeventlistener): `addEventListener(t, l, { capture: c })` or
    `removeEventListener(t, l, { capture: c })`. -/
inductive NOp where
  | add (t : String) (l : Nat) (c : Bool)
  | remove (t : String) (l : Nat) (c : Bool)
deriving DecidableEq, Repr

/-- What a listener does when it is invoked (user code, a parameter): whether it calls
    `preventDefault()`, `stopPropagation()` and `stopImmediatePropagation()` on the event, and the
    calls of `addEventListener` and `removeEventListener` on the element it makes, in order. -/
structure Act where
  prevent : Bool := false
  stop : Bool := false
  stopImm : Bool := false
  ops : List NOp := []
deriving Repr

/-- The flags of an event ([DOM event](https://dom.spec.whatwg.org/#concept-event)): the canceled
    flag, the stop propagation flag and the stop immediate propagation flag. -/
structure Flags where
  canceled : Bool := false
  stop : Bool := false
  imm : Bool := false
deriving DecidableEq, Repr

/-- Whether a signal is aborted (DOM add an event listener step 2). -/
def sigAborted (ab : List Nat) : Option Nat → Bool
  | some k => ab.contains k
  | none => false

/-! ## Dispatch at the target, for any element -/

/-- How a dispatch reads and changes the element it runs on: its event listener list, DOM's
    "remove an event listener" of one listener object, and the calls that a listener makes
    on the element while it runs (its methods `addEventListener` and `removeEventListener`, which
    for a custom element host are those of sec-host-addeventlistener and
    sec-host-removeeventlistener), with the events they record. -/
structure DomOps (σ V : Type) where
  ls : σ → List DL
  drop : σ → DL → σ
  nested : σ → List NOp → Except V (σ × List OEv)

section
variable {σ : Type} (D : DomOps σ V) (act : Nat → Act) (cn : Bool)

/-- The state of a dispatch ([DOM dispatch](https://dom.spec.whatwg.org/#concept-event-dispatch),
    ce.event.dom-listener): the element, the flags of the event, the listeners invoked so far and
    the events recorded by the calls they made (sec-annex-d-elements-r1920b trace). -/
abbrev DSt (σ : Type) := σ × Flags × List DL × List OEv

/-- [DOM inner invoke](https://dom.spec.whatwg.org/#concept-event-listener-inner-invoke) over a
    clone `cl` of the listener list, already restricted to the type of the event and to the phase
    (steps 2.2 to 2.4). For each listener: if it was removed since the clone was made (the listener
    object is no longer in the list: its `removed` flag is set, step 2.1), skip it; if it has `once`, remove it from the element
    (step 2.5, DOM's "remove an event listener", not the element's `removeEventListener`); call it
    (step 2.9): `preventDefault()` sets the canceled flag only when the event is cancelable (`cn`)
    and the listener is not passive (steps 2.6 and 2.10, the in passive listener flag),
    `stopPropagation()` and `stopImmediatePropagation()` set their flags, and its calls on the
    element run; then stop when the stop immediate propagation flag is set (step 2.11). -/
def invoke : List DL → DSt σ → Except V (DSt σ)
  | [], st => pure st
  | e :: es, (s, f, inv, tr) =>
    if (D.ls s).contains e then do
      let s1 := if e.once then D.drop s e else s
      let a := act e.l
      let f1 : Flags :=
        { canceled := f.canceled || (cn && a.prevent && !e.passive),
          stop := f.stop || a.stop || a.stopImm,
          imm := f.imm || a.stopImm }
      let (s2, tr2) ← D.nested s1 a.ops
      if a.stopImm then pure (s2, f1, inv ++ [e], tr ++ tr2)
      else invoke es (s2, f1, inv ++ [e], tr ++ tr2)
    else invoke es (s, f, inv, tr)

/-- An event of type `t` dispatched on the element, at the target
    ([DOM dispatch](https://dom.spec.whatwg.org/#concept-event-dispatch) steps 5.13 and 5.14 with
    [invoke](https://dom.spec.whatwg.org/#concept-event-listener-invoke)): first the capturing
    listeners of the type, from a clone of the list made then, and, unless the stop propagation
    flag is set (invoke step 4), the other listeners of the type, from a clone made after the first
    phase, so that a non-capturing listener added by a capturing one is invoked. Returns the element,
    the flags, the listeners invoked and the events recorded. -/
def domEvent (t : String) (s : σ) : Except V (DSt σ) := do
  let r1 ← invoke D act cn ((D.ls s).filter fun e => e.t == t && e.c) (s, {}, [], [])
  if r1.2.1.stop then pure r1
  else invoke D act cn ((D.ls r1.1).filter fun e => e.t == t && !e.c) r1

end

/-! ## The custom element host with DOM listener options -/

/-- The state (sec-annex-d-elements-r1920b-opts): the composed host of sec-annex-d-elements-ext
    (`x`, whose field `x.dom` holds the triples of the DOM listeners), the DOM listeners of the
    element with all their options, in order (`ls`), the aborted signals, and the next identity. -/
structure PHost (V : Type) where
  x : XHost V
  ls : List DL
  aborted : List Nat
  next : Nat

/-- A new element (sec-createcustomelementclass): no listener, no aborted signal. -/
def PHost.new (cfg : ShadowCfg) (styled : Bool) : PHost V := ⟨XHost.new cfg styled, [], [], 0⟩

/-- An operation of a program: an operation of the composed host (`addEventListener` without
    options and `removeEventListener` included), `addEventListener(t, l, { capture, once, passive,
    signal })`, `abort()` of the controller of a signal, a DOM event of type `t` dispatched on the
    element (cancelable or not, with what each listener does, `act`), and a component event of type
    `t` dispatched by the instance (ce.event.dispatcher). -/
inductive POp (V : Type) where
  | op (o : XOp V)
  | addOpts (t : String) (l : Nat) (c once passive : Bool) (sig : Option Nat)
  | abort (k : Nat)
  | domFire (t : String) (cancelable : Bool) (act : Nat → Act)
  | compFire (t : String)

section
variable (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool)

/-- `addEventListener(t, l, options)` on the host (sec-host-addeventlistener): steps 1 and 2
    (`xstep` of the addition, which does not read the options), and step 3, DOM's add an event
    listener: nothing when the signal is aborted (step 2), nothing when a listener with the same
    type, callback and capture is there (step 5), otherwise the listener is appended (step 6) with
    its options and its signal, whose abort algorithm will remove it (step 7). -/
def hadd (s : PHost V) (t : String) (l : Nat) (c once passive : Bool) (sig : Option Nat) :
    Except V (PHost V) := do
  let x' ← xstep C O tpl css s.x (.add t l c)
  if sigAborted s.aborted sig then pure { s with x := { x' with dom := s.x.dom } }
  else if s.ls.any (·.key == (t, l, c)) then pure { s with x := x' }
  else pure { s with x := x', ls := s.ls ++ [⟨t, l, c, once, passive, sig, s.next⟩], next := s.next + 1 }

/-- `removeEventListener(t, l, { capture: c })` on the host (sec-host-removeeventlistener): step 1
    removes the DOM listener with the same type, callback and capture, whatever its other options
    (DOM remove an event listener), and steps 2 and 3 are those of `xstep`. -/
def hrem (s : PHost V) (t : String) (l : Nat) (c : Bool) : Except V (PHost V) := do
  let x' ← xstep C O tpl css s.x (.remove t l c)
  pure { s with x := x', ls := s.ls.filter (·.key != (t, l, c)) }

/-- DOM's "remove an event listener" of the listener object `e` (inner invoke step 2.5, for
    `once`). It does not call the element's `removeEventListener`, so nothing of
    sec-host-removeeventlistener is performed. -/
def dropE (s : PHost V) (e : DL) : PHost V :=
  let ls' := s.ls.filter (· != e)
  { s with ls := ls', x := { s.x with dom := ls'.map DL.key } }

/-- `abort()` of the controller of signal `k` ([DOM signal abort](https://dom.spec.whatwg.org/#abortsignal-signal-abort)):
    the first time, the signal becomes aborted and its abort algorithms run, which remove the
    listeners added with it (DOM add an event listener step 7); later calls do nothing. -/
def abortK (s : PHost V) (k : Nat) : PHost V :=
  if s.aborted.contains k then s
  else
    let ls' := s.ls.filter (·.sig != some k)
    { s with aborted := k :: s.aborted, ls := ls', x := { s.x with dom := ls'.map DL.key } }

/-- One call that a listener makes on the element while it runs, with the event it records
    (sec-host-addeventlistener without options, sec-host-removeeventlistener). -/
def nstep (s : PHost V) : NOp → Except V (PHost V × List OEv)
  | .add t l c => do pure (← hadd C O tpl css s t l c false false none, [.add t l c false])
  | .remove t l c => do pure (← hrem C O tpl css s t l c, [.rem t l c])

/-- The calls that a listener makes on the element while it runs, in order (DOM inner invoke step
    2.9; sec-host-addeventlistener and sec-host-removeeventlistener for each, `nstep`). -/
def nrun : PHost V → List NOp → Except V (PHost V × List OEv)
  | s, [] => pure (s, [])
  | s, o :: os => do
    let (s1, e1) ← nstep C O tpl css s o
    let (s2, e2) ← nrun s1 os
    pure (s2, e1 ++ e2)

/-- The dispatch interface of the custom element host (ce.event.dom-listener): its DOM listener
    list, DOM's remove an event listener of one object (inner invoke step 2.5, `dropE`), and the
    calls of `addEventListener` and `removeEventListener` of sec-host-addeventlistener and
    sec-host-removeeventlistener (`nrun`). -/
def hostOps : DomOps (PHost V) V :=
  { ls := (·.ls), drop := dropE, nested := nrun C O tpl css }

/-- The events of an operation of the composed host, as `oevs` of sec-annex-d-elements-r1920b
    records them (sec-host-addeventlistener, sec-host-removeeventlistener, sec-host-connected
    step 16, sec-host-disconnected step 2). -/
def xevs (x : XHost V) (x' : XHost V) : XOp V → List OEv
  | .add t l c => [.add t l c false]
  | .remove t l c => [.rem t l c]
  | _ => if CEInt.creates x x'.h then [.cre x'.ev.regs]
    else if CEInt.destroys x x'.h then [.des] else []

/-- The result of an operation that dispatches an event: the listeners called, in order, and, for
    a DOM event, the return value of `dispatchEvent` (false exactly when the canceled flag is set). -/
abbrev PRes := List Nat × Bool

/-- One operation (sec-annex-d-elements-r1920b-opts); returns the new state, the events of the
    trace, and the result of a dispatch:

  * an operation of the composed host: an addition without options is `hadd` (no `once`, not
    passive, no signal), a removal is `hrem`, any other is `xstep`;
  * `addOpts`: `hadd` with the options;
  * `abort k`: `abortK`;
  * `domFire t cn act`: `domEvent` (the trace records the calls the listeners made and then the
    DOM event with the listeners invoked);
  * `compFire t`: `dispatchC` (ce.event.dispatcher, sec-addcomponenteventlistener step 1). -/
def pstep (s : PHost V) : POp V → Except V (PHost V × List OEv × PRes)
  | .op (.add t l c) => do
    let s' ← hadd C O tpl css s t l c false false none
    pure (s', [.add t l c false], ([], true))
  | .op (.remove t l c) => do
    let s' ← hrem C O tpl css s t l c
    pure (s', [.rem t l c], ([], true))
  | .op o => do
    let x' ← xstep C O tpl css s.x o
    pure ({ s with x := x' }, xevs s.x x' o, ([], true))
  | .addOpts t l c once p sig => do
    let s' ← hadd C O tpl css s t l c once p sig
    pure (s', [.add t l c once], ([], true))
  | .abort k => pure (abortK s k, [], ([], true))
  | .domFire t cn act => do
    let (s', f, inv, tr) ← domEvent (hostOps C O tpl css) act cn t s
    pure (s', tr ++ [.dom t (inv.map (·.l))], (inv.map (·.l), !f.canceled))
  | .compFire t => pure (s, [.comp t (dispatchC s.x.ev t)], (dispatchC s.x.ev t, true))

/-- A run of a program on the host (sec-annex-d-elements-r1920b-opts: `pstep` for each operation,
    sec-host-addeventlistener, sec-host-removeeventlistener, ce.event.dispatcher,
    ce.event.dom-listener): the final state, the trace (appended to `acc`) and the result of every
    operation. -/
def prun : PHost V → List OEv → List (POp V) → Except V (PHost V × List OEv × List PRes)
  | s, acc, [] => pure (s, acc, [])
  | s, acc, o :: os => do
    let (s', e, r) ← pstep C O tpl css s o
    let (sf, tr, rs) ← prun s' (acc ++ e) os
    pure (sf, tr, r :: rs)

end

end SvelteElements.CE.R1920BOpts
