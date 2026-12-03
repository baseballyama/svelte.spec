/-
  Annex D (SvelteStdlib, area "full"): `svelte/reactivity/window` (sec-svelte-reactivity-window):
  the event-driven values (CreateReactiveValue, sec-createreactivevalue, over the counting model of
  createSubscriber of SvelteStdlib/Subscriber.lean), the polled values `screenLeft` and
  `screenTop` (sec-svelte-reactivity-window-polled) and `devicePixelRatio`
  (sec-svelte-reactivity-window-dpr, sec-watchresolution). The window's properties are values of
  a type `W` given by the host; when they change and which events are dispatched are operations
  of the model.

  The listener (or the polling) of an export is not a field of the state: it is held exactly
  between a call of start and the next call of the function start returned
  (sec-createsubscriber-function), that is while `held` of the start/stop log of the
  createSubscriber state is 1. The theorems of FullWindowProofs.lean derive from
  `Subscriber.held_iff_active` that this is exactly while [[Count]] is positive.
-/
import SvelteStdlib.Subscriber

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace FullWindow

open Subscriber

variable {W : Type} [DecidableEq W]

/-- Whether the listener added by start (sec-createreactivevalue: the `start` argument adds the
    listeners of the export's events; sec-svelte-reactivity-window-polled: it requests an
    animation frame) is held: start was called once more than the function it returned. -/
def listening (cs : CS) : Prop := held cs.log = 1

instance (cs : CS) : Decidable (listening cs) := inferInstanceAs (Decidable (held cs.log = 1))

/-! ### Event-driven values -/

/-- An export of the table of sec-svelte-reactivity-window-exports with change events: the
    createSubscriber state of CreateReactiveValue (sec-createreactivevalue step 1), the live value
    of the property, whether the module runs in a browser, and the event types of the export
    (sec-svelte-reactivity-window-exports). -/
structure EV (W : Type) where
  cs : CS
  value : W
  browser : Bool
  events : List String

/-- A new export (sec-createreactivevalue step 1: createSubscriber step 1). -/
def winit (v : W) (browser : Bool) (events : List String) : EV W := ⟨CS.init, v, browser, events⟩

/-- The getter of `current` (sec-createreactivevalue step 2): step 2.a calls subscribe (in a
    tracking context or not, sec-createsubscriber-function step 2), step 2.b reads the property,
    or undefined (`none`) outside a browser (the `read` argument of the table of
    sec-svelte-reactivity-window-exports). -/
def readCurrent (σ : EV W) (tracking : Bool) : Option W × EV W :=
  ((if σ.browser then some σ.value else none), { σ with cs := step σ.cs (.sub tracking) })

/-- An event of type τ dispatched at `window`: the listener added by start, while it is held,
    calls update (sec-createsubscriber-function step 2.c.i.1) when τ is one of the export's
    event types (AddManagedListener, sec-addmanagedlistener, registers it for those types only). -/
def dispatch (σ : EV W) (τ : String) : EV W :=
  if listening σ.cs ∧ τ ∈ σ.events then { σ with cs := step σ.cs .update } else σ

/-- The property changes without an event (for example `scrollX` changes until the `scroll` event
    is dispatched); the host, not this document, decides this. (sec-svelte-reactivity-window-exports) -/
def hostSet (σ : EV W) (v : W) : EV W := { σ with value := v }

/-- The operations on an event-driven export: a read of `current` (tracking or not), the
    destruction of a render effect of createSubscriber and a flush (sec-createsubscriber-function
    step 2.c.iii, sec-flush), an event dispatched at `window`, and a change of the property by the
    host. -/
inductive WOp (W : Type) where
  | read (tracking : Bool)
  | teardown
  | flush
  | event (τ : String)
  | host (v : W)

/-- One operation (sec-createreactivevalue, sec-createsubscriber-function). -/
def wstep (σ : EV W) : WOp W → EV W
  | .read t => (readCurrent σ t).2
  | .teardown => { σ with cs := step σ.cs .teardown }
  | .flush => { σ with cs := step σ.cs .flush }
  | .event τ => dispatch σ τ
  | .host v => hostSet σ v

/-- A sequence of operations (sec-createreactivevalue). -/
def wrun (σ : EV W) : List (WOp W) → EV W
  | [] => σ
  | o :: os => wrun (wstep σ o) os

/-- The value of the property after a sequence of operations: the last value the host set. (lib.window.value) -/
def lastHost (v : W) : List (WOp W) → W
  | [] => v
  | .host w :: os => lastHost w os
  | _ :: os => lastHost v os

/-! ### Polled values -/

/-- `screenLeft` or `screenTop` (sec-svelte-reactivity-window-polled): the createSubscriber state,
    the live value, and `last` (step 2 of start). -/
structure PV (W : Type) where
  cs : CS
  value : W
  last : W

/-- A new export; `last` is only read while polling, after start has set it. (sec-svelte-reactivity-window-polled) -/
def pinit (v : W) : PV W := ⟨CS.init, v, v⟩

/-- A read of `current` (sec-createreactivevalue step 2.a): subscribe; when it calls start (its
    start/stop log grows), step 2 of start records `last`. -/
def pread (σ : PV W) (t : Bool) : PV W :=
  let cs := step σ.cs (.sub t)
  { σ with cs := cs, last := if cs.log = σ.cs.log then σ.last else σ.value }

/-- An animation frame (step 3 of start, the callback check): a frame is requested exactly while
    the polling is held (from step 4 of start until the function of step 5 cancels it); check
    compares the value with `last` (step 3.c), records it and calls update when it differs. (sec-svelte-reactivity-window-polled step 3) -/
def pframe (σ : PV W) : PV W :=
  if listening σ.cs ∧ σ.value ≠ σ.last then { σ with last := σ.value, cs := step σ.cs .update } else σ

/-- The operations of the model (sec-svelte-reactivity-window-polled). -/
inductive POp (W : Type) where
  | read (tracking : Bool)
  | teardown
  | flush
  | frame
  | host (v : W)

/-- One operation (sec-svelte-reactivity-window-polled). -/
def pstep (σ : PV W) : POp W → PV W
  | .read t => pread σ t
  | .teardown => { σ with cs := step σ.cs .teardown }
  | .flush => { σ with cs := step σ.cs .flush }
  | .frame => pframe σ
  | .host v => { σ with value := v }

/-- A sequence of operations (sec-svelte-reactivity-window-polled). -/
def prun (σ : PV W) : List (POp W) → PV W
  | [] => σ
  | o :: os => prun (pstep σ o) os

/-! ### devicePixelRatio -/

/-- `devicePixelRatio` in a browser (sec-svelte-reactivity-window-dpr): [[Source]] (its value and
    version), the ratio X of the media query list `(resolution: Xdppx)` being watched
    (sec-watchresolution step 1), and the live ratio of the host. -/
structure DPR (W : Type) where
  val : W
  ver : Nat
  watched : W
  dpr : W

/-- The module is evaluated in a browser (sec-svelte-reactivity-window-dpr step 2): the source
    holds the ratio and the query for it is watched. -/
def dprInit (d : W) : DPR W := ⟨d, 0, d, d⟩

/-- The handler of the `change` event of the watched list (sec-watchresolution step 2): Set the
    source to the ratio (sec-set: a new version exactly when it differs), remove the listener and
    watch the query for the current ratio (steps 2.b and 2.c). -/
def dprChange (σ : DPR W) : DPR W :=
  { σ with val := σ.dpr, ver := if σ.val = σ.dpr then σ.ver else σ.ver + 1, watched := σ.dpr }

/-- The host's ratio becomes d. The watched list `(resolution: Xdppx)` matches exactly when the
    ratio is X, and fires `change` when whether it matches changes (CSSOM View, MediaQueryList);
    the handler then runs. (sec-watchresolution) -/
def dprRatio (σ : DPR W) (d : W) : DPR W :=
  let σ' := { σ with dpr := d }
  if decide (σ.dpr = σ.watched) ≠ decide (d = σ.watched) then dprChange σ' else σ'

/-- A sequence of operations (sec-watchresolution). -/
def dprRun (σ : DPR W) : List W → DPR W
  | [] => σ
  | d :: ds => dprRun (dprRatio σ d) ds

/-- The number of changes in a sequence of ratios starting from d. (lib.window.dpr) -/
def changes (d : W) : List W → Nat
  | [] => 0
  | e :: es => (if d = e then 0 else 1) + changes e es

end FullWindow
end SvelteStdlib
