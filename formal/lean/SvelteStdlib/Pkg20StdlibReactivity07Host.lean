/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-07: the part of the browser that `MediaQuery`
  (sec-mediaquery) and `svelte/reactivity/window` (sec-svelte-reactivity-window) use: the properties of `window`, the
  media query lists, the listeners and animation frame requests, and the objects that `new MediaQuery` made.

  The model of package 20-stdlib-reactivity-06 has a `Host` in its state, which code changes by a `HostOp`.
  Every operation is recorded in the trace.
-/

namespace SvelteStdlib
namespace Pkg20StdlibReactivity07

/-- The event types of the exports of `svelte/reactivity/window` (sec-svelte-reactivity-window-exports). -/
inductive EvType where
  | scroll | resize | online | offline
deriving DecidableEq, Repr

/-- What a callback is registered for: events of a type at `window`, the `change` event of a media query list (its number
    in the order of the calls of `window.matchMedia`), or the next animation frame. -/
inductive Target where
  | window (type : EvType)
  | list (l : Nat)
  | frame
deriving DecidableEq, Repr

/-- A registered callback: the function *update* of a state record of createSubscriber; the function check of `screenLeft`
    or `screenTop` (sec-svelte-reactivity-window-polled step 3) with the record of the export; the handler of
    sec-watchresolution. -/
inductive Callback where
  | update (s : Nat)
  | check (s : Nat)
  | resolution
deriving DecidableEq, Repr

/-- The state record that a callback belongs to. -/
def Callback.owner : Callback → Option Nat
  | .update s | .check s => some s
  | .resolution => none

/-- A registration, with a number that is never used again. -/
structure Reg where
  id : Nat
  target : Target
  cb : Callback
deriving DecidableEq, Repr

/-- A media query list (CSSOM View): the string that `matchMedia` was called with, as code units, and `matches`. -/
structure MediaList where
  media : List Nat
  isMatch : Bool
deriving DecidableEq, Repr

/-- A `MediaQuery` instance: [[List]] in the client variant, the own property `current` in the server variant. -/
inductive Obj (V : Type) where
  | list (l : Nat)
  | own (v : V)
deriving DecidableEq, Repr

/-- The browser. `props` are the live values of the properties of the table of sec-svelte-reactivity-window-exports, by row; `last` the
    variable of step 2 of sec-svelte-reactivity-window-polled; `matching` the media queries that match when `matchMedia` is
    called; `next` the number of the next registration. -/
structure Host (V : Type) where
  props : Nat → V
  last : Nat → V
  matching : List (List Nat)
  lists : List MediaList
  regs : List Reg
  next : Nat
  objs : List (Obj V)

/-- The operations. `construct` and `watch` do nothing: they mark a call of the constructor of `MediaQuery` and a performance of
    WatchResolution. `fire` does nothing either: the callbacks that it finds are called by the code after it. -/
inductive HostOp (V : Type) where
  | look
  | begin (props : Nat → V) (matching : List (List Nat))
  | construct (query : List Nat) (fallback : V)
  | watch (ratio : V)
  | matchMedia (media : List Nat)
  | object (o : Obj V)
  | listen (t : Target) (cb : Callback)
  | remove (ids : List Nat)
  | setProp (e : Nat) (v : V)
  | setLast (s : Nat) (v : V)
  | setMatches (l : Nat) (b : Bool)
  | fire (t : Target)

variable {V : Type}

def Host.empty (v : V) : Host V := ⟨fun _ => v, fun _ => v, [], [], [], 0, []⟩

/-- The effect of an operation. -/
def HostOp.apply : HostOp V → Host V → Host V
  | .look, h | .construct _ _, h | .watch _, h | .fire _, h => h
  | .begin props matching, h => { h with props, matching }
  | .matchMedia m, h => { h with lists := h.lists ++ [⟨m, h.matching.contains m⟩] }
  | .object o, h => { h with objs := h.objs ++ [o] }
  | .listen t cb, h => { h with regs := h.regs ++ [⟨h.next, t, cb⟩], next := h.next + 1 }
  | .remove ids, h => { h with regs := h.regs.filter (!ids.contains ·.id) }
  | .setProp e v, h => { h with props := fun i => if i = e then v else h.props i }
  | .setLast s v, h => { h with last := fun i => if i = s then v else h.last i }
  | .setMatches l b, h => { h with lists := h.lists.modify l ({ · with isMatch := b }) }

end Pkg20StdlibReactivity07
end SvelteStdlib
