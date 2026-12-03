/-
  Annex D.12 (SvelteElements), area "ext": the custom element host composed with its events, its
  slots, the style sheet of the component and the mode of its shadow root
  (sec-custom-elements, sec-annex-d-elements-ext).

  `Full/Events.lean`, `Full/Slots.lean` and `Host.lean` model the component events, the slots and
  the props of a host as three separate machines. `XHost` runs them together, on one sequence of
  operations of a program (attribute and property writes, the component's own assignments,
  connections, disconnections, microtasks, `flushSync`, `addEventListener` and
  `removeEventListener` with their `capture` flag, and changes of the child nodes of the element):

  * the props part is exactly the host machine with upgrades (`createU`, `runTaskU`), so every
    theorem of `HostProofs.lean`, `Full/Class.lean` and `Full/Own.lean` applies to it (`xrun_host`);
  * the creation microtask of connectedCallback (sec-host-connected) also performs steps 5 to 7
    (the slots record and `children`, from the child nodes the element has when the microtask
    runs) and steps 16 and 17 (the pending listeners), and the destruction microtask
    (sec-host-disconnected) ends the registrations of the instance;
  * the first effects of an instance run at the first flush after its creation
    (ce.lifecycle.no-flush), and AppendStyles (sec-css-output-injected-client) adds the style
    sheet to the root node of the target before them (ce.compile.css-before-effects);
  * the native `slot` elements of a shadow root show the child nodes that HTML assigns to them,
    computed from the current child nodes, while the slots record keeps the child nodes of the
    creation (the NOTE of sec-custom-element-slots).

  See spec/93-annex-d-formal/12-elements.md (sec-annex-d-elements-ext).
-/
import SvelteElements.Full.Own
import SvelteElements.Full.Events
import SvelteElements.Full.Slots

namespace SvelteElements.CE.Ext

open SvelteElements SvelteElements.CE SvelteElements.CE.Full

variable {V : Type}

/-- An entry of the observable log of a composed host (sec-annex-d-elements-ext): the style
    element added to the root node (AppendStyles step 5, sec-css-output-injected-client), the
    first run of the effects (`$effect`, `onMount`) of the instance of generation `g`
    (ce.lifecycle.no-flush), and the destruction of that instance (ce.lifecycle.destroy). -/
inductive XLog where
  | style
  | effects (g : Nat)
  | destroyed (g : Nat)
deriving DecidableEq, Repr

/-- A custom element host with its events, slots, style sheet and shadow root
    (sec-custom-elements-conventions, sec-annex-d-elements-ext):

  * `h`: the host machine of `Host.lean` (attributes, [[Data]], own properties, [[Instance]],
    [[Connected]], the pending microtasks);
  * `ev`: [[PendingListeners]] and the component event registrations (sec-host-event-listeners),
    with `removeReq` as removeEventListener;
  * `dom`: the DOM event listeners of the element (type, listener, capture), as DOM keeps them
    (addEventListener adds a listener unless an equal one is there; removeEventListener removes
    the one with the same type, callback and capture,
    [DOM](https://dom.spec.whatwg.org/#add-an-event-listener));
  * `kids`: the child nodes of the element (its light DOM, sec-custom-element-slots);
  * `slots`: the slots record of the current instance (sec-host-connected step 7), none without
    an instance; `children`: the value stored in [[Data]] under `children` (step 7.a);
  * `shadow`: [[ShadowRoot]] (sec-createcustomelementclass step 1.c), with its mode;
  * `styled`: whether the root node of the target holds the style element of the component
    (AppendStyles step 5); `fresh`: whether the effects of the current instance have not run
    yet; `log`: the observable log. -/
structure XHost (V : Type) where
  h : Host V
  ev : EvHost
  dom : List (String × Nat × Bool)
  kids : List HChild
  slots : Option (List (String × SlotVal))
  children : Option ChildrenVal
  shadow : Option ShadowMode
  styled : Bool
  fresh : Bool
  log : List XLog

/-- A new element of the class (sec-createcustomelementclass): the shadow root of the
    configuration `cfg`, no child nodes, no listeners, no instance; `styled` says whether the
    root node already holds the style element (for `shadow: "none"`, another element of the
    document may have added it, sec-css-output-injected-client step 5). -/
def XHost.new (cfg : ShadowCfg) (styled : Bool) : XHost V :=
  { h := Host.new, ev := EvHost.new, dom := [], kids := [], slots := none, children := none,
    shadow := ctorShadowRoot cfg, styled, fresh := false, log := [] }

/-- An operation of a program on a composed host (sec-annex-d-elements-ext). -/
inductive XOp (V : Type) where
  | setAttribute (name s : String)
  | removeAttribute (name : String)
  | setProp (name : String) (v : V)
  | selfAssign (name : String) (v : V)
  | connect
  | disconnect
  | microtask
  | flushSync
  | add (t : String) (l : Nat) (capture : Bool)
  | remove (t : String) (l : Nat) (capture : Bool)
  | append (c : HChild)
  | removeChild (k : Nat)

/-- The props part of an operation: the host machine with upgrades (`Host.lean`,
    `Full/Class.lean`, `Full/Own.lean`); listeners and child nodes do not touch it
    (sec-host-connected, sec-hostpropset, sec-host-attribute-changed). -/
def hstep (C : Comp V) (O : Oracle V) (h : Host V) : XOp V → Except V (Host V)
  | .setAttribute n s => setAttribute C O h n s
  | .removeAttribute n => removeAttribute C O h n
  | .setProp n v => setPropU C O h n v
  | .selfAssign n v => pure (selfAssign C O h n v)
  | .connect => pure (connect h)
  | .disconnect => pure (disconnect h)
  | .microtask => match h.queue with
    | [] => pure h
    | t :: ts => runTaskU C O { h with queue := ts } t
  | .flushSync => flushSync C O h
  | _ => pure h

/-- Whether an operation flushes the instance (sec-flush): `flushSync()`, the microtask flush,
    and an assignment of a declared prop through the accessor of an instance, which flushes
    synchronously (ce.compile.accessor-sync, ce.prop.set-sync). -/
def flushes (C : Comp V) (h : Host V) : XOp V → Bool
  | .flushSync => true
  | .microtask => h.queue.head? == some .flush
  | .setProp n _ => (getAttr n h.own).isNone && (defOf C.defs n).isSome && C.isDeclared n &&
      h.inst.isSome
  | _ => false

/-- addEventListener on the DOM listeners of the element: nothing when an equal listener (same
    type, callback and capture) is there ([DOM](https://dom.spec.whatwg.org/#add-an-event-listener)
    step 5; sec-host-addeventlistener step 3). -/
def addDom (d : List (String × Nat × Bool)) (t : String) (l : Nat) (c : Bool) :
    List (String × Nat × Bool) :=
  if d.contains (t, l, c) then d else d ++ [(t, l, c)]

/-- Steps 1 and 2 of `xpost`: the new props part `h'`, listeners and child nodes
    (sec-host-addeventlistener, sec-host-removeeventlistener, sec-custom-element-slots). -/
def xmid (xs : XHost V) (h' : Host V) : XOp V → XHost V
  | .add t l c => { xs with h := h', ev := addL xs.ev t l, dom := addDom xs.dom t l c }
  | .remove t l c => { xs with h := h', ev := removeReq xs.ev t l, dom := xs.dom.erase (t, l, c) }
  | .append c => { xs with h := h', kids := xs.kids ++ [c] }
  | .removeChild k => { xs with h := h', kids := xs.kids.eraseIdx k }
  | _ => { xs with h := h' }

/-- Step 3 of `xpost`: the creation (sec-host-connected steps 5 to 7, 16 and 17) or the
    destruction (sec-host-disconnected step 2) of the instance, decided by the props part before
    (`xs.h`) and after (`h'`) the operation. -/
def xlife (tpl : List SlotEl) (xs : XHost V) (h' : Host V) (x : XHost V) : XHost V :=
  if xs.h.inst.isNone && h'.inst.isSome then
    let r := slotsRecord (slotNames tpl) (existing xs.kids) xs.children
    { x with ev := createE x.ev, slots := some r.1, children := r.2, fresh := true }
  else if xs.h.inst.isSome && h'.inst.isNone then
    { x with ev := { x.ev with inst := false, regs := [] }, slots := none, fresh := false,
             log := x.log ++ ((xs.h.inst.map (·.gen)).toList.map XLog.destroyed) }
  else x

/-- Step 4 of `xpost`: the first effects of the instance at a flush, after AppendStyles
    (ce.compile.css-before-effects, sec-css-output-injected-client). -/
def xfirst (C : Comp V) (css : Bool) (xs : XHost V) (h' : Host V) (op : XOp V) (x : XHost V) :
    XHost V :=
  if flushes C xs.h op && x.fresh && h'.inst.isSome then
    { x with styled := x.styled || css, fresh := false,
             log := x.log ++ (if css && !x.styled then [XLog.style] else []) ++
               ((h'.inst.map (·.gen)).toList.map XLog.effects) }
  else x

/-- One operation of the program on the composed host (sec-annex-d-elements-ext):

  1. the props part (`hstep`);
  2. listeners (sec-host-addeventlistener, sec-host-removeeventlistener with step 2) and child
     nodes;
  3. when the operation created the instance (the creation microtask, sec-host-connected steps 5
     to 7 and 16, 17): the slots record and `children` from the child nodes the element has now,
     and the pending listeners are registered; when it destroyed the instance
     (sec-host-disconnected step 2): no instance, no registrations, no slots record;
  4. when it flushed an instance whose effects have not run: AppendStyles adds the style element
     to the root node unless it is there, and then the effects run (ce.compile.css-before-effects,
     sec-css-output-injected-client). `css` says whether the component has a style sheet. The
     new props part is `h'`. -/
def xpost (C : Comp V) (tpl : List SlotEl) (css : Bool) (xs : XHost V) (h' : Host V)
    (op : XOp V) : XHost V :=
  xfirst C css xs h' op (xlife tpl xs h' (xmid xs h' op))

/-- One operation of the program on the composed host: the props part (`hstep`), then the rest
    (`xpost`) (sec-annex-d-elements-ext). -/
def xstep (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool) (xs : XHost V)
    (op : XOp V) : Except V (XHost V) := do
  let h' ← hstep C O xs.h op
  pure (xpost C tpl css xs h' op)

/-- The event operations of `Full/Events.lean` that one operation performs
    (sec-host-addeventlistener, sec-host-removeeventlistener, sec-host-connected steps 16 and 17):
    an addition, a removal, the creation of the instance, or none. -/
def evOps (xs : XHost V) (h' : Host V) : XOp V → List EvOp
  | .add t l _ => [.add t l]
  | .remove t l _ => [.remove t l]
  | _ => if xs.h.inst.isNone && h'.inst.isSome then [.create] else []

/-- Run a program on a composed host; returns the final state and the event operations performed
    (sec-annex-d-elements-ext). An exception thrown by an operation ends the run. -/
def xrunT (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool) :
    XHost V → List (XOp V) → Except V (XHost V × List EvOp)
  | xs, [] => pure (xs, [])
  | xs, op :: ops => do
    let xs' ← xstep C O tpl css xs op
    let (xf, es) ← xrunT C O tpl css xs' ops
    pure (xf, evOps xs xs'.h op ++ es)

/-- The props part of a run: the host machine alone (sec-annex-d-elements-hosts). -/
def hrun (C : Comp V) (O : Oracle V) : Host V → List (XOp V) → Except V (Host V)
  | h, [] => pure h
  | h, op :: ops => do
    let h' ← hstep C O h op
    hrun C O h' ops

/-- The pairs (type, listener) that the component event registrations follow after the additions
    and removals of a program: sec-host-removeeventlistener step 3 removes by type and listener,
    whatever `capture` is (sec-host-event-listeners; `active` of `Full/Events.lean`). The DOM
    listeners, with their flags, are `xactiveDom`. -/
def xactive : List (String × Nat) → List (XOp V) → List (String × Nat)
  | a, [] => a
  | a, .add t l _ :: ops => xactive (if a.contains (t, l) then a else a ++ [(t, l)]) ops
  | a, .remove t l _ :: ops => xactive (a.erase (t, l)) ops
  | a, _ :: ops => xactive a ops

/-- The DOM event listeners of the element after the additions and removals of a program, with
    their `capture` flag, as DOM keeps them ([DOM add an event listener](https://dom.spec.whatwg.org/#add-an-event-listener)
    step 5: nothing is added when a listener with the same type, callback and capture is there;
    [DOM remove an event listener](https://dom.spec.whatwg.org/#remove-an-event-listener): only
    the listener with the same type, callback and capture is removed), as sec-host-addeventlistener
    step 3 and sec-host-removeeventlistener step 1 call them. -/
def xactiveDom : List (String × Nat × Bool) → List (XOp V) → List (String × Nat × Bool)
  | d, [] => d
  | d, .add t l c :: ops => xactiveDom (addDom d t l c) ops
  | d, .remove t l c :: ops => xactiveDom (d.erase (t, l, c)) ops
  | d, _ :: ops => xactiveDom d ops

/-- Every removal of a program names the `capture` flag with which the listener was added, when it
    is added (sec-annex-d-elements-ext): then DOM and the component event registrations, which
    sec-host-removeeventlistener step 3 removes whatever the flag, remove the same listener. -/
def xCaptureMatched : List (String × Nat × Bool) → List (XOp V) → Prop
  | _, [] => True
  | d, .add t l c :: ops => xCaptureMatched (addDom d t l c) ops
  | d, .remove t l c :: ops => (∀ c', (t, l, c') ∈ d → c' = c) ∧ xCaptureMatched (d.erase (t, l, c)) ops
  | d, _ :: ops => xCaptureMatched d ops

/-- A program never adds a listener for a type for which it is already added (with either
    `capture` flag): the number of registrations for such a listener is implementation-defined
    (sec-addcomponenteventlistener, Annex E). -/
def xNoDup : List (String × Nat) → List (XOp V) → Prop
  | _, [] => True
  | a, .add t l _ :: ops => a.contains (t, l) = false ∧ xNoDup (a ++ [(t, l)]) ops
  | a, .remove t l _ :: ops => xNoDup (a.erase (t, l)) ops
  | a, _ :: ops => xNoDup a ops

/-- The name that HTML gives a child node as a slottable
    ([DOM find slottables](https://dom.spec.whatwg.org/#find-slottables),
    [DOM slottable name](https://dom.spec.whatwg.org/#slotable-name)): elements and text nodes
    are slottables and comments are not; an element's name is its `slot` attribute, and the
    empty String without one; a text node's name is the empty String. -/
def htmlSlot : HChild → Option String
  | .el (some s) => some s
  | .el none => some ""
  | .text => some ""
  | .comment => none

/-- The `name` of the native `slot` element that a `slot` element of the template creates in a
    shadow root (sec-instantiatehostedslot step 2.a: the default slot, `"default"` in the model,
    has no `name` attribute, so its DOM slot name is the empty String; a named slot keeps its
    name). -/
def nativeName (n : String) : String := (nameAttr n).getD ""

/-- The child nodes of the element assigned to the native `slot` element of the template slot `n`
    ([HTML](https://html.spec.whatwg.org/multipage/scripting.html#the-slot-element),
    [DOM find slottables](https://dom.spec.whatwg.org/#find-slottables), ce.slot.native: "the
    children of the host are assigned to it by the HTML slot assignment algorithm"), computed
    from the current child nodes: the slottables whose name is the native slot's name. An element
    with `slot="default"` is therefore assigned to no native slot of a Svelte template: the
    default one has no `name`, and a template slot cannot be named `default`
    (`slot_element_invalid_name_default`, Annex C). -/
def assigned (kids : List HChild) (n : String) : List HChild :=
  kids.filter fun c => htmlSlot c == some (nativeName n)

/-- What the native `slot` element of a `slot` element of the template shows in a shadow root
    (ce.slot.native, ce.slot.fallback): the assigned nodes, or its fallback content when none is
    assigned. -/
def shows (kids : List HChild) (s : SlotEl) : Sum (List HChild) (List String) :=
  if assigned kids s.name = [] then .inr s.fallback else .inl (assigned kids s.name)

/-- The nodes that the `slot` elements of the template render in the current instance
    (sec-instantiatehostedslot), from the slots record of its creation: they depend on whether
    [[ShadowRoot]] is set, not on its mode (step 2). -/
def xrender (tpl : List SlotEl) (xs : XHost V) : List SlotOut :=
  tpl.flatMap (instantiateSlot xs.shadow.isSome (xs.slots.getD []))

end SvelteElements.CE.Ext
