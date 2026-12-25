/-
  Annex D.12 (SvelteElements), package "19-custom-elements-06": the environment in which a hosted
  instance is created and destroyed (sec-host-connected steps 5 to 14, sec-host-disconnected,
  sec-createslotsnippet, sec-mount).

  The host is the one of `Pkg19CustomElements03.lean` (attributes, [[Data]], the props of the
  instance, the queue of microtasks). This file adds what surrounds the instance:

  * the child nodes of the element and of its shadow root, in which the nodes of the instance are one
    entry (`DNode`), so that the insertion point and the removal are visible;
  * the options of the call of `mount` (`MountOpts`, sec-host-connected steps 10 to 12): the target,
    the props with the reserved entries, the `context` option and the `intro` option;
  * the component contexts, instance scripts, effects and teardowns of the instance: the machine of
    `SvelteRender/Rows1016Machine.lean` (`Upd.mountM`, `flushM`, `unmountM`), for any tree of
    components;
  * its transitions: the machine of `SvelteRender/MotionUnits.lean` (`MotionU.mount`, `flush`);
  * the slots of its template, the `children` value and what `{@render children()}` renders;
  * an instance script or template that throws (`evalBody`), as a parameter that can depend on the
    attempt and on the props, and the exceptions reported as uncaught.

  A program is a list of operations; `micro` is a single pending microtask, so every interleaving of
  the operations with the creation, the destruction and the flush is a program. The theorems are in
  `Pkg19CustomElements06Inv.lean`, `Pkg19CustomElements06Reqs.lean`,
  `Pkg19CustomElements06Props.lean` and `Pkg19CustomElements06Life.lean` (transitions, on the lemmas of
  `...Grow.lean`, `...Motion.lean`, `...Intro.lean` and `...New.lean`) and `...Later.lean` (`children` over
  programs); the invariant is in `...Inv.lean`; the style sheets
  (ce.compile.css-injected) are in `Pkg19CustomElements06Css.lean`.
-/
import SvelteElements.Pkg19CustomElements04Create
import SvelteRender.Rows1016Context
import SvelteRender.MotionUnits

namespace SvelteElements.Pkg19CustomElements06

open Lean.Grind
open SvelteElements SvelteElements.CE SvelteElements.CE.Full
open SvelteElements.Pkg19CustomElements03
open SvelteRender (MotionU.UCtx MotionU.UState MotionU.Val)
open SvelteRender.Comp (CMap Tmpl Ev)
open SvelteRender.Upd (MS mountM setM flushM unmountM)

/-! ## Values -/

/-- A value of a prop of the host: a value of the program, or the function that CreateSlotSnippet
    returns (sec-createslotsnippet). -/
inductive HV (V : Type) where
  | js (v : V)
  | slot (name : String)
deriving DecidableEq, Repr

variable {V : Type}

/-- The value of the program in a result (sec-annex-d-elements-hosts). -/
def liftE {A : Type} : Except V A → Except (HV V) A
  | .ok a => .ok a
  | .error e => .error (.js e)

/-- The operations of the host on these values (sec-converthostvalue): those of the program's
    values, and those of a function for a slot snippet. A function is not SafeEquals to itself. -/
def liftO (O : Oracle V) : Oracle (HV V) where
  undefined := .js O.undefined
  null := .js O.null
  bool b := .js (O.bool b)
  str s := .js (O.str s)
  asBool | .js v => O.asBool v | .slot _ => none
  isUndefined | .js v => O.isUndefined v | .slot _ => false
  isNullish | .js v => O.isNullish v | .slot _ => false
  toNumber s := .js (O.toNumber s)
  toString | .js v => liftE (O.toString v) | .slot _ => .ok "function"
  jsonParse s := match O.jsonParse s with | .ok v => .ok (.js v) | .error e => .error (.js e)
  jsonStringify | .js v => liftE (O.jsonStringify v) | .slot _ => .ok none
  sameValue | .js a, .js b => O.sameValue a b | .slot a, .slot b => a == b | _, _ => false
  safeEq | .js a, .js b => O.safeEq a b | _, _ => false

/-- An entry of the props record of step 11 of connectedCallback (sec-host-connected): a prop, or a
    value of a reserved entry (the slots, the host, the component events). -/
inductive Entry (V : Type) where
  | val (v : HV V)
  | slots (r : List (String × SlotVal))
  | host (el : Nat)
  | events
deriving Repr

/-- The names of the reserved entries (ce.lifecycle.reserved). -/
def reserved : List String := ["$$slots", "$$host", "$$events"]

/-! ## Components -/

/-- A node at the top of the template of the component, as far as the content of the host is
    concerned: text, the value of a prop, a `slot` element (sec-instantiatehostedslot) or
    `{@render children?.()}` (ce.slot.children). -/
inductive Item where
  | text (s : String)
  | prop (n : String)
  | slot (s : SlotEl)
  | children
deriving Repr

/-- Where an exception is thrown while the instance is created (ce.lifecycle.creation-error): at the
    start of the instance script, or at the end of the template, when the scripts have run. -/
inductive Where where
  | script
  | template
deriving DecidableEq, Repr

/-- A custom element component with its class (sec-createcustomelementclass):

  * `P`: its props (`Pkg19CustomElements03.lean`); `shadow`: whether its class attaches a shadow root;
  * `body`: its template; `showV`: the text of a value; `truthy`: ToBoolean; `snip`: the text that a
    snippet set by the program as `children` renders;
  * `life`: its instance script with the component instances and branch slots of its template, and
    `keys0` the initial keys of these (`SvelteRender/Rows1016Machine.lean`);
  * `motion`, `env0`: its elements with transitions, and the initial values of their variables
    (`SvelteRender/MotionUnits.lean`);
  * `fails`: the exception that the instance script or the template throws, if any, for the number
    of the attempt and the stored prop values. -/
structure Hosted (K W F V : Type) where
  P : PComp (HV V)
  shadow : Bool
  body : List Item
  showV : Option (HV V) → String
  truthy : V → Bool
  snip : V → List String
  life : Tmpl K W
  keys0 : Nat → Option Nat
  motion : MotionU.UCtx F
  env0 : List (Nat × MotionU.Val)
  fails : Nat → List (String × HV V) → Option (Where × HV V)

/-- The `slot` elements of the template (sec-custom-element-compilation-static). -/
def slotEls (b : List Item) : List SlotEl :=
  b.filterMap fun | .slot s => some s | _ => none

/-! ## Hosts -/

/-- A child node of the element or of its shadow root: a node of the program (a child of the light
    DOM), or the nodes of the instance of generation `g`. -/
inductive DNode where
  | light (c : HChild)
  | inst (g : Nat)
deriving DecidableEq, Repr

/-- The target of a mount (sec-host-connected step 10). -/
inductive Target where
  | element
  | shadowRoot
deriving DecidableEq, Repr

/-- The options of the call of `mount` (sec-host-connected steps 10 to 12, sec-mount): the prop
    values, the reserved entries, the `context` option and the `intro` option. -/
structure MountOpts (K W V : Type) where
  target : Target
  data : List (String × HV V)
  res : List (String × Entry V)
  context : Option (CMap K W)
  intro : Bool

/-- What a host has besides its props while it has an instance: the target, the reserved entries of
    the props record, the effects and contexts, the transitions, and the variables of the latter
    written since the last flush. -/
structure Live (K W F V : Type) where
  target : Target
  res : List (String × Entry V)
  ms : MS K W
  mo : MotionU.UState F
  pend : List (Nat × MotionU.Val)

/-- A host in its environment (sec-custom-elements-conventions):

  * `el`: the element; `p`: its props (`PHost`);
  * `kids`: the child nodes of the element; `root`: those of its shadow root, if it has one;
  * `outer`: the component contexts of the component whose template contains the element, from the
    innermost outwards (none outside a component);
  * `live`: the rest of the instance; `tries`: the number of failed creations; `errs`: the exceptions
    reported as uncaught; `hist`: the events of the scripts, effects and teardowns of the earlier
    instances. -/
structure EHost (K W F V : Type) where
  el : Nat
  p : PHost (HV V)
  kids : List DNode
  root : Option (List DNode)
  outer : List (Option (CMap K W))
  live : Option (Live K W F V)
  tries : Nat
  errs : List (HV V)
  hist : List (Ev K W)

variable {K W F : Type}

/-- A new element (sec-createcustomelementclass step 1), in the template of a component with the
    contexts `outer`. -/
def EHost.new (el : Nat) (shadow : Bool) (outer : List (Option (CMap K W))) : EHost K W F V :=
  { el, p := PHost.new, kids := [], root := if shadow then some [] else none, outer, live := none,
    tries := 0, errs := [], hist := [] }

/-- Every event so far: scripts, context reads, effects, teardowns, removals. -/
def EHost.events (x : EHost K W F V) : List (Ev K W) :=
  x.hist ++ (x.live.map (·.ms.log)).getD []

/-- The child nodes of the light DOM among nodes. -/
def lights (ns : List DNode) : List HChild := ns.filterMap fun | .light c => some c | .inst _ => none

/-! ## The props record of the instance (ce.lifecycle.reserved) -/

/-- The props record of the instance (sec-host-connected step 11): the props, then the reserved
    entries, which replace a prop of the same name. -/
def recordOf (props : List (String × HV V)) (res : List (String × Entry V)) :
    List (String × Entry V) :=
  res.foldl (fun r e => setAttr e.1 e.2 r) (props.map fun p => (p.1, .val p.2))

/-- A property of an object that hides the names `names` of the record `r`: undefined for a hidden
    name (`$props()` rest elements, `$$props`, `$$restProps`). -/
def seeGet (names : List String) (r : List (String × Entry V)) (n : String) : Option (Entry V) :=
  if names.contains n then none else getAttr n r

/-- The keys of an object that hides the names `names` of the record `r`. -/
def seeKeys (names : List String) (r : List (String × Entry V)) : List String :=
  (r.map (·.1)).filter fun n => !names.contains n

/-- The names that the object of a rest element of `$props()`, next to the declared props `named`,
    hides (ce.lifecycle.reserved); an identifier has no declared props next to it. -/
def restHides (named : List String) : List String := named ++ reserved

/-- The names that `$$props` hides (legacy.props.dollar-props, ce.lifecycle.reserved). -/
def dollarHides : List String := "children" :: reserved

/-- The names that `$$restProps` hides, for the declared props `named`. -/
def dollarRestHides (named : List String) : List String := named ++ dollarHides

/-- The props record of the current instance (sec-host-connected step 11). -/
def EHost.record (x : EHost K W F V) : List (String × Entry V) :=
  match x.live, x.p.h.inst with
  | some l, some i => recordOf i.props l.res
  | _, _ => []

/-- `$host()` in the instance (host.value): the host entry of its props record. -/
def EHost.hostValue (x : EHost K W F V) : Option Nat :=
  match getAttr "$$host" x.record with
  | some (.host e) => some e
  | _ => none

/-- The slots record of the instance (sec-host-connected steps 6 and 7). -/
def EHost.slots (x : EHost K W F V) : List (String × SlotVal) :=
  match getAttr "$$slots" x.record with
  | some (.slots r) => r
  | _ => []

/-! ## Rendering -/

/-- What `{@render children?.()}` renders for a value (sec-createslotsnippet): a slot snippet
    inserts an empty `slot` element, without `name` for the default slot. -/
def renderVal (snip : V → List String) : HV V → List SlotOut
  | .slot n => [.slot (nameAttr n) []]
  | .js v => (snip v).map .text

/-- The nodes of a node of the template (sec-instantiatehostedslot, ce.slot.children), given whether
    there is a shadow root, the slots record and the values that the instance shows. -/
def itemOut (C : Hosted K W F V) (shadow : Bool) (slots : List (String × SlotVal))
    (shown : List (String × HV V)) : Item → List SlotOut
  | .text s => [.text s]
  | .prop n => [.text (C.showV (getAttr n shown))]
  | .slot s => instantiateSlot shadow slots s
  | .children => ((getAttr "children" shown).map (renderVal C.snip)).getD []

/-- The nodes of the instance: of its template with the values as of its creation or of the last
    flush. -/
def EHost.rendered (C : Hosted K W F V) (x : EHost K W F V) : List SlotOut :=
  match x.p.h.inst with
  | some i => C.body.flatMap (itemOut C x.root.isSome x.slots i.shown)
  | none => []

/-- A child node, seen from outside. -/
inductive Shown where
  | light (c : HChild)
  | own (o : SlotOut)
deriving DecidableEq, Repr

/-- The child nodes for a list of entries. -/
def expand (out : List SlotOut) (ns : List DNode) : List Shown :=
  ns.flatMap fun | .light c => [.light c] | .inst _ => out.map .own

/-- The child nodes of the element. -/
def EHost.childNodes (C : Hosted K W F V) (x : EHost K W F V) : List Shown :=
  expand (x.rendered C) x.kids

/-- The child nodes of the shadow root, if the element has one. -/
def EHost.rootNodes (C : Hosted K W F V) (x : EHost K W F V) : Option (List Shown) :=
  x.root.map (expand (x.rendered C))

/-! ## The creation -/

/-- A stored `children` value as step 7.a sees it (sec-host-connected). -/
def childrenOf (truthy : V → Bool) : HV V → ChildrenVal
  | .slot _ => .slotSnippet
  | .js v => .user (truthy v)

/-- Steps 5 to 7 of connectedCallback (sec-host-connected): the slots record, and [[Data]] with the
    slot snippet stored under `children` when step 7.a stores it. Every child node of the element
    counts. -/
def slotsStep (C : Hosted K W F V) (x : EHost K W F V) :
    List (String × SlotVal) × List (String × HV V) :=
  let r := slotsRecord (slotNames (slotEls C.body)) (existing (lights x.kids))
    ((getAttr "children" x.p.h.data).map (childrenOf C.truthy))
  (r.1, if r.2 = some .slotSnippet then setAttr "children" (.slot "default") x.p.h.data
    else x.p.h.data)

/-- [[Data]] changed. -/
def withData (x : PHost (HV V)) (d : List (String × HV V)) : PHost (HV V) :=
  { x with h := { x.h with data := d } }

/-- Steps 8 and 9 of connectedCallback (sec-host-connected): the attributes and the properties set
    before the upgrade are stored. -/
def dataStep (C : Hosted K W F V) (O : Oracle V) (y : PHost (HV V)) :
    Except (HV V) (Host (HV V)) := do
  let ds ← initialDataL C.P (liftO O) y.h.attrs y.h.data
  pure (adopt (liftO O) C.P.defs { y.h with data := ds })

/-- Steps 10 and 11 of connectedCallback, and the options of step 12 (sec-host-connected): the shadow
    root is the target if there is one, no `context`, no intro transitions. -/
def hostedOpts (x : EHost K W F V) (slots : List (String × SlotVal)) (data : List (String × HV V)) :
    MountOpts K W V :=
  { target := if x.root.isSome then .shadowRoot else .element
    data
    res := [("$$slots", .slots slots), ("$$host", .host x.el), ("$$events", .events)]
    context := none
    intro := false }

section create
variable [DecidableEq K] [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

/-- The evaluation of the instance script and the template by `mount` (sec-mount step 2), called while
    the component contexts `caller` are current: the contexts, scripts and effects, and the
    transitions; or the exception, with the events before it. A prop with `$bindable()` and a
    fallback throws for a stored undefined (`initRecord`). -/
def evalBody (C : Hosted K W F V) (O : Oracle V) (caller : List (Option (CMap K W)))
    (o : MountOpts K W V) (tries : Nat) :
    Except (List (Ev K W) × HV V) (MS K W × MotionU.UState F) :=
  let ms := mountM C.keys0 caller o.context C.life
  match initRecord C.P (liftO O) (boundAt C.P o.data) o.data with
  | .error e => .error ([], e)
  | .ok _ =>
    match C.fails tries o.data with
    | some (.script, e) => .error ([], e)
    | some (.template, e) => .error (ms.log, e)
    | none => .ok (ms, SvelteRender.MotionU.mount C.motion C.env0 o.intro)

/-- The nodes of the instance `g` are appended to the child nodes of the target (sec-mount step
    2.a). -/
def insertAt (t : Target) (g : Nat) (x : EHost K W F V) : EHost K W F V :=
  match t with
  | .element => { x with kids := x.kids ++ [.inst g] }
  | .shadowRoot => { x with root := x.root.map (· ++ [.inst g]) }

/-- The nodes of the instance `g` are removed from the target (sec-destroyeffect step 1). -/
def removeFrom (t : Target) (g : Nat) (x : EHost K W F V) : EHost K W F V :=
  match t with
  | .element => { x with kids := x.kids.filter (· != .inst g) }
  | .shadowRoot => { x with root := x.root.map (·.filter (· != .inst g)) }

/-- The microtask queued by connectedCallback (sec-host-connected steps 4 to 15). It runs with no
    current component context: a microtask runs when no code of a component does
    (sec-currentcomponentcontext). When the evaluation throws, the exception is reported and the host
    has no instance (step 13); the values stored by steps 7 to 9 stay. -/
def createE (C : Hosted K W F V) (O : Oracle V) (x : EHost K W F V) :
    Except (HV V) (EHost K W F V) :=
  if x.p.h.connected && x.p.h.inst.isNone then do
    let s := slotsStep C x
    let y := withData x.p s.2
    let h ← dataStep C O y
    let o := hostedOpts x s.1 h.data
    match evalBody C O [] o x.tries with
    | .error (evs, e) =>
      pure { x with p := { y with h }, tries := x.tries + 1, errs := x.errs ++ [e],
                    hist := x.hist ++ evs }
    | .ok (ms, mo) => do
      let p ← createP C.P (liftO O) y
      pure (insertAt o.target x.p.h.nextGen
        { x with p, live := some { target := o.target, res := o.res, ms, mo, pend := [] } })
  else pure x

/-! ## Flushes and destruction -/

/-- The effects and transitions of a flush (sec-flush): the branches whose keys changed, the user
    effects, and the blocks of the variables written. -/
def flushLive (C : Hosted K W F V) (x : EHost K W F V) : EHost K W F V :=
  match x.live with
  | none => x
  | some l => { x with live := some { l with
      ms := flushM l.ms, mo := SvelteRender.MotionU.flush C.motion l.mo l.pend, pend := [] } }

/-- The microtask queued by disconnectedCallback (sec-host-disconnected step 2): the instance is
    unmounted (sec-unmount): its nodes are removed and its teardowns and `onDestroy` callbacks
    run. -/
def destroyE (x : EHost K W F V) : EHost K W F V :=
  match x.p.h.connected, x.live, x.p.h.inst with
  | false, some l, some i =>
    removeFrom l.target i.gen { x with p := { x.p with h := destroy x.p.h }, live := none,
                                       hist := x.hist ++ (unmountM l.ms).log }
  | _, _, _ => x

/-! ## Programs -/

/-- An operation of a program (sec-annex-d-elements-hosts): a change of an attribute, a property
    write, an assignment of the component to a prop, a read of a property, the callbacks of a
    connection and a disconnection, `flushSync()`, the first pending microtask, an added or removed
    child node of the element, and an assignment of the component to the state that selects a branch
    (`key`) or that its elements with transitions read (`write`). -/
inductive EOp (V : Type) where
  | attr (name : String) (s : Option String)
  | setProp (name : String) (v : HV V)
  | assign (name : String) (v : HV V)
  | read (name : String)
  | connect
  | disconnect
  | flushSync
  | micro
  | append (c : HChild)
  | removeChild (k : Nat)
  | key (i : Nat) (v : Option Nat)
  | write (w : Nat) (v : MotionU.Val)

/-- Whether an operation flushes the instance (sec-flush): `flushSync()`, the microtask flush, and a
    write through the accessor of a declared prop (ce.compile.accessor-sync). -/
def flushes (C : Hosted K W F V) (x : EHost K W F V) : EOp V → Bool
  | .flushSync => true
  | .micro => x.p.h.queue.head? == some .flush
  | .setProp n _ => (defOf C.P.defs n).isSome && C.P.isDeclared n && x.p.h.inst.isSome
  | _ => false

/-- Remove the `k`-th child node of the light DOM. -/
def eraseLight : Nat → List DNode → List DNode
  | _, [] => []
  | 0, .light _ :: ns => ns
  | k + 1, .light c :: ns => .light c :: eraseLight k ns
  | k, .inst g :: ns => .inst g :: eraseLight k ns

/-- A write of a source of the instance: the microtask flush is scheduled (batch.microtask). -/
def touch (x : EHost K W F V) (f : Live K W F V → Live K W F V) : EHost K W F V :=
  match x.live with
  | none => x
  | some l => { x with live := some (f l), p := { x.p with h := schedule x.p.h } }

/-- An operation on the props, then the flush of the effects if it is one that flushes. -/
def andFlush (C : Hosted K W F V) (b : Bool) (x : EHost K W F V) : EHost K W F V :=
  if b then flushLive C x else x

/-- Run an operation (sec-annex-d-elements-hosts). -/
def stepE (C : Hosted K W F V) (O : Oracle V) (x : EHost K W F V) (op : EOp V) :
    Except (HV V) (EHost K W F V) :=
  match op with
  | .attr n s => do
    let p ← changeAttr C.P (liftO O) x.p n s
    pure { x with p }
  | .setProp n v => do
    let p ← setPropP C.P (liftO O) x.p n v
    pure (andFlush C (flushes C x (.setProp n v)) { x with p })
  | .assign n v => pure { x with p := assignP C.P (liftO O) x.p n v }
  | .read n => pure { x with p := readPropP C.P (liftO O) x.p n }
  | .connect => pure { x with p := connectP x.p }
  | .disconnect => pure { x with p := disconnectP x.p }
  | .flushSync => do
    let p ← flushSyncP C.P (liftO O) x.p
    pure (flushLive C { x with p })
  | .micro =>
    match x.p.h.queue with
    | [] => pure x
    | t :: ts =>
      let x := { x with p := { x.p with h := { x.p.h with queue := ts } } }
      match t with
      | .create => createE C O x
      | .destroy => pure (destroyE x)
      | .flush => do
        let p ← flushP C.P (liftO O) x.p
        pure (flushLive C { x with p })
  | .append c => pure { x with kids := x.kids ++ [.light c] }
  | .removeChild k => pure { x with kids := eraseLight k x.kids }
  | .key i v => pure (touch x fun l => { l with ms := setM i v l.ms })
  | .write w v => pure (touch x fun l => { l with pend := l.pend ++ [(w, v)] })

/-- Run a program; an exception thrown to the program ends it (sec-annex-d-elements-hosts). -/
def runE (C : Hosted K W F V) (O : Oracle V) :
    EHost K W F V → List (EOp V) → Except (HV V) (EHost K W F V)
  | x, [] => pure x
  | x, op :: ops => do
    let y ← stepE C O x op
    runE C O y ops

/-- The states that programs reach from a new element `el` of the class, in the template of a
    component with the contexts `outer`. -/
def Reached (C : Hosted K W F V) (O : Oracle V) (el : Nat) (outer : List (Option (CMap K W)))
    (x : EHost K W F V) : Prop :=
  ∃ ops, runE C O (EHost.new el C.shadow outer) ops = .ok x

end create

end SvelteElements.Pkg19CustomElements06
