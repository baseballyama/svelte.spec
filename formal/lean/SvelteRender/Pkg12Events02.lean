/-
  Annex D.6 (SvelteRender), work package 12-events-02: what a handler receives, and the options of the
  listener that runs it (chapter 12).

  `SvelteRender/Pkg12Events01.lean` gives the calls of handler functions of one dispatch in a document.
  Here the document is a page: its listeners and delegated handlers are the result of the operations of
  the runtime, each with the abstract operation of the specification that performs it:

  * `attach` is AttachEventAttribute for an element without spread attributes and for
    `svelte:window`, `svelte:document` and `svelte:body` (sec-attacheventattribute), with
    EventAttributeTarget, IsDelegatedEventType, IsPassiveEventType and CreateHandlerFunction;
  * `applySpread` is ApplySpreadEventHandler (sec-applyspreadeventhandler);
  * `PLis` is a listener of the host with the `passive` member of its options: AddManagedListener
    (sec-addmanagedlistener), CreateDelegationRoot (sec-createdelegationroot), `addEventListener`.

  `xdispatch` is `dispatch` with the calls of functions of user code: the this value and the arguments
  are passed along from the host to the listener, to DispatchDelegated, to the handler function and to
  the function of user code (`callFn`). It also records the listener option under which each call runs,
  and whether `preventDefault()` cancels the event ([DOM, in passive listener
  flag](https://dom.spec.whatwg.org/#in-passive-listener-flag)). `xdispatch_base`
  (`Pkg12Events02Calls.lean`) proves that its calls of handler functions are those of `dispatch`.

  JavaScript is not formalized: a function is a value of an arbitrary type `U`, its effects on the
  dispatch are parameters, and the value of a handler expression at the dispatch is the parameter `read`.
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg12Events01Stop

namespace SvelteRender.Pkg12Events02

open SvelteRender.BindEvents (Lis Call CallKind)
open SvelteRender.Pkg12Events01

variable {U : Type}

/-! ## Values -/

/-- The JavaScript values that the runtime passes to a handler: a node (or the Window), the Event object
    of the dispatch, undefined (event.handler.this-and-arguments). -/
inductive JV where
  | node (n : Nat)
  | event
  | undef
  deriving DecidableEq, Repr

/-- The value of a handler expression (sec-createhandlerfunction step 5): undefined or null, a function
    of user code, or a value that is neither (event.handler.nullish, event.handler.not-callable). -/
inductive Val (U : Type) where
  | nullish
  | other
  | fn (u : U)

/-- Whether a value is undefined or null. -/
def Val.isNullish : Val U → Bool
  | .nullish => true
  | _ => false

/-- Where a handler function comes from: the event attribute `name` of the element `x` (without spread
    attributes), an event attribute of `svelte:window`, `svelte:document` or `svelte:body` on the node
    `x`, the key of the merged object of the element `x` (sec-event-spread), or user code that calls
    `on` or `addEventListener`. -/
inductive Src where
  | attr (x : Nat) (name : String)
  | special (x : Nat) (name : String)
  | spread (x : Nat) (key : String)
  | user
  deriving DecidableEq, Repr

/-- The function that the runtime calls: a value itself; the function F of CreateHandlerFunction
    (sec-createhandlerfunction step 5), which evaluates the handler expression `e` at each call; or the
    function of ApplySpreadEventHandler (sec-applyspreadeventhandler step 5), which reads the current
    value of the key in the merged object of `x`. -/
inductive HFn (U : Type) where
  | value (v : Val U)
  | reread (e : Nat)
  | current (x : Nat) (key : String)

/-- A handler function and its origin. -/
structure H (U : Type) where
  src : Src
  fn : HFn U

/-- A handler expression of an event attribute: a function expression or an arrow function, or another
    expression, by its number (sec-createhandlerfunction). -/
inductive HExpr (U : Type) where
  | func (u : U)
  | expr (e : Nat)

/-- CreateHandlerFunction (sec-createhandlerfunction): step 2 returns the function; steps 4 and 5 return
    F. The memo of step 3 is implementation-defined and gives the same value. -/
def createHandlerFunction : HExpr U → HFn U
  | .func u => .value (.fn u)
  | .expr e => .reread e

/-! ## Names and types of events -/

/-- The Record that EventAttributeTarget returns (sec-eventattributetarget). -/
structure Target where
  type : String
  capture : Bool
  deriving DecidableEq, Repr

/-- EventAttributeTarget(name) (sec-eventattributetarget, event.attr.type, event.attr.capture,
    event.attr.pointer-capture). -/
def eventAttributeTarget (name : String) : Target :=
  let type := name.toList.drop 2
  if "capture".toList.isSuffixOf type && type != "gotpointercapture".toList &&
      type != "lostpointercapture".toList then
    ⟨String.ofList (type.take (type.length - 7)), true⟩
  else ⟨String.ofList type, false⟩

/-- Whether a name starts with the two code points `on` (sec-iseventattribute step 1). -/
def startsWithOn (name : String) : Bool := "on".toList.isPrefixOf name.toList

/-- The delegated event types (sec-isdelegatedeventtype). -/
def delegatedEventTypes : List String :=
  ["beforeinput", "click", "change", "dblclick", "contextmenu", "focusin", "focusout", "input",
   "keydown", "keyup", "mousedown", "mousemove", "mouseout", "mouseover", "mouseup", "pointerdown",
   "pointermove", "pointerout", "pointerover", "pointerup", "touchend", "touchmove", "touchstart"]

/-- IsDelegatedEventType (sec-isdelegatedeventtype). -/
def isDelegatedEventType (t : String) : Bool := delegatedEventTypes.contains t

/-- IsPassiveEventType (sec-ispassiveeventtype). -/
def isPassiveEventType (t : String) : Bool := t == "touchstart" || t == "touchmove"

/-! ## The page -/

/-- A listener of a node with the `passive` member of its options, if present
    (sec-addmanagedlistener step 2, sec-createdelegationroot step 2.a.i). -/
structure PLis (U : Type) where
  lis : Lis (H U)
  passive : Option Bool

/-- A page: the document of `Pkg12Events01`, the listeners of each node with their options, and the
    merged objects of the elements with spread attributes (sec-applyspreadattributes), one value per key;
    a key that is absent has the value undefined. `Sync` relates `ls` to the listeners of `doc`. -/
structure Page (U : Type) where
  doc : Doc (H U)
  ls : Nat → List (PLis U)
  merged : Nat → String → Val U

/-- The page before any operation. -/
def Page.init : Page U := ⟨Doc.init, fun _ => [], fun _ _ => .nullish⟩

/-- Changes the listeners of one node. -/
def updLs (ls : Nat → List (PLis U)) (x : Nat) (f : List (PLis U) → List (PLis U)) :
    Nat → List (PLis U) := fun y => if y = x then f (ls x) else ls y

/-- Step 2.a.i of CreateDelegationRoot (sec-createdelegationroot): a delegation listener with the
    options `{ passive: IsPassiveEventType(type) }`, unless the node has one (event.attach.passive). -/
def addRootP (ls : List (PLis U)) (t : String) : List (PLis U) :=
  if ls.any (fun l => isRoot t l.lis) then ls else ls ++ [⟨.root t, some (isPassiveEventType t)⟩]

/-- Adds the delegation listeners of the types `ts` to the listening nodes. -/
def listenLs (roots : List Nat) (ls : Nat → List (PLis U)) (ts : List String) : Nat → List (PLis U) :=
  fun y => if listening roots y then ts.foldl addRootP (ls y) else ls y

/-- Removes the delegation listeners of the nodes that no root of `roots` needs
    (sec-createdelegationroot step 3). -/
def unlistenLs (roots : List Nat) (ls : Nat → List (PLis U)) : Nat → List (PLis U) :=
  fun y => if listening roots y then ls y else (ls y).filter (fun l => !isRootAny l.lis)

/-- An operation that does not change listeners. -/
def Page.move (D : Page U) (o : Op (H U)) : Page U := { D with doc := step D.doc o }

/-- Registers an event type (sec-setdelegatedhandler step 2). -/
def Page.register (D : Page U) (t : String) : Page U :=
  { D with doc := D.doc.register t,
           ls := if D.doc.registered.contains t then D.ls else listenLs D.doc.roots D.ls [t] }

/-- SetDelegatedHandler (sec-setdelegatedhandler). -/
def Page.setDelegated (D : Page U) (x : Nat) (t : String) (h : Option (H U)) : Page U :=
  if (Op.delegate x t h).ok D.doc then
    { D with doc := (Op.delegate x t h).run D.doc, ls := (D.register t).ls }
  else D

/-- AddManagedListener (sec-addmanagedlistener step 2) for `managed`, and otherwise `addEventListener`,
    with the `capture` and `passive` options. The delay of the pointer, touch and wheel types is not
    modelled. -/
def Page.addListener (D : Page U) (managed : Bool) (x : Nat) (t : String) (c : Bool)
    (p : Option Bool) (h : H U) : Page U :=
  if x < D.doc.size then
    { D with
      doc := (if managed then Op.managed x t c h else Op.native x t c h).run D.doc
      ls := updLs D.ls x (· ++ [⟨if managed then .managed t c h else .native t c h, p⟩]) }
  else D

/-- Whether a listener was added for the key of the merged object of `x`
    (sec-applyspreadeventhandler step 3.b). -/
def isSpreadLis (x : Nat) (key : String) : Lis (H U) → Bool
  | .managed _ _ h => h.src == .spread x key
  | _ => false

/-- Removes the managed listener of a key (sec-applyspreadeventhandler step 3.b,
    sec-addmanagedlistener step 3). -/
def Page.removeSpread (D : Page U) (x : Nat) (key : String) : Page U :=
  if x < D.doc.size then
    { D with
      doc := D.doc.upd x fun n => { n with listeners := n.listeners.filter (fun l => !isSpreadLis x key l) }
      ls := updLs D.ls x (·.filter (fun l => !isSpreadLis x key l.lis)) }
  else D

/-- The [[Passive]] member of step 4.b of AttachEventAttribute (sec-attacheventattribute,
    event.attach.passive): true for `touchstart` and `touchmove`, absent for other types. -/
def passiveOption (t : String) : Option Bool := if isPassiveEventType t then some true else none

/-- AttachEventAttribute (sec-attacheventattribute): `regular` tells whether the attribute belongs to a
    regular element (without spread attributes), and not to `svelte:window`, `svelte:document` or
    `svelte:body`. -/
def Page.attach (D : Page U) (regular : Bool) (x : Nat) (name : String) (e : HExpr U) : Page U :=
  if !startsWithOn name then D else
  let target := eventAttributeTarget name
  let h : H U := ⟨if regular then .attr x name else .special x name, createHandlerFunction e⟩
  if regular && !target.capture && isDelegatedEventType target.type then
    D.setDelegated x target.type (some h)
  else D.addListener true x target.type target.capture (passiveOption target.type) h

/-- ApplySpreadEventHandler (sec-applyspreadeventhandler) for the key `key` of the merged object of `x`,
    whose value becomes `v`. The options of step 6 have no [[Passive]] member (event.spread.passive). -/
def Page.applySpread (D : Page U) (x : Nat) (key : String) (v : Val U) : Page U :=
  if !startsWithOn key then D else
  let previous := D.merged x key
  let D1 : Page U := { D with merged := fun y k => if y = x ∧ k = key then v else D.merged y k }
  let target := eventAttributeTarget key
  if !target.capture && isDelegatedEventType target.type then
    D1.setDelegated x target.type (if v.isNullish then none else some ⟨.spread x key, .value v⟩)
  else if !previous.isNullish then
    if !v.isNullish then D1 else D1.removeSpread x key
  else if v.isNullish then D1
  else D1.addListener true x target.type target.capture none ⟨.spread x key, .current x key⟩

/-- One operation on a page. The tree, by user code or by the runtime: `create`, `attachShadow`,
    `insert`, `remove`, `disable` (`Op`). The runtime: `register`, `mount`, `unmount`
    (sec-createdelegationroot), `attr` and `special` (AttachEventAttribute), `spread`
    (ApplySpreadEventHandler). User code: `on` of `svelte/events` (sec-svelte-events) and `listen`
    (`addEventListener`), with the `capture` and `passive` options. -/
inductive POp (U : Type) where
  | create
  | attachShadow (h : Nat) (closed : Bool)
  | insert (x p : Nat)
  | remove (x : Nat)
  | disable (x : Nat) (b : Bool)
  | register (t : String)
  | mount (r : Nat)
  | unmount (r : Nat)
  | attr (x : Nat) (name : String) (e : HExpr U)
  | special (x : Nat) (name : String) (e : HExpr U)
  | spread (x : Nat) (key : String) (v : Val U)
  | on (x : Nat) (t : String) (c : Bool) (p : Option Bool) (u : U)
  | listen (x : Nat) (t : String) (c : Bool) (p : Option Bool) (u : U)

/-- One operation (see `POp`). -/
def pstep (D : Page U) : POp U → Page U
  | .create => { D.move .create with ls := updLs D.ls D.doc.size fun _ => [] }
  | .attachShadow h c =>
    if (Op.attachShadow h c : Op (H U)).ok D.doc then
      { D.move (.attachShadow h c) with ls := updLs D.ls D.doc.size fun _ => [] }
    else D
  | .insert x p => D.move (.insert x p)
  | .remove x => D.move (.remove x)
  | .disable x b => D.move (.disable x b)
  | .register t => D.register t
  | .mount r =>
    if (Op.mount r : Op (H U)).ok D.doc then
      { D.move (.mount r) with ls := listenLs (r :: D.doc.roots) D.ls D.doc.registered }
    else D
  | .unmount r =>
    if (Op.unmount r : Op (H U)).ok D.doc then
      { D.move (.unmount r) with ls := unlistenLs (D.doc.roots.erase r) D.ls }
    else D
  | .attr x name e => D.attach true x name e
  | .special x name e => D.attach false x name e
  | .spread x key v => D.applySpread x key v
  | .on x t c p u => D.addListener true x t c p ⟨.user, .value (.fn u)⟩
  | .listen x t c p u => D.addListener false x t c p ⟨.user, .value (.fn u)⟩

/-- The pages that operations can produce. -/
def PReach (D : Page U) : Prop := ∃ os : List (POp U), D = os.foldl pstep Page.init

/-! ## Calls -/

/-- The outcome of calling a handler function: it returns without calling anything, it throws a
    TypeError, or it calls a function of user code with a this value and arguments. -/
inductive Out (U : Type) where
  | ret
  | typeError
  | called (u : U) (this : JV) (args : List JV)

/-- `Call(v, thisArg, args)` of ECMA-262. -/
def callVal (v : Val U) (this : JV) (args : List JV) : Out U := match v with
  | .fn u => .called u this args
  | _ => .typeError

/-- Calls a handler function with a this value and arguments: F of CreateHandlerFunction evaluates the
    expression, returns when the value is undefined or null, and otherwise calls the value with its own
    this value and arguments (sec-createhandlerfunction steps 5.a to 5.e); the function of
    ApplySpreadEventHandler step 5 calls the current value of the key with them. -/
def callFn (merged : Nat → String → Val U) (read : Nat → Val U) (f : HFn U) (this : JV)
    (args : List JV) : Out U := match f with
  | .value v => callVal v this args
  | .reread e => if (read e).isNullish then .ret else callVal (read e) this args
  | .current x key => callVal (merged x key) this args

/-- A call of a function of user code: where its handler comes from, the function, its this value and its
    arguments (event.handler.this-and-arguments); the kind of the call, the node whose listener runs it,
    the phase; and of that listener the `passive` option and whether it is a delegation listener
    (event.attach.passive). -/
structure UCall (U : Type) where
  src : Src
  fn : U
  this : JV
  args : List JV
  kind : CallKind
  at_ : Nat
  capture : Bool
  passive : Option Bool
  root : Bool

/-- The environment of one dispatch: that of `dispatch`, the listeners with their options, the merged
    objects, the values of the handler expressions, the default of the `passive` option of the host for a
    node and a type, whether the event is cancelable, and which functions call `preventDefault()`. -/
structure XEnv (U : Type) where
  E : Env (H U)
  ls : Nat → List (PLis U)
  merged : Nat → String → Val U
  read : Nat → Val U
  hostDefault : Nat → String → Bool
  cancelable : Bool
  prevents : U → Bool

/-- The state of a dispatch: that of `dispatch`, the calls of functions of user code, and
    `event.defaultPrevented`. -/
structure XSt (U : Type) where
  base : St (H U)
  calls : List (UCall U)
  canceled : Bool

/-- Whether a listener with the `passive` option `p` on the node `b` is passive
    ([DOM, add an event listener](https://dom.spec.whatwg.org/#add-an-event-listener) step 4). -/
def XEnv.isPassive (X : XEnv U) (p : Option Bool) (b : Nat) : Bool :=
  p.getD (X.hostDefault b X.E.type)

/-- Calls the handler function `c.h` with a this value and arguments, in a listener with the `passive`
    option `p`, which is a delegation listener if `r`. `preventDefault()` has no effect in a passive
    listener ([DOM, set the canceled flag](https://dom.spec.whatwg.org/#set-the-canceled-flag)). -/
def xcall (X : XEnv U) (p : Option Bool) (r : Bool) (this : JV) (args : List JV) (st : XSt U)
    (c : Call (H U)) : XSt U := match callFn X.merged X.read c.h.fn this args with
  | .called u this args =>
    { base := call X.E st.base c
      calls := st.calls ++ [⟨c.h.src, u, this, args, c.kind, c.at_, c.capture, p, r⟩]
      canceled := st.canceled || (X.cancelable && X.prevents u && !X.isPassive p c.at_) }
  | _ => { st with base := call X.E st.base c }

/-- Step 13.b of DispatchDelegated (sec-dispatchdelegated): `Call(handler, current, « event »)`
    (event.delegate.this). See `Pkg12Events01.dstep`. -/
def xdstep (X : XEnv U) (p : Option Bool) (r : Bool) (tgt : Option Nat) (b x : Nat) (st : XSt U) :
    XSt U := match X.E.deleg x with
  | some h => if some x == tgt || !(X.E.nd x).disabled then
      xcall X p r (.node x) [.event] st ⟨h, x, b, .delegated, false⟩ else st
  | none => st

/-- The loop of step 13 of DispatchDelegated (`Pkg12Events01.walk`). -/
def xwalk (X : XEnv U) (p : Option Bool) (r : Bool) (tgt : Option Nat) (b : Nat) :
    List Nat → XSt U → XSt U
  | [], st => st
  | x :: xs, st => if x = b then st else
    if (xdstep X p r tgt b x st).base.stop then xdstep X p r tgt b x st
    else xwalk X p r tgt b xs (xdstep X p r tgt b x st)

/-- Steps 8 to 14 of DispatchDelegated (`Pkg12Events01.dgo`). -/
def xdgo (X : XEnv U) (p : Option Bool) (r : Bool) (tgt : Option Nat) (cp : List Nat) (b : Nat)
    (was : Bool) (st : XSt U) (s : Nat) : XSt U :=
  if cp[s]? = some b then st else
  let st1 := xwalk X p r tgt b (cp.drop s) st
  { st1 with base := { st1.base with
      stoppedAt := if !was && st1.base.stop then some b else st1.base.stoppedAt, handledAt := some b } }

/-- DispatchDelegated(boundary, event) (sec-dispatchdelegated, `Pkg12Events01.ddel`), in a listener with
    the `passive` option `p`, which is a delegation listener if `r`. -/
def xddel (X : XEnv U) (p : Option Bool) (r : Bool) (j b : Nat) (st : XSt U) : XSt U :=
  if st.base.stop && st.base.stoppedAt == some b then st else
  let st0 : XSt U := if st.base.stop then st else { st with base := { st.base with stoppedAt := none } }
  let cp := composedPath X.E.path j
  match st.base.handledAt with
  | none => xdgo X p r (tgtAt X.E.path j) cp b st.base.stop st0 0
  | some a =>
    if cp.contains a && isGlobal b then { st0 with base := { st0.base with handledAt := some b } }
    else if !cp.contains b then st0
    else xdgo X p r (tgtAt X.E.path j) cp b st.base.stop st0 (startIndex cp b a)

/-- The callback of a listener, called by the host with `thisArg` and `args`: the function of user code
    given to `addEventListener`; the function L of AddManagedListener (sec-addmanagedlistener step 1),
    which performs DispatchDelegated unless it is a capture listener, and then
    `Call(handler, thisArg, « event »)`; or the delegation listener. -/
def callback (X : XEnv U) (j b : Nat) (l : PLis U) (thisArg : JV) (args : List JV) (st : XSt U) :
    XSt U := match l.lis with
  | .native _ c h => xcall X l.passive false thisArg args st ⟨h, b, b, .native, c⟩
  | .managed _ c h =>
    if c then xcall X l.passive false thisArg [.event] st ⟨h, b, b, .managed, c⟩ else
    let st1 := xddel X l.passive false j b { st with base := { st.base with threw := false } }
    if st1.base.threw || st1.base.stoppedAt == some b then st1
    else xcall X l.passive false thisArg [.event] st1 ⟨h, b, b, .managed, c⟩
  | .root _ => xddel X l.passive true j b st

/-- Whether a listener is for the type and the phase. -/
def matchesL (t : String) (cap : Bool) : Lis (H U) → Bool
  | .native u c _ | .managed u c _ => u == t && c == cap
  | .root u => u == t && !cap

/-- Invokes a listener of the node `b` ([DOM, inner
    invoke](https://dom.spec.whatwg.org/#concept-event-listener-inner-invoke)): unless
    `stopImmediatePropagation()` was called, the callback of a listener for the type and the phase is
    called with `event.currentTarget`, the node, as the this value and the event as its argument. -/
def xinvoke (X : XEnv U) (j b : Nat) (cap : Bool) (st : XSt U) (l : PLis U) : XSt U :=
  if st.base.imm then st else
  if matchesL X.E.type cap l.lis then callback X j b l (.node b) [.event] st else st

/-- Invokes the listeners of the entry `j` of the path (`Pkg12Events01.invokeNode`). -/
def xinvokeNode (X : XEnv U) (cap : Bool) (st : XSt U) (j : Nat) : XSt U :=
  if st.base.stop then st else
  match X.E.path[j]? with
  | some e => (X.ls e.node).foldl (xinvoke X j e.node cap) st
  | none => st

/-- One dispatch (`Pkg12Events01.dispatch`). -/
def xdispatch (X : XEnv U) (bubbles : Bool) (s : Slots) : XSt U :=
  (bubbleEntries X.E.path bubbles).foldl (xinvokeNode X false)
    ((List.range X.E.path.length).reverse.foldl (xinvokeNode X true) ⟨St.start s, [], false⟩)

/-! ## The dispatch on a page -/

/-- What an event and the functions of user code do: the values of the handler expressions at the
    dispatch, the effects of a function on the dispatch, which functions call `preventDefault()`. -/
structure Fns (U : Type) where
  read : Nat → Val U
  fx : U → Eff
  prevents : U → Bool

/-- The effect of a handler function: that of the function it calls; a TypeError is thrown. -/
def effOf (merged : Nat → String → Val U) (F : Fns U) (h : H U) : Eff :=
  match callFn merged F.read h.fn .undef [] with
  | .called u _ _ => F.fx u
  | .typeError => { throws := true }
  | .ret => {}

/-- The default passive value of the DOM
    ([default passive value](https://dom.spec.whatwg.org/#default-passive-value)): true for `touchstart`,
    `touchmove`, `wheel` and `mousewheel` on the Window, the document, its document element and its body
    (`top`). -/
def defaultPassive (top : List Nat) (b : Nat) (t : String) : Bool :=
  ["touchstart", "touchmove", "wheel", "mousewheel"].contains t && (isGlobal b || top.contains b)

/-- The environment of the dispatch of an event of type `ty` on the node `t` of a page; `top` are the
    document element and the body. -/
def Page.env (D : Page U) (F : Fns U) (top : List Nat) (ty : String) (composed cancelable : Bool)
    (t : Nat) : XEnv U :=
  { E := D.doc.env (effOf D.merged F) ty composed t
    ls := D.ls
    merged := D.merged
    read := F.read
    hostDefault := defaultPassive top
    cancelable
    prevents := F.prevents }

end SvelteRender.Pkg12Events02
