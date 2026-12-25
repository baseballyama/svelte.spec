/-
  Annex D.6 (SvelteRender), work package 12-events-01: a document with delegation roots, and the
  dispatch of an event in it (chapter 12, sec-event-delegation).

  `SvelteRender/BindEventsDispatch.lean` dispatches an event along a list of nodes that every listener
  sees completely, from empty slots, with the delegation listeners as inputs. Here:

  * `Doc` is a document: nodes with a parent or, for a ShadowRoot, a host; their listeners, delegated
    handlers and `disabled` property; the registered event types; the mount targets of the live
    delegation roots. `step` performs one operation: the creation, move and removal of nodes, user
    listeners, AddManagedListener, SetDelegatedHandler, CreateDelegationRoot and its cleanup. The
    delegation listeners are the result of these operations.
  * `eventPath` is the event path of the DOM for a composed or not composed event, `composedPath` is
    `event.composedPath()` for a listener of one of its nodes, by the algorithm of the DOM standard
    (closed shadow trees hidden), and `tgtAt` is `event.target` there (retargeting).
  * `dispatch` is the dispatch of the DOM with DispatchDelegated (`ddel`) on these paths. The slot
    [[DelegationHandledAt]] holds a node, step 7.e is performed only when that node is on the path,
    and a dispatch starts from the slots that a previous dispatch of the same Event object left.

  The kinds of listeners and the calls are those of `BindEvents` (`Lis`, `Call`). JavaScript is not
  formalized: a handler is a value of an arbitrary type `V`, and what it does to the dispatch is the
  parameter `fx : V → Eff`. See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.BindEventsDispatch

namespace SvelteRender.Pkg12Events01

open SvelteRender.BindEvents (Lis Call CallKind)

variable {V : Type}

/-! ## The document -/

/-- A node (sec-event-delegation): its parent; for a ShadowRoot, its host (`host`) and whether its
    mode is closed; its listeners in the order in which they were added; its delegated handlers
    (SetDelegatedHandler, sec-setdelegatedhandler), at most one per type; and whether it has a truthy
    `disabled` property (event.delegate.disabled). -/
structure Nd (V : Type) where
  parent : Option Nat := none
  host : Option Nat := none
  closed : Bool := false
  listeners : List (Lis V) := []
  dels : List (String × V) := []
  disabled : Bool := false

/-- A document (sec-createdelegationroot). The nodes are numbered from 0 to `size - 1`; 0 is the
    global document and 1 the global object (the Window). `registered` are the event types registered
    with SetDelegatedHandler, `roots` the targets of the live delegation roots, one entry per mounted
    component. -/
structure Doc (V : Type) where
  size : Nat
  nd : Nat → Nd V
  registered : List String
  roots : List Nat

/-- The document before any operation: the global document and the Window (sec-createdelegationroot,
    step 1). -/
def Doc.init : Doc V := ⟨2, fun _ => {}, [], []⟩

/-- The global document or the global object (step 7.b of sec-dispatchdelegated). -/
def isGlobal (x : Nat) : Bool := x == 0 || x == 1

/-- Whether a listener is the delegation listener of the type (sec-createdelegationroot step 2.a.i). -/
def isRoot (t : String) : Lis V → Bool
  | .root u => u == t
  | _ => false

/-- Whether a listener is a delegation listener. -/
def isRootAny : Lis V → Bool
  | .root _ => true
  | _ => false

/-- Step 2.a.i of CreateDelegationRoot (sec-createdelegationroot): a delegation listener for the
    type, unless the node already has one. -/
def addRoot (ls : List (Lis V)) (t : String) : List (Lis V) :=
  if ls.any (isRoot t) then ls else ls ++ [.root t]

/-- Changes one node. -/
def Doc.upd (d : Doc V) (x : Nat) (f : Nd V → Nd V) : Doc V :=
  { d with nd := fun y => if y = x then f (d.nd x) else d.nd y }

/-- The nodes that listen for delegated events: the targets of the live delegation roots, and the
    global document as long as there is one (sec-createdelegationroot, steps 2.a and 3). -/
def listening (roots : List Nat) (n : Nat) : Bool := roots.contains n || (n == 0 && !roots.isEmpty)

/-- Adds the delegation listeners of the types `ts` to every node of `roots` and to the global
    document (sec-createdelegationroot step 2, sec-setdelegatedhandler step 2). -/
def Doc.listen (d : Doc V) (ts : List String) : Doc V :=
  { d with nd := fun y => if listening d.roots y then
      { d.nd y with listeners := ts.foldl addRoot (d.nd y).listeners } else d.nd y }

/-- Registers an event type: step 2 of SetDelegatedHandler (sec-setdelegatedhandler,
    event.delegate.late-registration). Every live delegation root listens for it. -/
def Doc.register (d : Doc V) (t : String) : Doc V :=
  if d.registered.contains t then d else
  ({ d with registered := d.registered ++ [t] } : Doc V).listen [t]

/-- The node after `x` on an event path of a composed event: the host of a ShadowRoot, the parent of
    another node (the get-the-parent algorithms of the DOM; the Window follows the document,
    `pathFrom`). -/
def Doc.up (d : Doc V) (x : Nat) : Option Nat := match (d.nd x).host with
  | some h => some h
  | none => (d.nd x).parent

/-- The nodes from `x` outwards through parents and hosts: the host-including inclusive ancestors of
    `x`. `fuel` bounds their number; `size` suffices (`chain_eq`). -/
def Doc.chain (d : Doc V) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, x => x :: match d.up x with
    | some p => d.chain fuel p
    | none => []

/-- One operation on the document. User code: `create` an element, `attachShadow`, `insert` (append,
    or move) an element, `remove` it, `disable` it, and `native` (`addEventListener`). The runtime:
    `managed` (AddManagedListener, sec-addmanagedlistener), `register` (a type registered when a
    component module is evaluated), `delegate` (SetDelegatedHandler, sec-setdelegatedhandler),
    `mount` (CreateDelegationRoot of `mount` and `hydrate`, sec-createdelegationroot) and `unmount`
    (step 3 of it). An operation that the DOM or the type of the arguments excludes does nothing. -/
inductive Op (V : Type) where
  | create
  | attachShadow (h : Nat) (closed : Bool)
  | insert (x p : Nat)
  | remove (x : Nat)
  | disable (x : Nat) (b : Bool)
  | native (x : Nat) (t : String) (capture : Bool) (h : V)
  | managed (x : Nat) (t : String) (capture : Bool) (h : V)
  | register (t : String)
  | delegate (x : Nat) (t : String) (h : Option V)
  | mount (r : Nat)
  | unmount (r : Nat)

/-- Whether an operation is possible. `insert`: an element is inserted into a node other than the
    Window that is not one of its host-including inclusive descendants
    ([DOM, ensure pre-insert validity](https://dom.spec.whatwg.org/#concept-node-ensure-pre-insertion-validity)). -/
def Op.ok (d : Doc V) : Op V → Bool
  | .create | .register _ => true
  | .attachShadow h _ => 2 ≤ h && h < d.size && (d.nd h).host.isNone
  | .insert x p => 2 ≤ x && x < d.size && (d.nd x).host.isNone && p != 1 && p < d.size &&
      !(d.chain d.size p).contains x
  | .remove x | .disable x _ | .delegate x _ _ => 2 ≤ x && x < d.size && (d.nd x).host.isNone
  | .native x _ _ _ | .managed x _ _ _ => x < d.size
  | .mount r => r != 1 && r < d.size
  | .unmount r => d.roots.contains r

/-- The delegated handlers of a node after SetDelegatedHandler (sec-setdelegatedhandler step 1). -/
def setDel (dels : List (String × V)) (t : String) (h : Option V) : List (String × V) :=
  (match h with | some h => [(t, h)] | none => []) ++ dels.filter (fun p => p.1 != t)

/-- The effect of a possible operation (sec-setdelegatedhandler, sec-createdelegationroot,
    sec-addmanagedlistener). `unmount` removes the delegation listeners of the nodes that no other
    live delegation root needs. -/
def Op.run (d : Doc V) : Op V → Doc V
  | .create => { d with size := d.size + 1, nd := fun y => if y = d.size then {} else d.nd y }
  | .attachShadow h c => { d with size := d.size + 1, nd := fun y =>
      if y = d.size then { host := some h, closed := c } else d.nd y }
  | .insert x p => d.upd x fun n => { n with parent := some p }
  | .remove x => d.upd x fun n => { n with parent := none }
  | .disable x b => d.upd x fun n => { n with disabled := b }
  | .native x t c h => d.upd x fun n => { n with listeners := n.listeners ++ [.native t c h] }
  | .managed x t c h => d.upd x fun n => { n with listeners := n.listeners ++ [.managed t c h] }
  | .register t => d.register t
  | .delegate x t h => (d.upd x fun n => { n with dels := setDel n.dels t h }).register t
  | .mount r => ({ d with roots := r :: d.roots } : Doc V).listen d.registered
  | .unmount r => { d with
      roots := d.roots.erase r
      nd := fun y => if listening (d.roots.erase r) y then d.nd y else
        { d.nd y with listeners := (d.nd y).listeners.filter (fun l => !isRootAny l) } }

/-- One operation (see `Op`). -/
def step (d : Doc V) (o : Op V) : Doc V := if o.ok d then o.run d else d

/-- A sequence of operations. -/
def steps (d : Doc V) (os : List (Op V)) : Doc V := os.foldl step d

/-- The documents that operations can produce. -/
def Reach (d : Doc V) : Prop := ∃ os, d = steps Doc.init os

/-! ## The event path -/

/-- An entry of the event path of the DOM ([event path](https://dom.spec.whatwg.org/#event-path)):
    the node (invocation target), root-of-closed-tree, slot-in-closed-tree, and whether its
    shadow-adjusted target is not null (`event.target` changes to this node). -/
structure PEntry where
  node : Nat
  closedRoot : Bool := false
  closedSlot : Bool := false
  isTarget : Bool := false

/-- The event path from the node `x` ([DOM, dispatch](https://dom.spec.whatwg.org/#concept-event-dispatch),
    step 6.9). `adj` tells whether `x` is a (retargeted) target: the target of the event, or the host
    of a shadow root on the path. An event that is not composed does not leave the tree of its target
    (the first ShadowRoot reached is the root of the target). The Window follows the document. No
    slottable is assigned in the model, so slot-in-closed-tree is false. -/
def pathFrom (d : Doc V) (composed : Bool) : Nat → Nat → Bool → List PEntry
  | 0, _, _ => []
  | fuel + 1, x, adj =>
    { node := x, closedRoot := (d.nd x).host.isSome && (d.nd x).closed, isTarget := adj } ::
    match (d.nd x).host with
    | some h => if composed then pathFrom d composed fuel h true else []
    | none => match (d.nd x).parent with
      | some p => pathFrom d composed fuel p false
      | none => if x = 0 then [{ node := 1 }] else []

/-- The event path of an event dispatched on `t`. -/
def eventPath (d : Doc V) (composed : Bool) (t : Nat) : List PEntry :=
  pathFrom d composed d.size t true

/-- The entries before the current one, from the nearest to the target, in
    [`composedPath()`](https://dom.spec.whatwg.org/#dom-event-composedpath) (step 11): an entry is
    prepended when its hidden-subtree level is at most the maximum. `cur` and `max` are the levels
    relative to the level of the current entry, on which alone the comparisons depend. -/
def visIn (cur max : Int) : List PEntry → List Nat
  | [] => []
  | e :: es =>
    let cur1 := if e.closedRoot then cur + 1 else cur
    let cur2 := if e.closedSlot then cur1 - 1 else cur1
    let max2 := if e.closedSlot && cur2 < max then cur2 else max
    visIn cur2 max2 es ++ (if cur1 ≤ max then [e.node] else [])

/-- The entries after the current one in `composedPath()` (step 14 of the algorithm of the DOM). -/
def visOut (cur max : Int) : List PEntry → List Nat
  | [] => []
  | e :: es =>
    let cur1 := if e.closedSlot then cur + 1 else cur
    let cur2 := if e.closedRoot then cur1 - 1 else cur1
    let max2 := if e.closedRoot && cur2 < max then cur2 else max
    (if cur1 ≤ max then [e.node] else []) ++ visOut cur2 max2 es

/-- `event.composedPath()` for a listener of the entry `j` of the path (sec-dispatchdelegated
    step 4). -/
def composedPath (path : List PEntry) (j : Nat) : List Nat :=
  visIn 0 0 (path.take j).reverse ++ ((path[j]?.map (·.node)).toList ++ visOut 0 0 (path.drop (j + 1)))

/-- `event.target` for a listener of the entry `j` of the path: the shadow-adjusted target of the
    last entry up to `j` that has one (DOM, invoke, step 1). -/
def tgtAt (path : List PEntry) : Nat → Option Nat
  | 0 => path[0]?.map (·.node)
  | j + 1 => match path[j + 1]? with
    | some e => if e.isTarget then some e.node else tgtAt path j
    | none => tgtAt path j

/-! ## The dispatch -/

/-- What a handler does to the dispatch when it is called: it sets the stop propagation flag
    (`stop`), it calls `stopImmediatePropagation()` (`imm`), it throws (`throws`). -/
structure Eff where
  stop : Bool := false
  imm : Bool := false
  throws : Bool := false
  deriving DecidableEq, Repr

/-- The state of a dispatch: the calls made, the stop propagation flag, the stop immediate
    propagation flag, whether a delegated handler has thrown in the running DispatchDelegated, and
    the slots [[DelegationHandledAt]] and [[DelegationStoppedAt]] of the event, which hold nodes
    (sec-event-delegation). -/
structure St (V : Type) where
  log : List (Call V)
  stop : Bool
  imm : Bool
  threw : Bool
  handledAt : Option Nat
  stoppedAt : Option Nat

/-- One dispatch: the nodes, the event path, the event type and the effects of the handlers. -/
structure Env (V : Type) where
  nd : Nat → Nd V
  path : List PEntry
  type : String
  fx : V → Eff

/-- The delegated handler of a node for the type of the event (sec-setdelegatedhandler). -/
def Env.deleg (E : Env V) (x : Nat) : Option V := (E.nd x).dels.lookup E.type

/-- Calls a handler. -/
def call (E : Env V) (st : St V) (c : Call V) : St V :=
  { st with
    log := st.log ++ [c]
    stop := st.stop || (E.fx c.h).stop || (E.fx c.h).imm
    imm := st.imm || (E.fx c.h).imm
    threw := st.threw || (E.fx c.h).throws }

/-- Step 13.b of DispatchDelegated (sec-dispatchdelegated) at the node `x`, for the boundary `b`,
    where `event.target` is `tgt` (event.delegate.disabled). -/
def dstep (E : Env V) (tgt : Option Nat) (b x : Nat) (st : St V) : St V :=
  match E.deleg x with
  | some h => if some x == tgt || !(E.nd x).disabled then call E st ⟨h, x, b, .delegated, false⟩ else st
  | none => st

/-- The loop of step 13 of DispatchDelegated (sec-dispatchdelegated) along the rest of the path. A
    handler that throws does not end it (event.delegate.errors). -/
def walk (E : Env V) (tgt : Option Nat) (b : Nat) : List Nat → St V → St V
  | [], st => st
  | x :: xs, st => if x = b then st else
    if (dstep E tgt b x st).stop then dstep E tgt b x st else walk E tgt b xs (dstep E tgt b x st)

/-- Steps 8 to 14 of DispatchDelegated (sec-dispatchdelegated) from the index `s` of the path `cp`,
    for the boundary `b`; `was` is wasStopped. -/
def dgo (E : Env V) (tgt : Option Nat) (cp : List Nat) (b : Nat) (was : Bool) (st : St V) (s : Nat) :
    St V :=
  if cp[s]? = some b then st else
  let st1 := walk E tgt b (cp.drop s) st
  { st1 with stoppedAt := if !was && st1.stop then some b else st1.stoppedAt, handledAt := some b }

/-- The start index of step 7.e of DispatchDelegated (sec-dispatchdelegated): the index of
    [[DelegationHandledAt]] when that node is on the path, not after the boundary, and 0 otherwise. -/
def startIndex (cp : List Nat) (b a : Nat) : Nat :=
  if cp.contains a && cp.idxOf a ≤ cp.idxOf b then cp.idxOf a else 0

/-- DispatchDelegated(boundary, event) (sec-dispatchdelegated) for the boundary at the entry `j` of
    the path, the node whose listener runs. Steps 1-3; step 4 (`composedPath`); step 7; `dgo`. -/
def ddel (E : Env V) (j b : Nat) (st : St V) : St V :=
  if st.stop && st.stoppedAt == some b then st else
  let st0 : St V := if st.stop then st else { st with stoppedAt := none }
  let cp := composedPath E.path j
  match st.handledAt with
  | none => dgo E (tgtAt E.path j) cp b st.stop st0 0
  | some a =>
    if cp.contains a && isGlobal b then { st0 with handledAt := some b }
    else if !cp.contains b then st0
    else dgo E (tgtAt E.path j) cp b st.stop st0 (startIndex cp b a)

/-- Invokes one listener of the node `b` at the entry `j` in the phase `cap`: a native listener calls
    its handler; a managed listener (sec-addmanagedlistener step 1) that is not a capture listener
    performs DispatchDelegated, and calls its handler unless that threw or a delegated handler
    stopped propagation at `b`; a delegation listener performs DispatchDelegated. -/
def invoke (E : Env V) (j b : Nat) (cap : Bool) (st : St V) : Lis V → St V
  | .native t c h => if t = E.type ∧ c = cap then call E st ⟨h, b, b, .native, c⟩ else st
  | .managed t c h =>
    if t = E.type ∧ c = cap then
      if c then call E st ⟨h, b, b, .managed, c⟩ else
      let st1 := ddel E j b { st with threw := false }
      if st1.threw || st1.stoppedAt == some b then st1 else call E st1 ⟨h, b, b, .managed, c⟩
    else st
  | .root t => if t = E.type ∧ cap = false then ddel E j b st else st

/-- Invokes a listener unless `stopImmediatePropagation()` was called (DOM, inner invoke). -/
def invokeI (E : Env V) (j b : Nat) (cap : Bool) (st : St V) (l : Lis V) : St V :=
  if st.imm then st else invoke E j b cap st l

/-- Invokes the listeners of the entry `j` of the path in the order in which they were added, unless
    the stop propagation flag is set (DOM, invoke). -/
def invokeNode (E : Env V) (cap : Bool) (st : St V) (j : Nat) : St V :=
  if st.stop then st else
  match E.path[j]? with
  | some e => (E.nd e.node).listeners.foldl (invokeI E j e.node cap) st
  | none => st

/-- The slots of an Event object between two dispatches: [[DelegationHandledAt]] and
    [[DelegationStoppedAt]] (sec-event-delegation), both empty for a new event. -/
structure Slots where
  handledAt : Option Nat := none
  stoppedAt : Option Nat := none

/-- The state at the start of a dispatch: the stop flags unset (the DOM unsets them at the end of
    each dispatch), the slots as the previous dispatch left them (event.delegate.redispatch). -/
def St.start (s : Slots) : St V := ⟨[], false, false, false, s.handledAt, s.stoppedAt⟩

/-- The entries of the path in the second phase: all for a bubbling event, and otherwise those whose
    shadow-adjusted target is not null (event.delegate.bubbles-only). -/
def bubbleEntries (path : List PEntry) (bubbles : Bool) : List Nat :=
  (List.range path.length).filter fun j => bubbles || (path[j]?.map (·.isTarget)).getD false

/-- One dispatch from the slots `s`: the capture phase inwards, then the target and bubble phases
    outwards (sec-event-delegation). -/
def dispatch (E : Env V) (bubbles : Bool) (s : Slots) : St V :=
  (bubbleEntries E.path bubbles).foldl (invokeNode E false)
    ((List.range E.path.length).reverse.foldl (invokeNode E true) (St.start s))

/-- The slots that a dispatch leaves in the Event object (event.delegate.redispatch). -/
def St.slots (st : St V) : Slots := ⟨st.handledAt, st.stoppedAt⟩

/-- The dispatch of an event of type `type` on the node `t` of the document. -/
def Doc.env (d : Doc V) (fx : V → Eff) (type : String) (composed : Bool) (t : Nat) : Env V :=
  ⟨d.nd, eventPath d composed t, type, fx⟩

/-- The delegated calls of a log. -/
def dcalls (log : List (Call V)) : List (Call V) := log.filter fun c => c.kind == .delegated

/-- The nodes of an event path. -/
def nodesOf (path : List PEntry) : List Nat := path.map (·.node)

end SvelteRender.Pkg12Events01
