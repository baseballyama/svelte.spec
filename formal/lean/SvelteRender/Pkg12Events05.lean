/-
  Annex D.6 (SvelteRender), work package 12-events-05: when the listeners of event attributes are added and
  removed (chapter 12, sec-attaching-event-attributes, sec-event-attributes-updates, sec-managed-listeners,
  sec-event-special-elements).

  * A component is a tree of elements, special elements, if blocks and components (`Tm`). Its elements have
    event attributes, bindings, and actions and attachments that dispatch events or add listeners.
  * `World` is a page: the document of `Pkg12Events01` with the listeners that its nodes have, the managed
    listeners that are requested but not added yet (`M.queue`, sec-addmanagedlistener), the state, and the
    mounted components as trees of live effects (`Live`), each with the listeners that its destruction
    removes.
  * `stepW` performs one operation of the program: `mount`, `hydrate` (with a mismatch or not), `unmount`,
    a write of a state variable, a microtask checkpoint, a Flush, a dispatch, `on` and its removal.
    `build` instantiates a template, `upd` updates the if blocks, `destroy` destroys effects, `runActs` runs
    the actions of new elements, `drain` adds the requested listeners.
  * An event is dispatched by `Pkg12Events01.dispatch`, on the document as it is then.

  Which event types are delayed is the parameter `dl : String → Bool` of the model: AddManagedListener lets
  the implementation choose, among the types `mayDelay` (event.managed.pointer-timing). All theorems hold for
  every choice. JavaScript is not formalized: a handler is a label with its effect on the dispatch.
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg12Events03Once
import SvelteRender.Pkg12Events03Names

namespace SvelteRender.Pkg12Events05

open SvelteRender.BindEvents (Lis Call CallKind)
open SvelteRender.Pkg12Events01 (Doc Nd Eff Slots Op)
open SvelteRender.Pkg12Events02 (eventAttributeTarget startsWithOn)
open SvelteRender.Pkg12Events03 (delegates)

/-! ## Handlers and templates -/

/-- Where a handler comes from. An element with its event attributes and an instance with the event
    attributes of its special elements are *units*, numbered in the order of their creation.
    `attr u k tear`: the managed listener of the event attribute `k` of the unit `u`; `tear` tells whether
    the destruction of the unit removes it (event.attach.teardown-media). `deleg u k`: the delegated handler
    of the event attribute `k` of the element `u`. `bind u s`: the listener of a binding of the element `u`
    to the state variable `s`. `user`: a handler that user code added with `on` of `svelte/events`. -/
inductive Src where
  | attr (u k : Nat) (tear : Bool)
  | deleg (u k : Nat)
  | bind (u s : Nat)
  | user
  deriving DecidableEq, Repr

/-- A handler: the number of its listener (each listener is a new function L, sec-addmanagedlistener step
    1), where it comes from, its label in the program, and what it does to a dispatch. -/
structure H where
  id : Nat
  src : Src
  lab : Nat
  eff : Eff
  deriving DecidableEq

/-- An event attribute: its name, and the label and the effect of its handler. -/
structure At where
  name : String
  lab : Nat
  eff : Eff := {}
  deriving DecidableEq

/-- The event type of an event attribute (sec-eventattributetarget). -/
def At.type (a : At) : String := (eventAttributeTarget a.name).type

/-- The phase of an event attribute (sec-eventattributetarget). -/
def At.cap (a : At) : Bool := (eventAttributeTarget a.name).capture

/-- A binding of an element (sec-bindings): the event types that it listens to and the state variable that
    it writes. -/
structure Bd where
  types : List String
  sig : Nat
  deriving DecidableEq

/-- What an action or attachment does with its element when it is set up: it dispatches an event on it
    (event.attach.before-actions), or adds a listener with `on` (sec-svelte-events). -/
inductive Act where
  | fire (t : String) (bubbles : Bool)
  | on (t : String) (cap : Bool) (lab : Nat)
  deriving DecidableEq

/-- A regular element: a number that the program uses to refer to it, whether it is a media element
    (`audio`, `video`), its event attributes, its bindings, its actions and attachments. -/
structure ElD where
  key : Nat := 0
  media : Bool := false
  attrs : List At := []
  binds : List Bd := []
  acts : List Act := []
  deriving DecidableEq

/-- The objects of `svelte:document`, `svelte:window` and `svelte:body`. -/
inductive Obj where
  | document | window | body
  deriving DecidableEq, Repr

/-- The node of an object: the global document, the Window (`Pkg12Events01.Doc`) and the body element,
    which is the first element of the page. -/
def Obj.node : Obj → Nat
  | .document => 0
  | .window => 1
  | .body => 2

/-- A template fragment: its first node and the rest. `comp err body`: a component with its template;
    its instance script throws or not. `ifb s a b`: an if block on the state variable `s`. `fail`: an
    expression whose evaluation throws. `mismatch`: a place where the server-rendered HTML differs
    (sec-hydration), which matters only to `hydrate`. A component element is written with the template of
    its component. -/
inductive Tm where
  | nil
  | el (d : ElD) (content rest : Tm)
  | special (o : Obj) (attrs : List At) (rest : Tm)
  | comp (err : Bool) (body rest : Tm)
  | ifb (s : Nat) (a b rest : Tm)
  | fail (rest : Tm)
  | mismatch (rest : Tm)

/-- The event attributes of the special elements of a component, in source order, each with the node of its
    object. A special element is at the top level of a component. -/
def Tm.specials : Tm → List (Nat × At)
  | .nil => []
  | .special o as r => as.map (fun a => (o.node, a)) ++ r.specials
  | .el _ _ r | .comp _ _ r | .ifb _ _ _ r | .fail r | .mismatch r => r.specials

/-- Every name is that of an event attribute (sec-iseventattribute), and no two are equal on one element
    (sec-attributes-early-errors). -/
def attrsOk (as : List At) : Bool :=
  as.all (fun a => startsWithOn a.name) && decide (as.map (·.name)).Nodup

/-- The compiler accepts the components of a fragment (`attrsOk`). -/
def Tm.ok : Tm → Bool
  | .nil => true
  | .el d c r => attrsOk d.attrs && c.ok && r.ok
  | .special _ as r => attrsOk as && r.ok
  | .comp _ b r => b.ok && r.ok
  | .ifb _ a b r => a.ok && b.ok && r.ok
  | .fail r | .mismatch r => r.ok

/-! ## Listeners -/

/-- The event types for which an implementation may delay the addition of a managed listener
    (sec-addmanagedlistener): `wheel`, and the types that start with `pointer` or `touch`. -/
def mayDelay (t : String) : Bool :=
  t == "wheel" || "pointer".toList.isPrefixOf t.toList || "touch".toList.isPrefixOf t.toList

/-- Whether the implementation `dl` delays the type. -/
def defers (dl : String → Bool) (t : String) : Bool := dl t && mayDelay t

/-- A requested listener that has not been added: its node, type, phase and handler; `removed` tells that
    it was removed before it was added (sec-addmanagedlistener step 3). -/
structure Pend where
  node : Nat
  type : String
  cap : Bool
  h : H
  removed : Bool := false

/-- A listener that code can remove: the function that AddManagedListener returns
    (sec-addmanagedlistener step 3). -/
structure Ref where
  node : Nat
  id : Nat
  deriving DecidableEq

/-- One dispatch, as observed. `by_`: the element (its unit, its node and its event attributes) whose action
    or attachment dispatched it, if any. `log` are the calls (`Pkg12Events01.dispatch`); `seen` are the
    handlers called, except those of bindings, each with the state at the call. -/
structure Fire where
  by_ : Option (Nat × Nat × List At)
  node : Nat
  type : String
  bubbles : Bool
  log : List (Call H)
  seen : List (Call H × (Nat → Bool))

/-- The page without its components: the document, the requested listeners, the next number of a listener
    or a unit, the state variables, the value of the bound property of each element, the element nodes
    created for each key of the program (the last one first), the listeners that user code added with `on`,
    and the dispatches so far. -/
structure M where
  doc : Doc H
  queue : List Pend := []
  next : Nat := 0
  sig : Nat → Bool := fun _ => false
  prop : Nat → Bool := fun _ => false
  made : List (Nat × Nat) := []
  handles : List Ref := []
  out : List Fire := []

/-- Performs an operation on the document. -/
def M.op (m : M) (o : Op H) : M := { m with doc := Pkg12Events01.step m.doc o }

/-- AddManagedListener (sec-addmanagedlistener) for a new function, whose handler has the number `m.next`.
    Step 2 is delayed for the types that the implementation defers. -/
def addManaged (dl : String → Bool) (x : Nat) (t : String) (c : Bool) (src : Src) (lab : Nat) (eff : Eff)
    (m : M) : M :=
  if defers dl t then { m with queue := m.queue ++ [⟨x, t, c, ⟨m.next, src, lab, eff⟩, false⟩], next := m.next + 1 }
  else { m.op (.managed x t c ⟨m.next, src, lab, eff⟩) with next := m.next + 1 }

/-- Whether a listener is the managed listener with the number `i`. -/
def hasId (i : Nat) : Lis H → Bool
  | .managed _ _ h => h.id == i
  | _ => false

/-- The function that AddManagedListener returns (sec-addmanagedlistener step 3): it removes the listener,
    and one that has not been added is never added. -/
def removeRef (m : M) (r : Ref) : M :=
  { m with
    doc := m.doc.upd r.node fun n => { n with listeners := n.listeners.filter fun l => !hasId r.id l }
    queue := m.queue.map fun p => if p.node = r.node ∧ p.h.id = r.id then { p with removed := true } else p }

/-- The delayed step 2 of AddManagedListener (sec-addmanagedlistener) for the requested listeners, in the
    order of the requests, except the removed ones. A microtask checkpoint and a Flush perform it
    (sec-flush step 4.a). -/
def drain (m : M) : M :=
  { m with
    doc := m.queue.foldl (fun d p => if p.removed then d else
      Pkg12Events01.step d (.managed p.node p.type p.cap p.h)) m.doc
    queue := [] }

/-! ## Events -/

/-- The state after a call, and the handlers called with the state that they see. A binding writes the
    value of the property of its element (sec-bindings); a handler of an event attribute reads the state. -/
def play (prop : Nat → Bool) : List (Call H) → (Nat → Bool) → (Nat → Bool) × List (Call H × (Nat → Bool))
  | [], σ => (σ, [])
  | c :: cs, σ => match c.h.src with
    | .bind _ s => play prop cs (fun i => if i = s then prop c.node else σ i)
    | _ => ((play prop cs σ).1, (c, σ) :: (play prop cs σ).2)

/-- The dispatch of a new, not composed event of the type `t` on the node `x`
    (`Pkg12Events01.dispatch`). -/
def M.log (m : M) (x : Nat) (t : String) (bubbles : Bool) : List (Call H) :=
  (Pkg12Events01.dispatch (m.doc.env H.eff t false x) bubbles {}).log

/-- Dispatches an event (`M.log`, `play`). -/
def fire (by_ : Option (Nat × Nat × List At)) (x : Nat) (t : String) (bubbles : Bool) (m : M) : M :=
  let r := play m.prop (m.log x t bubbles) m.sig
  { m with sig := r.1, out := m.out ++ [⟨by_, x, t, bubbles, m.log x t bubbles, r.2⟩] }

/-! ## Units -/

/-- The live effects of a fragment, with what they need to update and to destroy it.
    `el u x d ran tds body rest`: an element, its unit, its node, whether its actions have run, the
    listeners that its destruction removes, its content. `inst u hi sp tds body rest`: a component instance,
    the event attributes of its special elements; `hi` is the next number after its listeners were
    requested. `ifb s cur a b br rest`: an if block with its current branch. -/
inductive Live where
  | nil
  | el (u x : Nat) (d : ElD) (ran : Bool) (tds : List Ref) (body rest : Live)
  | inst (u hi : Nat) (sp : List (Nat × At)) (tds : List Ref) (body rest : Live)
  | ifb (s : Nat) (cur : Bool) (a b : Tm) (br rest : Live)

/-- Attaches the event attributes `as` of the unit `u`, the first of which has the index `k`
    (sec-attacheventattribute): `reg` tells whether they belong to a regular element, whose delegated types
    are handled by event delegation (step 3); the others get a managed listener (step 4). The result
    contains the listeners that were added. -/
def attach (dl : String → Bool) (reg tear : Bool) (u : Nat) : Nat → List (Nat × At) → M → M × List Ref
  | _, [], m => (m, [])
  | k, (y, a) :: as, m =>
    if reg && delegates a.name then
      attach dl reg tear u (k + 1) as
        { m.op (.delegate y a.type (some ⟨m.next, .deleg u k, a.lab, a.eff⟩)) with next := m.next + 1 }
    else
      let r := attach dl reg tear u (k + 1) as (addManaged dl y a.type a.cap (.attr u k tear) a.lab a.eff m)
      (r.1, ⟨y, m.next⟩ :: r.2)

/-- Adds the listeners of a binding of the element node `x` (sec-bindings). -/
def bindTypes (u x s : Nat) : List String → M → M
  | [], m => m
  | t :: ts, m => bindTypes u x s ts
      { m.op (.native x t false ⟨m.next, .bind u s, 0, {}⟩) with next := m.next + 1 }

/-- Adds the listeners of the bindings of an element. -/
def bindAll (u x : Nat) : List Bd → M → M
  | [], m => m
  | b :: bs, m => bindAll u x bs (bindTypes u x b.sig b.types m)

/-- How an instantiation ends: normally, with an exception, or, during hydration, at a mismatch. -/
inductive Status where
  | ok | threw | mismatch
  deriving DecidableEq, Repr

/-- The listeners that the destruction of a unit removes. -/
def tears (b : Bool) (l : List Ref) : List Ref := if b then l else []

/-- Creates an element below the node `p`, for the key `key` of the program
    (sec-instantiateregularelement steps 3 and 9). -/
def newEl (p key : Nat) (m : M) : M :=
  let m1 := (m.op .create).op (.insert m.doc.size p)
  { m1 with next := m.next + 1, made := (key, m.doc.size) :: m.made }

/-- Instantiates a fragment below the node `p` (sec-instantiatefragment, sec-instantiateregularelement,
    sec-instantiatecomponent); `hyd` tells whether it hydrates. The effects created are returned also when
    the instantiation ends early. The bindings of an element add their listeners before its event
    attributes do (event.attach.after-bindings). The special elements of a component add their listeners
    when the instance is initialized, before its template (event.special.parent-first). -/
def build (dl : String → Bool) (hyd : Bool) : Nat → Tm → M → M × Live × Status
  | _, .nil, m => (m, .nil, .ok)
  | _, .fail _, m => (m, .nil, .threw)
  | p, .mismatch r, m => if hyd then (m, .nil, .mismatch) else build dl hyd p r m
  | p, .special _ _ r, m => build dl hyd p r m
  | p, .el d c r, m =>
    let x := m.doc.size
    let u := m.next
    let at_ := attach dl true d.media u 0 (d.attrs.map fun a => (x, a)) (bindAll u x d.binds (newEl p d.key m))
    let q := build dl hyd x c at_.1
    if q.2.2 = .ok then
      let w := build dl hyd p r q.1
      (w.1, .el u x d false (tears d.media at_.2) q.2.1 w.2.1, w.2.2)
    else (q.1, .el u x d false (tears d.media at_.2) q.2.1 .nil, q.2.2)
  | p, .comp err b r, m =>
    let u := m.next
    if err then ({ m with next := m.next + 1 }, .nil, .threw) else
    let at_ := attach dl false true u 0 b.specials { m with next := m.next + 1 }
    let q := build dl hyd p b at_.1
    if q.2.2 = .ok then
      let w := build dl hyd p r q.1
      (w.1, .inst u at_.1.next b.specials at_.2 q.2.1 w.2.1, w.2.2)
    else (q.1, .inst u at_.1.next b.specials at_.2 q.2.1 .nil, q.2.2)
  | p, .ifb s a b r, m =>
    let q := if m.sig s then build dl hyd p a m else build dl hyd p b m
    if q.2.2 = .ok then
      let w := build dl hyd p r q.1
      (w.1, .ifb s (m.sig s) a b q.2.1 w.2.1, w.2.2)
    else (q.1, .ifb s (m.sig s) a b q.2.1 .nil, q.2.2)

/-- The listeners that the destruction of the effects of a fragment removes. -/
def Live.refs : Live → List Ref
  | .nil => []
  | .el _ _ _ _ tds b r => tds ++ (b.refs ++ r.refs)
  | .inst _ _ _ tds b r => tds ++ (b.refs ++ r.refs)
  | .ifb _ _ _ _ b r => b.refs ++ r.refs

/-- The element nodes at the top of a fragment. -/
def Live.tops : Live → List Nat
  | .nil => []
  | .el _ x _ _ _ _ r => x :: r.tops
  | .inst _ _ _ _ b r => b.tops ++ r.tops
  | .ifb _ _ _ _ b r => b.tops ++ r.tops

/-- DestroyEffect (sec-destroyeffect) for the effects of a fragment: their teardown functions remove their
    listeners (event.attach.teardown-media), and the nodes are removed. -/
def destroy (L : Live) (m : M) : M :=
  L.tops.foldl (fun m x => m.op (.remove x)) (L.refs.foldl removeRef m)

/-! ## Updates -/

/-- The update of the if blocks of a fragment whose condition changed (sec-if-block), below the node `p`:
    the old branch is destroyed and the new one is instantiated. The Boolean tells whether nothing threw. -/
def upd (dl : String → Bool) : Nat → Live → M → M × Live × Bool
  | _, .nil, m => (m, .nil, true)
  | p, .el u x d ran tds b r, m =>
    let q := upd dl x b m
    let w := upd dl p r q.1
    (w.1, .el u x d ran tds q.2.1 w.2.1, q.2.2 && w.2.2)
  | p, .inst u hi sp tds b r, m =>
    let q := upd dl p b m
    let w := upd dl p r q.1
    (w.1, .inst u hi sp tds q.2.1 w.2.1, q.2.2 && w.2.2)
  | p, .ifb s cur a b br r, m =>
    if m.sig s = cur then
      let q := upd dl p br m
      let w := upd dl p r q.1
      (w.1, .ifb s cur a b q.2.1 w.2.1, q.2.2 && w.2.2)
    else
      let q := build dl false p (if m.sig s then a else b) (destroy br m)
      let m1 := if q.2.2 = .ok then q.1 else destroy q.2.1 q.1
      let w := upd dl p r m1
      (w.1, .ifb s (m.sig s) a b (if q.2.2 = .ok then q.2.1 else .nil) w.2.1, q.2.2 == .ok && w.2.2)

/-- Whether an if block has to be updated. -/
def Live.dirty (σ : Nat → Bool) : Live → Bool
  | .nil => false
  | .el _ _ _ _ _ b r | .inst _ _ _ _ b r => b.dirty σ || r.dirty σ
  | .ifb s cur _ _ b r => σ s != cur || b.dirty σ || r.dirty σ

/-- The elements whose actions and attachments have not run, in the order in which they run
    (sec-element-directive-application-order): those inside an element before the element itself, the others
    in document order. -/
def Live.fresh : Live → List (Nat × Nat × ElD)
  | .nil => []
  | .el u x d ran _ b r => b.fresh ++ ((if ran then [] else [(u, x, d)]) ++ r.fresh)
  | .inst _ _ _ _ b r | .ifb _ _ _ _ b r => b.fresh ++ r.fresh

/-- Records that all actions and attachments have run. -/
def Live.ranAll : Live → Live
  | .nil => .nil
  | .el u x d _ tds b r => .el u x d true tds b.ranAll r.ranAll
  | .inst u hi sp tds b r => .inst u hi sp tds b.ranAll r.ranAll
  | .ifb s cur a b br r => .ifb s cur a b br.ranAll r.ranAll

/-- User code adds a listener with `on` (sec-svelte-events) and keeps the function that removes it. -/
def userOn (dl : String → Bool) (x : Nat) (t : String) (c : Bool) (lab : Nat) (m : M) : M :=
  { addManaged dl x t c .user lab {} m with handles := m.handles ++ [⟨x, m.next⟩] }

/-- One step of an action or attachment of the element `x` with the unit `u`. -/
def runAct (dl : String → Bool) (u x : Nat) (d : ElD) (m : M) : Act → M
  | .fire t bub => fire (some (u, x, d.attrs)) x t bub m
  | .on t c lab => userOn dl x t c lab m

/-- The actions and attachments of the elements `l` (sec-applyaction, sec-applyattachment). -/
def runActs (dl : String → Bool) (l : List (Nat × Nat × ElD)) (m : M) : M :=
  l.foldl (fun m e => e.2.2.acts.foldl (runAct dl e.1 e.2.1 e.2.2) m) m

/-- A mounted component: the node of its target and its effects (sec-mount). -/
structure Mt where
  root : Nat
  live : Live

/-- The page with its mounted components. `broken`: an if block threw while it was updated; what happens
    then is not modelled, and the later operations do nothing. `errors`: the number of calls of `mount` and
    `hydrate` that threw. `finished`: the last Flush completed within its fuel. -/
structure World where
  m : M
  mounts : List Mt := []
  broken : Bool := false
  errors : Nat := 0
  finished : Bool := true

/-- The update of the if blocks of all components. -/
def updAll (dl : String → Bool) : List Mt → M → M × List Mt × Bool
  | [], m => (m, [], true)
  | t :: ts, m =>
    let q := upd dl t.root t.live m
    let w := updAll dl ts q.1
    (w.1, ⟨t.root, q.2.1⟩ :: w.2.1, q.2.2 && w.2.2)

/-- One round of a Flush (sec-flush step 4, sec-processbatch): the delayed listeners are added; the if
    blocks are updated; the listeners requested by the update are added, before the actions and attachments
    of the new elements run (event.attach.before-actions). -/
def round (dl : String → Bool) (W : World) : World :=
  let q := updAll dl W.mounts (drain W.m)
  if q.2.2 then
    { W with m := runActs dl (q.2.1.flatMap (·.live.fresh)) (drain q.1),
             mounts := q.2.1.map fun t => ⟨t.root, t.live.ranAll⟩ }
  else { W with m := q.1, mounts := q.2.1, broken := true }

/-- Nothing is left to do for a Flush: no listener is delayed, no if block has to be updated, and no action
    has to run. -/
def World.quiet (W : World) : Bool :=
  W.m.queue.isEmpty && W.mounts.all fun t => !t.live.dirty W.m.sig && t.live.fresh.isEmpty

/-- Flush (sec-flush): rounds until nothing is left. An event that an action dispatches may write a state
    variable through a binding, so the number of rounds has no bound; `n` is the fuel. -/
def flush (dl : String → Bool) : Nat → World → World
  | 0, W => { W with finished := W.quiet }
  | n + 1, W => if W.broken then W else if W.quiet then { W with finished := true } else flush dl n (round dl W)

/-! ## The program -/

/-- The target of a dispatch or of `on`: an object, or the element created last for a key of the program,
    also when it was removed since (user code may keep a reference). -/
inductive Tg where
  | obj (o : Obj)
  | key (n : Nat)

/-- The node of a target. -/
def M.node (m : M) : Tg → Option Nat
  | .obj o => some o.node
  | .key n => m.made.lookup n

/-- One operation of a program: `host key`, an element that user code adds to the body, as a mount target;
    `mount` of a component into the element of a key or into the body, `hydrate`, `unmount` of the mounted
    component `i`; a write of a state variable; a microtask checkpoint,
    which adds the delayed listeners and performs a Flush (sec-microtask-flush); `flushSync`; a dispatch, before
    which the user may have changed the bound property of the element; `on`, and the function that it
    returned for the listener `i`. -/
inductive WOp where
  | host (key : Nat)
  | mount (c : Tm) (tg : Tg)
  | hydrate (c : Tm) (tg : Tg)
  | unmount (i : Nat)
  | set (s : Nat) (v : Bool)
  | microtask
  | flush
  | fire (tg : Tg) (t : String) (bubbles : Bool) (prop : Option Bool)
  | on (tg : Tg) (t : String) (cap : Bool) (lab : Nat)
  | off (i : Nat)

/-- The body and the elements that `host` creates are the possible mount targets. -/
structure Page where
  world : World
  hosts : List Nat

/-- The page before the program runs: the document with its body. -/
def Page.init : Page :=
  ⟨{ m := { doc := Pkg12Events01.steps Doc.init [.create, .insert 2 0] } }, [2]⟩

/-- `mount` and `hydrate` after the instantiation `q` (sec-mount steps 2.d to 2.f): when it ended normally,
    event delegation is set up on the target and the component is mounted; otherwise the effects created so
    far are destroyed (event.special.failed-mount-teardown). -/
def finishMount (r : Nat) (q : M × Live × Status) (W : World) : World :=
  if q.2.2 = .ok then { W with m := q.1.op (.mount r), mounts := W.mounts ++ [⟨r, q.2.1⟩] }
  else { W with m := destroy q.2.1 q.1, errors := W.errors + 1 }

/-- `mount` of a component into the node `r` (sec-mount). -/
def mountW (dl : String → Bool) (c : Tm) (r : Nat) (W : World) : World :=
  finishMount r (build dl false r (.comp false c .nil) W.m) W

/-- `hydrate` of a component in the node `r` (sec-hydrate): at a mismatch, the effects created so far are
    destroyed and the component is rendered on the client (sec-hydration). -/
def hydrateW (dl : String → Bool) (c : Tm) (r : Nat) (W : World) : World :=
  let q := build dl true r (.comp false c .nil) W.m
  if q.2.2 = .mismatch then mountW dl c r { W with m := destroy q.2.1 q.1 } else finishMount r q W

/-- `unmount` of the mounted component `i` (sec-unmount): its effects are destroyed and its delegation root
    is removed (sec-createdelegationroot step 3). -/
def unmountW (i : Nat) (W : World) : World := match W.mounts[i]? with
  | some t => { W with m := (destroy t.live W.m).op (.unmount t.root), mounts := W.mounts.eraseIdx i }
  | none => W

/-- Operations that do not change the hosts (see `WOp`). `n` is the fuel of a Flush. -/
def stepW (dl : String → Bool) (n : Nat) (hosts : List Nat) (W : World) : WOp → World
  | .host _ => W
  | .mount c tg => match W.m.node tg with
    | some r => if c.ok && hosts.contains r then mountW dl c r W else W
    | none => W
  | .hydrate c tg => match W.m.node tg with
    | some r => if c.ok && hosts.contains r then hydrateW dl c r W else W
    | none => W
  | .unmount i => unmountW i W
  | .set s v => { W with m := { W.m with sig := fun i => if i = s then v else W.m.sig i } }
  | .microtask => flush dl n { W with m := drain W.m }
  | .flush => flush dl n W
  | .fire tg t bub v => match W.m.node tg with
    | some x => { W with m := fire none x t bub { W.m with
        prop := fun i => if i = x then v.getD (W.m.prop i) else W.m.prop i } }
    | none => W
  | .on tg t c lab => match W.m.node tg with
    | some x => { W with m := userOn dl x t c lab W.m }
    | none => W
  | .off i => match W.m.handles[i]? with
    | some r => { W with m := removeRef W.m r }
    | none => W

/-- One operation. -/
def Page.step (dl : String → Bool) (n : Nat) (P : Page) (o : WOp) : Page :=
  if P.world.broken then P else match o with
  | .host key => { world := { P.world with m := newEl 2 key P.world.m }, hosts := P.world.m.doc.size :: P.hosts }
  | o => { P with world := stepW dl n P.hosts P.world o }

/-- A sequence of operations. -/
def Page.steps (dl : String → Bool) (n : Nat) (P : Page) (os : List WOp) : Page := os.foldl (Page.step dl n) P

/-- The pages that operations produce. -/
def Reach (dl : String → Bool) (n : Nat) (P : Page) : Prop := ∃ os, P = Page.init.steps dl n os

end SvelteRender.Pkg12Events05
