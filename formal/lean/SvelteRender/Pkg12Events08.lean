/-
  Annex D.6 (SvelteRender), work package 12-events-08: the managed listeners of media elements and special
  elements over the whole life of an element, with the listeners that a later update adds
  (event.attach.teardown-media, sec-event-attributes-updates, sec-applyspreadeventhandler).

  `SvelteRender/Pkg12Events05.lean` attaches event attributes only when an element is created. Here an
  element is also a `svelte:element`, or has spread attributes: its attributes are a merged object, a
  function of the state (`Attrs.merged`), and every update applies the new object to the old one, key by key
  (`applyKey` is ApplySpreadEventHandler, sec-applyspreadeventhandler). A key whose value changes from
  nullish to a function gets a managed listener then; one whose value becomes nullish, or that disappears,
  loses it.

  * A template (`Tm`) has elements, special elements and blocks. A block (`Tm.blk`) has a list of keys that
    is a function of the state, and the content of each key: a key that appears is instantiated, one that
    disappears is destroyed. `Tm.ifb`, `Tm.keyed`, `Tm.each`, `Tm.dynamic` and `Tm.comp` are if blocks, key
    blocks, keyed each blocks, `svelte:element` and components in this form.
  * `World` is the page: the document of `Pkg12Events01`, the requested listeners, the state, and the live
    effects of the mounted components (`Live`), each element with the merged object applied last and the
    listeners that it holds.
  * `stepW` performs an operation of the program: `mount`, `hydrate`, `unmount`, a write of a state variable,
    a microtask checkpoint, a Flush, a dispatch, `on` and its removal.

  JavaScript is not formalized: a handler (`Fn`) is a label with its effect on the dispatch and the state
  variables that it writes. The types that the implementation delays are the parameter `dl`
  (event.managed.pointer-timing). See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg12Events05

namespace SvelteRender.Pkg12Events08

open SvelteRender.BindEvents (Lis Call CallKind)
open SvelteRender.Pkg12Events01 (Doc Nd Eff Op)
open SvelteRender.Pkg12Events02 (eventAttributeTarget startsWithOn)
open SvelteRender.Pkg12Events03 (delegates)
open SvelteRender.Pkg12Events05 (Obj defers Status)

/-! ## Handlers -/

/-- A function that is the value of an event attribute: its label in the program, what it does to the
    dispatch, and the state variables that it writes. -/
structure Fn where
  lab : Nat
  eff : Eff := {}
  sets : List (Nat × Bool) := []
  deriving DecidableEq

/-- The values of event attributes by name, as a merged object has them (sec-applyspreadattributes): `none`
    is undefined or null. An earlier entry hides a later one with the same key. -/
abbrev Merged := List (String × Option Fn)

/-- The value of a key; a missing key is nullish. -/
def val (o : Merged) (k : String) : Option Fn := (o.lookup k).join

/-- Where a handler comes from. Each live element, and each live special element, is a *unit* with a number.
    `attr u k tear`: the managed listener of the event attribute with the name `k` of the unit `u`; `tear`
    tells whether the requirement event.attach.teardown-media names it (`What.tear`). `deleg u k`: the
    delegated handler of the event attribute `k` of the unit `u`. `user f`: a function that user code added
    with `on` of `svelte/events`. -/
inductive Src where
  | attr (u : Nat) (k : String) (tear : Bool)
  | deleg (u : Nat) (k : String)
  | user (f : Fn)
  deriving DecidableEq

/-- A handler: its number (each listener is a new function L, sec-addmanagedlistener step 1) and where it
    comes from. The handler of an event attribute calls the current value of the attribute
    (sec-applyspreadeventhandler step 5), see `M.cur`. -/
structure H where
  id : Nat
  src : Src
  deriving DecidableEq

/-- A listener that code can remove: the arguments of `removeEventListener`
    (sec-addmanagedlistener step 3). -/
structure Ref where
  node : Nat
  type : String
  cap : Bool
  h : H
  deriving DecidableEq

/-! ## Templates -/

/-- What an action or attachment does with its element: it dispatches an event on it, or adds a listener with
    `on` (sec-svelte-events). -/
inductive Act where
  | fire (t : String) (bubbles : Bool)
  | on (t : String) (cap : Bool) (f : Fn)
  deriving DecidableEq

/-- The event attributes of an element. `plain`: an element without spread attributes; the handler is
    attached when the element is created (sec-attacheventattribute). `merged`: an element with spread
    attributes, or a `svelte:element`; the value is the merged object for the values of the state variables
    (sec-event-spread-client). -/
inductive Attrs where
  | plain (as : List (String × Fn))
  | merged (f : (Nat → Bool) → Merged)

/-- The event attributes of an element without spread attributes as an object. -/
def plainObj (as : List (String × Fn)) : Merged := as.map fun a => (a.1, some a.2)

/-- The values of the event attributes in a state. -/
def Attrs.obj : Attrs → (Nat → Bool) → Merged
  | .plain as, _ => plainObj as
  | .merged f, σ => f σ

/-- Whether an element with the tag is a media element: `audio` or `video`. The tag of a `svelte:element` is
    known only at run time, and the HTML parser and `createElement` ignore its case. -/
def isMedia (tag : String) : Bool :=
  tag.toList.map Char.toLower == "audio".toList || tag.toList.map Char.toLower == "video".toList

/-- An element: a number that the program uses to refer to it, its tag, its event attributes, its actions and
    attachments. -/
structure ElD where
  key : Nat := 0
  tag : String
  attrs : Attrs
  acts : List Act := []

/-- A template fragment: its first node and the rest. `blk keys body`: a block, whose list of keys depends on
    the state and which has the content `body k` for each key `k`. `fail`: an expression whose evaluation
    throws. `mismatch`: a place where the server-rendered HTML differs (sec-hydration), which matters only to
    `hydrate`. -/
inductive Tm where
  | nil
  | el (d : ElD) (content rest : Tm)
  | special (o : Obj) (as : List (String × Fn)) (rest : Tm)
  | blk (keys : (Nat → Bool) → List String) (body : String → Tm) (rest : Tm)
  | fail (rest : Tm)
  | mismatch (rest : Tm)

/-- The keys of a block, a function of the state. -/
abbrev Keys := (Nat → Bool) → List String

/-- The keys of an if block: one of two branches (sec-if-block). -/
def ifKeys (c : (Nat → Bool) → Bool) : Keys := fun σ => [if c σ then "then" else "else"]

/-- An if block (sec-if-block). -/
def Tm.ifb (c : (Nat → Bool) → Bool) (a b rest : Tm) : Tm :=
  .blk (ifKeys c) (fun k => if k = "then" then a else b) rest

/-- A key block: the content is recreated when the value of the expression changes (sec-key-block). -/
def Tm.keyed (k : (Nat → Bool) → String) (body rest : Tm) : Tm := .blk (fun σ => [k σ]) (fun _ => body) rest

/-- A keyed each block: the items by their keys (sec-each-block). -/
def Tm.each (keys : Keys) (item : String → Tm) (rest : Tm) : Tm := .blk keys item rest

/-- The keys of a `svelte:element`: its tag, or none when the tag is nullish. -/
def tagKeys (tag : (Nat → Bool) → Option String) : Keys := fun σ => (tag σ).toList

/-- A `svelte:element` with the tag `tag` (sec-svelte-element): a new element is created when the tag
    changes. All its attributes are a merged object. -/
def Tm.dynamic (key : Nat) (tag : (Nat → Bool) → Option String) (attrs : (Nat → Bool) → Merged)
    (acts : List Act) (content rest : Tm) : Tm :=
  .blk (tagKeys tag) (fun t => .el ⟨key, t, .merged attrs, acts⟩ content .nil) rest

/-- A component element with the template `body` of its component, whose instance script throws or not
    (sec-instantiatecomponent). The special elements of the component are written first in `body`: their
    listeners are added when the instance is initialized (event.special.parent-first). -/
def Tm.comp (err : Bool) (body rest : Tm) : Tm :=
  .blk (fun _ => [""]) (fun _ => if err then .fail body else body) rest

/-! ## The page without its components -/

/-- A requested listener that has not been added; `removed` tells that it was removed before it was added
    (sec-addmanagedlistener step 3). -/
structure Pend where
  ref : Ref
  removed : Bool := false

/-- One dispatch, as observed: the calls (`Pkg12Events01.dispatch`), and the labels of the functions called.
    `live` are the units that were live then. -/
structure Fire where
  node : Nat
  type : String
  live : List Nat
  log : List (Call H)
  seen : List Nat

/-- The page without its components: the document, the requested listeners, the next number of a listener or a
    unit, the state variables, the values of the event attributes of each unit as they were applied last, the
    element nodes created for each key of the program (the last one first), the listeners that user code added
    with `on`, and the dispatches so far. -/
structure M where
  doc : Doc H
  queue : List Pend := []
  next : Nat := 0
  sig : Nat → Bool := fun _ => false
  vals : Nat → Merged := fun _ => []
  made : List (Nat × Nat) := []
  handles : List Ref := []
  out : List Fire := []

/-- Performs an operation on the document; the next number becomes larger by one. -/
def M.op (m : M) (o : Op H) : M := { m with doc := Pkg12Events01.step m.doc o, next := m.next + 1 }

/-- AddManagedListener (sec-addmanagedlistener) for a new function, whose handler has the number `m.next`.
    Step 2 is delayed for the types that the implementation defers. -/
def addManaged (dl : String → Bool) (x : Nat) (t : String) (c : Bool) (src : Src) (m : M) : M :=
  if defers dl t then { m with queue := m.queue ++ [⟨⟨x, t, c, ⟨m.next, src⟩⟩, false⟩], next := m.next + 1 }
  else m.op (.managed x t c ⟨m.next, src⟩)

/-- Whether a listener is the one that a reference names. -/
def isRef (r : Ref) : Lis H → Bool
  | .managed t c h => t == r.type && c == r.cap && h == r.h
  | _ => false

/-- The function that AddManagedListener returns (sec-addmanagedlistener step 3): it removes the listener,
    and one that has not been added is never added. -/
def removeRef (m : M) (r : Ref) : M :=
  { m with
    doc := m.doc.upd r.node fun n => { n with listeners := n.listeners.filter fun l => !isRef r l }
    queue := m.queue.map fun p => if p.ref = r then { p with removed := true } else p }

/-- Adds one requested listener to the document, unless it was removed. -/
def addPend (d : Doc H) (p : Pend) : Doc H :=
  if p.removed then d else Pkg12Events01.step d (.managed p.ref.node p.ref.type p.ref.cap p.ref.h)

/-- The delayed step 2 of AddManagedListener (sec-addmanagedlistener) for the requested listeners, in the
    order of the requests. A microtask checkpoint and a Flush perform it (sec-flush step 4.a). -/
def drain (m : M) : M := { m with doc := m.queue.foldl addPend m.doc, queue := [] }

/-! ## Events -/

/-- The function that a handler calls now: the value of its event attribute that was applied last
    (sec-applyspreadeventhandler step 5). An element that has been destroyed keeps its last values, as the
    closures of its listeners do. -/
def M.cur (m : M) (h : H) : Option Fn := match h.src with
  | .attr u k _ | .deleg u k => val (m.vals u) k
  | .user f => some f

/-- What a handler does to the dispatch. -/
def M.eff (m : M) (h : H) : Eff := ((m.cur h).map (·.eff)).getD {}

/-- The calls of the dispatch of a new, not composed event of the type `t` on the node `x`
    (`Pkg12Events01.dispatch`). -/
def M.log (m : M) (x : Nat) (t : String) (bubbles : Bool) : List (Call H) :=
  (Pkg12Events01.dispatch (m.doc.env m.eff t false x) bubbles {}).log

/-- Writes state variables. -/
def write (σ : Nat → Bool) (l : List (Nat × Bool)) : Nat → Bool :=
  l.foldl (fun σ e i => if i = e.1 then e.2 else σ i) σ

/-- Dispatches an event while the units `live` are live. The state that the handlers write matters to the next
    update, and not to this dispatch: the value of an attribute is the one that was applied last. -/
def fire (live : List Nat) (x : Nat) (t : String) (bubbles : Bool) (m : M) : M :=
  let fs := (m.log x t bubbles).filterMap fun c => m.cur c.h
  { m with sig := write m.sig (fs.flatMap (·.sets)),
           out := m.out ++ [⟨x, t, live, m.log x t bubbles, fs.map (·.lab)⟩] }

/-! ## Event attributes -/

/-- Whether a reference belongs to the event attribute `k`. -/
def isKey (k : String) (r : Ref) : Bool := match r.h.src with
  | .attr _ k' _ => k' == k
  | _ => false

/-- ApplySpreadEventHandler (sec-applyspreadeventhandler) for the key `k` of the unit `u` on the node `x`,
    when its value has changed from `prev` to `new`; `reg` tells whether the unit is an element, whose
    delegated types are handled by event delegation. For an element without spread attributes it is performed
    once with `prev = []`, and is AttachEventAttribute (sec-attacheventattribute). `s.2` are the listeners
    that the unit holds. -/
def applyKey (dl : String → Bool) (reg tear : Bool) (u x : Nat) (prev new : Merged) (s : M × List Ref)
    (k : String) : M × List Ref :=
  if val prev k = val new k then s else
  if reg && delegates k then
    (s.1.op (.delegate x (eventAttributeTarget k).type ((val new k).map fun _ => ⟨s.1.next, .deleg u k⟩)), s.2)
  else match val prev k, val new k with
    | some _, none => ((s.2.filter (isKey k)).foldl removeRef s.1, s.2.filter fun r => !isKey k r)
    | none, some _ =>
      (addManaged dl x (eventAttributeTarget k).type (eventAttributeTarget k).capture (.attr u k tear) s.1,
        ⟨x, (eventAttributeTarget k).type, (eventAttributeTarget k).capture, ⟨s.1.next, .attr u k tear⟩⟩ :: s.2)
    | _, _ => s

/-- The keys of the old and the new object that start with `on`. -/
def evKeys (prev new : Merged) : List String := ((prev ++ new).map (·.1)).eraseDups.filter startsWithOn

/-- The part of ApplySpreadAttributes that concerns event handlers (sec-applyspreadattributes): a key that has
    disappeared is applied with the value null. -/
def applyAttrs (dl : String → Bool) (reg tear : Bool) (u x : Nat) (prev new : Merged) (s : M × List Ref) :
    M × List Ref :=
  let r := (evKeys prev new).foldl (applyKey dl reg tear u x prev new) s
  ({ r.1 with vals := fun v => if v = u then new else r.1.vals v }, r.2)

/-! ## Live effects -/

/-- The live effects of a fragment. `el u x d ran obj tds body rest`: an element with its unit, its node,
    whether its actions have run, the event attributes applied last, the managed listeners that it holds, and
    its content. `sp`: a special element. `blk keys body items rest`: a block with its items, a chain of
    `item k branch rest`. -/
inductive Live where
  | nil
  | el (u x : Nat) (d : ElD) (ran : Bool) (obj : Merged) (tds : List Ref) (body rest : Live)
  | sp (u : Nat) (o : Obj) (as : List (String × Fn)) (tds : List Ref) (rest : Live)
  | blk (keys : Keys) (body : String → Tm) (items rest : Live)
  | item (k : String) (branch rest : Live)

/-- Creates an element below the node `p` for the key `key` of the program (sec-instantiateregularelement
    steps 3 and 9). -/
def newEl (p key : Nat) (m : M) : M :=
  { (m.op .create).op (.insert m.doc.size p) with made := (key, m.doc.size) :: m.made }

/-- Instantiates the items of a block for the keys (sec-each-block, sec-if-block). -/
def buildItems (b : String → M → M × Live × Status) : List String → M → M × Live × Status
  | [], m => (m, .nil, .ok)
  | k :: ks, m =>
    let q := b k m
    if q.2.2 = .ok then
      let w := buildItems b ks q.1
      (w.1, .item k q.2.1 w.2.1, w.2.2)
    else (q.1, .item k q.2.1 .nil, q.2.2)

/-- Instantiates a fragment below a node (sec-instantiatefragment, sec-instantiateregularelement); `hyd`
    tells whether it hydrates. The effects created are returned also when the instantiation ends early. -/
def build (dl : String → Bool) (hyd : Bool) : Tm → Nat → M → M × Live × Status
  | .nil, _, m => (m, .nil, .ok)
  | .fail _, _, m => (m, .nil, .threw)
  | .mismatch r, p, m => if hyd then (m, .nil, .mismatch) else build dl hyd r p m
  | .el d c r, p, m =>
    let obj := d.attrs.obj m.sig
    let at_ := applyAttrs dl true (isMedia d.tag) m.next m.doc.size [] obj (newEl p d.key m, [])
    let q := build dl hyd c m.doc.size at_.1
    if q.2.2 = .ok then
      let w := build dl hyd r p q.1
      (w.1, .el m.next m.doc.size d false obj at_.2 q.2.1 w.2.1, w.2.2)
    else (q.1, .el m.next m.doc.size d false obj at_.2 q.2.1 .nil, q.2.2)
  | .special o as r, p, m =>
    let at_ := applyAttrs dl false true m.next o.node [] (plainObj as) ({ m with next := m.next + 1 }, [])
    let w := build dl hyd r p at_.1
    (w.1, .sp m.next o as at_.2 w.2.1, w.2.2)
  | .blk keys body r, p, m =>
    let q := buildItems (fun k m => build dl hyd (body k) p m) (keys m.sig).eraseDups m
    if q.2.2 = .ok then
      let w := build dl hyd r p q.1
      (w.1, .blk keys body q.2.1 w.2.1, w.2.2)
    else (q.1, .blk keys body q.2.1 .nil, q.2.2)

/-- The managed listeners that the destruction of the effects of a fragment removes: those of media elements
    and of special elements (event.attach.teardown-media). -/
def Live.refs : Live → List Ref
  | .nil => []
  | .el _ _ d _ _ tds b r => (if isMedia d.tag then tds else []) ++ (b.refs ++ r.refs)
  | .sp _ _ _ tds r => tds ++ r.refs
  | .blk _ _ b r | .item _ b r => b.refs ++ r.refs

/-- The element nodes at the top of a fragment. -/
def Live.tops : Live → List Nat
  | .nil => []
  | .el _ x _ _ _ _ _ r => x :: r.tops
  | .sp _ _ _ _ r => r.tops
  | .blk _ _ b r | .item _ b r => b.tops ++ r.tops

/-- DestroyEffect (sec-destroyeffect) for the effects of a fragment: their teardown functions remove their
    listeners, and the nodes are removed. -/
def destroy (L : Live) (m : M) : M := L.tops.foldl (fun m x => m.op (.remove x)) (L.refs.foldl removeRef m)

/-- The keys of a chain of items. -/
def Live.itemKeys : Live → List String
  | .item k _ r => k :: r.itemKeys
  | _ => []

/-- A chain of items after another one. -/
def Live.app : Live → Live → Live
  | .item k b r, L => .item k b (r.app L)
  | _, L => L

/-- The update of a fragment: the merged objects that changed are applied (attr.spread.update,
    sec-applyspreadattributes), the items of a block whose key is gone are destroyed, and those of new keys
    are instantiated. `ks` are the present keys of the block whose items the fragment are. The Boolean tells
    whether nothing threw. -/
def upd (dl : String → Bool) : Live → List String → Nat → M → M × Live × Bool
  | .nil, _, _, m => (m, .nil, true)
  | .el u x d ran obj tds b r, ks, p, m =>
    let new := d.attrs.obj m.sig
    let at_ := applyAttrs dl true (isMedia d.tag) u x obj new (m, tds)
    let q := upd dl b [] x at_.1
    let w := upd dl r ks p q.1
    (w.1, .el u x d ran new at_.2 q.2.1 w.2.1, q.2.2 && w.2.2)
  | .sp u o as tds r, ks, p, m =>
    let w := upd dl r ks p m
    (w.1, .sp u o as tds w.2.1, w.2.2)
  | .blk keys body its r, ks, p, m =>
    let now := (keys m.sig).eraseDups
    let q := upd dl its now p m
    let n := buildItems (fun k m => build dl false (body k) p m) (now.filter fun k => !its.itemKeys.contains k) q.1
    let m1 := if n.2.2 = .ok then n.1 else destroy n.2.1 n.1
    let w := upd dl r ks p m1
    (w.1, .blk keys body (if n.2.2 = .ok then n.2.1.app q.2.1 else q.2.1) w.2.1, q.2.2 && n.2.2 == .ok && w.2.2)
  | .item k b r, ks, p, m =>
    if ks.contains k then
      let q := upd dl b [] p m
      let w := upd dl r ks p q.1
      (w.1, .item k q.2.1 w.2.1, q.2.2 && w.2.2)
    else upd dl r ks p (destroy b m)

/-- Whether something has to be updated: a merged object has changed, a key of a block is gone (`K` are the
    keys of the block whose items the fragment are) or is new. -/
def Live.dirty (σ : Nat → Bool) : Keys → Live → Bool
  | _, .nil => false
  | K, .el _ _ d _ obj _ b r => d.attrs.obj σ != obj || b.dirty σ K || r.dirty σ K
  | K, .sp _ _ _ _ r => r.dirty σ K
  | K, .blk keys _ its r => (keys σ).any (fun k => !its.itemKeys.contains k) || its.dirty σ keys || r.dirty σ K
  | K, .item k b r => !(K σ).contains k || b.dirty σ K || r.dirty σ K

/-- The elements whose actions and attachments have not run, in the order in which they run
    (sec-element-directive-application-order). -/
def Live.fresh : Live → List (Nat × List Act)
  | .nil => []
  | .el _ x d ran _ _ b r => b.fresh ++ ((if ran then [] else [(x, d.acts)]) ++ r.fresh)
  | .sp _ _ _ _ r => r.fresh
  | .blk _ _ b r | .item _ b r => b.fresh ++ r.fresh

/-- Records that all actions and attachments have run. -/
def Live.ranAll : Live → Live
  | .nil => .nil
  | .el u x d _ obj tds b r => .el u x d true obj tds b.ranAll r.ranAll
  | .sp u o as tds r => .sp u o as tds r.ranAll
  | .blk keys body b r => .blk keys body b.ranAll r.ranAll
  | .item k b r => .item k b.ranAll r.ranAll

/-! ## Units -/

/-- What a unit is. -/
inductive What where
  | element (tag : String)
  | special (o : Obj)
  deriving DecidableEq

/-- Whether a unit is an element: its delegated types are handled by event delegation. -/
def What.reg : What → Bool
  | .element _ => true
  | .special _ => false

/-- Whether event.attach.teardown-media names the managed listeners of a unit: a media element, also one that
    `svelte:element` created, or a special element. -/
def What.tear : What → Bool
  | .element tag => isMedia tag
  | .special _ => true

/-- A live unit: its number, its node, what it is, its event attributes and their values as applied last, the managed listeners
    that it holds, and the blocks around it, each with the key of the item that contains it, the innermost
    first. -/
structure It where
  u : Nat
  x : Nat
  what : What
  attrs : Attrs
  obj : Merged
  tds : List Ref
  ctx : List (Keys × String)

/-- The live units of a fragment, inside the items `ctx`; `K` are the keys of the block whose items the
    fragment are. -/
def flat : Keys → List (Keys × String) → Live → List It
  | _, _, .nil => []
  | K, ctx, .el u x d _ obj tds b r => ⟨u, x, .element d.tag, d.attrs, obj, tds, ctx⟩ :: (flat K ctx b ++ flat K ctx r)
  | K, ctx, .sp u o as tds r => ⟨u, o.node, .special o, .plain as, plainObj as, tds, ctx⟩ :: flat K ctx r
  | K, ctx, .blk keys _ b r => flat keys ctx b ++ flat K ctx r
  | K, ctx, .item k b r => flat K ((K, k) :: ctx) b ++ flat K ctx r

/-- The keys of no block. -/
def noKeys : Keys := fun _ => []

/-! ## The program -/

/-- User code adds a listener with `on` (sec-svelte-events) and keeps the function that removes it. -/
def userOn (dl : String → Bool) (x : Nat) (t : String) (c : Bool) (f : Fn) (m : M) : M :=
  { addManaged dl x t c (.user f) m with handles := m.handles ++ [⟨x, t, c, ⟨m.next, .user f⟩⟩] }

/-- One step of an action or attachment of the element `x`. -/
def runAct (dl : String → Bool) (live : List Nat) (x : Nat) (m : M) : Act → M
  | .fire t bub => fire live x t bub m
  | .on t c f => userOn dl x t c f m

/-- The actions and attachments of the elements `l` (sec-applyaction, sec-applyattachment). -/
def runActs (dl : String → Bool) (live : List Nat) (l : List (Nat × List Act)) (m : M) : M :=
  l.foldl (fun m e => e.2.foldl (runAct dl live e.1) m) m

/-- A mounted component: the node of its target and its effects (sec-mount). -/
structure Mt where
  root : Nat
  live : Live

/-- The live units of the mounted components. -/
def unitsOf (ts : List Mt) : List It := ts.flatMap fun t => flat noKeys [] t.live

/-- The page with its mounted components. `broken`: an update threw; what happens then is not modelled, and the
    later operations do nothing. `errors`: the number of calls of `mount` and `hydrate` that threw.
    `finished`: the last Flush completed within its fuel. -/
structure World where
  m : M
  mounts : List Mt := []
  broken : Bool := false
  errors : Nat := 0
  finished : Bool := true

/-- The live units of the page. -/
def World.units (W : World) : List It := unitsOf W.mounts

/-- The update of all components. -/
def updAll (dl : String → Bool) : List Mt → M → M × List Mt × Bool
  | [], m => (m, [], true)
  | t :: ts, m =>
    let q := upd dl t.live [] t.root m
    let w := updAll dl ts q.1
    (w.1, ⟨t.root, q.2.1⟩ :: w.2.1, q.2.2 && w.2.2)

/-- One round of a Flush (sec-flush step 4, sec-processbatch): the delayed listeners are added; the attributes
    and the blocks are updated; the listeners requested by the update are added, before the actions and
    attachments of the new elements run (event.attach.before-actions). -/
def round (dl : String → Bool) (W : World) : World :=
  let q := updAll dl W.mounts (drain W.m)
  if q.2.2 then
    { W with m := runActs dl ((unitsOf q.2.1).map (·.u)) (q.2.1.flatMap (·.live.fresh)) (drain q.1),
             mounts := q.2.1.map fun t => ⟨t.root, t.live.ranAll⟩ }
  else { W with m := q.1, mounts := q.2.1, broken := true }

/-- Nothing is left to do for a Flush: no listener is delayed, nothing has to be updated, and no action has to
    run. -/
def World.quiet (W : World) : Bool :=
  W.m.queue.isEmpty && W.mounts.all fun t => !t.live.dirty W.m.sig noKeys && t.live.fresh.isEmpty

/-- Flush (sec-flush): rounds until nothing is left. A handler that an action causes to run may write state, so
    the number of rounds has no bound; `n` is the fuel. -/
def flush (dl : String → Bool) : Nat → World → World
  | 0, W => { W with finished := W.quiet }
  | n + 1, W => if W.broken then W else if W.quiet then { W with finished := true } else flush dl n (round dl W)

/-- The target of a dispatch or of `on`: an object, or the element created last for a key of the program, also
    when it was removed since (user code may keep a reference). -/
inductive Tg where
  | obj (o : Obj)
  | key (n : Nat)

/-- The node of a target. -/
def M.node (m : M) : Tg → Option Nat
  | .obj o => some o.node
  | .key n => m.made.lookup n

/-- One operation of a program: `host key`, an element that user code adds to the body, as a mount target;
    `mount` of a component into the element of a key or into the body, `hydrate`, `unmount` of the mounted
    component `i`; a write of a state variable; a microtask checkpoint, which adds the delayed listeners and
    performs a Flush (sec-microtask-flush); `flushSync`; a dispatch; `on`, and the function that it returned
    for the listener `i`. -/
inductive WOp where
  | host (key : Nat)
  | mount (c : Tm) (tg : Tg)
  | hydrate (c : Tm) (tg : Tg)
  | unmount (i : Nat)
  | set (s : Nat) (v : Bool)
  | microtask
  | flush
  | fire (tg : Tg) (t : String) (bubbles : Bool)
  | on (tg : Tg) (t : String) (cap : Bool) (f : Fn)
  | off (i : Nat)

/-- `mount` and `hydrate` after the instantiation `q` (sec-mount steps 2.d to 2.f): when it ended normally,
    event delegation is set up on the target and the component is mounted; otherwise the effects created so
    far are destroyed (event.special.failed-mount-teardown). -/
def finishMount (r : Nat) (q : M × Live × Status) (W : World) : World :=
  if q.2.2 = .ok then { W with m := q.1.op (.mount r), mounts := W.mounts ++ [⟨r, q.2.1⟩] }
  else { W with m := destroy q.2.1 q.1, errors := W.errors + 1 }

/-- `mount` of a component into the node `r` (sec-mount). -/
def mountW (dl : String → Bool) (c : Tm) (r : Nat) (W : World) : World :=
  finishMount r (build dl false c r W.m) W

/-- `hydrate` of a component in the node `r` (sec-hydrate): at a mismatch, the effects created so far are
    destroyed and the component is rendered on the client (sec-hydration). -/
def hydrateW (dl : String → Bool) (c : Tm) (r : Nat) (W : World) : World :=
  let q := build dl true c r W.m
  if q.2.2 = .mismatch then mountW dl c r { W with m := destroy q.2.1 q.1 } else finishMount r q W

/-- `unmount` of the mounted component `i` (sec-unmount): its effects are destroyed and its delegation root is
    removed (sec-createdelegationroot step 3). -/
def unmountW (i : Nat) (W : World) : World := match W.mounts[i]? with
  | some t => { W with m := (destroy t.live W.m).op (.unmount t.root), mounts := W.mounts.eraseIdx i }
  | none => W

/-- One operation; `n` is the fuel of a Flush. -/
def stepW (dl : String → Bool) (n : Nat) (W : World) (o : WOp) : World :=
  if W.broken then W else match o with
  | .host key => { W with m := newEl 2 key W.m }
  | .mount c tg => match W.m.node tg with
    | some r => mountW dl c r W
    | none => W
  | .hydrate c tg => match W.m.node tg with
    | some r => hydrateW dl c r W
    | none => W
  | .unmount i => unmountW i W
  | .set s v => { W with m := { W.m with sig := write W.m.sig [(s, v)] } }
  | .microtask => flush dl n { W with m := drain W.m }
  | .flush => flush dl n W
  | .fire tg t bub => match W.m.node tg with
    | some x => { W with m := fire (W.units.map (·.u)) x t bub W.m }
    | none => W
  | .on tg t c f => match W.m.node tg with
    | some x => { W with m := userOn dl x t c f W.m }
    | none => W
  | .off i => match W.m.handles[i]? with
    | some r => { W with m := removeRef W.m r }
    | none => W

/-- A sequence of operations. -/
def World.steps (dl : String → Bool) (n : Nat) (W : World) (os : List WOp) : World := os.foldl (stepW dl n) W

/-- The page before the program runs: the document with its body. -/
def World.init : World := { m := { doc := Pkg12Events01.steps Doc.init [.create, .insert 2 0] } }

/-- The pages that operations produce. -/
def Reach (dl : String → Bool) (n : Nat) (W : World) : Prop := ∃ os, W = World.init.steps dl n os

end SvelteRender.Pkg12Events08
