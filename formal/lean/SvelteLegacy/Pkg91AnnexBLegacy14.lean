/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-14): the Svelte 4 component API on the client
  (sec-legacy-component-api): `new C(options)` with `compatibility.componentApi: 4`,
  `createClassComponent`, `asClassComponent`, the accessors, `$set` and `$destroy` of the instance, and
  `$set` of the object that `mount` and `hydrate` return.

  A component is a list of effects around a template and runs on the effect machine of
  SvelteLegacy/LegacyFullLifecycle.lean (`creation`, `external`, `flushL`). The DOM is not a copy of the
  props: a node shows what the last run of the template entry has read (`shown`), so that it follows the
  props only through a flush.

  See spec/93-annex-d-formal/11-legacy.md (sec-annex-d-legacy-component-api).
-/
import SvelteLegacy.LegacyFullLifecycle

namespace SvelteLegacy.Pkg91AnnexBLegacy14

open SvelteLegacy.LegacyFull

/-! ## Components -/

/-- The sources that a component reads:

* `prop k`: the value of the declared prop `k` in the component;
* `base k`: the property `k` of the props object (sec-createclasscomponent step 1). It differs from
  `prop k` while the component has a value of its own, which an assignment that does not reach the
  props object has given to the prop (sec-props);
* `var x`: a state variable of the instance;
* `ctx k`: `getContext(k)`, which never changes. -/
inductive Src where
  | prop (k : String)
  | base (k : String)
  | var (x : String)
  | ctx (k : String)
deriving DecidableEq, Repr

/-- What an effect assigns: a prop or a state variable. -/
inductive Asg where
  | prop (k : String)
  | var (x : String)
deriving DecidableEq, Repr

/-- An effect of a component: the sources that a run reads, and the assignments that it makes, as a
    function of the values at its start (user code, a parameter). -/
structure Ent (V : Type) where
  label : String
  reads : List Src
  writes : (Src → V) → List (Asg × V)
  /-- For an `onMount` callback: whether it returns a function (sec-onmount). -/
  down : Bool := false

/-- A root element of the template with a text that shows the values of `parts`. -/
structure TNode where
  tag : String
  parts : List Src
deriving DecidableEq, Repr

/-- A component:

* `props`: its declared props, `exports`: the constants and functions that it exports, `vars`: its state;
* `through`: the props whose assignments reach the props object when it has the property: every prop of
  a legacy component, the `$bindable` props in runes mode;
* `pres`: the effects that run before the template (`$:` statements, `$effect.pre`), `nodes`: the
  template, `intros`: the `in:` directives of its elements, `users`: the `onMount` callbacks and
  `$effect`s, each in order;
* `api4`, `accessors`: how it was compiled (`compile`). -/
structure Comp (V : Type) where
  runes : Bool
  props : List String
  through : List String
  exports : List (String × V)
  vars : List (String × V)
  pres : List (Ent V)
  nodes : List TNode
  intros : List String
  users : List (Ent V)
  api4 : Bool := false
  accessors : Bool := false

section
variable {V : Type}

/-- The compile options that matter here (sec-legacy-accessors, sec-legacy-component-api-option,
    legacy.api.v4.accessors, legacy.accessors.runes): `compatibility.componentApi: 4` forces accessors in
    either mode, and the `accessors` option gives them to legacy components only. -/
def Comp.compile (api4 accessors : Bool) (c : Comp V) : Comp V :=
  { c with api4, accessors := api4 || (accessors && !c.runes) }

/-- The effects of an instance in tree order. The `in:` directives play in an effect each, if `intro`
    (sec-mount); the effects of the instance script wait until the template has been created
    (reactivity.effect.user-after-mount). -/
def Comp.ents (c : Comp V) (intro : Bool) : List (EKind × Ent V) :=
  c.pres.map (fun e => (.render, e)) ++
  [(.render, { label := "", reads := c.nodes.flatMap (·.parts), writes := fun _ => [] })] ++
  (if intro then c.intros.map (fun l => (.user, { label := l, reads := [], writes := fun _ => [] })) else []) ++
  c.users.map (fun e => (.user, e))

/-- The position of the template among the effects. -/
def Comp.tpl (c : Comp V) : Nat := c.pres.length

/-- The entries of the machine. -/
def Comp.effs (c : Comp V) (intro : Bool) : List (Eff Src) :=
  (c.ents intro).map fun e => ⟨e.1, e.2.reads⟩

variable [Inhabited V]

/-- The value of a source; `default` is `undefined`. -/
def val (env : Src → Option V) (s : Src) : V := (env s).getD default

/-- The sources that an assignment changes: with `thru k` the assignment of a prop reaches the props
    object, otherwise only the component sees it (sec-props). -/
def asgWrites (thru : String → Bool) : Asg × V → List (Src × V)
  | (.var x, v) => [(.var x, v)]
  | (.prop k, v) => if thru k then [(.base k, v), (.prop k, v)] else [(.prop k, v)]

/-- What the user code of the entries writes. -/
def Comp.body (c : Comp V) (intro : Bool) (thru : String → Bool) (i : Nat) (env : Src → Option V) :
    List (Src × V) :=
  match (c.ents intro)[i]? with
  | some e => (e.2.writes (val env)).flatMap (asgWrites thru)
  | none => []

/-! ## Objects -/

/-- A JavaScript object with enumerable data properties: its own ones, and those of the objects of its
    prototype chain. Keys are not array indices, so their order is the one of their creation. -/
structure JObj (V : Type) where
  own : List (String × V)
  proto : List (List (String × V)) := []

/-- The keys in the order of `for`-`in`: those of the object, then those of each prototype that have not
    occurred. -/
def JObj.forIn (o : JObj V) : List String :=
  (o.proto.foldl (fun ks l => ks ++ (l.map (·.1)).filter (fun k => !decide (k ∈ ks))) (o.own.map (·.1)))

/-- `o[k]`. -/
def JObj.get (o : JObj V) (k : String) : V :=
  ((o.own :: o.proto).findSome? (·.lookup k)).getD default

/-! ## The page -/

/-- A child of a container: a node that does not belong to the instance, with its text, or the `j`-th root
    element of the live instance. `id` is its identity. `server` marks the markup that server rendering
    of the component has produced (sec-hydrate). -/
inductive Node (V : Type) where
  | other (id : Nat) (tag : String) (text : List V) (server : Bool)
  | own (id : Nat) (j : Nat)

def Node.id : Node V → Nat
  | .other id _ _ _ => id
  | .own id _ => id

def Node.isOwn : Node V → Bool
  | .other .. => false
  | .own .. => true

/-- The containers with their children, and a number above all identities. -/
structure Page (V : Type) where
  docs : Nat → List (Node V)
  fresh : Nat

/-- The function `f` with `t` set to `l`. -/
def setDoc {α : Type} (f : Nat → α) (t : Nat) (l : α) : Nat → α := fun u => if u = t then l else f u

/-- The new nodes of an instance. -/
def newNodes (c : Comp V) (fresh : Nat) : List (Node V) :=
  (List.range c.nodes.length).map fun j => .own (fresh + j) j

/-- Whether the children of the target are the markup that the server has rendered for the component. -/
def matches? (c : Comp V) (l : List (Node V)) : Bool :=
  !c.nodes.isEmpty && decide (l.map (fun n => match n with
    | .other _ tag _ true => some tag
    | _ => none) = c.nodes.map fun n => some n.tag)

/-- The nodes that hydration takes over: they keep their identities. -/
def claim (l : List (Node V)) : List (Node V) := l.zipIdx.map fun p => .own p.1.id p.2

/-- The options of `mount` and `hydrate` that matter here (sec-mount, sec-hydrate). -/
structure Opts (V : Type) where
  target : Nat
  anchor : Option Nat
  props : List (String × V)
  context : List (String × V)
  intro : Bool
  hydrate : Bool
  recover : Bool
  sync : Bool

/-- Where the nodes of the instance are put (sec-mount, sec-hydrate): before the anchor, or at the end of
    the target. Hydration takes over the markup of the server; when the target does not have it, the
    target is cleared and the component is mounted, unless `recover` is false. -/
def place (c : Comp V) (pg : Page V) (o : Opts V) : Except String (Page V) :=
  let new := newNodes c pg.fresh
  let fresh := pg.fresh + c.nodes.length
  let old := pg.docs o.target
  if o.hydrate then
    if matches? c old then .ok { pg with docs := setDoc pg.docs o.target (claim old) }
    else if o.recover then .ok { docs := setDoc pg.docs o.target new, fresh }
    else .error "hydration_failed"
  else match o.anchor with
    | none => .ok { docs := setDoc pg.docs o.target (old ++ new), fresh }
    | some a =>
      if old.any (·.id == a) then
        .ok { docs := setDoc pg.docs o.target
                (old.takeWhile (·.id != a) ++ new ++ old.dropWhile (·.id != a)), fresh }
      else .error "anchor"

/-! ## Instances -/

/-- Which object the caller has: the instance of `createClassComponent` (also of `new` and of a
    constructor of `asClassComponent`), or the object returned by `mount` or `hydrate`. -/
inductive Api where
  | klass
  | mounted
deriving DecidableEq, Repr

/-- An instance: its component, whether intros played, the props whose assignments reach the props object,
    the state of the machine, the properties of the object that are not accessors (`data`), whether it is
    mounted, the page, and the labels of the `onMount` callbacks whose returned function was called. -/
structure Inst (V : Type) where
  api : Api
  comp : Comp V
  intro : Bool
  thru : String → Bool
  st : LState Src V
  data : String → Option V
  alive : Bool
  page : Page V
  downs : List String

/-- The initial values of the sources: the props object has the given properties, and the other sources are
    `undefined` (sec-createclasscomponent steps 1 and 2). -/
def env0 (c : Comp V) (o : Opts V) : Src → Option V
  | .prop k | .base k => some ((o.props.lookup k).getD default)
  | .var x => some ((c.vars.lookup x).getD default)
  | .ctx k => some ((o.context.lookup k).getD default)

variable [DecidableEq V]

/-- The bound of the batches of one flush (batch.depth-limit). -/
def rounds : Nat := 1000

/-- Flush (sec-flush) of the effects of the instance; those of an instance that is not mounted are
    destroyed. -/
def Inst.flush (i : Inst V) : Inst V :=
  if i.alive then { i with st := flushL (i.comp.effs i.intro) (i.comp.body i.intro i.thru) rounds i.st }
  else i

/-- Writes from outside of the effects (sec-internalset). -/
def Inst.write (i : Inst V) (ws : List (Src × V)) : Inst V :=
  { i with st := external (i.comp.effs i.intro) ws i.st }

/-- `mount` and `hydrate` (sec-mount): the nodes are placed and the effects are created; the user effects
    wait for the next flush. The props object of `createClassComponent` accepts assignments of the
    component to the properties that it has (sec-createclasscomponent); the object given to `mount`
    does not change. -/
def mountWith (api : Api) (c : Comp V) (pg : Page V) (o : Opts V) : Except String (Inst V) := do
  let page ← place c pg o
  let keys := o.props.map (·.1)
  let thru := fun k => decide (api = .klass) && decide (k ∈ c.through) && decide (k ∈ keys)
  pure { api, comp := c, intro := o.intro, thru,
         st := creation (c.effs o.intro) (c.body o.intro thru) (start (env0 c o)),
         data := fun k => c.exports.lookup k, alive := true, page, downs := [] }

/-- `createClassComponent` on the options that it has read (sec-createclasscomponent steps 3 to 5): `mount`
    or `hydrate`, then a flush unless `sync` is false. -/
def createInst (c : Comp V) (pg : Page V) (o : Opts V) : Except String (Inst V) := do
  let i ← mountWith .klass c pg o
  pure (if o.sync then i.flush else i)

/-! ## The object of options -/

/-- The value of a property of the object of options. -/
inductive OVal (V : Type) where
  | comp (c : Comp V)
  | container (t : Nat)
  | node (id : Nat)
  | obj (l : List (String × V))
  | bool (b : Bool)

/-- An object of options, by its own properties. -/
abbrev OObj (V : Type) := List (String × OVal V)

/-- `{ ...a, ...b }`. -/
def spread (a b : OObj V) : OObj V := a.filter (fun p => (b.lookup p.1).isNone) ++ b

/-- Reads the options (sec-createclasscomponent step 2): `props` and `context` are empty by default,
    `intro` and `hydrate` false, `recover` and `sync` true. -/
def readOpts (o : OObj V) : Option (Opts V) :=
  match o.lookup "target" with
  | some (.container target) => some
    { target
      anchor := match o.lookup "anchor" with | some (.node a) => some a | _ => none
      props := match o.lookup "props" with | some (.obj l) => l | _ => []
      context := match o.lookup "context" with | some (.obj l) => l | _ => []
      intro := match o.lookup "intro" with | some (.bool b) => b | _ => false
      hydrate := match o.lookup "hydrate" with | some (.bool b) => b | _ => false
      recover := match o.lookup "recover" with | some (.bool b) => b | _ => true
      sync := match o.lookup "sync" with | some (.bool b) => b | _ => true }
  | _ => none

/-- `createClassComponent(options)` (sec-createclasscomponent). -/
def createClassComponent (pg : Page V) (o : OObj V) : Except String (Inst V) :=
  match o.lookup "component", readOpts o with
  | some (.comp c), some opts => createInst c pg opts
  | _, _ => .error "options"

/-- `asClassComponent(component)` (sec-asclasscomponent): a constructor that adds the component to the
    options. -/
def asClassComponent (c : Comp V) : Page V → OObj V → Except String (Inst V) :=
  fun pg o => createClassComponent pg (spread [("component", .comp c)] o)

/-- `new C(options)` (legacy.api.v4.new): the function of a component compiled with
    `compatibility.componentApi: 4` calls `createClassComponent` when it is called with `new`; without
    the option this is not supported (api.misuse.new). -/
def newComponent (c : Comp V) (pg : Page V) (o : OObj V) : Except String (Inst V) :=
  if c.api4 then createClassComponent pg (spread [("component", .comp c)] o) else .error "new"

/-- `mount(component, options)` and, with `hydrate`, `hydrate(component, options)`; intros play by default with
    `mount` (sec-mount) and do not with `hydrate` (sec-hydrate, also when it mounts the component). -/
def mountComponent (hydrate : Bool) (c : Comp V) (pg : Page V) (o : OObj V) : Except String (Inst V) :=
  match readOpts (spread [("intro", .bool !hydrate)] o) with
  | some opts => mountWith .mounted c pg { opts with hydrate }
  | none => .error "options"

/-! ## Operations on the object -/

/-- The names of the methods of the object, and of the properties that every object inherits (ECMA-262),
    which are properties as by the `in` operator. -/
def methods (i : Inst V) : List String :=
  (match i.api with
  | .klass => ["$set", "$on", "$destroy", "constructor"]
  | .mounted => if i.comp.api4 then ["$set", "$on", "constructor"] else ["constructor"]) ++
  ["toString", "valueOf", "hasOwnProperty", "isPrototypeOf", "propertyIsEnumerable", "toLocaleString",
    "__proto__", "__defineGetter__", "__defineSetter__", "__lookupGetter__", "__lookupSetter__"]

/-- Whether the object has an accessor for `k` (sec-legacy-accessors). -/
def Inst.acc (i : Inst V) (k : String) : Bool := i.comp.accessors && decide (k ∈ i.comp.props)

/-- `k in object`. -/
def Inst.has (i : Inst V) (k : String) : Bool :=
  i.acc k || (i.data k).isSome || decide (k ∈ methods i)

/-- `object[k]`, for a property that is not a method: the getter of an accessor, or the value of the
    property (sec-createclasscomponent step 5.a). -/
def Inst.get (i : Inst V) (k : String) : V :=
  if i.acc k then val i.st.env (.prop k) else (i.data k).getD default

/-- `object[k] = v`: the setter of an accessor assigns the prop and flushes (legacy.accessors.option);
    any other property is replaced or created. -/
def Inst.assign (i : Inst V) (k : String) (v : V) : Inst V :=
  if i.acc k then (i.write (asgWrites i.thru (.prop k, v))).flush
  else { i with data := fun j => if j = k then some v else i.data j }

/-- One property of `$set(next)` of a class instance (sec-createclasscomponent step 5.b): it is assigned to
    the props object, whose source notifies the component if the value differs from the one that the props
    object holds. -/
def Inst.setKey (i : Inst V) (kv : String × V) : Inst V :=
  if i.st.env (.base kv.1) = some kv.2 then i
  else i.write [(.base kv.1, kv.2), (.prop kv.1, kv.2)]

/-- `$set(next)`: a class instance assigns the own properties to the props object; the object returned by
    `mount` assigns each key of `for`-`in` that it has to itself (legacy.api.v4.mount). -/
def Inst.set (i : Inst V) (next : JObj V) : Inst V :=
  match i.api with
  | .klass => next.own.foldl Inst.setKey i
  | .mounted => next.forIn.foldl (fun i k => if i.has k then i.assign k (next.get k) else i) i

/-- The `onMount` callbacks that have run and returned a function. -/
def Inst.toCall (i : Inst V) : List String :=
  ((i.comp.ents i.intro).zipIdx.filter fun p => p.1.2.down && decide (p.2 ∈ i.st.trace)).map (·.1.2.label)

/-- `$destroy()`, or `unmount(object)` (sec-unmount): the effects are destroyed, the functions returned by
    the `onMount` callbacks are called, and the nodes of the instance are removed. A second call does
    nothing. -/
def Inst.destroy (i : Inst V) : Inst V :=
  if i.alive then
    { i with alive := false
             downs := i.downs ++ i.toCall
             page := { i.page with docs := fun t => (i.page.docs t).filter fun n => !n.isOwn } }
  else i

/-- An operation of the caller. -/
inductive Op (V : Type) where
  | flush
  | assign (k : String) (v : V)
  | set (next : JObj V)
  | destroy

def Inst.step (i : Inst V) : Op V → Inst V
  | .flush => i.flush
  | .assign k v => i.assign k v
  | .set next => i.set next
  | .destroy => i.destroy

/-! ## What the DOM shows -/

/-- The runs so far, each with the values that it read. -/
def runs (st : LState Src V) : List (Nat × List (Option V)) := st.trace.zip st.seen

/-- What the last run of entry `i` read. -/
def lastSeen {S V : Type} (i : Nat) (st : LState S V) : Option (List (Option V)) :=
  (((st.trace.zip st.seen).filter fun p => p.1 == i).getLast?).map (·.2)

/-- Splits a list in parts of the given lengths. -/
def splitParts {α : Type} : List Nat → List α → List (List α)
  | [], _ => []
  | n :: ns, l => l.take n :: splitParts ns (l.drop n)

/-- The texts of the root elements after the template has read `l`. -/
def texts (c : Comp V) (l : List (Option V)) : List (List V) :=
  splitParts (c.nodes.map (·.parts.length)) (l.map (·.getD default))

/-- The texts of the root elements of the instance. -/
def Inst.shown (i : Inst V) : List (List V) := texts i.comp ((lastSeen i.comp.tpl i.st).getD [])

/-- What a node is to a reader of the page: its tag and its text. -/
def Inst.look (i : Inst V) : Node V → String × List V
  | .other _ tag text _ => (tag, text)
  | .own _ j => (((i.comp.nodes[j]?).map (·.tag)).getD "", (i.shown[j]?).getD [])

/-- The children of a container. -/
def Inst.view (i : Inst V) (t : Nat) : List (String × List V) := (i.page.docs t).map i.look

end
end SvelteLegacy.Pkg91AnnexBLegacy14
