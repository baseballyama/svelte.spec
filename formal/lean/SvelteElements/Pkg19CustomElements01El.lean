/-
  Annex D.12 (SvelteElements), package "19-custom-elements-01": the elements of the classes that
  the evaluation of modules defines (`Pkg19CustomElements01.lean`). The construction
  (sec-createcustomelementclass step 1) calls the `attachShadow` found on the element with the
  shadowInit of the class C, and keeps what it returns; the creation of the instance
  (sec-host-connected steps 10 to 14) appends the nodes of the component to that target. The props
  part of an element is the host machine with upgrades (`hstep` of `ExtCompose.lean`), so its
  theorems apply.
  See spec/93-annex-d-formal/12-elements.md.
-/
import SvelteElements.Pkg19CustomElements01

namespace SvelteElements.Pkg19CustomElements01

open SvelteElements SvelteElements.CE SvelteElements.CE.Full SvelteElements.CE.Ext

variable {V W E S : Type}

/-- A child node: one that the program put into the element (its light DOM), or the nodes that the
    instance of a generation renders, as one unit. -/
inductive Node where
  | light (n : Nat)
  | inst (gen : Nat)
deriving DecidableEq, Repr

/-- An element of a custom element class: the user classes between its class and the class C, most
    derived first; the component; the calls of `attachShadow` that the constructor of C made, with
    the member found on the element (none: that of `HTMLElement.prototype`) and the argument; all
    calls of an `attachShadow`, those by `super.attachShadow` included; the mode of the shadow
    root that DOM attached; [[ShadowRoot]]; the host machine; and the child nodes of the element,
    of its shadow root and of the other node that a user `attachShadow` can return. -/
structure El (V W : Type) where
  users : List (UserClass W)
  cls : CompClass V W
  ctorCalls : List (Option Nat × V)
  calls : List (Option Nat × V)
  attached : Option ShadowMode
  root : Option Place
  h : Host W
  kids : Place → List Node

/-- The own properties that the instance fields give to a new element
    ([ECMA-262 InitializeInstanceElements](https://tc39.es/ecma262/#sec-initializeinstanceelements)):
    the fields of the base classes first, a later field of the same name replaces the value. -/
def fieldProps : List (UserClass W) → List (String × W)
  | [] => []
  | u :: us => u.fields.foldl (fun own (n, v) => setAttr n v own) (fieldProps us)

/-- The `attachShadow` members of the user classes, most derived first: the first is the one found
    on an element, and `super.attachShadow` in one of them is the next, or that of
    `HTMLElement.prototype` in the last. -/
def attachers (us : List (UserClass W)) : List Nat :=
  us.filterMap fun u => u.proto.lookup "attachShadow"

/-- The result of a call of `attachShadow`: all calls that it made, itself included; the mode of the
    shadow root that DOM attached, if any; and what it returned (none: null). -/
structure Attached (V : Type) where
  calls : List (Option Nat × V)
  attached : Option ShadowMode
  returned : Option Place

/-- `element.attachShadow(v)` in a constructor, for the user members `is` and then that of
    `HTMLElement.prototype` ([DOM](https://dom.spec.whatwg.org/#dom-element-attachshadow)), which
    attaches a shadow root with the mode of `v`; none when it throws. -/
def callAttach (O : ModOracle V W E S) : List Nat → V → Option (Attached V)
  | [], v => (O.shadowMode v).map fun m => ⟨[(none, v)], some m, some .shadow⟩
  | i :: is, v =>
    let r := O.attach i v
    let own := match r.returns with | .other => some Place.other | _ => none
    match r.superInit with
    | none => some ⟨[(some i, v)], none, own⟩
    | some v' => (callAttach O is v').map fun a =>
        ⟨(some i, v) :: a.calls, a.attached, if r.returns = .super then a.returned else own⟩

/-- The construction of an element (sec-createcustomelementclass step 1) of a class whose user
    classes are `us` above the class `c`: step 1.c calls the `attachShadow` found on the element,
    once, with shadowInit when it is not empty, and [[ShadowRoot]] is what it returns. The instance
    fields of the user classes exist only after that. None: the constructor throws. -/
def construct (O : ModOracle V W E S) (us : List (UserClass W)) (c : CompClass V W) :
    Option (El V W) :=
  let el : El V W :=
    { users := us, cls := c, ctorCalls := [], calls := [], attached := none, root := none,
      h := { (Host.new : Host W) with own := fieldProps us }, kids := fun _ => [] }
  match c.shadow with
  | none => some el
  | some v => (callAttach O (attachers us) v).map fun a =>
      { el with ctorCalls := [((attachers us).head?, v)], calls := a.calls, attached := a.attached,
                root := a.returned }

/-- `document.createElement(tag)`: the element of the class registered for the tag; none when the
    tag is not defined, its class is not a host class, or its constructor throws. -/
def createElement (O : ModOracle V W E S) (w : World V W S) (tag : String) : Option (El V W) := do
  let k ← getAttr tag w.registry
  let (us, _, c) ← w.host k
  construct O us c

/-- `element.shadowRoot` ([DOM](https://dom.spec.whatwg.org/#dom-element-shadowroot)): the attached
    shadow root when its mode is open, null otherwise. -/
def El.shadowRoot (el : El V W) : Option ShadowMode := publicShadowRoot el.attached

/-- The target of the instance (sec-host-connected step 10): [[ShadowRoot]] if it is not null, the
    element otherwise. -/
def El.target (el : El V W) : Place := el.root.getD .element

/-- The generation of the instance of a host. -/
def genOf (h : Host W) : Option Nat := h.inst.map (·.gen)

/-- Whether a node does not belong to the instance `g`. -/
def Node.notOf (g : Option Nat) : Node → Bool
  | .inst k => some k != g
  | .light _ => true

/-- The child nodes after the instance changed from `g` to `g'`: the nodes of a destroyed instance
    are removed (ce.lifecycle.destroy), and those of a new one are appended to the target
    (sec-host-connected step 12, ce.lifecycle.target). -/
def renderNodes (target : Place) (g g' : Option Nat) (kids : Place → List Node) (q : Place) :
    List Node :=
  if g = g' then kids q
  else
    (kids q).filter (Node.notOf g) ++
      (if q = target then (g'.map Node.inst).toList else [])

/-- An operation on an element: an operation of the host machine (attributes, properties,
    connection, microtasks, `flushSync`), or a child node that the program appends to the element
    or removes from it. -/
inductive EOp (W : Type) where
  | host (op : XOp W)
  | append (n : Nat)
  | remove (n : Nat)

/-- One operation on an element. -/
def eStep (HO : Oracle W) (el : El V W) : EOp W → Except W (El V W)
  | .host op => do
    let h' ← hstep el.cls.comp HO el.h op
    pure { el with h := h', kids := renderNodes el.target (genOf el.h) (genOf h') el.kids }
  | .append n =>
    pure { el with kids := fun q => if q = .element then el.kids q ++ [.light n] else el.kids q }
  | .remove n =>
    pure { el with kids := fun q => if q = .element then (el.kids q).erase (.light n) else el.kids q }

/-- A sequence of operations on an element. -/
def eRun (HO : Oracle W) : El V W → List (EOp W) → Except W (El V W)
  | el, [] => pure el
  | el, op :: ops => do eRun HO (← eStep HO el op) ops

/-- The members that the user classes give to the elements, as the class D of `ExtExtend.lean`: the
    prototype members of the most derived class come first. The instance fields are not in it: they
    are own properties of the element (`fieldProps`). -/
def dOf (us : List (UserClass W)) : Ext :=
  { fields := [], proto := us.flatMap UserClass.proto, statics := us.flatMap UserClass.statics }

/-- `element[name]` ([ECMA-262 OrdinaryGet](https://tc39.es/ecma262/#sec-ordinaryget)), as `lookup`
    of `ExtExtend.lean`. -/
def El.member (html : List String) (el : El V W) (name : String) : Option (Member W) :=
  lookup el.cls.comp.defs el.cls.exports html (dOf el.users) el.h name

/-- A static member of the class of the element (ce.class.extend), as `staticLookup` of
    `ExtExtend.lean`. -/
def staticOf (us : List (UserClass W)) (name : String) : Option (Option Nat) :=
  staticLookup (dOf us) name

end SvelteElements.Pkg19CustomElements01
