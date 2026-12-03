/-
  Annex D.12 (SvelteElements): custom element hosts.

  The props definition of a custom element component (sec-props-definition), its observed
  attributes (sec-createcustomelementclass), the conversions between attribute values and prop
  values (ConvertHostValue, sec-converthostvalue), and the state machine of a host
  (sec-custom-elements-conventions) under the operations a program can perform on it: setting and
  removing attributes, setting and reading properties, connecting and disconnecting it, and
  letting microtasks run or flushing. The hosted component instance is abstracted to its props
  record, the deriveds through which it reads its declared props, and the props its DOM shows (as
  of the last flush or its creation). JavaScript values are the type `V` of the oracle
  `Oracle V`, a parameter.
  See spec/93-annex-d-formal/12-elements.md (sec-annex-d-elements-hosts).
-/
import SvelteElements.Store

namespace SvelteElements.CE

open SvelteElements

/-- The `type` of a prop of the `props` configuration (sec-props-definition). -/
inductive PType where
  | string
  | number
  | boolean
  | array
  | object
deriving DecidableEq, Repr, Inhabited

/-- A property of the `props` configuration (sec-props-definition, PropsDefinition step 2):
    its key, `attribute`, `reflect` and `type`. -/
structure ConfigProp where
  name : String
  attr : Option String
  reflect : Bool
  type : Option PType
deriving Repr, Inhabited

/-- A PropDefinition Record (sec-props-definition): [[Name]], [[Attribute]], [[Reflect]],
    [[Type]]. -/
structure PropDef where
  name : String
  attr : Option String
  reflect : Bool
  type : Option PType
deriving DecidableEq, Repr, Inhabited

/-- String.prototype.toLowerCase as the model applies it (sec-createcustomelementclass step 2,
    sec-propnameforattribute); `String.toLower` lowercases ASCII letters only
    (sec-annex-d-elements-simplifications). -/
def lower (s : String) : String := s.toLower

/-- PropsDefinition(component, configuration) (sec-props-definition): the props of the
    configuration in source order, with the type `"Boolean"` inferred for a prop without type whose
    name is bound to a Boolean literal (`boolBinding`, step 2.c, ce.compile.boolean-inference),
    then the declared props that the configuration does not list, without type
    (ce.compile.no-inference-unlisted). -/
def propsDefinition (config : List ConfigProp) (declared : List String)
    (boolBinding : String → Bool) : List PropDef :=
  let d1 := config.map fun p =>
    { name := p.name, attr := p.attr, reflect := p.reflect,
      type := match p.type with
        | some t => some t
        | none => if boolBinding p.name then some .boolean else none : PropDef }
  d1 ++ (declared.filter fun n => !(d1.any (·.name == n))).map fun n =>
    { name := n, attr := none, reflect := false, type := none }

/-- The attribute name of a PropDefinition Record, as `observedAttributes` lists it
    (sec-createcustomelementclass step 2, ce.class.observed-attributes). -/
def PropDef.observed (d : PropDef) : String := lower (d.attr.getD d.name)

/-- `observedAttributes` (sec-createcustomelementclass step 2, ce.class.observed-attributes). -/
def observed (defs : List PropDef) : List String := defs.map PropDef.observed

/-- Step 1 of PropNameForAttribute for one record (sec-propnameforattribute). -/
def PropDef.matches (d : PropDef) (a : String) : Bool :=
  match d.attr with
  | some at_ => decide (at_ = a)
  | none => decide (lower d.name = a)

/-- PropNameForAttribute(host, attributeName) (sec-propnameforattribute, ce.attr.name-default,
    ce.attr.name-configured). -/
def propNameForAttr : List PropDef → String → String
  | [], a => a
  | d :: ds, a => if d.matches a then d.name else propNameForAttr ds a

/-- The Record of the definition named `name`, if any (sec-hostpropset step 1). -/
def defOf (defs : List PropDef) (name : String) : Option PropDef := defs.find? (·.name == name)

/-! ## Values -/

/-- The JavaScript values and operations that custom element hosts use (sec-converthostvalue,
    sec-hostpropset, sec-createreflecteffect), for an abstract type `V` of values. Everything that
    can throw returns `Except V`.

* `undefined`, `null`, `bool b`, `str s`: values;
* `asBool v`: `some b` when Type(v) is Boolean; `isUndefined`, `isNullish`;
* `toNumber s`: ToNumber of a String (sec-converthostvalue step 6);
* `toString v`: ToString, as `setAttribute` applies it (step v of sec-createreflecteffect);
* `jsonParse`, `jsonStringify`: JSON.parse and JSON.stringify (none: undefined);
* `sameValue`: StrictEquals (sec-strictequals), the equality of the derived through which the
  component and its accessors read a declared prop (`===` in runes mode): a re-evaluation or an
  assignment that gives an equal value is not a change (sec-reactivity-equality,
  sec-assignderived step 3);
* `safeEq`: SafeEquals (sec-safeequals), the equality of the sources of the props record of an
  instance (sec-setinstanceprop): writing a value equal to the current one is not a change and
  schedules nothing (see sec-annex-d-elements-findings). -/
structure Oracle (V : Type) where
  undefined : V
  null : V
  bool : Bool → V
  str : String → V
  asBool : V → Option Bool
  isUndefined : V → Bool
  isNullish : V → Bool
  toNumber : String → V
  toString : V → Except V String
  jsonParse : String → Except V V
  jsonStringify : V → Except V (Option String)
  sameValue : V → V → Bool
  safeEq : V → V → Bool

variable {V : Type}

/-- ConvertHostValue(d, value, toProp) for an attribute value, a String or null after removal
    (sec-converthostvalue steps 1, 2, 5 to 7; ce.attr.type-string, ce.attr.type-number,
    ce.attr.type-boolean, ce.attr.type-json). -/
def toProp (O : Oracle V) (d : Option PropDef) (a : Option String) : Except V V :=
  match d.bind (·.type) with
  | some .boolean => pure (O.bool a.isSome)
  | some .object | some .array =>
    match a with
    | none => pure O.null
    | some "" => pure (O.str "")
    | some s => O.jsonParse s
  | some .number =>
    match a with
    | none => pure O.null
    | some s => pure (O.toNumber s)
  | _ => pure (a.elim O.null O.str)

/-- ConvertHostValue(d, value, none): step 1, the Boolean coercion (sec-converthostvalue,
    sec-hostpropset step 2, ce.prop.set-boolean, ce.prop.set-no-conversion). -/
def coerce (O : Oracle V) (d : Option PropDef) (v : V) : V :=
  if (d.bind (·.type)) = some .boolean && (O.asBool v).isNone then O.bool (!O.isNullish v) else v

/-- ConvertHostValue(d, value, toAttribute) followed by the attribute write of
    sec-createreflecteffect step v: the attribute value written (`some`), or none when the
    attribute is removed (ce.reflect.remove, ce.reflect.boolean, ce.reflect.json,
    ce.reflect.plain). -/
def toAttr (O : Oracle V) (d : PropDef) (v : V) : Except V (Option String) :=
  match d.type with
  | some .boolean =>
    let b := (O.asBool v).getD (!O.isNullish v)
    pure (if b then some "" else none)
  | some .object | some .array =>
    if O.isNullish v then pure none else O.jsonStringify v
  | _ => if O.isNullish v then pure none else (O.toString v).map some

/-! ## Hosts -/

/-- A custom element component as its class sees it (sec-createcustomelementclass): its props
    definition, its declared props (the props with an accessor on the instance,
    ce.compile.accessors), and the fallback value of each declared prop
    (ce.compile.accessor-fallback). -/
structure Comp (V : Type) where
  defs : List PropDef
  declared : List String
  fallback : String → Option V

/-- Whether a name is a declared prop (sec-custom-element-compilation-static). -/
def Comp.isDeclared (C : Comp V) (name : String) : Bool := C.declared.contains name

/-- Whether a record is a reflected declared prop: CreateReflectEffect writes exactly these
    (sec-createreflecteffect step b.i, ce.reflect.declared-only). -/
def Comp.reflects (C : Comp V) (d : PropDef) : Bool := d.reflect && C.isDeclared d.name

/-- A pending microtask of a host (sec-custom-element-lifecycle): the instance creation queued by
    `connectedCallback` (step 3), the destruction queued by `disconnectedCallback` (step 2), and
    the microtask flush scheduled by a write to the props record (sec-setinstanceprop,
    sec-microtask-flush). -/
inductive Task where
  | create
  | destroy
  | flush
deriving DecidableEq, Repr

/-- The hosted component instance (sec-custom-elements-conventions): its generation (a new
    number for each creation); its props record (`props`, written by SetInstanceProp,
    sec-setinstanceprop); for each declared prop, the value its derived holds (`cache`: the
    component and the accessors read a declared prop through a derived, sec-propvalue,
    ce.compile.accessors) and whether a value the derived read changed since it was last
    evaluated or assigned (`stale`, sec-assignderived, props.reassign.parent-wins); the values its
    DOM shows (`shown`: the values of the declared props and the other props, as of its creation
    or of the last flush); whether the derived of a reflected declared prop changed since the
    reflect effect last ran (`changed`, sec-createreflecteffect step 1); and whether a source of
    the props record that is not a declared prop changed since the DOM last showed them
    (`restChanged`). -/
structure Inst (V : Type) where
  gen : Nat
  props : List (String × V)
  cache : List (String × V)
  stale : List String
  shown : List (String × V)
  changed : Bool
  restChanged : Bool

/-- A host (sec-custom-elements-conventions): the attributes of the element, [[Data]], the own
    properties that are not props (ce.prop.expando), [[Instance]], [[Connected]], the pending
    microtasks, and the generation of the next instance. -/
structure Host (V : Type) where
  attrs : List (String × String)
  data : List (String × V)
  own : List (String × V)
  inst : Option (Inst V)
  connected : Bool
  queue : List Task
  nextGen : Nat

/-- A new element of a custom element class, created after the class was defined
    (sec-createcustomelementclass step 1): no attributes, no instance, not connected. -/
def Host.new : Host V :=
  { attrs := [], data := [], own := [], inst := none, connected := false, queue := [],
    nextGen := 0 }

/-- The value of a declared prop computed from a props record: the value, or its fallback when
    it is undefined or absent (sec-propvalue, ce.compile.accessor-fallback,
    props.fallback.undefined). -/
def instGet (C : Comp V) (O : Oracle V) (props : List (String × V)) (name : String) : V :=
  match getAttr name props with
  | some v => if O.isUndefined v then (C.fallback name).getD v else v
  | none => (C.fallback name).getD O.undefined

/-- The current value of a declared prop of the instance, what a read of its derived returns
    (sec-assignderived, props.reassign.local, props.reassign.parent-wins): the value computed from
    the props record when a value the derived read changed since it was last evaluated or
    assigned, the value it holds otherwise. -/
def cur (C : Comp V) (O : Oracle V) (i : Inst V) (name : String) : V :=
  if i.stale.contains name then instGet C O i.props name
  else (getAttr name i.cache).getD (instGet C O i.props name)

/-- Whether a name is the name of a reflected declared prop (sec-createreflecteffect step b.i). -/
def Comp.reflectsName (C : Comp V) (name : String) : Bool :=
  C.defs.any fun d => d.name == name && C.reflects d

/-- A read of the derived of a declared prop (sec-evaluatederived): when a value it read
    changed, it is evaluated again; a value that is not equal (StrictEquals) to the one it held
    is a change, which the reflect effect sees when the prop is reflected. The derived keeps the
    new value in either case (sec-annex-d-elements-simplifications). -/
def evalProp (C : Comp V) (O : Oracle V) (i : Inst V) (name : String) : Inst V :=
  if i.stale.contains name then
    let nv := instGet C O i.props name
    let ch := match getAttr name i.cache with
      | some ov => !O.sameValue ov nv
      | none => true
    { i with cache := setAttr name nv i.cache, stale := i.stale.filter (· != name),
             changed := i.changed || (ch && C.reflectsName name) }
  else i

/-- Reads of the derived of every declared prop, in order (the template of the instance reads
    them at a flush). -/
def evalAll (C : Comp V) (O : Oracle V) (i : Inst V) : List String → Inst V
  | [] => i
  | n :: ns => evalAll C O (evalProp C O i n) ns

/-- What the DOM of the instance shows when its effects run (sec-flush): the current values of
    the declared props, and the other props of the props record when one of their sources changed
    (the effects that show them run again only then, sec-scheduleeffect), the values shown before
    otherwise. -/
def snapshot (C : Comp V) (O : Oracle V) (i : Inst V) : List (String × V) :=
  C.declared.foldr (fun n acc => setAttr n (cur C O i n) acc)
    (if i.restChanged then i.props else i.shown)

/-- The value an accessor assigns for a value set through it: the fallback value for undefined
    (ce.compile.accessor-fallback). -/
def accValue (C : Comp V) (O : Oracle V) (name : String) (v : V) : V :=
  if O.isUndefined v then (C.fallback name).getD v else v

/-- AssignDerived(d, value) for the derived of a declared prop, through the accessor of the
    instance (sec-assignderived, ce.compile.accessor-sync, props.reassign.local): the derived is
    evaluated when a value it read changed (step 2); an assignment of a StrictEquals-equal value
    changes nothing (step 3); otherwise the derived holds the value, which is a change (step 4). -/
def assignProp (C : Comp V) (O : Oracle V) (i : Inst V) (name : String) (v : V) : Inst V :=
  let i := evalProp C O i name
  let same := match getAttr name i.cache with
    | some ov => O.sameValue v ov
    | none => false
  if same then i
  else { i with cache := setAttr name v i.cache, stale := i.stale.filter (· != name),
                changed := i.changed || C.reflectsName name }

/-- Schedule the microtask flush, unless one is pending (batch.microtask). -/
def schedule (h : Host V) : Host V :=
  if h.queue.contains .flush then h else { h with queue := h.queue ++ [.flush] }

/-- SetInstanceProp(instance, name, value) (sec-setinstanceprop): the props record gets the
    value; when that is a change of its source (SafeEquals), the derived of a declared prop of
    that name is out of date and the microtask flush is scheduled (batch.microtask). -/
def writeProp (C : Comp V) (O : Oracle V) (h : Host V) (i : Inst V) (name : String) (v : V) :
    Host V :=
  let changes := !O.safeEq ((getAttr name i.props).getD O.undefined) v
  let i' := { i with props := setAttr name v i.props,
                     stale := if changes && C.isDeclared name then name :: i.stale else i.stale,
                     restChanged := i.restChanged || (changes && !C.isDeclared name) }
  let h := { h with inst := some i' }
  if changes then schedule h else h

/-- Write or remove an attribute of the element without callbacks (sec-createreflecteffect
    step v; the element lowercases the name, as `setAttribute` does in an HTML document). -/
def putAttr (name : String) (a : Option String) (as : List (String × String)) :
    List (String × String) :=
  match a with
  | some s => setAttr (lower name) s as
  | none => remAttr (lower name) as

/-- The loop of the reflect effect (sec-createreflecteffect step b) over the records `ds`, reading
    the instance values with `get`: for each reflected declared prop, [[Data]] gets the instance
    value (step ii) and the attribute is written or removed (steps iii to v). [[Reflecting]] is
    true throughout, so these writes do not call attributeChangedCallback (ce.reflect.no-feedback). -/
def reflectL (C : Comp V) (O : Oracle V) (get : String → V) :
    List PropDef → List (String × String) → List (String × V) →
      Except V (List (String × String) × List (String × V))
  | [], as, ds => pure (as, ds)
  | d :: rest, as, ds =>
    if C.reflects d then do
      let v := get d.name
      let a ← toAttr O d v
      reflectL C O get rest (putAttr (d.attr.getD d.name) a as) (setAttr d.name v ds)
    else reflectL C O get rest as ds

/-- A run of the reflect effect (sec-createreflecteffect): it reads the derived of every
    reflected declared prop, writes the attributes, and has seen every change. -/
def reflect (C : Comp V) (O : Oracle V) (h : Host V) : Except V (Host V) :=
  match h.inst with
  | none => pure h
  | some i => do
    let (as, ds) ← reflectL C O (cur C O i) C.defs h.attrs h.data
    let i' := evalAll C O i ((C.defs.filter C.reflects).map PropDef.name)
    pure { h with attrs := as, data := ds, inst := some { i' with changed := false } }

/-- Flush() for the instance (sec-flush): the template reads every declared prop, its DOM shows
    the current values, and the reflect effect runs again if the derived of a reflected prop
    changed since it last ran (sec-createreflecteffect step 1). -/
def flush (C : Comp V) (O : Oracle V) (h : Host V) : Except V (Host V) :=
  match h.inst with
  | none => pure h
  | some i =>
    let i1 := evalAll C O i C.declared
    let h' := { h with inst := some { i1 with shown := snapshot C O i1, restChanged := false } }
    if i1.changed then reflect C O h' else pure h'

/-- `flushSync()` (sec-flush, batch.microtask): the pending batch is flushed now, so the microtask
    queued for it finds nothing to flush; a later write queues a new one. -/
def flushSync (C : Comp V) (O : Oracle V) (h : Host V) : Except V (Host V) :=
  flush C O { h with queue := h.queue.filter (· != .flush) }

/-- attributeChangedCallback(attributeName, oldValue, newValue) (sec-host-attribute-changed),
    called with [[Reflecting]] false: [[Data]] gets the converted value, and the instance, if any,
    gets it through SetInstanceProp. -/
def attributeChanged (C : Comp V) (O : Oracle V) (h : Host V) (name : String) (a : Option String) :
    Except V (Host V) := do
  let pn := propNameForAttr C.defs name
  let v ← toProp O (defOf C.defs pn) a
  let h := { h with data := setAttr pn v h.data }
  match h.inst with
  | none => pure h
  | some i => pure (writeProp C O h i pn v)

/-- `element.setAttribute(name, value)` by a program (DOM; ce.attr.change, ce.attr.change-before,
    ce.attr.unobserved): the attribute is set, and attributeChangedCallback is called when the
    name is observed. -/
def setAttribute (C : Comp V) (O : Oracle V) (h : Host V) (name s : String) : Except V (Host V) :=
  let n := lower name
  let h := { h with attrs := setAttr n s h.attrs }
  if (observed C.defs).contains n then attributeChanged C O h n (some s) else pure h

/-- `element.removeAttribute(name)` by a program (DOM; ce.attr.change): when the attribute is
    present, it is removed, and attributeChangedCallback is called with null when it is
    observed. -/
def removeAttribute (C : Comp V) (O : Oracle V) (h : Host V) (name : String) : Except V (Host V) :=
  let n := lower name
  if (getAttr n h.attrs).isSome then
    let h := { h with attrs := remAttr n h.attrs }
    if (observed C.defs).contains n then attributeChanged C O h n none else pure h
  else pure h

/-- `element[name] = v` by a program: HostPropSet for a name of the props definition
    (sec-hostpropset; ce.prop.set-before, ce.prop.set-sync, ce.prop.set-undeclared,
    ce.prop.set-boolean, ce.prop.set-no-conversion), and an own property otherwise
    (ce.prop.expando). Setting a declared prop of an existing instance assigns its derived through
    the accessor, which then flushes (ce.compile.accessor-sync); another prop of the definition is
    set with SetInstanceProp. -/
def setProp (C : Comp V) (O : Oracle V) (h : Host V) (name : String) (v : V) : Except V (Host V) :=
  match defOf C.defs name with
  | some d =>
    let v := coerce O (some d) v
    let h := { h with data := setAttr name v h.data }
    match h.inst with
    | none => pure h
    | some i =>
      if C.isDeclared name then
        flushSync C O { h with inst := some (assignProp C O i name (accValue C O name v)) }
      else pure (writeProp C O h i name v)
  | none => pure { h with own := setAttr name v h.own }

/-- `element[name]` read by a program: HostPropGet for a name of the props definition
    (sec-hostpropget, ce.prop.get), and an own property otherwise (ce.prop.expando). -/
def getProp (C : Comp V) (O : Oracle V) (h : Host V) (name : String) : V :=
  match defOf C.defs name with
  | some _ =>
    match h.inst with
    | some i => if C.isDeclared name then cur C O i name
      else (getAttr name h.data).getD O.undefined
    | none => (getAttr name h.data).getD O.undefined
  | none => (getAttr name h.own).getD O.undefined

/-- What reading `element[name]` does to the host besides returning `getProp`: reading a declared
    prop of an instance reads its derived (sec-hostpropget, sec-evaluatederived). -/
def readProp (C : Comp V) (O : Oracle V) (h : Host V) (name : String) : Host V :=
  match defOf C.defs name, h.inst with
  | some _, some i => if C.isDeclared name then { h with inst := some (evalProp C O i name) } else h
  | _, _ => h

/-- `connectedCallback` (sec-host-connected steps 1 to 3, ce.lifecycle.deferred). -/
def connect (h : Host V) : Host V :=
  let h := { h with connected := true }
  if h.inst.isSome then h else { h with queue := h.queue ++ [.create] }

/-- `disconnectedCallback` (sec-host-disconnected steps 1 and 2). -/
def disconnect (h : Host V) : Host V :=
  { h with connected := false, queue := h.queue ++ [.destroy] }

/-- Step 8 of connectedCallback (sec-host-connected, ce.lifecycle.attributes,
    ce.lifecycle.unknown-attributes): each attribute provides the prop named by
    PropNameForAttribute, converted, unless a value is already stored for it. -/
def initialData (C : Comp V) (O : Oracle V) :
    List (String × String) → List (String × V) → Except V (List (String × V))
  | [], ds => pure ds
  | (a, s) :: as, ds =>
    let pn := propNameForAttr C.defs a
    if (getAttr pn ds).isSome then initialData C O as ds
    else do
      let v ← toProp O (defOf C.defs pn) (some s)
      initialData C O as (setAttr pn v ds)

/-- A new instance with the props record `ds` (sec-host-connected step 13): the derived of each
    declared prop holds the value computed from it, and its DOM shows them. -/
def Inst.mk' (C : Comp V) (O : Oracle V) (gen : Nat) (ds : List (String × V)) : Inst V :=
  let i : Inst V := { gen, props := ds, cache := C.declared.map (fun n => (n, instGet C O ds n)),
                      stale := [], shown := [], changed := false, restChanged := true }
  { i with shown := snapshot C O i, restChanged := false }

/-- The microtask queued by connectedCallback (sec-host-connected steps 4 to 15;
    ce.lifecycle.not-connected, ce.lifecycle.attributes, ce.lifecycle.no-flush,
    ce.reflect.initial): when the element is still connected and has no instance, the instance is
    created with the stored values and the attributes, the reflect effect runs once, and the
    effects of the instance wait for the next flush. -/
def create (C : Comp V) (O : Oracle V) (h : Host V) : Except V (Host V) :=
  if h.connected && h.inst.isNone then do
    let ds ← initialData C O h.attrs h.data
    let h := { h with data := ds, inst := some (Inst.mk' C O h.nextGen ds),
                      nextGen := h.nextGen + 1 }
    let h ← reflect C O h
    pure (schedule h)
  else pure h

/-- The microtask queued by disconnectedCallback (sec-host-disconnected step 2,
    ce.lifecycle.destroy, ce.lifecycle.move). -/
def destroy (h : Host V) : Host V :=
  if !h.connected && h.inst.isSome then { h with inst := none } else h

/-- Run one pending microtask (sec-custom-element-lifecycle). -/
def runTask (C : Comp V) (O : Oracle V) (h : Host V) : Task → Except V (Host V)
  | .create => create C O h
  | .destroy => pure (destroy h)
  | .flush => flush C O h

/-- Run pending microtasks in order, at most `k` of them (sec-custom-element-lifecycle). -/
def drain (C : Comp V) (O : Oracle V) : Nat → Host V → Except V (Host V)
  | 0, h => pure h
  | k + 1, h =>
    match h.queue with
    | [] => pure h
    | t :: ts => do
      let h' ← runTask C O { h with queue := ts } t
      drain C O k h'

/-- Let every pending microtask run (a creation can schedule one flush, so twice the length of
    the queue suffices). -/
def settle (C : Comp V) (O : Oracle V) (h : Host V) : Except V (Host V) :=
  drain C O (2 * h.queue.length + 2) h

end SvelteElements.CE
