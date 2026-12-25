/-
  Annex D.12 (SvelteElements), package "19-custom-elements-03": the props definition, attribute
  names, value conversions and the props record of a custom element host
  (sec-props-definition, sec-createcustomelementclass, sec-propnameforattribute,
  sec-host-attribute-changed, sec-host-connected step 8, sec-hostpropset, sec-setinstanceprop).

  The host of this file extends `Host.lean` in four ways:

  * `String.prototype.toLowerCase`, which `observedAttributes` and PropNameForAttribute apply to
    every letter, is a parameter `low`. The lowercasing that the element's `setAttribute` does in an
    HTML document changes ASCII letters only and stays `CE.lower`.
  * A declared prop can be bindable (`$bindable()` in runes mode, every prop in legacy mode). The
    prop reference of a bindable prop whose key the props record has when the instance is created
    has a setter (sec-initializeprop step 2, sec-props-conventions): an assignment of the component, or
    through the accessor of the instance, writes the props record (ce.prop.record). `PHost.bound`
    is the list of these props for the current instance.
  * The mode of the component (runes or legacy) decides whether undefined selects the fallback in
    the accessor (ce.compile.accessor-fallback, ce.compile.accessor-legacy-undefined).

  In the oracle of a legacy component, `sameValue` stands for SafeEquals, the equality of the derived
  of a legacy prop (sec-createlegacyprop step 6); the theorems hold for every oracle.

  * A local assignment to a prop with `$bindable()` stores MaybeProxy of the value
    (sec-writepropreference step 3, bindable.assign.proxy); `PComp.proxy` is MaybeProxy.

  Everything else is the definitions of `Host.lean`, `Full/Class.lean` (step 9 of
  connectedCallback) and `Full/Own.lean` (assignments of the component). With `low = lower`, runes
  mode and no bindable prop the host is the one of these files (`Pkg19CustomElements03Conserv.lean`).
  The theorems are in `Pkg19CustomElements03Proofs.lean`, the executable in
  `Pkg19CustomElements03Command.lean`.
-/
import SvelteElements.ExtOwn

namespace SvelteElements.Pkg19CustomElements03

open SvelteElements SvelteElements.CE SvelteElements.CE.Full

variable {V : Type}

/-! ## Attribute names -/

/-- The attribute name of a PropDefinition Record in `observedAttributes`
    (sec-createcustomelementclass step 2, ce.class.observed-attributes): `low` is
    String.prototype.toLowerCase. -/
def observedName (low : String → String) (d : PropDef) : String := low (d.attr.getD d.name)

/-- `observedAttributes` (sec-createcustomelementclass step 2, ce.class.observed-attributes). -/
def observedL (low : String → String) (defs : List PropDef) : List String :=
  defs.map (observedName low)

/-- Step 1 of PropNameForAttribute for one record (sec-propnameforattribute): the configured
    attribute is compared as it is, the name after String.prototype.toLowerCase. -/
def matchesL (low : String → String) (d : PropDef) (a : String) : Bool :=
  match d.attr with
  | some b => decide (b = a)
  | none => decide (low d.name = a)

/-- PropNameForAttribute(host, attributeName) (sec-propnameforattribute, ce.attr.name-default,
    ce.attr.name-configured). -/
def propNameL (low : String → String) : List PropDef → String → String
  | [], a => a
  | d :: ds, a => if matchesL low d a then d.name else propNameL low ds a

/-! ## Components and hosts -/

/-- A custom element component (`CE.Comp`) with String.prototype.toLowerCase, its mode, the
    declared props that are bindable in runes mode (sec-custom-elements-conventions,
    ce.prop.record), and MaybeProxy (sec-propvalue), which gives a state proxy for an array or a
    plain object and the value itself otherwise. -/
structure PComp (V : Type) extends CE.Comp V where
  low : String → String
  runes : Bool
  bindable : List String
  proxy : V → V

/-- Whether a declared prop is bindable: with `$bindable()` in runes mode, always in legacy mode
    (ce.prop.record: "as every prop of a legacy component is"). -/
def PComp.canBind (P : PComp V) (n : String) : Bool :=
  P.isDeclared n && (!P.runes || P.bindable.contains n)

/-- A host with the bound props of its instance: those whose prop reference has a setter that
    writes the props record (sec-initializeprop step 2, ce.prop.record). -/
structure PHost (V : Type) where
  h : Host V
  bound : List String

/-- A new element of the class (sec-createcustomelementclass step 1). -/
def PHost.new : PHost V := ⟨Host.new, []⟩

/-- The declared props that are bindable and that the props record `r` has, in declaration order:
    IsBoundProp for the props record, evaluated when the instance is created
    (sec-initializeprop step 2, props.bound.state-proxy, ce.prop.record). -/
def boundAt (P : PComp V) (r : List (String × V)) : List String :=
  P.declared.filter fun n => P.canBind n && (getAttr n r).isSome

/-- The component as an instance with the bound props `b` reads its props: in legacy mode the
    initializer of a prop that the record provides is not used again (sec-createlegacyprop step 4,
    ce.compile.accessor-legacy-undefined). -/
def instComp (P : PComp V) (b : List String) : CE.Comp V :=
  { P.toComp with fallback := fun n => if !P.runes && b.contains n then none else P.fallback n }

/-- The props record of a new instance (sec-initializeprop step 4, sec-createlegacyprop step 3):
    for a bound prop whose value is undefined and that has a fallback, a runes component throws
    `props_invalid_value` and a legacy component writes the fallback back to the record. -/
def initRecord (P : PComp V) (O : Oracle V) :
    List String → List (String × V) → Except V (List (String × V))
  | [], r => pure r
  | n :: ns, r =>
    match getAttr n r, P.fallback n with
    | some v, some f =>
      if O.isUndefined v then
        if P.runes then throw (O.str "props_invalid_value") else initRecord P O ns (setAttr n f r)
      else initRecord P O ns r
    | _, _ => initRecord P O ns r

/-- SetInstanceProp (sec-setinstanceprop) on an instance with bound props. A bound prop has no
    derived of its own: the reflect effect reads the source in the props record, so a change of the
    source is a change for it. -/
def writeB (P : PComp V) (O : Oracle V) (x : PHost V) (i : Inst V) (n : String) (v : V) : PHost V :=
  let C := instComp P x.bound
  let h := writeProp C O x.h i n v
  if !O.safeEq ((getAttr n i.props).getD O.undefined) v && x.bound.contains n && C.reflectsName n then
    { x with h := { h with inst := h.inst.map fun j => { j with changed := true } } }
  else { x with h := h }

/-- attributeChangedCallback (sec-host-attribute-changed) with [[Reflecting]] false. -/
def attrChanged (P : PComp V) (O : Oracle V) (x : PHost V) (a : String) (s : Option String) :
    Except V (PHost V) := do
  let n := propNameL P.low P.defs a
  let v ← toProp O (defOf P.defs n) s
  let x := { x with h := { x.h with data := setAttr n v x.h.data } }
  match x.h.inst with
  | none => pure x
  | some i => pure (writeB P O x i n v)

/-- A change of an attribute by a program, `element.setAttribute(name, s)` for `some s` and
    `element.removeAttribute(name)` for none (DOM): the element of an HTML document lowercases the
    ASCII letters of the name, a removal of an absent attribute does nothing, and
    attributeChangedCallback is called when the name is in `observedAttributes`
    (ce.attr.change, ce.attr.change-before, ce.attr.unobserved). -/
def changeAttr (P : PComp V) (O : Oracle V) (x : PHost V) (name : String) (s : Option String) :
    Except V (PHost V) :=
  let a := lower name
  if s.isNone && (getAttr a x.h.attrs).isNone then pure x
  else
    let x := { x with h := { x.h with attrs := putAttr name s x.h.attrs } }
    if (observedL P.low P.defs).contains a then attrChanged P O x a s else pure x

/-- Flush() for the instance (sec-flush). -/
def flushP (P : PComp V) (O : Oracle V) (x : PHost V) : Except V (PHost V) := do
  let h ← CE.flush (instComp P x.bound) O x.h
  pure { x with h }

/-- `flushSync()` (sec-flush, batch.microtask). -/
def flushSyncP (P : PComp V) (O : Oracle V) (x : PHost V) : Except V (PHost V) := do
  let h ← CE.flushSync (instComp P x.bound) O x.h
  pure { x with h }

/-- The value that the accessor of a declared prop assigns (ce.compile.accessor-fallback,
    ce.compile.accessor-legacy-undefined). -/
def accV (P : PComp V) (O : Oracle V) (n : String) (v : V) : V :=
  if P.runes then accValue P.toComp O n v else v

/-- What a local assignment of `v` to the declared prop `n` stores (sec-writepropreference step 3,
    bindable.assign.proxy): MaybeProxy(v) for a prop with `$bindable()`, `v` for another one. -/
def localV (P : PComp V) (n : String) (v : V) : V :=
  if P.runes && P.bindable.contains n then P.proxy v else v

/-- WritePropReference for a bound or a local prop of the instance `i`, without scheduling
    (sec-writepropreference, sec-createlegacyprop, ce.prop.record): a bound prop is written to the
    props record, another one is assigned locally (props.reassign.local). -/
def writeRef (P : PComp V) (O : Oracle V) (x : PHost V) (i : Inst V) (n : String) (v : V) : PHost V :=
  if x.bound.contains n then writeB P O x i n v
  else { x with h := { x.h with inst := some (assignProp (instComp P x.bound) O i n (localV P n v)) } }

/-- `element[name] = v` by a program (sec-hostpropset; ce.prop.set-boolean,
    ce.prop.set-no-conversion, ce.prop.record): HostPropSet for a name of the props definition,
    an own property otherwise (ce.prop.expando). -/
def setPropP (P : PComp V) (O : Oracle V) (x : PHost V) (name : String) (v : V) :
    Except V (PHost V) :=
  match defOf P.defs name with
  | some d =>
    let v := coerce O (some d) v
    let x := { x with h := { x.h with data := setAttr name v x.h.data } }
    match x.h.inst with
    | none => pure x
    | some i =>
      if P.isDeclared name then flushSyncP P O (writeRef P O x i name (accV P O name v))
      else pure (writeB P O x i name v)
  | none => pure { x with h := { x.h with own := setAttr name v x.h.own } }

/-- An assignment `name = v` of the hosted component to its declared prop (ce.prop.record,
    props.reassign.local): the props record of a bound prop is written, the derived of another prop
    is assigned (`selfAssign`); the effects that read it run at the next flush. -/
def assignP (P : PComp V) (O : Oracle V) (x : PHost V) (name : String) (v : V) : PHost V :=
  match x.h.inst with
  | none => x
  | some i =>
    if x.bound.contains name then writeB P O x i name v
    else { x with h := selfAssign (instComp P x.bound) O x.h name (localV P name v) }

/-- `element[name]` (sec-hostpropget, ce.prop.get). -/
def getPropP (P : PComp V) (O : Oracle V) (x : PHost V) (name : String) : V :=
  CE.getProp (instComp P x.bound) O x.h name

/-- What reading `element[name]` does to the host (sec-hostpropget, sec-evaluatederived). -/
def readPropP (P : PComp V) (O : Oracle V) (x : PHost V) (name : String) : PHost V :=
  { x with h := CE.readProp (instComp P x.bound) O x.h name }

/-- Step 8 of connectedCallback (sec-host-connected, ce.lifecycle.attributes,
    ce.lifecycle.unknown-attributes). -/
def initialDataL (P : PComp V) (O : Oracle V) :
    List (String × String) → List (String × V) → Except V (List (String × V))
  | [], ds => pure ds
  | (a, s) :: as, ds =>
    let n := propNameL P.low P.defs a
    if (getAttr n ds).isSome then initialDataL P O as ds
    else do
      let v ← toProp O (defOf P.defs n) (some s)
      initialDataL P O as (setAttr n v ds)

/-- The microtask queued by connectedCallback (sec-host-connected steps 4 to 15): the attributes
    (step 8), the own properties set before an upgrade (step 9, `Full.adopt`), the props record and
    the bound props of the new instance, the reflect effect, and the pending flush. -/
def createP (P : PComp V) (O : Oracle V) (x : PHost V) : Except V (PHost V) :=
  if x.h.connected && x.h.inst.isNone then do
    let ds ← initialDataL P O x.h.attrs x.h.data
    let h := adopt O P.defs { x.h with data := ds }
    let b := boundAt P h.data
    let r ← initRecord P O b h.data
    let C := instComp P b
    let h ← CE.reflect C O { h with inst := some (Inst.mk' C O h.nextGen r), nextGen := h.nextGen + 1 }
    pure ⟨schedule h, b⟩
  else pure x

/-- Run one pending microtask (sec-custom-element-lifecycle). -/
def runTaskP (P : PComp V) (O : Oracle V) (x : PHost V) : Task → Except V (PHost V)
  | .create => createP P O x
  | .destroy => pure { x with h := destroy x.h }
  | .flush => flushP P O x

/-- Run pending microtasks in order, at most `k` of them (sec-custom-element-lifecycle). -/
def drainP (P : PComp V) (O : Oracle V) : Nat → PHost V → Except V (PHost V)
  | 0, x => pure x
  | k + 1, x =>
    match x.h.queue with
    | [] => pure x
    | t :: ts => do
      let x' ← runTaskP P O { x with h := { x.h with queue := ts } } t
      drainP P O k x'

/-- Let every pending microtask run (sec-custom-element-lifecycle). -/
def settleP (P : PComp V) (O : Oracle V) (x : PHost V) : Except V (PHost V) :=
  drainP P O (2 * x.h.queue.length + 2) x

/-- `connectedCallback` (sec-host-connected steps 1 to 3). -/
def connectP (x : PHost V) : PHost V := { x with h := connect x.h }

/-- `disconnectedCallback` (sec-host-disconnected). -/
def disconnectP (x : PHost V) : PHost V := { x with h := disconnect x.h }

/-! ## Programs -/

/-- A step of a program (sec-annex-d-elements-hosts): a change of an attribute, a property write, an
    assignment by the component, a read of a property, a connection, a disconnection, the pending
    microtasks, `flushSync()`. -/
inductive PStep (V : Type) where
  | attr (name : String) (s : Option String)
  | setProp (name : String) (v : V)
  | assign (name : String) (v : V)
  | read (name : String)
  | connect
  | disconnect
  | settle
  | flush

/-- Run a step (sec-annex-d-elements-hosts). -/
def stepP (P : PComp V) (O : Oracle V) (x : PHost V) : PStep V → Except V (PHost V)
  | .attr n s => changeAttr P O x n s
  | .setProp n v => setPropP P O x n v
  | .assign n v => pure (assignP P O x n v)
  | .read n => pure (readPropP P O x n)
  | .connect => pure (connectP x)
  | .disconnect => pure (disconnectP x)
  | .settle => settleP P O x
  | .flush => flushSyncP P O x

/-- Run a program; an exception ends it (sec-annex-d-elements-hosts). -/
def runP (P : PComp V) (O : Oracle V) : PHost V → List (PStep V) → Except V (PHost V)
  | x, [] => pure x
  | x, s :: ss => do
    let x' ← stepP P O x s
    runP P O x' ss

end SvelteElements.Pkg19CustomElements03
