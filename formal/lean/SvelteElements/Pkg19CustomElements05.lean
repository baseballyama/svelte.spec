/-
  Annex D.12 (SvelteElements), package "19-custom-elements-05": the interface of an instance of a
  custom element component (sec-custom-element-accessors, sec-createcustomelementclass step 5,
  sec-hostpropget, sec-hostpropset).

  The instance is that of `Pkg19CustomElements03.lean`. This file adds

  * the objects through which a program reaches it, as lists of property descriptors that the
    evaluation of an object literal or `Object.defineProperty` builds: the object that `mount` and
    `hydrate` return (`returned`), which a host keeps as [[Instance]], and the prototype of the
    element class (`proto`); a read and a write look the property up there;
  * the effects of the instance: `$effect` callbacks, and the reactive statements of a legacy
    component, each with the declared props it reads. A log has every run with the values it saw. An
    effect runs at a flush when it never ran or when a prop it reads has changed since: every change
    of the derived or of the source of a prop gives the prop a new version (`ver`);
  * the exports, whose values the component can change;
  * a mounted instance (`mountE`), without a host: the same record, of which only the instance, its
    bound props and the queue are used. Its component has no reflect effect (`EComp.bare`).

  A program (`EStep`) has every operation of `Pkg19CustomElements03.lean`, one pending microtask at a
  time, and writes through the object of the instance. The theorems are in
  `Pkg19CustomElements05Effects.lean` and `Pkg19CustomElements05Reqs.lean`, component events in
  `Pkg19CustomElements05Events.lean`, the executable in `Pkg19CustomElements05Command.lean`.
-/
import SvelteElements.Pkg19CustomElements04Create

namespace SvelteElements.Pkg19CustomElements05

open SvelteElements SvelteElements.CE SvelteElements.CE.Full SvelteElements.CE.Ext
open SvelteElements.Pkg19CustomElements03 SvelteElements.Pkg19CustomElements04

variable {V : Type}

/-! ## Components -/

/-- An effect of the instance: the names of the props it reads, and whether it first runs when the
    instance is created (a reactive statement `$:`, `$effect.pre`) or at the first flush
    (`$effect`, ce.lifecycle.no-flush). At a flush the effects of the first kind run first. -/
structure Eff where
  reads : List String
  eager : Bool
deriving Repr

/-- An export of the component: a variable that the component can assign (`var`, with its initial
    value, which can depend on the props record; `settable` when the object of the instance has a
    setter for it), or a declared prop under another name (`export { a as b }`). -/
inductive Export (V : Type) where
  | var (init : List (String × V) → V) (settable : Bool)
  | prop (name : String)

/-- A component (`PComp`) with its effects and exports, whether it is a custom element component
    (sec-custom-element-compilation-static), and the `accessors` option, which has an effect in legacy
    mode only. -/
structure EComp (V : Type) extends PComp V where
  effects : List Eff
  exports : List (String × Export V)
  custom : Bool
  accessorsOption : Bool

/-- Whether the instances have accessors for the declared props (ce.compile.accessors): in runes mode
    only those of a custom element component. -/
def EComp.hasAccessors (K : EComp V) : Bool := K.custom || (!K.runes && K.accessorsOption)

/-- The component of a mounted instance: no host, hence no props definition and no reflect effect
    (sec-host-connected step 15 is done by a host only). -/
def EComp.bare (K : EComp V) : EComp V := { K with defs := [] }

/-! ## Property descriptors -/

/-- The code of a getter or setter. -/
inductive Code where
  /-- of a declared prop: the getter reads the prop; the setter assigns it and performs Flush() -/
  | prop (name : String)
  /-- of an export of the component -/
  | export (name : String)
  /-- of the element class for a prop of the definition: HostPropGet and HostPropSet -/
  | host (name : String)
  /-- of the element class for an export (sec-createcustomelementclass step 5.b) -/
  | hostExport (name : String)
deriving DecidableEq, Repr

/-- An own property of an object: an accessor property, enumerable or not. -/
structure Desc where
  get : Option Code
  set : Option Code
  enumerable : Bool
deriving DecidableEq, Repr

/-- An object: its own properties in order. -/
abbrev Obj := List (String × Desc)

/-- A member of an object literal: `get n() {...}` or `set n(v) {...}` (ECMA-262, runtime semantics of
    MethodDefinition). -/
inductive Member where
  | get (name : String) (c : Code)
  | set (name : String) (c : Code)
deriving Repr

/-- The evaluation of a member of an object literal: the property becomes an enumerable accessor
    property; the other half of an accessor pair that it already has is kept
    (ECMA-262 ValidateAndApplyPropertyDescriptor). -/
def defMember (o : Obj) : Member → Obj
  | .get n c => setAttr n ⟨some c, (getAttr n o).bind (·.set), true⟩ o
  | .set n c => setAttr n ⟨(getAttr n o).bind (·.get), some c, true⟩ o

/-- The members of one export: a getter, and a setter when the object has one. -/
def exportMembers (e : String × Export V) : List Member :=
  match e.2 with
  | .var _ true => [.get e.1 (.export e.1), .set e.1 (.export e.1)]
  | .var _ false => [.get e.1 (.export e.1)]
  | .prop _ => [.get e.1 (.export e.1), .set e.1 (.export e.1)]

/-- The members of the accessor of one declared prop (sec-custom-element-accessors). -/
def propMembers (n : String) : List Member := [.get n (.prop n), .set n (.prop n)]

/-- The object that `mount` and `hydrate` return, and that a host keeps as [[Instance]]: the exports,
    then an accessor for each declared prop when the component has them (ce.compile.accessors). -/
def returned (K : EComp V) : Obj :=
  (K.exports.flatMap exportMembers ++
    if K.hasAccessors then K.declared.flatMap propMembers else []).foldl defMember []

/-- The prototype of the element class (sec-createcustomelementclass steps 4 and 5): an accessor for
    each prop of the definition, and a getter for each export that is not one of them
    (`Object.defineProperty` with a getter only: no setter, not enumerable). -/
def proto (K : EComp V) : Obj :=
  (K.exports.filter fun e => (defOf K.defs e.1).isNone).foldl
    (fun o e => setAttr e.1 ⟨some (.hostExport e.1), none, false⟩ o)
    (K.defs.foldl (fun o d => setAttr d.name ⟨some (.host d.name), some (.host d.name), false⟩ o) [])

/-! ## States -/

/-- A run of an effect: which one, of which instance (its generation), and for each declared prop it
    reads the version of the prop and the value it saw. -/
structure Run (V : Type) where
  eff : Nat
  gen : Nat
  saw : List (String × Nat × V)

/-- An instance with its host (or without: `mountE`), the version of each prop, the runs of the
    effects (the last one first), and the values of the exported variables. -/
structure ESt (V : Type) where
  x : PHost V
  ver : List (String × Nat)
  log : List (Run V)
  exps : List (String × V)

/-- A new element of the class (sec-createcustomelementclass step 1). -/
def ESt.new : ESt V := ⟨PHost.new, [], [], []⟩

/-- The version of a prop. -/
def verOf (ver : List (String × Nat)) (n : String) : Nat := (getAttr n ver).getD 0

/-- A change of each of the props `ns`. -/
def bump (ns : List String) (ver : List (String × Nat)) : List (String × Nat) :=
  ns.foldl (fun r n => setAttr n (verOf r n + 1) r) ver

/-- The current value of a declared prop in the instance `i` (sec-propvalue). -/
def valOf (K : EComp V) (O : Oracle V) (bound : List String) (i : Inst V) (n : String) : V :=
  cur (instComp K.toPComp bound) O i n

/-! ## Effects -/

/-- The declared props that an effect reads. -/
def EComp.deps (K : EComp V) (e : Eff) : List String := e.reads.filter K.isDeclared

/-- The effects in the order in which a flush runs them. -/
def EComp.order (K : EComp V) : List Nat :=
  ((List.range K.effects.length).filter fun k => (K.effects[k]?).any (·.eager)) ++
    (List.range K.effects.length).filter fun k => !(K.effects[k]?).any (·.eager)

/-- The last run of the effect `k` of the instance `g`. -/
def lastRun (log : List (Run V)) (k g : Nat) : Option (Run V) :=
  log.find? fun r => r.eff == k && r.gen == g

/-- Whether an effect runs at a flush: it never ran, or a prop it reads has another version than the
    one it saw (sec-scheduleeffect). -/
def due (K : EComp V) (ver : List (String × Nat)) (log : List (Run V)) (g k : Nat) : Bool :=
  match K.effects[k]? with
  | none => false
  | some e =>
    match lastRun log k g with
    | none => true
    | some r => (K.deps e).any fun d => (getAttr d r.saw).map (·.1) != some (verOf ver d)

/-- The run of the effect `k` now. -/
def runOf (K : EComp V) (O : Oracle V) (bound : List String) (i : Inst V)
    (ver : List (String × Nat)) (k : Nat) : Run V :=
  ⟨k, i.gen, ((K.effects[k]?).elim [] K.deps).map fun d => (d, verOf ver d, valOf K O bound i d)⟩

/-- The runs of the effects of `ks` that are due, in order. -/
def runsOf (K : EComp V) (O : Oracle V) (bound : List String) (i : Inst V)
    (ver : List (String × Nat)) (log : List (Run V)) (ks : List Nat) : List (Run V) :=
  (ks.filter (due K ver log i.gen)).map (runOf K O bound i ver)

/-- Whether the evaluation of the derived of a prop is a change (`evalProp`, sec-evaluatederived). -/
def evalBump (C : CE.Comp V) (O : Oracle V) (i : Inst V) (n : String) : Bool :=
  i.stale.contains n && (match getAttr n i.cache with
    | some ov => !O.sameValue ov (instGet C O i.props n)
    | none => true)

/-- Flush() with the effects of the instance (sec-flush): the deriveds of the declared props are
    evaluated, the DOM and the reflected attributes are updated (`flushP`), and the effects that are
    due run once each. -/
def flushE (K : EComp V) (O : Oracle V) (z : ESt V) : Except V (ESt V) := do
  let y ← flushP K.toPComp O z.x
  match z.x.h.inst with
  | none => pure { z with x := y }
  | some i =>
    let ver := bump (K.declared.filter (evalBump (instComp K.toPComp z.x.bound) O i)) z.ver
    let log := (runsOf K O z.x.bound i ver z.log K.order).reverse ++ z.log
    pure { z with x := y, ver := ver, log := log }

/-- `flushSync()` (sec-flush, batch.microtask): the microtask flush that is queued has nothing left to
    flush. -/
def flushSyncE (K : EComp V) (O : Oracle V) (z : ESt V) : Except V (ESt V) :=
  flushE K O { z with x := { z.x with h := { z.x.h with
    queue := z.x.h.queue.filter (· != .flush) } } }

/-! ## Writes -/

/-- Whether a write of `v` to a bound prop is a change of its source in the props record
    (sec-setinstanceprop). -/
def recBump (O : Oracle V) (bound : List String) (i : Inst V) (n : String) (v : V) : Bool :=
  bound.contains n && !O.safeEq ((getAttr n i.props).getD O.undefined) v

/-- Whether an assignment of `v` to a declared prop is a change (sec-writepropreference): of its source
    for a bound prop, of its derived for another one (sec-assignderived step 3). -/
def refBump (P : PComp V) (O : Oracle V) (bound : List String) (i : Inst V) (n : String) (v : V) :
    Bool :=
  if bound.contains n then recBump O bound i n v
  else evalBump (instComp P bound) O i n || !assignSame (instComp P bound) O i n (localV P n v)

/-- The changes of one write. -/
def one (b : Bool) (n : String) : List String := if b then [n] else []

/-- The setter of the accessor of a declared prop (sec-custom-element-accessors,
    ce.compile.accessor-sync): the prop is assigned (the fallback for undefined in runes mode, `accV`),
    and Flush() is performed. -/
def accessE (K : EComp V) (O : Oracle V) (z : ESt V) (n : String) (v : V) : Except V (ESt V) :=
  match z.x.h.inst with
  | none => pure z
  | some i =>
    let w := accV K.toPComp O n v
    flushSyncE K O { z with x := writeRef K.toPComp O z.x i n w,
                            ver := bump (one (refBump K.toPComp O z.x.bound i n w) n) z.ver }

/-- An assignment of the component to a declared prop (props.reassign.local, ce.prop.record): the
    effects that read it run at the next flush. -/
def assignE (K : EComp V) (O : Oracle V) (z : ESt V) (n : String) (v : V) : ESt V :=
  match z.x.h.inst with
  | none => z
  | some i => if K.isDeclared n then
      { z with x := assignP K.toPComp O z.x n v,
               ver := bump (one (refBump K.toPComp O z.x.bound i n v) n) z.ver }
    else z

/-- SetInstanceProp (sec-setinstanceprop), and a write of the parent to a state proxy that it passed
    as the props of a mounted instance. -/
def recordE (K : EComp V) (O : Oracle V) (z : ESt V) (n : String) (v : V) : ESt V :=
  match z.x.h.inst with
  | none => z
  | some i => { z with x := writeB K.toPComp O z.x i n v,
                       ver := bump (one (recBump O z.x.bound i n v) n) z.ver }

/-- An assignment of the component to an exported variable. -/
def setExportE (z : ESt V) (e : String) (v : V) : ESt V :=
  if z.x.h.inst.isSome then { z with exps := setAttr e v z.exps } else z

/-- A read of the derived of a declared prop (sec-evaluatederived). -/
def readE (K : EComp V) (O : Oracle V) (z : ESt V) (n : String) : ESt V :=
  match z.x.h.inst with
  | none => z
  | some i =>
    let C := instComp K.toPComp z.x.bound
    { z with x := { z.x with h := { z.x.h with inst := some (evalProp C O i n) } },
             ver := bump (one (evalBump C O i n) n) z.ver }

/-! ## The object of the instance -/

/-- The value of an export. -/
def exportVal (K : EComp V) (O : Oracle V) (z : ESt V) (i : Inst V) (e : String) : V :=
  match getAttr e K.exports with
  | some (.prop n) => valOf K O z.x.bound i n
  | _ => (getAttr e z.exps).getD O.undefined

/-- `obj[n]` for the object `obj` of the instance: undefined when it has no such property. -/
def getObj (K : EComp V) (O : Oracle V) (z : ESt V) (n : String) : V :=
  match z.x.h.inst, (getAttr n (returned K)).bind (·.get) with
  | some i, some (.prop m) => valOf K O z.x.bound i m
  | some i, some (.export e) => exportVal K O z i e
  | _, _ => O.undefined

/-- `obj[n] = v` for the object `obj` of the instance: its setter is called; without a setter nothing
    happens (in strict mode code a TypeError is thrown). -/
def setObj (K : EComp V) (O : Oracle V) (z : ESt V) (n : String) (v : V) : Except V (ESt V) :=
  match (getAttr n (returned K)).bind (·.set) with
  | some (.prop m) => accessE K O z m v
  | some (.export e) =>
    match getAttr e K.exports with
    | some (.prop m) => pure (assignE K O z m v)
    | _ => pure (setExportE z e v)
  | _ => pure z

/-! ## The element -/

/-- HostPropGet (sec-hostpropget): the property of the object of the instance when it has one,
    [[Data]] otherwise. -/
def hostGet (K : EComp V) (O : Oracle V) (z : ESt V) (n : String) : V :=
  if z.x.h.inst.isSome && (getAttr n (returned K)).isSome then getObj K O z n
  else (getAttr n z.x.h.data).getD O.undefined

/-- `element[n]`: an own property, or the getter of the prototype. -/
def elemGet (K : EComp V) (O : Oracle V) (z : ESt V) (n : String) : V :=
  match getAttr n z.x.h.own with
  | some v => v
  | none =>
    match (getAttr n (proto K)).bind (·.get) with
    | some (.host m) => hostGet K O z m
    | some (.hostExport e) => if z.x.h.inst.isSome then getObj K O z e else O.undefined
    | _ => O.undefined

/-- HostPropSet (sec-hostpropset): steps 2 and 3 convert and store the value; step 6 assigns the
    accessor of the object of the instance when it has one, step 7 performs SetInstanceProp. -/
def hostSet (K : EComp V) (O : Oracle V) (z : ESt V) (n : String) (v : V) : Except V (ESt V) :=
  let v := coerce O (defOf K.defs n) v
  let z := { z with x := { z.x with h := { z.x.h with data := setAttr n v z.x.h.data } } }
  if z.x.h.inst.isNone then pure z
  else if (getAttr n (returned K)).isSome then setObj K O z n v
  else pure (recordE K O z n v)

/-- `element[n] = v` (ECMA-262 OrdinarySet): an own property is written; a property of the prototype
    calls its setter, and without a setter nothing changes (in strict mode code a TypeError is
    thrown); any other name creates an own property. -/
def elemSet (K : EComp V) (O : Oracle V) (z : ESt V) (n : String) (v : V) : Except V (ESt V) :=
  let own := { z with x := { z.x with h := { z.x.h with own := setAttr n v z.x.h.own } } }
  match getAttr n z.x.h.own, getAttr n (proto K) with
  | some _, _ => pure own
  | none, none => pure own
  | none, some d =>
    match d.set with
    | some (.host m) => hostSet K O z m v
    | _ => pure z

/-! ## Creation -/

/-- The first runs of the effects of a new instance that do not wait for a flush. -/
def firstRuns (K : EComp V) (O : Oracle V) (z : ESt V) : ESt V :=
  match z.x.h.inst with
  | none => z
  | some i => { z with log := (runsOf K O z.x.bound i z.ver z.log
      (K.order.filter fun k => (K.effects[k]?).any (·.eager))).reverse ++ z.log }

/-- The exported variables of a new instance. -/
def initExports (K : EComp V) (record : List (String × V)) : List (String × V) :=
  K.exports.filterMap fun e => match e.2 with
    | .var init _ => some (e.1, init record)
    | .prop _ => none

/-- What the creation of an instance adds to `createP` and to `mountE`: its exports have their initial
    values, and the effects that do not wait for a flush run. -/
def born (K : EComp V) (O : Oracle V) (z : ESt V) (y : PHost V) : ESt V :=
  match y.h.inst with
  | none => { z with x := y }
  | some i => firstRuns K O { z with x := y, exps := initExports K i.props }

/-- `mount(component, { props })` and `hydrate(component, { props })` (sec-mount, sec-hydrate) for the
    parts that the object of the instance shows; `stateful` when `props` is a state proxy, whose
    entries are then written by a bindable prop (props.bound.state-proxy). The effects that wait for a
    flush are pending. The two functions differ in where the nodes come from, which is not part of
    this model. -/
def mountE (K : EComp V) (O : Oracle V) (stateful : Bool) (props : List (String × V)) :
    Except V (ESt V) := do
  let b := if stateful then boundAt K.toPComp props else []
  let r ← initRecord K.toPComp O b props
  let h : Host V := { Host.new with
    inst := some (Inst.mk' (instComp K.toPComp b) O 0 r), nextGen := 1 }
  pure (born K O ESt.new ⟨schedule h, b⟩)

/-- Run the first pending microtask of a host (sec-custom-element-lifecycle). -/
def microE (K : EComp V) (O : Oracle V) (z : ESt V) : Except V (ESt V) :=
  match z.x.h.queue with
  | [] => pure z
  | t :: ts =>
    let z := { z with x := { z.x with h := { z.x.h with queue := ts } } }
    match t with
    | .flush => flushE K O z
    | .destroy => pure { z with x := { z.x with h := destroy z.x.h } }
    | .create => do
      let y ← createP K.toPComp O z.x
      if z.x.h.connected && z.x.h.inst.isNone then pure (born K O z y) else pure z

/-! ## Programs -/

/-- Whether a change of the attribute `a` writes a bound prop with another value
    (sec-host-attribute-changed). -/
def attrChanges (K : EComp V) (O : Oracle V) (x y : PHost V) (name : String) (s : Option String) :
    List String :=
  let a := lower name
  let n := propNameL K.low K.defs a
  if (s.isNone && (getAttr a x.h.attrs).isNone) || !(observedL K.low K.defs).contains a then []
  else match x.h.inst, y.h.inst with
    | some i, some j => one (recBump O x.bound i n ((getAttr n j.props).getD O.undefined)) n
    | _, _ => []

/-- A step of a program (sec-annex-d-elements-hosts). -/
inductive EStep (V : Type) where
  /-- `element.setAttribute(name, s)`, or `element.removeAttribute(name)` for none -/
  | attr (name : String) (s : Option String)
  /-- `element[name] = v` -/
  | elem (name : String) (v : V)
  /-- `obj[name] = v` for the object of the instance -/
  | obj (name : String) (v : V)
  /-- an assignment of the component to a declared prop -/
  | assign (name : String) (v : V)
  /-- an assignment of the component to an exported variable -/
  | export (name : String) (v : V)
  /-- a write to the props record of the instance by its parent (sec-setinstanceprop) -/
  | record (name : String) (v : V)
  /-- a read of a declared prop -/
  | read (name : String)
  | connect
  | disconnect
  /-- the first pending microtask -/
  | micro
  /-- `flushSync()` -/
  | flush

/-- Run a step (sec-annex-d-elements-hosts). -/
def stepE (K : EComp V) (O : Oracle V) (z : ESt V) : EStep V → Except V (ESt V)
  | .attr n s => do
    let y ← changeAttr K.toPComp O z.x n s
    pure { z with x := y, ver := bump (attrChanges K O z.x y n s) z.ver }
  | .elem n v => elemSet K O z n v
  | .obj n v => setObj K O z n v
  | .assign n v => pure (assignE K O z n v)
  | .export e v => pure (setExportE z e v)
  | .record n v => pure (recordE K O z n v)
  | .read n => pure (readE K O z n)
  | .connect => pure { z with x := connectP z.x }
  | .disconnect => pure { z with x := disconnectP z.x }
  | .micro => microE K O z
  | .flush => flushSyncE K O z

/-- Run a program; an exception ends it (sec-annex-d-elements-hosts). -/
def runE (K : EComp V) (O : Oracle V) : ESt V → List (EStep V) → Except V (ESt V)
  | z, [] => pure z
  | z, s :: ss => do
    let z' ← stepE K O z s
    runE K O z' ss

/-- The states in which a program finds an instance: those that a program reaches from a new element
    of a custom element class, and those that it reaches from an instance made by `mount` or
    `hydrate`. -/
inductive Reach (O : Oracle V) : EComp V → ESt V → Prop where
  | host {K : EComp V} {ss z} : K.custom = true → runE K O ESt.new ss = .ok z → Reach O K z
  | mount {K : EComp V} {stateful props z0 ss z} : mountE K.bare O stateful props = .ok z0 →
      runE K.bare O z0 ss = .ok z → Reach O K.bare z

end SvelteElements.Pkg19CustomElements05
