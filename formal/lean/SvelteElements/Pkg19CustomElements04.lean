/-
  Annex D.12 (SvelteElements), package "19-custom-elements-04": runs of a custom element host
  (sec-hostpropget, sec-hostpropset, sec-host-attribute-changed, sec-host-connected,
  sec-host-disconnected, sec-createreflecteffect).

  The host is that of `Pkg19CustomElements03.lean`. This file adds

  * programs whose steps can also be a single pending microtask (`LStep.micro`), so that a theorem
    on every program covers every interleaving of operations with the creation, destruction and
    flush microtasks;
  * the log of the values that a run stores for prop names, written down from what the
    requirement ce.prop.get lists (a property assignment, an attribute change, the initial
    attributes, reflection) and not from [[Data]] (`runL`, `lastStored`);
  * the value that ConvertHostValue and the attribute write give for each type of a reflected prop,
    as a relation in the words of ce.reflect.boolean, ce.reflect.json and ce.reflect.plain
    (`WrittenAs`).

  The theorems are in `Pkg19CustomElements04Inst.lean` (instances), `Pkg19CustomElements04Inv.lean`
  (invariants of programs), `Pkg19CustomElements04Reflect.lean`, `Pkg19CustomElements04Props.lean`
  and `Pkg19CustomElements04Life.lean`; the executable is in `Pkg19CustomElements04Command.lean`.
-/
import SvelteElements.Pkg19CustomElements03Sync

namespace SvelteElements.Pkg19CustomElements04

open SvelteElements SvelteElements.CE SvelteElements.CE.Full SvelteElements.CE.Ext
open SvelteElements.Pkg19CustomElements03

variable {V : Type}

/-! ## Programs -/

/-- A step of a program: a step of `Pkg19CustomElements03.lean`, or the first pending microtask
    alone (sec-custom-element-lifecycle). -/
inductive LStep (V : Type) where
  | op (s : PStep V)
  | micro

/-- Run the first pending microtask, if any (sec-custom-element-lifecycle). -/
def microP (P : PComp V) (O : Oracle V) (x : PHost V) : Except V (PHost V) :=
  match x.h.queue with
  | [] => pure x
  | t :: ts => runTaskP P O { x with h := { x.h with queue := ts } } t

/-- Run a step (sec-annex-d-elements-hosts). -/
def stepQ (P : PComp V) (O : Oracle V) (x : PHost V) : LStep V → Except V (PHost V)
  | .op s => stepP P O x s
  | .micro => microP P O x

/-- Run a program; an exception ends it (sec-annex-d-elements-hosts). -/
def runQ (P : PComp V) (O : Oracle V) : PHost V → List (LStep V) → Except V (PHost V)
  | x, [] => pure x
  | x, s :: ss => do
    let x' ← stepQ P O x s
    runQ P O x' ss

/-! ## The log of stored values -/

/-- What stored a value for a prop name (ce.prop.get). -/
inductive Cause where
  /-- a property assignment (sec-hostpropset step 3) -/
  | property
  /-- a change of an observed attribute (sec-host-attribute-changed step 3) -/
  | attribute
  /-- an attribute that the element has when the instance is created (sec-host-connected step 8) -/
  | initial
  /-- the reflect effect (sec-createreflecteffect step b.ii) -/
  | reflection
  /-- the `children` value of the default slot (sec-host-connected step 7.a) -/
  | children
  /-- a property set before the element was upgraded, taken at the creation (sec-host-connected
      step 9) -/
  | own
deriving DecidableEq, Repr

/-- A value stored for a prop name (ce.prop.get). -/
structure Store (V : Type) where
  cause : Cause
  name : String
  value : V

/-- The stores of a run, the last one first. -/
abbrev Log (V : Type) := List (Store V)

/-- The value last stored for a prop name (ce.prop.get). -/
def lastStored (log : Log V) (n : String) : Option V :=
  match log with
  | [] => none
  | e :: log => if e.name = n then some e.value else lastStored log n

/-- The store of a change of an attribute by a program: the prop of an observed attribute gets the
    converted value; the removal of an absent attribute is no change (ce.attr.change,
    sec-host-attribute-changed step 3). -/
def attrStores (P : PComp V) (O : Oracle V) (x : PHost V) (name : String) (s : Option String) :
    Except V (Log V) :=
  if s = none ∧ getAttr (lower name) x.h.attrs = none then pure []
  else if lower name ∈ observedL P.low P.defs then do
    let n := propNameL P.low P.defs (lower name)
    let v ← toProp O (defOf P.defs n) s
    pure [⟨.attribute, n, v⟩]
  else pure []

/-- The stores of the initial attributes, onto the log of what was stored before: an attribute gives
    the converted value to its prop name when nothing is stored for that name
    (sec-host-connected step 8). -/
def initialStores (P : PComp V) (O : Oracle V) : List (String × String) → Log V → Except V (Log V)
  | [], log => pure log
  | (a, s) :: as, log =>
    let n := propNameL P.low P.defs a
    if (lastStored log n).isSome then initialStores P O as log
    else do
      let v ← toProp O (defOf P.defs n) (some s)
      initialStores P O as (⟨.initial, n, v⟩ :: log)

/-- The stores of a run of the reflect effect: every reflected declared prop with its value in the
    instance, unconverted (sec-createreflecteffect step b.ii). -/
def reflectStores (P : PComp V) (O : Oracle V) (bound : List String) (i : Inst V) : Log V :=
  (P.defs.filter P.reflects).map fun d => ⟨.reflection, d.name, cur (instComp P bound) O i d.name⟩

/-- Whether the reflect effect runs at the next flush: when the deriveds of the declared props have
    been evaluated, the value of a reflected prop has changed since the effect last ran
    (sec-createreflecteffect step 1). -/
def due (P : PComp V) (O : Oracle V) (bound : List String) (i : Inst V) : Bool :=
  (evalAll (instComp P bound) O i P.declared).changed

/-- The stores of a flush (sec-flush, sec-createreflecteffect). -/
def flushStores (P : PComp V) (O : Oracle V) (x : PHost V) : Log V :=
  match x.h.inst with
  | none => []
  | some i => if due P O x.bound i then reflectStores P O x.bound i else []

/-- A host with the log of the values that its run has stored. -/
abbrev LHost (V : Type) := PHost V × Log V

/-- A pending microtask with its stores: the creation stores the initial attributes and then the
    values of the reflected props of the new instance (sec-host-connected steps 8 and 15). -/
def taskL (P : PComp V) (O : Oracle V) (z : LHost V) (t : Task) : Except V (LHost V) := do
  let y ← runTaskP P O z.1 t
  match t with
  | .create =>
    if z.1.h.connected && z.1.h.inst.isNone then do
      let log ← initialStores P O z.1.h.attrs z.2
      pure (y, (match y.h.inst with
        | some i => reflectStores P O y.bound i
        | none => []) ++ log)
    else pure (y, z.2)
  | .destroy => pure (y, z.2)
  | .flush => pure (y, flushStores P O z.1 ++ z.2)

/-- `drainP` with the log (sec-custom-element-lifecycle). -/
def drainL (P : PComp V) (O : Oracle V) : Nat → LHost V → Except V (LHost V)
  | 0, z => pure z
  | k + 1, z =>
    match z.1.h.queue with
    | [] => pure z
    | t :: ts => do
      let z' ← taskL P O ({ z.1 with h := { z.1.h with queue := ts } }, z.2) t
      drainL P O k z'

/-- The stores of a property assignment: the value of ConvertHostValue without direction for a prop
    of the definition, then those of the flush that the accessor of a declared prop performs
    (sec-hostpropset steps 2, 3 and 6, ce.compile.accessor-sync). -/
def propStores (P : PComp V) (O : Oracle V) (x : PHost V) (name : String) (v : V) : Log V :=
  match defOf P.defs name with
  | none => []
  | some d =>
    (match x.h.inst with
      | some i => if P.isDeclared name
          then flushStores P O (writeRef P O x i name (accV P O name (coerce O (some d) v))) else []
      | none => []) ++ [⟨.property, name, coerce O (some d) v⟩]

/-- A step with its stores. -/
def stepL (P : PComp V) (O : Oracle V) (z : LHost V) : LStep V → Except V (LHost V)
  | .op .settle => drainL P O (2 * z.1.h.queue.length + 2) z
  | .micro =>
    match z.1.h.queue with
    | [] => pure z
    | t :: ts => taskL P O ({ z.1 with h := { z.1.h with queue := ts } }, z.2) t
  | .op s => do
    let y ← stepP P O z.1 s
    let new ← match s with
      | .attr n s => attrStores P O z.1 n s
      | .setProp n v => pure (propStores P O z.1 n v)
      | .flush => pure (flushStores P O z.1)
      | _ => pure []
    pure (y, new ++ z.2)

/-- Run a program with its log (ce.prop.get). -/
def runL (P : PComp V) (O : Oracle V) : LHost V → List (LStep V) → Except V (LHost V)
  | z, [] => pure z
  | z, s :: ss => do
    let z' ← stepL P O z s
    runL P O z' ss

/-! ## Creations with a default slot and with own properties -/

/-- Step 7.a of connectedCallback on the log: `snip` is the slot snippet when the component has a
    default slot and the host a child for it (none otherwise). It is stored under `children` when no
    truthy value is (ce.slot.children); `truthy` is ToBoolean. -/
def slotStores (truthy : V → Bool) (snip : Option V) (log : Log V) : Log V :=
  match snip with
  | none => []
  | some f => if (lastStored log "children").elim false truthy then [] else [⟨.children, "children", f⟩]

/-- Step 7.a of connectedCallback on the host (sec-host-connected). -/
def slotChildren (truthy : V → Bool) (snip : Option V) (x : PHost V) : PHost V :=
  match snip with
  | none => x
  | some f =>
    if (getAttr "children" x.h.data).elim false truthy then x
    else { x with h := { x.h with data := setAttr "children" f x.h.data } }

/-- Step 9 of connectedCallback on the log: an own property `own` that is not undefined, set before
    the element was upgraded, is stored for a prop for which nothing is stored
    (ce.lifecycle.upgrade). -/
def ownStores (O : Oracle V) (own : List (String × V)) : List PropDef → Log V → Log V
  | [], log => log
  | d :: ds, log =>
    match lastStored log d.name, getAttr d.name own with
    | none, some v =>
      if O.isUndefined v then ownStores O own ds log
      else ownStores O own ds (⟨.own, d.name, v⟩ :: log)
    | _, _ => ownStores O own ds log

/-- The microtask that creates the instance, in full (sec-host-connected steps 4 to 15): `createP`
    after step 7.a, with the log of the stores of steps 7.a, 8, 9 and 15. -/
def createL (P : PComp V) (O : Oracle V) (truthy : V → Bool) (snip : Option V) (z : LHost V) :
    Except V (LHost V) :=
  if z.1.h.connected && z.1.h.inst.isNone then do
    let y ← createP P O (slotChildren truthy snip z.1)
    let log ← initialStores P O z.1.h.attrs (slotStores truthy snip z.2 ++ z.2)
    pure (y, (match y.h.inst with
      | some i => reflectStores P O y.bound i
      | none => []) ++ ownStores O z.1.h.own P.defs log)
  else pure z

/-- The value that ce.prop.get requires of a read of the prop property `n`: the value of the prop in
    the instance for a declared prop when there is an instance, and otherwise the value last stored
    for the name, or undefined. -/
def required (P : PComp V) (O : Oracle V) (z : LHost V) (n : String) : V :=
  match z.1.h.inst with
  | some i => if P.isDeclared n then cur (instComp P z.1.bound) O i n
    else (lastStored z.2 n).getD O.undefined
  | none => (lastStored z.2 n).getD O.undefined

/-! ## Reflected values -/

/-- The attribute `a` (none: no attribute) of a reflected prop of type `type` whose value is `v`, in
    the words of ce.reflect.boolean, ce.reflect.json, ce.reflect.plain and ce.reflect.remove:
    `asBool v` is the Boolean that `v` is, if it is one. -/
inductive WrittenAs (O : Oracle V) : Option PType → V → Option String → Prop where
  /-- a type `"Boolean"` and the value true -/
  | booleanTrue {v} : O.asBool v = some true → WrittenAs O (some .boolean) v (some "")
  /-- a type `"Boolean"` and a value that is not a Boolean and neither undefined nor null -/
  | booleanOther {v} : O.asBool v = none → O.isNullish v = false →
      WrittenAs O (some .boolean) v (some "")
  /-- a type `"Boolean"` and the value false -/
  | booleanFalse {v} : O.asBool v = some false → WrittenAs O (some .boolean) v none
  /-- a type `"Boolean"` and undefined or null -/
  | booleanNullish {v} : O.asBool v = none → O.isNullish v = true → WrittenAs O (some .boolean) v none
  /-- a type `"Array"` or `"Object"`: JSON.stringify (none when it gives undefined) -/
  | json {t v a} : t = .array ∨ t = .object → O.isNullish v = false → O.jsonStringify v = .ok a →
      WrittenAs O (some t) v a
  /-- a type `"Number"`, `"String"` or no type: ToString -/
  | plain {t v s} : t = none ∨ t = some .number ∨ t = some .string → O.isNullish v = false →
      O.toString v = .ok s → WrittenAs O t v (some s)
  /-- every other type, undefined or null -/
  | nullish {t v} : t ≠ some .boolean → O.isNullish v = true → WrittenAs O t v none

/-- The attribute of the reflected prop `d` and the stored value are those of its value `v` in the
    instance: the element's property reads `v`, [[Data]] holds `v`, and the attribute of the prop
    is `v` converted (ce.reflect.initial, ce.reflect.update). -/
def Reflected (P : PComp V) (O : Oracle V) (x : PHost V) (d : PropDef) (v : V) : Prop :=
  getPropP P O x d.name = v ∧ getAttr d.name x.h.data = some v ∧
    WrittenAs O d.type v (getAttr d.observed x.h.attrs)

end SvelteElements.Pkg19CustomElements04
