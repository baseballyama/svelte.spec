/-
  Annex D.1, package 06-props-05 (sec-props-reassign, sec-writepropreference, sec-bindable-rune-client,
  sec-props-conventions): assignments to the local binding of a prop, on the machine and the prop references of
  `Pkg06Props04.lean`.

  * `PropsObj.set`: [[Set]] of a props object: the setter of an accessor, or the write of a property of a state proxy;
  * `PRef`: the prop reference that InitializeProp leaves (`initRef`): its [[Local]] and whether it has a [[Setter]];
  * `PRef.write`: WritePropReference (sec-writepropreference); `PRef.update`: an update expression on the local binding;
    `forHead`: a `for`-`in` or `for`-`of` statement whose head is the local binding; `elementBinding`: the accessors of a
    `bind:` directive of an element whose expression is the local binding;
  * `JsObj`: an ordinary object with a prototype chain, passed to `mount` as the props object, with its [[GetOwnProperty]] and
    [[Get]]; `JsObj.toProps` is the props object that the machine uses for it.

  Simplifications. The operation CreateStateProxy of the machine converts one object; the nested objects of an object
  literal are converted by the program of the literal (`literal true`, `Pkg06Props04Reqs.lean`), which `PRef.assignLiteral` uses, and those of an
  object that exists already by `PRef.assignObject`; both convert at the assignment, not at the first read of a property. The
  values that the iterator of a `for`-`of` statement, or the enumeration of a `for`-`in` statement, gives are a list.
  The [[Set]] of a key that is not bound is not used: WritePropReference calls the setter of a bound key only.
-/
import SvelteReactivity.Pkg06Props04Reqs

namespace SvelteReactivity.Pkg06Props05

open SvelteReactivity SvelteReactivity.Values SvelteReactivity.Pkg05DerivedEffects02 SvelteReactivity.Pkg06Props04
export SvelteReactivity.Pkg05DerivedEffects02 (St Graph W Op Run Out Mode Code Act Decl Ora Cmp Obj Inv WInv Later Grows
  Kept Reran Eq1 Eval Quiet Pre Post RecOK RecFresh UpOK Settled exec step upd flush visit round readSig readSt call commit declare
  disconnect checkDeps runE runOps updStep step_ok upd_eq upd_ok upd_fresh upd_cases init_inv fresh_frame
  exec_ok checkDeps_ok checkAll_ok call_ok commit_ok visit_ok visits_ok flush_ok op_ok runOps_ok read_ok memo no_eval Unchanged fresh_sig)

variable {P : Type}

/-! ### [[Set]] of the props object -/

/-- Throws a new TypeError (ECMA-262): the read of a property of `undefined`. -/
def typeError : Code P := .act (.prop .undef "") Code.done

/-- An assignment to a derived of the machine: AssignDerived (sec-assignderived). -/
def assignC (d : Nat) (v : JV P) : Code P := .act (.assign d v) Code.done

section
variable [DecidableEq P]

/-- [[Set]](key, v) of the layers of a component element, from the last one (sec-component-props-layers): the layers are
  searched as by [[Get]], and the setter of the accessor that defines the key is called. A definition without a setter
  rejects the write. -/
def setL (u : P) (key : String) (v : JV P) : List (Layer P) → Code P
  | [] => .ret v
  | .static ds :: ls =>
    match lastDef ds key with
    | some (.accessor _ set) => set v
    | some _ => typeError
    | none => setL u key v ls
  | .spread look :: ls => (look key).andThen (fun x => if x = .prim u then setL u key v ls else typeError)

/-- The layer does not have the key: a static layer without a definition of it, or the spread of an object that is not reactive and does not have it
  (`lookPlain`). A spread of an object that is not reactive and has accessors is a static layer with its own properties as definitions. -/
def Layer.Lacks (u : P) (key : String) : Layer P → Prop
  | .static ds => lastDef ds key = none
  | .spread look => look key = .ret (.prim u)

/-- Set(P, key, v, true) (step 2 of sec-initializeprop): the setter of the props object, or the write of the property of a
  state proxy, which performs Set of its source with CreateStateProxy(v) (sec-stateproxyset). -/
def PropsObj.set (u : P) (O : PropsObj P) (key : String) (v : JV P) : Code P :=
  match O with
  | .layers ls => setL u key v ls.reverse
  | .proxy cell => .act (.set (cell key) v) Code.done

/-! ### WritePropReference -/

/-- The prop reference that InitializeProp leaves (sec-initializeprop): `ref`, with its [[Local]], and whether its
  [[Setter]] is not ~empty~. -/
structure PRef (P : Type) where
  ref : Ref P
  setter : Bool

/-- InitializeProp(P, key, fallback, bindable, written) (sec-initializeprop): the reference that it leaves, and its outcome. -/
def initRef (g : Graph P) (m : Mode) (u : P) (R : Ref P) (written : Bool) (st : St P) (r : Run P) : PRef P × Out P :=
  let i := initProp g.N (upd g) m u R written st r
  (⟨R.after i, i.setter⟩, i.out)

/-- Step 3 of WritePropReference: MaybeProxy(v) for a bindable prop, and `v` for another one. -/
def stored (bindable : Bool) (v : JV P) : Code P := if bindable then maybeProxy v else .ret v

/-- WritePropReference(ref, v) (sec-writepropreference), the assignment `name = v` to the local binding: the [[Set]] of the
  props object for a reference with a [[Setter]] (step 1), and AssignDerived of [[Local]] otherwise (steps 3 and 4); its value
  is `v`. -/
def PRef.write (u : P) (p : PRef P) (v : JV P) : Code P :=
  if p.setter then (PropsObj.set u p.ref.props p.ref.key v).andThen (fun _ => .ret v)
  else match p.ref.loc with
    | none => .ret v
    | some d => (stored p.ref.bindable v).andThen (fun s => (assignC d s).andThen (fun _ => .ret v))

/-- The assignment of an object literal, `name = { ... }`: the literal is evaluated, and for a prop that is `$bindable`, MaybeProxy
  converts the nested objects too (`literal true`, `Pkg06Props04Reqs.lean`). -/
def PRef.assignLiteral (u : P) (p : PRef P) (fs : Fields P) : Code P := (literal p.ref.bindable fs).andThen (p.write u)

/-- The assignment `name = v` of an ordinary object `v` that exists already, with objects as the values of its properties (`fs` gives the keys at each
  depth): for a prop that is `$bindable`, MaybeProxy converts the nested objects too (`convertInner`, sec-stateproxyget), in new objects, so `v` is unchanged. -/
def PRef.assignObject (u : P) (p : PRef P) (fs : Fields P) (v : JV P) : Code P :=
  (if p.ref.bindable then convertInner fs v else .ret v).andThen (p.write u)

/-- `++name`, `name++`, `--name` or `name--` on the local binding of a prop (props.reassign.update-expression, ECMA-262 update
  expressions): the prop is read, the old value is converted with ToNumeric, and the new value is assigned with
  WritePropReference; `updateExpr` gives the new value and the value of the expression. -/
def PRef.update (N : Ora P) (u : P) (p : PRef P) (pre inc : Bool) : Code P :=
  (p.ref.read u).andThen (fun old =>
    match updateExpr N pre inc old with
    | none => typeError
    | some (res, new) => (p.write u new).andThen (fun _ => .ret res))

/-- `for (name of ...) body` or `for (name in ...) body` (props.reassign.for-head, ECMA-262 ForIn/OfBodyEvaluation), where the iteration
  gives the values `vs`: for each value, PutValue on the reference of the local binding, then the body. -/
def forHead (u : P) (p : PRef P) (body : Code P) : List (JV P) → Code P
  | [] => .ret .undef
  | v :: vs => (p.write u v).andThen (fun _ => body.andThen (fun _ => forHead u p body vs))

/-- The accessors of a `bind:` directive (sec-bind-directive): how the value of the element is obtained, and what an event of the
  element does with the value that the user gave. -/
structure Binding (P : Type) where
  get : Code P
  set : JV P → Code P

/-- `bind:value={name}` on an element, for the local binding of a prop (props.reassign.element-binding): the expression is read by
  ReadPropReference and assigned by WritePropReference. -/
def elementBinding (u : P) (p : PRef P) : Binding P := ⟨p.ref.read u, p.write u⟩

/-- An event of the element after the user gave it the value `v` (for example `input`): the listener of the binding assigns it. -/
def inputEvent (b : Binding P) (v : JV P) : HOp P := .op (.handler (b.set v))

/-- The state after code ran in the state `w` with ActiveReaction `m`: an event handler (`.none`), or an effect or the instance script
  of a component (`.effect`), with the run record `r` that it has at that point. Nothing is flushed. -/
def after (g : Graph P) (m : Mode) (c : Code P) (w : W P) (r : Run P) : W P := { w with st := (exec g.N (upd g) m c w.st r).st }

/-! ### Ordinary objects as props objects -/

/-- An ordinary object: its own properties, and the own properties of the objects of its prototype chain, from the nearest one
  (ECMA-262, ordinary object internal methods). -/
structure JsObj (P : Type) where
  own : List (String × Def P)
  protos : List (List (String × Def P))

/-- [[GetOwnProperty]](key). -/
def JsObj.getOwnProperty (o : JsObj P) (key : String) : Option (Def P) := lastDef o.own key

/-- OrdinaryGet(key): the value of the first property found on the prototype chain, or `undefined`. -/
def chainGet (key : String) : List (List (String × Def P)) → Code P
  | [] => .ret .undef
  | ds :: rest => match lastDef ds key with
    | some d => d.read
    | none => chainGet key rest

/-- [[Get]](key) of the object. -/
def JsObj.get (o : JsObj P) (key : String) : Code P := chainGet key (o.own :: o.protos)

/-- Whether a property descriptor is an accessor property descriptor with a `set` function. -/
def Def.hasSetter : Def P → Bool
  | .accessor _ _ => true
  | _ => false

/-- IsBoundProp(P, key) for an ordinary object (sec-props-conventions): [[GetOwnProperty]] gives an accessor with a setter. -/
def JsObj.isBoundProp (o : JsObj P) (key : String) : Bool := (o.getOwnProperty key).any Def.hasSetter

/-- A property that the props object inherits: a [[Get]] uses it, and its setter is not one of the props object
  (sec-props-conventions). -/
def Def.inherited : Def P → Def P
  | .accessor c _ => .getter c
  | d => d

/-- The props object of the machine for an ordinary object passed to `mount`. -/
def JsObj.toProps (o : JsObj P) : PropsObj P :=
  .layers ((o.protos.map (fun ds => Layer.static (ds.map (fun q => (q.1, Def.inherited q.2))))).reverse ++ [.static o.own])

end

end SvelteReactivity.Pkg06Props05
