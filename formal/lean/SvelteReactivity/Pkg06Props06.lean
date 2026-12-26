/-
  Annex D.1, package 06-props-06 (sec-props-mutation, sec-bindable, sec-state-dev-ownership): mutations of the value of a prop, on the machine
  with state proxies and ordinary objects of `StateExt*.lean` and `Pkg04State05.lean`.

  * `Arg`: what a parent passes for a prop: a value, a getter, or a binding (`bind:`), which has a getter and a setter and may be a
    store subscription; `Field`: a property of the `$props()` pattern, whose local binding is read by `readLocal`; `Inst`: a component instance.
  * `Mutation`: an assignment or an update expression whose target is a member expression, with a path of any length, and `mutate`: its evaluation,
    in three parts: `plain` (ECMA-262, with StateProxySet for state proxies), `notify` (the call of the setter of a bound bindable prop,
    bindable.mutation.notify) and `check` (the check of development mode, props.mutate.warning).
  * `bindChild`: a component passes the local binding of a prop to a child component with `bind:` (props.ownership.binding).
  * `safeEq`, `setSafe`: SafeEquals and Set of a source that uses it: a store subscription, or a variable of a parent in legacy mode.

  Simplifications. The scopes are resolved: the root of a mutation is the property of the pattern that its local binding denotes, or a rest property. The
  value of a computed key is an input. The value of the fallback is an input (sec-initializeprop evaluates it). A prop that is not bound and was
  assigned locally has its value in the source `over`, and a later change of the parent does not discard it (package 06-props-05 is about that). An object
  outside the runtime is written only through its setters. A property of `null` does not throw, that of `undefined` does; no theorem is about the property of a primitive.

  Clause references: sec-props-mutation, sec-props-runtime, sec-bindable, sec-state-dev-ownership, sec-store-subscription-assignment, sec-stateproxyset,
  sec-safeequals, sec-internalset, sec-initializeprop.
-/
import SvelteReactivity.Pkg04State05Machine
import SvelteReactivity.Pkg04State05Programs

namespace SvelteReactivity.Pkg06Props06

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State05

variable {P : Type} [DecidableEq P]

/-! ### SafeEquals -/

/-- SafeEquals (sec-safeequals): two primitives by StrictEquals, or both `NaN`; an object is equal to nothing, itself included. -/
def safeEq (O : POracle P) : SV P → SV P → Bool
  | .js .undef, .js .undef => true
  | .js (.prim p), .js (.prim q) => if O.strictEq p p then O.strictEq p q else !O.strictEq q q
  | _, _ => false

/-- Set(s, v) for a source whose [[Equals]] is SafeEquals (sec-internalset): the source of a store subscription (sec-store-subscription-assignment), or
  a variable of a component in legacy mode (Annex B). The value is compared with the current one, also when no Set has written the source yet. -/
def setSafe (O : POracle P) (s : Nat) (v : XJ P) : M P Unit := fun h =>
  .peek s (fun cur => if s < h.nsrc ∧ safeEq O (.js v) (M.resolve h s cur) = false then .set s (.js v) (.ret (.ok () h)) else .ret (.ok () h))

/-! ### What a parent passes -/

/-- What a parent passes for a prop (sec-props-runtime, sec-bind-component-props): a constant value; an attribute whose expression reads state, a getter that
  evaluates it; or a `bind:` directive, a getter and a setter. `store` tells whether the bound expression is a store subscription (`bind:value={$store}`). -/
inductive Arg (P : Type) where
  | value (v : XJ P)
  | getter (get : M P (XJ P))
  | bind (store : Bool) (get : M P (XJ P)) (set : XJ P → M P Unit)

/-- [[Get]] of the property. -/
def Arg.read : Arg P → M P (XJ P)
  | .value v => M.pure v
  | .getter get => get
  | .bind _ get _ => get

/-- The attributes of a component element. -/
abbrev Args (P : Type) := List (PKey × Arg P)

/-- The attribute for a prop name. -/
def argOf : Args P → PKey → Option (Arg P)
  | [], _ => none
  | (k', a) :: l, k => if k' = k then some a else argOf l k

/-- [[Get]] of the props object. -/
def propGet (A : Args P) (k : PKey) : M P (XJ P) :=
  match argOf A k with
  | some a => a.read
  | none => M.pure .undef

/-- Whether a prop is bound or unset (sec-state-dev-ownership): it is passed with `bind:`, or it is absent from the props object. -/
def boundOrUnset (A : Args P) (k : PKey) : Bool :=
  match argOf A k with
  | some (.bind _ _ _) => true
  | none => true
  | _ => false

/-- A property `key: name = fallback` of the `$props()` pattern (sec-props-rune-syntax): whether it is `$bindable`, the value of its fallback (a state proxy for an
  object of a bindable prop, sec-propvalue), and the source of the value that was assigned to a prop that is not bound (`~missing~`, or no source, if none was). -/
structure Field (P : Type) where
  key : PKey
  name : PKey
  bindable : Bool
  fallback : Option (XJ P)
  over : Option Nat

/-- PropValue (sec-propvalue): the property of the props object, or the fallback if it is `undefined`. -/
def propValue (A : Args P) (d : Field P) : M P (XJ P) :=
  M.bind (propGet A d.key) (fun v => M.pure (if v = .undef then d.fallback.getD .undef else v))

/-- The getter and the setter of the binding, if the prop is `$bindable` and bound (sec-initializeprop step 2). -/
def setterOf (A : Args P) (d : Field P) : Option (Bool × (XJ P → M P Unit)) :=
  if d.bindable then match argOf A d.key with
    | some (.bind store _ set) => some (store, set)
    | _ => none
  else none

/-- A read of the local binding (sec-readpropreference). -/
def readLocal (A : Args P) (d : Field P) : M P (XJ P) :=
  match setterOf A d, d.over with
  | none, some l => M.bind (M.getS l) (fun v => match v with
    | .js x => M.pure x
    | _ => propValue A d)
  | _, _ => propValue A d

/-- An assignment to the local binding (sec-writepropreference): the setter of the props object, or the local value, a state proxy for a bindable prop. -/
def writeLocal (E : Env P) (A : Args P) (d : Field P) (v : XJ P) : M P Unit :=
  match setterOf A d, d.over with
  | some (_, set), _ => set v
  | none, some l => M.bind (conv E (!d.bindable) v) (fun pv => setSrc E.O l (.js pv))
  | none, none => M.pure ()

/-- A component instance (sec-component-context): the attributes that its parent passes; the mode of the compilation and the environment; whether it has a parent
  component (not `mount` or `hydrate`), and whether that is in legacy mode. -/
structure Inst (P : Type) where
  args : Args P
  dev : Bool
  client : Bool
  hasParent : Bool
  legacyParent : Bool

/-! ### Mutations -/

/-- How a property of a member chain is written (props.mutate.warning): `.name`, `["literal"]`, `[identifier]`, or `[another expression]`. -/
inductive KeyForm where
  | name | literal | identifier | other
  deriving DecidableEq, Repr

/-- A property of a member chain: its form, and the property key that it evaluates to. -/
structure KeyE where
  form : KeyForm
  key : PKey

/-- The innermost object of the member chain: the local binding of a property of the pattern, or the property `k` of the rest object. -/
inductive Root (P : Type) where
  | prop (d : Field P)
  | rest (k : PKey)

/-- What is written: the value of the right side of an assignment, or a function of the old value (`++`, `--`, `+=`; and `??=`, `||=`, `&&=` if they assign), an operation of ECMA-262 that
  may throw. A logical assignment that short-circuits performs no PutValue, so it is not a mutation, and it is not modelled. -/
inductive Upd (P : Type) where
  | assign (v : XJ P)
  | update (f : XJ P → M P (XJ P))

/-- An assignment or update expression `root.k1. ... .kn = v`, where `path` is `k1` to `k(n-1)` and `last` is `kn`; `ignored`: a `svelte-ignore` comment names the
  warning. -/
structure Mutation (P : Type) where
  root : Root P
  path : List KeyE
  last : KeyE
  upd : Upd P
  ignored : Bool

variable (E : Env P)

/-- GetValue of a member expression: a property of `undefined` throws. -/
def getMember (o : XJ P) (k : PKey) : M P (XJ P) := if o = .undef then M.throw .typeError else vGet E o k

/-- The object that a path of keys gives. -/
def walk (o : XJ P) : List PKey → M P (XJ P)
  | [] => M.pure o
  | k :: ks => M.bind (getMember E o k) (fun v => walk v ks)

/-- The setter of an object outside the runtime for a key, own or inherited (a class instance with state fields). -/
def extSetter (os : List (HObj P)) (o : XJ P) (k : PKey) : Option Nat :=
  match (tGop E os o k).or (tInh E os o k) with
  | some (.acc _ (some f) _ _) => some f
  | _ => none

/-- PutValue on a member expression: StateProxySet (sec-stateproxyset) for a state proxy, OrdinarySet for an ordinary object (`setVal`), and the setter of an object
  outside the runtime. -/
def putMember (o : XJ P) (k : PKey) (v : XJ P) : M P Unit :=
  match o with
  | .undef => M.throw .typeError
  | .ext a => match proxyOf E (.ext a) with
    | some i => proxySetX E i k v
    | none => fun h => match extSetter E h.objs (.ext a) k with
      | some f => M.bind (E.fns f (.ext a) [v]) (fun _ => M.pure ()) h
      | none => M.pure () h
  | o => setVal E o k v

/-- The value that is written to the property `k` of `o`. -/
def Upd.run (o : XJ P) (k : PKey) : Upd P → M P (XJ P)
  | .assign v => M.pure v
  | .update f => M.bind (getMember E o k) f

/-- The read of the root. -/
def readRoot (A : Args P) : Root P → M P (XJ P)
  | .prop d => readLocal A d
  | .rest k => propGet A k

/-- The keys of a path. -/
def keysOf (l : List KeyE) : List PKey := l.map (·.key)

/-- The object whose property is written. -/
def receiver (A : Args P) (m : Mutation P) : M P (XJ P) := M.bind (readRoot A m.root) (fun o => walk E o (keysOf m.path))

/-- The evaluation of the assignment or update expression itself (ECMA-262). -/
def plain (A : Args P) (m : Mutation P) : M P Unit :=
  M.bind (receiver E A m) (fun r => M.bind (m.upd.run E r m.last.key) (fun v => putMember E r m.last.key v))

/-- The setter that is called after a mutation rooted at the prop: that of a bound bindable prop whose binding is a store subscription or whose parent is in legacy mode
  (bindable.mutation.notify). -/
def notified (I : Inst P) : Root P → Option (Field P × (XJ P → M P Unit))
  | .rest _ => none
  | .prop d => match setterOf I.args d with
    | some (store, set) => if store || I.legacyParent then some (d, set) else none
    | none => none

/-- The call of that setter, with the current value of the prop. -/
def notify (I : Inst P) (r : Root P) : M P Unit :=
  match notified I r with
  | some (d, set) => M.bind (readLocal I.args d) set
  | none => M.pure ()

/-- Whether `v` and every value that is reached from it by the keys is a state proxy; the reads stop at the first value that is not. -/
def follow (v : XJ P) : List PKey → M P Bool
  | [] => M.pure (isStateProxy E v)
  | k :: ks => if isStateProxy E v then M.bind (vGet E v k) (fun w => follow w ks) else M.pure false

/-- Whether the compiler can check the member chain (props.mutate.warning): the other forms are implementation-defined, and the model never warns for them. -/
def checkable (m : Mutation P) : Bool := (m.path ++ [m.last]).all (fun k => decide (k.form ≠ .other))

/-- The check of development mode after the mutation (props.mutate.warning, sec-state-dev-ownership): the prop is looked up by its prop name, and the member chain is
  followed from the props object. -/
def check (I : Inst P) (m : Mutation P) : M P Unit :=
  match m.root with
  | .rest _ => M.pure ()
  | .prop d =>
    if I.dev && I.client && !m.ignored && checkable m && I.hasParent && !boundOrUnset I.args d.key then
      M.bind (propGet I.args d.key) (fun v => M.bind (follow E v (keysOf m.path)) (fun b =>
        if b then warn "ownership_invalid_mutation" else M.pure ()))
    else M.pure ()

/-- The evaluation of a mutation in a component instance. -/
def mutate (I : Inst P) (m : Mutation P) : M P Unit :=
  M.bind (plain E I.args m) (fun _ => M.bind (notify I m.root) (fun _ => check E I m))

/-- What a child component gets for the local binding of a prop that is passed with `bind:`: a binding whose getter and setter read and assign the local binding. It counts as a store subscription if
  the prop is `$bindable` and itself bound to one, directly or in the same way (bindable.mutation.notify). -/
def bindAttr (I : Inst P) (d : Field P) : Arg P :=
  .bind (match setterOf I.args d with | some (store, _) => store | none => false) (readLocal I.args d) (writeLocal E I.args d)

/-- A component passes the local binding of its prop to a child component with `bind:` (props.ownership.binding): when the child component is created, the check of
  development mode, for a prop that is declared in shorthand form; then the attribute of the child (`bindAttr`). -/
def bindChild (I : Inst P) (d : Field P) (ignored : Bool) : M P (Arg P) :=
  M.bind (if I.dev && I.client && !ignored && I.hasParent && decide (d.key = d.name) && !boundOrUnset I.args d.key then
      M.bind (readLocal I.args d) (fun v => if isStateProxy E v then warn "ownership_invalid_binding" else M.pure ())
    else M.pure ())
    (fun _ => M.pure (bindAttr E I d))

end SvelteReactivity.Pkg06Props06
