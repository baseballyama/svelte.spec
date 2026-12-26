/-
  Annex D.1, package 04-state-07 (sec-state-proxies): the objects that CreateStateProxy receives, and programs that
  create state proxies, compare them and read through them, over the machine with state proxies of `StateExt*.lean`.

  * `Host`, `Heap`: the objects outside the runtime by their structure: [[Prototype]], whether the object is an Array
    exotic object, has [[Call]], is the exports object of a component instance, or is a user Proxy with a target and
    perhaps a `has` trap. `StateExt` takes the kind of an object from an oracle (`TOracle.kind`); here the kind is
    computed (`Heap.kind`), and `proxifyO_steps` shows that `StateExt.proxifyO` then is sec-createstateproxy.
  * `Heap.mark`: HasProperty of the marker key of sec-isstateproxy, through user Proxies and prototypes.
  * `getProto`, `isArr`, `setProtoOf`: `Object.getPrototypeOf`, `Array.isArray`, `Object.setPrototypeOf` and
    `Reflect.setPrototypeOf` (req state.proxy.prototype, req state.proxy.prototype-fixed).
  * `Ex`, `Sm`, `evalE`, `evalS`: the programs of the generated tests. The operations are those of `StateExt` and of the package
    04-state-05 (`vGet`, `setVal`, `delVal`, `pushVal`, `stateVar`, `setVarX`).

  Simplifications: an object outside the runtime refers only to objects with a smaller address (`Layered`), as objects created
  one after the other do; the traps of a user Proxy other than `has` are not modelled, nor is a user Proxy with a `has`
  trap over a state proxy; the change of the prototype of an ordinary object is not modelled; an object that has a state proxy
  as its prototype has no own properties.

  Clause references: sec-isstateproxy, sec-createstateproxy, sec-state-proxy-internal-methods,
  sec-stateproxysetprototypeof, sec-state-variables.
-/
import SvelteReactivity.Pkg04State06Changes

namespace SvelteReactivity.Pkg04State07

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State05

variable {P : Type}

/-! ### Objects outside the runtime -/

/-- An object outside the runtime (ECMA-262 10): its [[Prototype]] (`none`: null), whether it is an Array exotic object
  (10.4.2), whether it has [[Call]], whether it is the exports object of a component instance (step 3 of
  sec-createstateproxy), for a user Proxy its target and what its `has` trap answers for the marker key (`none`: the
  handler has no `has` trap), [[Extensible]], and its own properties. The fields of a user Proxy other than `pxy` are
  not used: it forwards to its target. -/
structure Host (P : Type) where
  proto : Option (XJ P) := none
  arr : Bool := false
  call : Bool := false
  comp : Bool := false
  pxy : Option (XJ P × Option Bool) := none
  ext : Bool := true
  props : List (PKey × Desc P) := []

/-- The objects outside the runtime, by address. `0` is %Object.prototype% and `1` is %Array.prototype%. -/
abbrev Heap (P : Type) : Type := Nat → Host P

/-- What HasProperty(value, marker) finds (sec-isstateproxy): nothing, a state proxy, or a `has` trap that answers `true`. -/
inductive Mark where
  | no
  | at (i : Nat)
  | yes
  deriving DecidableEq, Repr

namespace Heap
variable (K : Heap P)

/-- HasProperty(a, marker) of step 3 of sec-isstateproxy: a user Proxy asks its `has` trap, or else its target; an ordinary
  object asks its prototype; a state proxy has the key. No other object has it. -/
def mark (a : Nat) : Mark :=
  match (K a).pxy with
  | some (_, some b) => if b then .yes else .no
  | some (.prx i, none) => .at i
  | some (.ext b, none) => if _h : b < a then mark b else .no
  | some (_, none) => .no
  | none =>
    match (K a).proto with
    | some (.prx i) => .at i
    | some (.ext b) => if _h : b < a then mark b else .no
    | _ => .no
termination_by a

/-- The object that a chain of user Proxies ends at: a user Proxy without a trap forwards an internal method to its target
  (ECMA-262 10.5). -/
def strip (a : Nat) : XJ P :=
  match (K a).pxy with
  | some (.ext b, _) => if _h : b < a then strip b else .undef
  | some (t, _) => t
  | none => .ext a
termination_by a

/-- The own property `k` ([[GetOwnProperty]]). -/
def gop (a : Nat) (k : PKey) : Option (Desc P) :=
  match K.strip a with
  | .ext b => Pkg04State06.find (K b).props k
  | _ => none

/-- The descriptor of `k` on the first object of the prototype chain that has it, the object itself included. -/
def chain (a : Nat) (k : PKey) : Option (Desc P) :=
  match K.gop a k with
  | some d => some d
  | none => match K.strip a with
    | .ext b => match (K b).proto with
      | some (.ext c) => if _h : c < a then chain c k else none
      | _ => none
    | _ => none
termination_by a

/-- [[GetPrototypeOf]] of an object outside the runtime that is no user Proxy over a state proxy. -/
def proto (a : Nat) : Option (XJ P) := match K.strip a with | .ext b => (K b).proto | _ => none

/-- IsArray (ECMA-262 7.2.2) of such an object. -/
def isArr (a : Nat) : Bool := match K.strip a with | .ext b => (K b).arr | _ => false

/-- Whether such an object has [[Call]]; a user Proxy has it if its target has. -/
def call (a : Nat) : Bool := match K.strip a with | .ext b => (K b).call | _ => false

/-- Step 5 of sec-createstateproxy: whether a prototype is %Object.prototype% or %Array.prototype%. -/
def proxyableProto : Option (XJ P) → Bool
  | some (.ext 0) => true
  | some (.ext 1) => true
  | _ => false

/-- What steps 2 to 7 of sec-createstateproxy distinguish of an object. A function is never proxied, whatever its prototype
  is (req state.proxy.non-proxyable). -/
def kind (a : Nat) : OKind :=
  match K.mark a with
  | .at i => .wrapper i
  | .yes => .other
  | .no =>
    if K.call a then .other
    else if (K a).comp then .exports
    else if proxyableProto (K.proto a) then (if K.isArr a then .array else .plain)
    else .other

/-- The own keys ([[OwnPropertyKeys]]), the array indices first. -/
def keys (a : Nat) : List PKey :=
  match K.strip a with
  | .ext b =>
    (((K b).props.filter (fun p => match p.1 with | .idx _ => true | _ => false)) ++
      ((K b).props.filter (fun p => match p.1 with | .idx _ => false | _ => true))).map (·.1)
  | _ => []

/-- The oracle of `StateExt` that describes these objects. What Clone needs is not described: this package makes no
  snapshot. -/
def toT : TOracle P where
  gop := K.gop
  has := fun a k => (K.chain a k).isSome
  inh := fun a k => if (K.gop a k).isSome then none else K.chain a k
  ext := fun a => match K.strip a with | .ext b => (K b).ext | _ => true
  keys := K.keys
  kind := K.kind
  toJSON := fun _ => none
  entries := fun _ => []
  clone := fun _ => false
  cloneOf := fun a => a
  objProto := 0
  arrProto := 1

/-- An object refers only to objects that were created before it. -/
structure Layered : Prop where
  proto : ∀ a b, (K a).proto = some (.ext b) → b < a
  pxy : ∀ a b t, (K a).pxy = some (.ext b, t) → b < a

/-! ### Prototypes and arrays of all values -/

/-- The object that the user Proxies around a value end at. -/
def base : XJ P → XJ P
  | .ext a => K.strip a
  | v => v

/-- The [[Prototype]] of an object that is neither a state proxy nor a user Proxy. -/
def protoO (os : List (HObj P)) : XJ P → Option (XJ P)
  | .ext b => (K b).proto
  | .ho i => match os[i]? with
    | some (.ord arr _ _) => some (.ext (if arr then 1 else 0))
    | _ => none
  | _ => none

/-- Whether such an object is an Array exotic object. -/
def arrO (os : List (HObj P)) : XJ P → Bool
  | .ext b => (K b).arr
  | .ho i => match os[i]? with
    | some (.ord arr _ _) => arr
    | _ => false
  | _ => false

/-- `Object.getPrototypeOf(v)` (`none`: null). A state proxy has no trap for it, so [[GetPrototypeOf]] is forwarded to
  [[Target]] (sec-state-proxy-internal-methods). -/
def getProto (h : H P) (v : XJ P) : Option (XJ P) :=
  match K.base v with
  | .prx i => match prxAt h i with
    | some r => K.protoO h.objs (K.base r.target)
    | none => none
  | w => K.protoO h.objs w

/-- `Array.isArray(v)` (ECMA-262 7.2.2): for a Proxy object, that of its target. -/
def isArray (h : H P) (v : XJ P) : Bool :=
  match K.base v with
  | .prx i => match prxAt h i with
    | some r => K.arrO h.objs (K.base r.target)
    | none => false
  | w => K.arrO h.objs w

end Heap

/-! ### Setting the prototype -/

/-- Whether a value is an Object (ECMA-262 6.1.7). -/
def isObj : XJ P → Bool
  | .undef | .prim _ => false
  | _ => true

/-- What a program needs of ECMAScript: the Booleans, `null`, the user Proxy `new Proxy(p, {})` and the object
  `Object.create(p)` of the state proxy `i`, and what is printed. -/
structure Js (P : Type) where
  bool : Bool → P
  null : P
  isNull : P → Bool
  wrapper : Nat → Nat
  create : Nat → Nat
  show_ : XJ P → String
  thrown : Err → String

/-- Whether a value is `null`. -/
def Js.isNullV {P : Type} (J : Js P) : XJ P → Bool
  | .prim p => J.isNull p
  | _ => false

/-- Whether a value is a primitive other than `undefined` and `null` (RequireObjectCoercible, ECMA-262 7.2.1). -/
def Js.isPrim {P : Type} (J : Js P) : XJ P → Bool
  | .prim p => !J.isNull p
  | _ => false

variable [DecidableEq P] (E : Env P) (K : Heap P) (J : Js P)

/-- `Object.setPrototypeOf(o, v)`, and `Reflect.setPrototypeOf(o, v)` with `reflect` (ECMA-262 20.1.2.23 and 28.1.13): a
  `TypeError` when `v` is neither an Object nor null, then [[SetPrototypeOf]] of `o`, which for a state proxy is
  StateProxySetPrototypeOf (sec-stateproxysetprototypeof), also through user Proxies. The change that it makes to an
  ordinary object is not modelled. -/
def setProtoOf (reflect : Bool) (o v : XJ P) : M P Unit :=
  if (isObj o || (!reflect && J.isPrim o)) && (isObj v || J.isNullV v) then
    match K.base o with
    | .prx i => psetProto i
    | _ => M.pure ()
  else M.throw .typeError

/-! ### Programs -/

/-- Expressions: literals, an object outside the runtime, a constant or a state variable, `o[k]`, `k in o`, `a === b`,
  `Object.getPrototypeOf(e)`, `Array.isArray(e)`, and `new Proxy(e, {})` and `Object.create(e)` of a state proxy. `fld o k e` is the literal `o` with
  one more property. -/
inductive Ex (P : Type) where
  | prim (p : P)
  | undef
  | host (a : Nat)
  | obj (arr : Bool)
  | fld (o : Ex P) (k : PKey) (e : Ex P)
  | var (x : Nat)
  | get (o : Ex P) (k : PKey)
  | has (o : Ex P) (k : PKey)
  | same (a b : Ex P)
  | proto (e : Ex P)
  | isArr (e : Ex P)
  | wrap (e : Ex P)
  | create (e : Ex P)

/-- Statements: `const x = e`, `let x = $state(e)`, `x = e`, `o[k] = e`, `delete o[k]`, `o.push(e)`,
  `Object.setPrototypeOf(o, v)` or `Reflect.setPrototypeOf(o, v)`, `print(e)`, and a statement in `try` that prints the
  exception. -/
inductive Sm (P : Type) where
  | const (x : Nat) (e : Ex P)
  | state (x : Nat) (e : Ex P)
  | asg (x : Nat) (e : Ex P)
  | set (o : Ex P) (k : PKey) (e : Ex P)
  | del (o : Ex P) (k : PKey)
  | push (o e : Ex P)
  | setProto (reflect : Bool) (o v : Ex P)
  | print (e : Ex P)
  | attempt (s : Sm P)

/-- What a name is bound to: a value, or a state variable by its source. -/
inductive Bd (P : Type) where
  | js (v : XJ P)
  | ref (s : Nat)

/-- The bindings of a scope. -/
abbrev Bds (P : Type) : Type := List (Nat × Bd P)

/-- A line of the log (instrumentation). -/
def printL (s : String) : M P Unit := fun h => .ret (.ok () { h with log := h.log ++ [s] })

/-- The evaluation of an expression. -/
def evalE (ρ : Bds P) : Ex P → M P (XJ P)
  | .prim p => M.pure (.prim p)
  | .undef => M.pure .undef
  | .host a => M.pure (.ext a)
  | .obj arr => allocObj (.ord arr [] 0)
  | .fld o k e => M.bind (evalE ρ o) (fun w => M.bind (evalE ρ e) (fun v => match w with
      | .ho i => M.bind (objSet E i k v) (fun _ => M.pure w)
      | _ => M.pure w))
  | .var x => match Pkg04State06.find ρ x with
    | some (.js v) => M.pure v
    | some (.ref s) => getVar s
    | none => M.throw .typeError
  | .get o k => M.bind (evalE ρ o) (fun w => vGet E w k)
  | .has o k => M.bind (evalE ρ o) (fun w => M.bind (vHas E w k) (fun b => M.pure (.prim (J.bool b))))
  | .same a b => M.bind (evalE ρ a) (fun v => M.bind (evalE ρ b) (fun w => M.pure (.prim (J.bool (xjEq E.O v w)))))
  | .proto e => M.bind (evalE ρ e) (fun v => M.bind M.getH (fun h => M.pure ((K.getProto h v).getD (.prim J.null))))
  | .isArr e => M.bind (evalE ρ e) (fun v => M.bind M.getH (fun h => M.pure (.prim (J.bool (K.isArray h v)))))
  | .wrap e => M.bind (evalE ρ e) (fun v => match v with
      | .prx i => M.pure (.ext (J.wrapper i))
      | _ => M.throw .typeError)
  | .create e => M.bind (evalE ρ e) (fun v => match v with
      | .prx i => M.pure (.ext (J.create i))
      | _ => M.throw .typeError)

/-- The evaluation of a statement: the bindings after it. -/
def evalS (ρ : Bds P) : Sm P → M P (Bds P)
  | .const x e => M.bind (evalE E K J ρ e) (fun v => M.pure ((x, .js v) :: ρ))
  | .state x e => M.bind (evalE E K J ρ e) (fun v => M.bind (stateVar E false v) (fun s => M.pure ((x, .ref s) :: ρ)))
  | .asg x e => M.bind (evalE E K J ρ e) (fun v => match Pkg04State06.find ρ x with
      | some (.ref s) => M.bind (setVarX E s false v) (fun _ => M.pure ρ)
      | _ => M.throw .typeError)
  | .set o k e => M.bind (evalE E K J ρ o) (fun w => M.bind (evalE E K J ρ e) (fun v => M.bind (setVal E w k v) (fun _ => M.pure ρ)))
  | .del o k => M.bind (evalE E K J ρ o) (fun w => M.bind (delVal E w k) (fun _ => M.pure ρ))
  | .push o e => M.bind (evalE E K J ρ o) (fun w => M.bind (evalE E K J ρ e) (fun v => M.bind (pushVal E w v) (fun _ => M.pure ρ)))
  | .setProto reflect o v => M.bind (evalE E K J ρ o) (fun w => M.bind (evalE E K J ρ v) (fun v => M.bind (setProtoOf K J reflect w v) (fun _ => M.pure ρ)))
  | .print e => M.bind (evalE E K J ρ e) (fun v => M.bind (printL (J.show_ v)) (fun _ => M.pure ρ))
  | .attempt s => fun h => (evalS ρ s h).bind (fun r => match r with
      | .ok _ h' => .ret (.ok ρ h')
      | .err x h' => M.bind (printL (J.thrown x)) (fun _ => M.pure ρ) h')

/-- The evaluation of statements in order: the bindings that they leave. -/
def evalP : List (Sm P) → Bds P → M P (Bds P)
  | [], ρ => M.pure ρ
  | s :: ss, ρ => M.bind (evalS E K J ρ s) (evalP ss)

/-- An event handler, or a script: statements outside every reaction (sec-reactivity-agent-state). -/
def script (ss : List (Sm P)) (ρ : Bds P) : M P Unit := M.bind (evalP E K J ss ρ) (fun _ => M.pure ())

/-- An effect whose function has the statements `ss` (sec-updatereaction). -/
def effectOf (ss : List (Sm P)) (ρ : Bds P) : Eff (SV P) := react .effect (Pkg04State06.bodyOf .effect (evalP E K J ss ρ))

end SvelteReactivity.Pkg04State07
