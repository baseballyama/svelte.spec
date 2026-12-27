/-
  Annex D.1, package 04-state-10 (sec-state-fields-runtime-client): classes with state fields, over the
  machine with state proxies of `StateExt*.lean` and the assignment of a state variable of
  `Pkg04State05.lean` (`setVarX`, `stateVar`, `getVar`).

  * `Rec`: an instance of a class, a function object, or the variables of the module, kept in the memory
    of the runtime. An instance has own properties and private elements. The source of a state
    field is the value of a private element, whose Private Name is the number of the field declaration
    (`slotKey`): a private state field and the private slot of a public one are the same thing.
  * `Prog.protoOwn`, `Prog.look`: the prototypes. A public state field is an accessor property of the
    prototype of its class, a method is a data property; `look` follows the prototype chain.
  * `getRef`, `setRef`: `o.x`, `o.#x`, and the assignments to them. The value of `setRef` is that of the
    assignment expression.
  * `Ex`, `evalF`: expressions; `Elem`, `run`: instances are created by the field initializers and the
    constructors of the base class and then of the subclass.

  ECMAScript is an oracle (`JS10`): conversions, operators and JSON text are parameters.

  Simplifications: an expression that an object is converted by calls no user code; classes have no static
  members, no accessors that the program declares, and no private members other than state fields; a
  function has one parameter; the argument of `super(...)` does not use `this`, and it is evaluated after the
  creation of the instance, which the program cannot observe; a function object has no properties that a
  program can read or write; the depth of the calls is bounded, with a `RangeError` at the bound. The
  methods of all classes exist from the start (`Prog.mem0`).

  Clause references: sec-state-fields-runtime-client, sec-state-runtime-client, sec-checkmutation,
  sec-createstateproxy, sec-get, sec-set.
-/
import SvelteReactivity.Pkg04State05

namespace SvelteReactivity.Pkg04State10

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State05

/-! ### Objects of the program -/

/-- A name of a property in the source: a string or an array index. Private Names and Symbols are not
  names of this kind (ECMA-262 6.1.7, 6.2.12). -/
inductive Key where
  | str (s : String)
  | idx (n : Nat)
  deriving DecidableEq, Repr

/-- The property key of a name. -/
def Key.pk : Key → PKey
  | .str s => .str s
  | .idx n => .idx n

/-- The kinds of records: an instance of a class, a function object, the variables of the module. -/
inductive Kind where
  | inst | fn | env
  deriving DecidableEq, Repr

/-- An object of the program. For an instance, `id` is its class and `els` holds its own properties and its
  private elements (ECMA-262 [[PrivateElements]]); for a function, `id` is its code, and an arrow
  function has the `this` of its creation in `els`. -/
structure Rec (P : Type) where
  kind : Kind
  id : Nat
  els : List (PKey × XJ P)

section records
variable {P : Type}

def Kind.num : Kind → Nat
  | .inst => 0
  | .fn => 1
  | .env => 2

/-- The entry of the memory for a record: a list of properties that starts with a mark. The object literals of
  a program have no Symbol key, so none of them has the mark. -/
def Rec.enc (r : Rec P) : HObj P := .ord false ((.sym 0, .ho r.kind.num) :: r.els) r.id

def Rec.dec : HObj P → Option (Rec P)
  | .ord false ((.sym 0, .ho 0) :: els) n => some ⟨.inst, n, els⟩
  | .ord false ((.sym 0, .ho 1) :: els) n => some ⟨.fn, n, els⟩
  | .ord false ((.sym 0, .ho 2) :: els) n => some ⟨.env, n, els⟩
  | _ => none

/-- The record with the address `a`. An object of the program is the value `.ext a`, whose identity is its
  address; CreateStateProxy returns it as it is when the oracle says that it is not a plain object
  (`OKind.other`, sec-createstateproxy). -/
def recAt (h : H P) (a : Nat) : Option (Rec P) := (h.objs[a]?).bind Rec.dec

/-- The class and the elements of the instance `a`. -/
def instAt (h : H P) (a : Nat) : Option (Nat × List (PKey × XJ P)) :=
  match recAt h a with
  | some ⟨.inst, c, els⟩ => some (c, els)
  | _ => none

/-- The Private Name under which an instance keeps the source of the state field with the declaration `d`
  (sec-state-fields-runtime-client). Private Names are unique, as Symbols are. -/
def slotKey (d : Nat) : PKey := .sym (d + 1)

/-- The source of the state field `d` of the instance `a`: "the source `s` of `o`" of step 2 and "the source `s`
  of `this`" of step 3 of sec-state-fields-runtime-client. -/
def slotOf (h : H P) (a d : Nat) : Option Nat :=
  match instAt h a with
  | some (_, els) => match propOf els (slotKey d) with
    | some (.ext s) => some s
    | _ => none
  | none => none

/-- The own property names of an object with these elements (ECMA-262 OrdinaryOwnPropertyKeys): private
  elements are no properties. -/
def ownNames : List (PKey × XJ P) → List Key
  | [] => []
  | (.str s, _) :: l => .str s :: ownNames l
  | (.idx n, _) :: l => .idx n :: ownNames l
  | (.sym _, _) :: l => ownNames l

/-- The own properties with their values. -/
def ownPairs : List (PKey × XJ P) → List (Key × XJ P)
  | [] => []
  | (.str s, v) :: l => (.str s, v) :: ownPairs l
  | (.idx n, v) :: l => (.idx n, v) :: ownPairs l
  | (.sym _, _) :: l => ownPairs l

/-- Creates an object. -/
def allocRec (r : Rec P) : M P Nat := fun h =>
  .ret (.ok h.objs.length { h with objs := h.objs ++ [r.enc] })

/-- Replaces the elements of the record `a`. -/
def setEls (a : Nat) (f : List (PKey × XJ P) → List (PKey × XJ P)) : M P Unit := fun h =>
  match recAt h a with
  | some r => .ret (.ok () { h with objs := lset h.objs a ({ r with els := f r.els } : Rec P).enc })
  | none => .ret (.ok () h)

/-- CreateDataProperty of an instance (ECMA-262 7.3.5), and the write of an own data property. -/
def putOwn (a : Nat) (k : Key) (v : XJ P) : M P Unit := setEls a (fun els => putKey els k.pk v)

/-- PrivateFieldAdd (ECMA-262 7.3.28): the instance gets the source of a state field; it throws a
  `TypeError` if the instance has one. -/
def addSlot (a d s : Nat) : M P Unit := fun h =>
  match instAt h a with
  | some (_, els) =>
    if (propOf els (slotKey d)).isSome then .ret (.err .typeError h)
    else setEls a (fun els => els ++ [(slotKey d, .ext s)]) h
  | none => .ret (.err .typeError h)

end records

/-! ### Programs -/

/-- The operations of ECMA-262 on values: ToBoolean and null for primitives, the binary operators, ToNumeric, a
  numeric value plus or minus one, String and Boolean values, the JSON text of an object with the given
  properties, what a program prints, and the value that a handler sees for an exception. -/
structure JS10 (P : Type) where
  truthy : P → Bool
  isNull : P → Bool
  bin : String → XJ P → XJ P → XJ P
  numeric : XJ P → XJ P
  step : Bool → XJ P → XJ P
  str : String → P
  bool : Bool → P
  json : List (Key × XJ P) → P
  «show» : XJ P → String
  thrown : Err → XJ P

/-- The oracle of `Pkg04State05.lean` that this one gives; `LOp.takes` uses it. -/
def JS10.js {P : Type} (J : JS10 P) : JS P where
  truthy := J.truthy
  isNull := J.isNull
  bin := fun op a b => M.pure (J.bin op a b)
  numeric := fun v => M.pure (J.numeric v)
  step := J.step
  print := fun v h => .ret (.ok () { h with log := h.log ++ [J.show v] })
  thrown := J.thrown

/-- What follows an object in a member expression: `.k`, or `.#x` in the body of the class `c`, which decides
  which class element `#x` is (ECMA-262 ResolvePrivateIdentifier). -/
inductive Acc where
  | pub (k : Key)
  | priv (c : Nat) (x : Key)
  deriving DecidableEq, Repr

/-- Expressions. A statement is an expression whose value is not used.
  `obj` is an object or array literal with primitive values; `gvar` a variable of the module;
  `new c a`: `new C(a)`; `callM o k a`: `o.k(a)`; `callV f t a`: a call of the value `f` with `this` = `t` (what a
  caller that has only the function does); `arrow f`: an arrow function with the code `f`; `keys`:
  `Object.keys`; `json`: `JSON.stringify`; `inn k o`: `k in o`; `hasOwn`: `Object.hasOwn`; `proto c k`: the
  kind of the own property `k` of `C.prototype`; `derived e`: the value of `e` evaluated by a derived that is created and read there. In the
  program of a reaction its reads count as reads of that reaction, which is not so in the language (such a derived is owned by the reaction,
  sec-reactivity-owned-sources); no theorem about reactions uses it. A derived of the machine is `fieldDer` (`Pkg04State10Machine.lean`). -/
inductive Ex (P : Type) where
  | undef
  | lit (p : P)
  | obj (arr : Bool) (ps : List (Key × P))
  | this
  | arg
  | gvar (n : Nat)
  | setG (n : Nat) (e : Ex P)
  | get (o : Ex P) (r : Acc)
  | set (o : Ex P) (r : Acc) (e : Ex P)
  | logic (o : Ex P) (r : Acc) (op : LOp) (e : Ex P)
  | comp (o : Ex P) (r : Acc) (op : String) (e : Ex P)
  | upd (o : Ex P) (r : Acc) (inc pre : Bool)
  | new (c : Nat) (a : Ex P)
  | callM (o : Ex P) (k : Key) (a : Ex P)
  | callV (f t a : Ex P)
  | arrow (f : Nat)
  | keys (o : Ex P)
  | json (o : Ex P)
  | inn (k : Key) (o : Ex P)
  | hasOwn (o : Ex P) (k : Key)
  | proto (c : Nat) (k : Key)
  | bin (op : String) (a b : Ex P)
  | seq (a b : Ex P)
  | ite (c a b : Ex P)
  | print (e : Ex P)
  | derived (e : Ex P)
  | attempt (e : Ex P)

/-- A state field declaration: its class, whether its name is private, its name, and whether its rune is
  `$state.raw`. -/
structure Field where
  cls : Nat
  priv : Bool
  name : Key
  raw : Bool
  deriving DecidableEq, Repr

/-- A method: its class, its name and its code. -/
structure Meth where
  cls : Nat
  name : Key
  code : Nat
  deriving DecidableEq, Repr

/-- What the creation of an instance evaluates: `state d e` is the declaration `d` of a state field with the
  argument `e` (`x = $state(e)`, or `this.x = $state(e)` in the constructor), `own k e` an ordinary class field, and
  `stmt e` another statement of the constructor. -/
inductive Elem (P : Type) where
  | state (d : Nat) (e : Ex P)
  | own (k : Key) (e : Ex P)
  | stmt (e : Ex P)

/-- A class: its superclass, the argument that its constructor gives to `super(...)`, its fields in order,
  and the statements of its constructor (after `super(...)`). -/
structure Cls (P : Type) where
  base : Option Nat
  superArg : Ex P
  elems : List (Elem P)
  ctor : List (Elem P)

/-- A program: ECMAScript, the state field declarations and the methods of all classes, the classes and the
  bodies of the functions. -/
structure Prog (P : Type) where
  js : JS10 P
  fields : List Field
  meths : List Meth
  cls : Nat → Cls P
  fns : Nat → Ex P

section prototypes
variable {P : Type} (C : Prog P)

/-- The state field declaration of the class `c` with a name, by number. -/
def Prog.decl (c : Nat) (priv : Bool) (x : Key) : Option Nat :=
  C.fields.findIdx? (fun f => decide (f.cls = c ∧ f.priv = priv ∧ f.name = x))

/-- Whether a state field is declared with `$state.raw`. -/
def Prog.rawOf (d : Nat) : Bool := match C.fields[d]? with
  | some f => f.raw
  | none => false

/-- An own property of a prototype object: the accessor of a state field, or a method. -/
inductive PProp where
  | acc (d : Nat)
  | meth (m : Nat)
  deriving DecidableEq, Repr

/-- The own properties of the prototype object of the class `c` (step 3 of sec-state-fields-runtime-client). -/
def Prog.protoOwn (c : Nat) (k : Key) : Option PProp :=
  match C.decl c false k with
  | some d => some (.acc d)
  | none => (C.meths.findIdx? (fun m => decide (m.cls = c ∧ m.name = k))).map .meth

/-- The classes whose prototype objects are on the prototype chain, from `c`. -/
def Prog.chain : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, c => c :: match (C.cls c).base with
    | some b => chain n b
    | none => []

/-- The prototype chain of an instance of `c`. A superclass is declared before its subclasses, so it has a
  smaller number (`Prog.Ordered`) and `c + 1` steps reach the end. -/
def Prog.anc (c : Nat) : List Nat := C.chain (c + 1) c

/-- The property that the lookup of `k` along the prototype chain finds. -/
def Prog.look (c : Nat) (k : Key) : Option PProp := (C.anc c).findSome? (fun b => C.protoOwn b k)

/-- The superclass of a class has a smaller number. -/
def Prog.Ordered : Prop := ∀ c b, (C.cls c).base = some b → b < c

end prototypes

/-! ### References -/

section refs
variable {P : Type} [DecidableEq P] (E : Env P) (C : Prog P)

/-- The getter of the state field `d` called with the receiver `a`: Get(s) for the source of `a`; a receiver
  without the field gives a `TypeError` (ECMA-262 PrivateGet). A private access `o.#x` is the same. -/
def getField (a d : Nat) : M P (XJ P) := fun h =>
  match slotOf h a d with
  | some s => getVar s h
  | none => .ret (.err .typeError h)

/-- The setter of the state field `d` called with the receiver `a`: CheckMutation(s) and
  Set(s, CreateStateProxy(v)), or Set(s, v) for `$state.raw`; its result is the value given to Set. -/
def setField (a d : Nat) (v : XJ P) : M P (XJ P) := fun h =>
  match slotOf h a d with
  | some s => setVarX E s (C.rawOf d) v h
  | none => .ret (.err .typeError h)

/-- [[Get]] of a public name (ECMA-262 OrdinaryGet): an own property of the instance, or the property that the
  prototype chain has, whose getter is called with the instance as the receiver. -/
def getPub (o : XJ P) (k : Key) : M P (XJ P) := fun h =>
  match o with
  | .undef => .ret (.err .typeError h)
  | .prim p => if C.js.isNull p then .ret (.err .typeError h) else .ret (.ok .undef h)
  | .ext a => match instAt h a with
    | some (c, els) => match propOf els k.pk with
      | some v => .ret (.ok v h)
      | none => match C.look c k with
        | some (.acc d) => getField a d h
        | some (.meth m) => .ret (.ok (.ext m) h)
        | none => .ret (.ok .undef h)
    | none => .ret (.ok .undef h)
  | o => vGet E o k.pk h

/-- The assignment of a property of an ordinary object, which is not a record. -/
def plainSet (i : Nat) (k : Key) (v : XJ P) : M P Unit := fun h =>
  if (recAt h i).isSome then .ret (.err .typeError h) else objSet E i k.pk v h

/-- [[Set]] of a public name (ECMA-262 OrdinarySet): an own data property is written; the setter that the
  prototype chain has is called with the instance as the receiver; otherwise the instance gets an own
  property. -/
def setPub (o : XJ P) (k : Key) (v : XJ P) : M P Unit := fun h =>
  match o with
  | .undef => .ret (.err .typeError h)
  | .prim p => if C.js.isNull p then .ret (.err .typeError h) else .ret (.ok () h)
  | .ext a => match instAt h a with
    | some (c, els) => match propOf els k.pk with
      | some _ => putOwn a k v h
      | none => match C.look c k with
        | some (.acc d) => M.bind (setField E C a d v) (fun _ => M.pure ()) h
        | _ => putOwn a k v h
    | none => .ret (.ok () h)
  | .prx i => proxySetX E i k.pk v h
  | .ho i => plainSet E i k v h

/-- The value of `o.k` or `o.#x`. -/
def getRef (o : XJ P) : Acc → M P (XJ P)
  | .pub k => getPub E C o k
  | .priv c x => match o, C.decl c true x with
    | .ext a, some d => getField a d
    | _, _ => M.throw .typeError

/-- The assignment `o.k = v` or `o.#x = v`; the result is the value of the assignment expression
  (state.field.assignment-value): the right operand for a public name (ECMA-262 13.15.2), and the
  value that Set gets for a private state field. -/
def setRef (o : XJ P) (r : Acc) (v : XJ P) : M P (XJ P) :=
  match r with
  | .pub k => M.bind (setPub E C o k v) (fun _ => M.pure v)
  | .priv c x => match o, C.decl c true x with
    | .ext a, some d => setField E C a d v
    | _, _ => M.throw .typeError

end refs

/-! ### Evaluation -/

/-- `this` and the argument of the running function. -/
structure Frame (P : Type) where
  this : XJ P
  arg : XJ P

/-- A call of the function with the code `f`; `new`; and the part of `new` that the class `c` performs on the
  instance `i` (its superclasses first). -/
inductive Req (P : Type) where
  | call (f : Nat) (this arg : XJ P)
  | new (c : Nat) (arg : XJ P)
  | init (c i : Nat) (arg : XJ P)

section eval
variable {P : Type} [DecidableEq P] (E : Env P) (C : Prog P)

/-- The variables of the module are the record after the methods. -/
def Prog.envAt : Nat := C.meths.length

def getG (n : Nat) : M P (XJ P) := fun h => .ret (.ok (match recAt h C.envAt with
  | some ⟨.env, _, els⟩ => (propOf els (.idx n)).getD .undef
  | _ => .undef) h)

def setG (n : Nat) (v : XJ P) : M P Unit := fun h =>
  match recAt h C.envAt with
  | some ⟨.env, _, _⟩ => setEls C.envAt (fun els => putKey els (.idx n) v) h
  | _ => .ret (.ok () h)

/-- [[Call]] of a value (ECMA-262 10.2.1): a method gets the `this` of the call, an arrow function has the
  `this` of its creation (state.field.this-binding). -/
def callVal (callF : Req P → M P (XJ P)) (f t v : XJ P) : M P (XJ P) := fun h =>
  match f with
  | .ext j => match recAt h j with
    | some ⟨.fn, code, els⟩ => callF (.call code ((propOf els (.sym 0)).getD t) v) h
    | _ => .ret (.err .typeError h)
  | _ => .ret (.err .typeError h)

/-- The names of the own enumerable properties, as an array of strings. -/
def Key.name : Key → String
  | .str s => s
  | .idx n => toString n

/-- Reads the elements of an instance; the programs apply these operations to instances only. -/
def withInst {α : Type} (o : XJ P) (f : Nat → List (PKey × XJ P) → M P α) : M P α := fun h =>
  match o with
  | .ext a => match instAt h a with
    | some (c, els) => f c els h
    | none => .ret (.err .typeError h)
  | _ => .ret (.err .typeError h)

/-- The evaluation of an expression; `callF` performs the calls. -/
def evalF (callF : Req P → M P (XJ P)) (fr : Frame P) : Ex P → M P (XJ P)
  | .undef => M.pure .undef
  | .lit p => M.pure (.prim p)
  | .obj arr ps => allocObj (.ord arr (ps.map (fun q => (q.1.pk, .prim q.2))) (if arr then ps.length else 0))
  | .this => M.pure fr.this
  | .arg => M.pure fr.arg
  | .gvar n => getG C n
  | .setG n e => M.bind (evalF callF fr e) (fun v => M.bind (setG C n v) (fun _ => M.pure v))
  | .get o r => M.bind (evalF callF fr o) (fun o => getRef E C o r)
  | .set o r e => M.bind (evalF callF fr o) (fun o => M.bind (evalF callF fr e) (fun v => setRef E C o r v))
  | .logic o r op e => M.bind (evalF callF fr o) (fun o => M.bind (getRef E C o r) (fun a =>
      if op.takes C.js.js a then M.bind (evalF callF fr e) (fun v => setRef E C o r v) else M.pure a))
  | .comp o r op e => M.bind (evalF callF fr o) (fun o => M.bind (getRef E C o r) (fun a =>
      M.bind (evalF callF fr e) (fun b => setRef E C o r (C.js.bin op a b))))
  | .upd o r inc pre => M.bind (evalF callF fr o) (fun o => M.bind (getRef E C o r) (fun a =>
      M.bind (setRef E C o r (C.js.step inc (C.js.numeric a))) (fun v => M.pure (if pre then v else C.js.numeric a))))
  | .new c a => M.bind (evalF callF fr a) (fun v => callF (.new c v))
  | .callM o k a => M.bind (evalF callF fr o) (fun o => M.bind (getRef E C o (.pub k)) (fun f =>
      M.bind (evalF callF fr a) (fun v => callVal callF f o v)))
  | .callV f t a => M.bind (evalF callF fr f) (fun f => M.bind (evalF callF fr t) (fun t =>
      M.bind (evalF callF fr a) (fun v => callVal callF f t v)))
  | .arrow f => M.bind (allocRec ⟨.fn, f, [(.sym 0, fr.this)]⟩) (fun j => M.pure (.ext j))
  | .keys o => M.bind (evalF callF fr o) (fun o => withInst o (fun _ els =>
      allocObj (.ord true ((ownNames els).zipIdx.map (fun q => (.idx q.2, .prim (C.js.str q.1.name)))) (ownNames els).length)))
  | .json o => M.bind (evalF callF fr o) (fun o => withInst o (fun _ els => M.pure (.prim (C.js.json (ownPairs els)))))
  | .inn k o => M.bind (evalF callF fr o) (fun o => withInst o (fun c els =>
      M.pure (.prim (C.js.bool ((propOf els k.pk).isSome || (C.look c k).isSome)))))
  | .hasOwn o k => M.bind (evalF callF fr o) (fun o => withInst o (fun _ els =>
      M.pure (.prim (C.js.bool (propOf els k.pk).isSome))))
  | .proto c k => M.pure (.prim (C.js.str (match C.protoOwn c k with
      | some (.acc _) => "accessor" | some (.meth _) => "method" | none => "none")))
  | .bin op a b => M.bind (evalF callF fr a) (fun v => M.bind (evalF callF fr b) (fun w => M.pure (C.js.bin op v w)))
  | .seq a b => M.bind (evalF callF fr a) (fun _ => evalF callF fr b)
  | .ite c a b => M.bind (evalF callF fr c) (fun v => if C.js.js.truthyJ v then evalF callF fr a else evalF callF fr b)
  | .print e => M.bind (evalF callF fr e) (fun v => M.bind (C.js.js.print v) (fun _ => M.pure .undef))
  | .derived e => fun h => (evalF callF fr e (startRun .derived h)).bind (fun r =>
      .ret (onMem (fun m => { m with rx := h.rx, untrack := h.untrack, owned := h.owned }) r))
  | .attempt e => fun h => (evalF callF fr e h).bind (fun r => match r with
      | .ok v h' => .ret (.ok v h')
      | .err x h' => .ret (.ok (C.js.thrown x) h'))

/-- One element of the creation of the instance `i` (step 1 of sec-state-fields-runtime-client): a state field
  declaration creates a source with CreateStateProxy(v), or `v` for `$state.raw`. -/
def execElem (ev : Ex P → M P (XJ P)) (i : Nat) : Elem P → M P Unit
  | .state d e => M.bind (ev e) (fun v => M.bind (stateVar E (C.rawOf d) v) (fun s => addSlot i d s))
  | .own k e => M.bind (ev e) (fun v => putOwn i k v)
  | .stmt e => M.bind (ev e) (fun _ => M.pure ())

def execElems (ev : Ex P → M P (XJ P)) (i : Nat) : List (Elem P) → M P Unit
  | [] => M.pure ()
  | x :: l => M.bind (execElem E C ev i x) (fun _ => execElems ev i l)

/-- The calls at depth `n` of the stack. The fields of a class are initialized when `super(...)` has returned, and
  then the constructor continues (ECMA-262 InitializeInstanceElements). -/
def run : Nat → Req P → M P (XJ P)
  | 0, _ => M.throw .rangeError
  | n + 1, .call f t a => evalF E C (run n) ⟨t, a⟩ (C.fns f)
  | n + 1, .new c a => M.bind (allocRec ⟨.inst, c, []⟩) (fun i => M.bind (run n (.init c i a)) (fun _ => M.pure (.ext i)))
  | n + 1, .init c i a =>
    M.bind (match (C.cls c).base with
      | some b => M.bind (evalF E C (run n) ⟨.undef, a⟩ (C.cls c).superArg) (fun v =>
          M.bind (run n (.init b i v)) (fun _ => M.pure ()))
      | none => M.pure ()) (fun _ =>
    M.bind (execElems E C (evalF E C (run n) ⟨.ext i, .undef⟩) i (C.cls c).elems) (fun _ =>
    M.bind (execElems E C (evalF E C (run n) ⟨.ext i, a⟩) i (C.cls c).ctor) (fun _ => M.pure .undef)))

/-- The evaluation of an expression with a call stack of depth `n`. -/
def eval (n : Nat) (fr : Frame P) (e : Ex P) : M P (XJ P) := evalF E C (run E C n) fr e

/-- An expression as the body of a reaction or of an event handler of the module. -/
def body (n : Nat) (e : Ex P) : M P Unit := M.bind (eval E C n ⟨.undef, .undef⟩ e) (fun _ => M.pure ())

/-- The memory at the start: the methods, which are function objects, and the variables of the module. -/
def Prog.mem0 : H P :=
  ⟨[], C.meths.map (fun m => (⟨.fn, m.code, []⟩ : Rec P).enc) ++ [(⟨.env, 0, []⟩ : Rec P).enc], 1, none, 0, false, [], [], [], []⟩

end eval

end SvelteReactivity.Pkg04State10
