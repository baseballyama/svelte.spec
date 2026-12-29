/-
  Annex D.1, package 00-front-30: programs with all kinds of ECMAScript values, over the state proxies of `StateExt*.lean`
  (conformance.runtime.client; sec-state-proxies, sec-state-variables, sec-state-fields-runtime-client, sec-snapshot, sec-evaluateeager).

  * The values are those of `XJ`: `undefined`, primitives (`Prim`), state proxies, and objects by identity. The store counts the
    identities: an object or array literal is `.ho a` (a plain object, which CreateStateProxy proxies), and a function, a class or an
    instance is `.ext a` (which it returns as it is), where `a` is the address in the memory.
  * `Ex`: expressions and statements, with closures, destructuring patterns with defaults and rest, classes with state fields,
    `$state`, `$state.raw`, `$derived`, `$state.snapshot`, `$state.eager`, `untrack`, exceptions, and functions of the host.
  * `evalN`: the evaluation. The operations on state are those of `StateExtProxy.lean` and `Pkg04State05.lean`: a property source of a
    state proxy is created when the property is read.
  * An evaluation has a mode (`Cx.base`). An event handler and an effect may write. A derived and an expression of a template
    run in the mode `some n`: they may change only the objects that they made themselves (those with a number from `n` on that no derived
    made in between, `Own`), and write no state. An evaluation that does more ends with `ban`; the theorems about second evaluations do not hold for it.
  * The signals of the store (`Pkg00Front30Store.lean`): 0 is the memory cell, `2 * s + 2` is the source `s` of `StateExt*.lean`
    (`src`), and `2 * a + 1` is the derived whose function is the object with the address `a` (`derS`). So a number tells what a signal is.

  * Classes are those of ECMA-262: the methods, accessors and state fields are properties of a prototype, which is an object of the memory with a link to
    the prototype of the parent. An accessor property is a property whose value is a record of the kind `acc`, which no program sees (`useG`).
    A state field is an accessor on the prototype and a signal of the instance (step 3 of sec-state-fields-runtime-client).
  * `Cx.deep` bounds the nesting of calls and expressions; at the bound a RangeError is thrown, as an engine does when its stack is full. `Cx.loops` bounds the
    iterations of one loop; the evaluation that needs more ends with `ban`. Both are parameters: every theorem holds for all of them.

  Simplifications: prototypes of plain objects and arrays have no properties that a program can see, except the methods of arrays
  that the program has as functions (`Cx.lib`); the prototype of a class cannot be reached as a value; a constructor returns its instance; `this` before
  `super()` is the instance; an access of a private name on another object is one of a missing property; a snapshot of an instance of a class is the instance. A
  property of a state proxy whose value is an accessor has a source as well, which only `delete` writes. A name is resolved before the evaluation; the temporal
  dead zone is that of `letU` (a variable that is declared and not initialized).
-/
import SvelteReactivity.Pkg00Front30Prim
import SvelteReactivity.Pkg04State05
import SvelteReactivity.Pkg04State06

namespace SvelteReactivity.Pkg00Front30

open SvelteReactivity.StateExt
open SvelteReactivity.Pkg04State05 (putKey setVarX proxySetX objSet objDel)
open SvelteReactivity.Pkg04State06 (beginRun backTo)

/-- A value (sec-reactivity-equality). -/
abbrev XV := XJ Prim
/-- The memory. -/
abbrev HH := H Prim
/-- An operation of the runtime. -/
abbrev MM (α : Type) := M Prim α

/-! ## Functions, classes and instances

They are objects of the memory that CreateStateProxy does not proxy: the value is `.ext a` (as in `Pkg04State10.lean`, where the mark of a record is
an address; here it is a Number, so that every object reference in the memory is an object of the program). -/

/-- An instance or a prototype, a function, a class; and what a property holds that is no value: an accessor, a state field, a raw state field, a derived field. -/
inductive Kind where
  | inst | fn | env | acc | sta | raw | dsl
deriving DecidableEq, Repr

def Kind.num : Kind → Int
  | .inst => 0
  | .fn => 1
  | .env => 2
  | .acc => 3
  | .sta => 4
  | .raw => 5
  | .dsl => 6

/-- A function has the number of its code, and its scope in `els`. An instance has its own properties and its signals (`slotK`), and a link to its prototype (`clsK`).
    A prototype has its methods and accessors, the class (`conK`), and the link to the prototype of the parent. A class has its number, its constructor (`ctorK`, a function
    for its scope), its prototype (`protoK`), its static properties and the link to its parent. An accessor has its functions (`getK`, `setK`). A state field has the number of its slot. -/
structure Rec where
  kind : Kind
  id : Nat
  els : List (PKey × XV)

/-- Keys that no program can name: a Symbol `n` of a program has the key `symK n`. -/
def clsK : PKey := .sym 0
def ctorK : PKey := .sym 2
def protoK : PKey := .str "prototype"
def conK : PKey := .str "constructor"
def getK : PKey := .str "get"
def setK : PKey := .str "set"
/-- In a scope: the object whose method runs (HomeObject, ECMA-262 10.2). -/
def homeK : PKey := .str "home"
/-- In the scope of the function of a derived: whether the derived was created while a reaction ran, which then owns it (sec-createderived). -/
def ownK : PKey := .str "owner"
def slotK (s : Nat) : PKey := .sym (2 * s + 4)
def symK (n : Nat) : PKey := .sym (2 * n + 1)
/-- `Symbol.toPrimitive` and `Symbol.iterator`. -/
def primK : PKey := symK 0
def iterK : PKey := symK 1

def Rec.enc (r : Rec) : HObj Prim := .ord false ((.sym 0, .prim (.big r.kind.num)) :: r.els) r.id

def Rec.dec : HObj Prim → Option Rec
  | .ord false ((.sym 0, .prim (.big 0)) :: els) n => some ⟨.inst, n, els⟩
  | .ord false ((.sym 0, .prim (.big 1)) :: els) n => some ⟨.fn, n, els⟩
  | .ord false ((.sym 0, .prim (.big 2)) :: els) n => some ⟨.env, n, els⟩
  | .ord false ((.sym 0, .prim (.big 3)) :: els) n => some ⟨.acc, n, els⟩
  | .ord false ((.sym 0, .prim (.big 4)) :: els) n => some ⟨.sta, n, els⟩
  | .ord false ((.sym 0, .prim (.big 5)) :: els) n => some ⟨.raw, n, els⟩
  | .ord false ((.sym 0, .prim (.big 6)) :: els) n => some ⟨.dsl, n, els⟩
  | _ => none

/-- The record at the address `a`. -/
def recAt (h : HH) (a : Nat) : Option Rec := (h.objs[a]?).bind Rec.dec

/-- Creates a record. -/
def allocRec (r : Rec) : MM Nat := fun h => .ret (.ok h.objs.length { h with objs := h.objs ++ [r.enc] })

/-- Replaces the elements of the record `a`. -/
def setEls (a : Nat) (f : List (PKey × XV) → List (PKey × XV)) : MM Unit := fun h =>
  match recAt h a with
  | some r => .ret (.ok () { h with objs := lset h.objs a ({ r with els := f r.els } : Rec).enc })
  | none => .ret (.ok () h)

/-- No object comes from outside the program: the oracle of `StateExtCore.lean` for foreign objects knows only that functions and
    instances are not plain. -/
def T0 : TOracle Prim where
  gop := fun _ _ => none
  has := fun _ _ => false
  inh := fun _ _ => none
  ext := fun _ => true
  keys := fun _ => []
  kind := fun _ => .other
  toJSON := fun _ => none
  entries := fun _ => []
  clone := fun _ => false
  cloneOf := id
  objProto := 0
  arrProto := 0

/-- The invariants of Proxy objects (ECMA-262 10.5). No object of these programs is frozen, and only the `length` of an array is not
    configurable, so only `delete` can fail. -/
def inv0 : PInv Prim where
  set := fun _ _ => true
  del := fun _ td => match td with | some (.data _ _ _ false) => false | _ => true
  keys := fun _ _ _ => true
  gop := fun _ _ _ => true
  define := fun _ _ _ => true

/-- The environment of the operations on proxies. -/
def E0 : Env Prim where
  O := O
  T := T0
  dev := false
  fns := fun _ _ _ => M.pure .undef
  toPrim := fun _ => M.pure (.num ⟨nanBits⟩)
  inv := inv0

/-! ## Programs -/

/-- The bindings of a scope: the key `.idx x` is the variable `x`, `.str "this"` is `this`. A value is the value of a constant, the address
    of the cell of a variable that is assigned (`.ho a`), or the number of a signal (a BigInt). -/
abbrev Scope := List (PKey × XV)

mutual
/-- Expressions and statements. A declaration has the statements after it as its last part.
    * `var`, `cell`, `sig`, `der`: a constant, a variable that is assigned, a state variable, a derived;
    * `letv`, `letC`, `letS raw`, `letD x f`: their declarations; `f` is the function of the derived;
    * `asgC`, `asgS raw`, `asgD`: assignments; `letP`: a declaration with a pattern;
    * `arr`: an array literal, `true` for a spread element; `obj`: an object literal, with no key for a spread;
    * `opt o x b`: `o?.…`: `undefined` if `o` is nullish, or else `b` with `x` for its value;
    * `letU x b`: a variable in its temporal dead zone, and `iniC x e` its initialization; `cell` and `asgC` throw a ReferenceError before it;
    * `fn f`: a function with the code `f`; `cls c`: a class; `callM o k as`: `o[k](...as)`; `callT f t as`: `f.call(t, ...as)`;
    * `acc g s`: the accessor of an object literal (`get k() {}`, `set k(v) {}`), as the value of the property;
    * `sup k`: `super[k]`; `supC as`: `super(...as)`, with the new `this` as its value; `app`: the call of the function 0 of the scope with the values after it, for calls that the language makes itself;
    * `lab l e`: a labelled statement, which `brk l` leaves; `fin a b`: `try { a } finally { b }`;
    * `str`: the conversion of a template literal; `whl`: a loop; `host f as`: a function of the host;
    * `print l e`: `console.log(l, show(e))`. -/
inductive Ex where
  | undef | lit (p : Prim) | this
  | var (x : Nat) | cell (x : Nat) | sig (x : Nat) | der (x : Nat)
  | letv (x : Nat) (e b : Ex) | letC (x : Nat) (e b : Ex) | letS (raw : Bool) (x : Nat) (e b : Ex) | letD (x f : Nat) (b : Ex)
  | letP (p : Pt) (e b : Ex)
  | asgC (x : Nat) (e : Ex) | asgS (raw : Bool) (x : Nat) (e : Ex) | asgD (x : Nat) (e : Ex) | letU (x : Nat) (b : Ex) | iniC (x : Nat) (e : Ex)
  | arr (es : List (Bool × Ex)) | obj (kvs : List (Option Ex × Ex))
  | get (o k : Ex) | opt (o : Ex) (x : Nat) (b : Ex) | set (o k e : Ex) | del (o k : Ex) | has (k o : Ex) | keys (o : Ex)
  | fn (f : Nat) | cls (c : Nat) | call (f : Ex) (as : List (Bool × Ex)) | callM (o k : Ex) (as : List (Bool × Ex)) | new (c : Ex) (as : List (Bool × Ex))
  | callT (f t : Ex) (as : List (Bool × Ex)) | acc (g s : Option Nat) | sup (k : Ex) | supC (as : List (Bool × Ex)) | app
  | un (op : String) (e : Ex) | bin (op : String) (a b : Ex) | str (e : Ex)
  | and (a b : Ex) | or (a b : Ex) | coal (a b : Ex) | cond (c a b : Ex)
  | seq (a b : Ex) | thr (e : Ex) | try_ (a : Ex) (x : Nat) (b : Ex) | ret (e : Ex) | whl (c b : Ex)
  | lab (l : Nat) (e : Ex) | brk (l : Nat) | fin (a b : Ex)
  | untrack (e : Ex) | snap (e : Ex) | eager (e : Ex) | host (f : Nat) (as : List (Bool × Ex)) | print (l : String) (e : Ex)

/-- Destructuring patterns (ECMA-262 14.3.3), as a list of what is taken from the value: `prop k d p q` matches the property `k` (or the
    default `d` if it is `undefined`) with `p`, and the value with the rest `q`; `elem` is the same for the element `i` of an iterable;
    `restO` is `...r` in an object pattern, without the keys taken before, and `restA` in an array pattern; `iter m p` matches the array of the first `m` values
    (or of all) of an iterable that is no array, whose iterator it closes, and an array itself. A leaf declares a constant, a
    variable, or a state variable (sec-initializestatedeclarator). -/
inductive Pt where
  | done
  | var (x : Nat) | cell (x : Nat) | sig (raw : Bool) (x : Nat)
  | prop (k : PKey) (d : Option Ex) (p q : Pt)
  | elem (i : Nat) (d : Option Ex) (p q : Pt)
  | restO (used : List PKey) (p : Pt)
  | restA (i : Nat) (p : Pt)
  | iter (m : Option Nat) (p : Pt)
end

instance : Inhabited Ex := ⟨.undef⟩
instance : Inhabited Pt := ⟨.done⟩

/-- A function: its parameters with their defaults, a rest parameter, its body, and whether it is an arrow function. -/
structure FnD where
  params : List (Pt × Option Ex)
  rest : Option Nat
  body : Ex
  arrow : Bool

/-- A field of a class: an ordinary one, a state field, or a derived field (with the code of its function in `code`). `slot` is the
    Private Name under which an instance keeps the signal. -/
inductive FieldK where
  | plain | state (raw : Bool) (slot : Nat) | der (slot code : Nat)

/-- A method, or an accessor with a getter, a setter or both. -/
inductive MemK where
  | meth (code : Nat) | acc (g s : Option Nat)

/-- A class: its fields and members, its constructor, the expression after `extends`, the static members and fields, and the variable for its name. -/
structure ClsD where
  fields : List (PKey × FieldK × Ex)
  meths : List (PKey × MemK)
  ctor : Option Nat
  parent : Option Ex := none
  statics : List (PKey × MemK) := []
  sfields : List (PKey × FieldK × Ex) := []
  name : Option Nat := none

/-- The static part of a program, the functions of the host, and the mode of the evaluation. -/
structure Cx where
  fns : Nat → FnD
  cls : Nat → ClsD
  /-- The methods of arrays, as functions of the program. -/
  lib : PKey → Option Nat
  host : Nat → List XV → MM XV
  base : Option Nat
  /-- The size of the stack: the nesting of calls and expressions at which a RangeError is thrown. -/
  deep : Nat := 2000
  /-- The bound on the iterations of one loop, on the elements of one iterable, on the ancestors of a class and on the nesting of a snapshot. -/
  loops : Nat := 1000000
  /-- The signals whose [[Equals]] is SafeEquals (sec-safeequals): those of a component in legacy mode. -/
  safe : Nat → Bool := fun _ => false

/-- The entry of the memory after the objects that the deriveds made which ran at one read: from `lo` on. -/
def fence (lo : Nat) : HObj Prim := .mapOf (.ext lo)

/-- A derived that ran at a read made the object `a`. No program makes a `Map` (`T0`), so a fence is the only object of this kind. -/
def fenced (os : List (HObj Prim)) (a : Nat) : Bool := os.zipIdx.any fun q => match q.1 with
  | .mapOf (.ext lo) => decide (lo ≤ a ∧ a ≤ q.2)
  | _ => false

/-- The object `a` was made by the evaluation that started with `n` objects, itself. -/
def Own (n : Nat) (h : HH) (a : Nat) : Bool := decide (n ≤ a) && !fenced h.objs a

/-- The evaluation may change the object. -/
def Cx.may (C : Cx) (h : HH) (a : Nat) : Bool := match C.base with | none => true | some n => Own n h a

/-! ## Abrupt completions -/

/-- How a statement ends early: an exception, `return`, `break` to a label, or `ban`: the evaluation did what its mode forbids, needs more than `Cx.loops`
    iterations, or used a name that no declaration has. `ban` is not an exception of the program, and nothing catches it. -/
inductive Ab where
  | thr (v : XV) | ret (v : XV) | brk (l : Nat) | ban

/-- An operation of a program. -/
abbrev J (α : Type) := MM (Except Ab α)

def okJ {α : Type} (a : α) : J α := M.pure (.ok a)
def endJ {α : Type} (x : Ab) : J α := M.pure (.error x)
def banJ {α : Type} : J α := endJ .ban
def bindJ {α β : Type} (m : J α) (f : α → J β) : J β := M.bind m fun r => match r with
  | .ok a => f a
  | .error x => endJ x

/-- Throws a new error object. -/
def throwN {α : Type} (name msg : String) : J α :=
  M.bind (allocRec ⟨.inst, 0, [(.str "name", .prim (.str name)), (.str "message", .prim (.str msg))]⟩) fun a => endJ (.thr (.ext a))

def typeErr {α : Type} : J α := throwN "TypeError" ""

/-- The signal of the source `s`. -/
def src (s : Nat) : Nat := 2 * s + 2

/-- The signal of the derived with the function at `a`. -/
def derS (a : Nat) : Nat := 2 * a + 1

/-- A program over the sources of `StateExt*.lean` as one over the signals. -/
def dbl {α : Type} : Prg (SV Prim) α → Prg (SV Prim) α
  | .ret a => .ret a
  | .get s k => .get (src s) fun v => dbl (k v)
  | .peek s k => .peek (src s) fun v => dbl (k v)
  | .set s v k => .set (src s) v (dbl k)

/-- An operation of the runtime over the signals, with its exception as a result. -/
def raw {α : Type} (m : MM α) : MM (Except Err α) := fun h => (dbl (m h)).bind fun r => match r with
  | .ok a h' => .ret (.ok (.ok a) h')
  | .err e h' => .ret (.ok (.error e) h')

/-- An exception of the runtime is one of the program. -/
def back {α : Type} : Except Err α → J α
  | .ok a => okJ a
  | .error .typeError => typeErr
  | .error .rangeError => throwN "RangeError" ""
  | .error (.rt c) => throwN "Svelte error" c

/-- An operation of the runtime in a program. -/
def lift {α : Type} (m : MM α) : J α := M.bind (raw m) back

/-- Only in a mode that may write state. -/
def Cx.rw {α : Type} (C : Cx) (m : J α) : J α := match C.base with | none => m | some _ => banJ

/-- Looks at the memory. -/
def withH {α : Type} (f : HH → J α) : J α := fun h => f h h

/-- Only if the evaluation may change the object `a`. -/
def Cx.onto {α : Type} (C : Cx) (a : Nat) (m : J α) : J α := withH fun h => if C.may h a then m else banJ

/-! ## Signals -/

/-- What a derived holds after its function has thrown `v`. -/
def thrown (v : XV) : SV Prim := .mem ⟨[], [], 0, none, 0, false, [], [], [], [(0, .js v)]⟩

/-- A read of a derived: its value, or its exception (sec-get). -/
def fromSV : SV Prim → Except Ab XV
  | .js v => .ok v
  | .mem h => .error (.thr (match h.inits with | (_, .js v) :: _ => v | _ => .undef))
  | _ => .ok .undef

/-- The memory after the read of a derived that left `h'`: back in the running reaction, with a fence if objects were made. -/
def resume (h h' : HH) : HH := backTo h (if h.objs.length < h'.objs.length then { h' with objs := h'.objs ++ [fence h.objs.length] } else h')

/-- Reads the derived with the function at `a` (sec-get). The world goes to the memory cell before, because the function of the derived can
    run now and create objects, and comes back after it, in the running reaction again. -/
def readD (a : Nat) : J XV := fun h =>
  let k := fun v => Prg.peek cell fun w => match w with
    | .mem h' => .ret (.ok (fromSV v) (resume h h'))
    | _ => .ret (.ok (.error .ban) h)
  .set cell (.mem h) (if h.untrack then .peek (derS a) k else .get (derS a) k)

/-- SafeEquals (sec-safeequals): an object equals nothing, not even itself, and `NaN` equals `NaN`. -/
def safeV : XV → XV → Bool
  | .undef, .undef => true
  | .prim p, .prim q => decide (p = q) || p.strictEq q
  | _, _ => false

/-- SafeEquals on what signals hold. A derived that threw holds no value. -/
def svSafe : SV Prim → SV Prim → Bool
  | .js a, .js b => safeV a b
  | _, _ => false

/-- InternalSet for a source with SafeEquals. The store has the same test for a source that was written; the initial value of a source is in the memory. -/
def setSafe (s : Nat) (v : SV Prim) : MM Unit := fun h =>
  .peek s fun cur => if s < h.nsrc ∧ svSafe (M.resolve h s cur) v = false then .set s v (.ret (.ok () h)) else .ret (.ok () h)

/-- An assignment to a state variable: in legacy mode the variable keeps the value as it is and has SafeEquals (sec-safeequals), and
    CheckMutation does nothing. -/
def asgVar (C : Cx) (s : Nat) (raw : Bool) (v : XV) : MM XV :=
  if C.safe (src s) then M.bind (setSafe s (.js v)) fun _ => M.pure v else setVarX E0 s raw v

/-- Assigns `v` to the derived with the function at `a` (sec-assignderived). Its function can run before, as for `readD`. -/
def writeD (a : Nat) (v : XV) : J XV := fun h =>
  .set cell (.mem h) (.set (derS a) (.js v) (.peek cell fun w => match w with
    | .mem h' => .ret (.ok (.ok v) (resume h h'))
    | _ => .ret (.ok (.error .ban) h)))

/-- The number that a declaration of a signal keeps. -/
def numOf : Option XV → Option Nat
  | some (.prim (.big n)) => some n.toNat
  | _ => none

/-- A source that exists: `f` gets its number. A number that no source has is no declaration. -/
def withSig {α : Type} (v : Option XV) (f : Nat → J α) : J α := withH fun h => match numOf v with
  | some n => if n < h.nsrc then f n else banJ
  | none => banJ

/-- A derived. -/
def withDer (v : Option XV) : J XV := match numOf v with
  | some n => readD n
  | none => banJ

/-- An assignment to a derived. -/
def setDer (v : Option XV) (w : XV) : J XV := match numOf v with
  | some n => writeD n w
  | none => banJ

/-- A new derived. Its record keeps whether it has an owner: an exception of a derived with an owner goes to the code that needs its value
    (sec-handleerror), and that of another one is only the value of the derived. -/
def newDer (code : Nat) (ρ : Scope) : J Nat := withH fun h => lift (allocRec ⟨.fn, code, (ownK, .prim (.bool h.rx.isSome)) :: ρ⟩)

/-- An evaluation of the derived `s` for the check of a reaction that ended with an exception throws it there: the derived has an owner, and no boundary is between them
    (step 4.a.i of sec-isdirty, sec-handleerror). -/
def raisesV (w : SV Prim) (s : Nat) (v : SV Prim) : Bool := match w, v with
  | .mem h, .mem _ => decide (s % 2 = 1) && (match recAt h (s / 2) with
    | some r => decide (propOf r.els ownK = some (.prim (.bool true)))
    | none => false)
  | _, _ => false

/-- What a declaration of a signal keeps: the number of the source, or the address of the function of the derived. -/
def sigV (s : Nat) : XV := .prim (.big s)

/-! ## Objects -/

/-- ToBoolean (ECMA-262 7.1.2). -/
def truthyV : XV → Bool
  | .undef => false
  | .prim p => p.truthy
  | _ => true

def nullish : XV → Bool
  | .undef | .prim .null => true
  | _ => false

/-- What evaluates an expression with a smaller bound. -/
abbrev Run := Ex → Scope → J XV

/-- A call that the language makes itself (a getter, `toString`, `next`): one more level of the stack. -/
def appE (ev : Run) (f this : XV) (vs : List XV) : J XV := ev .app ((.str "this", this) :: (.idx 0, f) :: vs.map fun v => (.idx 1, v))

/-- The property `k` of the object `a` or of one of its prototypes (OrdinaryGet, ECMA-262 10.1.8.1), of at most `n`. -/
def findP (h : HH) (k : PKey) : Nat → Nat → Option XV
  | 0, _ => none
  | n + 1, a => match recAt h a with
    | some r => match propOf r.els k with
      | some v => some v
      | none => match propOf r.els clsK with
        | some (.ext p) => findP h k n p
        | _ => none
    | none => none

/-- The object `p` is on the prototype chain of `v` (OrdinaryHasInstance, ECMA-262 7.3.22). -/
def onChain (h : HH) (p : XV) : Nat → XV → Bool
  | 0, _ => false
  | n + 1, .ext a => match recAt h a with
    | some r => match propOf r.els clsK with
      | some q => decide (q = p) || onChain h p n q
      | none => false
    | none => false
  | _, _ => false

/-- What the instance `this` keeps for its state field or derived field with the slot `s`. -/
def slotOf (h : HH) (this : XV) (s : Nat) : Option XV := match this with
  | .ext a => (recAt h a).bind fun r => propOf r.els (slotK s)
  | _ => none

/-- The value of a property that holds `v`, for the receiver `this`: the result of its getter; the signal of a state field (step 3 of
    sec-state-fields-runtime-client). -/
def useG (ev : Run) (this v : XV) : J XV := match v with
  | .ext a => withH fun h => match recAt h a with
    | some ⟨.acc, _, els⟩ => match propOf els getK with
      | some g => appE ev g this []
      | none => okJ .undef
    | some ⟨.sta, s, _⟩ => withSig (slotOf h this s) fun s => lift (getVar s)
    | some ⟨.raw, s, _⟩ => withSig (slotOf h this s) fun s => lift (getVar s)
    | some ⟨.dsl, s, _⟩ => withDer (slotOf h this s)
    | _ => okJ v
  | v => okJ v

/-- [[Get]] (ECMA-262 10.1.8; sec-stateproxyget for a state proxy; step 3 of sec-state-fields-runtime-client for a state field). -/
def getV (C : Cx) (ev : Run) (o : XV) (k : PKey) : J XV := match o with
  | .undef | .prim .null => typeErr
  | .prim (.str s) => okJ (match k with
    | .idx i => match s.toList[i]? with | some c => .prim (.str (String.singleton c)) | none => .undef
    | k => if k = .length then .prim (.nat s.length) else .undef)
  | .prim _ => okJ .undef
  | .ext a => withH fun h => match findP h k C.loops a with
    | some v => useG ev (.ext a) v
    | none => okJ .undef
  | o => bindJ (lift (vGet E0 o k)) (useG ev o)

/-- What the property `k` of the object `i` that is no instance holds. -/
def ownV (h : HH) (i : Nat) (k : PKey) : XV := match h.objs[i]? with
  | some (.ord _ ps _) => (propOf ps k).getD .undef
  | _ => .undef

/-- The object that the state proxy `i` has for its target. -/
def targetV (h : HH) (i : Nat) (k : PKey) : XV := match h.prx[i]? with
  | some ⟨.ho a, _, _, _, _⟩ => ownV h a k
  | _ => .undef

/-- A write to a property that holds `w`: its setter runs, a state field writes its signal, and `own` is what is done otherwise. An accessor without a setter
    throws, since all code is strict. -/
def useS (C : Cx) (ev : Run) (this w v : XV) (own : J Unit) : J Unit := match w with
  | .ext b => withH fun h => match recAt h b with
    | some ⟨.acc, _, els⟩ => match propOf els setK with
      | some g => bindJ (appE ev g this [v]) fun _ => okJ ()
      | none => typeErr
    | some ⟨.sta, s, _⟩ => withSig (slotOf h this s) fun s => C.rw (bindJ (lift (setVarX E0 s false v)) fun _ => okJ ())
    | some ⟨.raw, s, _⟩ => withSig (slotOf h this s) fun s => C.rw (bindJ (lift (setVarX E0 s true v)) fun _ => okJ ())
    | some ⟨.dsl, s, _⟩ => C.rw (bindJ (setDer (slotOf h this s) v) fun _ => okJ ())
    | _ => own
  | _ => own

/-- [[Set]] (ECMA-262 10.1.9; sec-stateproxyset; the setter of a state field). -/
def setV (C : Cx) (ev : Run) (o : XV) (k : PKey) (v : XV) : J Unit := match o with
  | .undef | .prim _ => typeErr
  | .ext a => withH fun h => match recAt h a with
    | some ⟨.fn, _, _⟩ => banJ
    | _ => useS C ev (.ext a) ((findP h k C.loops a).getD .undef) v (C.onto a (lift (setEls a fun els => putKey els k v)))
  | .ho i => withH fun h => useS C ev (.ho i) (ownV h i k) v (C.onto i (lift (objSet E0 i k v)))
  | .prx i => C.rw (withH fun h => useS C ev (.prx i) (targetV h i k) v (lift (proxySetX E0 i k v)))

/-- [[Delete]]. -/
def delV (C : Cx) (o : XV) (k : PKey) : J Unit := match o with
  | .undef | .prim _ => typeErr
  | .ext a => C.onto a (lift (setEls a fun els => els.filter fun q => decide (q.1 ≠ k)))
  | .ho i => C.onto i (lift (objDel i k))
  | .prx i => C.rw (lift (pdelete E0 i k))

/-- [[HasProperty]] of plain objects, arrays, their proxies, and instances with their prototypes. -/
def hasV (C : Cx) (o : XV) (k : PKey) : J Bool := match o with
  | .undef | .prim _ => typeErr
  | .ext a => withH fun h => okJ (findP h k C.loops a).isSome
  | o => lift (vHas E0 o k)

/-- The own enumerable String keys (`Object.keys`). -/
def keysV (o : XV) : J (List PKey) := match o with
  | .undef | .prim .null => typeErr
  | .prim (.str s) => okJ ((List.range s.length).map .idx)
  | .prim _ => okJ []
  | .ext a => withH fun h => okJ (match recAt h a with
    | some ⟨.inst, _, els⟩ => (els.filter fun q => q.1.isStr).map (·.1)
    | _ => [])
  | o => lift (vKeys E0 o)

/-- IsArray. -/
def isArr (v : XV) : J Bool := withH fun h => okJ (vIsArray E0 h v)

/-- IsCallable: a function (a class is no function that a program calls without `new`). -/
def isFn (h : HH) : XV → Bool
  | .ext a => match recAt h a with | some ⟨.fn, _, _⟩ => true | _ => false
  | _ => false

/-- The properties `ks` of `o` with their values. -/
def readAll (C : Cx) (ev : Run) (o : XV) : List PKey → J (List (PKey × XV))
  | [] => okJ []
  | k :: ks => bindJ (getV C ev o k) fun v => bindJ (readAll C ev o ks) fun r => okJ ((k, v) :: r)

/-- The length of an array. -/
def lenV (C : Cx) (ev : Run) (o : XV) : J Nat := bindJ (getV C ev o .length) fun v => okJ (match v with | .prim p => p.toU32 | _ => 0)

/-- The elements of an array from `i` on, as its iterator gives them: it reads `length` before each (ECMA-262 23.1.5.1). At the bound: `ban`. -/
def itemsA (C : Cx) (ev : Run) (o : XV) : Nat → Nat → J (List XV)
  | 0, _ => banJ
  | n + 1, i => bindJ (lenV C ev o) fun l =>
    if i < l then bindJ (getV C ev o (.idx i)) fun v => bindJ (itemsA C ev o n (i + 1)) fun r => okJ (v :: r) else okJ []

/-- An object. -/
def isObj : XV → Bool
  | .undef | .prim _ => false
  | _ => true

/-- The values that the iterator `it` with the method `next` gives (ECMA-262 7.4): all, or the first `m`; then `return` is called, if there is one. -/
def drain (C : Cx) (ev : Run) (it next : XV) : Nat → Option Nat → J (List XV)
  | 0, _ => banJ
  | _ + 1, some 0 => bindJ (getV C ev it (.str "return")) fun f => if nullish f then okJ [] else bindJ (appE ev f it []) fun r => if isObj r then okJ [] else typeErr
  | n + 1, m => bindJ (appE ev next it []) fun r => if isObj r then
      bindJ (getV C ev r (.str "done")) fun d => if truthyV d then okJ [] else
        bindJ (getV C ev r (.str "value")) fun v => bindJ (drain C ev it next n (m.map (· - 1))) fun vs => okJ (v :: vs)
    else typeErr

/-- The values of an iterable (ECMA-262 7.4.3): an array, a String, or an object with the method `Symbol.iterator`; the first `m` of them, or all. -/
def itemsV (C : Cx) (ev : Run) (m : Option Nat) (v : XV) : J (List XV) := match v with
  | .prim (.str s) => okJ (s.toList.map fun c => .prim (.str (String.singleton c)))
  | .undef | .prim _ => typeErr
  | v => bindJ (getV C ev v iterK) fun f => if nullish f then bindJ (isArr v) fun b => if b then itemsA C ev v C.loops 0 else typeErr
    else bindJ (appE ev f v []) fun it => if isObj it then bindJ (getV C ev it (.str "next")) fun nx => drain C ev it nx C.loops m else typeErr

/-- An array literal with these elements. -/
def arrJ (vs : List XV) : J XV := lift (allocObj (.ord true (vs.zipIdx.map fun q => (.idx q.2, q.1)) vs.length))

/-! ## Evaluation -/

/-- The value, or the default for `undefined`. -/
def dflt (ev : Run) (d : Option Ex) (ρ : Scope) (v : XV) : J XV := match v, d with
  | .undef, some e => ev e ρ
  | v, _ => okJ v

/-- `const x = v`, `let x = v`, `let x = $state(v)`. -/
def declC (x : Nat) (v : XV) (ρ : Scope) : J Scope := bindJ (lift (allocObj (.ord false [(.idx 0, v)] 0))) fun a => okJ ((.idx x, a) :: ρ)
def declS (C : Cx) (raw : Bool) (x : Nat) (v : XV) (ρ : Scope) : J Scope := C.rw (bindJ (lift (stateVar E0 raw v)) fun s => okJ ((.idx x, sigV s) :: ρ))

/-- BindingInitialization of a pattern (ECMA-262 8.6.2, 14.3.3): the bindings after it. -/
def matchP (C : Cx) (n : Nat) (ev : Run) : Pt → XV → Scope → J Scope
  | .done, _, ρ => okJ ρ
  | .var x, v, ρ => okJ ((.idx x, v) :: ρ)
  | .cell x, v, ρ => declC x v ρ
  | .sig raw x, v, ρ => declS C raw x v ρ
  | .prop k d p q, v, ρ => bindJ (getV C ev v k) fun w => bindJ (dflt ev d ρ w) fun w => bindJ (matchP C n ev p w ρ) fun ρ => matchP C n ev q v ρ
  | .elem i d p q, v, ρ => bindJ (lenV C ev v) fun l => bindJ (if i < l then getV C ev v (.idx i) else okJ .undef) fun w => bindJ (dflt ev d ρ w) fun w =>
      bindJ (matchP C n ev p w ρ) fun ρ => matchP C n ev q v ρ
  | .restO used p, v, ρ => bindJ (keysV v) fun ks => bindJ (readAll C ev v (ks.filter fun k => !used.contains k)) fun kvs =>
      bindJ (lift (allocObj (.ord false kvs 0))) fun o => matchP C n ev p o ρ
  | .restA i p, v, ρ => bindJ (itemsA C ev v C.loops i) fun vs => bindJ (arrJ vs) fun o => matchP C n ev p o ρ
  | .iter m p, v, ρ => bindJ (isArr v) fun b => if b then matchP C n ev p v ρ else bindJ (itemsV C ev m v) fun vs => bindJ (arrJ vs) fun o => matchP C n ev p o ρ

/-- The parameters of a call. -/
def bindArgs (C : Cx) (n : Nat) (ev : Run) : List (Pt × Option Ex) → Option Nat → List XV → Scope → J Scope
  | [], none, _, ρ => okJ ρ
  | [], some x, vs, ρ => bindJ (arrJ vs) fun a => okJ ((.idx x, a) :: ρ)
  | (p, d) :: ps, r, vs, ρ => bindJ (dflt ev d ρ (vs.headD .undef)) fun v => bindJ (matchP C n ev p v ρ) fun ρ => bindArgs C n ev ps r vs.tail ρ

/-- The end of a function body: the value of `return`, or `undefined`. -/
def fnEnd (m : J XV) : J XV := M.bind m fun r => match r with
  | .error (.ret v) => okJ v
  | .ok _ => okJ .undef
  | .error x => endJ x

/-- A call of the function with the code `f` in the scope `ρ` (ECMA-262 10.2.1). -/
def callF (C : Cx) (n : Nat) (ev : Run) (f : Nat) (ρ : Scope) (this : XV) (vs : List XV) : J XV :=
  let d := C.fns f
  fnEnd (bindJ (bindArgs C n ev d.params d.rest vs (if d.arrow then ρ else (.str "this", this) :: ρ)) fun ρ => ev d.body ρ)

/-- [[Call]] of a value. -/
def callV (C : Cx) (n : Nat) (ev : Run) (f this : XV) (vs : List XV) : J XV := withH fun h => match f with
  | .ext a => match recAt h a with
    | some ⟨.fn, code, ρ⟩ => callF C n ev code ρ this vs
    | _ => typeErr
  | _ => typeErr

def typeofV (h : HH) : XV → String
  | .undef => "undefined"
  | .prim .null => "object"
  | .prim (.bool _) => "boolean"
  | .prim (.num _) => "number"
  | .prim (.big _) => "bigint"
  | .prim (.str _) => "string"
  | .prim (.sym _) => "symbol"
  | .ext a => match recAt h a with | some ⟨.inst, _, _⟩ => "object" | _ => "function"
  | _ => "object"

/-- A primitive, or the TypeError of ToPrimitive. `none` is `undefined`. -/
def onlyP (r : XV) : J (Option Prim) := match r with
  | .undef => okJ none
  | .prim p => okJ (some p)
  | _ => typeErr

/-- The method `toString` of %Object.prototype%, %Function.prototype% or %Array.prototype%, which calls `join`. -/
def stdStr (C : Cx) (n : Nat) (ev : Run) (v : XV) : J (Option Prim) := withH fun h => match v, C.lib (.str "join") with
  | .ext _, _ => okJ (some (.str (if isFn h v || typeofV h v == "function" then "function" else "[object Object]")))
  | v, some j => if vIsArray E0 h v then bindJ (callF C n ev j [] v []) onlyP else okJ (some (.str "[object Object]"))
  | _, none => okJ (some (.str "[object Object]"))

/-- One step of OrdinaryToPrimitive (ECMA-262 7.1.1.1): the method `k`, if the program has it and it gives a primitive; or `next`. `std` is what the
    method that every object inherits does. -/
def tryP (C : Cx) (ev : Run) (v : XV) (k : PKey) (std next : J (Option Prim)) : J (Option Prim) :=
  bindJ (getV C ev v k) fun f => withH fun h => if isFn h f then bindJ (appE ev f v []) fun r => if isObj r then next else onlyP r else if nullish f then std else next

/-- ToPrimitive (ECMA-262 7.1.1) with the hint `string`, `number` or `default`; `none` is `undefined`. -/
def primV (C : Cx) (n : Nat) (ev : Run) (hint : String) (v : XV) : J (Option Prim) := match v with
  | .undef => okJ none
  | .prim p => okJ (some p)
  | v => bindJ (getV C ev v primK) fun f => if nullish f then
      (if hint = "string" then tryP C ev v (.str "toString") (stdStr C n ev v) (tryP C ev v (.str "valueOf") typeErr typeErr)
       else let s := tryP C ev v (.str "toString") (stdStr C n ev v) typeErr; tryP C ev v (.str "valueOf") s s)
    else bindJ (appE ev f v [.prim (.str hint)]) onlyP

/-- ToString (ECMA-262 7.1.17) of a primitive. -/
def primS : Option Prim → J String
  | none => okJ "undefined"
  | some p => match p.toStr with
    | some s => okJ s
    | none => typeErr

/-- ToString (ECMA-262 7.1.17). -/
def strV (C : Cx) (n : Nat) (ev : Run) (v : XV) : J String := bindJ (primV C n ev "string" v) primS

/-- ToPropertyKey (ECMA-262 7.1.19). -/
def keyOf (s : String) : PKey := match s.toNat? with
  | some n => if toString n = s then .idx n else .str s
  | none => .str s

def keyV (C : Cx) (n : Nat) (ev : Run) (v : XV) : J PKey := bindJ (primV C n ev "string" v) fun p => match p with
  | some (.sym n) => okJ (symK n)
  | p => bindJ (primS p) fun s => okJ (keyOf s)

/-- IsStrictlyEqual: objects by identity (reactivity.equality.object-identity). -/
def strictV (a b : XV) : Bool := xjEq O a b

/-- The operands of a binary operator; `undefined` is a String only next to a String, for `+`. -/
def operand (op : String) (a b : Option Prim) : Prim := match a with
  | some p => p
  | none => if op = "+" && (match b with | some (.str _) => true | _ => false) then .str "undefined" else .num ⟨nanBits⟩

/-- IsLooselyEqual (ECMA-262 7.2.14). -/
def looseV (C : Cx) (n : Nat) (ev : Run) (a b : XV) : J Bool :=
  if nullish a || nullish b then okJ (nullish a && nullish b)
  else if isObj a = isObj b then okJ (match a, b with | .prim p, .prim q => p.looseEq q | a, b => strictV a b)
  else bindJ (primV C n ev "default" a) fun p => bindJ (primV C n ev "default" b) fun q => okJ (match p, q with | some p, some q => p.looseEq q | _, _ => false)

/-- `v instanceof c` for a class (ECMA-262 7.3.22). -/
def instV (C : Cx) (v c : XV) : J XV := withH fun h => match c with
  | .ext b => match recAt h b with
    | some ⟨.env, _, els⟩ => okJ (.prim (.bool (onChain h ((propOf els protoK).getD .undef) C.loops v)))
    | _ => typeErr
  | _ => typeErr

def binV (C : Cx) (n : Nat) (ev : Run) (op : String) (a b : XV) : J XV :=
  if op = "===" then okJ (.prim (.bool (strictV a b)))
  else if op = "!==" then okJ (.prim (.bool (!strictV a b)))
  else if op = "==" then bindJ (looseV C n ev a b) fun r => okJ (.prim (.bool r))
  else if op = "!=" then bindJ (looseV C n ev a b) fun r => okJ (.prim (.bool !r))
  else if op = "instanceof" then instV C a b
  else
    let hint := if op = "+" then "default" else "number"
    bindJ (primV C n ev hint a) fun p => bindJ (primV C n ev hint b) fun q => match binP op (operand op p q) (operand op q p) with
      | .ok r => okJ (.prim r)
      | .error m => throwN (if m = "Division by zero" || m = "Exponent must be non-negative" then "RangeError" else "TypeError") m

def unV (C : Cx) (n : Nat) (ev : Run) (op : String) (v : XV) : J XV :=
  if op = "!" then okJ (.prim (.bool !truthyV v))
  else if op = "typeof" then withH fun h => okJ (.prim (.str (typeofV h v)))
  else if op = "void" then okJ .undef
  else bindJ (primV C n ev "number" v) fun p => match p with
    | some (.big n) => if op = "-" then okJ (.prim (.big (-n))) else if op = "~" then okJ (.prim (.big (-n - 1))) else typeErr
    | some p => match p.toNum with
      | some x => okJ (.prim (.num (if op = "-" then .of (-x.fl) else if op = "~" then .of (Float.ofInt (-(i32 (Prim.num x).toU32) - 1)) else x)))
      | none => typeErr
    | none => okJ (.prim (.num (if op = "~" then .of (-1) else ⟨nanBits⟩)))

/-- What `show` of the tests prints. -/
def showV (h : HH) : XV → String
  | .undef => "undefined"
  | .prim (.num n) => if n.isZero && n.neg then "-0" else n.str
  | .prim (.str s) => "'" ++ s ++ "'"
  | .prim (.big n) => toString n ++ "n"
  | .prim p => p.toStr.getD "symbol"
  | v => if vIsArray E0 h v then "array" else typeofV h v

/-- The elements of an array literal or the arguments of a call, with spreads. -/
def listV (C : Cx) (n : Nat) (ev : Run) (ρ : Scope) : List (Bool × Ex) → J (List XV)
  | [] => okJ []
  | (sp, e) :: es => bindJ (ev e ρ) fun v => bindJ (if sp then itemsV C ev none v else okJ [v]) fun vs => bindJ (listV C n ev ρ es) fun r => okJ (vs ++ r)

/-- The properties of an object literal: a later one replaces the value of an earlier one. A spread of a nullish value has none. -/
def propsV (C : Cx) (n : Nat) (ev : Run) (ρ : Scope) : List (Option Ex × Ex) → List (PKey × XV) → J (List (PKey × XV))
  | [], acc => okJ acc
  | (some k, e) :: r, acc => bindJ (ev k ρ) fun k => bindJ (keyV C n ev k) fun k => bindJ (ev e ρ) fun v => propsV C n ev ρ r (putKey acc k v)
  | (none, e) :: r, acc => bindJ (ev e ρ) fun v =>
    if nullish v then propsV C n ev ρ r acc else
      bindJ (keysV v) fun ks => bindJ (readAll C ev v ks) fun kvs => propsV C n ev ρ r (kvs.foldl (fun a q => putKey a q.1 q.2) acc)

/-- A half of an accessor. -/
def halfJ (ρ : Scope) (k : PKey) : Option Nat → J (List (PKey × XV))
  | none => okJ []
  | some f => bindJ (lift (allocRec ⟨.fn, f, ρ⟩)) fun a => okJ [(k, .ext a)]

/-- What the property of a method or of an accessor holds. -/
def memJ (ρ : Scope) : MemK → J XV
  | .meth f => bindJ (lift (allocRec ⟨.fn, f, ρ⟩)) fun a => okJ (.ext a)
  | .acc g s => bindJ (halfJ ρ getK g) fun l => bindJ (halfJ ρ setK s) fun r => bindJ (lift (allocRec ⟨.acc, 0, l ++ r⟩)) fun a => okJ (.ext a)

/-- The members of a class; `ρ` has the home object. -/
def memsJ (ρ : Scope) : List (PKey × MemK) → J (List (PKey × XV))
  | [] => okJ []
  | (k, m) :: ms => bindJ (memJ ρ m) fun v => bindJ (memsJ ρ ms) fun r => okJ ((k, v) :: r)

/-- The accessors of the state fields and derived fields (step 2 of sec-state-fields-runtime-client). -/
def sigsJ : List (PKey × FieldK × Ex) → J (List (PKey × XV))
  | [] => okJ []
  | (_, .plain, _) :: fs => sigsJ fs
  | (k, .state raw slot, _) :: fs => bindJ (lift (allocRec ⟨if raw then .raw else .sta, slot, []⟩)) fun a => bindJ (sigsJ fs) fun r => okJ ((k, .ext a) :: r)
  | (k, .der slot _, _) :: fs => bindJ (lift (allocRec ⟨.dsl, slot, []⟩)) fun a => bindJ (sigsJ fs) fun r => okJ ((k, .ext a) :: r)

/-- The fields of the new instance `a` (step 1 of sec-state-fields-runtime-client). -/
def fieldsJ (C : Cx) (ev : Run) (a : Nat) (ρ : Scope) : List (PKey × FieldK × Ex) → J Unit
  | [] => okJ ()
  | (k, .plain, e) :: fs => bindJ (ev e ρ) fun v => bindJ (C.onto a (lift (setEls a fun els => putKey els k v))) fun _ => fieldsJ C ev a ρ fs
  | (_, .state raw slot, e) :: fs => bindJ (ev e ρ) fun v => bindJ (C.rw (bindJ (lift (stateVar E0 raw v)) fun s => lift (setEls a fun els => els ++ [(slotK slot, sigV s)]))) fun _ =>
      fieldsJ C ev a ρ fs
  | (_, .der slot code, _) :: fs => bindJ (C.rw (bindJ (newDer code ρ) fun s => lift (setEls a fun els => els ++ [(slotK slot, sigV s)]))) fun _ => fieldsJ C ev a ρ fs

/-- The link to a parent, if there is one. -/
def linkL : XV → List (PKey × XV)
  | .ext a => [(clsK, .ext a)]
  | _ => []

/-- The class after `extends`, and its prototype. -/
def parentJ (ev : Run) (ρ : Scope) : Option Ex → J (XV × XV)
  | none => okJ (.undef, .undef)
  | some e => bindJ (ev e ρ) fun c => withH fun h => match c with
    | .ext b => match recAt h b with
      | some ⟨.env, _, els⟩ => okJ (c, (propOf els protoK).getD .undef)
      | _ => typeErr
    | _ => typeErr

/-- A class (ClassDefinitionEvaluation, ECMA-262 15.7.14): the class and its prototype, then the members, whose scopes have the name of the class and the home
    object, then the static fields. -/
def clsJ (C : Cx) (ev : Run) (c : Nat) (ρ : Scope) : J XV :=
  let d := C.cls c
  bindJ (parentJ ev ρ d.parent) fun q =>
  bindJ (lift (allocRec ⟨.env, c, linkL q.1⟩)) fun a =>
  bindJ (lift (allocRec ⟨.inst, 0, (conK, .ext a) :: linkL q.2⟩)) fun p =>
    let ρ0 : Scope := match d.name with | some x => (.idx x, .ext a) :: ρ | none => ρ
    let ρp : Scope := (homeK, .ext p) :: ρ0
    let ρs : Scope := (homeK, .ext a) :: ρ0
    bindJ (memsJ ρp d.meths) fun ms => bindJ (sigsJ d.fields) fun fs =>
    bindJ (C.onto p (lift (setEls p fun els => els ++ (ms ++ fs)))) fun _ =>
    bindJ (lift (allocRec ⟨.fn, 0, ρp⟩)) fun e => bindJ (memsJ ρs d.statics) fun ss => bindJ (sigsJ d.sfields) fun sf =>
    bindJ (C.onto a (lift (setEls a fun els => els ++ ((ctorK, .ext e) :: (protoK, .ext p) :: (ss ++ sf))))) fun _ =>
    bindJ (fieldsJ C ev a ((.str "this", .ext a) :: ρs) d.sfields) fun _ => okJ (.ext a)

/-- The code of a class and the scope of its members. -/
def clsAt (h : HH) (c : XV) : Option (Nat × List (PKey × XV) × Scope) := match c with
  | .ext b => match recAt h b with
    | some ⟨.env, id, els⟩ => match propOf els ctorK with
      | some (.ext e) => match recAt h e with
        | some ⟨_, _, ρ⟩ => some (id, els, ρ)
        | none => none
      | _ => none
    | _ => none
  | _ => none

/-- The fields that the class `c` gives to `t`, which is an instance, or what a constructor of a parent returned: the model has fields only for an instance. -/
def ownF (C : Cx) (ev : Run) (c t : XV) : J Unit := withH fun h => match clsAt h c with
  | some (id, _, ρ) => match t with
    | .ext a => match recAt h a with
      | some ⟨.inst, _, _⟩ => fieldsJ C ev a ((.str "this", t) :: ρ) (C.cls id).fields
      | _ => if (C.cls id).fields.isEmpty then okJ () else banJ
    | _ => if (C.cls id).fields.isEmpty then okJ () else banJ
  | none => typeErr

/-- [[Construct]] of the class `c` on the new instance `t` (ECMA-262 10.2.2): a class without a parent has its fields before its constructor runs, another one when
    `super()` returns; a class without a constructor passes the arguments on. The result is the object that a constructor returned, or `t`. -/
def constrJ (C : Cx) (n : Nat) (ev : Run) : Nat → XV → XV → List XV → J XV
  | 0, _, _, _ => banJ
  | m + 1, c, t, vs => withH fun h => match clsAt h c with
    | some (id, els, ρ) => match (C.cls id).ctor, propOf els clsK with
      | some f, none => bindJ (ownF C ev c t) fun _ => bindJ (callF C n ev f ρ t vs) fun r => okJ (if isObj r then r else t)
      | some f, some _ => bindJ (callF C n ev f ρ t vs) fun r => okJ (if isObj r then r else t)
      | none, none => bindJ (ownF C ev c t) fun _ => okJ t
      | none, some p => bindJ (constrJ C n ev m p t vs) fun t => bindJ (ownF C ev c t) fun _ => okJ t
    | none => typeErr

/-- `new c(...vs)`. -/
def newV (C : Cx) (n : Nat) (ev : Run) (c : XV) (vs : List XV) : J XV := withH fun h => match clsAt h c with
  | some (_, els, _) => bindJ (lift (allocRec ⟨.inst, 0, linkL ((propOf els protoK).getD .undef)⟩)) fun a => constrJ C n ev C.loops c (.ext a) vs
  | none => typeErr

/-- The property `k` of the record that `v` refers to. -/
def recP (h : HH) (v : XV) (k : PKey) : XV := match v with
  | .ext a => ((recAt h a).bind fun r => propOf r.els k).getD .undef
  | _ => .undef

/-- `super[k]` (ECMA-262 13.3.7): the property of the prototype of the home object, for the receiver `this`. -/
def supV (C : Cx) (ev : Run) (home this : XV) (k : PKey) : J XV := withH fun h => match recP h home clsK with
  | .ext p => match findP h k C.loops p with
    | some v => useG ev this v
    | none => okJ .undef
  | _ => okJ .undef

/-- `super(...vs)` in the constructor of the class of the prototype `home`: its value is what `this` is from then on. -/
def supC (C : Cx) (n : Nat) (ev : Run) (home this : XV) (vs : List XV) : J XV := withH fun h =>
  let c := recP h home conK
  bindJ (constrJ C n ev C.loops (recP h c clsK) this vs) fun t => bindJ (ownF C ev c t) fun _ => okJ t

/-- A String. -/
def isStrV : XV → Bool
  | .prim (.str _) => true
  | _ => false

/-- `o[k](...vs)`: a method that the object has, or a method of arrays. -/
def callM (C : Cx) (n : Nat) (ev : Run) (o : XV) (k : PKey) (vs : List XV) : J XV := bindJ (getV C ev o k) fun f => withH fun h =>
  match f, C.lib k with
  | .undef, some j => if vIsArray E0 h o || (isStrV o && decide (k = iterK)) then callF C n ev j [] o vs else typeErr
  | f, _ => callV C n ev f o vs

/-- `try`/`catch`: `ban` and `return` pass. -/
def tryJ (m : J XV) (f : XV → J XV) : J XV := M.bind m fun r => match r with
  | .error (.thr v) => f v
  | .error x => endJ x
  | .ok v => okJ v

/-- A `while` loop, with at most as many iterations. -/
def loopJ (c b : J XV) : Nat → J XV
  | 0 => banJ
  | n + 1 => bindJ c fun v => if truthyV v then bindJ b fun _ => loopJ c b n else okJ .undef

/-- A labelled statement. -/
def labJ (l : Nat) (m : J XV) : J XV := M.bind m fun r => match r with
  | .error (.brk l') => if l' = l then okJ .undef else endJ (.brk l')
  | .error x => endJ x
  | .ok v => okJ v

/-- `finally` (ECMA-262 14.15.3): its completion replaces that of the block if it is abrupt. After `ban` nothing runs. -/
def finJ (m b : J XV) : J XV := M.bind m fun r => match r with
  | .error .ban => banJ
  | .error x => bindJ b fun _ => endJ x
  | .ok v => bindJ b fun _ => okJ v

/-- A variable that is assigned: `f` gets its address, and its value if it is initialized. -/
def withCell {α : Type} (v : Option XV) (f : Nat → Option XV → J α) : J α := match v with
  | some (.ho a) => withH fun h => f a (match h.objs[a]? with | some (.ord _ ps _) => propOf ps (.idx 0) | _ => none)
  | _ => banJ

/-- The evaluation of an expression with a bound on the nesting; at the bound it throws a RangeError. -/
def evalN (C : Cx) : Nat → Run
  | 0, _, _ => throwN "RangeError" "Maximum call stack size exceeded"
  | n + 1, e, ρ =>
    let ev := evalN C n
    let var := fun (x : Nat) => propOf ρ (.idx x)
    match e with
    | .undef => okJ .undef
    | .lit p => okJ (.prim p)
    | .this => okJ ((propOf ρ (.str "this")).getD .undef)
    | .var x => match var x with | some v => okJ v | none => banJ
    | .cell x => withCell (var x) fun _ v => match v with | some v => okJ v | none => throwN "ReferenceError" ""
    | .sig x => withSig (var x) fun s => lift (getVar s)
    | .der x => withDer (var x)
    | .letv x e b => bindJ (ev e ρ) fun v => ev b ((.idx x, v) :: ρ)
    | .letC x e b => bindJ (ev e ρ) fun v => bindJ (declC x v ρ) (ev b)
    | .letS raw x e b => bindJ (ev e ρ) fun v => bindJ (declS C raw x v ρ) (ev b)
    | .letD x f b => C.rw (bindJ (newDer f ρ) fun s => ev b ((.idx x, sigV s) :: ρ))
    | .letP p e b => bindJ (ev e ρ) fun v => bindJ (matchP C n ev p v ρ) (ev b)
    | .asgC x e => bindJ (ev e ρ) fun v => withCell (var x) fun a w => match w with
      | some _ => C.onto a (bindJ (lift (objSet E0 a (.idx 0) v)) fun _ => okJ v)
      | none => throwN "ReferenceError" ""
    | .letU x b => bindJ (lift (allocObj (.ord false [] 0))) fun a => ev b ((.idx x, a) :: ρ)
    | .iniC x e => bindJ (ev e ρ) fun v => withCell (var x) fun a _ => C.onto a (bindJ (lift (objSet E0 a (.idx 0) v)) fun _ => okJ v)
    | .asgS raw x e => bindJ (ev e ρ) fun v => withSig (var x) fun s => C.rw (lift (asgVar C s raw v))
    | .asgD x e => bindJ (ev e ρ) fun v => C.rw (setDer (var x) v)
    | .arr es => bindJ (listV C n ev ρ es) arrJ
    | .obj kvs => bindJ (propsV C n ev ρ kvs []) fun ps => lift (allocObj (.ord false ps 0))
    | .get o k => bindJ (ev o ρ) fun o => bindJ (ev k ρ) fun k => bindJ (keyV C n ev k) (getV C ev o)
    | .opt o x b => bindJ (ev o ρ) fun v => if nullish v then okJ .undef else ev b ((.idx x, v) :: ρ)
    | .set o k e => bindJ (ev o ρ) fun o => bindJ (ev k ρ) fun k => bindJ (keyV C n ev k) fun k => bindJ (ev e ρ) fun v => bindJ (setV C ev o k v) fun _ => okJ v
    | .del o k => bindJ (ev o ρ) fun o => bindJ (ev k ρ) fun k => bindJ (keyV C n ev k) fun k => bindJ (delV C o k) fun _ => okJ (.prim (.bool true))
    | .has k o => bindJ (ev k ρ) fun k => bindJ (ev o ρ) fun o => bindJ (keyV C n ev k) fun k => bindJ (hasV C o k) fun b => okJ (.prim (.bool b))
    | .keys o => bindJ (ev o ρ) fun o => bindJ (keysV o) fun ks => arrJ (ks.map fun k => .prim (.str (match k with | .str s => s | .idx i => toString i | .sym _ => "")))
    | .fn f => bindJ (lift (allocRec ⟨.fn, f, ρ⟩)) fun a => okJ (.ext a)
    | .cls c => clsJ C ev c ρ
    | .acc g s => memJ ρ (.acc g s)
    | .sup k => bindJ (ev k ρ) fun k => bindJ (keyV C n ev k) (supV C ev ((propOf ρ homeK).getD .undef) ((propOf ρ (.str "this")).getD .undef))
    | .supC as => bindJ (listV C n ev ρ as) (supC C n ev ((propOf ρ homeK).getD .undef) ((propOf ρ (.str "this")).getD .undef))
    | .app => callV C n ev ((propOf ρ (.idx 0)).getD .undef) ((propOf ρ (.str "this")).getD .undef) ((ρ.drop 2).map (·.2))
    | .callT f t as => bindJ (ev f ρ) fun f => bindJ (ev t ρ) fun t => bindJ (listV C n ev ρ as) fun vs => callV C n ev f t vs
    | .call f as => bindJ (ev f ρ) fun f => bindJ (listV C n ev ρ as) fun vs => callV C n ev f .undef vs
    | .callM o k as => bindJ (ev o ρ) fun o => bindJ (ev k ρ) fun k => bindJ (keyV C n ev k) fun k => bindJ (listV C n ev ρ as) fun vs => callM C n ev o k vs
    | .new c as => bindJ (ev c ρ) fun c => bindJ (listV C n ev ρ as) fun vs => newV C n ev c vs
    | .un op e => bindJ (ev e ρ) (unV C n ev op)
    | .bin op a b => bindJ (ev a ρ) fun a => bindJ (ev b ρ) (binV C n ev op a)
    | .str e => bindJ (ev e ρ) fun v => bindJ (strV C n ev v) fun s => okJ (.prim (.str s))
    | .and a b => bindJ (ev a ρ) fun v => if truthyV v then ev b ρ else okJ v
    | .or a b => bindJ (ev a ρ) fun v => if truthyV v then okJ v else ev b ρ
    | .coal a b => bindJ (ev a ρ) fun v => if nullish v then ev b ρ else okJ v
    | .cond c a b => bindJ (ev c ρ) fun v => if truthyV v then ev a ρ else ev b ρ
    | .seq a b => bindJ (ev a ρ) fun _ => ev b ρ
    | .thr e => bindJ (ev e ρ) fun v => endJ (.thr v)
    | .try_ a x b => tryJ (ev a ρ) fun v => ev b ((.idx x, v) :: ρ)
    | .ret e => bindJ (ev e ρ) fun v => endJ (.ret v)
    | .whl c b => loopJ (ev c ρ) (ev b ρ) C.loops
    | .lab l e => labJ l (ev e ρ)
    | .brk l => endJ (.brk l)
    | .fin a b => finJ (ev a ρ) (ev b ρ)
    | .untrack e => StateExt.untrack (ev e ρ)
    | .snap e => bindJ (ev e ρ) fun v => lift (snapshot E0 C.loops true v)
    | .eager e => ev e ρ
    | .host f as => bindJ (listV C n ev ρ as) fun vs => lift (C.host f vs)
    | .print l e => bindJ (ev e ρ) fun v => fun h => .ret (.ok (.ok .undef) { h with log := h.log ++ [l ++ " " ++ showV h v] })

/-! ## Evaluations as programs over the signals -/

/-- The mode of a derived or an expression of the template that starts with the memory `h`. -/
def Cx.reads (C : Cx) (h : HH) : Cx := { C with base := some h.objs.length }

/-- An evaluation with a kind of reaction, from the memory in the memory cell, which it writes back. `fin` makes the result. -/
def inCell {α β : Type} (k : HH → HH) (m : HH → J α) (fin : Except Ab α → β) : Prg (SV Prim) β :=
  .peek cell fun w => match w with
    | .mem h => (m h (k h)).bind fun r => match r with
      | .ok a h' => .set cell (.mem (backTo h h')) (.ret (fin a))
      | .err _ h' => .set cell (.mem (backTo h h')) (.ret (fin (.error .ban)))
    | _ => .ret (fin (.error .ban))

/-- What a derived holds after its function has run. -/
def held : Except Ab XV → SV Prim
  | .ok v => .js v
  | .error (.thr v) => thrown v
  | .error _ => .unset

/-- The function of the derived with the function object at `a` (sec-executederived). -/
def derP (C : Cx) (a : Nat) : Prg (SV Prim) (SV Prim) :=
  inCell (beginRun .derived) (fun h => callV (C.reads h) C.deep (evalN (C.reads h) C.deep) (.ext a) .undef []) held

/-- The function of a signal: a derived has an odd number. -/
def derOf (C : Cx) (s : Nat) : Option (Prg (SV Prim) (SV Prim)) := if s % 2 = 1 then some (derP C (s / 2)) else none

/-- The result of an expression of a template: its value or its exception; `none` if it did what its mode forbids. -/
def outcome {α : Type} : Except Ab α → Except (Option XV) α
  | .ok v => .ok v
  | .error (.thr v) => .error (some v)
  | .error _ => .error none

/-- An expression of the template or of a prop, in an effect or a block of the template (sec-reactivity-effect-kinds). -/
def exprP (C : Cx) (e : Ex) (ρ : Scope) : Prg (SV Prim) (Except (Option XV) XV) :=
  inCell (beginRun .effect) (fun h => evalN (C.reads h) C.deep e ρ) outcome

/-- The text of an expression tag (markup.expression-tag.stringify): empty for `null` and `undefined`. -/
def textJ (C : Cx) (n : Nat) (ev : Run) (v : XV) : J String := if nullish v then okJ "" else strV C n ev v

/-- The value of an attribute (sec-attribute-runtime-client): a nullish value removes it. -/
def attrJ (C : Cx) (n : Nat) (ev : Run) (v : XV) : J (Option String) := if nullish v then okJ none else bindJ (strV C n ev v) fun s => okJ (some s)

/-- The items of an each block (sec-each-block): none for a nullish value. -/
def itemsJ (C : Cx) (ev : Run) (v : XV) : J (List XV) := if nullish v then okJ [] else itemsV C ev none v

def textP (C : Cx) (v : XV) : Prg (SV Prim) (Except (Option XV) String) :=
  inCell (beginRun .effect) (fun h => textJ (C.reads h) C.deep (evalN (C.reads h) C.deep) v) outcome
def attrP (C : Cx) (v : XV) : Prg (SV Prim) (Except (Option XV) (Option String)) :=
  inCell (beginRun .effect) (fun h => attrJ (C.reads h) C.deep (evalN (C.reads h) C.deep) v) outcome
def itemsP (C : Cx) (v : XV) : Prg (SV Prim) (Except (Option XV) (List XV)) :=
  inCell (beginRun .effect) (fun h => itemsJ (C.reads h) (evalN (C.reads h) C.deep) v) outcome

/-- An expression tag: the evaluation of its expression and the conversion of the value are one run of the effect that sets the text
    (markup.expression-tag.stringify). -/
def tagP (C : Cx) (e : Ex) (ρ : Scope) : Prg (SV Prim) (Except (Option XV) String) :=
  inCell (beginRun .effect) (fun h => bindJ (evalN (C.reads h) C.deep e ρ) (textJ (C.reads h) C.deep (evalN (C.reads h) C.deep))) outcome

/-- The items of an each block: the evaluation of its expression and the iteration of the value are one run (step 1 of sec-each-block), which can change an iterator that
    the expression has made. -/
def listP (C : Cx) (e : Ex) (ρ : Scope) : Prg (SV Prim) (Except (Option XV) (List XV)) :=
  inCell (beginRun .effect) (fun h => bindJ (evalN (C.reads h) C.deep e ρ) (itemsJ (C.reads h) (evalN (C.reads h) C.deep))) outcome

/-- An event handler (`k = none`) or an effect: it may write. -/
def actP (C : Cx) (k : Option RK) (m : Cx → J XV) : Prg (SV Prim) (Except (Option XV) XV) :=
  inCell (match k with | some k => beginRun k | none => endRun) (fun _ => m { C with base := none }) outcome

/-- The memory at the start. -/
def mem0 : HH := ⟨[], [], 1, none, 0, false, [], [], [], []⟩

end SvelteReactivity.Pkg00Front30
