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

  Simplifications: classes have no `extends`, no accessors and no static members (sec-annex-d-lean-pkg-04-state-10 has subclasses); no
  getters in object literals; prototypes of plain objects and arrays have no properties that a program can see, except the methods of arrays
  that the program has as functions (`Cx.lib`); a snapshot of an instance of a class is the instance; no assignment to a derived.
  A name is resolved before the evaluation, so there is no temporal dead zone.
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

/-- An instance of a class, a function, a class. -/
inductive Kind where
  | inst | fn | env
deriving DecidableEq, Repr

def Kind.num : Kind → Int
  | .inst => 0
  | .fn => 1
  | .env => 2

/-- A function has the number of its code, and its scope in `els`; an instance has the number of its class, and in `els` its class (`clsK`), its
    signals (`slotK`) and its own properties; a class has in `els` its constructor (`ctorK`) and its methods. -/
structure Rec where
  kind : Kind
  id : Nat
  els : List (PKey × XV)

/-- Keys that no program can name: a Symbol `n` of a program has the key `symK n`. -/
def clsK : PKey := .sym 0
def ctorK : PKey := .sym 2
def slotK (s : Nat) : PKey := .sym (2 * s + 4)
def symK (n : Nat) : PKey := .sym (2 * n + 1)

def Rec.enc (r : Rec) : HObj Prim := .ord false ((.sym 0, .prim (.big r.kind.num)) :: r.els) r.id

def Rec.dec : HObj Prim → Option Rec
  | .ord false ((.sym 0, .prim (.big 0)) :: els) n => some ⟨.inst, n, els⟩
  | .ord false ((.sym 0, .prim (.big 1)) :: els) n => some ⟨.fn, n, els⟩
  | .ord false ((.sym 0, .prim (.big 2)) :: els) n => some ⟨.env, n, els⟩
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
    * `asgC`, `asgS raw`: assignments; `letP`: a declaration with a pattern;
    * `arr`: an array literal, `true` for a spread element; `obj`: an object literal, with no key for a spread;
    * `opt o x b`: `o?.…`: `undefined` if `o` is nullish, or else `b` with `x` for its value;
    * `fn f`: a function with the code `f`; `cls c`: a class; `callM o k as`: `o[k](...as)`;
    * `str`: the conversion of a template literal; `whl`: a loop; `host f as`: a function of the host;
    * `print l e`: `console.log(l, show(e))`. -/
inductive Ex where
  | undef | lit (p : Prim) | this
  | var (x : Nat) | cell (x : Nat) | sig (x : Nat) | der (x : Nat)
  | letv (x : Nat) (e b : Ex) | letC (x : Nat) (e b : Ex) | letS (raw : Bool) (x : Nat) (e b : Ex) | letD (x f : Nat) (b : Ex)
  | letP (p : Pt) (e b : Ex)
  | asgC (x : Nat) (e : Ex) | asgS (raw : Bool) (x : Nat) (e : Ex)
  | arr (es : List (Bool × Ex)) | obj (kvs : List (Option Ex × Ex))
  | get (o k : Ex) | opt (o : Ex) (x : Nat) (b : Ex) | set (o k e : Ex) | del (o k : Ex) | has (k o : Ex) | keys (o : Ex)
  | fn (f : Nat) | cls (c : Nat) | call (f : Ex) (as : List (Bool × Ex)) | callM (o k : Ex) (as : List (Bool × Ex)) | new (c : Ex) (as : List (Bool × Ex))
  | un (op : String) (e : Ex) | bin (op : String) (a b : Ex) | str (e : Ex)
  | and (a b : Ex) | or (a b : Ex) | coal (a b : Ex) | cond (c a b : Ex)
  | seq (a b : Ex) | thr (e : Ex) | try_ (a : Ex) (x : Nat) (b : Ex) | ret (e : Ex) | whl (c b : Ex)
  | untrack (e : Ex) | snap (e : Ex) | eager (e : Ex) | host (f : Nat) (as : List (Bool × Ex)) | print (l : String) (e : Ex)

/-- Destructuring patterns (ECMA-262 14.3.3), as a list of what is taken from the value: `prop k d p q` matches the property `k` (or the
    default `d` if it is `undefined`) with `p`, and the value with the rest `q`; `elem` is the same for the element `i` of an iterable;
    `restO` is `...r` in an object pattern, without the keys taken before, and `restA` in an array pattern. A leaf declares a constant, a
    variable, or a state variable (sec-initializestatedeclarator). -/
inductive Pt where
  | done
  | var (x : Nat) | cell (x : Nat) | sig (raw : Bool) (x : Nat)
  | prop (k : PKey) (d : Option Ex) (p q : Pt)
  | elem (i : Nat) (d : Option Ex) (p q : Pt)
  | restO (used : List PKey) (p : Pt)
  | restA (i : Nat) (p : Pt)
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

structure ClsD where
  fields : List (PKey × FieldK × Ex)
  meths : List (PKey × Nat)
  ctor : Option Nat

/-- The field with a name that is not an ordinary one. -/
def ClsD.slot (c : ClsD) (k : PKey) : Option FieldK :=
  (c.fields.find? fun f => decide (f.1 = k) && (match f.2.1 with | .plain => false | _ => true)).map (·.2.1)

/-- The static part of a program, the functions of the host, and the mode of the evaluation. -/
structure Cx where
  fns : Nat → FnD
  cls : Nat → ClsD
  /-- The methods of arrays, as functions of the program. -/
  lib : PKey → Option Nat
  host : Nat → List XV → MM XV
  base : Option Nat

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

/-- How a statement ends early: an exception, `return`, or `ban`: the evaluation did what its mode forbids, reached the bound on its
    depth, or used a name that no declaration has. `ban` is not an exception of the program, and nothing catches it. -/
inductive Ab where
  | thr (v : XV) | ret (v : XV) | ban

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

/-- A new derived with the function at `a`. -/
def newDer (code : Nat) (ρ : Scope) : J Nat := lift (allocRec ⟨.fn, code, ρ⟩)

/-- What a declaration of a signal keeps: the number of the source, or the address of the function of the derived. -/
def sigV (s : Nat) : XV := .prim (.big s)

/-! ## Objects -/

/-- [[Get]] (ECMA-262 10.1.8; sec-stateproxyget for a state proxy; step 3 of sec-state-fields-runtime-client for a state field). -/
def getV (C : Cx) (o : XV) (k : PKey) : J XV := match o with
  | .undef | .prim .null => typeErr
  | .prim (.str s) => okJ (match k with
    | .idx i => match s.toList[i]? with | some c => .prim (.str (String.singleton c)) | none => .undef
    | k => if k = .length then .prim (.nat s.length) else .undef)
  | .prim _ => okJ .undef
  | .ext a => withH fun h => match recAt h a with
    | some ⟨.inst, _, els⟩ => match propOf els k with
      | some v => okJ v
      | none => match propOf els clsK with
        | some (.ext c) => match recAt h c with
          | some ⟨.env, id, cels⟩ => match (C.cls id).slot k with
            | some (.state _ slot) => withSig (propOf els (slotK slot)) fun s => lift (getVar s)
            | some (.der slot _) => withDer (propOf els (slotK slot))
            | _ => okJ ((propOf cels k).getD .undef)
          | _ => okJ .undef
        | _ => okJ .undef
    | _ => okJ .undef
  | o => lift (vGet E0 o k)

/-- [[Set]] (ECMA-262 10.1.9; sec-stateproxyset; the setter of a state field). -/
def setV (C : Cx) (o : XV) (k : PKey) (v : XV) : J Unit := match o with
  | .undef | .prim _ => typeErr
  | .ext a => withH fun h => match recAt h a with
    | some ⟨.inst, _, els⟩ =>
      let own := C.onto a (lift (setEls a fun els => putKey els k v))
      match propOf els k with
      | some _ => own
      | none => match propOf els clsK with
        | some (.ext c) => match recAt h c with
          | some ⟨.env, id, _⟩ => match (C.cls id).slot k with
            | some (.state raw slot) => withSig (propOf els (slotK slot)) fun s => C.rw (bindJ (lift (setVarX E0 s raw v)) fun _ => okJ ())
            | some (.der _ _) => banJ
            | _ => own
          | _ => own
        | _ => own
    | _ => banJ
  | .ho i => C.onto i (lift (objSet E0 i k v))
  | .prx i => C.rw (lift (proxySetX E0 i k v))

/-- [[Delete]]. -/
def delV (C : Cx) (o : XV) (k : PKey) : J Unit := match o with
  | .undef | .prim _ => typeErr
  | .ext a => C.onto a (lift (setEls a fun els => els.filter fun q => decide (q.1 ≠ k)))
  | .ho i => C.onto i (lift (objDel i k))
  | .prx i => C.rw (lift (pdelete E0 i k))

/-- [[HasProperty]] of plain objects, arrays, and their proxies; an instance has its own properties. -/
def hasV (o : XV) (k : PKey) : J Bool := match o with
  | .undef | .prim _ => typeErr
  | .ext a => withH fun h => okJ (match recAt h a with | some r => (propOf r.els k).isSome | none => false)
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
def readAll (C : Cx) (o : XV) : List PKey → J (List (PKey × XV))
  | [] => okJ []
  | k :: ks => bindJ (getV C o k) fun v => bindJ (readAll C o ks) fun r => okJ ((k, v) :: r)

/-- The length of an array. -/
def lenV (C : Cx) (o : XV) : J Nat := bindJ (getV C o .length) fun v => okJ (match v with | .prim p => p.toU32 | _ => 0)

/-- The elements of an array from `i` on, as its iterator gives them: it reads `length` before each (ECMA-262 23.1.5.1). At the bound: `ban`. -/
def itemsA (C : Cx) (o : XV) : Nat → Nat → J (List XV)
  | 0, _ => banJ
  | n + 1, i => bindJ (lenV C o) fun l =>
    if i < l then bindJ (getV C o (.idx i)) fun v => bindJ (itemsA C o n (i + 1)) fun r => okJ (v :: r) else okJ []

/-- The values of an iterable: an array or a String. -/
def itemsV (C : Cx) (n : Nat) (v : XV) : J (List XV) := match v with
  | .prim (.str s) => okJ (s.toList.map fun c => .prim (.str (String.singleton c)))
  | v => bindJ (isArr v) fun b => if b then itemsA C v n 0 else typeErr

/-- An array literal with these elements. -/
def arrJ (vs : List XV) : J XV := lift (allocObj (.ord true (vs.zipIdx.map fun q => (.idx q.2, q.1)) vs.length))

/-! ## Evaluation -/

/-- What evaluates an expression with a smaller bound. -/
abbrev Run := Ex → Scope → J XV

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
  | .prop k d p q, v, ρ => bindJ (getV C v k) fun w => bindJ (dflt ev d ρ w) fun w => bindJ (matchP C n ev p w ρ) fun ρ => matchP C n ev q v ρ
  | .elem i d p q, v, ρ => bindJ (lenV C v) fun l => bindJ (if i < l then getV C v (.idx i) else okJ .undef) fun w => bindJ (dflt ev d ρ w) fun w =>
      bindJ (matchP C n ev p w ρ) fun ρ => matchP C n ev q v ρ
  | .restO used p, v, ρ => bindJ (keysV v) fun ks => bindJ (readAll C v (ks.filter fun k => !used.contains k)) fun kvs =>
      bindJ (lift (allocObj (.ord false kvs 0))) fun o => matchP C n ev p o ρ
  | .restA i p, v, ρ => bindJ (itemsA C v n i) fun vs => bindJ (arrJ vs) fun o => matchP C n ev p o ρ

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

/-- ToString (ECMA-262 7.1.17): of an object the method `toString`, of an array its `join`. -/
def strV (C : Cx) (n : Nat) (ev : Run) (v : XV) : J String := match v with
  | .undef => okJ "undefined"
  | .prim p => prim p
  | v => bindJ (getV C v (.str "toString")) fun f => withH fun h =>
    if isFn h f then ofRes (callV C n ev f v []) else
    match v, C.lib (.str "join") with
    | .ext _, _ => okJ (if isFn h v then "function" else "[object Object]")
    | v, some j => if vIsArray E0 h v then ofRes (callF C n ev j [] v []) else okJ "[object Object]"
    | _, none => okJ "[object Object]"
where
  /-- ToString of a primitive. -/
  prim (p : Prim) : J String := match p.toStr with
    | some s => okJ s
    | none => typeErr
  /-- The result of a conversion function must be a primitive. -/
  ofRes (m : J XV) : J String := bindJ m fun r => match r with
    | .undef => okJ "undefined"
    | .prim p => prim p
    | _ => typeErr

/-- ToPropertyKey (ECMA-262 7.1.19). -/
def keyOf (s : String) : PKey := match s.toNat? with
  | some n => if toString n = s then .idx n else .str s
  | none => .str s

def keyV (C : Cx) (n : Nat) (ev : Run) (v : XV) : J PKey := match v with
  | .prim (.sym n) => okJ (symK n)
  | v => bindJ (strV C n ev v) fun s => okJ (keyOf s)

/-- ToBoolean (ECMA-262 7.1.2). -/
def truthyV : XV → Bool
  | .undef => false
  | .prim p => p.truthy
  | _ => true

def nullish : XV → Bool
  | .undef | .prim .null => true
  | _ => false

/-- IsStrictlyEqual: objects by identity (reactivity.equality.object-identity). -/
def strictV (a b : XV) : Bool := xjEq O a b

/-- ToPrimitive, without `valueOf`. `undefined` counts as NaN, or as a String next to a String. -/
def primV (C : Cx) (n : Nat) (ev : Run) (v : XV) : J (Option Prim) := match v with
  | .undef => okJ none
  | .prim p => okJ (some p)
  | v => bindJ (strV C n ev v) fun s => okJ (some (.str s))

/-- The operands of a binary operator; `undefined` is a String only next to a String, for `+`. -/
def operand (op : String) (a b : Option Prim) : Prim := match a with
  | some p => p
  | none => if op = "+" && (match b with | some (.str _) => true | _ => false) then .str "undefined" else .num ⟨nanBits⟩

def binV (C : Cx) (n : Nat) (ev : Run) (op : String) (a b : XV) : J XV :=
  if op = "===" then okJ (.prim (.bool (strictV a b)))
  else if op = "!==" then okJ (.prim (.bool (!strictV a b)))
  else bindJ (primV C n ev a) fun p => bindJ (primV C n ev b) fun q => match binP op (operand op p q) (operand op q p) with
    | .ok r => okJ (.prim r)
    | .error m => throwN (if m = "Division by zero" then "RangeError" else "TypeError") m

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

def unV (C : Cx) (n : Nat) (ev : Run) (op : String) (v : XV) : J XV :=
  if op = "!" then okJ (.prim (.bool !truthyV v))
  else if op = "typeof" then withH fun h => okJ (.prim (.str (typeofV h v)))
  else if op = "void" then okJ .undef
  else bindJ (primV C n ev v) fun p => match p with
    | some (.big n) => if op = "-" then okJ (.prim (.big (-n))) else typeErr
    | some p => match p.toNum with
      | some x => okJ (.prim (.num (if op = "-" then .of (-x.fl) else x)))
      | none => typeErr
    | none => okJ (.prim (.num ⟨nanBits⟩))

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
  | (sp, e) :: es => bindJ (ev e ρ) fun v => bindJ (if sp then itemsV C n v else okJ [v]) fun vs => bindJ (listV C n ev ρ es) fun r => okJ (vs ++ r)

/-- The properties of an object literal: a later one replaces the value of an earlier one. A spread of a nullish value has none. -/
def propsV (C : Cx) (n : Nat) (ev : Run) (ρ : Scope) : List (Option Ex × Ex) → List (PKey × XV) → J (List (PKey × XV))
  | [], acc => okJ acc
  | (some k, e) :: r, acc => bindJ (ev k ρ) fun k => bindJ (keyV C n ev k) fun k => bindJ (ev e ρ) fun v => propsV C n ev ρ r (putKey acc k v)
  | (none, e) :: r, acc => bindJ (ev e ρ) fun v =>
    if nullish v then propsV C n ev ρ r acc else
      bindJ (keysV v) fun ks => bindJ (readAll C v ks) fun kvs => propsV C n ev ρ r (kvs.foldl (fun a q => putKey a q.1 q.2) acc)

/-- The function objects of the methods of a class. -/
def methsJ (ρ : Scope) : List (PKey × Nat) → J (List (PKey × XV))
  | [] => okJ []
  | (k, f) :: ms => bindJ (lift (allocRec ⟨.fn, f, ρ⟩)) fun a => bindJ (methsJ ρ ms) fun r => okJ ((k, .ext a) :: r)

/-- The fields of the new instance `a` (step 1 of sec-state-fields-runtime-client). -/
def fieldsJ (C : Cx) (ev : Run) (a : Nat) (ρ : Scope) : List (PKey × FieldK × Ex) → J Unit
  | [] => okJ ()
  | (k, .plain, e) :: fs => bindJ (ev e ρ) fun v => bindJ (C.onto a (lift (setEls a fun els => putKey els k v))) fun _ => fieldsJ C ev a ρ fs
  | (_, .state raw slot, e) :: fs => bindJ (ev e ρ) fun v => bindJ (C.rw (bindJ (lift (stateVar E0 raw v)) fun s => lift (setEls a fun els => els ++ [(slotK slot, sigV s)]))) fun _ =>
      fieldsJ C ev a ρ fs
  | (_, .der slot code, _) :: fs => bindJ (C.rw (bindJ (newDer code ρ) fun s => lift (setEls a fun els => els ++ [(slotK slot, sigV s)]))) fun _ => fieldsJ C ev a ρ fs

/-- `new c(...vs)`. -/
def newV (C : Cx) (n : Nat) (ev : Run) (c : XV) (vs : List XV) : J XV := withH fun h => match c with
  | .ext b => match recAt h b with
    | some ⟨.env, id, els⟩ => match propOf els ctorK with
      | some (.ext e) => match recAt h e with
        | some ⟨_, _, ρ⟩ => bindJ (lift (allocRec ⟨.inst, id, [(clsK, .ext b)]⟩)) fun a =>
            bindJ (fieldsJ C ev a ((.str "this", .ext a) :: ρ) (C.cls id).fields) fun _ =>
            bindJ (match (C.cls id).ctor with | some f => callF C n ev f ρ (.ext a) vs | none => okJ .undef) fun _ => okJ (.ext a)
        | none => typeErr
      | _ => typeErr
    | _ => typeErr
  | _ => typeErr

/-- `o[k](...vs)`: a method that the object has, or a method of arrays. -/
def callM (C : Cx) (n : Nat) (ev : Run) (o : XV) (k : PKey) (vs : List XV) : J XV := bindJ (getV C o k) fun f => withH fun h =>
  match f, C.lib k with
  | .undef, some j => if vIsArray E0 h o then callF C n ev j [] o vs else typeErr
  | f, _ => callV C n ev f o vs

/-- `try`/`catch`: `ban` and `return` pass. -/
def tryJ (m : J XV) (f : XV → J XV) : J XV := M.bind m fun r => match r with
  | .error (.thr v) => f v
  | .error x => endJ x
  | .ok v => okJ v

/-- The evaluation of an expression with a bound on its depth; at the bound it ends with `ban`. -/
def evalN (C : Cx) : Nat → Run
  | 0, _, _ => banJ
  | n + 1, e, ρ =>
    let ev := evalN C n
    let var := fun (x : Nat) => propOf ρ (.idx x)
    match e with
    | .undef => okJ .undef
    | .lit p => okJ (.prim p)
    | .this => okJ ((propOf ρ (.str "this")).getD .undef)
    | .var x => match var x with | some v => okJ v | none => banJ
    | .cell x => match var x with
      | some (.ho a) => withH fun h => okJ (match h.objs[a]? with | some (.ord _ ps _) => (propOf ps (.idx 0)).getD .undef | _ => .undef)
      | _ => banJ
    | .sig x => withSig (var x) fun s => lift (getVar s)
    | .der x => withDer (var x)
    | .letv x e b => bindJ (ev e ρ) fun v => ev b ((.idx x, v) :: ρ)
    | .letC x e b => bindJ (ev e ρ) fun v => bindJ (declC x v ρ) (ev b)
    | .letS raw x e b => bindJ (ev e ρ) fun v => bindJ (declS C raw x v ρ) (ev b)
    | .letD x f b => C.rw (bindJ (newDer f ρ) fun s => ev b ((.idx x, sigV s) :: ρ))
    | .letP p e b => bindJ (ev e ρ) fun v => bindJ (matchP C n ev p v ρ) (ev b)
    | .asgC x e => bindJ (ev e ρ) fun v => match var x with
      | some (.ho a) => C.onto a (bindJ (lift (objSet E0 a (.idx 0) v)) fun _ => okJ v)
      | _ => banJ
    | .asgS raw x e => bindJ (ev e ρ) fun v => withSig (var x) fun s => C.rw (lift (setVarX E0 s raw v))
    | .arr es => bindJ (listV C n ev ρ es) arrJ
    | .obj kvs => bindJ (propsV C n ev ρ kvs []) fun ps => lift (allocObj (.ord false ps 0))
    | .get o k => bindJ (ev o ρ) fun o => bindJ (ev k ρ) fun k => bindJ (keyV C n ev k) (getV C o)
    | .opt o x b => bindJ (ev o ρ) fun v => if nullish v then okJ .undef else ev b ((.idx x, v) :: ρ)
    | .set o k e => bindJ (ev o ρ) fun o => bindJ (ev k ρ) fun k => bindJ (keyV C n ev k) fun k => bindJ (ev e ρ) fun v => bindJ (setV C o k v) fun _ => okJ v
    | .del o k => bindJ (ev o ρ) fun o => bindJ (ev k ρ) fun k => bindJ (keyV C n ev k) fun k => bindJ (delV C o k) fun _ => okJ (.prim (.bool true))
    | .has k o => bindJ (ev k ρ) fun k => bindJ (ev o ρ) fun o => bindJ (keyV C n ev k) fun k => bindJ (hasV o k) fun b => okJ (.prim (.bool b))
    | .keys o => bindJ (ev o ρ) fun o => bindJ (keysV o) fun ks => arrJ (ks.map fun k => .prim (.str (match k with | .str s => s | .idx i => toString i | .sym _ => "")))
    | .fn f => bindJ (lift (allocRec ⟨.fn, f, ρ⟩)) fun a => okJ (.ext a)
    | .cls c => bindJ (methsJ ρ (C.cls c).meths) fun ms => bindJ (lift (allocRec ⟨.fn, 0, ρ⟩)) fun e =>
        bindJ (lift (allocRec ⟨.env, c, (ctorK, .ext e) :: ms⟩)) fun a => okJ (.ext a)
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
    | .whl c b => bindJ (ev c ρ) fun v => if truthyV v then bindJ (ev b ρ) fun _ => ev (.whl c b) ρ else okJ .undef
    | .untrack e => StateExt.untrack (ev e ρ)
    | .snap e => bindJ (ev e ρ) fun v => lift (snapshot E0 64 true v)
    | .eager e => ev e ρ
    | .host f as => bindJ (listV C n ev ρ as) fun vs => lift (C.host f vs)
    | .print l e => bindJ (ev e ρ) fun v => fun h => .ret (.ok (.ok .undef) { h with log := h.log ++ [l ++ " " ++ showV h v] })

/-! ## Evaluations as programs over the signals -/

/-- The bound on the depth. Each iteration of a loop and each element that an iterator gives counts too, so the bound is no stack of an ECMAScript
    engine: an evaluation that reaches it ends with `ban` and has no result here, and nothing in the program can catch that. -/
def depth : Nat := 2000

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
  inCell (beginRun .derived) (fun h => callV (C.reads h) depth (evalN (C.reads h) depth) (.ext a) .undef []) held

/-- The function of a signal: a derived has an odd number. -/
def derOf (C : Cx) (s : Nat) : Option (Prg (SV Prim) (SV Prim)) := if s % 2 = 1 then some (derP C (s / 2)) else none

/-- The result of an expression of a template: its value or its exception; `none` if it did what its mode forbids. -/
def outcome {α : Type} : Except Ab α → Except (Option XV) α
  | .ok v => .ok v
  | .error (.thr v) => .error (some v)
  | .error _ => .error none

/-- An expression of the template or of a prop, in an effect or a block of the template (sec-reactivity-effect-kinds). -/
def exprP (C : Cx) (e : Ex) (ρ : Scope) : Prg (SV Prim) (Except (Option XV) XV) :=
  inCell (beginRun .effect) (fun h => evalN (C.reads h) depth e ρ) outcome

/-- The text of an expression tag (markup.expression-tag.stringify): empty for `null` and `undefined`. -/
def textJ (C : Cx) (n : Nat) (ev : Run) (v : XV) : J String := if nullish v then okJ "" else strV C n ev v

/-- The value of an attribute (sec-attribute-runtime-client): a nullish value removes it. -/
def attrJ (C : Cx) (n : Nat) (ev : Run) (v : XV) : J (Option String) := if nullish v then okJ none else bindJ (strV C n ev v) fun s => okJ (some s)

/-- The items of an each block (sec-each-block): none for a nullish value. -/
def itemsJ (C : Cx) (n : Nat) (v : XV) : J (List XV) := if nullish v then okJ [] else itemsV C n v

def textP (C : Cx) (v : XV) : Prg (SV Prim) (Except (Option XV) String) :=
  inCell (beginRun .effect) (fun h => textJ (C.reads h) depth (evalN (C.reads h) depth) v) outcome
def attrP (C : Cx) (v : XV) : Prg (SV Prim) (Except (Option XV) (Option String)) :=
  inCell (beginRun .effect) (fun h => attrJ (C.reads h) depth (evalN (C.reads h) depth) v) outcome
def itemsP (C : Cx) (v : XV) : Prg (SV Prim) (Except (Option XV) (List XV)) :=
  inCell (beginRun .effect) (fun h => itemsJ (C.reads h) depth v) outcome

/-- An expression tag: the evaluation of its expression and the conversion of the value are one run of the effect that sets the text
    (markup.expression-tag.stringify). -/
def tagP (C : Cx) (e : Ex) (ρ : Scope) : Prg (SV Prim) (Except (Option XV) String) :=
  inCell (beginRun .effect) (fun h => bindJ (evalN (C.reads h) depth e ρ) (textJ (C.reads h) depth (evalN (C.reads h) depth))) outcome

/-- An event handler (`k = none`) or an effect: it may write. -/
def actP (C : Cx) (k : Option RK) (m : Cx → J XV) : Prg (SV Prim) (Except (Option XV) XV) :=
  inCell (match k with | some k => beginRun k | none => endRun) (fun _ => m { C with base := none }) outcome

/-- The memory at the start. -/
def mem0 : HH := ⟨[], [], 1, none, 0, false, [], [], [], []⟩

end SvelteReactivity.Pkg00Front30
