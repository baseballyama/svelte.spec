/-
  Annex D.1, package 05-derived-effects-05 (sec-initializederiveddeclarator, sec-desugarderiveddestructuring,
  sec-derived-fields): the language of the machine of `Pkg05DerivedEffects05Machine.lean`:

  * expressions (`Expr`) with ordinary variables that can be reassigned, arrow functions, calls, `this`, and
    accesses to properties, evaluated in a lexical environment (`evalE`);
  * binding patterns (`Pat`), and `dTgt`, the operations DesugarDerivedDestructuring and BindDerivedPattern,
    which give the deriveds that a destructuring declarator creates;
  * classes with derived fields, and the evaluation of `new` (`construct`);
  * statements (`Stmt`).

  Clause references: sec-derived-variables, sec-desugarderiveddestructuring, sec-initializederiveddeclarator,
  sec-derived-runtime-client, sec-derived-override, sec-derived-fields.
-/
import SvelteReactivity.Pkg05DerivedEffects05Machine

namespace SvelteReactivity.Pkg05DerivedEffects05

open SvelteReactivity

/-! ### Values -/

def Slots.toList : Slots → List Slot
  | .nil => []
  | .cons x xs => x :: xs.toList

def Slots.ofList : List Slot → Slots
  | [] => .nil
  | x :: xs => .cons x (.ofList xs)

/-- A property: its key, whether it is an own enumerable one, and its slot. -/
abbrev Prop1 := String × Bool × Slot

def Props.toList : Props → List Prop1
  | .nil => []
  | .cons k o x ps => (k, o, x) :: ps.toList

def Props.ofList : List Prop1 → Props
  | [] => .nil
  | (k, o, x) :: ps => .cons k o x (.ofList ps)

def Val.nullish : Val → Bool
  | .undef => true
  | .null => true
  | _ => false

/-- The value of an item of an iterable. -/
def itemVal : Slot → Val
  | .data v => v
  | _ => .undef

/-- The characters of a string, the values of its iterator. -/
def strItems (s : String) : List Slot := s.toList.map (fun c => .data (.str (String.singleton c)))

/-- The first property with a key. -/
def findProp (key : String) : List Prop1 → Option Slot
  | [] => none
  | (k, _, x) :: ps => if k = key then some x else findProp key ps

/-- The property `key` of a value that is not null or undefined, if it has one. -/
def slotOf (v : Val) (key : String) : Option Slot :=
  match v with
  | .obj _ ps => findProp key ps.toList
  | .arr _ xs => if key = "length" then some (.data (.num xs.toList.length)) else
      match key.toNat? with
      | some i => xs.toList[i]?
      | none => none
  | _ => none

/-- The properties of an array: its elements, by index. -/
def indexed : Nat → List Slot → List Prop1
  | _, [] => []
  | i, x :: xs => (toString i, true, x) :: indexed (i + 1) xs

/-- The properties of a value in order. -/
def propsOf : Val → List Prop1
  | .obj _ ps => ps.toList
  | .arr _ xs => indexed 0 xs.toList
  | _ => []

/-- The own enumerable properties whose keys are not excluded, which a rest element collects (CopyDataProperties). -/
def restOf (excl : List String) (ps : List Prop1) : List Prop1 := ps.filter (fun p => p.2.1 && !(excl.contains p.1))

/-! ### Programs -/

/-- Runs `c`, then `f` with its value; an exception of `c` completes the whole. -/
def Code.then (c : Code) (f : Val → Code) : Code :=
  c.bind (fun r => match r with | .ok v => f v | .error x => .throw x)

/-- Throws an error of class (or with code) `kind`. -/
def Code.fail (kind : String) : Code := .throw (.err kind)

/-- A value with a new identity. -/
def newId (f : Nat → Val) : Code := .peek (fun h => .poke { h with next := h.next + 1 } (.ret (f h.next)))

/-- The value of a slot (a property access): a tracked read of a state or derived variable. -/
def readSlot : Slot → Code
  | .data v => .ret v
  | .src i => .get true (.src i) .done
  | .der k => .get true (.der k) .done
  | .cell c => .peek (fun h => .ret ((h.cells c).getD .undef))

/-- Property access `v.key` (ECMA-262 GetValue): null and undefined throw a TypeError. -/
def getMem (v : Val) (key : String) : Code :=
  if v.nullish then .fail "TypeError" else
    match slotOf v key with
    | some s => readSlot s
    | none => .ret .undef

/-- Assignment to a property: the setter of a derived field is AssignDerived (sec-derived-fields). Data
  properties of the model are constant. -/
def setMem (v : Val) (key : String) (w : Val) : Code :=
  if v.nullish then .fail "TypeError" else
    match slotOf v key with
    | some (.src i) => .set i w .done
    | some (.der k) => .assign k w .done
    | some (.cell c) => .peek (fun h => .poke { h with cells := fset h.cells c (some w) } (.ret w))
    | _ => .fail "TypeError"

/-- The value of a variable; an uninitialized binding throws a ReferenceError (ECMA-262 GetBindingValue). -/
def readRef : Ref → Code
  | .cell c => .peek (fun h => match h.cells c with | some v => .ret v | none => .fail "ReferenceError")
  | .src i => .peek (fun h => if h.slive i then .get true (.src i) .done else .fail "ReferenceError")
  | .der k => .peek (fun h => if h.dlive k then .get true (.der k) .done else .fail "ReferenceError")

/-- An assignment to a variable. -/
def writeRef (r : Ref) (w : Val) : Code :=
  match r with
  | .cell c => .peek (fun h => match h.cells c with
      | some _ => .poke { h with cells := fset h.cells c (some w) } (.ret w)
      | none => .fail "ReferenceError")
  | .src i => .peek (fun h => if h.slive i then .set i w .done else .fail "ReferenceError")
  | .der k => .peek (fun h => if h.dlive k then .assign k w .done else .fail "ReferenceError")

/-! ### Expressions -/

/-- An expression. `lam i` is the arrow function with the code number `i`; `gen name once items` creates an
  iterable; `obj own inherited` is an object literal, with a prototype that has the properties `inherited`. -/
inductive Expr where
  | lit (v : Val)
  | var (x : String)
  | this
  | mem (e : Expr) (key : String)
  | add (a b : Expr)
  | mul (a b : Expr)
  | eq (a b : Expr)
  | cond (a b c : Expr)
  | seq (a b : Expr)
  | lam (i : Nat)
  | call (f : Expr) (args : List Expr)
  | asg (x : String) (e : Expr)
  | asgMem (o : Expr) (key : String) (e : Expr)
  | log (e : Expr)
  | arr (es : List Expr)
  | obj (own inherited : List (String × Expr))
  | gen (name : String) (once : Bool) (items : List Expr)
  | untrack (e : Expr)
  | raise (e : Expr)
  deriving Repr

/-- The code of an arrow function `(params) => body`. -/
structure FnDef where
  params : List String
  body : Expr
  deriving Repr

/-- Addition of numbers and of strings; of other values, the model gives `NaN`. -/
def addV : Val → Val → Val
  | .num a, .num b => .num (a + b)
  | .str a, .str b => .str (a ++ b)
  | .str a, .num b => .str (a ++ toString b)
  | .num a, .str b => .str (toString a ++ b)
  | _, _ => .nan

def mulV : Val → Val → Val
  | .num a, .num b => .num (a * b)
  | _, _ => .nan

def truthy : Val → Bool
  | .undef => false
  | .null => false
  | .nan => false
  | .bool b => b
  | .num n => n != 0
  | .str s => s != ""
  | _ => true

/-- Every tracked read of the program becomes an untracked one (sec-untrack). -/
def Code.untracked : Code → Code
  | .ret v => .ret v
  | .throw x => .throw x
  | .peek k => .peek (fun h => (k h).untracked)
  | .poke h c => .poke h c.untracked
  | .get _ s k => .get false s (fun r => (k r).untracked)
  | .set i v k => .set i v (fun r => (k r).untracked)
  | .assign d v k => .assign d v (fun r => (k r).untracked)
  | .mkSrc i v k => .mkSrc i v (fun r => (k r).untracked)
  | .mkDer d l c k => .mkDer d l c (fun r => (k r).untracked)

/-- Evaluates expressions in order, then continues with their values. -/
def evalList (ev : Expr → Code) : List Expr → (List Val → Code) → Code
  | [], k => k []
  | e :: es, k => (ev e).then (fun v => evalList ev es (fun vs => k (v :: vs)))

/-- Binds the parameters of a function to new variables. -/
def bindParams (h : Host) (env : Scope) : List String → List Val → Host × Scope
  | [], _ => (h, env)
  | x :: xs, vs =>
    bindParams { h with ncell := h.ncell + 1, cells := fset h.cells h.ncell (some (vs.headD .undef)) }
      ((x, .cell h.ncell) :: env) xs vs.tail

/-- Call (ECMA-262) of a value with arguments, where `ev` evaluates the body of a function: a value that is not
  a function throws a TypeError. -/
def callV (F : Nat → FnDef) (ev : Expr → Scope → Val → Code) (f : Val) (args : List Val) : Code :=
  match f with
  | .clo _ i env t => .peek (fun h =>
      let q := bindParams h env (F i).params args
      .poke q.1 (ev (F i).body q.2 t))
  | _ => .fail "TypeError"

/-- Evaluation of an expression in the environment `ρ` with `this` = `t` (ECMA-262). `F` gives the code of the
  arrow functions; the number bounds the depth of the evaluation, as the stack does: beyond it, a RangeError is
  thrown. -/
def evalE (F : Nat → FnDef) : Nat → Expr → Scope → Val → Code
  | 0, _, _, _ => .fail "RangeError"
  | n + 1, e, ρ, t =>
    let ev := fun e => evalE F n e ρ t
    match e with
    | .lit v => .ret v
    | .var x => match ρ.lookup x with | some r => readRef r | none => .fail "ReferenceError"
    | .this => .ret t
    | .mem o key => (ev o).then (fun v => getMem v key)
    | .add a b => (ev a).then (fun x => (ev b).then (fun y => .ret (addV x y)))
    | .mul a b => (ev a).then (fun x => (ev b).then (fun y => .ret (mulV x y)))
    | .eq a b => (ev a).then (fun x => (ev b).then (fun y => .ret (.bool (strictEq x y))))
    | .cond a b c => (ev a).then (fun x => if truthy x then ev b else ev c)
    | .seq a b => (ev a).then (fun _ => ev b)
    | .lam i => newId (fun id => .clo id i ρ t)
    | .call f args => (ev f).then (fun g => evalList ev args (fun vs => callV F (evalE F n) g vs))
    | .asg x e => (ev e).then (fun v => match ρ.lookup x with | some r => writeRef r v | none => .fail "ReferenceError")
    | .asgMem o key e => (ev o).then (fun v => (ev e).then (fun w => setMem v key w))
    | .log e => (ev e).then (fun v => .peek (fun h => .poke { h with log := h.log ++ [v] } (.ret .undef)))
    | .arr es => evalList ev es (fun vs => newId (fun id => .arr id (.ofList (vs.map .data))))
    | .obj own inh => evalList ev (own.map (·.2)) (fun vs => evalList ev (inh.map (·.2)) (fun ws =>
        newId (fun id => .obj id (.ofList
          ((own.map (·.1)).zipWith (fun k v => (k, true, .data v)) vs ++
           (inh.map (·.1)).zipWith (fun k v => (k, false, .data v)) ws)))))
    | .gen name once items => evalList ev items (fun vs => newId (fun id => .iter id once name (.ofList (vs.map .data))))
    | .untrack e => (ev e).untracked
    | .raise e => (ev e).then .throw

/-- Call of a value (`$derived.by(f)`, whose function is called with no argument), with the depth `n`. -/
def callE (F : Nat → FnDef) (n : Nat) (f : Val) : Code := callV F (evalE F n) f []

/-! ### Iteration -/

/-- GetIterator (ECMA-262): a new iteration of an iterable starts at its first item; a one-shot iterator goes on
  where it is. -/
def itOpen (id : Nat) (once : Bool) (name : String) (h : Host) : Host :=
  { h with opens := fset h.opens id (h.opens id + 1), pos := if once then h.pos else fset h.pos id 0,
           log := h.log ++ [.str (name ++ " open")] }

/-- At most `n` iteration steps (ECMA-262 IteratorStepValue): the values obtained, and whether the iterator is
  done. -/
def itTake (id : Nat) (name : String) (items : List Slot) : Nat → Host → Host × List Val × Bool
  | 0, h => (h, [], false)
  | n + 1, h =>
    let h1 := { h with log := h.log ++ [.str (name ++ " next")] }
    match items[h.pos id]? with
    | none => (h1, [], true)
    | some x =>
      let q := itTake id name items n { h1 with pos := fset h.pos id (h.pos id + 1) }
      (q.1, itemVal x :: q.2.1, q.2.2)

/-- IteratorClose (ECMA-262): the `return` method is called; a one-shot iterator is then finished. -/
def itClose (id : Nat) (once : Bool) (name : String) (items : List Slot) (h : Host) : Host :=
  { h with pos := if once then fset h.pos id items.length else h.pos, log := h.log ++ [.str (name ++ " return")] }

/-- The iteration of BindDerivedPattern, step 1.a, for a pattern with `n` elements before its rest element: the
  iterator is opened once; `n` steps, or steps until it is done if there is a rest element; it is closed if it is
  not done. -/
def iterate (id : Nat) (once : Bool) (name : String) (items : List Slot) (n : Nat) (rest : Bool) (h : Host) :
    Host × List Val :=
  let q := itTake id name items (if rest then items.length + 1 else n) (itOpen id once name h)
  (if q.2.2 then q.1 else itClose id once name items q.1, q.2.1)

/-! ### Patterns -/

mutual
/-- A binding pattern (ECMA-262 BindingPattern); the default values are given by their code. -/
inductive Pat where
  | id (x : String)
  | obj (ps : PProps)
  | arr (es : PElems)
/-- The properties of an object pattern: `key: target = default`, or a rest element. -/
inductive PProps where
  | nil
  | rest (x : String)
  | cons (key : String) (d : Option Code) (p : Pat) (ps : PProps)
/-- The elements of an array pattern: a hole, `target = default`, or a rest element. -/
inductive PElems where
  | nil
  | rest (p : Pat)
  | hole (es : PElems)
  | cons (d : Option Code) (p : Pat) (es : PElems)
end

/-- The number of elements before the rest element. -/
def PElems.count : PElems → Nat
  | .nil => 0
  | .rest _ => 0
  | .hole es => es.count + 1
  | .cons _ _ es => es.count + 1

def PElems.hasRest : PElems → Bool
  | .nil => false
  | .rest _ => true
  | .hole es => es.hasRest
  | .cons _ _ es => es.hasRest

/-- `Get(source)` of BindDerivedPattern. -/
def getDer (k : Nat) : Code := .get true (.der k) .done

/-- The default value replaces undefined; it is evaluated only then. -/
def withDefault (d : Option Code) (v : Val) : Code :=
  match d with
  | some c => if v = .undef then c else .ret v
  | none => .ret v

/-- Reads slots in order, then continues with their values. -/
def readVals : List Slot → (List Val → Code) → Code
  | [], k => k []
  | s :: ss, k => (readSlot s).then (fun v => readVals ss (fun vs => k (v :: vs)))

/-- An array of values with a new identity. -/
def newArr (vs : List Val) : Code := newId (fun id => .arr id (.ofList (vs.map .data)))

/-- An own enumerable data property. -/
def dataProp (key : String) (v : Val) : Prop1 := (key, true, .data v)

/-- Step 2.a.i for a property: the property of the source, replaced by the default value if it is undefined. -/
def propCode (src : Nat) (key : String) (d : Option Code) : Code :=
  (getDer src).then (fun v => (getMem v key).then (withDefault d))

/-- Step 2.a.i for a rest element: a new object with the remaining own enumerable properties. -/
def restCode (src : Nat) (excl : List String) : Code :=
  (getDer src).then (fun v => if v.nullish then .fail "TypeError" else
    let ps := restOf excl (propsOf v)
    readVals (ps.map (·.2.2)) (fun vs => newId (fun id => .obj id (.ofList ((ps.map (·.1)).zipWith dataProp vs)))))

/-- Step 1.a: the list of the values that array destructuring obtains with `n` elements and perhaps a rest
  element. -/
def listCode (src n : Nat) (rest : Bool) : Code :=
  (getDer src).then (fun v => match v with
    | .arr _ xs => readVals (if rest then xs.toList else xs.toList.take n) newArr
    | .iter id once name items => .peek (fun h =>
        let q := iterate id once name items.toList n rest h
        .poke q.1 (newArr q.2))
    | .str s => readVals (if rest then strItems s else (strItems s).take n) newArr
    | _ => .fail "TypeError")

/-- The value at index `i` of the list, or undefined. -/
def listAt (v : Val) (i : Nat) : Val :=
  match v with
  | .arr _ xs => ((xs.toList[i]?).map itemVal).getD .undef
  | _ => .undef

/-- Step 1.b.ii: the value at index `i`, replaced by the default value if it is undefined. -/
def elemCode (list i : Nat) (d : Option Code) : Code := (getDer list).then (fun v => withDefault d (listAt v i))

/-- Step 1.b.i: a new array of the values at index `i` and after. -/
def tailCode (list i : Nat) : Code :=
  (getDer list).then (fun v => match v with
    | .arr _ xs => newArr ((xs.toList.drop i).map itemVal)
    | _ => .fail "TypeError")

/-- A derived that the desugaring creates: its number, its function, and the variable that is bound to it, if
  any. -/
structure DDecl where
  num : Nat
  code : Code
  name : Option String

mutual
/-- BindDerivedPattern (sec-desugarderiveddestructuring) for a target `p` whose value the function `f` computes:
  a derived with the number `b` and the function `f`, bound to the identifier if `p` is one; otherwise the
  deriveds of the pattern, which read it. The deriveds are numbered in the order of their creation. For the
  pattern of a declarator, `f` is the function of `whole` (DesugarDerivedDestructuring, step 2). -/
def dTgt : Pat → Code → Nat → List DDecl
  | .id x, f, b => [⟨b, f, some x⟩]
  | .obj ps, f, b => ⟨b, f, none⟩ :: dProps ps b [] (b + 1)
  | .arr es, f, b => ⟨b, f, none⟩ :: ⟨b + 1, listCode b es.count es.hasRest, none⟩ :: dElems es (b + 1) 0 (b + 2)
/-- Step 2.a; `excl` are the keys of the properties before. -/
def dProps : PProps → Nat → List String → Nat → List DDecl
  | .nil, _, _, _ => []
  | .rest x, src, excl, b => [⟨b, restCode src excl, some x⟩]
  | .cons key d p ps, src, excl, b =>
    let l := dTgt p (propCode src key d) b
    l ++ dProps ps src (key :: excl) (b + l.length)
/-- Step 1.b; `i` is the index of the next element. -/
def dElems : PElems → Nat → Nat → Nat → List DDecl
  | .nil, _, _, _ => []
  | .rest p, list, i, b => dTgt p (tailCode list i) b
  | .hole es, list, i, b => dElems es list (i + 1) b
  | .cons d p es, list, i, b =>
    let l := dTgt p (elemCode list i d) b
    l ++ dElems es list (i + 1) (b + l.length)
end

/-- The variables that the desugaring binds, with the numbers of their deriveds. -/
def binds (l : List DDecl) : List (String × Nat) := l.filterMap (fun d => d.name.map (fun x => (x, d.num)))

/-- Creates the deriveds in order and initializes the bindings of the variables. Only the variables of a `let`
  declaration can be assigned; the other deriveds have no name. -/
def declare (isLet : Bool) : List DDecl → Code
  | [] => .ret .undef
  | d :: ds => .mkDer d.num (isLet && d.name.isSome) d.code (fun r => match r with
      | .error x => .throw x
      | .ok _ => .peek (fun h =>
          .poke (if d.name.isSome then { h with dlive := fset h.dlive d.num true } else h) (declare isLet ds)))

/-! ### Classes -/

/-- What a member of a class declares: an ordinary field, a `$state` field, a `$derived` or `$derived.by` field, or
  (in a constructor) a statement that is an expression. -/
inductive MKind where
  | data
  | state
  | derived
  | derivedBy
  | run
  deriving DecidableEq, Repr

/-- A member: a field definition, or (`ctor`) a statement `this.key = ...` of the constructor (sec-derived-fields).
  The key of a private field starts with `#`. -/
structure Member where
  key : String
  kind : MKind
  e : Expr
  ctor : Bool
  deriving Repr

/-- A class: the parameters of its constructor, and its members: the field definitions, then the statements of
  the constructor. -/
structure ClassDef where
  params : List String
  members : List Member
  deriving Repr

/-- The slot of member number `j` of an instance: its variables have the numbers from `b` and `c`. -/
def Member.slot (m : Member) (b c j : Nat) : List Prop1 :=
  match m.kind with
  | .data => [(m.key, !m.key.startsWith "#", .cell (c + j))]
  | .state => [(m.key, false, .src (b + j))]
  | .derived => [(m.key, false, .der (b + j))]
  | .derivedBy => [(m.key, false, .der (b + j))]
  | .run => []

/-- The properties of an instance: a `$state` or derived field is a pair of accessors. -/
def memberSlots (b c : Nat) : Nat → List Member → List Prop1
  | _, [] => []
  | j, m :: ms => m.slot b c j ++ memberSlots b c (j + 1) ms

/-- Evaluates the members in order with `this` = `t`: the initializer of an ordinary or a `$state` field is
  evaluated; for a derived field, a derived is created, whose function evaluates the expression with this
  `this` (for `$derived.by`, calls the function that the argument evaluates to). `ρ` is the environment of the
  class and `ρc` that of the constructor. -/
def initMembers (F : Nat → FnDef) (n b c : Nat) (ρ ρc : Scope) (t : Val) : Nat → List Member → Code
  | _, [] => .ret t
  | j, m :: ms =>
    let env := if m.ctor then ρc else ρ
    let next := initMembers F n b c ρ ρc t (j + 1) ms
    let mk := fun (code : Code) => Code.mkDer (b + j) true code (fun r => match r with | .ok _ => next | .error x => .throw x)
    match m.kind with
    | .derived => mk (evalE F n m.e env t)
    | .derivedBy => (evalE F n m.e env t).then (fun f => mk (callE F n f))
    | .state => (evalE F n m.e env t).then (fun v => .mkSrc (b + j) v (fun _ => next))
    | .data => (evalE F n m.e env t).then (fun v => .peek (fun h => .poke { h with cells := fset h.cells (c + j) (some v) } next))
    | .run => (evalE F n m.e env t).then (fun _ => next)

/-- `new C(args)`: the instance has a new identity and new variables; the signals of its fields have the numbers
  from `b`. -/
def construct (F : Nat → FnDef) (n : Nat) (C : ClassDef) (b : Nat) (ρ : Scope) (args : List Val) : Code :=
  .peek (fun h =>
    let c := h.ncell
    let t := Val.obj h.next (.ofList (memberSlots b c 0 C.members))
    let q := bindParams { h with next := h.next + 1, ncell := c + C.members.length } ρ C.params args
    .poke q.1 (initMembers F n b c ρ q.2 t 0 C.members))

/-! ### Statements -/

/-- A statement at the top level of the program or of an event handler:
  * `expr e`; `letVar c e`: `let x = e`, with the ordinary variable `c`; `letState i e`: `let x = $state(e)` for a
    value that is not an object; `letProxy i b e`: the same for a new object or array, whose properties become
    the state variables from `b`;
  * `letDerived isLet p e b`: `let p = $derived(e)`, and `letDerivedBy`: `let p = $derived.by(e)`, whose deriveds
    have the numbers from `b`;
  * `letNew c C args b`: `const x = new C(args)`. -/
inductive Stmt where
  | expr (e : Expr)
  | letVar (c : Nat) (e : Expr)
  | letState (i : Nat) (e : Expr)
  | letProxy (i b : Nat) (e : Expr)
  | letDerived (isLet : Bool) (p : Pat) (e : Expr) (b : Nat)
  | letDerivedBy (isLet : Bool) (p : Pat) (e : Expr) (b : Nat)
  | letNew (c : Nat) (C : ClassDef) (args : List Expr) (b : Nat)

/-- The function of `$derived(e)` (step 3.a of sec-initializederiveddeclarator): it evaluates `e` in the environment
  of the declaration. -/
def derivedFn (F : Nat → FnDef) (n : Nat) (ρ : Scope) (e : Expr) : Code := evalE F n e ρ .undef

/-- State variables from `b` for the values of slots. -/
def mkSrcs (b : Nat) : List Slot → Code → Code
  | [], k => k
  | s :: ss, k => .mkSrc b (itemVal s) (fun _ => mkSrcs (b + 1) ss k)

/-- The slots of a state proxy (sec-createstateproxy) whose properties are the state variables from `b`. -/
def proxySlots (b : Nat) (l : List Slot) : List Slot := (List.range l.length).map (fun i => .src (b + i))

/-- The code of a statement in the scope `ρ` of the program. -/
def Stmt.code (F : Nat → FnDef) (n : Nat) (ρ : Scope) : Stmt → Code
  | .expr e => evalE F n e ρ .undef
  | .letVar c e => (evalE F n e ρ .undef).then (fun v => .peek (fun h => .poke { h with cells := fset h.cells c (some v) } (.ret .undef)))
  | .letState i e => (evalE F n e ρ .undef).then (fun v => .mkSrc i v (fun _ =>
      .peek (fun h => .poke { h with slive := fset h.slive i true } (.ret .undef))))
  | .letProxy i b e => (evalE F n e ρ .undef).then (fun v =>
      let q : Val × List Slot := match v with
        | .obj id ps => (.obj id (.ofList (ps.toList.zipWith (fun p s => (p.1, p.2.1, s)) (proxySlots b (ps.toList.map (·.2.2))))),
            ps.toList.map (·.2.2))
        | .arr id xs => (.arr id (.ofList (proxySlots b xs.toList)), xs.toList)
        | v => (v, [])
      mkSrcs b q.2 (.mkSrc i q.1 (fun _ => .peek (fun h => .poke { h with slive := fset h.slive i true } (.ret .undef)))))
  | .letDerived l p e b => declare l (dTgt p (derivedFn F n ρ e) b)
  | .letDerivedBy l p e b => (evalE F n e ρ .undef).then (fun f => declare l (dTgt p (callE F n f) b))
  | .letNew c C args b => evalList (fun e => evalE F n e ρ .undef) args (fun vs =>
      (construct F n C b ρ vs).then (fun v => .peek (fun h => .poke { h with cells := fset h.cells c (some v) } (.ret .undef))))

end SvelteReactivity.Pkg05DerivedEffects05
