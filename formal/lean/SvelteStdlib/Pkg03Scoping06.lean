/-
  Annex D.10 (SvelteStdlib), work package 03-scoping-06: assignments to store subscriptions
  (sec-store-subscription-assignment), the store case of legacy state (store.sub.legacy-reassigned-let)
  and store subscriptions during server rendering (sec-store-subscriptions-server).

  The code of components is an abstract syntax (`Expr`, `Pat`) with the assignment forms of ECMA-262: `=`, the
  compound and logical assignment operators, `++` and `--`, destructuring, and the heads of `for-of` and `for-in`
  statements. Its evaluator `eval` runs on the machine of Pkg03Scoping05: every read of a store subscription is
  `storeGet`, and every call of `store.set` is `callSet`, for any stores. So the theorems of that package
  hold at every point of every run of this one (`eval_reach`).

  A world (`W`) adds to the state of that machine a heap of ordinary objects and arrays, local
  variables, the collections of each blocks, and effects whose functions are expressions.

  What ECMA-262 defines and this package only uses is an oracle (`Js`): the operators, the addition of Numbers,
  and the conversions of strings and objects to numeric values.
-/
import SvelteStdlib.Pkg03Scoping05Writable
import Std.Data.String.ToInt

namespace SvelteStdlib
namespace Pkg03Scoping06

open Pkg03Scoping05 hiding init flush batch rounds visit visit_runs flush_runs doOp Op runs

/-! ## Values -/

/-- A Number: an integer, -0 or NaN. -/
inductive Num where
  | int (n : Int)
  | negz
  | nan
deriving DecidableEq, Repr, Inhabited

/-- An ECMAScript value. `obj o` is the object `o` of the heap, or a store. -/
inductive JV where
  | undef
  | null
  | bool (b : Bool)
  | num (x : Num)
  | big (n : Int)
  | str (s : String)
  | obj (o : Nat)
deriving DecidableEq, Repr, Inhabited

/-- The value in the machine of Pkg03Scoping05, which has no BigInt: a BigInt and a String are strings with
    different first characters there. `dec_enc`: no value is lost; `enc_safeEq`: SafeEquals
    (sec-safeequals) is the same. -/
def enc : JV → Val
  | .undef => .undef
  | .null => .null
  | .bool b => .bool b
  | .num (.int n) => .num n
  | .num .negz => .negz
  | .num .nan => .nan
  | .big n => .str ("n" ++ n.repr)
  | .str s => .str ("s" ++ s)
  | .obj o => .obj o

def dec : Val → JV
  | .undef => .undef
  | .null => .null
  | .bool b => .bool b
  | .num n => .num (.int n)
  | .negz => .num .negz
  | .nan => .num .nan
  | .str x =>
    match x.toList with
    | 'n' :: l => .big ((String.ofList l).toInt?.getD 0)
    | _ :: l => .str (String.ofList l)
    | [] => .str ""
  | .obj o => .obj o

/-- ToBoolean (ECMA-262). -/
def JV.truthy : JV → Bool
  | .undef => false
  | .null => false
  | .bool b => b
  | .num (.int n) => n ≠ 0
  | .num _ => false
  | .big n => n ≠ 0
  | .str s => s ≠ ""
  | .obj _ => true

def JV.nullish : JV → Bool
  | .undef => true
  | .null => true
  | _ => false

/-- A numeric value (ECMA-262): a Number or a BigInt. -/
inductive Numeric where
  | num (x : Num)
  | big (n : Int)
deriving DecidableEq, Repr

def Numeric.jv : Numeric → JV
  | .num x => .num x
  | .big n => .big n

/-- The operations of ECMA-262 that the model takes as given: the binary operator of a compound assignment,
    StringToNumber, ToPrimitive of an object with the hint number, and Number::add. -/
structure Js where
  bin : String → JV → JV → Except Exn JV
  strNum : String → Num
  prim : Nat → Except Exn JV
  add : Num → Num → Num

/-- ToNumeric (ECMA-262) of a value that is no object. -/
def numericPrim (J : Js) : JV → Except Exn Numeric
  | .undef => .ok (.num .nan)
  | .null => .ok (.num (.int 0))
  | .bool b => .ok (.num (.int (if b then 1 else 0)))
  | .num x => .ok (.num x)
  | .big n => .ok (.big n)
  | .str s => .ok (.num (J.strNum s))
  | .obj _ => .error .typeError

/-- ToNumeric (ECMA-262). -/
def toNumeric (J : Js) : JV → Except Exn Numeric
  | .obj o =>
    match J.prim o with
    | .ok p => numericPrim J p
    | .error e => .error e
  | v => numericPrim J v

/-- The new value of an update expression (ECMA-262, UpdateExpression): the numeric value plus or minus 1 in the
    arithmetic of its type. -/
def Numeric.step (J : Js) (inc : Bool) : Numeric → Numeric
  | .num x => .num (J.add x (.int (if inc then 1 else -1)))
  | .big n => .big (n + if inc then 1 else -1)

/-! ## Expressions -/

/-- What an identifier denotes: the store subscription `$n`, a local variable, a state variable
    (`$state.raw`), the store name of `$n`, or a context binding of an each block. -/
inductive Base where
  | sub (n : Nat)
  | loc (x : Nat)
  | sig (k : Nat)
  | name (n : Nat)
  | item (b : Nat)
deriving DecidableEq, Repr

/-- The identifier at the root of a target: a binding of the component, or a bound prop of a child component. -/
inductive Root where
  | base (b : Base)
  | prop (p : Nat)
deriving DecidableEq, Repr

/-- An assignment operator: `=`, a compound operator, or a logical assignment operator. -/
inductive AOp where
  | eq
  | bin (op : String)
  | and
  | or
  | nullish
deriving DecidableEq, Repr

mutual

/-- The code of a component. A target is a root and a list of property names: with an empty list the
    identifier itself, otherwise the member expression `root.k1.k2...` rooted at it. `say` logs a value or the
    exception of its evaluation, `set s e` is `store.set(e)`, `each b e` evaluates the collection of the each
    block `b`, and `comp i e` renders a component instance on the server (store.sub.server). -/
inductive Expr where
  | lit (v : JV)
  | get (r : Root)
  | mem (e : Expr) (k : String)
  | assign (op : AOp) (r : Root) (path : List String) (e : Expr)
  | update (inc pre : Bool) (r : Root) (path : List String)
  | destr (p : Pat) (e : Expr)
  | forHead (keys : Bool) (p : Pat) (e body : Expr)
  | seq (a b : Expr)
  | say (e : Expr)
  | set (s : Nat) (e : Expr)
  | each (b : Nat) (e : Expr)
  | comp (i : Nat) (body : Expr)

/-- An assignment pattern (ECMA-262, DestructuringAssignmentTarget): a target, a target with a default,
    an array pattern or an object pattern. -/
inductive Pat where
  | tgt (r : Root) (path : List String)
  | dflt (p : Pat) (e : Expr)
  | arr (es : Elems)
  | obj (ps : Props)

/-- The elements of an array pattern: an elision, an element, or a rest element. -/
inductive Elems where
  | nil
  | skip (es : Elems)
  | elem (p : Pat) (es : Elems)
  | rest (p : Pat)

/-- The properties of an object pattern, or a rest property. -/
inductive Props where
  | nil
  | prop (k : String) (p : Pat) (ps : Props)
  | rest (p : Pat)

end

/-! ## The world -/

/-- An ordinary object without accessors; with `len`, an array of this length, whose elements are the
    properties "0", "1", ... -/
structure Obj where
  len : Option Nat
  props : List (String × JV)
deriving DecidableEq, Repr, Inhabited

def Obj.get (o : Obj) (k : String) : JV := (o.props.lookup k).getD .undef

/-- The length of an array after a property has been written. -/
def Obj.grown (o : Obj) (k : String) : Option Nat :=
  o.len.map fun l => match k.toNat? with | some i => max l (i + 1) | none => l

def setKey (k : String) (v : JV) : List (String × JV) → List (String × JV)
  | [] => [(k, v)]
  | p :: ps => if p.1 = k then (k, v) :: ps else p :: setKey k v ps

def Obj.put (o : Obj) (k : String) (v : JV) : Obj := ⟨o.grown k, setKey k v o.props⟩

/-- An effect of the component, which runs an expression: whether it has been created, whether it has
    run, and its dependencies. -/
structure Eff where
  on : Bool
  ran : Bool
  deps : List Dep

structure W where
  st : St
  heap : Nat → Obj
  nobj : Nat
  loc : Nat → JV
  coll : Nat → JV
  eff : Nat → Eff

/-- Where the store name of a store subscription gets its value: a constant, a state variable (`$state.raw`, or a
    binding that is legacy state), or an ordinary variable. -/
inductive Ref where
  | const (v : Val)
  | sig (k : Nat)
  | var (x : Nat)
deriving DecidableEq, Repr

/-- A store subscription `$n`: its component instance, its name in the subscription table of the instance, and its
    store name. -/
structure StoreName where
  inst : Nat
  n : Nat
  ref : Ref

/-- A context binding of an iteration of an each block: the block, the index of the iteration as a property name,
    the path of the binding in the context pattern, and the store subscription that the collection expression
    of the block references. -/
structure Item where
  block : Nat
  key : String
  path : List String
  store : Option Nat

/-- An expression that a `bind:` directive binds: an identifier or a member expression. -/
structure Place where
  base : Base
  path : List String
deriving DecidableEq, Repr

/-- A component. `shortSet`: a logical assignment operator that short-circuits calls `set`, which is
    implementation-defined (store.sub.compound). `unwind`: a component that throws during server rendering
    unsubscribes too. `prop p`: the place of the parent that the prop `p` of the child is bound to. -/
structure Env where
  cfg : Cfg
  js : Js
  shortSet : Bool
  unwind : Bool
  sub : Nat → StoreName
  item : Nat → Item
  prop : Nat → Place
  nEff : Nat
  eff : Nat → Expr
  limit : Nat

/-! ## Computations -/

/-- A computation: its completion, the dependencies that its reads record, and the world. -/
def M (α : Type) : Type := W → Except Exn α × List Dep × W

def M.bind {α β : Type} (m : M α) (f : α → M β) : M β := fun w =>
  match m w with
  | (.error e, ds, w) => (.error e, ds, w)
  | (.ok a, ds, w) => let r := f a w; (r.1, ds ++ r.2.1, r.2.2)

instance : Monad M where
  pure a := fun w => (.ok a, [], w)
  bind := M.bind

def throw' {α : Type} (e : Exn) : M α := fun w => (.error e, [], w)

def lift {α : Type} : Except Exn α → M α
  | .ok a => pure a
  | .error e => throw' e

/-- The completion of an operation of the machine. -/
def ofRes : Res → Except Exn Val
  | .ok v => .ok v
  | .err e => .error e

/-- One operation of the machine of store subscriptions. -/
def act (E : Env) (md : Mode) (a : Act) : M Val := fun w =>
  let r := doAct E.cfg (readDer E.cfg E.cfg.nDer) md a w.st
  (ofRes r.1, r.2.1, { w with st := r.2.2 })

/-! ## Objects -/

/-- The property `k` of a value (GetV, ECMA-262). -/
def getKey (v : JV) (k : String) : M JV := fun w =>
  match v with
  | .undef => (.error .typeError, [], w)
  | .null => (.error .typeError, [], w)
  | .obj o => (.ok ((w.heap o).get k), [], w)
  | _ => (.ok .undef, [], w)

/-- An assignment to a property, in strict mode code. -/
def putKey (v : JV) (k : String) (x : JV) : M Unit := fun w =>
  match v with
  | .obj o => (.ok (), [], { w with heap := upd w.heap o ((w.heap o).put k x) })
  | _ => (.error .typeError, [], w)

def getPath (v : JV) : List String → M JV
  | [] => pure v
  | k :: ks => do let x ← getKey v k; getPath x ks

/-- A new object. -/
def alloc (o : Obj) : M JV := fun w => (.ok (.obj w.nobj), [], { w with heap := upd w.heap w.nobj o, nobj := w.nobj + 1 })

/-- The object of an array pattern or of a `for-of` head: only arrays are iterable here. -/
def arrayOf (v : JV) : M Nat := fun w =>
  match v with
  | .obj o => if (w.heap o).len.isSome then (.ok o, [], w) else (.error .typeError, [], w)
  | _ => (.error .typeError, [], w)

def Obj.elem (o : Obj) (i : Nat) : JV := if i < o.len.getD 0 then o.get (toString i) else .undef

/-- The elements of an array from the index `i` on. -/
def Obj.from (o : Obj) (i : Nat) : List JV := (List.range (o.len.getD 0 - i)).map fun j => o.elem (i + j)

def arrayObj (l : List JV) : Obj := ⟨some l.length, l.zipIdx.map fun (v, i) => (toString i, v)⟩

/-- The value of a rest property: the properties that the pattern has not named. -/
def Obj.without (o : Obj) (used : List String) : Obj := ⟨none, o.props.filter fun p => !used.contains p.1⟩

def restObj (v : JV) (used : List String) : M JV := fun w =>
  match v with
  | .obj o => alloc ((w.heap o).without used) w
  | _ => alloc ⟨none, []⟩ w

/-- RequireObjectCoercible (ECMA-262). -/
def coercible (v : JV) : M Unit := if v.nullish then throw' .typeError else pure ()

/-! ## Reads -/

/-- The value of the store name of `$n`. -/
def refVal (E : Env) (md : Mode) (n : Nat) : M Val :=
  match (E.sub n).ref with
  | .const v => pure v
  | .sig k => act E md (.sig k)
  | .var x => fun w => (.ok (enc (w.loc x)), [], w)

/-- An evaluation of the store subscription `$n`: StoreGet (sec-storeget). -/
def readSub (E : Env) (md : Mode) (n : Nat) : M JV := do
  let s ← refVal E md n
  let x ← act E md (.store (E.sub n).inst (E.sub n).n s)
  pure (dec x)

def collVal (b : Nat) : M JV := fun w => (.ok (w.coll b), [], w)

/-- The value of an identifier. A context binding is its place in the collection. -/
def readBase (E : Env) (md : Mode) : Base → M JV
  | .sub n => readSub E md n
  | .loc x => fun w => (.ok (w.loc x), [], w)
  | .sig k => do let x ← act E md (.sig k); pure (dec x)
  | .name n => do let x ← refVal E md n; pure (dec x)
  | .item b => do let c ← collVal (E.item b).block; getPath c ((E.item b).key :: (E.item b).path)

/-- [[Get]] of the accessors of a binding (sec-bindingaccessors). -/
def readPlace (E : Env) (md : Mode) (p : Place) : M JV := do
  let v ← readBase E md p.base
  getPath v p.path

def readRoot (E : Env) (md : Mode) : Root → M JV
  | .base b => readBase E md b
  | .prop p => readPlace E md (E.prop p)

/-! ## Assignments -/

/-- How an assignment gets the new value: the right-hand side of `=`, or a function of the old value, which gives
    the new value, the value of the expression, and whether the target is assigned. -/
inductive How where
  | eq (rhs : M JV)
  | upd (f : JV → M (JV × JV × Bool))

/-- The new value, the value of the expression, and whether the target is assigned; `old` reads the target. -/
def compute (old : M JV) : How → M (JV × JV × Bool)
  | .eq rhs => do let v ← rhs; pure (v, v, true)
  | .upd f => do let o ← old; f o

/-- An assignment to the property `k` of `v`. -/
def assignKey (h : How) (v : JV) (k : String) : M JV := do
  let x ← compute (getKey v k) h
  if x.2.2 then do putKey v k x.1; pure x.2.1 else pure x.2.1

/-- An assignment to the member expression `v.k.ks...`. -/
def assignMem (h : How) (v : JV) (k : String) : List String → M JV
  | [] => assignKey h v k
  | k' :: ks => do let x ← getKey v k; assignMem h x k' ks

/-- `store.set(v)`, for the value `s` of a store name. -/
def setStore (E : Env) (md : Mode) (s : Val) (v : JV) : M Unit :=
  match s.object with
  | some o => do let _ ← act E md (.set o (enc v)); pure ()
  | none => throw' .typeError

/-- An assignment to `$n` or to a member expression rooted at it (sec-store-subscription-assignment). With a
    member expression, the current value of the store is read without a dependency, and `set` is called with the
    current value after the assignment (store.sub.mutate). -/
def assignSub (E : Env) (md : Mode) (h : How) (n : Nat) : List String → M JV
  | [] => do
    let s ← refVal E md n
    let x ← compute (readSub E md n) h
    if x.2.2 || E.shortSet then do setStore E md s x.1; pure x.2.1 else pure x.2.1
  | k :: ks => do
    let s ← refVal E md n
    let root ← readSub E md.untrack n
    let v ← assignMem h root k ks
    let cur ← readSub E md.untrack n
    setStore E md s cur
    pure v

/-- The call of `set` after a write to a context binding of an each block whose collection reads `$n`
    (store.sub.each-item-mutation); none if the store name holds `undefined` or `null`. -/
def invalidate (E : Env) (md : Mode) : Option Nat → M Unit
  | none => pure ()
  | some n => do
    let s ← refVal E md.untrack n
    if s.nullish then pure () else do
      let cur ← readSub E md.untrack n
      setStore E md s cur

/-- An assignment to a context binding, or to a member expression rooted at one: the element of the collection
    is written (sec-legacyeachitemassign), then the store is set. -/
def assignItem (E : Env) (md : Mode) (h : How) (b : Nat) (path : List String) : M JV := do
  let c ← collVal (E.item b).block
  let v ← assignMem h c (E.item b).key ((E.item b).path ++ path)
  invalidate E md (E.item b).store
  pure v

/-- The write of a variable. An assignment of a store name can end its subscription at once
    (store.sub.store-change). -/
def writeVar (E : Env) (md : Mode) (b : Base) (v : JV) : M Unit :=
  match b with
  | .loc x => fun w => (.ok (), [], { w with loc := upd w.loc x v })
  | .sig k => do let _ ← act E md (.put k (enc v)); pure ()
  | .name n =>
    match (E.sub n).ref with
    | .const _ => throw' .typeError
    | .sig k => do let _ ← act E md (.assign (E.sub n).inst (E.sub n).n k (enc v)); pure ()
    | .var x => fun w => (.ok (), [], { w with loc := upd w.loc x v })
  | _ => throw' .typeError

/-- An assignment to an ordinary variable or to a member expression rooted at one. -/
def assignVar (E : Env) (md : Mode) (h : How) (b : Base) : List String → M JV
  | [] => do
    let x ← compute (readBase E md b) h
    if x.2.2 then do writeVar E md b x.1; pure x.2.1 else pure x.2.1
  | k :: ks => do let root ← readBase E md b; assignMem h root k ks

def assignBase (E : Env) (md : Mode) (h : How) (b : Base) (path : List String) : M JV :=
  match b with
  | .sub n => assignSub E md h n path
  | .item i => assignItem E md h i path
  | b => assignVar E md h b path

/-- [[Set]] of the accessors of a binding (sec-bindingaccessors): the assignment of `v` to the place. A `bind:`
    directive on an element calls it with the value of the element, and an assignment to a bound prop with the
    value assigned. -/
def bindSet (E : Env) (md : Mode) (p : Place) (v : JV) : M JV := assignBase E md (.eq (pure v)) p.base p.path

/-- An assignment to a bound prop of a child component assigns the place of the parent; one to a member expression
    rooted at the prop writes the object, and calls `set` with the current value of the prop if the prop
    is bound to a store subscription (store.sub.bind-component-mutation, props.mutate.plain). -/
def assignProp (E : Env) (md : Mode) (h : How) (p : Nat) : List String → M JV
  | [] => do
    let x ← compute (readPlace E md (E.prop p)) h
    if x.2.2 then do let _ ← bindSet E md (E.prop p) x.1; pure x.2.1 else pure x.2.1
  | k :: ks => do
    let root ← readPlace E md (E.prop p)
    let v ← assignMem h root k ks
    match E.prop p with
    | ⟨.sub _, []⟩ => do
      let cur ← readPlace E md (E.prop p)
      let _ ← bindSet E md (E.prop p) cur
      pure v
    | _ => pure v

def assignTo (E : Env) (md : Mode) (h : How) (r : Root) (path : List String) : M JV :=
  match r with
  | .base b => assignBase E md h b path
  | .prop p => assignProp E md h p path

/-- The operator of an assignment, with the right-hand side `rhs` (ECMA-262, AssignmentExpression). -/
def AOp.how (J : Js) (op : AOp) (rhs : M JV) : How :=
  match op with
  | .eq => .eq rhs
  | .bin op => .upd fun o => do let r ← rhs; let x ← lift (J.bin op o r); pure (x, x, true)
  | .and => .upd fun o => if o.truthy then do let r ← rhs; pure (r, r, true) else pure (o, o, false)
  | .or => .upd fun o => if o.truthy then pure (o, o, false) else do let r ← rhs; pure (r, r, true)
  | .nullish => .upd fun o => if o.nullish then do let r ← rhs; pure (r, r, true) else pure (o, o, false)

/-- `++` and `--` (ECMA-262, UpdateExpression). -/
def updHow (J : Js) (inc pre : Bool) : How := .upd fun o => do
  let old ← lift (toNumeric J o)
  pure ((old.step J inc).jv, if pre then (old.step J inc).jv else old.jv, true)

/-! ## Evaluation -/

/-- The iterations of a `for-of` or `for-in` statement. -/
def loop (f : JV → M Unit) : List JV → M Unit
  | [] => pure ()
  | v :: vs => do f v; loop f vs

/-- The values of the iterations: the elements of an array, or the names of the properties. -/
def iterates (keys : Bool) (v : JV) : M (List JV) := fun w =>
  match v with
  | .obj o =>
    if keys then (.ok ((w.heap o).props.map fun p => .str p.1), [], w)
    else if (w.heap o).len.isSome then (.ok ((w.heap o).from 0), [], w) else (.error .typeError, [], w)
  | _ => if keys then (.ok [], [], w) else (.error .typeError, [], w)

def Num.text : Num → String
  | .int n => toString n
  | .negz => "-0"
  | .nan => "NaN"

/-- The text that `say` logs. -/
def text (heap : Nat → Obj) : Nat → JV → String
  | _, .undef => "undefined"
  | _, .null => "null"
  | _, .bool b => toString b
  | _, .num x => x.text
  | _, .big n => toString n ++ "n"
  | _, .str s => s
  | 0, .obj _ => "..."
  | d + 1, .obj o =>
    let vs := (heap o).props.map fun p => (if (heap o).len.isSome then "" else p.1 ++ ":") ++ text heap d p.2
    if (heap o).len.isSome then "[" ++ ",".intercalate vs ++ "]" else "{" ++ ",".intercalate vs ++ "}"

def exnText (heap : Nat → Obj) : Exn → String
  | .user v => text heap 5 (dec v)
  | .typeError => "TypeError"
  | .code c => c
  | .cyclic => "cyclic"

/-- The rendering of a component instance: at its end every subscription of its table is unsubscribed. -/
def rendered (E : Env) (i : Nat) (m : M JV) : M JV := fun w =>
  let r := m w
  match r.1 with
  | .ok _ => (r.1, r.2.1, { r.2.2 with st := close E.cfg i r.2.2.st })
  | .error _ => (r.1, r.2.1, if E.unwind then { r.2.2 with st := close E.cfg i r.2.2.st } else r.2.2)

/-- A log entry for the value or the exception of `m`. -/
def logged (E : Env) (md : Mode) (m : M JV) : M JV := fun w =>
  let r := m w
  let t := match r.1 with | .ok v => text r.2.2.heap 5 v | .error e => exnText r.2.2.heap e
  let q := act E md (.say (enc (.str t))) r.2.2
  (.ok .undef, r.2.1 ++ q.2.1, q.2.2)

mutual

/-- The evaluation of an expression. `md` says whether reads are recorded (Pkg03Scoping05). -/
def eval (E : Env) (md : Mode) : Expr → M JV
  | .lit v => pure v
  | .get r => readRoot E md r
  | .mem e k => do let v ← eval E md e; getKey v k
  | .assign op r path e => assignTo E md (op.how E.js (eval E md e)) r path
  | .update inc pre r path => assignTo E md (updHow E.js inc pre) r path
  | .destr p e => do let v ← eval E md e; assignPat E md p v; pure v
  | .forHead keys p e body => do
    let v ← eval E md e
    let l ← iterates keys v
    loop (fun x => do assignPat E md p x; let _ ← eval E md body; pure ()) l
    pure .undef
  | .seq a b => do let _ ← eval E md a; eval E md b
  | .say e => logged E md (eval E md e)
  | .set s e => do let v ← eval E md e; setStore E md (.obj s) v; pure .undef
  | .each b e => do let v ← eval E md e; fun w => (.ok .undef, [], { w with coll := upd w.coll b v })
  | .comp i body => rendered E i (eval E md body)

/-- DestructuringAssignmentEvaluation and KeyedDestructuringAssignmentEvaluation (ECMA-262). A value is
    assigned to a target as by `target = value`. -/
def assignPat (E : Env) (md : Mode) : Pat → JV → M Unit
  | .tgt r path, v => do let _ ← assignTo E md (.eq (pure v)) r path; pure ()
  | .dflt p e, v => if v = .undef then do let d ← eval E md e; assignPat E md p d else assignPat E md p v
  | .arr es, v => do let o ← arrayOf v; assignElems E md es o 0
  | .obj ps, v => do coercible v; assignProps E md ps v []

/-- The elements of an array pattern from the index `i` on, for the array `o`. -/
def assignElems (E : Env) (md : Mode) : Elems → Nat → Nat → M Unit
  | .nil, _, _ => pure ()
  | .skip es, o, i => assignElems E md es o (i + 1)
  | .elem p es, o, i => do
    let v ← (fun w => (.ok ((w.heap o).elem i), [], w) : M JV)
    assignPat E md p v
    assignElems E md es o (i + 1)
  | .rest p, o, i => do
    let v ← (fun w => alloc (arrayObj ((w.heap o).from i)) w : M JV)
    assignPat E md p v

/-- The properties of an object pattern for the value `v`, after those with the names `used`. -/
def assignProps (E : Env) (md : Mode) : Props → JV → List String → M Unit
  | .nil, _, _ => pure ()
  | .prop k p ps, v, used => do
    let x ← getKey v k
    assignPat E md p x
    assignProps E md ps v (k :: used)
  | .rest p, v, used => do let x ← restObj v used; assignPat E md p x

end

/-! ## Effects and programs -/

/-- Whether a dependency has a new version (IsDirty, sec-isdirty). -/
def fresh (E : Env) (ds : List Dep) (st : St) : Bool × St :=
  depsOk (fun j st => (readDer E.cfg E.cfg.nDer .handler j st).2.2) ds st

def noteExn {α : Type} (heap : Nat → Obj) (r : Except Exn α) (st : St) : St :=
  match r with
  | .ok _ => st
  | .error e => note (.threw (.user (enc (.str (exnText heap e))))) st

/-- Runs the effect `j`. -/
def runEffect (E : Env) (j : Nat) (w : W) : W :=
  let r := eval E .effect (E.eff j) { w with st := note (.runE j) w.st }
  { r.2.2 with st := noteExn r.2.2.heap r.1 r.2.2.st, eff := upd r.2.2.eff j ⟨true, true, r.2.1⟩ }

/-- The visit of an effect by a flush: it runs if it is new or a dependency has changed. -/
def visit (E : Env) (w : W) (j : Nat) : W :=
  if (w.eff j).on then
    if (w.eff j).ran then
      let c := fresh E (w.eff j).deps w.st
      if c.1 then { w with st := c.2 } else runEffect E j { w with st := c.2 }
    else runEffect E j w
  else w

def batch (E : Env) (w : W) : W := (List.range E.nEff).foldl (visit E) w

/-- The batches of a flush, until one runs no effect, at most `k`. -/
def rounds (E : Env) : Nat → W → W
  | 0, w => w
  | k + 1, w =>
    let w' := batch E w
    if Pkg03Scoping05.runs w'.st = Pkg03Scoping05.runs w.st then w' else rounds E k w'

/-- Flush (sec-flush). -/
def flush (E : Env) (w : W) : W := rounds E E.limit w

/-- An operation of a program: code outside reactions (an event handler, a script, or a component rendered on
    the server), the event listener of a `bind:` directive for the place `p`, the creation of an
    effect, a flush, and the destruction of a component instance. -/
inductive Op where
  | code (e : Expr)
  | input (p : Place) (v : JV)
  | mount (j : Nat)
  | flush
  | close (i : Nat)

def outside {α : Type} (m : M α) (w : W) : W :=
  let r := m w
  { r.2.2 with st := noteExn r.2.2.heap r.1 r.2.2.st }

def doOp (E : Env) (w : W) : Op → W
  | .code e => outside (eval E .handler e) w
  | .input p v => outside (bindSet E .handler p v) w
  | .mount j => { w with eff := upd w.eff j ⟨true, false, []⟩ }
  | .flush => flush E w
  | .close i => { w with st := close E.cfg i w.st }

def runProg (E : Env) (ops : List Op) (w : W) : W := ops.foldl (doOp E) w

/-- The start of a program with the initial values of the signals, the stores, the objects and the variables. -/
def start (sig cur : Nat → Val) (heap : Nat → Obj) (nobj : Nat) (loc : Nat → JV) : W where
  st := Pkg03Scoping05.init sig cur
  heap := heap
  nobj := nobj
  loc := loc
  coll _ := .undef
  eff _ := ⟨false, false, []⟩

/-! ## The collections of each blocks -/

def Root.subs : Root → List Nat
  | .base (.sub n) => [n]
  | _ => []

mutual

/-- The store subscriptions that an expression references. -/
def Expr.subs : Expr → List Nat
  | .lit _ => []
  | .get r => r.subs
  | .mem e _ => e.subs
  | .assign _ r _ e => r.subs ++ e.subs
  | .update _ _ r _ => r.subs
  | .destr p e => p.subs ++ e.subs
  | .forHead _ p e body => p.subs ++ (e.subs ++ body.subs)
  | .seq a b => a.subs ++ b.subs
  | .say e => e.subs
  | .set _ e => e.subs
  | .each _ e => e.subs
  | .comp _ e => e.subs

def Pat.subs : Pat → List Nat
  | .tgt r _ => r.subs
  | .dflt p e => p.subs ++ e.subs
  | .arr es => es.subs
  | .obj ps => ps.subs

def Elems.subs : Elems → List Nat
  | .nil => []
  | .skip es => es.subs
  | .elem p es => p.subs ++ es.subs
  | .rest p => p.subs

def Props.subs : Props → List Nat
  | .nil => []
  | .prop _ p ps => p.subs ++ ps.subs
  | .rest p => p.subs

end

/-- The collection expression of the each block `b` in the code of an effect. -/
def Expr.collection (b : Nat) : Expr → Option Expr
  | .each b' e => if b' = b then some e else none
  | .seq a c => (a.collection b).orElse fun _ => c.collection b
  | _ => none

/-- The store subscription that a write to a context binding of the each block `b` sets: the one that the collection
    expression references (store.sub.each-item-mutation). With more than one the choice is implementation-defined. -/
def collStore (code : List Expr) (b : Nat) : Option Nat := (code.findSome? (·.collection b)).bind (·.subs.head?)

/-- The environment of a component with the code `code`: the store of each context binding is that of its each block. -/
def Env.items (E : Env) (code : List Expr) : Env :=
  { E with item := fun i => { E.item i with store := collStore code (E.item i).block } }

/-! ## Legacy state -/

mutual

/-- Whether the store name of `$n` is assigned in the code: it is in AssignedNames (sec-assignednames) of the target
    of an assignment. -/
def Expr.assigns (n : Nat) : Expr → Bool
  | .lit _ => false
  | .get _ => false
  | .mem e _ => e.assigns n
  | .assign _ r path e => (r = .base (.name n) && path.isEmpty) || e.assigns n
  | .update _ _ r path => r = .base (.name n) && path.isEmpty
  | .destr p e => p.assigns n || e.assigns n
  | .forHead _ p e body => p.assigns n || e.assigns n || body.assigns n
  | .seq a b => a.assigns n || b.assigns n
  | .say e => e.assigns n
  | .set _ e => e.assigns n
  | .each _ e => e.assigns n
  | .comp _ e => e.assigns n

def Pat.assigns (n : Nat) : Pat → Bool
  | .tgt r path => r = .base (.name n) && path.isEmpty
  | .dflt p e => p.assigns n || e.assigns n
  | .arr es => es.assigns n
  | .obj ps => ps.assigns n

def Elems.assigns (n : Nat) : Elems → Bool
  | .nil => false
  | .skip es => es.assigns n
  | .elem p es => p.assigns n || es.assigns n
  | .rest p => p.assigns n

def Props.assigns (n : Nat) : Props → Bool
  | .nil => false
  | .prop _ p ps => p.assigns n || ps.assigns n
  | .rest p => p.assigns n

end

/-- How a store name is declared. -/
inductive Kind where
  | let_
  | const_
  | var_
deriving DecidableEq, Repr

/-- The declaration of a store name at the top level: its kind, whether it is in the module script, whether it is a
    prop, and whether the template or a reactive statement references the name itself (not only `$name`). -/
structure Decl where
  kind : Kind
  modul : Bool
  prop : Bool
  used : Bool

/-- A component whose store subscriptions are `$0`, `$1`, ...: its mode, the declarations of their store names, and
    all its code (scripts, template expressions and event handlers). -/
structure Comp where
  legacy : Bool
  decl : Nat → Decl
  code : List Expr

def Comp.assigned (c : Comp) (n : Nat) : Bool := c.code.any (·.assigns n)

/-- The store case of legacy state (store.sub.legacy-reassigned-let). -/
def Comp.storeLet (c : Comp) (n : Nat) : Bool :=
  (c.decl n).kind = .let_ && !(c.decl n).prop && c.assigned n

/-- Whether the store name of `$n` is legacy state: step 3 of IsLegacyState (sec-islegacystate), which holds for
    instance bindings only, or the store case. In runes mode nothing is. -/
def Comp.isLegacyState (c : Comp) (n : Nat) : Bool :=
  c.legacy && !(c.decl n).prop && ((!(c.decl n).modul && c.assigned n && (c.decl n).used) || c.storeLet n)

/-- Legacy state is held in a source (sec-legacy-state-runtime); any other variable is an ordinary one. The store name
    of `$n` is the state variable `n` or the local variable `n`. -/
def Comp.ref (c : Comp) (n : Nat) : Ref := if c.isLegacyState n then .sig n else .var n

/-- The component of an environment. -/
def Comp.env (c : Comp) (E : Env) : Env := { E with sub := fun n => { E.sub n with ref := c.ref n } }

end Pkg03Scoping06
end SvelteStdlib
