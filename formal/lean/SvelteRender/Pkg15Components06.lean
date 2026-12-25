/-
  Annex D.6 (SvelteRender), package 15-components-06: the context functions, their keys,
  `createContext`, and the isolation of mounted trees (sec-context, sec-mount).

  The machine runs a program (`Node`): statements that call the context functions, component
  instances, and `mount` calls, nested in any way. Its state has a heap of objects, so that a key is
  an ECMAScript value (`Val`) and the key of `createContext` is a newly allocated object; the
  component context records with their [[Parent]] and [[Contexts]] (sec-component-context-record);
  and the list `sets` of the entries that `setContext` has added, in time order, which the
  operations never read and by which the theorems say what "the nearest component that set the key"
  is.

  * Values and SameValueZero: `Val`, `svz` (context.key).
  * The context functions on the records: `Ctx.getMap` (sec-getcontextmap), `Ctx.set`, `Ctx.get`,
    `Ctx.has` (context.set.returns, context.all).
  * `createContext` and calls of its functions: `evalOp`, `callFn` (context.create,
    context.create.set, context.create.get, context.create.has, context.create.missing).
  * Instances and mounts: `step`, `flatL`, `run` (context.mount-isolation).
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.ComponentsMaps
import SvelteRender.Pkg09ControlFlow05Values

namespace SvelteRender.Pkg15Components06

open SvelteRender.Comp (CMap cset cget ckeys applySets)
open SvelteRender.Pkg09ControlFlow05 (JNum)

/-! ## Values -/

/-- An ECMAScript language value (context.key): a String is its sequence of UTF-16 code units, a
    Symbol has an identity, and `obj a` is the object at address `a` of the heap (an ordinary object,
    an Array or a function). -/
inductive Val where
  | undef
  | null
  | bool (b : Bool)
  | num (x : JNum)
  | big (n : Int)
  | str (u : List UInt16)
  | sym (id : Nat)
  | obj (a : Nat)
deriving DecidableEq, Inhabited

/-- Number::sameValueZero (ECMA-262 6.1.6.1.15): NaN is NaN, +0 and -0 are the same, and every other
    Number is itself (context.key). -/
def numSvz : JNum → JNum → Bool
  | .nan, .nan => true
  | .negZero, .negZero => true
  | .negZero, .fin q => q == 0
  | .fin q, .negZero => q == 0
  | .fin p, .fin q => p == q
  | .inf a, .inf b => a == b
  | _, _ => false

/-- SameValueZero (ECMA-262 7.2.11): different types are different; Strings by their code units,
    Symbols and objects by identity (context.key). -/
def svz : Val → Val → Bool
  | .undef, .undef => true
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .num x, .num y => numSvz x y
  | .big m, .big n => m == n
  | .str u, .str w => u == w
  | .sym a, .sym b => a == b
  | .obj a, .obj b => a == b
  | _, _ => false

/-- CanonicalizeKeyedCollectionKey (ECMA-262 24.5.1): `Map.prototype.set` stores -0 as +0
    (sec-setcontext step 3). -/
def canon : Val → Val
  | .num .negZero => .num (.fin 0)
  | v => v

/-- Which of the three functions of `createContext` a function is (sec-createcontext steps 2-4). -/
inductive FnKind where
  | get
  | set
  | has
deriving DecidableEq, Repr

/-- An object of the heap: an ordinary object without properties, an Array, or a function that
    `createContext` made, with the address of its key (sec-createcontext steps 2-4). -/
inductive Cell where
  | plain
  | arr (xs : List Val)
  | fn (f : FnKind) (key : Nat)
deriving DecidableEq

/-! ## Component contexts -/

/-- A component context record (sec-component-context-record): [[Parent]], [[Contexts]] (`none` when
    unset) and, for the root context of a `mount` with the `context` option, the entries of that
    option in order (`given`, sec-mount step 2.b). -/
structure Rec where
  given : Option (List (Val × Val))
  parent : Option Nat
  map : Option (CMap Val Val)

/-- The part of the state that the context functions use: the records by number,
    CurrentComponentContext (`cur`, sec-currentcomponentcontext), the contexts that InstantiateComponent
    and `mount` restore (`stack`), and the entries set by `setContext`, in time order, each with the
    context that was current (`sets`; no operation reads it). -/
structure Ctx where
  recs : List Rec
  cur : Option Nat
  stack : List (Option Nat)
  sets : List (Nat × Val × Val)

/-- `new Map(entries)` and `map.set(key, value)` in order (sec-mount step 2.b, sec-setcontext step 3). -/
def mapSets (es : List (Val × Val)) (m : CMap Val Val) : CMap Val Val :=
  applySets (es.map fun e => (canon e.1, e.2)) m

/-- The map that step 3 of GetContextMap copies: that of the nearest record from `o` along [[Parent]]
    whose [[Contexts]] is set, or an empty one (sec-getcontextmap). The first argument bounds the
    walk; the number of records suffices, since a parent is older than its child. -/
def nearF (recs : List Rec) : Nat → Option Nat → CMap Val Val
  | 0, _ => []
  | _ + 1, none => []
  | n + 1, some c => match recs[c]? with
    | none => []
    | some r => match r.map with
      | some m => m
      | none => nearF recs n r.parent

/-- [[Contexts]] of record `c` is set to `m` (sec-getcontextmap step 3.c, sec-setcontext step 3). -/
def setMap (recs : List Rec) (c : Nat) (m : CMap Val Val) : List Rec :=
  recs.modify c fun r => { r with map := some m }

/-- GetContextMap (sec-getcontextmap): the number of the current context, its map, and the state, in
    which the map has been created on first use; `none` for the error `lifecycle_outside_component`. -/
def Ctx.getMap (x : Ctx) : Option (Nat × CMap Val Val × Ctx) :=
  match x.cur with
  | none => none
  | some c => match x.recs[c]? with
    | none => none
    | some r => match r.map with
      | some m => some (c, m, x)
      | none =>
        let m := nearF x.recs x.recs.length r.parent
        some (c, m, { x with recs := setMap x.recs c m })

/-- What a call gives: a value, the entries of the Map that `getAllContexts` returns (context.all), or
    a thrown error: the code of a runtime error, or `TypeError`. -/
inductive Out where
  | val (v : Val)
  | map (es : List (Val × Val))
  | err (code : String)
deriving DecidableEq

/-- The error of a context function without a current component context (sec-getcontextmap step 2). -/
def outside : Out := .err "lifecycle_outside_component"

/-- `setContext(k, v)` (sec-setcontext; async mode is not enabled). -/
def Ctx.set (x : Ctx) (k v : Val) : Ctx × Out :=
  match x.getMap with
  | none => (x, outside)
  | some (c, m, y) =>
    ({ y with recs := setMap y.recs c (cset (canon k) v m), sets := y.sets ++ [(c, k, v)] }, .val v)

/-- `getContext(k)` (sec-getcontext). -/
def Ctx.get (x : Ctx) (k : Val) : Ctx × Out :=
  match x.getMap with
  | none => (x, outside)
  | some (_, m, y) => (y, .val ((cget (canon k) m).getD .undef))

/-- `hasContext(k)` (sec-hascontext). -/
def Ctx.has (x : Ctx) (k : Val) : Ctx × Out :=
  match x.getMap with
  | none => (x, outside)
  | some (_, m, y) => (y, .val (.bool (cget (canon k) m).isSome))

/-- `getAllContexts()`, with the entries of its result in order (sec-getallcontexts). -/
def Ctx.all (x : Ctx) : Ctx × Out :=
  match x.getMap with
  | none => (x, outside)
  | some (_, m, y) => (y, .map m)

/-- The state in which an effect of the instance with the context `d` runs: this context is current again
    (context.in-reaction, sec-currentcomponentcontext). -/
def Ctx.inEffect (x : Ctx) (d : Nat) : Ctx := { x with cur := some d }

/-- What `getAllContexts()` gives in an effect of each context, in the order of their creation, when the
    effects run in the state `x` (context.in-reaction, context.mount-isolation). -/
def Ctx.later (x : Ctx) : List Out := (List.range x.recs.length).map fun d => (x.inEffect d).all.2

/-! ## Statements -/

/-- A literal of the program: a primitive value. -/
inductive Lit where
  | undef
  | null
  | bool (b : Bool)
  | num (x : JNum)
  | big (n : Int)
  | str (u : List UInt16)
  | sym (id : Nat)
deriving DecidableEq

/-- The value of a literal; an object is none (context.create: user code does not obtain an object by
    a literal). -/
def Lit.val : Lit → Val
  | .undef => .undef
  | .null => .null
  | .bool b => .bool b
  | .num x => .num x
  | .big n => .big n
  | .str u => .str u
  | .sym i => .sym i

/-- An operand: a literal, or a variable of the module that all components of the program share. -/
inductive Arg where
  | lit (l : Lit)
  | var (i : Nat)

/-- The right side of a statement `x = ...` of a script (sec-context-functions, sec-createcontext):
    `a`, `{}`, `createContext()`, `a[i]`, `f(...args)`, `setContext(k, v)`, `getContext(k)`,
    `hasContext(k)`, `getAllContexts()`, and the key or the value of the entry number `i` of
    `getAllContexts()`. -/
inductive Op where
  | copy (a : Arg)
  | object
  | create
  | elem (a : Arg) (i : Nat)
  | call (f : Arg) (args : List Arg)
  | set (k v : Arg)
  | get (k : Arg)
  | has (k : Arg)
  | all
  | keyAt (i : Nat)
  | valAt (i : Nat)

/-- The state of the program: the heap, the variables, the component contexts, and the result of every
    statement in order (`log`). -/
structure St where
  heap : List Cell
  vars : Nat → Val
  ctx : Ctx
  log : List Out

/-- The value of an operand. -/
def St.arg (s : St) : Arg → Val
  | .lit l => l.val
  | .var i => s.vars i

/-- A call of a function that `createContext` made with the key at address `key`
    (sec-createcontext steps 2.a-2.b, 3.a and 4.a). -/
def callFn (x : Ctx) (key : Nat) (args : List Val) : FnKind → Ctx × Out
  | .get => match x.has (.obj key) with
    | (y, .val (.bool false)) => (y, .err "missing_context")
    | (y, .val _) => y.get (.obj key)
    | (y, e) => (y, e)
  | .set => x.set (.obj key) (args.headD .undef)
  | .has => x.has (.obj key)

/-- `v[i]` for an array index `i` (ECMA-262 GetValue): an element of an Array, a code unit of a
    String, a TypeError for undefined and null, and undefined for the other values of the model. -/
def elemOf (heap : List Cell) (v : Val) (i : Nat) : Out :=
  match v with
  | .undef | .null => .err "TypeError"
  | .str u => .val (match u[i]? with | some c => .str [c] | none => .undef)
  | .obj a => .val (match heap[a]? with | some (.arr xs) => xs.getD i .undef | _ => .undef)
  | _ => .val .undef

/-- The objects that `createContext()` allocates when the heap has `a` objects (sec-createcontext): the
    key at `a`, the functions `get`, `set` and `has`, and the Array of the three. -/
def created (a : Nat) : List Cell :=
  [.plain, .fn .get a, .fn .set a, .fn .has a, .arr [.obj (a + 1), .obj (a + 2), .obj (a + 3)]]

/-- The right side of a statement: the new state and the result. -/
def evalOp (s : St) : Op → St × Out
  | .copy a => (s, .val (s.arg a))
  | .object => ({ s with heap := s.heap ++ [.plain] }, .val (.obj s.heap.length))
  | .create => ({ s with heap := s.heap ++ created s.heap.length }, .val (.obj (s.heap.length + 4)))
  | .elem a i => (s, elemOf s.heap (s.arg a) i)
  | .call f args => match s.arg f with
    | .obj a => match s.heap[a]? with
      | some (.fn g key) =>
        let r := callFn s.ctx key (args.map s.arg) g
        ({ s with ctx := r.1 }, r.2)
      | _ => (s, .err "TypeError")
    | _ => (s, .err "TypeError")
  | .set k v => let r := s.ctx.set (s.arg k) (s.arg v); ({ s with ctx := r.1 }, r.2)
  | .get k => let r := s.ctx.get (s.arg k); ({ s with ctx := r.1 }, r.2)
  | .has k => let r := s.ctx.has (s.arg k); ({ s with ctx := r.1 }, r.2)
  | .all => let r := s.ctx.all; ({ s with ctx := r.1 }, r.2)
  | .keyAt i => match s.ctx.all with
    | (y, .map m) => ({ s with ctx := y }, .val (match m[i]? with | some e => e.1 | none => .undef))
    | (y, e) => ({ s with ctx := y }, e)
  | .valAt i => match s.ctx.all with
    | (y, .map m) => ({ s with ctx := y }, .val (match m[i]? with | some e => e.2 | none => .undef))
    | (y, e) => ({ s with ctx := y }, e)

/-! ## Programs -/

/-- One step of the execution of a program:
    * `op d o`: the statement `x_d = o`, in a `try` statement whose `catch` clause logs the error;
    * `enter`: InstantiateComponent steps 1-3 (sec-instantiatecomponent), a new context whose [[Parent]]
      is the current one becomes current;
    * `mount opt`: `mount` step 2.b (sec-mount), a root context with the `context` option;
    * `leave`: InstantiateComponent step 6 or `mount` step 2.e, the previous context is current again. -/
inductive Cmd where
  | op (d : Nat) (o : Op)
  | enter
  | mount (opt : Option (List (Arg × Arg)))
  | leave

/-- A new component context with [[Parent]] the current one becomes current (sec-instantiatecomponent
    steps 1-3, sec-mount step 2.b). -/
def Ctx.push (x : Ctx) (g : Option (List (Val × Val))) : Ctx :=
  { x with
    recs := x.recs ++ [⟨g, x.cur, g.map fun es => mapSets es []⟩]
    cur := some x.recs.length
    stack := x.cur :: x.stack }

/-- The previous component context is current again (sec-instantiatecomponent step 6, sec-mount
    step 2.e). -/
def Ctx.pop (x : Ctx) : Ctx :=
  match x.stack with
  | [] => x
  | c :: cs => { x with cur := c, stack := cs }

/-- The assignment of the result of a statement: a value goes to the variable, and an error or the Map
    of `getAllContexts` (whose identity is implementation-defined) leaves it as it was. -/
def assign (vars : Nat → Val) (d : Nat) : Out → Nat → Val
  | .val v => fun i => if i = d then v else vars i
  | _ => vars

/-- One step (sec-instantiatecomponent, sec-mount). -/
def step (s : St) : Cmd → St
  | .op d o => let r := evalOp s o; { r.1 with vars := assign r.1.vars d r.2, log := r.1.log ++ [r.2] }
  | .enter => { s with ctx := s.ctx.push none }
  | .mount opt => { s with ctx := s.ctx.push (opt.map (·.map fun e => (s.arg e.1, s.arg e.2))) }
  | .leave => { s with ctx := s.ctx.pop }

/-- The state before the program: no object, no component context, every variable undefined. -/
def St.init : St := ⟨[], fun _ => .undef, ⟨[], none, [], []⟩, []⟩

/-- The state after the steps `cs`; a prefix of the steps of a program gives a point of its
    execution. -/
def run (cs : List Cmd) : St := cs.foldl step .init

/-- A program: statements, component instances (`comp`: the statements of the script and the
    instances of the template, in order), and `mount` calls (`mount opt body`: what runs in the root
    context, the code of a function that wraps the component and then the component,
    component.function.wrapper). -/
inductive Node where
  | op (d : Nat) (o : Op)
  | comp (body : List Node)
  | mount (opt : Option (List (Arg × Arg))) (body : List Node)

mutual
/-- The steps of a node (sec-instantiatecomponent, sec-mount). -/
def flat : Node → List Cmd
  | .op d o => [.op d o]
  | .comp body => .enter :: (flatL body ++ [.leave])
  | .mount opt body => .mount opt :: (flatL body ++ [.leave])
/-- The steps of nodes in order. -/
def flatL : List Node → List Cmd
  | [] => []
  | n :: ns => flat n ++ flatL ns
end

/-! ## What the theorems speak about -/

/-- The records from `o` along [[Parent]], nearest first: the current instance, then its ancestors, up
    to a root context with the `context` option, whose entries are the only inherited ones
    (sec-getcontextmap, context.mount-option). -/
def chainF (recs : List Rec) : Nat → Option Nat → List Nat
  | 0, _ => []
  | _ + 1, none => []
  | n + 1, some c => match recs[c]? with
    | none => []
    | some r => c :: (match r.given with
      | some _ => []
      | none => chainF recs n r.parent)

/-- The component context `c` and its ancestors, nearest first (context.get.nearest). -/
def chain (recs : List Rec) (c : Nat) : List Nat := chainF recs (c + 1) (some c)

/-- The entries of the `context` option of the root context `a`, none for another context
    (sec-mount step 2.b, context.mount-option). -/
def givenOf (recs : List Rec) (a : Nat) : List (Val × Val) :=
  match recs[a]? with
  | some r => r.given.getD []
  | none => []

/-- The entries that `setContext` added while one of the contexts `cs` was current, in time order
    (context.set). -/
def setBy (sets : List (Nat × Val × Val)) (cs : List Nat) : List (Val × Val) :=
  sets.filterMap fun e => if e.1 ∈ cs then some e.2 else none

/-- The entries that the context `a` has set, in time order; for a root context, first those of the
    `context` option (context.set, context.mount-option). -/
def Ctx.setsOf (x : Ctx) (a : Nat) : List (Val × Val) :=
  givenOf x.recs a ++ setBy x.sets [a]

/-- The entries visible to the context `c`: those of its outermost ancestor first, its own last
    (context.all). -/
def Ctx.visible (x : Ctx) (c : Nat) : List (Val × Val) :=
  (chain x.recs c).reverse.flatMap x.setsOf

/-- The value of the last entry of `es` whose key is SameValueZero to `k` (context.key). -/
def lastSet (k : Val) (es : List (Val × Val)) : Option Val :=
  (es.reverse.find? fun e => svz e.1 k).map (·.2)

/-- The value that the nearest context from `c` outwards that has set `k` has set last, or `none` when
    none of them has set it (context.get, context.get.nearest). -/
def Ctx.nearest (x : Ctx) (c : Nat) (k : Val) : Option Val :=
  (chain x.recs c).findSome? fun a => lastSet k (x.setsOf a)

end SvelteRender.Pkg15Components06
