/-
  Annex D.5 (SvelteStatic), package 03-scoping-07: the run-time semantics of scopes
  (sec-scopes-runtime, sec-identifier-resolution, sec-template-expressions-runtime,
  sec-assignments-runtime).

  This file has the variables and the evaluation of code. A scope of the static semantics (`Frame`)
  is **activated** (`Act`) with one new cell for each of its bindings; the run-time counterpart of
  a scope chain (`Env`) is a chain of activations, and code is evaluated in such a chain, below the
  variables of the functions that contain it (`REnv`).

  The evaluator runs the code that an implementation emits, as far as names are concerned: `Gen`
  gives the names that the implementation declares in the scope that it emits for each scope of the
  component. An identifier of the emitted code is looked up by name in the emitted scopes (`look`),
  where it may meet such a name; and the emitted code itself uses its names, so they have to be
  reachable (`genCheck`). `noGen` is the component as the specification describes it, without any
  generated name.

  The expressions and statements are a small part of ECMAScript (`Expr`, `Stmt`), enough for
  closures, assignments, hoisting, the temporal dead zone and ReferenceErrors. They are the
  answers of an oracle for the JavaScript fragments of the component (`Codes`).

  The state records every read and write (`Event`), with the place of the reference. It is what the
  theorems of the package speak about; no result depends on it.

  See spec/93-annex-d-formal/05-static.md.
-/
import SvelteStatic.Analysis

namespace SvelteStatic.Pkg03Scoping07

open SvelteCore

/-! ## Code -/

/-- A primitive value; numbers are integers. -/
inductive Lit where
  | str (s : String) | num (n : Int) | bool (b : Bool) | null | undef
deriving Repr, DecidableEq, Inhabited

mutual

/-- An expression. `log e` is `console.log(e)`; `typeof_ n` is `typeof n` for an identifier; a call
    has at most one argument. -/
inductive Expr where
  | lit (l : Lit)
  | list (ls : List Lit)
  | ref (n : String)
  | typeof_ (n : String)
  | assign (n : String) (e : Expr)
  | compound (n : String) (e : Expr)
  | update (n : String) (d : Int) (pre : Bool)
  | add (a b : Expr)
  | eq (a b : Expr)
  | cond (c a b : Expr)
  | seq (a b : Expr)
  | arrow (params : List String) (body : Stmt)
  | call0 (f : Expr)
  | call1 (f a : Expr)
  | log (e : Expr)
deriving Repr, Inhabited

/-- A statement. `decl var n e` is `let n = e`, `const n = e` or, with `var`, `var n = e`; `attempt s` is
    `try { s } catch (e) { console.log(e.name) }`. -/
inductive Stmt where
  | skip
  | seq (a b : Stmt)
  | expr (e : Expr)
  | decl (var : Bool) (n : String) (e : Expr)
  | func (n : String) (params : List String) (body : Stmt)
  | ret (e : Expr)
  | attempt (s : Stmt)
deriving Repr, Inhabited

end

mutual

/-- The names that occur in an expression: its identifier references and the names that its functions
    declare. -/
def Expr.names : Expr → List String
  | .lit _ | .list _ => []
  | .ref n | .typeof_ n | .update n _ _ => [n]
  | .assign n e | .compound n e => n :: e.names
  | .add a b | .eq a b | .seq a b | .call1 a b => a.names ++ b.names
  | .cond c a b => c.names ++ (a.names ++ b.names)
  | .arrow ps b => ps ++ b.names
  | .call0 e | .log e => e.names

/-- The names that occur in a statement. -/
def Stmt.names : Stmt → List String
  | .skip => []
  | .seq a b => a.names ++ b.names
  | .expr e | .ret e => e.names
  | .decl _ n e => n :: e.names
  | .func n ps b => n :: (ps ++ b.names)
  | .attempt s => s.names

end

/-- The names that a function body declares, with whether the variable has a value from the start of
    the function (`var` and functions). -/
def Stmt.declared : Stmt → List (String × Bool)
  | .seq a b => a.declared ++ b.declared
  | .decl v n _ => [(n, v)]
  | .func n _ _ => [(n, true)]
  | _ => []

/-- The function declarations of a body, which are evaluated before its statements. -/
def Stmt.functions : Stmt → List (String × List String × Stmt)
  | .seq a b => a.functions ++ b.functions
  | .func n ps b => [(n, ps, b)]
  | _ => []

/-- The answers of the oracle for the JavaScript fragments of a component: the code of an expression
    and of a statement or declaration. -/
structure Codes where
  expr : Js → Option Expr
  stmt : Js → Option Stmt

/-- The names in the code of a fragment. A name of the template outside JavaScript fragments (the tag
    name of a component, a shorthand directive; `nameRefs`) is a fragment whose text is the name. -/
def Codes.names (k : Codes) (js : Js) : List String :=
  js.text :: ((k.expr js).elim [] (·.names) ++ (k.stmt js).elim [] (·.names))

/-! ## Variables -/

/-- The position of a cell in the store. -/
abbrev Loc := Nat

/-- The identity of a variable: the component whose code declares it, the instance that it belongs to
    (none for the variables of a module), the activation (`serial`) and the position in it, and
    the declared identifier. -/
structure Var where
  m : Nat
  inst : Option Nat
  serial : Nat
  idx : Nat
  name : String
  span : Span
deriving Repr, DecidableEq

/-- Which scope of the component a scope of the emitted code belongs to: the module scope, the
    instance scope, the template scope, or the scope of the fragment that the element, branch or
    clause at `span` contains. -/
inductive ScopeKey where
  | module (m : Nat) | instance (m : Nat) | root (m : Nat)
  | nested (m : Nat) (span : Span) (tag : Nat)
deriving Repr, DecidableEq

/-- The component that a scope belongs to. -/
def ScopeKey.comp : ScopeKey → Nat
  | .module m | .instance m | .root m | .nested m _ _ => m

/-- An activation of a scope: the cells of its bindings, in the order of the bindings, and the
    instance that it belongs to, if any (scope.per-instance). -/
structure Act where
  key : ScopeKey
  inst : Option Nat
  frame : Frame
  cells : List Loc
deriving Repr

/-- The bindings of an activation with their cells. -/
def Act.slots (a : Act) : List (Binding × Loc) := a.frame.bindings.zip a.cells

/-- The cell of the declaration at an identifier. -/
def Act.cellAt (a : Act) (i : Ident) : Option Loc :=
  (a.slots.find? (fun x => x.1.name == i.name && x.1.span == i.span)).map (·.2)

/-- The scope chain of a chain of activations. -/
def frames (ch : List Act) : Env := ch.map (·.frame)

/-- Where code is evaluated: the component, the instance, the fragment of JavaScript, and the
    activations of the scopes around the fragment, innermost first. -/
structure Site where
  m : Nat
  inst : Option Nat
  js : Js
  chain : List Act
deriving Repr

/-- The environment of code: its site, and the variables of the functions of the fragment around it,
    innermost first. -/
structure REnv where
  site : Site
  locals : List (String × Loc)
deriving Repr

/-- Where a fragment of the template is instantiated. -/
structure Ctx where
  m : Nat
  inst : Option Nat
  chain : List Act
deriving Repr

/-- The site of a JavaScript fragment in a fragment of the template. -/
def Ctx.at (c : Ctx) (js : Js) : Site := ⟨c.m, c.inst, js, c.chain⟩

/-- A value: a primitive, an array of primitives, a function with its environment, a snippet with the
    place of its block, or a component. -/
inductive Value where
  | lit (l : Lit)
  | list (ls : List Lit)
  | clo (env : REnv) (params : List String) (body : Stmt)
  | snip (ctx : Ctx) (block : SnippetBlock)
  | comp (m : Nat)

/-! ## Names of the emitted code -/

/-- The names that the implementation declares in the scope that it emits for each scope of the
    component. -/
abbrev Gen := ScopeKey → List String

/-- No generated names: the component as written. -/
def noGen : Gen := fun _ => []

/-- What an identifier of the emitted code denotes: a variable of a function of the fragment, the
    variable of a binding of the component, a declaration of the implementation, or nothing (a
    reference to the global object). -/
inductive Target where
  | local (l : Loc) | cell (l : Loc) | gen (k : ScopeKey) | unresolved
deriving DecidableEq, Repr

/-- The lookup of a name in the emitted scopes, from the inside to the outside: each has the
    generated names and the bindings of a scope of the component. -/
def chainLook (G : Gen) : List Act → String → Target
  | [], _ => .unresolved
  | a :: ch, n =>
    if n ∈ G a.key then .gen a.key
    else match a.slots.find? (·.1.name == n) with
      | some (_, l) => .cell l
      | none => chainLook G ch n

/-- What the identifier `n` denotes in an environment. -/
def look (G : Gen) (env : REnv) (n : String) : Target :=
  match env.locals.lookup n with
  | some l => .local l
  | none => chainLook G env.site.chain n

/-- Whether the emitted code reaches its own names from an environment: each name that the
    implementation declares in a scope around it denotes that declaration there. -/
def genCheck (G : Gen) (env : REnv) : Bool :=
  env.site.chain.all (fun a => (G a.key).all (fun n => decide (look G env n = .gen a.key)))

/-! ## State -/

/-- A cell of the store: the variable, and its value, absent before its initialization. -/
structure Cell where
  var : Var
  val : Option Value

/-- What the evaluation records: the read of the variable of a binding, with its place and its
    value; a write of a cell; and the evaluation of a name that denotes no variable, with the value
    of the property of the global object, if there is one. -/
inductive Event where
  | read (s : Site) (n : String) (l : Loc) (v : Value)
  | write (l : Loc) (v : Value)
  | global (s : Site) (n : String) (v : Option Value)

/-- An instance of a component: the component, and the activations of its template scope and of its
    instance scope. -/
structure Instance where
  m : Nat
  root : Act
  script : Act

/-- The state: the store; the properties of the global object that the program uses; the scopes that
    have been activated, the modules that have been evaluated, and the instances; the number of
    activations; the event handlers of the document in document order; the logged values; and the
    recorded events, the last one first. -/
structure St where
  heap : List Cell := []
  globals : List (String × Value) := []
  acts : List Act := []
  mods : List Act := []
  insts : List Instance := []
  serial : Nat := 0
  handlers : List Site := []
  out : List Value := []
  trace : List Event := []

/-- Why an evaluation stops: a JavaScript exception with the name of its class; the emitted code does
    not work (a name of the implementation and a name of the component collide); a construct outside
    the model; or the fuel is used up. -/
inductive Err where
  | js (name : String) | crash | unsupported (what : String) | fuel
deriving DecidableEq, Repr

/-- The result of an evaluation. -/
inductive Res (α : Type) where
  | ok (a : α) | err (e : Err)

/-- A computation on the state; an exception keeps the changes made before it. -/
def M (α : Type) := St → Res α × St

namespace M

/-- The computation without effect. -/
def pure {α : Type} (a : α) : M α := fun σ => (.ok a, σ)

/-- Sequencing; the first exception ends the computation. -/
def bind {α β : Type} (x : M α) (f : α → M β) : M β := fun σ =>
  match x σ with
  | (.ok a, σ') => f a σ'
  | (.err e, σ') => (.err e, σ')

end M

/-- Ends the computation. -/
def fail {α : Type} (e : Err) : M α := fun σ => (.err e, σ)

/-- A value, or the end of the computation. -/
def orFail {α : Type} (e : Err) : Option α → M α
  | some a => M.pure a
  | none => fail e

/-- The state. -/
def get : M St := fun σ => (.ok σ, σ)

/-- Runs `f` for each element, in order. -/
def forEach {α : Type} : List α → (α → M Unit) → M Unit
  | [], _ => M.pure ()
  | a :: l, f => M.bind (f a) (fun _ => forEach l f)

/-- Stores a value in a cell. -/
def put (l : Loc) (v : Value) : M Unit := fun σ =>
  (.ok (), { σ with heap := σ.heap.modify l (fun c => { c with val := some v }),
                    trace := .write l v :: σ.trace })

/-- The value of a cell; a ReferenceError before its initialization (ECMA-262, the temporal dead
    zone). -/
def cellVal (l : Loc) : M Value := fun σ =>
  match (σ.heap[l]?).bind (·.val) with
  | some v => (.ok v, σ)
  | none => (.err (.js "ReferenceError"), σ)

/-- Records an event. -/
def record (e : Event) : M Unit := fun σ => (.ok (), { σ with trace := e :: σ.trace })

/-- `console.log`. -/
def say (v : Value) : M Unit := fun σ => (.ok (), { σ with out := σ.out ++ [v] })

/-- The variables of a new activation with the given names. -/
def newVars (m : Nat) (inst : Option Nat) (serial : Nat) (ids : List Ident) : List Cell :=
  ids.zipIdx.map (fun (i, k) => ⟨⟨m, inst, serial, k, i.name, i.span⟩, none⟩)

/-- New cells for the identifiers `ids`, without values. -/
def newCells (m : Nat) (inst : Option Nat) (ids : List Ident) : M (List Loc) := fun σ =>
  (.ok (List.range' σ.heap.length ids.length),
    { σ with heap := σ.heap ++ newVars m inst σ.serial ids, serial := σ.serial + 1 })

/-- The declared identifier of a binding. -/
def Binding.ident (b : Binding) : Ident := ⟨b.name, b.span⟩

/-- Activates a scope: a new variable for each of its bindings (scope.per-instance). -/
def activate (key : ScopeKey) (inst : Option Nat) (fr : Frame) : M Act :=
  M.bind (newCells key.comp inst (fr.bindings.map Binding.ident)) fun ls => fun σ =>
    let a : Act := ⟨key, inst, fr, ls⟩
    (.ok a, { σ with acts := σ.acts ++ [a] })

/-! ## Evaluation -/

/-- ToBoolean. -/
def truthy : Value → Bool
  | .lit (.str s) => s != ""
  | .lit (.num n) => n != 0
  | .lit (.bool b) => b
  | .lit .null | .lit .undef => false
  | _ => true

/-- ToString of a primitive. -/
def Lit.toStr : Lit → String
  | .str s => s
  | .num n => toString n
  | .bool b => toString b
  | .null => "null"
  | .undef => "undefined"

/-- `typeof`. A component is a function. -/
def typeOf : Value → String
  | .lit (.str _) => "string"
  | .lit (.num _) => "number"
  | .lit (.bool _) => "boolean"
  | .lit .undef => "undefined"
  | .lit .null | .list _ => "object"
  | _ => "function"

/-- The operator `+` on two numbers, or on primitives of which one is a string. -/
def addVals : Value → Value → Option Value
  | .lit (.num a), .lit (.num b) => some (.lit (.num (a + b)))
  | .lit (.str a), .lit b => some (.lit (.str (a ++ b.toStr)))
  | .lit a, .lit (.str b) => some (.lit (.str (a.toStr ++ b)))
  | _, _ => none

/-- The operator `===` on primitives. -/
def eqVals : Value → Value → Option Value
  | .lit a, .lit b => some (.lit (.bool (a == b)))
  | _, _ => none

/-- The value `undefined`. -/
def undef : Value := .lit .undef

/-- GetValue of an identifier reference: the current value of the variable that the name denotes, or
    the property of the global object with this name; if there is no such property, a
    ReferenceError, or for `typeof` the value `undefined` (scope.resolution, scope.global). A name
    of the implementation is no value of the component. -/
def readRef (G : Gen) (env : REnv) (n : String) (typeof : Bool := false) : M Value :=
  match look G env n with
  | .local l => cellVal l
  | .cell l => M.bind (cellVal l) fun v => M.bind (record (.read env.site n l v)) fun _ => M.pure v
  | .gen _ => fail .crash
  | .unresolved => M.bind get fun σ => M.bind (record (.global env.site n (σ.globals.lookup n))) fun _ =>
    match σ.globals.lookup n with
    | some v => M.pure v
    | none => if typeof then M.pure undef else fail (.js "ReferenceError")

/-- PutValue of an identifier reference in strict mode code: the variable that the name denotes gets
    the value, if it is initialized; without a variable, the property of the global object, if there
    is one (scope.assign.template-runtime, scope.global). -/
def writeRef (G : Gen) (env : REnv) (n : String) (v : Value) : M Unit :=
  match look G env n with
  | .local l | .cell l => M.bind (cellVal l) fun _ => put l v
  | .gen _ => fail .crash
  | .unresolved => fun σ =>
    match σ.globals.lookup n with
    | some _ => (.ok (), { σ with globals := (n, v) :: σ.globals })
    | none => (.err (.js "ReferenceError"), σ)

/-- Initializes the variable that a declaration of `n` in this environment denotes. -/
def initRef (G : Gen) (env : REnv) (n : String) (v : Value) : M Unit :=
  match look G env n with
  | .local l | .cell l => put l v
  | .gen _ => fail .crash
  | .unresolved => fail (.unsupported "a declaration without a binding")

/-- Evaluates the function declarations of a body, before its statements. -/
def hoist (G : Gen) (env : REnv) (s : Stmt) : M Unit :=
  forEach s.functions fun (n, ps, b) => initRef G env n (.clo env ps b)

/-- The new variables of a function call: the parameters with the arguments, then the declarations of
    the body. -/
def enterFunction (env : REnv) (ps : List String) (body : Stmt) (arg : Option Value) :
    M REnv :=
  let names := ps ++ body.declared.map (·.1)
  M.bind (newCells env.site.m env.site.inst (names.map (⟨·, default⟩))) fun ls =>
  M.bind (forEach (ls.zip (List.range ps.length)) fun (l, i) =>
    put l (if i = 0 then arg.getD undef else undef)) fun _ =>
  M.bind (forEach ((ls.drop ps.length).zip body.declared) fun (l, d) =>
    if d.2 then put l undef else M.pure ()) fun _ =>
  M.pure ⟨env.site, names.zip ls ++ env.locals⟩

/-- `try { x } catch (e) { console.log(e.name) }`. -/
def attempt {α : Type} (a : α) (x : M α) : M α := fun σ =>
  match x σ with
  | (.err (.js name), σ') => (.ok a, { σ' with out := σ'.out ++ [.lit (.str name)] })
  | r => r

mutual

/-- The evaluation of an expression (scope.expr.evaluation). -/
def eval (G : Gen) : Nat → REnv → Expr → M Value
  | 0, _, _ => fail .fuel
  | f + 1, env, e =>
    match e with
    | .lit l => M.pure (.lit l)
    | .list ls => M.pure (.list ls)
    | .ref n => readRef G env n
    | .typeof_ n => M.bind (readRef G env n true) fun v => M.pure (.lit (.str (typeOf v)))
    | .assign n e => M.bind (eval G f env e) fun v => M.bind (writeRef G env n v) fun _ => M.pure v
    | .compound n e =>
      M.bind (readRef G env n) fun old => M.bind (eval G f env e) fun v =>
      M.bind (orFail (.unsupported "+=") (addVals old v)) fun w =>
      M.bind (writeRef G env n w) fun _ => M.pure w
    | .update n d pre =>
      M.bind (readRef G env n) fun old => match old with
        | .lit (.num k) => M.bind (writeRef G env n (.lit (.num (k + d)))) fun _ =>
          M.pure (.lit (.num (if pre then k + d else k)))
        | _ => fail (.unsupported "++")
    | .add a b => M.bind (eval G f env a) fun v => M.bind (eval G f env b) fun w =>
      orFail (.unsupported "+") (addVals v w)
    | .eq a b => M.bind (eval G f env a) fun v => M.bind (eval G f env b) fun w =>
      orFail (.unsupported "===") (eqVals v w)
    | .cond c a b => M.bind (eval G f env c) fun v => if truthy v then eval G f env a else eval G f env b
    | .seq a b => M.bind (eval G f env a) fun _ => eval G f env b
    | .arrow ps b => M.pure (.clo env ps b)
    | .call0 g => M.bind (eval G f env g) fun v => call G f v none
    | .call1 g a => M.bind (eval G f env g) fun v => M.bind (eval G f env a) fun w => call G f v (some w)
    | .log a => M.bind (eval G f env a) fun v => M.bind (say v) fun _ => M.pure undef

/-- The execution of a statement; the result is the value of a `return` statement, if one was
    executed. -/
def exec (G : Gen) : Nat → REnv → Stmt → M (Option Value)
  | 0, _, _ => fail .fuel
  | f + 1, env, s =>
    match s with
    | .skip | .func _ _ _ => M.pure none
    | .seq a b => M.bind (exec G f env a) fun r => match r with
      | some v => M.pure (some v)
      | none => exec G f env b
    | .expr e => M.bind (eval G f env e) fun _ => M.pure none
    | .decl _ n e => M.bind (eval G f env e) fun v => M.bind (initRef G env n v) fun _ => M.pure none
    | .ret e => M.bind (eval G f env e) fun v => M.pure (some v)
    | .attempt s => attempt none (exec G f env s)

/-- The call of a value with at most one argument: the body of a function is evaluated in the
    environment of the function, with new variables for its parameters and declarations. -/
def call (G : Gen) : Nat → Value → Option Value → M Value
  | 0, _, _ => fail .fuel
  | f + 1, v, arg =>
    match v with
    | .clo env ps body => M.bind (enterFunction env ps body arg) fun env' =>
      if genCheck G env' then M.bind (hoist G env' body) fun _ =>
        M.bind (exec G f env' body) fun r => M.pure (r.getD undef)
      else fail .crash
    | _ => fail (.js "TypeError")

end

end SvelteStatic.Pkg03Scoping07
