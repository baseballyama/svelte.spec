/-
  Annex D.6 (SvelteRender), package 00-front-21: the behavior of a program as a tree of operations.

  ECMAScript is not formalized (SvelteCore/Oracle.lean): the operators, the built-in objects, [[Get]] and [[Set]], calls,
  iterators, promises and modules are operations (`Op`) whose result comes from outside. The behavior of code is a tree
  `Tr V`, for any type `V` of values: the next operation with its arguments, and what follows for every completion that the
  operation can have. A tree says which operations are performed, in which order and with which values, and it says it for
  every ECMAScript engine and every runtime. The runtime of Svelte is among the operations (`Op.rt`): Annex D.1 says what
  they do.

  A function is given to the engine with its behavior (`Tr.func`), so that the engine can call it at any time and
  any number of times: from a built-in function, from an effect or a derived, or as a generator or an async function,
  whose rest after `yield` or `await` is the continuation of that operation.
-/
import SvelteRender.Pkg00Front21

namespace SvelteRender.Pkg00Front21

open SvelteCore (Span JsLiteral Ident VarKind)
open SvelteStatic.Es (Key FnKind MethodKind)
open SvelteStatic.Pkg00Front14 (Imported)

/-- What the evaluation asks of values without an operation: `undefined`, ToBoolean (ECMA-262 7.1.2), whether a value is
  undefined or null, and whether it is undefined. -/
class Dom (V : Type) where
  undef : V
  truthy : V → Bool
  nullish : V → Bool
  isUndef : V → Bool

/-- How a function can be used: an ordinary function (which `new` accepts), an arrow function, a method or accessor, the
  constructor of a class, or the initializer of a field or a static block. -/
inductive FnRole where
  | normal | arrow | method | ctor | init
deriving Repr, DecidableEq, Inhabited

/-- What the engine must know of a function. -/
structure FnAttr where
  name : String
  len : Nat
  role : FnRole
  async : Bool := false
  gen : Bool := false
deriving Repr, Inhabited

/-- A module request (ECMA-262 16.2.1.3): the specifier and the import attributes, as keys and values. -/
structure Request where
  spec : String
  attrs : List (String × String) := []
deriving Repr, DecidableEq, Inhabited

/-- The operations, with their arguments in the comment.

  * `str`, `lit`, `bool`: a string, the value of a literal (a regular expression literal makes an object), a Boolean.
  * Bindings (ECMA-262 9.1): `newCell x` makes a binding that is not initialized, `newVar x` one with the value undefined;
    `initCell` [b, v], `readCell` [b], `writeCell` [b, v] (InitializeBinding, GetBindingValue, SetMutableBinding);
    `initThis` [b, v] (BindThisValue); `getGlobal x`, `globalOrUndef x`, `setGlobal x` [v]: an unresolvable reference.
  * Properties: `get` [o, k], `set` [o, k, v], `delete` [o, k], `toKey` [v], `superGet` [home, k, this],
    `superSet` [home, k, v, this]; `privName n` makes a private name, `privGet` [o, p], `privSet` [o, p, v], `privIn` [o, p].
  * Operators: `unary`, `binary` by their text; `toNumeric` [v], `step inc` [n] (++ and --), `typeof` [v], `toStr` [v].
  * Lists of values, for arguments and arrays: `listNew`, `push` [l, v], `pushAll` [l, v] (a spread element), `pushHole` [l].
  * `call` [f, this, l], `new` [f, l], `superCall` [f, newTarget, l], `initFields` [f, o] (InitializeInstanceElements).
  * Literals: `template` [s ...], `tagObject` (GetTemplateObject), `array` [l], `object`; `defProp kind anon` [o, k, v];
    `copyProps` [o, v] (a spread in an object literal); `copyRest` [v, l] (the own enumerable properties except the keys of l).
  * Classes (ECMA-262 15.7): `classNew name` [super, if there is one]; `protoOf` [F], its prototype object;
    `setCtor` [F, f]; `method kind static` [F, k, f];
    `field static anon` [F, k, f or undefined]; `block` [F, f]; `classDone` [F] runs the static elements.
  * Iteration (ECMA-262 7.4): `iterList` [l] over arguments; `iterator async` [v]; `keys` [o] (for-in); `iterNext` [i],
    `iterDone` [r], `iterValue` [r]; `iterItem` [i], the next value, or undefined if there is none; `iterRest` [i], an array of
    the rest; `iterClose thrown` [i]; `iterEnd thrown` [i], IteratorClose unless the iterator is done; `coercible` [v].
  * Functions: `arguments` [l, f]; `start`, the end of FunctionDeclarationInstantiation of a generator or async function;
    `await` [v], `yield` [v], `yieldAll` [v].
  * Modules: `request m` (the module of the request `m` is loaded, ECMA-262 16.2.1.6), `importDyn` [l], `importMeta`,
    `importCell m i` (the binding that the import `i` of module `m` resolves to), `reexport m i n`, `reexportAll m`,
    `export n` [f] (`f` returns the current value), `linked` (all modules are linked).
  * `invalidTarget`: an assignment to an expression that is no reference.
  * `rt`: a function of the runtime. -/
inductive Op where
  | str (s : String) | lit (l : JsLiteral) | bool (b : Bool)
  | newCell (x : String) | newVar (x : String) | initCell | readCell | writeCell | initThis
  | getGlobal (x : String) | globalOrUndef (x : String) | setGlobal (x : String)
  | get | set | delete | toKey | superGet | superSet | privName (n : String) | privGet | privSet | privIn
  | unary (op : String) | binary (op : String) | toNumeric | step (inc : Bool) | typeof | toStr
  | listNew | push | pushAll | pushHole
  | call | new | superCall | initFields
  | template (quasis : List Quasi) | tagObject (quasis : List Quasi) (sp : Span) | array | object
  | defProp (kind : PropKind) (anon : Bool) | copyProps | copyRest
  | classNew (name : String) | protoOf | setCtor | method (kind : MethodKind) (static : Bool) | field (static anon : Bool) | block | classDone
  | iterList | iterator (async : Bool) | keys | iterNext | iterDone | iterValue | iterItem | iterRest
  | iterClose (thrown : Bool) | iterEnd (thrown : Bool) | coercible
  | arguments | start | await | yield | yieldAll
  | request (m : Request) | importDyn | importMeta | importCell (m : Request) (i : Imported)
  | reexport (m : Request) (i : Imported) (n : String) | reexportAll (m : Request) | export (n : String) | linked
  | invalidTarget
  | rt (o : RtOp)
deriving Repr, Inhabited

/-- The completion of an operation: normal, a throw completion, or, for `yield`, a return completion
  (`generator.return(v)`). -/
inductive Ans (V : Type) where
  | ok (v : V)
  | thr (x : V)
  | rtn (v : V)

/-- A call of a function: the function object, `this` (none in the constructor of a derived class before `super()`), the
  arguments as a list of `listNew`, and `new.target`. -/
structure Call (V : Type) where
  fn : V
  this : Option V
  args : V
  nt : V

/-- The behavior of code: it returns a value, it throws, the bound of the number of iterations of a loop is reached, it
  performs an operation, or it creates a function. -/
inductive Tr (V : Type) where
  | done (v : V)
  | fail (x : V)
  | stuck
  | op (o : Op) (args : List V) (k : Ans V → Tr V)
  | func (a : FnAttr) (sem : Call V → Tr V) (k : V → Tr V)

/-- An abrupt completion inside a function (ECMA-262 6.2.4); `short`: the rest of an optional chain is not evaluated. -/
inductive Abr (V : Type) where
  | thr (x : V)
  | brk (l : Option String)
  | cont (l : Option String)
  | ret (v : V)
  | short

/-- Evaluation: what follows a normal completion and what follows an abrupt one give the whole tree. -/
def M (V α : Type) : Type := (α → Tr V) → (Abr V → Tr V) → Tr V

variable {V α β : Type}

instance : Monad (M V) where
  pure a := fun k _ => k a
  bind m f := fun k h => m (fun a => f a k h) h

instance : LawfulMonad (M V) := LawfulMonad.mk'
  (id_map := fun _ => rfl) (pure_bind := fun _ _ => rfl) (bind_assoc := fun _ _ _ => rfl)

/-- An abrupt completion. -/
def abr (a : Abr V) : M V α := fun _ h => h a

/-- An operation. -/
def op (o : Op) (vs : List V) : M V V := fun k h => .op o vs fun
  | .ok v => k v
  | .thr x => h (.thr x)
  | .rtn v => h (.ret v)

/-- The creation of a function. -/
def mkFun (a : FnAttr) (sem : Call V → Tr V) : M V V := fun k _ => .func a sem k

/-- The bound of the number of iterations is reached. -/
def stuck : M V α := fun _ _ => .stuck

/-- The behavior of a function body: `return v` and the end of the body complete the call. -/
def runM (m : M V V) : Tr V := m .done fun
  | .thr x => .fail x
  | .ret v => .done v
  | _ => .stuck

/-- `body` in a loop, from the state `s`, at most `n` times: `inl s` continues with `s`, `inr r` ends the loop with `r`. -/
def loop {σ : Type} : Nat → (σ → M V (σ ⊕ α)) → σ → M V α
  | 0, _, _ => stuck
  | n + 1, body, s => do
    match ← body s with
    | .inl s => loop n body s
    | .inr r => pure r

/-- The body of a loop with the labels `ls` (LoopContinues, ECMA-262 14.7.1.1): whether the loop goes on. -/
def iteration (ls : List String) (body : M V α) : M V Bool := fun k h => body (fun _ => k true) fun
  | .brk none => k false
  | .cont none => k true
  | .cont (some l) => if ls.contains l then k true else h (.cont (some l))
  | a => h a

/-- `break` without a label, in a `switch` statement. -/
def catchBreak (body : M V Unit) : M V Unit := fun k h => body k fun
  | .brk none => k ()
  | a => h a

/-- `break l` in a statement with the label `l`. -/
def catchLabel (l : String) (body : M V α) (r : α) : M V α := fun k h => body k fun
  | .brk (some l') => if l' = l then k r else h (.brk (some l'))
  | a => h a

/-- An optional chain (ECMA-262 13.3.9): after a short circuit its result is `r`. -/
def catchShort (body : M V α) (r : α) : M V α := fun k h => body k fun
  | .short => k r
  | a => h a

/-- `try body catch (x) handler`. -/
def catchThrow (body : M V α) (handler : V → M V α) : M V α := fun k h => body k fun
  | .thr x => handler x k h
  | a => h a

/-- `try body finally final`: `final` is evaluated after every completion of `body`, which then holds unless `final`
  completes abruptly. -/
def finally_ (body : M V α) (final : M V Unit) : M V α := fun k h =>
  body (fun a => final (fun _ => k a) h) fun a => final (fun _ => h a) h

/-- Whether an abrupt completion is a throw completion. -/
def Abr.thrown : Abr V → Bool
  | .thr _ => true
  | _ => false

/-- If `body` completes abruptly, `close` is performed first, and it knows whether the completion is a throw. -/
def closing (body : M V α) (close : Bool → M V Unit) : M V α := fun k h =>
  body k fun a => close a.thrown (fun _ => h a) h

/-! ## Environments and references -/

/-- An environment: the bindings that are in scope, innermost first, and the private names of the enclosing classes (with
  their `#`), the binding of `this`, the active function, `new.target`, [[HomeObject]], the labels of the statement, and the parameters of the generated forms `tgt`. -/
structure Env (V : Type) where
  vars : List (String × V)
  this : V
  fn : V
  nt : V
  home : V
  labels : List String := []
  holes : List V := []

/-- The binding of `x`. -/
def Env.look (ρ : Env V) (x : String) : Option V := (ρ.vars.find? fun p => p.1 == x).map (·.2)

/-- The environment with more bindings. -/
def Env.adds (ρ : Env V) (xs : List (String × V)) : Env V := { ρ with vars := xs.reverse ++ ρ.vars }

/-- The environment with one more parameter of a generated form. -/
def Env.push (ρ : Env V) (v : V) : Env V := { ρ with holes := v :: ρ.holes }

/-- The environment of the body of a loop. -/
def Env.noLabels (ρ : Env V) : Env V := { ρ with labels := [] }

section
variable [Dom V]

/-- The private name `n`. -/
def Env.priv (ρ : Env V) (n : String) : V := (ρ.look n).getD Dom.undef

/-- A reference (ECMA-262 6.2.5) or a value: GetValue; PutValue, with the check of an assignment whose value is used
  (sec-state-dev-assignment-value-stale) if the flag is true, giving the value of the assignment; both for a compound
  assignment, which evaluates the key once; the `this` value of a call; `delete`; and the operand of `typeof`. -/
structure RefD (V : Type) where
  get : M V V
  put : Bool → V → M V V
  upd : Bool → M V (V × (V → M V V))
  recv : V
  del : M V V
  ty : M V V

/-- A reference with GetValue `get` and PutValue `put`. -/
def RefD.of (recv : V) (get : M V V) (put : V → M V V) : RefD V :=
  { get, put := fun _ => put, upd := fun _ => do pure (← get, put), recv, del := op (.bool true) [], ty := get }

/-- A value that is no reference. -/
def val (v : V) : RefD V := .of Dom.undef (pure v) fun _ => op .invalidTarget []

/-- The value of `undefined`, for statements. -/
def unit : RefD V := val Dom.undef

/-- The binding of `x`, read without its kind. -/
def rawGet (x : String) (ρ : Env V) : M V V :=
  match ρ.look x with
  | some c => op .readCell [c]
  | none => op (.getGlobal x) []

/-- The reference to a variable that no rune declares. -/
def rawRef (x : String) (ρ : Env V) : RefD V :=
  match ρ.look x with
  | some c => .of Dom.undef (op .readCell [c]) fun v => do let _ ← op .writeCell [c, v]; pure v
  | none => { RefD.of Dom.undef (op (.getGlobal x) []) (fun v => do let _ ← op (.setGlobal x) [v]; pure v) with
      ty := op (.globalOrUndef x) [] }

/-- InitializeBinding for `x`. -/
def initVar (x : String) (v : V) (ρ : Env V) : M V V := do
  let _ ← op .initCell [ρ.priv x, v]
  pure v

/-- The reference to the property `k` of `o`. The check of development mode is made by the runtime, which performs the
  assignment. -/
def propRef (o k : V) : RefD V :=
  let put (k : V) (ck : Bool) (v : V) : M V V := do
    let _ ← op (if ck then .rt .assigned else .set) [o, k, v]
    pure v
  { get := op .get [o, k]
    put := put k
    upd := fun ck => do
      let k ← op .toKey [k]
      pure (← op .get [o, k], put k ck)
    recv := o
    del := op .delete [o, k]
    ty := op .get [o, k] }

/-- The reference to the property `k` of `super`. -/
def superRef (home this k : V) : RefD V :=
  .of this (op .superGet [home, k, this]) fun v => do let _ ← op .superSet [home, k, v, this]; pure v

/-- The reference to the private member `p` of `o`. -/
def privRef (o p : V) : RefD V :=
  .of o (op .privGet [o, p]) fun v => do let _ ← op .privSet [o, p, v]; pure v

/-! ## Bindings -/

/-- New bindings, made by `mk`, for the names `xs`. -/
def enter (mk : String → Op) : List String → M V (List (String × V))
  | [] => pure []
  | x :: xs => do
    let c ← op (mk x) []
    pure ((x, c) :: (← enter mk xs))

/-- A new binding of `x` with the value `v`. -/
def bindNew (x : String) (v : V) (ρ : Env V) : M V (Env V) := do
  let c ← op (.newCell x) []
  let _ ← op .initCell [c, v]
  pure (ρ.adds [(x, c)])

/-- CreatePerIterationEnvironment (ECMA-262 14.7.4.4). -/
def copyCells : List (String × V) → M V (List (String × V))
  | [] => pure []
  | (x, c) :: xs => do
    let v ← op .readCell [c]
    let c' ← op (.newCell x) []
    let _ ← op .initCell [c', v]
    pure ((x, c') :: (← copyCells xs))

/-- The variables of a function body (ECMA-262 10.2.11): one with the name of a parameter starts with its value. -/
def enterVars (ps : List String) (ρ : Env V) : List String → M V (List (String × V))
  | [] => pure []
  | x :: xs => do
    let c ← op (.newVar x) []
    if ps.contains x then
      let v ← op .readCell [ρ.priv x]
      let _ ← op .initCell [c, v]
    pure ((x, c) :: (← enterVars ps ρ xs))

/-- A call of a function (ECMA-262 10.2.1, 10.2.11) with the parameter names `pn`, the variables `vn` and the lexical
  declarations `ln` of its body; `ps` binds the parameters to the values of an iterator over the arguments, `body` is
  the evaluation of the body. `ρ` is the environment in which the function was created. -/
def callFn (fi : FnInfo) (pn vn ln : List String) (ps : V → Env V → M V Unit) (body : Env V → M V V) (ρ : Env V)
    (c : Call V) : Tr V := runM do
  let ρ0 := { ρ with labels := [], holes := [] }
  let ρ1 ← if fi.kind = .arrow then pure ρ0 else do
    let t ← op (.newCell "this") []
    match c.this with
    | some v => let _ ← op .initCell [t, v]
    | none => pure ()
    let ρ1 := { ρ0 with this := t, fn := c.fn, nt := c.nt }
    let ρ1 ← match fi.id with
      | some i => if fi.kind = .expression then bindNew i.name c.fn ρ1 else pure ρ1
      | none => pure ρ1
    bindNew "arguments" (← op .arguments [c.args, c.fn]) ρ1
  let ρ2 := ρ1.adds (← enter .newCell pn)
  let it ← op .iterList [c.args]
  ps it ρ2
  let ρ3 := ρ2.adds (← enterVars pn ρ2 vn)
  let ρ4 := ρ3.adds (← enter .newCell ln)
  if fi.async || fi.gen then
    let _ ← op .start []
  body ρ4

/-- What the engine is told of a function with the role `r`. -/
def FnInfo.attr (fi : FnInfo) (r : FnRole) : FnAttr := ⟨fi.name, fi.len, r, fi.async, fi.gen⟩

/-- An arrow function without parameters whose body is an expression. -/
def thunkInfo : FnInfo := { kind := .arrow, exprBody := true }

/-- The same, async. -/
def asyncThunkInfo : FnInfo := { kind := .arrow, exprBody := true, async := true }

/-- A method without a name whose body is an expression: an accessor of a state field or the initializer of a field. -/
def methodInfo : FnInfo := { kind := .expression, exprBody := true }

/-- The arrow function `() => body` of `fi`, created in `ρ`. -/
def arrowFn (fi : FnInfo) (body : Env V → M V V) (ρ : Env V) : M V V :=
  mkFun (fi.attr .arrow) (callFn fi [] [] [] (fun _ _ => pure ()) body ρ)

/-- The function that evaluates the initializer of a field or a static block with `this`. -/
def initFn (vn ln : List String) (body : Env V → M V V) (ρ : Env V) : M V V :=
  mkFun (methodInfo.attr .init) (callFn methodInfo [] vn ln (fun _ _ => pure ()) body ρ)

/-- The value of a list of at most one expression, and of the last of several (the comma operator). -/
def lastV (vs : List V) : V := vs.getLastD Dom.undef

/-- The value of the key of a property definition or class member (ECMA-262 13.2.5.5), whose expression, if it is computed,
  has the value `vs`. -/
def keyOf (k : Key) (vs : List V) (ρ : Env V) : M V V :=
  match vs with
  | v :: _ => op .toKey [v]
  | [] => match k with
    | .name n | .literal n => op (.str n) []
    | .privateName n => pure (ρ.priv n)
    | .computed => op (.str "") []

/-- The key of a member access, before ToPropertyKey (ECMA-262 13.3.3). -/
def accessKey (k : Key) (vs : List V) (ρ : Env V) : M V V :=
  match vs with
  | v :: _ => pure v
  | [] => keyOf k [] ρ

end

end SvelteRender.Pkg00Front21
