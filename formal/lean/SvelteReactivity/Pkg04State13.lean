/-
  Annex D.1, package 04-state-13 (sec-state-dev-diagnostics, sec-runes-outside-svelte): the diagnostics of development mode for state, as part of the evaluation of
  expressions, on the machine with state proxies and ordinary objects of `StateExt*.lean`, `Pkg04State05.lean` and `Pkg06Props06.lean`.

  * `Ex`, `Key`, `Args`: ECMAScript expressions with identifiers, member expressions, object and array literals, the equality operators, calls with spread arguments, assignments
    to member expressions, `++` and `--` of member expressions, and expressions after comments; `Stmt`: expression statements and declarations, each after its comments; `Child`: a `bind:` directive of a child component, after its comments.
  * `Ctx`: where the code runs: development mode (`E.dev`), the client, whether Svelte compiled it, whether a component has been mounted, the component instance with the attributes that
    its parent passes, the scope, and the codes that `svelte-ignore` comments ignore.
  * `eval`, `exec`, `bindAttribute`: the evaluation. The checks are computed from the source text of the expression (`isConsoleCall` of its callee, `chainOf` of its target,
    `SvelteIgnoreCodes` of its comments), the scope, and the values: `eqCheck`, `searchCheck`, `consoleWarn`, `staleCheck`, `ownCheck`, `bindCheck`.
  * `World`: the global variables with the names of runes, for code that is not compiled by Svelte (state.rune.outside-svelte).

  A check may read state and call getters of the program; an exception of a check is discarded (`attempt`), since a warning does not change the result of the operation.

  Simplifications. Functions that a program declares are not expressions: the only functions that a program calls are those of `JS.native` (the methods of `console`, the three searching methods of arrays, and functions of
  the environment). There is no assignment to an identifier, so no prop is assigned locally (those cases are implementation-defined). A `fromIndex` is an integer, or absent, `undefined` or `null`. A logical assignment that short-circuits is checked like the others
  (props.mutate.warning leaves it to the implementation).

  Clause references: sec-state-dev-diagnostics, sec-state-dev-equality, sec-unwrap, sec-state-dev-console, sec-state-dev-assignment-value-stale, sec-state-dev-ownership, sec-props-mutation,
  sec-svelteignorecodes, sec-runes-outside-svelte.
-/
import SvelteReactivity.Pkg06Props06Readers
import SvelteReactivity.Rows46Dev
import SvelteStatic.Pkg02Markup05Codes

namespace SvelteReactivity.Pkg04State13

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State05 SvelteReactivity.Pkg06Props06
open SvelteReactivity.StateExt.Rows46 (Callee MemProp isConsoleCall consoleMethods Search scanned aLen)

variable {P : Type} [DecidableEq P]

/-! ### Expressions -/

/-- An equality operator (state.dev.equality-operator): `==` and `!=` are loose, `!=` and `!==` are negated. -/
structure EqOp where
  loose : Bool
  negated : Bool
  deriving DecidableEq, Repr

/-- An assignment operator: `=`, `&&=`, `||=`, `??=`, or another one, by the name of its binary operator. -/
inductive AsgOp where
  | assign | and | or | nullish
  | compound (op : String)
  deriving DecidableEq, Repr

/-- Whether an assignment with the operator can warn for a stale value: `=`, `&&=`, `||=` and `??=` (state.dev.assignment-value-stale). -/
def AsgOp.keepsValue : AsgOp → Bool
  | .compound _ => false
  | _ => true

mutual
/-- An expression. -/
inductive Ex (P : Type) where
  | undef
  | prim (p : P)
  | ident (x : String)
  | member (o : Ex P) (k : Key P)
  /-- An array literal, or an object literal with the given keys. -/
  | lit (arr : Bool) (keys : List PKey) (vs : Args P)
  | eq (op : EqOp) (a b : Ex P)
  /-- `f(args)`, where `f` is not a member expression. -/
  | call (f : Ex P) (args : Args P)
  /-- `o.k(args)` or `o[k](args)`. -/
  | callMember (o : Ex P) (k : Key P) (args : Args P)
  /-- `o.k = v`, `o.k ??= v`, ..., `o.k += v`. -/
  | assign (op : AsgOp) (o : Ex P) (k : Key P) (v : Ex P)
  /-- `++o.k`, `--o.k`, `o.k++` or `o.k--`; `dec`: `--`; `pre`: the operator comes first. -/
  | update (dec pre : Bool) (o : Ex P) (k : Key P)
  /-- An expression that the comments immediately precede, inside another expression: `f(/* ... */ e)`. -/
  | comment (cs : List String) (e : Ex P)
/-- The property of a member expression: `.name`, `["literal"]`, `[identifier]`, or `[another expression]`. -/
inductive Key (P : Type) where
  | name (s : String)
  | literal (k : PKey)
  | identifier (x : String)
  | other (e : Ex P)
/-- The arguments of a call, or the elements of a literal; `spread`: `...e`. -/
inductive Args (P : Type) where
  | nil
  | cons (spread : Bool) (e : Ex P) (rest : Args P)
end

/-- The expression without the comments before it, which are not a node of the syntax tree. -/
def Ex.core : Ex P → Ex P
  | .comment _ e => e.core
  | e => e

/-! ### Where the code runs -/

/-- What an identifier denotes: a constant or parameter, a state variable, a prop that the `$props()` pattern declares by name, or its rest property (`taken`: the prop
  names that the pattern declares). -/
inductive Loc (P : Type) where
  | const (v : XJ P)
  | var (s : Nat)
  | prop (d : Field P)
  | rest (taken : List PKey)

/-- A function that a program can call: a method of `console`, one of the searching methods of `Array.prototype`, or a function of the environment. -/
inductive Native where
  | console (m : String)
  | search (m : Search)
  | fn (f : Nat)

/-- What ECMAScript and the host provide.
  * `global x`: the value of a global variable; `native f`: which function a value is;
  * `nullish`, `truthy`, `looseEq` (IsLooselyEqual of two primitives), `bin` (the binary operator of a compound assignment), `toKey` (ToPropertyKey), `int` (an integer Number);
  * `step dec v`: ToNumeric(v), and that value plus or, with `dec`, minus 1 (ECMA-262 13.4);
  * `console m args`: the call of a method of `console`; `search m a item from`: the method of `Array.prototype`, which gives the index that it finds (ECMA-262 23.1.3.16, 23.1.3.17, 23.1.3.20); `from` is `none` when the
    argument is absent;
  * `bool`, `num`: the values of a Boolean and of an integer Number. -/
structure JS (P : Type) where
  global : String → XJ P
  native : XJ P → Option Native
  nullish : P → Bool
  truthy : P → Bool
  looseEq : P → P → Bool
  bin : String → XJ P → XJ P → M P (XJ P)
  step : Bool → XJ P → M P (XJ P × XJ P)
  toKey : XJ P → PKey
  int : P → Option Int
  console : String → List (XJ P) → M P Unit
  search : Search → XJ P → XJ P → Option (XJ P) → M P (Option Nat)
  bool : Bool → XJ P
  num : Int → XJ P

/-- The value that a searching method returns for the index that it found: a Boolean, or a Number, `-1` if nothing was found. -/
def JS.found (J : JS P) : Search → Option Nat → XJ P
  | .includes, r => J.bool r.isSome
  | _, some i => J.num i
  | _, none => J.num (-1)

/-- Where an expression is evaluated (sec-state-dev-diagnostics). `E.dev` is development mode; `client`: not on the server; `svelte`: the code is in a component or a Svelte module, so that the
  compiler sees it; `mounted`: a component has been mounted or hydrated; `args`: the attributes that the parent passes to the instance; `hasParent`: the instance has a parent component, so it was not created by `mount` or
  `hydrate`; `scope`: the bindings; `ignores`: the codes that the `svelte-ignore` comments before the code ignore. -/
structure Ctx (P : Type) where
  E : Env P
  J : JS P
  client : Bool
  svelte : Bool
  mounted : Bool
  args : Pkg06Props06.Args P
  hasParent : Bool
  scope : List (String × Loc P)
  ignores : List String

/-- Whether the checks of compiled code are on: development mode, on the client, in a component or a Svelte module. -/
def Ctx.checks (C : Ctx P) : Bool := C.E.dev && C.client && C.svelte

/-- The binding of a name. -/
def Ctx.binding (C : Ctx P) (x : String) : Option (Loc P) := C.scope.lookup x

/-- The codes that a list of comments ignores in a component in runes mode or in a Svelte module (sec-svelteignorecodes). -/
def ignoredBy (comments : List String) : List String := (comments.filter SvelteStatic.isIgnoreComment).flatMap (SvelteStatic.Ctx.ignoreCodes true)

/-- The context of code that follows the comments. -/
def Ctx.under (C : Ctx P) (comments : List String) : Ctx P := { C with ignores := C.ignores ++ ignoredBy comments }

/-! ### Operations -/

/-- Runs an operation of a check: an exception is discarded. -/
def attempt {α : Type} (m : M P α) : M P (Option α) := fun h =>
  (m h).bind (fun r => match r with
    | .ok a h' => .ret (.ok (some a) h')
    | .err _ h' => .ret (.ok none h'))

/-- Emits the warning if the condition holds. -/
def warnIf (b : Bool) (code : String) : M P Unit := if b then warn code else M.pure ()

variable (C : Ctx P)

/-- The value of an identifier: a rest object has no value of its own here (only its members have). -/
def readIdent (x : String) : M P (XJ P) :=
  match C.binding x with
  | some (.const v) => M.pure v
  | some (.var s) => M.bind (M.getS s) (fun v => M.pure (decode v))
  | some (.prop d) => readLocal C.args d
  | some (.rest _) => M.pure .undef
  | none => M.pure (C.J.global x)

/-- The prop names that the pattern declares, if the expression is an identifier that denotes the rest property. -/
def restOf : Ex P → Option (List PKey)
  | .ident x => match C.binding x with
    | some (.rest taken) => some taken
    | _ => none
  | .comment _ e => restOf e
  | _ => none

/-- IsLooselyEqual (ECMA-262 7.2.13). -/
def looselyEqual : XJ P → XJ P → M P Bool
  | .undef, .undef => M.pure true
  | .undef, .prim q => M.pure (C.J.nullish q)
  | .prim p, .undef => M.pure (C.J.nullish p)
  | .undef, _ => M.pure false
  | _, .undef => M.pure false
  | .prim p, .prim q => M.pure (C.J.looseEq p q)
  | .prim p, y => if C.J.nullish p then M.pure false else M.bind (C.E.toPrim y) (fun q => M.pure (C.J.looseEq p q))
  | x, .prim q => if C.J.nullish q then M.pure false else M.bind (C.E.toPrim x) (fun p => M.pure (C.J.looseEq p q))
  | x, y => M.pure (xjEq C.E.O x y)

/-- The result of an equality operator applied to two values. -/
def applyEq (op : EqOp) (x y : XJ P) : M P Bool :=
  M.bind (if op.loose then looselyEqual C x y else M.pure (xjEq C.E.O x y)) (fun b => M.pure (b != op.negated))

/-- The check of an equality expression whose result is `b` (state.dev.equality-operator): the operator applied to `Unwrap(x)` and `Unwrap(y)` (sec-unwrap). -/
def eqCheck (op : EqOp) (x y : XJ P) (b : Bool) : M P Unit :=
  if C.checks then
    M.bind (attempt (fun h => applyEq C op (unwrap C.E h x) (unwrap C.E h y) h)) (fun r => warnIf (r == some (!b)) "state_proxy_equality_mismatch")
  else M.pure ()

/-- Whether an element at one of the indices unwraps to the item: `Unwrap(a[i]) === item`. A read that throws finds nothing. -/
def scan (a item : XJ P) : List Nat → M P Bool
  | [] => M.pure false
  | i :: is => M.bind (attempt (vGet C.E a (.idx i))) (fun r h =>
      if r.any (fun x => xjEq C.E.O (unwrap C.E h x) item) then M.pure true h else scan a item is h)

/-- The `fromIndex` that the check uses: the integer, or the default if it is absent, `undefined` or `null` (state.dev.equality-array-methods-range). -/
def fromIndex : Option (XJ P) → Option Int
  | some (.prim p) => if C.J.nullish p then none else C.J.int p
  | _ => none

/-- The check of a searching method that found nothing (state.dev.equality-array-methods), over the scanned indices (state.dev.equality-array-methods-range). The method is replaced
  globally when the first component is mounted, so the check does not depend on the code that calls it. -/
def searchCheck (m : Search) (a item : XJ P) (fi : Option (XJ P)) (r : Option Nat) : M P Unit :=
  if C.E.dev && C.client && C.mounted && r.isNone then
    M.bind (attempt (aLen C.E a)) (fun n => M.bind (scan C a item (scanned m (n.getD 0) (fromIndex C fi))) (fun b => warnIf b "state_proxy_equality_mismatch"))
  else M.pure ()

/-- The call of a function with `this` and its arguments. -/
def callValue (f this : XJ P) (args : List (XJ P)) : M P (XJ P) :=
  match C.J.native f with
  | some (.console m) => M.bind (C.J.console m args) (fun _ => M.pure .undef)
  | some (.search m) => M.bind (C.J.search m this (args[0]?.getD .undef) args[1]?) (fun r =>
      M.bind (searchCheck C m this (args[0]?.getD .undef) args[1]? r) (fun _ => M.pure (C.J.found m r)))
  | some (.fn i) => C.E.fns i this args
  | none => M.throw .typeError

/-- The callee of a call, as the definition of a console call sees it (sec-state-dev-console). -/
def calleeOf (o : Ex P) (k : Key P) : Callee := match o.core, k with
  | .ident o, .name n => .member o (.dot n)
  | .ident o, .identifier n => .member o (.computedIdent n)
  | .ident o, _ => .member o .other
  | _, _ => .other

/-- The check of a call (state.dev.console-log), before the call. -/
def consoleWarn (c : Callee) (args : List (XJ P)) : M P Unit :=
  warnIf (C.checks && isConsoleCall (fun x => (C.binding x).isSome) c && args.any (isStateProxy C.E)) "console_log_state"

/-- Whether a logical assignment assigns nothing, for the old value. -/
def short (op : AsgOp) (old : XJ P) : Bool :=
  let nullish := match old with | .undef => true | .prim p => C.J.nullish p | _ => false
  let truthy := match old with | .undef => false | .prim p => C.J.truthy p | _ => true
  match op with
  | .and => !truthy
  | .or => truthy
  | .nullish => !nullish
  | _ => false

/-- The assignment expression after its object and key are evaluated (ECMA-262 13.15.2), without a check; `rhs` evaluates the right operand. The value of `=`, and of a logical assignment that assigns, is the right operand, not
  the value that the property gets (state.proxy.set-assignment-value). -/
def assignTo (op : AsgOp) (o : XJ P) (k : PKey) (rhs : M P (XJ P)) : M P (XJ P) :=
  match op with
  | .assign => M.bind rhs (fun v => M.bind (putMember C.E o k v) (fun _ => M.pure v))
  | .compound f => M.bind (getMember C.E o k) (fun old => M.bind rhs (fun v => M.bind (C.J.bin f old v) (fun w => M.bind (putMember C.E o k w) (fun _ => M.pure w))))
  | op => M.bind (getMember C.E o k) (fun old => if short C op old then M.pure old else M.bind rhs (fun v => M.bind (putMember C.E o k v) (fun _ => M.pure v)))

/-- The evaluation of `++` and `--` after the object and the key are evaluated (ECMA-262 13.4.2 to 13.4.5): the value is the new one if the operator comes first, and the old one, as a number, otherwise. -/
def updateTo (dec pre : Bool) (o : XJ P) (k : PKey) : M P (XJ P) :=
  M.bind (getMember C.E o k) (fun old => M.bind (C.J.step dec old) (fun p => M.bind (putMember C.E o k p.2) (fun _ => M.pure (if pre then p.2 else p.1))))

/-- The check of an assignment expression whose value `v` is used (state.dev.assignment-value-stale): the property is read after the assignment, untracked. -/
def staleCheck (used : Bool) (op : AsgOp) (o : XJ P) (k : PKey) (v : XJ P) : M P Unit :=
  if C.checks && used && op.keepsValue then
    M.bind (attempt (untrack (getMember C.E o k))) (fun r => warnIf (r.any (fun w => isStateProxy C.E w && !xjEq C.E.O v w)) "assignment_value_stale")
  else M.pure ()

/-- The innermost object of a member chain, if it is an identifier, and the properties of the chain. -/
def chainOf : Ex P → Option (String × List (Key P))
  | .ident x => some (x, [])
  | .member o k => (chainOf o).map (fun (x, ks) => (x, ks ++ [k]))
  | .comment _ e => chainOf e
  | _ => none

/-- The property key of a property that the compiler can check: `.name`, a literal, or an identifier (props.mutate.warning). -/
def staticKey : Key P → Option (M P PKey)
  | .name s => some (M.pure (.str s))
  | .literal k => some (M.pure k)
  | .identifier x => some (M.bind (readIdent C x) (fun v => M.pure (C.J.toKey v)))
  | .other _ => none

/-- The property keys of a chain, or nothing if the compiler cannot check one of them. -/
def staticKeys : List (Key P) → Option (M P (List PKey))
  | [] => some (M.pure [])
  | k :: ks => match staticKey C k, staticKeys ks with
    | some m, some ms => some (M.bind m (fun a => M.bind ms (fun as => M.pure (a :: as))))
    | _, _ => none

/-- The check of a mutation `o.k = ...`, `o.k += ...` or `o.k++` (state.dev.ownership-mutation): the innermost object of the chain is a prop that the pattern declares by name, which is looked up by its prop name; the prop is not bound or
  unset; the instance has a parent component; and every value of the chain, from the value of the prop in the props object, is a state proxy. -/
def ownCheck (o : Ex P) (k : Key P) : M P Unit :=
  match chainOf o with
  | none => M.pure ()
  | some (x, ks) => match C.binding x, staticKeys C ks, staticKey C k with
    | some (.prop d), some keys, some _ =>
      if C.checks && !C.ignores.contains "ownership_invalid_mutation" && C.hasParent && !boundOrUnset C.args d.key then
        M.bind (attempt (M.bind keys (fun ks => M.bind (propGet C.args d.key) (fun v => follow C.E v ks)))) (fun b => warnIf (b == some true) "ownership_invalid_mutation")
      else M.pure ()
    | _, _, _ => M.pure ()

/-! ### Evaluation -/

/-- The elements of an array that is spread (ECMA-262 13.3.8.1, for an array). -/
def readRange (a : XJ P) : List Nat → M P (List (XJ P))
  | [] => M.pure []
  | i :: is => M.bind (vGet C.E a (.idx i)) (fun x => M.bind (readRange a is) (fun xs => M.pure (x :: xs)))

mutual
/-- The evaluation of an expression with the checks of development mode; `used` tells whether its value is used: it is not the expression of an expression statement
  (state.dev.assignment-value-stale). -/
def eval (C : Ctx P) (used : Bool) : Ex P → M P (XJ P)
  | .undef => M.pure .undef
  | .prim p => M.pure (.prim p)
  | .ident x => readIdent C x
  | .member o k => match restOf C o with
    | some taken => M.bind (evalKey C k) (fun k => if taken.contains k then M.pure .undef else propGet C.args k)
    | none => M.bind (eval C true o) (fun o => M.bind (evalKey C k) (fun k => getMember C.E o k))
  | .lit arr keys vs => M.bind (evalArgs C vs) (fun l => allocObj (.ord arr ((if arr then (List.range l.length).map PKey.idx else keys).zip l) (if arr then l.length else 0)))
  | .eq op a b => M.bind (eval C true a) (fun x => M.bind (eval C true b) (fun y => M.bind (applyEq C op x y) (fun r =>
      M.bind (eqCheck C op x y r) (fun _ => M.pure (C.J.bool r)))))
  | .call f args => M.bind (eval C true f) (fun f => M.bind (evalArgs C args) (fun l =>
      M.bind (consoleWarn C (.ident "") l) (fun _ => callValue C f .undef l)))
  | .callMember o k args => M.bind (eval C true o) (fun a => M.bind (evalKey C k) (fun key => M.bind (getMember C.E a key) (fun f => M.bind (evalArgs C args) (fun l =>
      M.bind (consoleWarn C (calleeOf o k) l) (fun _ => callValue C f a l)))))
  | .assign op o k v => M.bind (eval C true o) (fun a => M.bind (evalKey C k) (fun key => M.bind (assignTo C op a key (eval C true v)) (fun w =>
      M.bind (staleCheck C used op a key w) (fun _ => M.bind (ownCheck C o k) (fun _ => M.pure w)))))
  | .update dec pre o k => M.bind (eval C true o) (fun a => M.bind (evalKey C k) (fun key => M.bind (updateTo C dec pre a key) (fun w =>
      M.bind (ownCheck C o k) (fun _ => M.pure w))))
  | .comment cs e => eval (C.under cs) used e
/-- The property key of a member expression. -/
def evalKey (C : Ctx P) : Key P → M P PKey
  | .name s => M.pure (.str s)
  | .literal k => M.pure k
  | .identifier x => M.bind (readIdent C x) (fun v => M.pure (C.J.toKey v))
  | .other e => M.bind (eval C true e) (fun v => M.pure (C.J.toKey v))
/-- The list of the arguments. -/
def evalArgs (C : Ctx P) : Args P → M P (List (XJ P))
  | .nil => M.pure []
  | .cons spread e rest => M.bind (eval C true e) (fun v =>
      M.bind (if spread then M.bind (aLen C.E v) (fun n => readRange C v (List.range n)) else M.pure [v]) (fun l => M.bind (evalArgs C rest) (fun ls => M.pure (l ++ ls))))
end

/-! ### Statements, comments, child components -/

/-- An expression statement, or the declaration of a constant; `comments`: the comments before it. -/
inductive Stmt (P : Type) where
  | expr (comments : List String) (e : Ex P)
  | const (comments : List String) (x : String) (e : Ex P)

/-- The evaluation of a list of statements; it gives the scope at the end. -/
def exec : Ctx P → List (Stmt P) → M P (List (String × Loc P))
  | C, [] => M.pure C.scope
  | C, .expr cs e :: l => M.bind (eval (C.under cs) false e) (fun _ => exec C l)
  | C, .const cs x e :: l => M.bind (eval (C.under cs) true e) (fun v => exec { C with scope := (x, .const v) :: C.scope } l)

/-- What a component passes to a child component with `bind:name={...}`: an expression, or a function binding `{get, set}`. -/
inductive BindVal (P : Type) where
  | expr (e : Ex P)
  | fns (get : M P (XJ P)) (set : XJ P → M P Unit)

/-- The check of a `bind:` directive when the child component is created (state.dev.ownership-binding): the innermost object of the bound expression is a prop that the pattern declares by name, in shorthand form (whether the
  warning is emitted for a renamed prop is implementation-defined); the prop is not bound or unset; the instance has a parent component; and the value of the whole expression is a state proxy. -/
def bindCheck : BindVal P → M P Unit
  | .fns _ _ => M.pure ()
  | .expr e => match chainOf e with
    | none => M.pure ()
    | some (x, _) => match C.binding x with
      | some (.prop d) =>
        if C.checks && !C.ignores.contains "ownership_invalid_binding" && C.hasParent && decide (d.key = d.name) && !boundOrUnset C.args d.key then
          M.bind (attempt (eval C true e)) (fun v => warnIf (v.any (isStateProxy C.E)) "ownership_invalid_binding")
        else M.pure ()
      | _ => M.pure ()

/-- What the setter of `bind:name={e}` does with a value: the assignment that the directive performs, which has no check (state.dev.assignment-value-stale-statement), for a member expression. -/
def bindSet : Ex P → XJ P → M P Unit
  | .member o k, v => M.bind (eval C true o) (fun a => M.bind (evalKey C k) (fun k => putMember C.E a k v))
  | .ident x, v => match C.binding x with
    | some (.var s) => M.bind (setVarX C.E s false v) (fun _ => M.pure ())
    | some (.prop d) => writeLocal C.E C.args d v
    | _ => M.pure ()
  | .comment _ e, v => bindSet e v
  | _, _ => M.pure ()

/-- The creation of a child component with a `bind:` directive, after the comments: the check, then the attribute that the child gets, which has a setter. -/
def bindAttribute (comments : List String) (b : BindVal P) : M P (Arg P) :=
  M.bind (bindCheck (C.under comments) b) (fun _ => M.pure (match b with
    | .expr e => .bind false (eval C true e) (bindSet C e)
    | .fns get set => .bind false get set))

/-! ### The global variables with the names of runes -/

/-- The names for which the runtime defines an accessor (state.rune.outside-svelte). -/
def runeNames : List String := ["$state", "$derived", "$effect", "$inspect", "$props", "$bindable"]

/-- A property of the global object, with its value (`none` is `undefined`): a data property, or the accessor property that the runtime defines for a rune name. -/
inductive Slot (V : Type) where
  | data (v : Option V)
  | accessor (v : Option V)

/-- The properties of the global object. -/
abbrev World (V : Type) := List (String × Slot V)

/-- What code that is not compiled by Svelte does with a global variable, and the load of the `svelte` module (`on`: in development mode, on the client). An assigned value `none` is `undefined`. -/
inductive Step (V : Type) where
  | load (on : Bool)
  | assign (x : String) (v : Option V)
  | read (x : String)

/-- The result of reading a global variable: its value, a `ReferenceError`, or the runtime error of Svelte with its code. -/
inductive Got (V : Type) where
  | value (v : Option V)
  | referenceError
  | runtimeError (code : String)
  deriving DecidableEq, Repr

variable {V : Type}

/-- Defines the property. -/
def World.define (w : World V) (x : String) (s : Slot V) : World V := (x, s) :: w

/-- The value of a property. -/
def Slot.val : Slot V → Option V
  | .data v => v
  | .accessor v => v

/-- The load of the module defines an accessor for each rune name, which keeps the value that the property had. (svelte 5.59.2 leaves a name that is already a property of the global object as it is. This is
  observable only if the program assigned the name before the load and its last assignment is one of `undefined`.) -/
def World.load (w : World V) : World V := runeNames.foldl (fun w x => w.define x (.accessor ((w.lookup x).bind Slot.val))) w

/-- An assignment to a global variable (a property of the global object): the setter of an accessor keeps the value. -/
def World.assign (w : World V) (x : String) (v : Option V) : World V :=
  w.define x (match w.lookup x with | some (.accessor _) => .accessor v | _ => .data v)

/-- A read of a global variable: the getter of an accessor throws while its value is `undefined`. -/
def World.read (w : World V) (x : String) : Got V :=
  match w.lookup x with
  | some (.data v) => .value v
  | some (.accessor (some v)) => .value (some v)
  | some (.accessor none) => .runtimeError "rune_outside_svelte"
  | none => .referenceError

/-- One step. -/
def World.step (w : World V) : Step V → World V
  | .load on => if on then w.load else w
  | .assign x v => w.assign x v
  | .read _ => w

/-- The global object after a list of steps. -/
def World.after (w : World V) (l : List (Step V)) : World V := l.foldl World.step w

/-- The results of the reads of a list of steps, in order. -/
def World.reads : World V → List (Step V) → List (Got V)
  | _, [] => []
  | w, .read x :: l => w.read x :: World.reads w l
  | w, s :: l => World.reads (w.step s) l

end SvelteReactivity.Pkg04State13
