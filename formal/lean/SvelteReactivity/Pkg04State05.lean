/-
  Annex D.1, package 04-state-05 (sec-state-runtime-client, sec-state-equality, sec-state-raw): state
  variables as programs use them, over the machine with state proxies of `StateExt*.lean`.

  * `setSrc`: Set (sec-set, sec-internalset) with StrictEquals against the value that the source has,
    also when no Set has written the source yet. `StateExt.M.setS` compares the first write with
    the initial value structurally, which differs for `NaN` and for `-0`.
  * `setVarX`: the assignment of a state variable (state.decl.write), which returns the value that
    it stores (state.decl.assignment-value); `psetX`: StateProxySet with `setSrc`.
  * `Slots`, `X`: the bindings of the variables. A slot is `none` until InitializeStateDeclarator has
    run (state.decl.var-hoisting); a call of a function has slots of its own.
  * `Pat`, `destr`: the destructuring algorithms of ECMA-262, with the operation that a name performs
    as a parameter (sec-initializestatedeclarator step 4, state.decl.destructuring-assignment).
  * `Ex`, `evalF`: expressions with state variables: `=`, `+=`, `&&=`, `||=`, `??=`, `++`, `--`,
    destructuring, `for` heads, declarations, calls, and reads and writes of properties of proxies and
    of ordinary objects.

  ECMAScript is an oracle (`JS`): ToBoolean, ToNumeric, the binary operators, the iteration of
  `for`-`in` and `for`-`of`, and the reads of a destructuring pattern are parameters.

  Simplifications: the temporal dead zone of `let` and `const` is not modelled (every slot reads as
  one of `var`); a write to a variable that has no source throws a `TypeError`; functions have no
  parameters; a function that is declared in another function (`Prog.inner`) is called by that
  function only, and has no variables of its own; an object outside the runtime (`XJ.ext`) is not written; the function of a derived
  that is evaluated by a read outside reactions is `Ex.derived`.

  Clause references: sec-initializestatedeclarator, sec-initializestatevariable, sec-state-equality,
  sec-state-raw, sec-stateproxyset, sec-checkmutation, sec-set, sec-internalset, sec-get.
-/
import SvelteReactivity.Rows46GapTop
import SvelteReactivity.Rows46GapDefine

namespace SvelteReactivity.Pkg04State05

open SvelteReactivity SvelteReactivity.StateExt

variable {P : Type} [DecidableEq P]

/-! ### Set, and the assignment of a state variable -/

/-- Set(s, v) without CheckMutation (sec-set, sec-internalset): the value that the source has now
  (`M.resolve`) is compared with `v` by [[Equals]], StrictEquals for state (state.equality.strict); when
  they are equal nothing is written. -/
def setSrc (O : POracle P) (s : Nat) (v : SV P) : M P Unit := fun h =>
  .peek s (fun cur =>
    if s < h.nsrc ∧ svEq O v (M.resolve h s cur) = false then .set s v (.ret (.ok () h))
    else .ret (.ok () h))

variable (E : Env P)

/-- What a state variable stores for a value: CreateStateProxy(v) for `$state`, `v` for `$state.raw`
  (state.decl.write, state.raw.no-proxy). -/
def conv (raw : Bool) (v : XJ P) : M P (XJ P) := if raw then M.pure v else proxify E v

/-- The assignment of `v` to the state variable with the source `s` (state.decl.write). Its result is
  the value that it gave to Set (state.decl.assignment-value). -/
def setVarX (s : Nat) (raw : Bool) (v : XJ P) : M P (XJ P) :=
  M.bind (checkMutation s) (fun _ => M.bind (conv E raw v) (fun pv =>
    M.bind (setSrc E.O s (.js pv)) (fun _ => M.pure pv)))

/-! ### Properties: state proxies and ordinary objects -/

/-- The call of the setter of the target for the key, if it has one (step 13 of sec-stateproxyset). -/
def callSetter (i : Nat) (r : PR P) (k : PKey) (v : XJ P) (os : List (HObj P)) : M P Unit :=
  match tGop E os r.target k with
  | some (.acc _ (some f) _ _) => M.bind (E.fns f (.prx i) [v]) (fun _ => M.pure ())
  | _ => M.pure ()

/-- Steps 6.b to 11 of StateProxySet (sec-stateproxyset) for a key with the source `s`; the source is
  written by `setSrc`. -/
def psetHit (i : Nat) (r : PR P) (k : PKey) (s : Nat) (v : XJ P) : M P Unit :=
  M.bind (M.peekS s) (fun old => M.bind (proxify E v) (fun pv => M.bind (setSrc E.O s (.js pv)) (fun _ =>
    M.bind M.getH (fun h =>
      M.bind (callSetter E i r k v h.objs) (fun _ =>
      if old = .missing then M.bind M.getH (fun h => match prxAt h i with
        | some r' => M.bind (extendLen E r' k) (fun _ => bumpVersion r')
        | none => M.pure ())
      else M.pure ())))))

/-- StateProxySet (sec-stateproxyset). A key without a source, whose new source holds `undefined`, and
  the `length` of an array are those of `pset`. -/
def psetX (i : Nat) (k : PKey) (v : XJ P) : M P Unit := fun h =>
  match prxAt h i with
  | none => M.pure () h
  | some r =>
    match srcOf r.sources k with
    | none => pset E i k v h
    | some s =>
      if r.isArray = true ∧ k = PKey.length then pset E i k v h
      else M.bind (checkMutation r.version) (fun _ => psetHit E i r k s v) h

/-- [[Set]] of a state proxy: the trap and the invariant of ECMA-262 10.5.9 (`proxySet`). -/
def proxySetX (i : Nat) (k : PKey) (v : XJ P) : M P Unit :=
  M.bind (psetX E i k v) (fun _ => M.bind M.getH (fun h => match prxAt h i with
    | some r => if E.inv.set (tGop E h.objs r.target k) v then M.pure () else M.throw .typeError
    | none => M.pure ()))

/-- Replaces the value of a key in a list of properties, or appends it (OrdinarySet, ECMA-262 10.1.9). -/
def putKey (l : List (PKey × XJ P)) (k : PKey) (v : XJ P) : List (PKey × XJ P) :=
  match l with
  | [] => [(k, v)]
  | (k', w) :: l => if k' = k then (k, v) :: l else (k', w) :: putKey l k v

/-- The object after the assignment of a property of an ordinary object or array (OrdinarySet, and
  ArraySetLength for an index at or beyond the length). -/
def ordSet (o : HObj P) (k : PKey) (v : XJ P) : HObj P :=
  match o with
  | .ord arr props len =>
    if arr = true ∧ k = PKey.length then
      match v with
      | .prim p => .ord arr (props.filter (fun q => match q.1 with | .idx n => decide (n < E.O.toU32 p) | _ => true)) (E.O.toU32 p)
      | _ => o
    else .ord arr (putKey props k v) (match k with | .idx n => max len (n + 1) | _ => len)
  | o => o

/-- The assignment of a property of an ordinary object, which is outside the runtime: it reads and
  writes no source (state.raw.mutation-not-reactive). -/
def objSet (i : Nat) (k : PKey) (v : XJ P) : M P Unit := fun h =>
  match h.objs[i]? with
  | some o => .ret (.ok () { h with objs := lset h.objs i (ordSet E o k v) })
  | none => .ret (.ok () h)

/-- [[Set]] of a value (state proxies and the ordinary objects of the program). -/
def setVal (o : XJ P) (k : PKey) (v : XJ P) : M P Unit :=
  match proxyOf E o with
  | some i => proxySetX E i k v
  | none => match o with
    | .ho i => objSet E i k v
    | _ => M.pure ()

/-- The object after `delete` of a property of an ordinary object or array (OrdinaryDelete, ECMA-262
  10.1.10); `length` cannot be deleted. -/
def ordDel (o : HObj P) (k : PKey) : HObj P :=
  match o with
  | .ord arr props len => if arr = true ∧ k = PKey.length then o else .ord arr (props.filter (fun q => decide (q.1 ≠ k))) len
  | o => o

/-- `delete` of a property of an ordinary object: it reads and writes no source
  (state.raw.mutation-not-reactive). -/
def objDel (i : Nat) (k : PKey) : M P Unit := fun h =>
  match h.objs[i]? with
  | some o => .ret (.ok () { h with objs := lset h.objs i (ordDel o k) })
  | none => .ret (.ok () h)

/-- [[Delete]] of a value (state proxies and the ordinary objects of the program). -/
def delVal (o : XJ P) (k : PKey) : M P Unit :=
  match proxyOf E o with
  | some i => pdelete E i k
  | none => match o with
    | .ho i => objDel i k
    | _ => M.pure ()

/-- `o.push(v)` (ECMA-262 23.1.3.23) with one argument: LengthOfArrayLike, [[Set]] of the index and of
  `length`; the result is the new length. -/
def pushVal (o v : XJ P) : M P (XJ P) :=
  M.bind (vGet E o PKey.length) (fun l =>
    let n := match l with | .prim p => E.O.toU32 p | _ => 0
    M.bind (setVal E o (.idx n) v) (fun _ =>
      M.bind (setVal E o PKey.length (.prim (E.O.ofNat (n + 1)))) (fun _ => M.pure (.prim (E.O.ofNat (n + 1))))))

/-! ### Variables -/

/-- A state variable: of the script or module (`g`), or of the running function (`l`). -/
inductive Nm where
  | g (n : Nat)
  | l (n : Nat)
  deriving DecidableEq, Repr

/-- The bindings: the source of each variable, `none` before InitializeStateDeclarator has run for it
  (sec-initializestatevariable step 3, state.decl.var-hoisting). -/
structure Slots where
  glob : Nat → Option Nat
  loc : Nat → Option Nat

/-- The source of a variable. -/
def Slots.at (e : Slots) : Nm → Option Nat
  | .g n => e.glob n
  | .l n => e.loc n

/-- Bind x to s (step 3 of sec-initializestatevariable). -/
def Slots.put (e : Slots) (x : Nm) (s : Nat) : Slots :=
  match x with
  | .g n => { e with glob := fset e.glob n (some s) }
  | .l n => { e with loc := fset e.loc n (some s) }

/-- No variable has a source: hoisting (ECMA-262 VariableStatement). -/
def Slots.none : Slots := ⟨fun _ => Option.none, fun _ => Option.none⟩

/-- An operation of a program: it may bind variables, and the bindings survive an exception. -/
abbrev X (P α : Type) : Type := Slots → H P → Prg (SV P) (Res P α × Slots)

namespace X
variable {α β : Type}

def pure (a : α) : X P α := fun e h => .ret (.ok a h, e)

def throw (x : Err) : X P α := fun e h => .ret (.err x h, e)

/-- Sequencing: an exception ends the sequence. -/
def bind (m : X P α) (f : α → X P β) : X P β := fun e h =>
  (m e h).bind (fun r => match r with
    | (.ok a h', e') => f a e' h'
    | (.err x h', e') => .ret (.err x h', e'))

/-- An operation of the runtime. -/
def lift (m : M P α) : X P α := fun e h => (m h).bind (fun r => .ret (r, e))

end X

/-- A read of a variable (state.decl.read, state.decl.var-hoisting): Get of its source, `undefined` if it
  has none. -/
def readVar (x : Nm) : X P (XJ P) := fun e =>
  match e.at x with
  | some s => X.lift (getVar s) e
  | none => X.pure .undef e

/-- The assignment of a variable (state.decl.write); `raw` tells whether it is a raw state variable. -/
def putVar (raw : Nm → Bool) (x : Nm) (v : XJ P) : X P (XJ P) := fun e =>
  match e.at x with
  | some s => X.lift (setVarX E s (raw x) v) e
  | none => X.throw .typeError e

/-- InitializeStateVariable (sec-initializestatevariable): a new source, bound to the name. -/
def initVar (raw : Nm → Bool) (x : Nm) (v : XJ P) : X P Unit := fun e h =>
  (stateVar E (raw x) v h).bind (fun r => match r with
    | .ok s h' => .ret (.ok () h', e.put x s)
    | .err y h' => .ret (.err y h', e))

/-! ### Destructuring -/

/-- A destructuring pattern. `take f p q`: read `f v` from the value `v` that is destructured (the value
  of a property, the next element of the iteration, the rest object, or the value or its
  default), destructure it by `p`, and continue with `q` on `v`. -/
inductive Pat (P : Type) where
  | var (x : Nm)
  | take (f : XJ P → M P (XJ P)) (p q : Pat P)
  | done

/-- The names of a pattern, from left to right (ECMA-262 BoundNames). -/
def Pat.names : Pat P → List Nm
  | .var x => [x]
  | .take _ p q => p.names ++ q.names
  | .done => []

/-- BindingInitialization and DestructuringAssignmentEvaluation (ECMA-262 8.6.2, 13.15.5) of a pattern,
  where `put x w` is what the name `x` does with its value `w` (sec-initializestatedeclarator step
  4). -/
def destr (put : Nm → XJ P → X P Unit) : Pat P → XJ P → X P Unit
  | .var x, v => put x v
  | .take f p q, v => X.bind (X.lift (f v)) (fun w => X.bind (destr put p w) (fun _ => destr put q v))
  | .done, _ => X.pure ()

/-! ### Expressions -/

/-- The operations of ECMA-262 on values: whether a primitive converts to `true` and whether it is
  `null`; the binary operators and ToNumeric, which may call user code; a numeric value plus or minus
  one; what a program prints; the value that a handler sees for an exception. -/
structure JS (P : Type) where
  truthy : P → Bool
  isNull : P → Bool
  bin : String → XJ P → XJ P → M P (XJ P)
  numeric : XJ P → M P (XJ P)
  step : Bool → XJ P → XJ P
  print : XJ P → M P Unit
  thrown : Err → XJ P

/-- ToBoolean (ECMA-262 7.1.2): objects are truthy. -/
def JS.truthyJ (J : JS P) : XJ P → Bool
  | .undef => false
  | .prim p => J.truthy p
  | _ => true

/-- Whether a value is `undefined` or `null`. -/
def JS.nullishJ (J : JS P) : XJ P → Bool
  | .undef => true
  | .prim p => J.isNull p
  | _ => false

/-- The logical assignment operators. -/
inductive LOp where
  | and | or | nullish
  deriving DecidableEq, Repr

/-- Whether `v op right` evaluates `right` (state.decl.logical-assignment). -/
def LOp.takes (J : JS P) : LOp → XJ P → Bool
  | .and, v => J.truthyJ v
  | .or, v => !J.truthyJ v
  | .nullish, v => J.nullishJ v

/-- The iteration of a `for`-`in` or `for`-`of` statement: from the value of its expression, the value
  of the `i`-th iteration, or `none` at the end (ECMA-262 14.7.5). -/
abbrev Iter (P : Type) : Type := XJ P → M P (Nat → M P (Option (XJ P)))

/-- Expressions and statements of a program with state variables. A statement is an expression whose
  value is not used. `host m` is any expression without state variables (a literal). -/
inductive Ex (P : Type) where
  | host (m : M P (XJ P))
  | read (x : Nm)
  | prop (e : Ex P) (k : PKey)
  | setProp (e : Ex P) (k : PKey) (r : Ex P)
  | delProp (e : Ex P) (k : PKey)
  | push (e r : Ex P)
  | asg (x : Nm) (r : Ex P)
  | comp (x : Nm) (op : String) (r : Ex P)
  | logic (x : Nm) (op : LOp) (r : Ex P)
  | upd (x : Nm) (inc pre : Bool)
  | asgPat (p : Pat P) (r : Ex P)
  | decl (x : Nm) (r : Ex P)
  | decl0 (x : Nm)
  | declPat (p : Pat P) (r : Ex P)
  | forHead (p : Pat P) (it : Iter P) (r body : Ex P)
  | seq (a b : Ex P)
  | ite (c a b : Ex P)
  | bin (op : String) (a b : Ex P)
  | call (f : Nat)
  | print (e : Ex P)
  | derived (e : Ex P)
  | untrack (e : Ex P)
  | attempt (e : Ex P)

/-- The static part of a program: its ECMAScript, which variables are raw, the bodies of its functions,
  which of them are declared in the function that calls them (they use the variables of that call),
  and a bound on the iterations of a loop. -/
structure Prog (P : Type) where
  js : JS P
  raw : Nm → Bool
  fns : Nat → Ex P
  inner : Nat → Bool
  limit : Nat

/-- The iterations of a `for` statement from the `i`-th: `step w` assigns the value `w` to the target of
  the head and runs the body (state.decl.for-head). -/
def loop (step : XJ P → X P Unit) (nx : Nat → M P (Option (XJ P))) : Nat → Nat → X P Unit
  | 0, _ => X.throw .rangeError
  | n + 1, i => X.bind (X.lift (nx i)) (fun o => match o with
      | none => X.pure ()
      | some w => X.bind (step w) (fun _ => loop step nx n (i + 1)))

/-- The result of an operation with another memory. -/
def onMem {α : Type} (f : H P → H P) : Res P α → Res P α
  | .ok a h => .ok a (f h)
  | .err x h => .err x (f h)

variable (C : Prog P)

/-- The bindings in which the body of the function `f` runs when it is called from `e`. -/
def Prog.enter (f : Nat) (e : Slots) : Slots := if C.inner f then e else { e with loc := fun _ => none }

/-- The bindings of the caller after the call, where `e'` are those at the end of the body. -/
def Prog.leave (f : Nat) (e e' : Slots) : Slots := if C.inner f then e' else { e' with loc := e.loc }

/-- The evaluation of an expression; `callF` calls a function. -/
def evalF (callF : Nat → X P (XJ P)) : Ex P → X P (XJ P)
  | .host m => X.lift m
  | .read x => readVar x
  | .prop e k => X.bind (evalF callF e) (fun o => X.lift (vGet E o k))
  | .setProp e k r => X.bind (evalF callF e) (fun o => X.bind (evalF callF r) (fun v =>
      X.bind (X.lift (setVal E o k v)) (fun _ => X.pure v)))
  | .delProp e k => X.bind (evalF callF e) (fun o => X.bind (X.lift (delVal E o k)) (fun _ => X.pure .undef))
  | .push e r => X.bind (evalF callF e) (fun o => X.bind (evalF callF r) (fun v => X.lift (pushVal E o v)))
  | .asg x r => X.bind (evalF callF r) (fun v => putVar E C.raw x v)
  | .comp x op r => X.bind (readVar x) (fun a => X.bind (evalF callF r) (fun b =>
      X.bind (X.lift (C.js.bin op a b)) (fun v => putVar E C.raw x v)))
  | .logic x op r => X.bind (readVar x) (fun a =>
      if op.takes C.js a then X.bind (evalF callF r) (fun v => putVar E C.raw x v) else putVar E C.raw x a)
  | .upd x inc pre => X.bind (readVar x) (fun a => X.bind (X.lift (C.js.numeric a)) (fun n =>
      X.bind (putVar E C.raw x (C.js.step inc n)) (fun v => X.pure (if pre then v else n))))
  | .asgPat p r => X.bind (evalF callF r) (fun v =>
      X.bind (destr (fun x w => X.bind (putVar E C.raw x w) (fun _ => X.pure ())) p v) (fun _ => X.pure v))
  | .decl x r => X.bind (evalF callF r) (fun v => X.bind (initVar E C.raw x v) (fun _ => X.pure .undef))
  | .decl0 x => X.bind (initVar E C.raw x .undef) (fun _ => X.pure .undef)
  | .declPat p r => X.bind (evalF callF r) (fun v => X.bind (destr (initVar E C.raw) p v) (fun _ => X.pure .undef))
  | .forHead p it r body => X.bind (evalF callF r) (fun o => X.bind (X.lift (it o)) (fun nx =>
      X.bind (loop (fun w => X.bind (destr (fun x w => X.bind (putVar E C.raw x w) (fun _ => X.pure ())) p w) (fun _ => X.bind (evalF callF body) (fun _ => X.pure ())))
        nx C.limit 0) (fun _ => X.pure .undef)))
  | .seq a b => X.bind (evalF callF a) (fun _ => evalF callF b)
  | .ite c a b => X.bind (evalF callF c) (fun v => if C.js.truthyJ v then evalF callF a else evalF callF b)
  | .bin op a b => X.bind (evalF callF a) (fun v => X.bind (evalF callF b) (fun w => X.lift (C.js.bin op v w)))
  | .call f => callF f
  | .print e => X.bind (evalF callF e) (fun v => X.bind (X.lift (C.js.print v)) (fun _ => X.pure .undef))
  | .derived e => fun sl h =>
    (evalF callF e sl (startRun .derived h)).bind (fun r =>
      .ret (onMem (fun m => { m with rx := h.rx, untrack := h.untrack, owned := h.owned }) r.1, r.2))
  | .untrack e => fun sl h =>
    (evalF callF e sl { h with untrack := true }).bind (fun r =>
      .ret (onMem (fun m => { m with untrack := h.untrack }) r.1, r.2))
  | .attempt e => fun sl h =>
    (evalF callF e sl h).bind (fun r => match r with
      | (.ok v h', e') => .ret (.ok v h', e')
      | (.err x h', e') => .ret (.ok (C.js.thrown x) h', e'))

/-- The call of a function at depth `n` of the stack: its body with slots of its own, none of which
  has a source yet (state.decl.var-hoisting, last sentence). A function that is declared in the running
  function uses the variables of that function. -/
def callN : Nat → Nat → X P (XJ P)
  | 0, _ => X.throw .rangeError
  | n + 1, f => fun e h =>
    (evalF E C (callN n) (C.fns f) (C.enter f e) h).bind (fun r => .ret (r.1, C.leave f e r.2))

/-- The evaluation of an expression with a call stack of depth `n`. -/
def eval (n : Nat) (e : Ex P) : X P (XJ P) := evalF E C (callN E C n) e

/-- A program from given bindings as the body of a reaction or of an event handler. -/
def toM {α : Type} (m : X P α) (sl : Slots) : M P Unit := fun h =>
  (m sl h).bind (fun r => .ret (match r.1 with | .ok _ h' => .ok () h' | .err x h' => .err x h'))

end SvelteReactivity.Pkg04State05
