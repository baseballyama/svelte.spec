/-
  Annex D.1, package 04-state-06 (sec-state-unsafe-mutation, sec-state-modules, sec-state-passing):
  programs that declare, pass and write state, over the machine with state proxies of `StateExt*.lean`.

  * `Tm`, `evalT`: expressions with state variables, functions with a parameter (closures), objects with
    accessors, methods and state fields, reads and writes of properties, `untrack`, `$derived.by`, and
    `try`/`catch`. A state variable is a binding to a source (`LV.ref`), so a reference to it evaluates to
    the current value, also when it is an argument (sec-state-passing).
  * `Dl`, `evalDs`: the statements of a Svelte module or of an instance script (sec-state-modules).
  * `Mode`, `runesFlag`, `kindIn`: the runes flag of the reaction that runs, and the mode of CheckMutation
    (sec-checkmutation step 3, state.unsafe-mutation.mode); `checkMutationM` is CheckMutation with the flag as
    the specification writes it.
  * `Place`: the reactions that evaluate the expressions of a template (state.unsafe-mutation.template).
  * `beginRun`: the start of a run with a number that no proxy of the memory has as its creator, so that
    evaluations of deriveds can be nested in a run.

  Set and StateProxySet are those of the package 04-state-05 (`setVarX`, `setVal`, `delVal`, `pushVal`).

  Simplifications: a function or an object with accessors is not stored in state (a `TypeError` in the
  model); a derived is evaluated at each read, without its cache; an object outside the runtime is not
  written; the depth of the evaluation is bounded, with a `RangeError` at the bound.

  Clause references: sec-state-unsafe-mutation, sec-checkmutation, sec-reactivity-owned-sources,
  sec-state-modules, sec-state-modules-runtime, sec-state-passing, sec-initializestatevariable, sec-untrack,
  sec-updatereaction.
-/
import SvelteReactivity.Pkg04State05

namespace SvelteReactivity.Pkg04State06

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State05

/-! ### Modes and CheckMutation -/

/-- The mode of a component (sec-mode). -/
inductive Mode where
  | runes | legacy
  deriving DecidableEq, Repr

/-- The runes flag while a reaction runs (sec-checkmutation step 3): `loaded` tells whether a legacy-mode
  component is loaded in the application, and `c` is the mode of the component whose initialization created
  the reaction, `none` for a reaction created outside the initialization of every component. -/
def runesFlag (loaded : Bool) (c : Option Mode) : Bool := !loaded || decide (c = some .runes)

/-- The kind that CheckMutation sees for a reaction of kind `k`: with the runes flag false every reaction may
  write, as an effect may. `checkMutation_flag` shows that this is step 3 of sec-checkmutation. -/
def kindIn (runes : Bool) (k : RK) : RK := if runes then k else .effect

/-- The evaluations that a template performs (state.unsafe-mutation.template): the condition of `{#if}` and the
  other expressions that a block effect evaluates (reactivity.set.unsafe-mutation.block), an expression tag
  whose expression has a call, which the template memoizes in a derived, and another expression tag, which a
  render effect evaluates (reactivity.set.effects-may-write). -/
inductive Place where
  | blockExpr | callTag | plainTag
  deriving DecidableEq, Repr

/-- The kind of the reaction that evaluates the expression (sec-reactivity-effect-kinds). -/
def Place.kind : Place → RK
  | .blockExpr => .block
  | .callTag => .derived
  | .plainTag => .effect

variable {P : Type}

/-! ### Runs -/

/-- The greatest number of a run that created a proxy of the list. -/
def maxBorn : List (PR P) → Nat
  | [] => 0
  | r :: l => max r.born (maxBorn l)

/-- A number for a new run: greater than the number of the current run and of every run that created a proxy
  that exists. -/
def newRun (h : H P) : Nat := max h.run (maxBorn h.prx) + 1

/-- The start of a run of a reaction of kind `k` (steps 2 and 3 of sec-updatereaction): ActiveReaction is the
  reaction, Untracking is false, and the run owns no source yet (sec-reactivity-owned-sources). -/
def beginRun (k : RK) (h : H P) : H P := { h with rx := some k, run := newRun h, untrack := false, owned := [] }

/-- The memory `h'` at the end of a nested run, back in the run of `h` (step 9 of sec-updatereaction). -/
def backTo (h h' : H P) : H P := { h' with rx := h.rx, run := h.run, untrack := h.untrack, owned := h.owned }

/-- Evaluates `m` in a run of a reaction of kind `k` nested in the current run (sec-updatereaction). -/
def inRun {α : Type} (k : RK) (m : M P α) : M P α := fun h =>
  (m (beginRun k h)).bind (fun r => match r with
    | .ok a h' => .ret (.ok a (backTo h h'))
    | .err x h' => .ret (.err x (backTo h h')))

/-- CheckMutation(source) as sec-checkmutation writes it, with the runes flag of step 3. -/
def checkMutationM (runes : Bool) (s : Nat) : M P Unit := fun h =>
  match h.rx with
  | none => .ret (.ok () h)
  | some k =>
    if h.untrack = true ∧ k ≠ .eager then .ret (.ok () h)
    else if runes = false then .ret (.ok () h)
    else if (k = .derived ∨ k = .block ∨ k = .eager) ∧ s ∉ h.owned then .ret (.err (.rt "state_unsafe_mutation") h)
    else .ret (.ok () h)

/-! ### Programs -/

/-- Expressions of a program. A statement is an expression whose value is not used, and a declaration has the
  statements that follow it as its body.
  * `obj arr`: `{}` or `[]`; `fld o k e`: the literal `o` with one more property;
  * `letv x e b`: `const x = e; b`; `state raw x e b`: `let x = $state(e); b`, or `$state.raw` (sec-state-variables);
  * `lam x b`: a function with the parameter `x`; `app f a`: `f(a)`;
  * `rnil`, `rcell r k x`, `rget r k b`, `rval r k e`: an object with accessors: `rcell` adds the pair of accessors
    of the state variable `x`, which is also what a state field of a class is (sec-state-fields), `rget` a
    getter, `rval` a method or another property;
  * `untrack e`: `untrack(() => e)`; `derived c e`: the value of `$derived.by(() => e)`, created during the
    initialization of a component of mode `c`; `attempt e`: `e`, or the exception that it throws. -/
inductive Tm (P : Type) where
  | prim (p : P)
  | undef
  | obj (arr : Bool)
  | fld (o : Tm P) (k : PKey) (e : Tm P)
  | var (x : Nat)
  | letv (x : Nat) (e b : Tm P)
  | state (raw : Bool) (x : Nat) (e b : Tm P)
  | asg (x : Nat) (e : Tm P)
  | get (o : Tm P) (k : PKey)
  | set (o : Tm P) (k : PKey) (e : Tm P)
  | del (o : Tm P) (k : PKey)
  | push (o e : Tm P)
  | lam (x : Nat) (b : Tm P)
  | app (f a : Tm P)
  | rnil
  | rcell (r : Tm P) (k : PKey) (x : Nat)
  | rget (r : Tm P) (k : PKey) (b : Tm P)
  | rval (r : Tm P) (k : PKey) (e : Tm P)
  | seq (a b : Tm P)
  | ite (c a b : Tm P)
  | bin (op : String) (a b : Tm P)
  | untrack (e : Tm P)
  | derived (c : Option Mode) (e : Tm P)
  | attempt (e : Tm P)
  | print (e : Tm P)

/-- What a name is bound to, and the value of an expression: a JavaScript value, a state variable (its source,
  never the value of an expression), a function with the bindings it was created in, a getter, or an object with
  accessors. -/
inductive LV (P : Type) where
  | js (v : XJ P)
  | ref (s : Nat) (raw : Bool)
  | clo (x : Nat) (b : Tm P) (ρ : List (Nat × LV P))
  | acc (b : Tm P) (ρ : List (Nat × LV P))
  | rcd (fs : List (PKey × LV P))

instance : Inhabited (LV P) := ⟨.js .undef⟩

/-- The bindings of a scope. -/
abbrev Rho (P : Type) : Type := List (Nat × LV P)

/-- The first binding of a name. -/
def find {κ α : Type} [DecidableEq κ] : List (κ × α) → κ → Option α
  | [], _ => none
  | (k', v) :: l, k => if k' = k then some v else find l k

/-- The operations of ECMA-262 on values, whose results are primitives: ToBoolean of a primitive, the binary
  operators, what a handler sees of an exception, and what a program prints of a value. -/
structure JS (P : Type) where
  truthy : P → Bool
  bin : String → XJ P → XJ P → P
  thrown : Err → P
  show_ : XJ P → String

/-- ToBoolean (ECMA-262 7.1.2): objects are truthy. -/
def JS.truthyJ (J : JS P) : LV P → Bool
  | .js .undef => false
  | .js (.prim p) => J.truthy p
  | _ => true

variable [DecidableEq P] (E : Env P) (J : JS P)

/-- A value that state can hold in the model. -/
def toJs : LV P → M P (XJ P)
  | .js v => M.pure v
  | _ => M.throw .typeError

/-- A reference to a name (sec-state-passing): Get of the source of a state variable, or the value of
  another binding; a name without a binding throws. -/
def readB : Option (LV P) → M P (LV P)
  | some (.ref s _) => M.bind (getVar s) (fun v => M.pure (.js v))
  | some v => M.pure v
  | none => M.throw .typeError

/-- An assignment to a binding: the assignment of a state variable (state.decl.write), whose value is the value
  stored; any other binding cannot be assigned. -/
def writeB : Option (LV P) → XJ P → M P (LV P)
  | some (.ref s raw), v => M.bind (setVarX E s raw v) (fun pv => M.pure (.js pv))
  | _, _ => M.throw .typeError

/-- Adds a property to an object literal. -/
def addFld : LV P → PKey → XJ P → M P Unit
  | .js (.ho i), k, v => objSet E i k v
  | _, _, _ => M.pure ()

/-- Adds a property to an object with accessors. -/
def addRcd (w : LV P) (k : PKey) (v : LV P) : M P (LV P) :=
  match w with
  | .rcd fs => M.pure (.rcd ((k, v) :: fs))
  | _ => M.throw .typeError

/-- The read of a property: [[Get]] of a JavaScript value, or a member of an object with accessors, whose getter
  `call` calls (state.passing.accessor). -/
def getP (call : Tm P → Rho P → M P (LV P)) (w : LV P) (k : PKey) : M P (LV P) :=
  match w with
  | .js v => M.bind (vGet E v k) (fun x => M.pure (.js x))
  | .rcd fs => match find fs k with
    | some (.acc b ρ) => call b ρ
    | some v => readB (some v)
    | none => M.pure (.js .undef)
  | _ => M.pure (.js .undef)

/-- The assignment of a property, whose value is the right operand. -/
def setP (w : LV P) (k : PKey) (v : XJ P) : M P (LV P) :=
  match w with
  | .js o => M.bind (setVal E o k v) (fun _ => M.pure (.js v))
  | .rcd fs => M.bind (writeB E (find fs k) v) (fun _ => M.pure (.js v))
  | _ => M.throw .typeError

/-- `delete` of a property. -/
def delP (w : LV P) (k : PKey) : M P (LV P) :=
  match w with
  | .js o => M.bind (delVal E o k) (fun _ => M.pure (.js .undef))
  | _ => M.throw .typeError

/-- What a program prints. -/
def showLV (J : JS P) : LV P → String
  | .js v => J.show_ v
  | _ => "[object]"

/-- `print(e)`: a line of the log (instrumentation). -/
def printM (s : String) : M P Unit := fun h => .ret (.ok () { h with log := h.log ++ [s] })

/-- `try`/`catch` (ECMA-262 14.15.3): the exception is the value; the effects before it stay. -/
def attemptM (m : M P (LV P)) : M P (LV P) := fun h =>
  (m h).bind (fun r => match r with
    | .ok v h' => .ret (.ok v h')
    | .err x h' => .ret (.ok (.js (.prim (J.thrown x))) h'))

/-- The evaluation of an expression with a bound on its depth. `loaded` tells whether a legacy-mode component is
  loaded in the application (`runesFlag`). -/
def evalT (loaded : Bool) : Nat → Tm P → Rho P → M P (LV P)
  | 0, _, _ => M.throw .rangeError
  | n + 1, t, ρ =>
    match t with
    | .prim p => M.pure (.js (.prim p))
    | .undef => M.pure (.js .undef)
    | .obj arr => M.bind (allocObj (.ord arr [] 0)) (fun v => M.pure (.js v))
    | .fld o k e => M.bind (evalT loaded n o ρ) (fun w => M.bind (evalT loaded n e ρ) (fun v => M.bind (toJs v) (fun x =>
        M.bind (addFld E w k x) (fun _ => M.pure w))))
    | .var x => readB (find ρ x)
    | .letv x e b => M.bind (evalT loaded n e ρ) (fun v => evalT loaded n b ((x, v) :: ρ))
    | .state raw x e b => M.bind (evalT loaded n e ρ) (fun v => M.bind (toJs v) (fun v =>
        M.bind (stateVar E raw v) (fun s => evalT loaded n b ((x, .ref s raw) :: ρ))))
    | .asg x e => M.bind (evalT loaded n e ρ) (fun v => M.bind (toJs v) (fun v => writeB E (find ρ x) v))
    | .get o k => M.bind (evalT loaded n o ρ) (fun w => getP E (evalT loaded n) w k)
    | .set o k e => M.bind (evalT loaded n o ρ) (fun w => M.bind (evalT loaded n e ρ) (fun v => M.bind (toJs v) (fun v =>
        setP E w k v)))
    | .del o k => M.bind (evalT loaded n o ρ) (fun w => delP E w k)
    | .push o e => M.bind (evalT loaded n o ρ) (fun w => M.bind (evalT loaded n e ρ) (fun v => M.bind (toJs w) (fun w =>
        M.bind (toJs v) (fun v => M.bind (pushVal E w v) (fun x => M.pure (.js x))))))
    | .lam x b => M.pure (.clo x b ρ)
    | .app f a => M.bind (evalT loaded n f ρ) (fun w => M.bind (evalT loaded n a ρ) (fun v => match w with
        | .clo x b ρ' => evalT loaded n b ((x, v) :: ρ')
        | _ => M.throw .typeError))
    | .rnil => M.pure (.rcd [])
    | .rcell r k x => M.bind (evalT loaded n r ρ) (fun w => match find ρ x with
        | some (.ref s raw) => addRcd w k (.ref s raw)
        | _ => M.throw .typeError)
    | .rget r k b => M.bind (evalT loaded n r ρ) (fun w => addRcd w k (.acc b ρ))
    | .rval r k e => M.bind (evalT loaded n r ρ) (fun w => M.bind (evalT loaded n e ρ) (fun v => addRcd w k v))
    | .seq a b => M.bind (evalT loaded n a ρ) (fun _ => evalT loaded n b ρ)
    | .ite c a b => M.bind (evalT loaded n c ρ) (fun v => if J.truthyJ v then evalT loaded n a ρ else evalT loaded n b ρ)
    | .bin op a b => M.bind (evalT loaded n a ρ) (fun v => M.bind (evalT loaded n b ρ) (fun w =>
        M.bind (toJs v) (fun v => M.bind (toJs w) (fun w => M.pure (.js (.prim (J.bin op v w)))))))
    | .untrack e => StateExt.untrack (evalT loaded n e ρ)
    | .derived c e => inRun (kindIn (runesFlag loaded c) .derived) (evalT loaded n e ρ)
    | .attempt e => attemptM J (evalT loaded n e ρ)
    | .print e => M.bind (evalT loaded n e ρ) (fun v => M.bind (printM (showLV J v)) (fun _ => M.pure (.js .undef)))

/-- A statement of the top level of a Svelte module or of an instance script (sec-state-modules): a state
  variable, another declaration (a function, a class, a constant), or an expression. -/
inductive Dl (P : Type) where
  | state (raw : Bool) (x : Nat) (e : Tm P)
  | const (x : Nat) (e : Tm P)
  | run (e : Tm P)

/-- The evaluation of the statements in order: the bindings that they leave. -/
def evalDs (loaded : Bool) (n : Nat) : List (Dl P) → Rho P → M P (Rho P)
  | [], ρ => M.pure ρ
  | .state raw x e :: ds, ρ => M.bind (evalT E J loaded n e ρ) (fun v => M.bind (toJs v) (fun v =>
      M.bind (stateVar E raw v) (fun s => evalDs loaded n ds ((x, .ref s raw) :: ρ))))
  | .const x e :: ds, ρ => M.bind (evalT E J loaded n e ρ) (fun v => evalDs loaded n ds ((x, v) :: ρ))
  | .run e :: ds, ρ => M.bind (evalT E J loaded n e ρ) (fun _ => evalDs loaded n ds ρ)

/-- An expression as the function of a reaction of kind `k` created during the initialization of a component of
  mode `c`: the machine starts the run (`react`), and `beginRun` gives it its number. -/
def bodyOf {α : Type} (k : RK) (m : M P α) : M P Unit := fun h =>
  M.bind m (fun _ => M.pure ()) (beginRun k h)

/-- The reaction (sec-updatereaction) that evaluates `e` with the bindings `ρ`: `k` is its kind and `c` the mode
  of the component whose initialization created it. -/
def reaction (loaded : Bool) (c : Option Mode) (k : RK) (n : Nat) (e : Tm P) (ρ : Rho P) : Eff (SV P) :=
  react (kindIn (runesFlag loaded c) k) (bodyOf (kindIn (runesFlag loaded c) k) (evalT E J loaded n e ρ))

/-- An event handler, or other code outside every reaction (sec-reactivity-agent-state). -/
def handler (loaded : Bool) (n : Nat) (e : Tm P) (ρ : Rho P) : M P Unit :=
  M.bind (evalT E J loaded n e ρ) (fun _ => M.pure ())

end SvelteReactivity.Pkg04State06
