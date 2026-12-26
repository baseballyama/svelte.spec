/-
  Annex D.6 (SvelteRender), work package 14-element-directives-05: ApplyAction (sec-applyaction) with
  the action reference, the element, the this value, the payload and exceptions, and the life of a
  host element with any number of `use:` directives.

  * `RefE`, `refExpr`, `evalRef`: the action reference as the expression that
    sec-use-directive-static-semantics derives from the name, and its evaluation.
  * `UM`: computations of ApplyAction. A step gives a result or an exception, the heap of the oracle
    after it (also after an exception) and the events `Ev` in order. The oracle runs in `HM`, which has
    no access to the events, so the events are those that ApplyAction itself makes.
  * `applyUse`, `reevalUse`, `tearUse`: the user effect of ApplyAction, a re-run of its `render`
    effect, and its teardown, for one directive.
  * `Page`, `run`: a host element rendered by a block, optionally inside an error boundary, with all
    its `use:` directives, from its mount through re-evaluations, outros, their reversal, its removal
    and the unmount of the component; exceptions go to the boundary or out of the operation
    (sec-handleerror, sec-runteardown).

  Which parameter expressions a change re-evaluates is an input of `Op.change`: it follows from the
  signals that they read (use.update, use.update.deep, use.update.tracked). `Pkg14ElementDirectives05Reqs.lean`
  has the requirements.
-/
import SvelteRender.Pkg14ElementDirectives01

namespace SvelteRender.Pkg14ElementDirectives05

open SvelteCore
open SvelteStatic (firstSegment)
open SvelteRender.Pkg14ElementDirectives01 (splitName followParts)

/-! ## The action reference -/

/-- The action reference (sec-use-directive-static-semantics): an identifier reference, or a property
    access, optional (`?.`) or not, with a name (`a.b`) or a computed String key (`a["b-c"]`). -/
inductive RefE where
  | id (x : String)
  | dot (e : RefE) (k : String) (opt : Bool)
  | idx (e : RefE) (k : String) (opt : Bool)
deriving Repr, DecidableEq

/-- An ASCII letter, `_` or `$` (sec-use-directive-static-semantics). -/
def isAsciiStart (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || c == '_' || c == '$'

/-- An IdentifierName of ASCII letters, ASCII digits, `_` and `$` that does not start with a digit
    (sec-use-directive-static-semantics, use.name.computed). -/
def isAsciiName (k : String) : Bool :=
  match k.toList with
  | [] => false
  | c :: cs => isAsciiStart c && cs.all (fun c => isAsciiStart c || ('0' ≤ c && c ≤ '9'))

/-- One more part of the name (sec-use-directive-static-semantics). -/
def access (e : RefE) (p : Bool × String) : RefE :=
  if isAsciiName p.2 then .dot e p.2 p.1 else .idx e p.2 p.1

/-- The action reference of a directive with this name (sec-use-directive-static-semantics): the first
    part, and a property access for each following part up to the first empty one. -/
def refExpr (name : String) : RefE := (followParts name).foldl access (.id (firstSegment name))

section
variable {V H : Type} (O : JsOracle V H)

/-- The evaluation of an action reference (ECMA-262 13.3.2 and 13.3.9): `none` when an optional access
    ended the chain, and otherwise the object of the last property access (undefined for an identifier
    reference) and the value. -/
def evalRef {m : Type → Type} [Monad m] [MonadExceptOf V m] (h : JsHost m V H) : RefE → m (Option (V × V))
  | .id x => do
    let v ← match h.resolve x with
      | some l => h.read l
      | none => h.readGlobal x
    pure (some (O.undefined, v))
  | .dot e k opt | .idx e k opt => do
    match ← evalRef h e with
    | none => pure none
    | some (_, v) =>
      if opt && isNullish O v then pure none
      else do
        let w ← O.get h v k
        pure (some (v, w))

/-- The this value and the function of a call of the action reference; both are undefined when an
    optional access ended the chain (use.name.optional). -/
def refOf {m : Type → Type} [Monad m] [MonadExceptOf V m] (h : JsHost m V H) (name : String) : m (V × V) := do
  let r ← evalRef O h (refExpr name)
  pure (r.getD (O.undefined, O.undefined))

/-! ## Computations -/

/-- The monad in which the oracle runs: the heap is kept when a value is thrown
    (sec-annex-d-render-javascript). -/
abbrev HM (V H : Type) := ExceptT (Err V) (StateM H)

/-- A thrown JavaScript value; only those are caught (sec-algorithm-completions). -/
instance {V H : Type} : MonadExceptOf V (HM V H) where
  throw v := fun h => (.error (.js v), h)
  tryCatch x handler := fun h => match x h with
    | (.error (.js v), h') => handler v h'
    | r => r

/-- The host of the scope of the element, as `SvelteRender.host` (sec-annex-d-core-javascript). -/
def hostH (sc : Scope V) : JsHost (HM V H) V H where
  resolve n := sc.findIdx? (fun b => b.1 == n)
  read l := match sc[l]? with
    | some (_, .val v) => fun h => (.ok v, h)
    | some (_, .snip _ _) => fun h => (.error (.model "a snippet read as a value"), h)
    | none => fun h => (.error (.model "unknown location"), h)
  write _ _ := fun h => (.error (.model "assignment in a template expression"), h)
  readGlobal n := fun h => (.error (.model s!"global reference '{n}'"), h)
  writeGlobal n _ := fun h => (.error (.model s!"global assignment '{n}'"), h)
  hostGet _ _ := fun h => (.error (.model "host object"), h)
  hostSet _ _ _ := fun h => (.error (.model "host object"), h)
  hostCall _ _ _ := fun h => (.error (.model "host object"), h)
  getHeap := fun h => (.ok h, h)
  setHeap h' := fun _ => (.ok (), h')

/-- The events of ApplyAction (sec-applyaction):
  * `param v`: the parameter expression evaluated to `v` for the call (step 1.a.i);
  * `first v`: in the first run of the `render` effect (step 1.c.iii);
  * `reval v`: in a re-run of the `render` effect;
  * `act f t args`: the action `f` is called with the this value `t`;
  * `invoke k o args`: Invoke(o, k, args) starts, for `update` and `destroy`;
  * `fn f t args`: the function that Invoke got is called. -/
inductive Ev (V : Type) where
  | param (v : V)
  | first (v : V)
  | reval (v : V)
  | act (f this : V) (args : List V)
  | invoke (key : String) (obj : V) (args : List V)
  | fn (f this : V) (args : List V)

/-- The result of a computation, the heap after it and its events (sec-applyaction). -/
structure Out (V H α : Type) where
  res : Except (Err V) α
  heap : H
  evs : List (Ev V)

/-- A computation of ApplyAction (sec-applyaction). -/
def UM (V H α : Type) := H → Out V H α

/-- An exception ends the computation (the `?` of sec-algorithm-completions). -/
instance : Monad (UM V H) where
  pure a := fun h => ⟨.ok a, h, []⟩
  bind x f := fun h => match x h with
    | ⟨.ok a, h1, e1⟩ => let o := f a h1; ⟨o.res, o.heap, e1 ++ o.evs⟩
    | ⟨.error e, h1, e1⟩ => ⟨.error e, h1, e1⟩

/-- An operation of the oracle (sec-annex-d-render-javascript). -/
def js {α : Type} (x : HM V H α) : UM V H α := fun h => ⟨(x h).1, (x h).2, []⟩

/-- An event. -/
def emit (e : Ev V) : UM V H Unit := fun h => ⟨.ok (), h, [e]⟩

/-- Throw a new TypeError (use.not-callable); its value is the intrinsic with that name. -/
def typeError {α : Type} : UM V H α := fun h => ⟨.error (.js (O.intrinsic "TypeError")), h, []⟩

/-- Completion(x) (sec-algorithm-completions). -/
def completion {α : Type} (x : UM V H α) : UM V H (Except (Err V) α) :=
  fun h => ⟨.ok (x h).res, (x h).heap, (x h).evs⟩

variable (hst : JsHost (HM V H) V H)

/-- EvaluateCall and Call (ECMA-262 13.3.6.2, 7.3.14): a TypeError if `f` is not callable, and
    otherwise the call, with the event `e`. -/
def callL (e : V → V → List V → Ev V) (f t : V) (args : List V) : UM V H V := fun h =>
  if O.isCallable h f then (do emit (e f t args); js (O.call hst f t args) : UM V H V) h
  else typeError O h

/-- Invoke(obj, key, args) (ECMA-262 7.3.20). -/
def invokeL (obj : V) (key : String) (args : List V) : UM V H V := do
  emit (.invoke key obj args)
  let f ← js (O.get hst obj key)
  callL O hst .fn f obj args

/-! ## One directive -/

/-- SafeEquals(a, b) (sec-safeequals). -/
def safeEq (a b : V) : Bool :=
  if !O.isStrictlyEqual a a then !O.isStrictlyEqual b b
  else O.isStrictlyEqual a b && O.typeOf a != .object

/-- The parameter expression of a directive (sec-use-directive-syntax). -/
def paramOf (d : Directive) : Option Js := d.value.bind (·.singleExpression?)

/-- An applied action: what its user effect returned (`payload`), whether it has the `render` effect
    of step 1.c, the variable `previous` (`none` before the first `update` call, when it holds a new
    object that no value is equal to), and whether it has the teardown of step 1.d (sec-applyaction). -/
structure Applied (V : Type) where
  payload : V
  watch : Bool
  prev : Option V
  destroys : Bool

/-- ToBoolean(? GetV(payload, key)), where a falsy payload is replaced by an empty object (steps 1.b to
    1.d of sec-applyaction). -/
def flag (payload : V) (key : String) : UM V H Bool :=
  if O.toBoolean payload then do
    let w ← js (O.get hst payload key)
    pure (O.toBoolean w)
  else pure false

/-- The arguments of the call (step 1.a.i of sec-applyaction). -/
def argsOf (el : V) : Option Js → UM V H (List V)
  | none => pure [el]
  | some e => do
    let v ← js (O.evaluate hst e)
    emit (.param v)
    pure [el, v]

/-- `actionRef?.(...args)` (step 1.a.ii of sec-applyaction). -/
def callUse (name : String) (args : List V) : UM V H V := do
  let r ← js (refOf O hst name)
  if isNullish O r.2 then pure O.undefined else callL O hst .act r.2 r.1 args

/-- Step 1.c of sec-applyaction: whether the `render` effect is created, with its first run. -/
def watchUse (payload : V) : Option Js → UM V H Bool
  | none => pure false
  | some e => do
    let u ← flag O hst payload "update"
    if u then do
      let v ← js (O.evaluate hst e)
      emit (.first v)
      pure true
    else pure false

/-- Steps 1.c and 1.d of sec-applyaction: the `render` effect, and whether there is a teardown. -/
def settle (payload : V) (param : Option Js) : UM V H (Applied V) := do
  let u ← watchUse O hst payload param
  let dst ← flag O hst payload "destroy"
  pure ⟨payload, u, none, dst⟩

/-- The user effect of ApplyAction (step 1 of sec-applyaction). -/
def applyUse (d : Directive) (el : V) : UM V H (Applied V) := do
  let args ← argsOf O hst el (paramOf d)
  let payload ← callUse O hst d.name args
  settle O hst payload (paramOf d)

/-- A re-run of the `render` effect (step 1.c.iii of sec-applyaction, `initialized` is true): the
    applied action after it, and the exception that it threw, if any. -/
def reevalUse (d : Directive) (a : Applied V) : UM V H (Applied V × Option (Err V)) :=
  match paramOf d with
  | none => pure (a, none)
  | some e => do
    match ← completion (js (O.evaluate hst e)) with
    | .error x => pure (a, some x)
    | .ok v => do
      emit (.reval v)
      if a.prev.any (fun q => safeEq O q v) then pure (a, none)
      else do
        match ← completion (invokeL O hst a.payload "update" [v]) with
        | .error x => pure ({ a with prev := some v }, some x)
        | .ok _ => pure ({ a with prev := some v }, none)

/-- The teardown (step 1.d of sec-applyaction). -/
def tearUse (a : Applied V) : UM V H Unit :=
  if a.destroys then do
    let _ ← invokeL O hst a.payload "destroy" []
    pure ()
  else pure ()

end

/-! ## The host element -/

/-- The host element: in the document; in the document while `n` outro transitions run; or removed. -/
inductive Phase where
  | shown
  | leaving (n : Nat)
  | gone
deriving Repr, DecidableEq

/-- An event of a page: one of the directive at a position of the start tag, or the removal of the host
    element from the document. -/
inductive PEv (V : Type) where
  | use (i : Nat) (e : Ev V)
  | removed

/-- The state of the page: the heap, the events, the exceptions that the error boundary handled, the
    scope of the element, the element, and the actions whose user effect has run to its end, by the
    position of their directive. -/
structure Page (V H : Type) where
  heap : H
  log : List (PEv V)
  handled : List V
  sc : Scope V
  phase : Phase
  acts : List (Nat × Applied V)

/-- The operations on a mounted page:
  * `change sc which`: a flush in which the scope becomes `sc` and the `render` effects of the
    directives at the positions `which` re-run (an inert effect does not run,
    reactivity.effect.paused-not-run);
  * `hide n`: the block removes the element, which has `n` outro transitions to play
    (sec-outros); `outroEnd`: one of them finishes; `resume`: the block shows the element again before
    that (transition.outro.resume);
  * `unmount`: the component, with its boundary, is destroyed without outros. -/
inductive Op (V : Type) where
  | change (sc : Scope V) (which : Nat → Bool)
  | hide (n : Nat)
  | outroEnd
  | resume
  | unmount

section
variable {V H : Type} (O : JsOracle V H)

/-- Adds what a computation of the directive at position `i` did. -/
def Page.add {α : Type} (p : Page V H) (i : Nat) (o : Out V H α) : Page V H :=
  { p with heap := o.heap, log := p.log ++ o.evs.map (.use i) }

/-- The teardowns of the actions, in order (step 2 of sec-destroyeffect, sec-runteardown): an exception
    goes to the boundary if it is `live`, which does not end the sequence (reactivity.error.teardown),
    and otherwise out of the operation (reactivity.error.teardown-no-boundary). -/
def tearAll (live : Bool) : List (Nat × Applied V) → Page V H → Page V H × Option (Err V)
  | [], p => (p, none)
  | (i, a) :: rest, p =>
    let o := tearUse O (hostH p.sc) a p.heap
    match o.res with
    | .ok _ => tearAll live rest (p.add i o)
    | .error (.js v) =>
      if live then tearAll live rest { p.add i o with handled := p.handled ++ [v] }
      else (p.add i o, some (.js v))
    | .error e => (p.add i o, some e)

/-- DestroyEffect of the branch of the element (sec-destroyeffect): the element is removed from the
    document, then the teardowns run. -/
def remove (live : Bool) (p : Page V H) : Page V H × Option (Err V) :=
  if p.phase = .gone then (p, none)
  else tearAll O live p.acts { p with phase := .gone, log := p.log ++ [.removed] }

/-- HandleError for an effect of an action, which is a user effect or has completed its first run
    (sec-handleerror): the boundary, if there is one, destroys its content and handles the exception;
    otherwise the exception propagates out of the flush, which ends. -/
def fail (b : Bool) (p : Page V H) : Err V → Page V H × Option (Err V)
  | .js v =>
    if b then
      let r := remove O true p
      ({ r.1 with handled := r.1.handled ++ [v] }, r.2)
    else (p, some (.js v))
  | e => (p, some e)

/-- The user effects of the directives, in source order (sec-element-directive-application-order). -/
def mountAll (b : Bool) (el : V) : List (Nat × Directive) → Page V H → Page V H × Option (Err V)
  | [], p => (p, none)
  | (i, d) :: rest, p =>
    let o := applyUse O (hostH p.sc) d el p.heap
    match o.res with
    | .ok a => mountAll b el rest { p.add i o with acts := p.acts ++ [(i, a)] }
    | .error e => fail O b (p.add i o) e

/-- Replaces the applied action at position `i`. -/
def setAct (i : Nat) (a : Applied V) (l : List (Nat × Applied V)) : List (Nat × Applied V) :=
  l.map (fun q => if q.1 = i then (i, a) else q)

/-- The re-runs of the `render` effects in a flush, in tree order (step 8 of sec-processbatch). -/
def changeAll (b : Bool) (which : Nat → Bool) : List (Nat × Directive) → Page V H → Page V H × Option (Err V)
  | [], p => (p, none)
  | (i, d) :: rest, p =>
    match p.acts.lookup i with
    | some a =>
      if a.watch && which i then
        let o := reevalUse O (hostH p.sc) d a p.heap
        match o.res with
        | .ok (a', none) => changeAll b which rest { p.add i o with acts := setAct i a' p.acts }
        | .ok (a', some e) => fail O b { p.add i o with acts := setAct i a' p.acts } e
        | .error e => (p.add i o, some e)
      else changeAll b which rest p
    | none => changeAll b which rest p

/-- One operation: the page after it, and the exception that it throws. -/
def step (b : Bool) (ds : List (Nat × Directive)) (p : Page V H) : Op V → Page V H × Option (Err V)
  | .change sc which =>
    if p.phase = .shown then changeAll O b which ds { p with sc := sc } else ({ p with sc := sc }, none)
  | .hide n =>
    if p.phase = .shown then
      if n = 0 then remove O b p else ({ p with phase := .leaving n }, none)
    else (p, none)
  | .outroEnd => match p.phase with
    | .leaving n => if n ≤ 1 then remove O b p else ({ p with phase := .leaving (n - 1) }, none)
    | _ => (p, none)
  | .resume => match p.phase with
    | .leaving _ => ({ p with phase := .shown }, none)
    | _ => (p, none)
  | .unmount => remove O false p

/-- The operations in order; the exception of each. -/
def steps (b : Bool) (ds : List (Nat × Directive)) : Page V H → List (Op V) → Page V H × List (Option (Err V))
  | p, [] => (p, [])
  | p, o :: os =>
    let r := step O b ds p o
    let s := steps b ds r.1 os
    (s.1, r.2 :: s.2)

/-- The `use:` directives of a start tag, in source order (sec-use-directive-syntax). -/
def useDirs (items : List AttrItem) : List Directive :=
  items.filterMap (fun
    | .directive d => if d.kind = .use then some d else none
    | _ => none)

/-- The directives with their positions. -/
def number : Nat → List Directive → List (Nat × Directive)
  | _, [] => []
  | n, d :: ds => (n, d) :: number (n + 1) ds

/-- The page when the element has been inserted and no user effect has run (use.timing). -/
def start (sc : Scope V) (h : H) : Page V H := ⟨h, [], [], sc, .shown, []⟩

/-- **The life of a host element** with the start tag `items`: the page after the flush of the mount and
    the operations, and the exception of each. `b` is whether there is an error boundary around the
    block that renders the element. -/
def run (b : Bool) (el : V) (items : List AttrItem) (sc : Scope V) (h : H) (ops : List (Op V)) :
    Page V H × List (Option (Err V)) :=
  let ds := number 0 (useDirs items)
  let m := mountAll O b el ds (start sc h)
  let s := steps O b ds m.1 ops
  (s.1, m.2 :: s.2)

end

end SvelteRender.Pkg14ElementDirectives05
