/-
  Annex D.6 (SvelteRender), work package 12-events-04: the handler functions of event attributes
  (chapter 12, sec-event-handler-functions, sec-event-spread).

  `SvelteRender/Pkg12Events02.lean` takes the value of a handler expression at a dispatch as an input.
  Here handler expressions are evaluated: `Ex` is a small language of expressions with state, deriveds,
  variables that are not signals (imported bindings), function expressions, arrow functions, calls, tagged
  templates, spread elements, `new`, assignments and updates, and with `dispatchEvent`, so that the code of
  a handler, an effect, a derived or a template expression can dispatch an event synchronously.

  * `mkHandler` is CreateHandlerFunction (sec-createhandlerfunction): it is performed once, when the
    element is created, and gives a function (`HFn`): the function that a function expression evaluates to, the
    function F that evaluates the expression at each call, or F with the memo of step 3. Whether the
    implementation memoizes is the parameter `Pr.memo` (sec-annex-e-events).
  * An element with a spread attribute, and a `svelte:element`, has a merged object: `applySpread` performs
    ApplySpreadAttributes (`SvelteRender/UnifySpread.lean`), and `spreadEv` ApplySpreadEventHandler
    (sec-applyspreadeventhandler), in a render effect that reads the values of the attribute expressions.
  * `go` evaluates expressions, calls functions, performs Get (sec-get) and UpdateDerived
    (sec-updatederived) with ActiveReaction (`St.act`) and its recorded reads, and runs handler functions
    (`.hnd`) with ActiveReaction and ActiveEffect null, restored afterwards. A step consumes one unit of fuel;
    running out of fuel sets the flag `oof` (`Pkg12Events04Frame.lean` proves that the result of a run that did
    not run out does not depend on the fuel).
  * `step` performs an operation of the program from outside any reaction: the creation of an element, of an
    effect or of a template expression, code that runs (an assignment, a dispatch), and a flush.

  The names of event attributes and their types are those of `Pkg12Events02` (EventAttributeTarget,
  IsDelegatedEventType).
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg12Events02
import SvelteRender.UnifySpread

namespace SvelteRender.Pkg12Events04

open SvelteRender.Pkg12Events02 (eventAttributeTarget isDelegatedEventType)
open SvelteRender.Unify.Spread (SO EK ElS evKey)
open SvelteRender.BindEventsExt.Markup (Obj oget)

/-! ## Values and expressions -/

/-- The JavaScript values of the programs: undefined, null, Booleans, integers and NaN, Strings, a function
    object by its number (`St.clos`), an object that is not callable (`callish`: it has a `call` or `apply`
    property), an element, and an exception object by its code. -/
inductive Val where
  | undef
  | null
  | bool (b : Bool)
  | num (n : Int)
  | nan
  | str (s : String)
  | fn (c : Nat)
  | obj (callish : Bool)
  | el (x : Nat)
  | err (code : String)
  deriving DecidableEq, Repr

/-- Whether a value is undefined or null. -/
def Val.nullish : Val → Bool
  | .undef | .null => true
  | _ => false

/-- ToBoolean (ECMA-262). -/
def Val.truthy : Val → Bool
  | .undef | .null | .nan => false
  | .bool b => b
  | .num n => n != 0
  | .str s => s != ""
  | _ => true

/-- IsCallable (ECMA-262). -/
def Val.callable : Val → Bool
  | .fn _ => true
  | _ => false

/-- `x + 1` after ToNumber (ECMA-262). A String that is not empty is NaN: the programs have no numeric
    Strings. -/
def Val.succ : Val → Val
  | .num n => .num (n + 1)
  | .null | .str "" | .bool false => .num 1
  | .bool true => .num 2
  | _ => .nan

/-- The TypeError of a call of a value that is not callable (event.handler.not-callable). -/
def typeError : Val := .err "TypeError"

/-- Expressions (sec-createhandlerfunction):
  * `lit v`: a literal, or a constant of the module; `func arrow b`: a function expression or an arrow
    function whose body is `Pr.bodies b`;
  * `sv i`, `dv j`: a `$state` variable and a `$derived` variable, read with Get (sec-get);
  * `cell i`: a variable that is not a signal: an imported binding (event.handler.imports);
  * `this`; `tracking`: `$effect.tracking()`; `mkEffect`: a call of a function that creates an effect;
  * `out l e`: a call of a function that logs the label `l` and the value of `e`, and returns that value;
  * `fail e`: a call of a function that throws the value of `e`;
  * `call f`, `tagged f`: a call without arguments, a tagged template; `pick e`: `[...[e]][0]`, a spread
    element; `new_`: a `new` expression;
  * `setS i e`, `setC i e`: an assignment to a `$state` variable and to a variable that is not a signal (for
    an imported binding, a call of a function of its module); `incr i`: the update expression `x++`;
  * `seq`, `cond`: a sequence and a conditional expression;
  * `fire x t`: a call that dispatches a new bubbling event of type `t` on the element `x`. -/
inductive Ex where
  | lit (v : Val)
  | func (arrow : Bool) (b : Nat)
  | sv (i : Nat)
  | dv (j : Nat)
  | cell (i : Nat)
  | this
  | tracking
  | mkEffect
  | out (l : String) (e : Ex)
  | fail (e : Ex)
  | call (f : Ex)
  | tagged (f : Ex)
  | pick (e : Ex)
  | new_
  | setS (i : Nat) (e : Ex)
  | setC (i : Nat) (e : Ex)
  | incr (i : Nat)
  | seq (a b : Ex)
  | cond (c a b : Ex)
  | fire (x : Nat) (t : String)
  deriving DecidableEq, Repr

/-- Whether an expression is an ArrowFunction or a FunctionExpression (sec-createhandlerfunction step 2). -/
def Ex.isFunc : Ex → Bool
  | .func .. => true
  | _ => false

/-- Whether an expression contains, outside any nested function, a call expression, a tagged template or a
    spread element (sec-createhandlerfunction step 3, event.handler.memoized). -/
def Ex.hasCall : Ex → Bool
  | .lit _ | .func .. | .sv _ | .dv _ | .cell _ | .this | .new_ | .incr _ => false
  | .tracking | .mkEffect | .out .. | .fail _ | .call _ | .tagged _ | .pick _ | .setC .. | .fire .. => true
  | .setS _ e => e.hasCall
  | .seq a b => a.hasCall || b.hasCall
  | .cond c a b => c.hasCall || a.hasCall || b.hasCall

/-- Whether an expression has side effects (sec-createhandlerfunction step 5.b, event.handler.dev-warning):
    a call, a `new` expression, an assignment, an update, or a sequence with such an element. -/
def Ex.sideEffects : Ex → Bool
  | .tracking | .mkEffect | .out .. | .fail _ | .call _ | .new_ | .setS .. | .setC .. | .incr _
  | .fire .. => true
  | .seq a b => a.sideEffects || b.sideEffects
  | _ => false

/-! ## The state -/

/-- A derived: a `$derived` of the program, or the memo of an attribute expression, which CreateDerived makes
    when the element is created (sec-createhandlerfunction step 3.a, attr.spread.update). -/
inductive DId where
  | der (j : Nat)
  | memo (m : Nat)
  deriving DecidableEq, Repr

/-- A signal (sec-reactivity-signals). -/
inductive Sg where
  | src (i : Nat)
  | d (k : DId)
  deriving DecidableEq, Repr

/-- A recorded read (sec-adddependency): the signal, its version, and the value or the exception read; none for a
    read of a derived that was being evaluated, which throws `derived_references_self` (sec-executederived step 3): it
    is recorded all the same (sec-get step 1.c), with the version that the derived has (sec-commitdependencies step 3). -/
structure Dep where
  sig : Sg
  ver : Nat
  val : Option (Except Val Val)

/-- The reaction that runs: a derived or an effect. -/
inductive Who where
  | d (k : DId)
  | eff (f : Nat)
  deriving DecidableEq, Repr

/-- ActiveReaction (sec-reactivity-agent-state) with the reads recorded so far. -/
structure Frame where
  who : Who
  acc : List Dep

/-- A derived (sec-reactivity-derived-records): its expression, its value or error (none: it was never
    evaluated), its version and its dependencies; `owner`, as instrumentation, is the element and the event
    attribute of the memo of a handler function. -/
structure DRec where
  e : Ex
  owner : Option (Nat × String) := none
  val : Option (Except Val Val) := none
  ver : Nat := 0
  deps : List Dep := []

/-- A function object: whether it is an arrow function, its body, and the this value of the code that
    created it (event.handler.arrow-lexical). -/
structure Clo where
  arrow : Bool
  body : Nat
  lex : Val

/-- The function that a listener calls: a value; F of CreateHandlerFunction, which evaluates the handler
    expression at each call (`reread`) or reads the memo `m` of it (`memo`), sec-createhandlerfunction steps 3
    to 5; the function of step 5 of ApplySpreadEventHandler, which reads the current value of the key
    (`current`); a function of user code given to `addEventListener` (`native`). -/
inductive HFn where
  | value (v : Val)
  | reread (e : Ex)
  | memo (m : Nat) (e : Ex)
  | current (key : String)
  | native (label : String)

/-- A listener of an element: the attribute or the key of the merged object that it comes from, the type and
    the phase, whether it is a listener on the element (a managed or a native listener) or a handler that is
    run by event delegation, and its function. -/
structure Lis where
  key : String
  type : String
  capture : Bool
  managed : Bool
  h : HFn

/-- An attribute of an element with a merged object: a value that no signal changes (a static value, or the
    function of a function expression or an arrow function), an expression that is evaluated with the other
    attributes, or an expression with a call, which the implementation memoizes (sec-annex-e-events) and reads
    through the memo `m`. -/
inductive Ent where
  | const (v : Val)
  | ex (e : Ex)
  | memo (m : Nat)
  deriving DecidableEq

/-- An element: its parent, whether its attributes are applied together as one merged object
    (sec-event-spread), those attributes in source order, its listeners, the merged object, and what is set on
    it (`ElS`). -/
structure El where
  parent : Option Nat
  merges : Bool
  ents : List (String × Ent)
  lis : List Lis
  prev : Obj Val
  dom : ElS Val

/-- What an effect does: a user effect, a template expression, or the application of the attributes of the
    element `x` (attr.spread.update). -/
inductive Job where
  | user (e : Ex)
  | text (e : Ex)
  | attrs (x : Nat)

/-- An effect: what it does, its dependencies, whether it has run; `ok`, as instrumentation, tells whether its
    last run completed normally. -/
structure ERec where
  job : Job
  deps : List Dep := []
  ran : Bool := false
  ok : Bool := false

/-- The observations of a run: a value logged by user code, a warning `event_handler_invalid` of the attribute
    `key` of the element `x`, a native listener called; and, as instrumentation, a handler function of `x` runs,
    a function object is called with a this value, a non-callable object with a `call` or `apply` property is
    called (implementation-defined, sec-annex-e-events). -/
inductive Obs where
  | out (l : String) (v : Val)
  | warn (x : Nat) (key : String)
  | native (l : String)
  | run (x : Nat) (key : String)
  | enter (c : Nat) (this : Val)
  | unspecified
  deriving DecidableEq, Repr

/-- The state: the sources with their versions and the number of writes that changed one; as instrumentation, the
    number of reads of a derived that was being evaluated (`sr`); the write version;
    the variables that are not signals; the deriveds and the number of memos; the deriveds being evaluated or
    checked; the function objects; the elements; the effects; ActiveReaction and whether ActiveEffect is not null
    (sec-reactivity-agent-state); the observations; the exceptions reported by the host; and whether the fuel
    ran out. -/
structure St where
  src : Nat → Val
  sver : Nat → Nat
  sw : Nat
  sr : Nat
  wv : Nat
  cells : Nat → Val
  ders : DId → DRec
  nm : Nat
  busy : List DId
  clos : Nat → Clo
  nc : Nat
  els : Nat → Option El
  ne : Nat
  effs : Nat → ERec
  nf : Nat
  act : Option Frame
  aeff : Bool
  log : List Obs
  errs : List Val
  oof : Bool

/-- A program: the bodies of its functions, the expressions of its deriveds, the initial values of its state
    and of the variables that are not signals; whether it is compiled in dev mode; whether the implementation
    memoizes handler and attribute expressions with a call (sec-annex-e-events). -/
structure Pr where
  bodies : Nat → Ex
  ders : Nat → Ex
  src : Nat → Val
  cells : Nat → Val
  dev : Bool
  memo : Bool

/-- The state before the program runs. -/
def Pr.init (P : Pr) : St where
  src := P.src
  sver := fun _ => 0
  sw := 0
  sr := 0
  wv := 0
  cells := P.cells
  ders := fun k => match k with | .der j => { e := P.ders j } | .memo _ => { e := .lit .undef }
  nm := 0
  busy := []
  clos := fun _ => ⟨false, 0, .undef⟩
  nc := 0
  els := fun _ => none
  ne := 0
  effs := fun _ => { job := .user (.lit .undef) }
  nf := 0
  act := none
  aeff := false
  log := []
  errs := []
  oof := false

/-- Pointwise update. -/
def upd {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) : α → β := fun x => if x = a then b else f x

/-! ## Listeners of a dispatch -/

/-- The element `x` and its ancestors (at most `n`): the event path of a bubbling event. -/
def path (els : Nat → Option El) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, x => x :: match (els x).bind (·.parent) with
    | some p => path els n p
    | none => []

/-- The listeners of the element `x` that satisfy `q`, each with the element. -/
def lisAt (s : St) (q : Lis → Bool) (x : Nat) : List (Nat × Lis) := match s.els x with
  | some el => (el.lis.filter q).map fun l => (x, l)
  | none => []

/-- The listeners that a new bubbling event of type `t` on the element `x` calls, in order: the capture phase
    from the outermost element inwards; the listeners on the elements in the target and bubble phases; then, in
    the listener of the mount target, the delegated handlers from `x` outwards (sec-dispatchdelegated,
    `Pkg12Events01.dispatch`). A type is either delegated or not, so an element has no managed listener for the
    bubble phase of a type with delegated handlers, and handlers of the programs do not stop propagation. -/
def handlersAt (s : St) (x : Nat) (t : String) : List (Nat × Lis) :=
  let p := path s.els s.ne x
  p.reverse.flatMap (lisAt s fun l => l.type == t && l.capture) ++
    (p.flatMap (lisAt s fun l => l.type == t && !l.capture && l.managed) ++
      p.flatMap (lisAt s fun l => l.type == t && !l.capture && !l.managed))

/-! ## Evaluation -/

/-- A result: the state and a completion. -/
abbrev R := St × Except Val Val

/-- Continues after a normal completion. -/
def R.andThen (r : R) (f : St → Val → R) : R := match r.2 with
  | .ok v => f r.1 v
  | .error x => (r.1, .error x)

/-- AddDependency (sec-adddependency): a read is recorded in ActiveReaction, once per signal and run. -/
def record (s : St) (d : Dep) : St := match s.act with
  | some f => { s with act := some { f with acc := if f.acc.any (·.sig == d.sig) then f.acc else f.acc ++ [d] } }
  | none => s

/-- A read of the derived `k` while it is evaluated: `derived_references_self` (sec-get, sec-executederived step 3). -/
def selfRead (s : St) (k : DId) : R :=
  ({ record s ⟨.d k, (s.ders k).ver, none⟩ with sr := s.sr + 1 }, .error (.err "derived_references_self"))

/-- Whether ActiveReaction is a derived (sec-checkmutation: a write is an error). -/
def inDerived (s : St) : Bool := match s.act with
  | some ⟨.d _, _⟩ => true
  | _ => false

/-- Set of the source `i` (sec-set, sec-checkmutation, sec-internalset); the result is `res`. -/
def writeS (s : St) (i : Nat) (v res : Val) : R :=
  if inDerived s then (s, .error (.err "state_unsafe_mutation")) else
  if v = s.src i then (s, .ok res) else
  ({ s with src := upd s.src i v, sver := upd s.sver i (s.wv + 1), wv := s.wv + 1, sw := s.sw + 1 }, .ok res)

/-- Whether the result `v` of an evaluation is the value that a derived has (sec-setderivedvalue): an exception
    never is. -/
def sameVal (o : Option (Except Val Val)) (v : Except Val Val) : Bool := match o, v with
  | some (.ok a), .ok b => decide (a = b)
  | _, _ => false

/-- SetDerivedValue (sec-setderivedvalue) and CommitDependencies (sec-commitdependencies) after an evaluation
    of the derived `k` with the completion `v` and the reads `deps`: a new version, unless the value is equal. -/
def commitD (s : St) (k : DId) (v : Except Val Val) (deps : List Dep) : St :=
  let r := s.ders k
  if sameVal r.val v then { s with ders := upd s.ders k { r with deps } }
  else { s with ders := upd s.ders k { r with val := some v, ver := s.wv + 1, deps }, wv := s.wv + 1 }

/-- Adds observations. -/
def St.obs (s : St) (l : List Obs) : St := { s with log := s.log ++ l }

/-- The reads recorded by ActiveReaction. -/
def St.acc (s : St) : List Dep := match s.act with
  | some f => f.acc
  | none => []

/-- The state in which the function of the derived `k` runs (sec-executederived): ActiveReaction is the
    derived, ActiveEffect its owner. -/
def St.enterD (s : St) (k : DId) : St :=
  { s with act := some ⟨.d k, []⟩, aeff := true, busy := k :: s.busy }

/-- The end of an evaluation of the derived `k`: ActiveReaction and ActiveEffect are those of `s`. -/
def leaveD (s : St) (k : DId) (r : R) : St :=
  commitD { r.1 with act := s.act, aeff := s.aeff, busy := s.busy } k r.2 r.1.acc

/-- The state in which a handler function runs (event.handler.untracked): ActiveReaction and ActiveEffect are
    null. -/
def St.quiet (s : St) : St := { s with act := none, aeff := false }

/-- ActiveReaction and ActiveEffect are restored to those of `s` (event.handler.untracked). -/
def restore (s : St) (r : R) : R := ({ r.1 with act := s.act, aeff := s.aeff }, r.2)

/-- The condition of the runtime warning `event_handler_invalid` (sec-createhandlerfunction step 5.b,
    event.handler.dev-warning), for the completion `c` of the handler expression `e`. -/
def warns (P : Pr) (e : Ex) (c : Except Val Val) : Bool :=
  P.dev && match c with
    | .ok v => !v.callable && (!v.nullish || e.sideEffects)
    | .error _ => true

/-- An exception that a listener throws is reported by the host
    ([DOM, inner invoke](https://dom.spec.whatwg.org/#concept-event-listener-inner-invoke) step 11). -/
def report (r : R) : St := match r.2 with
  | .ok _ => r.1
  | .error x => { r.1 with errs := r.1.errs ++ [x] }

/-- The steps of the evaluation. -/
inductive Task where
  /-- Evaluates an expression with a this value. -/
  | ex (this : Val) (e : Ex)
  /-- Calls the function object `c` with a this value. -/
  | call (c : Nat) (this : Val)
  /-- Get(s) (sec-get). -/
  | get (s : Sg)
  /-- UpdateDerived (sec-updatederived). -/
  | upd (k : DId)
  /-- IsDirty (sec-isdirty) for the recorded dependencies: whether one has another version than recorded. -/
  | chk (ds : List Dep)
  /-- ExecuteDerived (sec-executederived). -/
  | exec (k : DId)
  /-- Runs the function of a listener of the element `x`. -/
  | hnd (x : Nat) (l : Lis)
  /-- Runs listeners in order; an exception is reported. -/
  | disp (hs : List (Nat × Lis))

/-- The exception of an evaluation that runs out of fuel. -/
def fuelError : Val := .err "fuel"

/-- `f()` for the value `v` of `f`: a call without a this value. -/
def applyV (rec : Task → St → R) (v : Val) (s : St) : R := match v with
  | .fn c => rec (.call c .undef) s
  | _ => (s, .error typeError)

/-- The call of a handler value with the element `x` as the this value (sec-createhandlerfunction step 5.e,
    sec-applyspreadeventhandler step 5). -/
def callVal (rec : Task → St → R) (x : Nat) (v : Val) (s : St) : R := match v with
  | .fn c => rec (.call c (.el x)) s
  | .obj true => (s.obs [.unspecified], .ok .undef)
  | _ => (s, .error typeError)

/-- Steps 5.b to 5.e of sec-createhandlerfunction, after the evaluation `r` of the handler expression `e`. -/
def finishH (P : Pr) (rec : Task → St → R) (x : Nat) (key : String) (e : Ex) (r : R) : R :=
  let s1 := if warns P e r.2 then r.1.obs [.warn x key] else r.1
  match r.2 with
  | .error y => (s1, .error y)
  | .ok v => if v.nullish then (s1, .ok .undef) else callVal rec x v s1

/-- The function of a listener of the element `x`, by its kind (see `HFn`); `cur` is the value of its key in
    the merged object. -/
def runH (P : Pr) (rec : Task → St → R) (x : Nat) (l : Lis) (cur : Val) (s : St) : R := match l.h with
  | .value v => callVal rec x v s
  | .current _ => callVal rec x cur s
  | .reread e => finishH P rec x l.key e (rec (.ex .undef e) s)
  | .memo m e => finishH P rec x l.key e (rec (.get (.d (.memo m))) s)
  | .native lb => (s.obs [.native lb], .ok .undef)

/-- The value of a key in a merged object; undefined if it is absent. -/
def valOf (o : Obj Val) (key : String) : Val := (oget o key).getD .undef

/-- The value of the key of the listener `l` in the merged object of the element `x`. -/
def curOf (s : St) (x : Nat) (l : Lis) : Val := match s.els x with
  | some el => valOf el.prev l.key
  | none => .undef

/-- Whether IsDirty returned false (sec-isdirty). -/
def isClean : Except Val Val → Bool
  | .ok (.bool false) => true
  | _ => false

/-- IsDirty (sec-isdirty) of the derived `k`, which is in the list of the deriveds being evaluated meanwhile:
    a read of `k` by the evaluation of one of its own dependencies is an error, like a read of `k` by its own
    evaluation. -/
def checkIn (rec : Task → St → R) (k : DId) (s : St) : R :=
  let c := rec (.chk (s.ders k).deps) { s with busy := k :: s.busy }
  ({ c.1 with busy := s.busy }, c.2)

/-- The evaluation (see `Task`). -/
def go (P : Pr) : Nat → Task → St → R
  | 0, _, s => ({ s with oof := true }, .error fuelError)
  | n + 1, .ex t e, s => match e with
    | .lit v => (s, .ok v)
    | .func a b => ({ s with clos := upd s.clos s.nc ⟨a, b, t⟩, nc := s.nc + 1 }, .ok (.fn s.nc))
    | .sv i => go P n (.get (.src i)) s
    | .dv j => go P n (.get (.d (.der j))) s
    | .cell i => (s, .ok (s.cells i))
    | .this => (s, .ok t)
    | .tracking => (s, .ok (.bool s.act.isSome))
    | .mkEffect => if s.aeff then (s, .ok .undef) else (s, .error (.err "effect_orphan"))
    | .out l a => (go P n (.ex t a) s).andThen fun s v => (s.obs [.out l v], .ok v)
    | .fail a => (go P n (.ex t a) s).andThen fun s v => (s, .error v)
    | .call f => (go P n (.ex t f) s).andThen fun s v => applyV (go P n) v s
    | .tagged f => (go P n (.ex t f) s).andThen fun s v => applyV (go P n) v s
    | .pick a => go P n (.ex t a) s
    | .new_ => (s, .ok (.obj false))
    | .setS i a => (go P n (.ex t a) s).andThen fun s v => writeS s i v v
    | .setC i a => (go P n (.ex t a) s).andThen fun s v => ({ s with cells := upd s.cells i v }, .ok v)
    | .incr i => (go P n (.get (.src i)) s).andThen fun s v => writeS s i v.succ v
    | .seq a b => (go P n (.ex t a) s).andThen fun s _ => go P n (.ex t b) s
    | .cond c a b => (go P n (.ex t c) s).andThen fun s v => go P n (.ex t (if v.truthy then a else b)) s
    | .fire x ty => go P n (.disp (handlersAt s x ty)) s
  | n + 1, .call c t, s =>
    let k := s.clos c
    let this := if k.arrow then k.lex else t
    go P n (.ex this (P.bodies k.body)) (s.obs [.enter c this])
  | _ + 1, .get (.src i), s => (record s ⟨.src i, s.sver i, some (.ok (s.src i))⟩, .ok (s.src i))
  | n + 1, .get (.d k), s =>
    if k ∈ s.busy then selfRead s k else
    (go P n (.upd k) s).andThen fun s1 _ =>
      let r := s1.ders k
      let v := r.val.getD (.error fuelError)
      (record s1 ⟨.d k, r.ver, some v⟩, v)
  | n + 1, .upd k, s =>
    if k ∈ s.busy then (s, .error (.err "derived_references_self")) else
    match (s.ders k).val with
    | none => go P n (.exec k) s
    | some _ =>
      let c := checkIn (go P n) k s
      if isClean c.2 then (c.1, .ok .undef) else go P n (.exec k) c.1
  | _ + 1, .chk [], s => (s, .ok (.bool false))
  | n + 1, .chk (⟨.src i, ver, _⟩ :: ds), s =>
    if s.sver i = ver then go P n (.chk ds) s else (s, .ok (.bool true))
  | n + 1, .chk (⟨.d k, ver, _⟩ :: ds), s =>
    if k ∈ s.busy then (s, .ok (.bool true)) else
    let s1 := (go P n (.upd k) s).1
    if (s1.ders k).ver = ver then go P n (.chk ds) s1 else (s1, .ok (.bool true))
  | n + 1, .exec k, s => (leaveD s k (go P n (.ex .undef (s.ders k).e) (s.enterD k)), .ok .undef)
  | n + 1, .hnd x l, s => restore s (runH P (go P n) x l (curOf s x l) (s.quiet.obs [.run x l.key]))
  | _ + 1, .disp [], s => (s, .ok .undef)
  | n + 1, .disp ((x, l) :: hs), s => go P n (.disp hs) (report (go P n (.hnd x l) s))

/-! ## The creation of handler functions -/

/-- CreateDerived (sec-createderived) of a memo of the expression `e`. -/
def newMemo (s : St) (e : Ex) (owner : Option (Nat × String)) : St :=
  { s with ders := upd s.ders (.memo s.nm) { e, owner }, nm := s.nm + 1 }

/-- CreateHandlerFunction (sec-createhandlerfunction) for the event attribute `name` of the element `x`: step 2
    evaluates a function expression or an arrow function; step 3 creates the memo of an expression that contains a
    call; steps 4 and 5 create F. -/
def mkHandler (P : Pr) (x : Nat) (name : String) (s : St) (e : Ex) : St × HFn := match e with
  | .func a b => ({ s with clos := upd s.clos s.nc ⟨a, b, .undef⟩, nc := s.nc + 1 }, .value (.fn s.nc))
  | e => if e.hasCall && P.memo then (newMemo s e (some (x, name)), .memo s.nm e) else (s, .reread e)

/-- Whether the event attribute `name` of a regular element, or the key `name` of a merged object, is handled
    by event delegation (sec-attacheventattribute step 3, sec-applyspreadeventhandler step 2). -/
def delegates (name : String) : Bool :=
  !(eventAttributeTarget name).capture && isDelegatedEventType (eventAttributeTarget name).type

/-- The listener of the attribute or key `name` with the function `h`. -/
def lisOf (name : String) (h : HFn) : Lis :=
  ⟨name, (eventAttributeTarget name).type, (eventAttributeTarget name).capture, !delegates name, h⟩

/-- AttachEventAttribute (sec-attacheventattribute) for the event attributes of an element without spread
    attributes, in source order. -/
def attachAll (P : Pr) (x : Nat) : List (String × Ex) → St → St × List Lis
  | [], s => (s, [])
  | (name, e) :: as, s =>
    let r := mkHandler P x name s e
    let rest := attachAll P x as r.1
    (rest.1, lisOf name r.2 :: rest.2)

/-! ## Merged objects -/

/-- The facts of values that ApplySpreadAttributes reads (sec-applyspreadattributes). -/
def so : SO Val where
  sameValue a b := decide (a = b)
  nullish := Val.nullish
  isUndef v := v == .undef
  isFn := Val.callable
  isStr v := match v with | .str _ => true | _ => false
  truthy := Val.truthy
  null := .null
  undef := .undef
  empty := .str ""
  false_ := .bool false
  classValue v := v

/-- The facts of the elements of the programs: a `div` without property setters. -/
def ek : EK := ⟨false, false, false, fun _ => false, id⟩

/-- The event handler of an operation of ApplySpreadAttributes: the key and its value. -/
def eventOf (o : Unify.Spread.Op Val) : Option (String × Val) := match o.act with
  | .event v => some (o.key, v)
  | _ => none

/-- ApplySpreadEventHandler (sec-applyspreadeventhandler) for the key `key`, whose value was `pv` and becomes
    `v`, on the listeners of an element. -/
def spreadEv (pv : String → Val) (ls : List Lis) (p : String × Val) : List Lis :=
  let key := p.1
  let v := p.2
  if delegates key then
    ls.filter (fun l => l.key != key) ++ (if v.nullish then [] else [lisOf key (.value v)])
  else if !(pv key).nullish then
    if !v.nullish then ls else ls.filter fun l => l.key != key
  else if v.nullish then ls
  else ls ++ [lisOf key (.current key)]

/-- ApplySpreadAttributes (sec-applyspreadattributes, `Unify.Spread.apply`) for an element, with
    ApplySpreadEventHandler for the event handlers that it applies. -/
def El.applySpread (el : El) (items : List (String × Val)) : El :=
  let r := Unify.Spread.apply so ek { el.dom with trace := [] } el.prev items
  { el with
    lis := (r.1.trace.filterMap eventOf).foldl (spreadEv (valOf el.prev)) el.lis
    prev := r.2
    dom := { r.1 with trace := el.dom.trace ++ r.1.trace } }

/-- The value of an attribute of an element with a merged object: an expression is evaluated, a memo is read
    with Get (sec-get). -/
def evalEnt (P : Pr) (n : Nat) (a : Ent) (s : St) : R := match a with
  | .const v => (s, .ok v)
  | .ex e => go P n (.ex .undef e) s
  | .memo m => go P n (.get (.d (.memo m))) s

/-- The values of the attributes of an element with a merged object, in source order
    (sec-applyspreadattributes step 2). -/
def evalEnts (P : Pr) (n : Nat) : List (String × Ent) → St → St × Except Val (List (String × Val))
  | [], s => (s, .ok [])
  | (k, a) :: as, s =>
    let r := evalEnt P n a s
    match r.2 with
    | .error x => (r.1, .error x)
    | .ok v =>
      let q := evalEnts P n as r.1
      match q.2 with
      | .error x => (q.1, .error x)
      | .ok vs => (q.1, .ok ((k, v) :: vs))

/-! ## Effects and flushes -/

/-- Whether a completion is normal. -/
def isOk : Except Val Unit → Bool
  | .ok _ => true
  | .error _ => false

/-- The function of an effect. -/
def runJob (P : Pr) (n : Nat) (j : Job) (s : St) : St × Except Val Unit := match j with
  | .user e | .text e =>
    let r := go P n (.ex .undef e) s
    (r.1, r.2.map fun _ => ())
  | .attrs x => match s.els x with
    | none => (s, .ok ())
    | some el =>
      let r := evalEnts P n el.ents s
      match r.2 with
      | .error y => (r.1, .error y)
      | .ok vs => ({ r.1 with els := upd r.1.els x (some (el.applySpread vs)) }, .ok ())

/-- RunEffect (sec-runeffect): the function runs with the effect as ActiveReaction and ActiveEffect, and its
    reads become its dependencies. -/
def runEff (P : Pr) (n f : Nat) (s : St) : St × Except Val Unit :=
  let r := runJob P n (s.effs f).job { s with act := some ⟨.eff f, []⟩, aeff := true }
  ({ r.1 with act := s.act, aeff := s.aeff
              effs := upd r.1.effs f { (s.effs f) with deps := r.1.acc, ran := true, ok := isOk r.2 } }, r.2)

/-- Whether an effect is a user effect (sec-runusereffects). -/
def isUser (s : St) (f : Nat) : Bool := match (s.effs f).job with
  | .user _ => true
  | _ => false

/-- The effects in the order in which a round visits them (sec-processbatch): the render effects, then the
    user effects. -/
def order (s : St) : List Nat :=
  (List.range s.nf).filter (fun f => !isUser s f) ++ (List.range s.nf).filter (isUser s)

/-- A round of a flush: the effects that are dirty (sec-isdirty) run. It tells whether one ran, and ends at the
    first exception. -/
def scan (P : Pr) (n : Nat) : List Nat → St → Bool → St × Bool × Except Val Unit
  | [], s, b => (s, b, .ok ())
  | f :: fs, s, b =>
    let c : R := if (s.effs f).ran then go P n (.chk (s.effs f).deps) s else (s, .ok (.bool true))
    if isClean c.2 then scan P n fs c.1 b else
    let r := runEff P n f c.1
    match r.2 with
    | .ok _ => scan P n fs r.1 true
    | .error x => (r.1, true, .error x)

/-- FlushBatch (sec-flushbatch): rounds until one runs no effect and writes no source. An exception of an
    effect ends the flush and is reported. The result tells whether the flush completed. -/
def flush (P : Pr) (n : Nat) : Nat → St → St × Bool
  | 0, s => ({ s with oof := true }, false)
  | k + 1, s =>
    let r := scan P n (order s) s false
    match r.2.2 with
    | .error x => ({ r.1 with errs := r.1.errs ++ [x] }, false)
    | .ok _ => if r.2.1 || r.1.sw != s.sw then flush P n k r.1 else (r.1, true)

/-! ## Operations -/

/-- The value of an attribute as written: a static value, or an expression. -/
inductive AttrV where
  | text (v : Val)
  | ex (e : Ex)

/-- An item of a start tag: an attribute, or a spread attribute whose object has these properties. -/
inductive Item where
  | attr (name : String) (v : AttrV)
  | spread (props : List (String × AttrV))

/-- Whether an item is a spread attribute. -/
def Item.isSpread : Item → Bool
  | .spread _ => true
  | _ => false

/-- An element of a template: whether it is a `svelte:element`, its parent, its attributes. -/
structure Decl where
  dynamic : Bool := false
  parent : Option Nat := none
  items : List Item

/-- Whether the attributes are applied together as one merged object (sec-event-spread): the element has a
    spread attribute, or it is a `svelte:element` (event.svelte-element). -/
def Decl.merges (d : Decl) : Bool := d.dynamic || d.items.any Item.isSpread

/-- IsEventAttribute (sec-iseventattribute). -/
def Item.event : Item → Option (String × Ex)
  | .attr name (.ex e) => if evKey name then some (name, e) else none
  | _ => none

/-- The event attributes of an element, in source order. -/
def Decl.events (d : Decl) : List (String × Ex) := d.items.filterMap Item.event

/-- The attributes and spread properties, in source order (sec-applyspreadattributes step 2). -/
def Decl.entries (d : Decl) : List (String × AttrV) := d.items.flatMap fun
  | .attr n v => [(n, v)]
  | .spread ps => ps

/-- How the attribute expression `e` of an element with a merged object is evaluated (attr.spread.update,
    event.spread.evaluation): a function expression reads no signal, so it is evaluated once. -/
def mkEnt (P : Pr) (s : St) (e : Ex) : St × Ent := match e with
  | .func a b => ({ s with clos := upd s.clos s.nc ⟨a, b, .undef⟩, nc := s.nc + 1 }, .const (.fn s.nc))
  | e => if e.hasCall && P.memo then (newMemo s e none, .memo s.nm) else (s, .ex e)

/-- The attributes of an element with a merged object. -/
def mkEnts (P : Pr) : List (String × AttrV) → St → St × List (String × Ent)
  | [], s => (s, [])
  | (k, .text v) :: as, s => let r := mkEnts P as s; (r.1, (k, .const v) :: r.2)
  | (k, .ex e) :: as, s =>
    let q := mkEnt P s e
    let r := mkEnts P as q.1
    (r.1, (k, q.2) :: r.2)

/-- Adds an element. -/
def St.addEl (s : St) (el : El) : St := { s with els := upd s.els s.ne (some el), ne := s.ne + 1 }

/-- Adds an effect. -/
def St.addEff (s : St) (j : Job) : St := { s with effs := upd s.effs s.nf { job := j }, nf := s.nf + 1 }

/-- The parent of a new element: an element that exists. -/
def Decl.par (d : Decl) (s : St) : Option Nat := d.parent.filter (· < s.ne)

/-- Reports the exception of an effect. -/
def reportU (r : St × Except Val Unit) : St := match r.2 with
  | .ok _ => r.1
  | .error x => { r.1 with errs := r.1.errs ++ [x] }

/-- An operation of a program from outside any reaction: `create` an element (sec-attaching-event-attributes,
    sec-event-spread), an `effect` (`$effect`, which runs in the next flush), a template expression (`text`),
    `run` user code, `listen` (`addEventListener` on an element), `flush`. -/
inductive Op where
  | create (d : Decl)
  | effect (e : Ex)
  | text (e : Ex)
  | run (e : Ex)
  | listen (x : Nat) (t : String) (capture : Bool) (label : String)
  | flush

/-- The creation of an element. Two attributes with the same name are a compile error
    (sec-attributes-early-errors): then nothing happens. -/
def create (P : Pr) (n : Nat) (d : Decl) (s : St) : St :=
  if d.merges then
    let r := mkEnts P d.entries s
    let s1 := (r.1.addEl ⟨d.par s, true, r.2, [], [], ElS.init⟩).addEff (.attrs s.ne)
    reportU (runEff P n s.nf s1)
  else if (d.events.map (·.1)).Nodup then
    let r := attachAll P s.ne d.events s
    r.1.addEl ⟨d.par s, false, [], r.2, [], ElS.init⟩
  else s

/-- One operation, with the fuel `n` (see `Op`). -/
def step (P : Pr) (n : Nat) (s : St) : Op → St
  | .create d => create P n d s
  | .effect e => s.addEff (.user e)
  | .text e => reportU (runEff P n s.nf (s.addEff (.text e)))
  | .run e => report (go P n (.ex .undef e) s)
  | .listen x t c lb => match s.els x with
    | some el => { s with els := upd s.els x (some { el with lis := el.lis ++ [⟨"", t, c, true, .native lb⟩] }) }
    | none => s
  | .flush => (flush P n n s).1

/-- The states that operations produce without running out of fuel. -/
inductive Reach (P : Pr) : St → Prop
  | init : Reach P P.init
  | step {s : St} (n : Nat) (o : Op) : Reach P s → (step P n s o).oof = false → Reach P (step P n s o)

/-- The states that operations produce from `s` without running out of fuel. -/
inductive Later (P : Pr) (s : St) : St → Prop
  | refl : Later P s s
  | step {s1 : St} (n : Nat) (o : Op) : Later P s s1 → (step P n s1 o).oof = false → Later P s (step P n s1 o)

/-- A run of a task that does not run out of fuel. -/
def Runs (P : Pr) (t : Task) (s : St) (r : R) : Prop := ∃ n, go P n t s = r ∧ r.1.oof = false

end SvelteRender.Pkg12Events04
