/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-09): the listeners that `on:` directives add to
  elements, `svelte:window`, `svelte:document` and `svelte:body` (sec-on-directive-element), together
  with the listeners of the bindings of an element, and the dispatch of events to them.

  * A program (`Prog`) has variables, functions of user code and units. A unit is what one effect
    creates: elements with their directives, and special elements. `Op.create` instantiates a unit,
    `Op.destroy` destroys the effect that created it.
  * `lowerDir` adds the listener of a directive (AddManagedListener with the options `capture` and
    `passive`). Its handler is OnDirectiveHandler: the modifiers act as `innerHandler`
    (SvelteLegacy/Events.lean); `once` has a state; the handler expression is evaluated at the call.
  * The directives of an element without actions are processed when the element is created, those of an
    element with actions in effects that run after all elements of the unit exist (`Unt.lis`).
  * `dispatch` is the dispatch of the DOM: the capture phase inwards, then the target and the bubble
    phase outwards, with the stop propagation, stop immediate propagation and canceled flags and with
    passive listeners. A handler can change variables, which a later listener of the same dispatch reads.

  Delegated handlers (DispatchDelegated in step 1.a of AddManagedListener) belong to chapter 12: a
  component cannot use event attributes and `on:` directives on its elements (event.early.mixed).
  JavaScript is not formalized: a function of user code is a number with a list of statements.
  See spec/93-annex-d-formal/11-legacy.md.
-/
import SvelteLegacy.Events

namespace SvelteLegacy.Pkg91AnnexBLegacy09

open Lean (ToJson FromJson)

/-! ## Values, handler expressions and programs -/

/-- The JavaScript values of the model: undefined, null, a Boolean, a String, or the function `u` of user
    code (sec-ondirectivehandler step 2). -/
inductive Val where
  | undef
  | null
  | bool (b : Bool)
  | str (s : String)
  | fn (u : Nat)
deriving Repr, DecidableEq, Inhabited, ToJson, FromJson

/-- A handler expression (sec-on-directive-syntax): a function of user code, a variable, a conditional
    expression on a variable, a call of a function that returns its argument, or null. -/
inductive HE where
  | fn (u : Nat)
  | var (x : Nat)
  | cond (x : Nat) (a b : HE)
  | call (h : HE)
  | null
deriving Repr, DecidableEq, Inhabited, ToJson, FromJson

/-- ToBoolean. -/
def Val.truthy : Val → Bool
  | .undef | .null => false
  | .bool b => b
  | .str s => s != ""
  | .fn _ => true

/-- The value of a handler expression for the current values of the variables. -/
def HE.eval (vars : Nat → Val) : HE → Val
  | .fn u => .fn u
  | .var x => vars x
  | .cond x a b => if (vars x).truthy then a.eval vars else b.eval vars
  | .call h => h.eval vars
  | .null => .null

/-- Whether a handler expression contains a call. -/
def HE.hasCall : HE → Bool
  | .call _ => true
  | .cond _ a b => a.hasCall || b.hasCall
  | _ => false

/-- The variables that a handler expression reads. -/
def HE.reads : HE → List Nat
  | .var x => [x]
  | .cond x a b => x :: (a.reads ++ b.reads)
  | .call h => h.reads
  | _ => []

/-- Whether an expression follows the changes of the variables that it reads, when `live` are the variables
    whose changes an implementation must notice. An identifier of another variable may be read once
    (event.handler.reevaluated), and an expression with a call that reads another variable may be memoized
    (event.handler.memoized). -/
def HE.follows (live : Nat → Bool) : HE → Bool
  | .var x => live x
  | h => !h.hasCall || h.reads.all live

/-- Whether the handler expression is evaluated at each call (sec-ondirectivehandler step 2), for a component in
    runes mode or not: a variable is reactive when it is declared as state in runes mode, and when it is
    a variable of the instance script in legacy mode (legacy.state.classification). -/
def freshIn (rereads runes : Bool) (isState inModule : Nat → Bool) (h : HE) : Bool :=
  rereads || h.follows fun x => if runes then isState x else !inModule x

/-- The expression follows its variables in both modes. -/
def HE.steady (isState inModule : Nat → Bool) (h : HE) : Bool := h.follows fun x => isState x && !inModule x

theorem follows_mono {a b : Nat → Bool} (h : ∀ x, a x = true → b x = true) (he : HE)
    (ha : he.follows a = true) : he.follows b = true := by
  cases he <;> simp only [HE.follows, Bool.or_eq_true, List.all_eq_true] at ha ⊢ <;>
    first | exact h _ ha | exact ha.imp id fun k x hx => h x (k x hx)

theorem freshIn_steady {isState inModule : Nat → Bool} {h : HE} (hs : h.steady isState inModule = true)
    (rereads runes : Bool) : freshIn rereads runes isState inModule h = true := by
  simp only [freshIn, Bool.or_eq_true]
  refine .inr (follows_mono (fun x hx => ?_) h hs)
  simp only [Bool.and_eq_true] at hx
  cases runes <;> simp [hx.1, hx.2]

/-- A statement of a function of user code: the methods of the event, an assignment to a variable, and
    two observations (the value of a variable, `event.defaultPrevented`). -/
inductive Stmt where
  | preventDefault
  | stopPropagation
  | stopImmediatePropagation
  | set (x : Nat) (v : Val)
  | read (x : Nat)
  | prevented
deriving Repr, DecidableEq, Inhabited, ToJson, FromJson

/-- A directive of an element, in source order: an `on:` directive with its event type, its modifiers and
    its handler expression; a binding that listens for `type` and assigns the variable `x`
    (sec-bindings; `input` for `bind:value`, `change` for `bind:checked`); an action. -/
inductive Dir where
  | on (type : String) (mods : List Modifier) (h : HE)
  | bind (type : String) (x : Nat)
  | use
deriving Repr, DecidableEq, Inhabited, ToJson, FromJson

/-- An element of a unit: its tag name, its parent (an element with a smaller number; otherwise the element is at
    the top of the unit) and its directives. -/
structure El where
  tag : String
  parent : Option Nat := none
  dirs : List Dir
deriving Repr, Inhabited, ToJson, FromJson

/-- `svelte:window`, `svelte:document` and `svelte:body` (sec-special-elements). -/
inductive Special where
  | window
  | document
  | body
deriving Repr, DecidableEq, Inhabited, ToJson, FromJson

/-- What one effect creates: the special elements and the elements of a component, or the elements of the
    content of a block. -/
structure Unt where
  specials : List (Special × List Dir)
  els : List El
deriving Repr, Inhabited, ToJson, FromJson

/-- The choices that the specification leaves to the implementation or to the user agent.
    `removes`: whether the destruction of an element that is not a media element removes its listeners
    (sec-annex-e-legacy). `rereads`: whether a handler expression that is an identifier of a variable
    that is not reactive, or that has a call and reads such a variable, is evaluated at each call or only
    when the element is created (sec-ondirectivehandler step 2, event.handler.reevaluated). `uaPassive`: whether a listener without
    the `passive` option is passive
    ([DOM, default passive value](https://dom.spec.whatwg.org/#default-passive-value)). -/
structure Impl (T : Type) where
  removes : Bool
  rereads : Bool
  uaPassive : String → T → Bool

/-- The target of a listener or of an event: the Window, the document, the body element, the target of
    `mount`, or the element `k` of the instance `i` of a unit. -/
inductive Tgt where
  | window
  | document
  | body
  | root
  | el (i k : Nat)
deriving Repr, DecidableEq, Inhabited, ToJson, FromJson

/-- A program: its mode (sec-mode), whether each variable is declared as state in runes mode, whether it is
    declared in the module script (in legacy mode every variable of the instance script that is reassigned is
    state, and none of the module script, legacy.state.module-script), the functions, the units, and the
    choices of the implementation. -/
structure Prog where
  runes : Bool
  isState : Nat → Bool
  inModule : Nat → Bool := fun _ => false
  fns : Nat → List Stmt
  units : List Unt
  impl : Impl Tgt

/-! ## Listeners -/

/-- The part of a unit that a directive belongs to: a special element or an element, by its number. -/
inductive Host where
  | special (j : Nat)
  | el (k : Nat)
deriving Repr, DecidableEq, Inhabited, ToJson, FromJson

/-- The identity of a listener: that of the directive `n` of the host `h` of the instance `i`, or the
    `n`-th listener that user code adds with `addEventListener`. -/
inductive Lid where
  | dir (i : Nat) (h : Host) (n : Nat)
  | user (n : Nat)
deriving Repr, DecidableEq, Inhabited, ToJson, FromJson

/-- What a listener does. `on`: OnDirectiveHandler, with steps 3 to 8 as `inner`, step 9 as `once`, and
    the value of the handler expression when the element was created if it is not evaluated again. -/
inductive Body where
  | on (inner : Ev → List Act) (once : Bool) (frozen : Option Val) (h : HE)
  | bind (x : Nat)
  | user (u : Nat)

/-- A listener: its target, its type, its options `capture` and `passive` (absent or not), whether the
    destruction of the unit must remove it, and what it does. -/
structure Lis where
  id : Lid
  tgt : Tgt
  type : String
  capture : Bool
  passive : Option Bool
  tear : Bool
  body : Body

/-- Whether the handler expression is evaluated at each call (sec-ondirectivehandler step 2). The
    exceptions depend on variables that are not reactive in the mode of the program. -/
def Prog.fresh (P : Prog) (h : HE) : Bool := freshIn P.impl.rereads P.runes P.isState P.inModule h

/-- The `passive` option of the listener of an `on:` directive (sec-on-directive-element). -/
def passiveOf (mods : List Modifier) : Option Bool :=
  if decide (Modifier.passive ∈ mods) then some true
  else if decide (Modifier.nonpassive ∈ mods) then some false else none

/-- The listener that a directive adds, if any (sec-on-directive-element: AddManagedListener with
    OnDirectiveHandler; sec-bindings). `vars` are the values when the listener is added. -/
def lowerDir (P : Prog) (vars : Nat → Val) (id : Lid) (tgt : Tgt) (tear : Bool) : Dir → Option Lis
  | .on ty mods h => some
      { id, tgt, type := ty, capture := decide (Modifier.capture ∈ mods), passive := passiveOf mods, tear
        body := .on (innerHandler mods) (decide (Modifier.once ∈ mods))
          (if P.fresh h then none else some (h.eval vars)) h }
  | .bind ty x => some { id, tgt, type := ty, capture := false, passive := none, tear, body := .bind x }
  | .use => none

/-- The listeners of the directives of one host, in source order; `n` is the number of the first. -/
def lowerDirs (P : Prog) (vars : Nat → Val) (i : Nat) (h : Host) (tgt : Tgt) (tear : Bool) :
    Nat → List Dir → List Lis
  | _, [] => []
  | n, d :: ds => (lowerDir P vars (.dir i h n) tgt tear d).toList ++ lowerDirs P vars i h tgt tear (n + 1) ds

/-- The target of a special element (legacy.on.special-elements). -/
def Special.tgt : Special → Tgt
  | .window => .window
  | .document => .document
  | .body => .body

/-- Media elements (legacy.on.teardown-media). -/
def isMedia (tag : String) : Bool := tag == "audio" || tag == "video"

/-- Whether an element has actions, so that its directives are processed in effects. -/
def El.hasUse (e : El) : Bool := e.dirs.contains .use

/-- The listeners of the elements of a unit whose directives are processed in the pass `late`: false when
    the elements are created, true for the effects of the elements with actions. -/
def elsLis (P : Prog) (vars : Nat → Val) (i : Nat) (late : Bool) : Nat → List El → List Lis
  | _, [] => []
  | k, e :: es =>
    (if e.hasUse = late then lowerDirs P vars i (.el k) (.el i k) (isMedia e.tag) 0 e.dirs else []) ++
      elsLis P vars i late (k + 1) es

/-- The listeners of the special elements of a unit. -/
def specialsLis (P : Prog) (vars : Nat → Val) (i : Nat) : Nat → List (Special × List Dir) → List Lis
  | _, [] => []
  | j, (s, ds) :: ss => lowerDirs P vars i (.special j) s.tgt true 0 ds ++ specialsLis P vars i (j + 1) ss

/-- The listeners that the instantiation of a unit adds, in the order in which it adds them. -/
def Unt.lis (P : Prog) (vars : Nat → Val) (i : Nat) (u : Unt) : List Lis :=
  specialsLis P vars i 0 u.specials ++ (elsLis P vars i false 0 u.els ++ elsLis P vars i true 0 u.els)

/-! ## The state -/

/-- An argument of a call: the Event object, or another value. -/
inductive Arg where
  | event
  | val (v : Val)
deriving Repr, DecidableEq, Inhabited, ToJson, FromJson

/-- What is observed: the listener `id` calls the function `u` with a this value, arguments and
    `event.eventPhase`; a call of a value that is not callable throws a TypeError; the observations of
    statements; the end of a dispatch with `event.defaultPrevented`. -/
inductive Obs where
  | call (id : Lid) (u : Nat) (this : Tgt) (args : List Arg) (phase : Nat)
  | typeError (id : Lid)
  | read (x : Nat) (v : Val)
  | prevented (b : Bool)
  | done (prevented : Bool)
deriving Repr, DecidableEq, Inhabited, ToJson, FromJson

/-- An instance of the unit `unit`: whether the effect that created it lives, and the values of the
    variables when it was created. -/
structure Inst where
  unit : Nat
  live : Bool
  vars0 : Nat → Val

/-- The state: the variables, the instances, the listeners of all targets in the order in which they were
    added, the listeners with `once` that were called, the number of listeners of user code, the log. -/
structure St where
  vars : Nat → Val
  insts : List Inst
  lis : List Lis
  used : List Lid
  users : Nat
  log : List Obs

/-- The state before any operation. -/
def St.init (vars : Nat → Val) : St := ⟨vars, [], [], [], 0, []⟩

/-! ## Event paths -/

/-- The elements from the element `k` of an instance outwards to the top of the unit. `fuel` bounds
    their number; parents have smaller numbers. -/
def chain (els : List El) (i : Nat) : Nat → Nat → List Tgt
  | 0, _ => []
  | fuel + 1, k => .el i k :: match (els[k]?).bind (·.parent) with
    | some p => if p < k then chain els i fuel p else []
    | none => []

/-- The nodes outside the units, from the target of `mount` outwards. -/
def outer : List Tgt := [.root, .body, .document, .window]

/-- The event path of a target. The elements of a destroyed unit are no longer in the document. (The `html`
    element is left out: the model has no listener on it.) -/
def path (P : Prog) (st : St) : Tgt → List Tgt
  | .window => [.window]
  | .document => [.document, .window]
  | .body => [.body, .document, .window]
  | .root => outer
  | .el i k => match st.insts[i]? with
    | none => []
    | some ins => match P.units[ins.unit]? with
      | none => []
      | some u => if k < u.els.length then
          chain u.els i (k + 1) k ++ (if ins.live then outer else []) else []

/-! ## The dispatch -/

/-- An event: its type, target and flags, and the value of the bound property of each element when it is
    dispatched (the user changed the element before). -/
structure Event where
  type : String
  target : Tgt
  bubbles : Bool
  cancelable : Bool
  trusted : Bool
  prop : Tgt → Val

/-- The state of a dispatch, with the stop propagation, stop immediate propagation and canceled flags
    of the event. -/
structure DSt where
  st : St
  stop : Bool
  imm : Bool
  canceled : Bool

/-- Whether a listener is passive (DOM, inner invoke): the option, or the default of the user agent. -/
def Lis.isPassive (P : Prog) (l : Lis) : Bool := l.passive.getD (P.impl.uaPassive l.type l.tgt)

/-- `event.eventPhase` in a listener. -/
def phaseOf (ev : Event) (l : Lis) : Nat :=
  if l.tgt = ev.target then 2 else if l.capture then 1 else 3

/-- Appends to the log. -/
def DSt.out (d : DSt) (o : Obs) : DSt := { d with st := { d.st with log := d.st.log ++ [o] } }

/-- `event.preventDefault()` in the listener `l`: no effect when the event is not cancelable or the
    listener is passive (DOM, set the canceled flag). -/
def prevent (P : Prog) (ev : Event) (l : Lis) (d : DSt) : DSt :=
  { d with canceled := d.canceled || (ev.cancelable && !l.isPassive P) }

/-- One statement of a function called by the listener `l`. -/
def stmt (P : Prog) (ev : Event) (l : Lis) (d : DSt) : Stmt → DSt
  | .preventDefault => prevent P ev l d
  | .stopPropagation => { d with stop := true }
  | .stopImmediatePropagation => { d with stop := true, imm := true }
  | .set x v => { d with st := { d.st with vars := fun y => if y = x then v else d.st.vars y } }
  | .read x => d.out (.read x (d.st.vars x))
  | .prevented => d.out (.prevented d.canceled)

/-- The call of the function `u` of user code by the listener `l`: the this value is the target of the
    listener and the event is the only argument (sec-ondirectivehandler step 2). -/
def callFn (P : Prog) (ev : Event) (l : Lis) (u : Nat) (d : DSt) : DSt :=
  (P.fns u).foldl (stmt P ev l) (d.out (.call l.id u l.tgt [.event] (phaseOf ev l)))

/-- `Call(f, t, « event »)` unless f is undefined or null (sec-ondirectivehandler step 2). -/
def callVal (P : Prog) (ev : Event) (l : Lis) (v : Val) (d : DSt) : DSt := match v with
  | .undef | .null => d
  | .fn u => callFn P ev l u d
  | _ => d.out (.typeError l.id)

/-- One action of the handler (sec-ondirectivehandler steps 2 and 4 to 6). The handler expression is
    evaluated here, unless its value was fixed when the element was created. -/
def act (P : Prog) (ev : Event) (l : Lis) (frozen : Option Val) (h : HE) (d : DSt) : Act → DSt
  | .preventDefault => prevent P ev l d
  | .stopPropagation => { d with stop := true }
  | .stopImmediatePropagation => { d with stop := true, imm := true }
  | .call => callVal P ev l (frozen.getD (h.eval d.st.vars)) d

/-- One call of a listener. For an `on:` directive step 9 of OnDirectiveHandler, then `innerHandler`;
    a binding assigns the value of the property of its element. -/
def run (P : Prog) (ev : Event) (d : DSt) (l : Lis) : DSt := match l.body with
  | .on inner once frozen h =>
    if once && d.st.used.contains l.id then d else
    (inner ⟨decide (ev.target = l.tgt), ev.trusted⟩).foldl (act P ev l frozen h)
      (if once then { d with st := { d.st with used := l.id :: d.st.used } } else d)
  | .bind x => { d with st := { d.st with vars := fun y => if y = x then ev.prop l.tgt else d.st.vars y } }
  | .user u => callFn P ev l u d

/-- The listeners of a target for the type of the event in one phase, in the order in which they were
    added. -/
def atNode (st : St) (ev : Event) (cap : Bool) (t : Tgt) : List Lis :=
  st.lis.filter fun l => decide (l.tgt = t ∧ l.type = ev.type ∧ l.capture = cap)

/-- The nodes at which listeners that are not capture listeners are invoked. -/
def bubbleNodes (P : Prog) (st : St) (ev : Event) : List Tgt :=
  (path P st ev.target).filter fun t => ev.bubbles || decide (t = ev.target)

/-- The listeners of each invocation of the DOM: the capture phase inwards, then the target and the
    bubble phase outwards. -/
def groups (P : Prog) (st : St) (ev : Event) : List (List Lis) :=
  (path P st ev.target).reverse.map (atNode st ev true) ++ (bubbleNodes P st ev).map (atNode st ev false)

/-- Calls a listener unless the stop immediate propagation flag is set (DOM, inner invoke). -/
def invokeL (P : Prog) (ev : Event) (d : DSt) (l : Lis) : DSt := if d.imm then d else run P ev d l

/-- Invokes the listeners of a node unless the stop propagation flag is set (DOM, invoke). -/
def invokeNode (P : Prog) (ev : Event) (d : DSt) (ls : List Lis) : DSt :=
  if d.stop then d else ls.foldl (invokeL P ev) d

/-- The dispatch of an event. -/
def dispatch (P : Prog) (st : St) (ev : Event) : DSt :=
  (groups P st ev).foldl (invokeNode P ev) ⟨st, false, false, false⟩

/-! ## Operations -/

/-- An operation: a unit is instantiated; the effect of an instance is destroyed; the program assigns a
    variable; user code adds a listener with `addEventListener`; an event is dispatched. -/
inductive Op where
  | create (u : Nat)
  | destroy (i : Nat)
  | assign (x : Nat) (v : Val)
  | listen (t : Tgt) (type : String) (capture : Bool) (passive : Option Bool) (u : Nat)
  | fire (ev : Event)

/-- Whether a target exists. -/
def Tgt.exists (st : St) : Tgt → Bool
  | .el i _ => decide (i < st.insts.length)
  | _ => true

/-- Whether the destruction of its instance leaves a listener in place. -/
def stays (P : Prog) (l : Lis) : Bool := !(l.tear || P.impl.removes)

/-- Whether a listener belongs to the instance `i`. -/
def Lis.ofInst (i : Nat) (l : Lis) : Bool := match l.id with
  | .dir j _ _ => j == i
  | .user _ => false

/-- One operation. -/
def step (P : Prog) (st : St) : Op → St
  | .create n => match P.units[n]? with
    | none => st
    | some u => { st with insts := st.insts ++ [⟨n, true, st.vars⟩]
                          lis := st.lis ++ u.lis P st.vars st.insts.length }
  | .destroy i => { st with insts := st.insts.modify i fun ins => { ins with live := false }
                            lis := st.lis.filter fun l => !l.ofInst i || stays P l }
  | .assign x v => { st with vars := fun y => if y = x then v else st.vars y }
  | .listen t ty c p u =>
    if t.exists st then
      { st with lis := st.lis ++ [⟨.user st.users, t, ty, c, p, false, .user u⟩], users := st.users + 1 }
    else st
  | .fire ev => ((dispatch P st ev).out (.done (dispatch P st ev).canceled)).st

/-- A sequence of operations. -/
def steps (P : Prog) (st : St) (ops : List Op) : St := ops.foldl (step P) st

/-- The states that operations can produce, from any initial values of the variables. -/
def Reach (P : Prog) (st : St) : Prop := ∃ vars ops, st = steps P (St.init vars) ops

end SvelteLegacy.Pkg91AnnexBLegacy09
