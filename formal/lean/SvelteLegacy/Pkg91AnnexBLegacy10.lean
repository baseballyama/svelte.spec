/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-10): component events (sec-component-events),
  createEventDispatcher (sec-createeventdispatcher), forwarding `on:` directives
  (sec-on-directive-element), the `events` option of `mount` and `hydrate`, `$on`
  (sec-legacy-component-api-option, sec-createclasscomponent), `createBubbler` and `handlers`
  (sec-legacy-createbubbler, sec-legacy-handlers).

  A program has component instances, each with the `on:` directives of its component element, elements
  with `on:` directives, and functions of user code. The body of a function, like the script of an
  instance, is a list of commands: a listener can dispatch other events, add and remove listeners,
  assign the variables that handler expressions read, throw, and so on. `run` is the machine. It has
  fuel, because a listener can dispatch the event that calls it; the theorems are about every
  execution that does not run out of it (`Out.fuel`), whatever the program.

  Every call of a function is logged with its level: a call that a command of level `L` makes has
  level `L`, and the commands of the called function have level `L + 1`. So the calls of one
  dispatch are the entries of its level (`Direct` in Pkg91AnnexBLegacy10Calls).
-/
import SvelteLegacy.Events

namespace SvelteLegacy.Pkg91AnnexBLegacy10

open SvelteLegacy (Modifier innerHandler)

/-! ## Programs -/

/-- A JavaScript value: the `detail` of an event or a property of the options of a dispatcher. An
    object is a number, its identity. -/
inductive Val where
  | undef
  | null
  | bool (b : Bool)
  | num (n : Nat)
  | str (s : String)
  | obj (n : Nat)
deriving DecidableEq, Repr, Inhabited

/-- ToBoolean (ECMA-262), the Web IDL conversion of `bubbles` and `cancelable`. -/
def Val.toBool : Val → Bool
  | .undef | .null => false
  | .bool b => b
  | .num n => n ≠ 0
  | .str s => s ≠ ""
  | .obj _ => true

/-- The value of the member `detail` of a CustomEventInit whose property has the value `v` (Web IDL: a
    member that is undefined takes its default value, null). -/
def Val.idl : Val → Val
  | .undef => .null
  | v => v

/-- The third argument of a dispatcher (sec-createeventdispatcher step 3.c): absent or undefined, null, a
    value that is not an object (a number), or an object with the values of its two properties. -/
inductive Opts where
  | absent
  | null
  | prim
  | obj (bubbles cancelable : Val)
deriving DecidableEq, Repr, Inhabited

/-- An exception: a TypeError, the runtime error `lifecycle_outside_component`, or one of user code. -/
inductive Err where
  | typeError
  | outside
  | user (n : Nat)
deriving DecidableEq, Repr, Inhabited

/-- A handler expression: a function that never changes, or a variable. -/
inductive HExp where
  | const (f : Nat)
  | var (x : Nat)
deriving DecidableEq, Repr, Inhabited

/-- An `on:` directive (sec-on-directive): `h` is `none` for a forwarding directive. -/
structure Dir where
  ty : String
  mods : List Modifier
  h : Option HExp
deriving DecidableEq, Repr, Inhabited

/-- A command of user code. `s` is a variable that holds a dispatcher, a bubbler or a remover. -/
inductive Cmd where
  /-- `event.preventDefault()` -/
  | prevent
  /-- `event.stopPropagation()` -/
  | stopP
  /-- `event.stopImmediatePropagation()` -/
  | stopI
  | throw (n : Nat)
  /-- `D[s] = createEventDispatcher()` -/
  | mkDisp (s : Nat)
  /-- `log(D[s](ty, detail, opts))` -/
  | dispatch (s : Nat) (ty : String) (detail : Val) (o : Opts)
  /-- `B[s] = createBubbler()` -/
  | mkBub (s : Nat)
  /-- `log(B[s](ty).call(this, event))` -/
  | bubble (s : Nat) (ty : String)
  /-- `handlers(...fs).call(this, event)`; `none` is null or undefined -/
  | handlers (fs : List (Option Nat))
  /-- Dispatch a DOM event on element `e`. -/
  | dom (e : Nat) (ty : String) (bubbles cancelable : Bool)
  /-- `R[s] = I.$on(ty, f)` for the instance `I` that `new` or `createClassComponent` returned for `r` -/
  | on (r : Nat) (ty : String) (f : Nat) (s : Nat)
  /-- `R[s]()` -/
  | off (s : Nat)
  /-- `$on(ty, f)` of the object that `mount` or `hydrate` returned for `r` -/
  | mountOn (r : Nat) (ty : String) (f : Nat)
  /-- Assign the variable `x`. -/
  | setVar (x : Nat) (f : Option Nat)
  /-- Mount root instance `r` (render it, on the server). -/
  | mount (r : Nat)
deriving DecidableEq, Repr, Inhabited

/-- A component instance: the instance whose template contains its element (`none` for a root), the
    directives of that element, the `events` option of `mount` (for a root), whether the component has
    instance exports, the commands of its script, and the instances that its template creates. -/
structure Inst where
  parent : Option Nat := none
  dirs : List Dir := []
  events : List (String × Nat) := []
  hasExports : Bool := true
  init : List Cmd := []
  children : List Nat := []
deriving Repr, Inhabited

/-- An element: the instance whose template contains it, its ancestor elements from the inside out,
    and its `on:` directives. -/
structure El where
  inst : Nat
  up : List Nat := []
  dirs : List Dir := []
deriving Repr, Inhabited

/-- A program. `body f` is the code of function `f`; `vars` are the initial values of the variables. -/
structure Prog where
  insts : Nat → Inst
  els : Nat → El
  body : Nat → List Cmd
  vars : Nat → Option Nat
  server : Bool := false

/-! ## States -/

/-- A this value. `unspec k` is the this value of a dispatch from instance `k` during its
    initialization, or without instance exports, which is implementation-defined
    (sec-createeventdispatcher). -/
inductive This where
  | elem (e : Nat)
  | inst (r : Nat)
  | exports (k : Nat)
  | unspec (k : Nat)
deriving DecidableEq, Repr, Inhabited

/-- What a call was made for: directive `i` of the component element of instance `k`, directive `i` of
    element `e`, the entry `i` of the `events` option of root `r`, the `h`-th listener added with `$on`,
    or the `i`-th argument of `handlers`. -/
inductive Key where
  | comp (k i : Nat)
  | elem (e i : Nat)
  | event (r i : Nat)
  | handle (h : Nat)
  | fn (i : Nat)
deriving DecidableEq, Repr, Inhabited

inductive Target where
  /-- DispatchComponentEvent on instance `p` -/
  | fwd (p : Nat)
  | handler (h : HExp)
deriving DecidableEq, Repr, Inhabited

/-- A function of a listener map, or the listener of a directive of an element: the function made for a
    directive (OnDirectiveHandler, sec-component-events), the wrapper of `$on` that calls `f` with
    the instance as this value (sec-createclasscomponent step 5.c), or `f` itself. -/
inductive Listener where
  | dir (key : Key) (mods : List Modifier) (tgt : Target)
  | wrap (f r : Nat) (key : Key)
  | raw (f : Nat) (key : Key)
deriving DecidableEq, Repr, Inhabited

def Listener.key : Listener → Key
  | .dir k _ _ | .wrap _ _ k | .raw _ k => k

/-- An event object. `stops` counts the calls of `stopImmediatePropagation()`. -/
structure Ev where
  ty : String := ""
  detail : Val := .null
  bubbles : Bool := false
  cancelable : Bool := false
  custom : Bool := false
  target : Option Nat := none
  prevented : Bool := false
  stopped : Bool := false
  stops : Nat := 0
deriving DecidableEq, Repr, Inhabited

/-- A call of a function of user code: for which listener, the function, the this value and the
    event, its only argument. -/
structure Call where
  via : Key
  f : Nat
  this : This
  ev : Nat
deriving DecidableEq, Repr, Inhabited

/-- The value of a dispatcher or a bubbled handler. `unspec` is implementation-defined. -/
inductive Res where
  | bool (b : Bool)
  | undef
  | unspec
deriving DecidableEq, Repr, Inhabited

/-- An observation: a call, with the event as it is then; a read of a property of the options; the
    value of a dispatcher or bubbled handler; an exception reported for a DOM listener, thrown
    by a microtask, or thrown to the caller of a command outside of all functions. -/
inductive Entry where
  | call (lvl : Nat) (c : Call) (now : Ev)
  | read (lvl : Nat) (prop : String)
  | result (lvl : Nat) (r : Res)
  | reported (lvl : Nat) (e : Err)
  | later (e : Err)
  | threw (e : Err)
deriving DecidableEq, Repr, Inhabited

/-- What `createEventDispatcher` returned: the dispatcher of an instance, or, on the server, a function
    that does nothing. -/
inductive Disp where
  | client (k : Nat)
  | noop
deriving DecidableEq, Repr, Inhabited

structure St where
  nev : Nat := 0
  evs : Nat → Ev := fun _ => {}
  /-- The listener map of each instance (sec-component-events). -/
  maps : Nat → List (String × Listener) := fun _ => []
  /-- The types for which `$on` added listeners. -/
  added : List (Nat × String) := []
  /-- The `once` directives that have been called. -/
  fired : List Key := []
  vars : Nat → Option Nat := fun _ => none
  /-- The number of listeners added with `$on`. -/
  next : Nat := 0
  removers : Nat → Option Nat := fun _ => none
  /-- The listeners whose remover has been called. -/
  removed : List Nat := []
  /-- The instances whose initialization has started. -/
  live : Nat → Bool := fun _ => false
  /-- The instances whose initialization has finished. -/
  ready : Nat → Bool := fun _ => false
  disps : Nat → Option Disp := fun _ => none
  bubs : Nat → Option Nat := fun _ => none
  /-- The queue of microtasks, each of which throws an exception. -/
  micro : List Err := []
  log : List Entry := []

def upd {α : Type} (f : Nat → α) (k : Nat) (v : α) : Nat → α := fun i => if i = k then v else f i

def St.push (st : St) (e : Entry) : St := { st with log := st.log ++ [e] }
/-- Create an event object: its number is `st.nev`. -/
def St.create (st : St) (e : Ev) : St := { st with nev := st.nev + 1, evs := upd st.evs st.nev e }
def St.fire (st : St) (k : Key) : St := { st with fired := k :: st.fired }
def St.queue (st : St) (es : List Err) : St := { st with micro := st.micro ++ es }

/-- The methods of an event object that change it (DOM). -/
inductive Method where
  | prevent
  | stopP
  | stopI
deriving DecidableEq, Repr

def Method.on (m : Method) (e : Ev) : Ev :=
  match m with
  | .prevent => { e with prevented := e.prevented || e.cancelable }
  | .stopP => { e with stopped := true }
  | .stopI => { e with stopped := true, stops := e.stops + 1 }

def St.meth (st : St) (v : Nat) (m : Method) : St := { st with evs := upd st.evs v (m.on (st.evs v)) }

/-- `$on` of an instance of `createClassComponent` (sec-createclasscomponent step 5.c, legacy.api.v4.on). -/
def St.addOn (st : St) (r : Nat) (ty : String) (f s : Nat) : St :=
  { st with
    maps := upd st.maps r (st.maps r ++ [(ty, .wrap f r (.handle st.next))])
    added := (r, ty) :: st.added
    removers := upd st.removers s (some st.next)
    next := st.next + 1 }

/-- `$on` of the object returned by `mount` (legacy.api.v4.mount-on). -/
def St.addRaw (st : St) (r : Nat) (ty : String) (f : Nat) : St :=
  { st with maps := upd st.maps r (st.maps r ++ [(ty, .raw f (.handle st.next))]), next := st.next + 1 }

/-- The remover of listener `h`. -/
def St.remove (st : St) (h : Nat) : St :=
  { st with maps := fun k => (st.maps k).filter fun p => p.2.key ≠ .handle h, removed := h :: st.removed }

/-! ## Listener maps -/

/-- The function that a directive `d` in the template of instance `p` adds, `i` being its position. -/
def Dir.listener (d : Dir) (p : Nat) (key : Key) : Listener :=
  .dir key d.mods (match d.h with | none => .fwd p | some h => .handler h)

/-- The listener map with which instance `k` is created (sec-component-events): from the directives of its
    component element, or from the `events` option. -/
def Prog.initMap (P : Prog) (k : Nat) : List (String × Listener) :=
  match (P.insts k).parent with
  | some p => (P.insts k).dirs.zipIdx.map fun (d, i) => (d.ty, d.listener p (.comp k i))
  | none => (P.insts k).events.zipIdx.map fun (e, i) => (e.1, .raw e.2 (.event k i))

/-- The listeners that the directives of element `e` add for `ty` (sec-on-directive-element). -/
def Prog.elListeners (P : Prog) (e : Nat) (ty : String) : List Listener :=
  ((P.els e).dirs.zipIdx.filter fun p => p.1.ty = ty).map fun (d, i) =>
    d.listener (P.els e).inst (.elem e i)

/-- DispatchComponentEvent step 1: the listeners of instance `k` for `ty`. -/
def St.listeners (st : St) (k : Nat) (ty : String) : List Listener :=
  ((st.maps k).filter fun p => p.1 = ty).map Prod.snd

def St.enter (st : St) (P : Prog) (k : Nat) : St :=
  { st with live := upd st.live k true, maps := upd st.maps k (P.initMap k) }

/-- The value of a handler expression. -/
def St.hval (st : St) : HExp → Option Nat
  | .const f => some f
  | .var x => st.vars x

/-- context.[[Exports]] of instance `k` as a this value. -/
def Prog.thisOf (P : Prog) (st : St) (k : Nat) : This :=
  if st.ready k && (P.insts k).hasExports then .exports k else .unspec k

/-! ## The machine -/

inductive Out where
  | ok
  | thrown (e : Err)
  | fuel
deriving DecidableEq, Repr, Inhabited

/-- The exception of a throw completion. -/
def Out.err : Out → Option Err
  | .thrown e => some e
  | _ => none

abbrev R := Out × St

/-- What runs at a level: the function of a listener, a function of user code, or InstantiateComponent. -/
inductive Task where
  | listen (l : Listener) (t : This) (v : Nat)
  | call (c : Call)
  | inst (k : Nat)

/-- The current component context (sec-currentcomponentcontext). -/
abbrev Ctx := Option Nat

abbrev Rec := Task → Ctx → Nat → St → R

/-- `?` of the algorithms: continue only after a normal completion. -/
def andThen (r : R) (k : St → R) : R :=
  match r with
  | (.ok, st) => k st
  | r => r

/-- For each element of a list, in order, perform `? g(a)`. -/
def each {α : Type} (g : α → St → R) : List α → St → R
  | [], st => (.ok, st)
  | a :: as, st => andThen (g a st) (each g as)

/-- DispatchComponentEvent(k, ty, event v, t) (sec-dispatchcomponentevent). The list is a copy: it is computed
    before the first call. -/
def dce (rec : Rec) (ctx : Ctx) (L k : Nat) (ty : String) (v : Nat) (t : This) (st : St) : R :=
  each (fun l => rec (.listen l t v) ctx L) (st.listeners k ty) st

/-- One step of a function made by OnDirectiveHandler: a method of the event, or the call. -/
def handlerStep (rec : Rec) (ctx : Ctx) (L : Nat) (key : Key) (tgt : Target) (t : This) (v : Nat) :
    SvelteLegacy.Act → St → R
  | .preventDefault, st => (.ok, st.meth v .prevent)
  | .stopPropagation, st => (.ok, st.meth v .stopP)
  | .stopImmediatePropagation, st => (.ok, st.meth v .stopI)
  | .call, st =>
    match tgt with
    | .fwd p => dce rec ctx L p (st.evs v).ty v t st
    | .handler h =>
      match st.hval h with
      | none => (.ok, st)
      | some f => rec (.call ⟨key, f, t, v⟩) ctx L st

/-- The facts of the event that the modifiers read. The model has no trusted events. -/
def St.facts (st : St) (t : This) (v : Nat) : SvelteLegacy.Ev :=
  { atSelf := (match t, (st.evs v).target with | .elem e, some e' => decide (e = e') | _, _ => false),
    trusted := false }

/-- A call of the function of a listener with this value `t` and event `v`. -/
def listen (rec : Rec) (ctx : Ctx) (L : Nat) (t : This) (v : Nat) : Listener → St → R
  | .raw f key, st => rec (.call ⟨key, f, t, v⟩) ctx L st
  | .wrap f r key, st => rec (.call ⟨key, f, .inst r, v⟩) ctx L st
  | .dir key mods tgt, st =>
    if Modifier.once ∈ mods then
      if key ∈ st.fired then (.ok, st)
      else each (handlerStep rec ctx L key tgt t v) (innerHandler mods (st.facts t v)) (st.fire key)
    else each (handlerStep rec ctx L key tgt t v) (innerHandler mods (st.facts t v)) st

/-- The listeners of one node for a DOM event (DOM, inner invoke): it stops after
    `stopImmediatePropagation()`, and an exception is reported. -/
def host (rec : Rec) (ctx : Ctx) (L : Nat) (t : This) (v : Nat) : List Listener → St → R
  | [], st => (.ok, st)
  | l :: ls, st =>
    if 0 < (st.evs v).stops then (.ok, st)
    else
      match rec (.listen l t v) ctx L st with
      | (.ok, st') => host rec ctx L t v ls st'
      | (.thrown e, st') => host rec ctx L t v ls (st'.push (.reported L e))
      | (.fuel, st') => (.fuel, st')

/-- The nodes of the event path, from the target (DOM, dispatch, without the capture phase). -/
def path (rec : Rec) (P : Prog) (ctx : Ctx) (L : Nat) (ty : String) (v : Nat) : List Nat → St → R
  | [], st => (.ok, st)
  | e :: es, st =>
    if (st.evs v).stopped then (.ok, st)
    else andThen (host rec ctx L (.elem e) v (P.elListeners e ty) st) (path rec P ctx L ty v es)

/-- The loop of `handlers` (sec-legacy-handlers): the exceptions are collected, and the loop ends after a
    function that called `stopImmediatePropagation()`, that is, when the event has more than
    `base` such calls. `i` is the position of the first function. -/
def loop (rec : Rec) (ctx : Ctx) (L : Nat) (t : This) (v base : Nat) :
    Nat → List (Option Nat) → St → Out × List Err × St
  | _, [], st => (.ok, [], st)
  | i, none :: fs, st => loop rec ctx L t v base (i + 1) fs st
  | i, some f :: fs, st =>
    let r := rec (.call ⟨.fn i, f, t, v⟩) ctx L st
    if r.1 = .fuel then (.fuel, [], r.2)
    else
      let es := r.1.err.toList
      if base < (r.2.evs v).stops then (.ok, es, r.2)
      else
        let q := loop rec ctx L t v base (i + 1) fs r.2
        (q.1, es ++ q.2.1, q.2.2)

/-- Step 3.c: the reads of the options. -/
def readOpts (L : Nat) (o : Opts) (st : St) : St :=
  match o with
  | .obj _ _ => (st.push (.read L "bubbles")).push (.read L "cancelable")
  | _ => st

def Opts.bubbles : Opts → Bool
  | .obj b _ => b.toBool
  | _ => false
def Opts.cancelable : Opts → Bool
  | .obj _ c => c.toBool
  | _ => false

/-- Step 3.d: the event of a dispatcher. -/
def newEvent (ty : String) (detail : Val) (o : Opts) : Ev :=
  { ty, detail := detail.idl, bubbles := o.bubbles, cancelable := o.cancelable, custom := true }

/-- The function returned by `createEventDispatcher` for instance `k` (sec-createeventdispatcher step 3). -/
def dispatchFrom (rec : Rec) (P : Prog) (ctx : Ctx) (L k : Nat) (ty : String) (detail : Val) (o : Opts)
    (st : St) : R :=
  if st.listeners k ty = [] then (.ok, st.push (.result L (.bool true)))
  else if o = .null then (.thrown .typeError, st)
  else
    andThen (dce rec ctx L k ty st.nev (P.thisOf st k) ((readOpts L o st).create (newEvent ty detail o)))
      fun st' => (.ok, st'.push (.result L (.bool !(st'.evs st.nev).prevented)))

/-- The handler `bubble(ty)` of a bubbler of instance `k` (sec-legacy-createbubbler), with event `v`. -/
def bubbleFrom (rec : Rec) (P : Prog) (ctx : Ctx) (L k : Nat) (ty : String) (v : Nat) (st : St) : R :=
  if st.listeners k ty = [] then
    (.ok, st.push (.result L (if (k, ty) ∈ st.added then .unspec else .bool true)))
  else
    andThen (dce rec ctx L k ty v (P.thisOf st k) st)
      fun st' => (.ok, st'.push (.result L (.bool !(st'.evs v).prevented)))

/-- One command, at level `L`, in a function called with `cur`, this value and event (`none` in a script
    and outside of all functions, where the commands on the event do nothing). -/
def cmd (rec : Rec) (P : Prog) (ctx : Ctx) (L : Nat) (cur : Option (This × Nat)) (c : Cmd) (st : St) : R :=
  match c with
  | .prevent => (.ok, match cur with | some (_, v) => st.meth v .prevent | none => st)
  | .stopP => (.ok, match cur with | some (_, v) => st.meth v .stopP | none => st)
  | .stopI => (.ok, match cur with | some (_, v) => st.meth v .stopI | none => st)
  | .throw n => (.thrown (.user n), st)
  | .mkDisp s =>
    if P.server then (.ok, { st with disps := upd st.disps s (some .noop) })
    else match ctx with
      | none => (.thrown .outside, st)
      | some k => (.ok, { st with disps := upd st.disps s (some (.client k)) })
  | .dispatch s ty detail o =>
    match st.disps s with
    | none => (.thrown .typeError, st)
    | some .noop => (.ok, st.push (.result L .undef))
    | some (.client k) => dispatchFrom rec P ctx L k ty detail o st
  | .mkBub s =>
    if P.server then (.ok, st)
    else match ctx with
      | none => (.thrown .outside, st)
      | some k => (.ok, { st with bubs := upd st.bubs s (some k) })
  | .bubble s ty =>
    match cur with
    | none => (.ok, st)
    | some (_, v) =>
      match st.bubs s with
      | none => (.thrown .typeError, st)
      | some k => bubbleFrom rec P ctx L k ty v st
  | .handlers fs =>
    match cur with
    | none => (.ok, st)
    | some (t, v) =>
      let q := loop rec ctx L t v (st.evs v).stops 0 fs st
      (q.1, q.2.2.queue q.2.1)
  | .dom e ty b c =>
    if P.server || !st.live (P.els e).inst then (.ok, st)
    else path rec P ctx L ty st.nev (e :: if b then (P.els e).up else [])
      (st.create { ty, bubbles := b, cancelable := c, target := some e })
  | .on r ty f s => if P.server || !st.ready r then (.thrown .typeError, st) else (.ok, st.addOn r ty f s)
  | .off s =>
    match st.removers s with
    | none => (.thrown .typeError, st)
    | some h => (.ok, st.remove h)
  | .mountOn r ty f => if P.server || !st.ready r then (.thrown .typeError, st) else (.ok, st.addRaw r ty f)
  | .setVar x f => (.ok, { st with vars := upd st.vars x f })
  | .mount r => rec (.inst r) ctx L st

/-- The machine. A task with fuel `n + 1` runs its functions with fuel `n`. The current component
    context is passed on to the functions that are called synchronously; InstantiateComponent sets it for
    the script and the template of the instance (sec-component-instantiation). -/
def run (P : Prog) : Nat → Rec
  | 0, _, _, _, st => (.fuel, st)
  | n + 1, .listen l t v, ctx, L, st => listen (run P n) ctx L t v l st
  | n + 1, .call c, ctx, L, st =>
    each (cmd (run P n) P ctx (L + 1) (some (c.this, c.ev))) (P.body c.f) (st.push (.call L c (st.evs c.ev)))
  | n + 1, .inst k, _, L, st =>
    if st.live k then (.ok, st)
    else
      andThen (each (cmd (run P n) P (some k) (L + 1) none) (P.insts k).init (st.enter P k)) fun st1 =>
        andThen (each (fun c => run P n (.inst c) (some k) (L + 1)) (P.insts k).children st1) fun st2 =>
          (.ok, { st2 with ready := upd st2.ready k true })

/-- A command outside of all functions: an exception is thrown to its caller, and then the microtasks run,
    each of which throws. -/
def step (P : Prog) (fuel : Nat) (st : St) (c : Cmd) : R :=
  let r := cmd (run P fuel) P none 0 none c st
  let st1 := match r.1 with | .thrown e => r.2.push (.threw e) | _ => r.2
  (match r.1 with | .fuel => .fuel | _ => .ok, { st1 with micro := [], log := st1.log ++ st1.micro.map .later })

def Prog.start (P : Prog) : St := { vars := P.vars }

/-- A program and its commands. -/
def exec (P : Prog) (fuel : Nat) (cs : List Cmd) : R := each (fun c st => step P fuel st c) cs P.start

end SvelteLegacy.Pkg91AnnexBLegacy10
