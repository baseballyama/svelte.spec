/-
  Annex D.6 (SvelteRender), work package 13-transitions-04: transitions inside the reactivity model
  (chapter 13): what the code of a transition directive and the handlers of transition events see and
  leave behind, in which order `bind:this` and the first intro happen, how transition events are
  dispatched, and which error boundary receives an exception of a transition function.

  The machine runs a template (`Tmpl`) of elements with transition directives, `bind:this`, event
  attributes and listeners added by an attachment, `#if`, `#key`, keyed `#each` and `<svelte:element>`
  blocks, error boundaries, component elements with `$effect`s, and text expressions. It follows the
  machine of `MotionUnits.lean` for managers, runs and pending removals, and adds what that machine
  leaves out:

  * the active reaction and the active effect (sec-reactivity-agent-state), the dependencies that a
    read adds (sec-get, sec-adddependency), and the effects that a write runs again;
  * the order of the user effects of a fragment (sec-instantiatefragment, as `Integ.inst` with the
    placement `ref`): `bind:this` and attachments, then the intros of the fragment, for the content of
    blocks, boundaries and components as fragments of their own;
  * the dispatch of transition events through the document (`Pkg12Events01.dispatch`);
  * exceptions of the code of a directive: they leave the update of the block, or the intro, and reach
    the error boundaries on the way out (sec-invokeerrorboundary, sec-svelte-boundary).

  Time is abstract: the operation `fire r` is the end of the Web Animation of the run `r` (the
  end of its delay, or of its duration), in any order. JavaScript is not formalized: the code of a
  user function is the list of what it reads (`Code`) and whether it throws (`Thr`).
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg12Events02

namespace SvelteRender.Pkg13Transitions04

open SvelteRender.BindEvents (Lis Call)
open SvelteRender.Pkg12Events01 (PEntry Env)
open SvelteRender.Pkg12Events02 (eventAttributeTarget startsWithOn isDelegatedEventType)

/-! ## User code -/

/-- The value of a state variable: a list of numbers; `[]` is falsy (if.truthiness). -/
abbrev Val := List Nat

/-- A signal: a state variable, or a derived that adds the lengths of some state variables
    (sec-reactivity-signals). -/
inductive Sig where
  | src (x : Nat)
  | der (d : Nat)
  deriving DecidableEq, Repr

/-- One thing that user code does: it reads a signal, it reads the variable of a `bind:this`
    directive, it calls `$effect.tracking()` (sec-effect-tracking), or it calls `$effect`, which throws
    when there is no active effect. -/
inductive Act where
  | read (s : Sig)
  | bread (b : Nat)
  | track
  | owner
  deriving DecidableEq, Repr

/-- The code of a user function or expression. -/
abbrev Code := List Act

/-- Whether code throws after its reads: never, always, or when a state variable is truthy. -/
inductive Thr where
  | never
  | always
  | ifv (x : Nat)
  deriving DecidableEq, Repr

/-- An evaluation that may throw: the function reference of a directive, its parameters expression, or
    a call of its transition function (sec-gettransitionconfiguration). -/
structure Part where
  code : Code := []
  thr : Thr := .never
  deriving DecidableEq, Repr

/-- A handler function, with a number that names it. -/
structure HD where
  id : Nat
  code : Code := []
  deriving DecidableEq, Repr

/-! ## The template -/

/-- A transition directive (sec-transition-directive-static-semantics): its directions, whether it is
    global, the three evaluations of GetTransitionConfiguration (sec-gettransitionconfiguration), and
    the delay and the duration of the configuration that the function returns. -/
structure Dir where
  isIn : Bool
  isOut : Bool
  global : Bool := false
  ref : Part := {}
  params : Option Part := none
  fn : Part := {}
  delay : Nat := 0
  dur : Nat := 0
  deriving DecidableEq, Repr

/-- A start tag: `dyn` for `<svelte:element>`; the variable of its `bind:this` directive; its transition
    directives; its event attributes (name and handler, sec-event-attributes); and the listeners that
    an attachment of the element adds with `addEventListener` (type, capture, handler). -/
structure El where
  id : Nat
  dyn : Bool := false
  bind : Option Nat := none
  dirs : List Dir := []
  attrs : List (String × HD) := []
  natives : List (String × Bool × HD) := []
  deriving DecidableEq, Repr

/-- A block: `#if`, `#key`, keyed `#each`, or the block of a `<svelte:element>` whose tag changes. The
    first three are scoping blocks (sec-transition-scopes). -/
inductive Kind where
  | iff | key | each | dyn
  deriving DecidableEq, Repr

/-- Whether a block is a scoping block (sec-transition-scopes, sec-transition-svelte-element). -/
def Kind.scoping : Kind → Bool
  | .dyn => false
  | _ => true

/-- The keys of the content that a block shows for a value (sec-createifblock, sec-createkeyblock,
    sec-createeachblock, sec-createsvelteelement). -/
def Kind.keys : Kind → Val → List Val
  | .iff, v => if v.isEmpty then [] else [[1]]
  | .key, v => [v]
  | .each, v => (v.map (fun k => [k])).eraseDups
  | .dyn, v => if v.isEmpty then [] else [v]

/-- A fragment (sec-instantiatefragment); every constructor has the rest of the fragment as its last
    argument. `blk k x body`: a block on the state variable `x`; `bnd able kids`: a
    `<svelte:boundary>`, `able` when it has a `failed` snippet or `onerror`; `comp effs kids`: a
    component element, with the `$effect`s of its script and its template; `txt c`: an expression tag. -/
inductive Tmpl where
  | nil
  | el (d : El) (kids rest : Tmpl)
  | blk (k : Kind) (x : Nat) (body rest : Tmpl)
  | bnd (able : Bool) (kids rest : Tmpl)
  | comp (effs : List Code) (kids rest : Tmpl)
  | txt (c : Code) (rest : Tmpl)
  deriving Repr, Inhabited

/-! ## Instances -/

/-- The state of a removable unit (sec-transition-scopes): shown, or being removed by the pending
    removal `p` (sec-pausetransitions). -/
inductive USt where
  | on
  | leaving (p : Nat)
  deriving DecidableEq, Repr

/-- Instantiated content. Elements, effects (those of blocks, of text expressions and `$effect`s) and
    boundaries are numbered in the order of their creation; `unit key st kids` is one content of the
    block around it. -/
inductive Tree where
  | nil
  | el (i : Nat) (ms : List Nat) (kids rest : Tree)
  | blk (e : Nat) (k : Kind) (x : Nat) (body : Tmpl) (units rest : Tree)
  | unit (key : Val) (st : USt) (kids rest : Tree)
  | bnd (b : Nat) (able failed : Bool) (kids rest : Tree)
  | comp (us : List (Nat × Code)) (kids rest : Tree)
  | eff (e : Nat) (c : Code) (rest : Tree)

/-- The element instances of content, in document order. -/
def Tree.els : Tree → List Nat
  | .nil => []
  | .el i _ k r => i :: (k.els ++ r.els)
  | .blk _ _ _ _ u r => u.els ++ r.els
  | .unit _ _ k r => k.els ++ r.els
  | .bnd _ _ _ k r => k.els ++ r.els
  | .comp _ k r => k.els ++ r.els
  | .eff _ _ r => r.els

/-- The `$effect`s of content. -/
def Tree.users : Tree → List Nat
  | .nil => []
  | .el _ _ k r => k.users ++ r.users
  | .blk _ _ _ _ u r => u.users ++ r.users
  | .unit _ _ k r => k.users ++ r.users
  | .bnd _ _ _ k r => k.users ++ r.users
  | .comp us k r => us.map (·.1) ++ k.users ++ r.users
  | .eff _ _ r => r.users

/-- The failed boundaries of content. -/
def Tree.failed : Tree → List Nat
  | .nil => []
  | .el _ _ k r => k.failed ++ r.failed
  | .blk _ _ _ _ u r => u.failed ++ r.failed
  | .unit _ _ k r => k.failed ++ r.failed
  | .bnd b _ f k r => (if f then [b] else []) ++ k.failed ++ r.failed
  | .comp _ k r => k.failed ++ r.failed
  | .eff _ _ r => r.failed

/-! ## The state -/

/-- A reaction (sec-reactivity-effect-records): a numbered effect, or the effect that performs the
    intro of the manager `m` (sec-maybescheduleintro step 3). -/
inductive Rx where
  | eff (e : Nat)
  | intro (m : Nat)
  deriving DecidableEq, Repr

/-- Where user code belongs to: the directive of the manager `m` of the element `i` (part 0 is its function
    reference, 1 its parameters expression, 2 its function), the handler `h` on the node `x`, or the effect `e`. -/
inductive Site where
  | trans (m i : Nat) (part : Nat)
  | handler (h : Nat) (x : Nat)
  | eff (e : Nat)
  deriving DecidableEq, Repr

/-- What an action of user code observes; `owner t`: whether `$effect` creates an effect (or throws). -/
inductive Obs where
  | read (s : Sig) (v : Val)
  | bread (b : Nat) (v : Option Nat)
  | track (t : Bool)
  | owner (t : Bool)
  deriving DecidableEq, Repr

/-- An Event object ([DOM, Event](https://dom.spec.whatwg.org/#interface-event)): whether it is a
    `CustomEvent`, its type, its `bubbles`, `cancelable` and `composed` attributes, and its `detail`
    (`none` is null). -/
structure EvRec where
  custom : Bool
  type : String
  bubbles : Bool := false
  cancelable : Bool := false
  composed : Bool := false
  detail : Option Nat := none
  deriving DecidableEq, Repr

/-- `new CustomEvent(type)`: an event created without options
    ([DOM, CustomEventInit](https://dom.spec.whatwg.org/#dictdef-customeventinit)). -/
def newCustomEvent (type : String) : EvRec := { custom := true, type }

/-- What evaluates the code of a directive when it throws (transition.fn.error): the intro of newly
    created content, for its target, or the update of a block that removes content or shows it again. -/
inductive Who where
  | target (i : Nat)
  | block (e : Nat)
  deriving DecidableEq, Repr

/-- The history. `code`: an action of user code, with the active reaction, the active effect and
    whether reads are untracked (sec-untrack); `call w m i b intro`: GetTransitionConfiguration, requested
    by `w`, starts to evaluate for the manager `m` of the element `i`, whose `bind:this` variable is `b`; `raise w bs`: that
    evaluation threw, `bs` are the boundaries around `w`; `fail`: a boundary handles the exception;
    `uncaught`: none does; `bound b i`, `unbound b i`: BindThis assigns the element `i` or, when it is
    destroyed, null (sec-bindthis); `added`: a
    listener of a node; `disp`: the dispatch of an event on the element `i` with the active reaction and
    the active effect, the listeners along its path, and the calls of handlers that it makes; `run`: a
    run of an effect. -/
inductive Ev where
  | code (site : Site) (rx ax : Option Rx) (unt : Bool) (o : Obs)
  | call (w : Who) (m i : Nat) (b : Option Nat) (intro : Bool)
  | raise (w : Who) (bs : List (Nat × Bool))
  | fail (b : Nat)
  | uncaught
  | bound (b i : Nat)
  | unbound (b i : Nat)
  | added (x : Nat) (l : Lis HD)
  | disp (r : EvRec) (rx ax : Option Rx) (i : Nat) (path : List (Nat × List (Lis HD)))
      (calls : List (HD × Nat))
  | run (e : Nat)

/-- An element instance: its start tag, the element instances that enclose it, from the nearest, and the
    boundaries that enclose it, from the nearest, each with whether it can handle errors. -/
structure ElI where
  d : El
  anc : List Nat
  bs : List (Nat × Bool)

/-- An effect of a block, of a text expression or of a component: the elements and boundaries that
    enclose it, as in `ElI`. -/
structure EfI where
  anc : List Nat
  bs : List (Nat × Bool)

/-- A transition manager (sec-transition-manager): its element, its directive, whether [[Config]] is set,
    [[IntroRun]] and [[OutroRun]]. -/
structure Mgr where
  i : Nat
  d : Dir
  cfg : Bool := false
  inRun : Option Nat := none
  outRun : Option Nat := none

/-- The phase of a run (sec-transition-run-record). -/
inductive Phase where
  | wait | play | fin
  deriving DecidableEq, Repr

/-- A transition run (sec-transition-run-record). -/
structure Run where
  m : Nat
  i : Nat
  intro : Bool
  cp : Option Nat
  pend : Option Nat
  phase : Phase := .wait
  active : Bool := true
  aborted : Bool := false

/-- A pending removal (sec-pausetransitions). -/
structure Pend where
  remaining : Nat
  live : Bool := true
  done : Bool

/-- What the history determines: the values of the `bind:this` variables, and the listeners of the
    nodes in the order in which they were added. -/
structure Sc where
  binds : List (Nat × Nat) := []
  lis : List (Nat × Lis HD) := []

/-- The change that an event of the history makes. -/
def Sc.step (c : Sc) : Ev → Sc
  | .bound b i => { c with binds := (b, i) :: c.binds.filter (·.1 != b) }
  | .unbound b _ => { c with binds := c.binds.filter (·.1 != b) }
  | .added x l => { c with lis := c.lis ++ [(x, l)] }
  | _ => c

/-- The listeners of a node, in the order in which they were added. -/
def lisOf (ls : List (Nat × Lis HD)) (x : Nat) : List (Lis HD) :=
  ls.filterMap (fun p => if p.1 = x then some p.2 else none)

/-- The state (sec-reactivity-agent-state): the values of the state variables, the active reaction and
    effect, whether reads are untracked, the dependencies of the reactions, the effects that have to
    run, the records, and the instantiated content. `halted`: an exception left the flush. -/
structure St where
  env : List (Nat × Val) := []
  rx : Option Rx := none
  ax : Option Rx := none
  unt : Bool := false
  deps : List (Rx × Sig) := []
  dirty : List Nat := []
  els : List ElI := []
  effs : List EfI := []
  nb : Nat := 0
  mgrs : List Mgr := []
  runs : List Run := []
  pends : List Pend := []
  sc : Sc := {}
  hist : List Ev := []
  tree : Tree := .nil
  halted : Bool := false

/-- The fixed part: the template, the state variables of each derived, and whether the intros of the
    first mount play (sec-transition-intro-option). -/
structure Ctx where
  prog : Tmpl
  ders : List (List Nat) := []
  intro : Bool := true

variable (C : Ctx)

/-- The value of a state variable. -/
def envVal (env : List (Nat × Val)) (x : Nat) : Val := (env.lookup x).getD []

/-- The value of a signal. -/
def sigVal (env : List (Nat × Val)) : Sig → Val
  | .src x => envVal env x
  | .der d => [((C.ders.getD d []).map (fun x => (envVal env x).length)).sum]

/-- Adds an event to the history. -/
def emit (e : Ev) (S : St) : St := { S with hist := S.hist ++ [e], sc := S.sc.step e }

/-! ## Reads, and the context of user code -/

/-- `$effect.tracking()` (sec-effect-tracking), which is also the condition under which a read adds a
    dependency (sec-get). -/
def St.tracks (S : St) : Bool := S.rx.isSome && !S.unt

/-- The dependencies after a read of `s` (sec-adddependency). -/
def addDep (S : St) (s : Sig) : List (Rx × Sig) := match S.rx with
  | some r => if S.unt then S.deps else (r, s) :: S.deps
  | none => S.deps

/-- One action of user code. -/
def act (site : Site) (S : St) : Act → St
  | .read s => emit (.code site S.rx S.ax S.unt (.read s (sigVal C S.env s))) { S with deps := addDep S s }
  | .bread b => emit (.code site S.rx S.ax S.unt (.bread b (S.sc.binds.lookup b))) S
  | .track => emit (.code site S.rx S.ax S.unt (.track S.tracks)) S
  | .owner => emit (.code site S.rx S.ax S.unt (.owner S.ax.isSome)) S

/-- Runs user code in the current context. -/
def runCode (site : Site) (c : Code) (S : St) : St := c.foldl (act C site) S

/-- Runs `f` with an active reaction, an active effect and `unt`, and restores them. -/
def inCtx {α : Type} (rx ax : Option Rx) (unt : Bool) (f : St → St × α) (S : St) : St × α :=
  let r := f { S with rx := rx, ax := ax, unt := unt }
  ({ r.1 with rx := S.rx, ax := S.ax, unt := S.unt }, r.2)

/-- Runs `f` with no active reaction and no active effect (transition.fn.untracked,
    transition.events). -/
def withoutCtx {α : Type} (f : St → St × α) (S : St) : St × α := inCtx none none S.unt f S

/-- One run of the effect `e` (sec-updatereaction): its dependencies are those of this run. -/
def runEff (e : Nat) (c : Code) (S : St) : St :=
  let S := emit (.run e) { S with deps := S.deps.filter (·.1 != .eff e), dirty := S.dirty.filter (· != e) }
  (inCtx (some (.eff e)) (some (.eff e)) false (fun S => (runCode C (.eff e) c S, ())) S).1

/-! ## Transition events (sec-transition-events) -/

/-- The listener of an event attribute of an element (AttachEventAttribute, sec-attacheventattribute):
    a managed listener, for the event types that are not delegated. (Event attributes of delegated types
    are not part of this model.) -/
def attrLis (a : String × HD) : Option (Lis HD) :=
  let t := eventAttributeTarget a.1
  if startsWithOn a.1 && !(isDelegatedEventType t.type && !t.capture) then
    some (.managed t.type t.capture a.2) else none

/-- The node of an element instance: 0 is the document and 1 the Window (`Pkg12Events01.Doc`). -/
def nodeOf (i : Nat) : Nat := i + 2

/-- The nodes of the event path of an element: the element, the elements around it, the document and the
    Window. (The mount target and its ancestors have no listeners.) -/
def pathNodes (i : Nat) (anc : List Nat) : List Nat := (i :: anc).map nodeOf ++ [0, 1]

/-- The listeners along the event path. -/
def pathLis (S : St) (i : Nat) (anc : List Nat) : List (Nat × List (Lis HD)) :=
  (pathNodes i anc).map (fun x => (x, lisOf S.sc.lis x))

/-- The environment of `Pkg12Events01.dispatch` for listeners along a path whose first node is the
    target; the handlers do not stop the event. -/
def envOf (type : String) (path : List (Nat × List (Lis HD))) : Env HD where
  nd x := { listeners := (path.lookup x).getD [] }
  path := match path with
    | [] => []
    | p :: ps => { node := p.1, isTarget := true } :: ps.map (fun q => { node := q.1 })
  type := type
  fx _ := {}

/-- The calls of handlers of the dispatch of an event ([DOM,
    dispatch](https://dom.spec.whatwg.org/#concept-event-dispatch)). -/
def callsOf (r : EvRec) (path : List (Nat × List (Lis HD))) : List (HD × Nat) :=
  (Pkg12Events01.dispatch (envOf r.type path) r.bubbles {}).log.map (fun c => (c.h, c.node))

/-- Dispatches a transition event on the element `i` (transition.events): the event is a new
    `CustomEvent`, and the handlers run with no active reaction and no active effect. -/
def dispatchEv (type : String) (i : Nat) (S : St) : St :=
  match S.els[i]? with
  | none => S
  | some x => (withoutCtx (fun S =>
      let r := newCustomEvent type
      let path := pathLis S i x.anc
      let calls := callsOf r path
      (calls.foldl (fun S c => runCode C (.handler c.1.id c.2) c.1.code S)
        (emit (.disp r S.rx S.ax i path calls) S), ())) S).1

/-! ## Runs (sec-transition-run) -/

/-- Updates a run. -/
def setRun (r : Nat) (f : Run → Run) (S : St) : St := { S with runs := S.runs.modify r f }

/-- Updates the runs and [[Config]] of a manager. -/
def setMgr (m : Nat) (f : Mgr → Bool × Option Nat × Option Nat) (S : St) : St :=
  { S with mgrs := S.mgrs.modify m (fun y =>
      { y with cfg := (f y).1, inRun := (f y).2.1, outRun := (f y).2.2 }) }

/-- AbortRun of a run, if any (sec-abortrun). -/
def abortOpt : Option Nat → St → St
  | some r, S => setRun r (fun x => { x with aborted := true }) S
  | none, S => S

/-- One transition of the pending removal `p` has ended (sec-pausetransitions step 4.a). -/
def decr (p : Nat) (S : St) : St :=
  { S with pends := S.pends.modify p (fun x =>
      if x.live && !x.done then { x with remaining := x.remaining - 1, done := x.remaining ≤ 1 } else x) }

/-- FinishRun (sec-finishrun). -/
def finishRun (r : Nat) (S : St) : St :=
  match S.runs[r]? with
  | none => S
  | some x =>
    let S := setRun r (fun x => { x with phase := .fin }) S
    if !x.active then S
    else if x.intro then
      let S := dispatchEv C "introend" x.i S
      setMgr x.m (fun y => (false, none, y.outRun)) (abortOpt (some r) S)
    else
      let S := dispatchEv C "outroend" x.i S
      match x.pend with
      | some p => decr p S
      | none => S

/-- StartRun (sec-startrun); `dur` is the duration of the configuration. -/
def startRun (r : Nat) (dur : Nat) (S : St) : St :=
  match S.runs[r]? with
  | none => S
  | some x =>
    let S := dispatchEv C (if x.intro then "introstart" else "outrostart") x.i S
    let S := abortOpt x.cp S
    if dur = 0 then finishRun C r S else setRun r (fun x => { x with phase := .play }) S

/-- RunTransition (sec-runtransition): the counterpart is deactivated; a run without delay and duration
    starts at once. -/
def runTransition (m i : Nat) (d : Dir) (intro : Bool) (cp pend : Option Nat) (S : St) : St :=
  let r := S.runs.length
  let S := { S with runs := S.runs ++ [({ m, i, intro, cp, pend } : Run)] }
  let S := match cp with
    | some q => setRun q (fun x => { x with active := false }) S
    | none => S
  if d.delay = 0 ∧ d.dur = 0 then startRun C r d.dur S else S

/-! ## GetTransitionConfiguration and exceptions -/

/-- Whether an evaluation throws. -/
def throwsNow (S : St) : Thr → Bool
  | .never => false
  | .always => true
  | .ifv x => !(envVal S.env x).isEmpty

/-- One evaluation of GetTransitionConfiguration, and whether it throws. -/
def evalPart (m i part : Nat) (p : Part) (S : St) : St × Bool :=
  let S := runCode C (.trans m i part) p.code S
  (S, throwsNow S p.thr)

/-- The function reference, the parameters expression and the call of the function, up to the first that
    throws (sec-gettransitionconfiguration). -/
def evalDir (m i : Nat) (d : Dir) (S : St) : St × Bool :=
  let (S, t) := evalPart C m i 0 d.ref S
  if t then (S, true) else
  let (S, t) := match d.params with
    | some p => evalPart C m i 1 p S
    | none => (S, false)
  if t then (S, true) else evalPart C m i 2 d.fn S

/-- The boundaries around the intro or the block that evaluates (`ElI`, `EfI`). -/
def bsOf (S : St) : Who → Option (List (Nat × Bool))
  | .target i => S.els[i]?.map (·.bs)
  | .block e => S.effs[e]?.map (·.bs)

/-- Records that the evaluation for `w` threw. -/
def raise (w : Who) (S : St) : St := match bsOf S w with
  | some bs => emit (.raise w bs) S
  | none => S

/-- GetTransitionConfiguration (sec-gettransitionconfiguration) for the manager `m`: when [[Config]] is
    empty, the directive is evaluated with no active reaction and no active effect
    (transition.fn.untracked). The result tells whether it threw. -/
def getConfig (w : Who) (intro : Bool) (m : Nat) (S : St) : St × Bool :=
  match S.mgrs[m]? with
  | none => (S, false)
  | some y => match S.els[y.i]? with
    | none => (S, false)
    | some x =>
      if y.cfg then (S, false) else
      let S := emit (.call w m y.i x.d.bind intro) S
      let (S, t) := withoutCtx (evalDir C m y.i y.d) S
      if t then (raise w S, true)
      else (setMgr m (fun y => (true, y.inRun, y.outRun)) S, false)

/-- TransitionIn (sec-transitionin) for the manager `m`, requested by `w`; whether it threw. -/
def transitionIn (w : Who) (m : Nat) (S : St) : St × Bool :=
  match S.mgrs[m]? with
  | none => (S, false)
  | some y =>
    if !y.d.isIn then (abortOpt y.outRun S, false) else
    let S := if y.d.isOut then S else abortOpt y.inRun S
    let (S, t) := getConfig C w true m S
    if t then (S, true) else
    let r := S.runs.length
    let S := runTransition C m y.i y.d true y.outRun none S
    (setMgr m (fun y => (y.cfg, some r, y.outRun)) S, false)

/-- TransitionOut (sec-transitionout) for the manager `m`, reporting to the pending removal `p`. -/
def transitionOut (w : Who) (p m : Nat) (S : St) : St × Bool :=
  match S.mgrs[m]? with
  | none => (S, false)
  | some y =>
    if !y.d.isOut then (setMgr m (fun y => (false, y.inRun, y.outRun)) (decr p S), false) else
    let (S, t) := getConfig C w false m S
    if t then (S, true) else
    let r := S.runs.length
    let S := runTransition C m y.i y.d false y.inRun (some p) S
    (setMgr m (fun y => (y.cfg, y.inRun, some r)) S, false)

/-- Performs `f` for each manager, up to the first that throws. -/
def forMs (f : Nat → St → St × Bool) : List Nat → St → St × Bool
  | [], S => (S, false)
  | m :: ms, S =>
    let (S, t) := f m S
    if t then (S, true) else forMs f ms S

/-- TransitionsOf (sec-transitionsof): the managers whose directive is global or whose element is
    directly in the content (`direct`), without the content that is already being removed. -/
def tOf (S : St) (direct : Bool) : Tree → List Nat
  | .nil => []
  | .el _ ms k r => ms.filter (fun m => match S.mgrs[m]? with
      | some y => y.d.global || direct
      | none => false) ++ tOf S direct k ++ tOf S direct r
  | .blk _ k _ _ u r => tOf S (direct && !k.scoping) u ++ tOf S direct r
  | .unit _ st k r => (if st = .on then tOf S direct k else []) ++ tOf S direct r
  | .bnd _ _ _ k r => tOf S direct k ++ tOf S direct r
  | .comp _ k r => tOf S direct k ++ tOf S direct r
  | .eff _ _ r => tOf S direct r

/-! ## Destruction (sec-destroyeffect) -/

/-- The teardown of BindThis (sec-bindthis, bind.this.destroy). -/
def unbind (i : Nat) (S : St) : St := match S.els[i]?.bind (·.d.bind) with
  | some b => if S.sc.binds.lookup b = some i then emit (.unbound b i) S else S
  | none => S

/-- StopTransitions (sec-stoptransitions) for one manager. -/
def stopMgr (S : St) (m : Nat) : St := match S.mgrs[m]? with
  | some y => abortOpt y.outRun (abortOpt y.inRun S)
  | none => S

/-- Destroys content: the runs of its elements are aborted, its `bind:this` variables become null, and
    its pending removals are cancelled. -/
def destroy : Tree → St → St
  | .nil, S => S
  | .el i ms k r, S => destroy r (destroy k (unbind i (ms.foldl stopMgr S)))
  | .blk _ _ _ _ u r, S => destroy r (destroy u S)
  | .unit _ st k r, S =>
    let S := match st with
      | .leaving p => { S with pends := S.pends.modify p (fun x => { x with live := false }) }
      | .on => S
    destroy r (destroy k S)
  | .bnd _ _ _ k r, S => destroy r (destroy k S)
  | .comp _ k r, S => destroy r (destroy k S)
  | .eff _ _ r, S => destroy r S

/-! ## Instantiation (sec-instantiatefragment) -/

/-- A user effect that waits for the end of the traversal (sec-scheduleeffect): BindThis, the attachment
    that adds listeners, the intro of the manager `m` of the element `i`, or a `$effect`. -/
inductive Q where
  | bind (b i : Nat)
  | attach (i : Nat)
  | intro (m i : Nat)
  | user (e : Nat) (c : Code)
  deriving DecidableEq, Repr

/-- MaybeScheduleIntro (sec-maybescheduleintro): `inn` tells whether the innermost scoping block around
    the element has completed its first run (`none` without one). -/
def schedules (ie : Bool) (inn : Option Bool) (d : Dir) : Bool :=
  ie && d.isIn && (d.global || inn.getD true)

/-- Where content is created: the elements and the boundaries around it, and the arguments of
    MaybeScheduleIntro. -/
structure Pos where
  anc : List Nat := []
  bs : List (Nat × Bool) := []
  inn : Option Bool := none
  ie : Bool := true

/-- The numbers of the managers that a new element with the directives `ds` gets. -/
def newMs (S : St) (ds : List Dir) : List Nat := (List.range ds.length).map (· + S.mgrs.length)

/-- The intros that MaybeScheduleIntro schedules for a new element. -/
def introQ (S : St) (P : Pos) (ds : List Dir) (i : Nat) : List Q :=
  ((List.range ds.length).filter (fun j => (ds[j]?.map (schedules P.ie P.inn)).getD false)).map
    (fun j => .intro (j + S.mgrs.length) i)

/-- Creates an element instance with its managers and the listeners of its event attributes. -/
def newEl (d : El) (P : Pos) (S : St) : St :=
  let i := S.els.length
  let S := { S with els := S.els ++ [⟨d, P.anc, P.bs⟩],
                    mgrs := S.mgrs ++ d.dirs.map (fun t => ({ i, d := t } : Mgr)) }
  (d.attrs.filterMap attrLis).foldl (fun S l => emit (.added (nodeOf i) l) S) S

/-- Creates the record of an effect. -/
def newEff (P : Pos) (S : St) : St := { S with effs := S.effs ++ [⟨P.anc, P.bs⟩] }

/-- Creates the `$effect`s of a component (sec-createusereffect); they run after the instantiation. -/
def newUsers (P : Pos) : List Code → St → St × List (Nat × Code)
  | [], S => (S, [])
  | c :: cs, S =>
    let e := S.effs.length
    let S := newEff P { S with dirty := e :: S.dirty }
    let (S, us) := newUsers P cs S
    (S, (e, c) :: us)

/-- Creates one unit for each key, each a fragment of its own: its intros are created at its end. -/
def instU (f : St → St × Tree × List Q × List Q) : List Val → St → St × Tree × List Q
  | [], S => (S, .nil, [])
  | k :: ks, S =>
    let (S, t, q, i) := f S
    let (S, u, q') := instU f ks S
    (S, .unit k .on t u, q ++ i ++ q')

/-- Instantiates a fragment (sec-instantiatefragment, sec-instantiateregularelement,
    sec-createdynamicelement, sec-instantiatecomponent). The result has the user effects that its nodes
    create, and the intros, which the implementation creates at the end of the fragment. The effects of
    `bind:this` and attachments of an element come after those of its content; for a
    `<svelte:element>` they come first, followed by its intros. -/
def inst : Tmpl → Pos → St → St × Tree × List Q × List Q
  | .nil, _, S => (S, .nil, [], [])
  | .el d kids rest, P, S =>
    let i := S.els.length
    let mine := introQ S P d.dirs i
    let ms := newMs S d.dirs
    let S := newEl d P S
    let own := d.bind.toList.map (Q.bind · i) ++ [.attach i]
    let (S, k, qk, ik) := inst kids { P with anc := i :: P.anc } S
    let (S, r, qr, ir) := inst rest P S
    if d.dyn then (S, .el i ms k r, (own ++ mine) ++ (qk ++ ik) ++ qr, ir)
    else (S, .el i ms k r, qk ++ own ++ qr, ik ++ mine ++ ir)
  | .blk k x body rest, P, S =>
    let e := S.effs.length
    let S := runEff C e [.read (.src x)] (newEff P S)
    let (S, u, qu) := instU
      (inst body { P with inn := if k.scoping then some false else P.inn }) (k.keys (envVal S.env x)) S
    let (S, r, qr, ir) := inst rest P S
    (S, .blk e k x body u r, qu ++ qr, ir)
  | .bnd able kids rest, P, S =>
    let b := S.nb
    let (S, k, qk, ik) := inst kids { P with bs := (b, able) :: P.bs } { S with nb := b + 1 }
    let (S, r, qr, ir) := inst rest P S
    (S, .bnd b able false k r, qk ++ ik ++ qr, ir)
  | .comp cs kids rest, P, S =>
    let (S, us) := newUsers P cs S
    let (S, k, qk, ik) := inst kids P S
    let (S, r, qr, ir) := inst rest P S
    (S, .comp us k r, qk ++ ik ++ us.map (fun u => .user u.1 u.2) ++ qr, ir)
  | .txt c rest, P, S =>
    let e := S.effs.length
    let S := runEff C e c (newEff P S)
    let (S, r, qr, ir) := inst rest P S
    (S, .eff e c r, qr, ir)

/-! ## Updates (sec-updatebranchslot, sec-createeachblock) -/

/-- PauseTransitions (sec-pausetransitions) of the content `kids` of the block `e`: the state, whether
    a transition function threw, the number of the removal, and whether it has ended already. -/
def pause (e : Nat) (kids : Tree) (S : St) : St × Bool × Nat × Bool :=
  let ms := tOf S true kids
  let p := S.pends.length
  let S := { S with pends := S.pends ++ [({ remaining := ms.length, done := ms.isEmpty } : Pend)] }
  let (S, t) := forMs (transitionOut C (.block e) p) ms S
  (S, t, p, (S.pends[p]?.map (·.done)).getD false)

/-- ResumeTransitions (sec-resumetransitions) of content that the removal `p` was removing. -/
def resume (e p : Nat) (kids : Tree) (S : St) : St × Bool :=
  let S := { S with pends := S.pends.modify p (fun x => { x with live := false }) }
  forMs (transitionIn C (.block e)) (tOf S true kids) S

/-- The keys of the units of a block. -/
def Tree.keys : Tree → List Val
  | .unit k _ _ r => k :: r.keys
  | _ => []

/-- Whether a block shows content that is not being removed. -/
def Tree.shows : Tree → Bool
  | .unit _ st _ r => st == .on || r.shows
  | _ => false

/-- Appends content (the units of a block). -/
def Tree.append : Tree → Tree → Tree
  | .nil, u => u
  | .el i ms k r, u => .el i ms k (r.append u)
  | .blk e k x b us r, u => .blk e k x b us (r.append u)
  | .unit k s c r, u => .unit k s c (r.append u)
  | .bnd b a f k r, u => .bnd b a f k (r.append u)
  | .comp us k r, u => .comp us k (r.append u)
  | .eff e c r, u => .eff e c (r.append u)

/-- The context in which the update of the block `e` runs (sec-updatereaction). -/
def inBlock {α : Type} (e : Nat) (f : St → St × α) (S : St) : St × α :=
  inCtx (some (.eff e)) (some (.eff e)) false f S

/-- The run of a block `e` with the units `u` in a flush: it reads its variable, and creates the units of the
    keys that it does not show yet. A `<svelte:element>` that replaces its element creates the new one
    with intros disabled (transition.svelte-element.replace). The result has the keys that the block
    now shows, the new units and their user effects. -/
def rerun (e : Nat) (k : Kind) (x : Nat) (body : Tmpl) (u : Tree) (S : St) :
    St × List Val × Tree × List Q :=
  let S := runEff C e [.read (.src x)] S
  let ks := k.keys (envVal S.env x)
  let P : Pos := { anc := (S.effs[e]?.map (·.anc)).getD [], bs := (S.effs[e]?.map (·.bs)).getD [],
                   inn := some true, ie := !(k == .dyn && u.shows) }
  let (S, n, q) := instU (inst C body P) (ks.filter (fun k => !u.keys.contains k)) S
  (S, ks, n, q)

/-- The traversal of a flush (sec-traverseeffecttree) through content: effects that have to run are run
    (blocks and text expressions) or collected (`$effect`s). `sel` is given for the units of a block
    whose update runs: the block and the keys that it now shows; a unit without its key is removed
    (sec-pausetransitions), or destroyed at once when a `<svelte:element>` replaces its element (`now`,
    transition.svelte-element.replace); a unit that is being removed and whose key is shown again is
    resumed. The content of units that are being removed is not updated.

    The last result tells whether an exception is on its way out: it ends the update of the blocks
    around it, up to the first boundary that can handle it (sec-invokeerrorboundary), whose content is
    then destroyed. -/
def upd (sel : Option (Nat × List Val × Bool)) : Tree → St → St × Tree × List Q × Bool
  | .nil, S => (S, .nil, [], false)
  | .el i ms k r, S =>
    let (S, k, q, t) := upd none k S
    if t then (S, .el i ms k r, q, true) else
    let (S, r, q', t) := upd none r S
    (S, .el i ms k r, q ++ q', t)
  | .comp us k r, S =>
    let q0 := (us.filter (fun u => S.dirty.contains u.1)).map (fun u => Q.user u.1 u.2)
    let (S, k, q, t) := upd none k S
    if t then (S, .comp us k r, q0 ++ q, true) else
    let (S, r, q', t) := upd none r S
    (S, .comp us k r, q0 ++ q ++ q', t)
  | .eff e c r, S =>
    let S := if S.dirty.contains e then runEff C e c S else S
    let (S, r, q, t) := upd none r S
    (S, .eff e c r, q, t)
  | .bnd b able f k r, S =>
    let (S, k, q, t) := upd none k S
    if t && !able then (S, .bnd b able f k r, q, true) else
    let (S, k, f) := if t then (destroy k (emit (.fail b) S), Tree.nil, true) else (S, k, f)
    let (S, r, q', t) := upd none r S
    (S, .bnd b able f k r, q ++ q', t)
  | .blk e k x body u r, S =>
    if S.dirty.contains e then
      let (S, ks, n, qn) := rerun C e k x body u S
      let (S, u, q, t) := upd (some (e, ks, k == .dyn && !ks.isEmpty)) u S
      if t then (S, .blk e k x body (u.append n) r, qn ++ q, true) else
      let (S, r, q', t) := upd none r S
      (S, .blk e k x body (u.append n) r, qn ++ q ++ q', t)
    else
      let (S, u, q, t) := upd none u S
      if t then (S, .blk e k x body u r, q, true) else
      let (S, r, q', t) := upd none r S
      (S, .blk e k x body u r, q ++ q', t)
  | .unit key st k r, S =>
    match sel, st with
    | some (e, ks, now), .on =>
      if ks.contains key then
        let (S, k, q, t) := upd none k S
        if t then (S, .unit key .on k r, q, true) else
        let (S, r, q', t) := upd sel r S
        (S, .unit key .on k r, q ++ q', t)
      else if now then
        upd sel r (destroy k S)
      else
        let (S, t, p, done) := inBlock e (pause C e k) S
        if t then (S, .unit key (.leaving p) k r, [], true) else
        if done then
          let S := destroy k S
          upd sel r S
        else
          let (S, r, q', t) := upd sel r S
          (S, .unit key (.leaving p) k r, q', t)
    | some (e, ks, _), .leaving p =>
      if ks.contains key then
        let (S, t) := inBlock e (resume C e p k) S
        if t then (S, .unit key .on k r, [], true) else
        let (S, k, q, t) := upd none k S
        if t then (S, .unit key .on k r, q, true) else
        let (S, r, q', t) := upd sel r S
        (S, .unit key .on k r, q ++ q', t)
      else
        let (S, r, q', t) := upd sel r S
        (S, .unit key st k r, q', t)
    | none, .on =>
      let (S, k, q, t) := upd none k S
      if t then (S, .unit key .on k r, q, true) else
      let (S, r, q', t) := upd none r S
      (S, .unit key .on k r, q ++ q', t)
    | none, .leaving _ =>
      let (S, r, q', t) := upd none r S
      (S, .unit key st k r, q', t)

/-! ## User effects and their exceptions -/

/-- The way of an exception of the intro of an element through content: the element is not there
    (`no`), the exception leaves the content (`up`), or a boundary of the content has handled it. -/
inductive Way where
  | no | up | done
  deriving DecidableEq, Repr

/-- InvokeErrorBoundary (sec-invokeerrorboundary) from the element `i`: outwards to the first boundary
    that can handle the exception, whose content is destroyed. -/
def failT (i : Nat) : Tree → St → St × Tree × Way
  | .nil, S => (S, .nil, .no)
  | .el j ms k r, S =>
    if j = i then (S, .el j ms k r, .up) else
    match failT i k S with
    | (S, k, .no) => let (S, r, w) := failT i r S; (S, .el j ms k r, w)
    | (S, k, w) => (S, .el j ms k r, w)
  | .blk e kd x body u r, S =>
    match failT i u S with
    | (S, u, .no) => let (S, r, w) := failT i r S; (S, .blk e kd x body u r, w)
    | (S, u, w) => (S, .blk e kd x body u r, w)
  | .unit key st k r, S =>
    match failT i k S with
    | (S, k, .no) => let (S, r, w) := failT i r S; (S, .unit key st k r, w)
    | (S, k, w) => (S, .unit key st k r, w)
  | .comp us k r, S =>
    match failT i k S with
    | (S, k, .no) => let (S, r, w) := failT i r S; (S, .comp us k r, w)
    | (S, k, w) => (S, .comp us k r, w)
  | .eff e c r, S => let (S, r, w) := failT i r S; (S, .eff e c r, w)
  | .bnd b able f k r, S =>
    match failT i k S with
    | (S, k, .no) => let (S, r, w) := failT i r S; (S, .bnd b able f k r, w)
    | (S, k, .up) =>
      if able then (destroy k (emit (.fail b) S), .bnd b able true .nil r, .done)
      else (S, .bnd b able f k r, .up)
    | (S, k, .done) => (S, .bnd b able f k r, .done)

/-- An exception that no boundary handles leaves the flush (reactivity.error.effect-no-boundary). -/
def halt (S : St) : St := { emit .uncaught S with halted := true }

/-- Runs one user effect, unless its element or component has been destroyed (sec-runusereffects). An
    intro runs TransitionIn as an effect, inside `untrack` (sec-maybescheduleintro step 3). -/
def runQ1 (S : St) : Q → St
  | .bind b i => if S.tree.els.contains i then emit (.bound b i) S else S
  | .attach i => if S.tree.els.contains i then
      match S.els[i]? with
      | some x => x.d.natives.foldl
          (fun S n => emit (.added (nodeOf i) (.native n.1 n.2.1 n.2.2)) S) S
      | none => S
    else S
  | .user e c => if S.tree.users.contains e && S.dirty.contains e then runEff C e c S else S
  | .intro m i => if S.tree.els.contains i then
      let (S, t) := inCtx (some (.intro m)) (some (.intro m)) true (transitionIn C (.target i) m) S
      if t then
        match failT i S.tree S with
        | (S, tr, .done) => { S with tree := tr }
        | (S, _, _) => halt S
      else S
    else S

/-- Runs the user effects in order, until an exception leaves the flush. -/
def runQ : List Q → St → St
  | [], S => S
  | q :: qs, S => if S.halted then S else runQ qs (runQ1 C S q)

/-! ## Operations -/

/-- Removes the units whose removal has ended (sec-outros). -/
def sweep : Tree → St → St × Tree
  | .nil, S => (S, .nil)
  | .el i ms k r, S =>
    let (S, k) := sweep k S; let (S, r) := sweep r S; (S, .el i ms k r)
  | .blk e kd x body u r, S =>
    let (S, u) := sweep u S; let (S, r) := sweep r S; (S, .blk e kd x body u r)
  | .unit key st k r, S =>
    match st with
    | .on => let (S, k) := sweep k S; let (S, r) := sweep r S; (S, .unit key .on k r)
    | .leaving p =>
      if (S.pends[p]?.map (·.done)).getD false then sweep r (destroy k S)
      else let (S, r) := sweep r S; (S, .unit key (.leaving p) k r)
  | .bnd b a f k r, S =>
    let (S, k) := sweep k S; let (S, r) := sweep r S; (S, .bnd b a f k r)
  | .comp us k r, S =>
    let (S, k) := sweep k S; let (S, r) := sweep r S; (S, .comp us k r)
  | .eff e c r, S => let (S, r) := sweep r S; (S, .eff e c r)

/-- The writes of a flush, and the effects that they make dirty: those with a dependency whose value
    changed (sec-set, sec-markreactions). -/
def write (ws : List (Nat × Val)) (S : St) : St :=
  let env := ws.reverse ++ S.env
  { S with env := env, dirty := S.dirty ++ S.deps.filterMap (fun d => match d.1 with
      | .eff e => if sigVal C S.env d.2 = sigVal C env d.2 then none else some e
      | .intro _ => none) }

/-- An operation: `flush` writes state variables and flushes; `fire r` is the end of the Web Animation
    of the run `r`; `listen` is a call of `addEventListener` on the document, the Window or an element. -/
inductive Op where
  | flush (ws : List (Nat × Val))
  | fire (r : Nat)
  | listen (x : Nat) (type : String) (capture : Bool) (h : HD)

/-- The end of the delay or of the duration of a run (sec-runtransition steps 6 and 7, sec-startrun). -/
def fireRun (r : Nat) (S : St) : St := match S.runs[r]? with
  | none => S
  | some x =>
    if x.aborted then S else
    match x.phase with
    | .wait => startRun C r ((S.mgrs[x.m]?.map (·.d.dur)).getD 0) S
    | .play => finishRun C r S
    | .fin => S

/-- Performs an operation; after an exception that left the flush nothing happens. -/
def step (S : St) (o : Op) : St :=
  if S.halted then S else
  match o with
  | .flush ws =>
    let (S, t, q, thrown) := upd C none S.tree (write C ws S)
    let S := { S with tree := t }
    if thrown then halt S else runQ C q S
  | .fire r =>
    let S := fireRun C r S
    let (S, t) := sweep S.tree S
    { S with tree := t }
  | .listen x type capture h => emit (.added x (.native type capture h)) S

/-- `mount` (sec-term-mount) and the flush after it. -/
def mount (env : List (Nat × Val)) : St :=
  let (S, t, q, i) := inst C C.prog { ie := C.intro } { env := env }
  runQ C (q ++ i) { S with tree := t }

/-- The states after `mount` and any operations. -/
inductive Reach : St → Prop
  | mount (env : List (Nat × Val)) : Reach (mount C env)
  | step {S : St} (h : Reach S) (o : Op) : Reach (step C S o)

end SvelteRender.Pkg13Transitions04
