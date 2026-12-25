/-
  Annex D.6 (SvelteRender), work package 13-transitions-03: when and how a transition function is
  called (sec-transition-functions).

  The machine `St` extends the transition machine of `MotionUnits.lean`: it keeps its state
  (`UState`: elements, transition managers, transition runs, pending removals, the tree of removable
  units) and its functions for runs (StartRun, FinishRun, AbortRun, the closure of
  PauseTransitions), for the instantiation and the destruction of content, for failed boundaries and
  for the fake clock, and it replaces everything between a request of a transition and the start of
  its run:

  * a parameters expression (`PExp`) is an expression over state variables, deriveds of the root
    component, which the reactivity machine `SvelteReactivity.XM` evaluates lazily, and deriveds of the
    component whose content is removed (transition.params.lazy). A derived whose owner is paused by the
    outro and that was evaluated before keeps its last value (derived.inert.paused);
  * a parameter value may be `undefined` or `null`; the second argument is then a new object with an
    identity of its own and without properties, to which the transition function may add some
    (transition.fn.params-default);
  * a configuration is a value with optional properties (`Raw`), read with the defaults of
    sec-transition-configuration (`Config.ofRaw`, transition.config.defaults);
  * the intros of new content are effects that run after the blocks of the flush have been updated and
    the content has been inserted (sec-maybescheduleintro step 3), in document order;
  * a deferred configuration is called by a task of a microtask queue, which the flush drains after all
    its requests (transition.fn.deferred);
  * the history `hist` records, newest first, what the flushes do: writes, insertions, removals, requests of
    transitions, calls of transition functions with their arguments, calls of deferred configurations,
    RunTransition and the end of intros. The theorems of `Pkg13Transitions03Reqs.lean` are statements about this
    history on every reachable state.

  As sec-gettransitionconfiguration says, a manager keeps a configuration that is `undefined` or `null` like any other;
  svelte 5.59.2 calls the transition function again instead (observable only when an outro that has finished
  waits for others and its content is selected again).

  Simplifications: `<svelte:element>` keeps its tag, `later` content is not shown, and `animate:`
  directives do not play (all three are in `MotionUnits.lean`); the initial styles of an intro
  (step 6.a of sec-runtransition) are applied when the run is created and not by a microtask; a derived of
  removed content is evaluated at every read that is not inert (that it is memoized is not observable
  here, its function being pure).
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.MotionUnitsInv
import SvelteReactivity.MachineBase

set_option linter.unusedSectionVars false

namespace SvelteRender.Pkg13Transitions03

open Lean.Grind
open SvelteReactivity (Sig Prog Graph)
open SvelteRender.Motion (Config)
open SvelteRender.MotionU (Val UDir UNode USt INode IUnit UState UCtx URun UMgr UPend truthy)

/-! ## Values, deriveds and parameters expressions (transition.params.lazy) -/

/-- A derived function: a literal, a state variable, a derived of the root component, a sum. The value
    `[]` is `undefined`, `[0]` is `null`, `[n + 1]` is the number `n`, and any other list is an array. -/
inductive DExp where
  | lit (v : Val)
  | src (v : Nat)
  | der (d : Nat)
  | add (a b : DExp)
  deriving Repr, Inhabited

/-- A parameters expression (sec-transition-directive-static-semantics): it may also read the derived
    `loc d` of the component whose content is the element. -/
inductive PExp where
  | lit (v : Val)
  | src (v : Nat)
  | der (d : Nat)
  | loc (d : Nat)
  | add (a b : PExp)
  deriving Repr, Inhabited

/-- The sum of two numbers; `undefined` when an operand is not a number (such operands are not
    generated in tests). -/
def addV : Val → Val → Val
  | [a + 1], [b + 1] => [a + b + 1]
  | _, _ => []

/-- `undefined` or `null` (sec-gettransitionconfiguration step 3.c). -/
def nullish (v : Val) : Bool := v == [] || v == [0]

/-- The program of a derived function (sec-derived-runtime-client): its reads, then `k` on its value.
    A derived reads only deriveds with a smaller number than `n`. -/
def DExp.prog (n : Nat) : DExp → (Val → Prog Val) → Prog Val
  | .lit v, k => k v
  | .src v, k => .read (.src v) k
  | .der d, k => if d < n then .read (.der d) k else k []
  | .add a b, k => a.prog n (fun x => b.prog n (fun y => k (addV x y)))

/-- The deriveds of the root component as a graph of the reactivity machine. -/
def graphOf (globs : List DExp) : Graph Val where
  fn d := (globs.getD d (.lit [])).prog d .pure
  eff _ := .done
  nEff := 0

/-- The state of the sources and deriveds (sec-reactivity-derived-records). -/
abbrev DS := SvelteReactivity.XM.DS Val Unit Unit

/-- The deriveds of the root component in the reactivity machine. -/
abbrev xg (globs : List DExp) : SvelteReactivity.XM.XGraph Val Unit Unit :=
  SvelteReactivity.XM.ofBase (graphOf globs) (fun a b => a == b) () (fun _ => false)

/-- Get of a signal of the root component (sec-get). -/
def readSig (globs : List DExp) (s : Sig) (ds : DS) : DS × Val :=
  let r := SvelteReactivity.XM.get (xg globs) s ds
  (r.1, match r.2 with | .ok v => v | .error _ => [])

/-- Evaluates the function of a derived of removed content (sec-evaluatederived). -/
def evalD (globs : List DExp) : DExp → DS → DS × Val
  | .lit v, ds => (ds, v)
  | .src v, ds => readSig globs (.src v) ds
  | .der d, ds => readSig globs (.der d) ds
  | .add a b, ds =>
    let (ds, x) := evalD globs a ds
    let (ds, y) := evalD globs b ds
    (ds, addV x y)

/-- The values that the deriveds of the components of elements hold: element instance, derived. -/
abbrev Locs := List ((Nat × Nat) × Val)

/-- Evaluates a parameters expression of element `iid`. `inert` says that the content of the element is
    being removed: a derived of its component that has a value in `old` then keeps it
    (derived.inert.paused), and one that nothing has read is evaluated now
    (transition.params.lazy). -/
def evalP (globs locs : List DExp) (iid : Nat) (inert : Bool) (old : Locs) :
    PExp → DS × Locs → (DS × Locs) × Val
  | .lit v, s => (s, v)
  | .src v, (ds, l) => let (ds, x) := readSig globs (.src v) ds; ((ds, l), x)
  | .der d, (ds, l) => let (ds, x) := readSig globs (.der d) ds; ((ds, l), x)
  | .loc d, (ds, l) =>
    match (if inert then old.lookup (iid, d) else none) with
    | some v => ((ds, l), v)
    | none =>
      let (ds, x) := evalD globs (locs.getD d (.lit [])) ds
      ((ds, ((iid, d), x) :: l), x)
  | .add a b, s =>
    let (s, x) := evalP globs locs iid inert old a s
    let (s, y) := evalP globs locs iid inert old b s
    (s, addV x y)

/-- The deriveds of the component of the element that an expression reads. -/
def PExp.locs : PExp → List Nat
  | .loc d => [d]
  | .add a b => a.locs ++ b.locs
  | _ => []

/-! ## Transition configurations (sec-transition-configuration) -/

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

/-- An object that a transition function returns: `none` for a property that is absent or
    `undefined`; for `css` and `tick`, whether there is a function. -/
structure Raw (F : Type) where
  delay : Option F := none
  duration : Option F := none
  easing : Option (F → F) := none
  css : Bool := false
  tick : Bool := false

/-- Reads the properties of a configuration with their defaults (sec-transition-configuration,
    transition.config.defaults); the configuration `none` is `undefined` or `null`. -/
def _root_.SvelteRender.Motion.Config.ofRaw (c : Option (Raw F)) : Config F :=
  let r := c.getD {}
  ⟨r.delay.getD 0, r.duration.getD 0, r.easing.getD (fun t => t), r.css, r.tick⟩

/-- What a call of a transition function gives (sec-transition-functions): the configuration with an
    index, a deferred configuration, with the configurations that it returns for `in` and for `out`
    (sec-transition-deferred), or an exception (transition.fn.error). -/
inductive Ret where
  | plain (c : Nat)
  | deferred (cIn cOut : Nat)
  | throws
  deriving Repr, DecidableEq, Inhabited

/-! ## The history -/

/-- The `direction` of the third argument (sec-gettransitionconfiguration step 2). -/
inductive Dir where
  | both | in_ | out
  deriving Repr, DecidableEq

/-- The direction of a directive: "both" for `transition:`, "in" for `in:`, "out" for `out:`. -/
def dirOf (d : UDir) : Dir := if d.isIn && d.isOut then .both else if d.isIn then .in_ else .out

/-- The second argument of a call: the value of the parameters expression, or the new empty object with
    the identity `id` (sec-gettransitionconfiguration step 3.c). -/
inductive Arg where
  | val (v : Val)
  | obj (id : Nat)
  deriving Repr, DecidableEq

/-- A call of a transition function (sec-gettransitionconfiguration step 3): the element, the function,
    the value of the parameters expression, the second argument, the own properties that it has at the call when
    it is an object that GetTransitionConfiguration created, the direction, whether the element is in the
    document at the call, the number of the call, which names the configuration obtained, and the result. -/
structure Call where
  el : Nat
  fn : Nat
  raw : Val
  arg : Arg
  props : List (String × Val)
  dir : Dir
  inDoc : Bool
  cid : Nat
  ret : Ret
  deriving Repr, DecidableEq

/-- What the client does. A manager is given by its number `m`; `intro` is the direction of a
    transition (true: TransitionIn).
    * `write v x`: a flush writes the variable `v`;
    * `insert es ms`: content with the elements `es` is inserted into the document, and
      MaybeScheduleIntro schedules the intros of the managers `ms`;
    * `pause es ms`, `resume es ms`: a unit with the elements `es` is being removed (is selected again),
      with TransitionsOf `ms`;
    * `request m el d intro`: TransitionIn or TransitionOut of a manager;
    * `call m c`: GetTransitionConfiguration calls the transition function;
    * `run r m intro cid`: RunTransition creates run `r` with the configuration obtained by call `cid`;
    * `drain`: the flush starts to drain the microtask queue;
    * `deferred r intro c`: the deferred configuration is called for run `r` and returns `c`;
    * `introEnd m r`: the intro `r` finishes and TransitionIn empties [[Config]]. -/
inductive Ev where
  | flushStart
  | flushEnd
  | write (v : Nat) (x : Val)
  | insert (es ms : List Nat)
  | pause (es ms : List Nat)
  | resume (es ms : List Nat)
  | request (m el : Nat) (d : UDir) (intro : Bool)
  | call (m : Nat) (c : Call)
  | run (r m : Nat) (intro : Bool) (cid : Nat)
  | drain
  | deferred (r : Nat) (intro : Bool) (c : Nat)
  | introEnd (m r : Nat)
  deriving Repr, DecidableEq

/-! ## The state -/

/-- A task of the microtask queue: the call of the deferred configuration of run `r`. -/
structure Task where
  r : Nat
  cIn : Nat
  cOut : Nat
  deriving Repr, DecidableEq

/-- The state of the client: the state of `MotionUnits.lean`, the sources and deriveds of the root
    component, the values of the deriveds of removable content, the elements inserted so far, the
    history (newest first), the scheduled intros, the microtask queue, the configurations obtained so
    far, and the objects created for parameters, with their own properties. -/
structure St (F : Type) where
  u : UState F
  ds : DS
  loc : Locs
  inserted : List Nat
  hist : List Ev
  effs : List Nat
  tasks : List Task
  confs : List Ret
  objs : List (List (String × Val))

/-- The fixed part: the template, the configurations, the transition functions (what they return for each
    value of their parameter, the first one for a value without an entry), the parameters expressions, the
    deriveds of the root component and those of each element's component, and the properties that each transition
    function adds to an object that it gets as second argument. -/
structure Ctx (F : Type) where
  prog : List UNode
  raws : List (Option (Raw F))
  fns : List (List Ret)
  pars : List PExp
  globs : List DExp
  locs : List DExp
  restoreAfterNested : Bool
  writes : List (List (String × Val)) := []

/-- The fixed part of the machine of `MotionUnits.lean`. -/
def Ctx.u (C : Ctx F) : UCtx F :=
  { prog := C.prog, cfgs := C.raws.map Config.ofRaw, fns := [], restoreAfterNested := C.restoreAfterNested }

/-- What the transition function `f` returns for the second argument `a`. -/
def Ctx.ret (C : Ctx F) (f : Nat) (a : Arg) : Ret :=
  let rs := C.fns.getD f []
  match a with
  | .val [n + 1] => rs.getD n (rs.headD (.plain 0))
  | _ => rs.headD (.plain 0)

variable (C : Ctx F)

namespace St

/-- Adds an entry to the history. -/
def ev (S : St F) (e : Ev) : St F := { S with hist := e :: S.hist }

/-- Whether element `e` is in the document. -/
def inDoc (S : St F) (e : Nat) : Bool := S.u.els.contains e && S.inserted.contains e

end St

/-! ## GetTransitionConfiguration (sec-gettransitionconfiguration) -/

/-- The parameters expression of a directive; a directive without one has the value `undefined`. -/
def Ctx.par (C : Ctx F) (d : UDir) : PExp :=
  match d.parVar with
  | some j => C.pars.getD j (.lit [])
  | none => .lit []

/-- What the transition function `f` does to the objects: it may keep state in the object that it gets. -/
def Ctx.mutate (C : Ctx F) (f : Nat) (a : Arg) (heap : List (List (String × Val))) : List (List (String × Val)) :=
  match a with
  | .obj id => heap.modify id (· ++ C.writes.getD f [])
  | .val _ => heap

/-- The own properties of a second argument that is an object. -/
def Arg.props (heap : List (List (String × Val))) : Arg → List (String × Val)
  | .obj id => heap.getD id []
  | .val _ => []

/-- GetTransitionConfiguration for the manager `m` (with the record `x`), requested by TransitionIn
    (`intro`) or TransitionOut: the configuration it has, or the one that the function reference, evaluated
    now, returns for the parameters, evaluated now. `none` when the function throws. -/
def obtain (S : St F) (m : Nat) (x : UMgr) (intro : Bool) : St F × Option Nat :=
  match x.cfg with
  | some c => (S, some c.1)
  | none =>
    let f := (S.u.var x.dir.fnVar).headD 0
    let r := evalP C.globs C.locs x.el (!intro) S.loc (C.par x.dir) (S.ds, S.loc)
    let heap := if nullish r.2 then S.objs ++ [[]] else S.objs
    let arg := if nullish r.2 then Arg.obj S.objs.length else .val r.2
    let cid := S.confs.length
    let ret := C.ret f arg
    let S1 := { S with
      ds := r.1.1, loc := r.1.2, confs := S.confs ++ [ret], objs := C.mutate f arg heap,
      hist := .call m ⟨x.el, f, r.2, arg, arg.props heap, dirOf x.dir, S.inDoc x.el, cid, ret⟩ :: S.hist }
    if ret = .throws then (S1, none)
    else ({ S1 with u := S1.u.setMgr m (fun y => { y with cfg := some (cid, false) }) }, some cid)

/-! ## RunTransition (sec-runtransition) -/

/-- The entry `introEnd` for run `r`, if FinishRun of an intro that is still active was performed. -/
def endEv (x : URun F) (r : Nat) (hist : List Ev) : List Ev :=
  match x.mgr with
  | some m => if x.intro && x.active then .introEnd m r :: hist else hist
  | none => hist

/-- FinishRun (sec-finishrun) with the end of an intro in the history. -/
def finishRun (S : St F) (r : Nat) : St F :=
  match S.u.run? r with
  | some x => { S with u := MotionU.finishRun C.u S.u r, hist := endEv x r S.hist }
  | none => S

/-- StartRun (sec-startrun), which finishes a run of duration 0 at once (step 5). -/
def startRun (S : St F) (r : Nat) : St F :=
  match S.u.run? r with
  | some x =>
    let u := MotionU.startRun C.u S.u r
    { S with u, hist := if (u.run? r).any (fun y => MotionU.Phase.isFin y.phase) then endEv x r S.hist else S.hist }
  | none => S

/-- The new run of RunTransition (steps 1 to 3): it replaces its counterpart, which is deactivated. -/
def pushRun (S : St F) (el m : Nat) (intro : Bool) (cp pend : Option Nat) : St F :=
  let nr : URun F := ⟨el, some m, intro, 0, cp, .wait S.u.now, true, false, false, pend⟩
  let u := { S.u with runs := S.u.runs ++ [nr] }
  { S with u := match cp with
    | some q => u.setRun q (fun x => { x with active := false })
    | none => u }

/-- Steps 4 to 6 of RunTransition for run `r` with the configuration of index `c`: a run without delay and
    duration starts at once; otherwise it waits for its delay, and an intro without counterpart has its
    initial state. -/
def begin (S : St F) (r c : Nat) : St F :=
  match S.u.run? r with
  | none => S
  | some x =>
    let cf := C.u.cfg c
    let S := { S with u := S.u.setRun r (fun x => { x with cfg := c, phase := .wait (S.u.now + cf.delay) }) }
    if cf.immediate then startRun C S r
    else if x.intro && x.cp.isNone then
      let u := if cf.tick then S.u.addLog x.el (.tick 0) else S.u
      { S with u := u.setRun r (fun x => { x with styled := cf.css }) }
    else S

/-- RunTransition with the configuration obtained by call `cid`: a deferred configuration is called by a task
    of the microtask queue (step 2). -/
def runTransition (S : St F) (el m : Nat) (intro : Bool) (cid : Nat) (cp pend : Option Nat) : St F :=
  let r := S.u.runs.length
  let S := (pushRun S el m intro cp pend).ev (.run r m intro cid)
  match S.confs.getD cid .throws with
  | .plain c => begin C S r c
  | .deferred a b => { S with tasks := S.tasks ++ [⟨r, a, b⟩] }
  | .throws => S

/-- The task of a deferred run (step 2.b of sec-runtransition): it does nothing for an aborted run;
    otherwise the deferred configuration is called with the direction of the run, and the run plays
    the configuration that it returns. -/
def doTask (S : St F) (t : Task) : St F :=
  match S.u.run? t.r with
  | none => S
  | some x =>
    if x.aborted then S
    else
      let c := if x.intro then t.cIn else t.cOut
      begin C (S.ev (.deferred t.r x.intro c)) t.r c

/-- Drains the microtask queue (sec-flush). -/
def drain (S : St F) : St F :=
  S.tasks.foldl (doTask C) { S with tasks := [], hist := .drain :: S.hist }

/-! ## TransitionIn and TransitionOut (sec-transitionin, sec-transitionout) -/

/-- TransitionIn. After an exception of a transition function nothing else happens in the flush. -/
def transitionIn (S : St F) (m : Nat) : St F :=
  if S.u.failed then S else
  match S.u.mgr? m with
  | none => S
  | some x =>
    let S := { S with u := { S.u with inert := S.u.inert.filter (· != x.el) },
                      hist := .request m x.el x.dir true :: S.hist }
    if !x.dir.isIn then
      match x.outroRun with
      | some r =>
        let u := MotionU.abortRun S.u r
        { S with u := match u.run? r with
          | some y => if !y.intro && (C.u.cfg y.cfg).tick then u.addLog x.el (.tick 1) else u
          | none => u }
      | none => S
    else
      let S := { S with u := if !x.dir.isOut then MotionU.abortOpt S.u x.introRun else S.u }
      let r := S.u.runs.length
      match obtain C S m x true with
      | (S, none) => { S with u := { S.u with failed := true } }
      | (S, some cid) =>
        let S := runTransition C S x.el m true cid x.outroRun none
        { S with u := S.u.setMgr m (fun y => { y with introRun := some r }) }

/-- TransitionOut reporting to the pending removal `p`. -/
def transitionOut (p : Nat) (S : St F) (m : Nat) : St F :=
  if S.u.failed then S else
  match S.u.mgr? m with
  | none => S
  | some x =>
    let S := { S with hist := .request m x.el x.dir false :: S.hist }
    if !x.dir.isOut then
      { S with u := (MotionU.decr S.u p).setMgr m (fun y => { y with cfg := none }) }
    else
      let S := { S with u := { S.u with inert := x.el :: S.u.inert.filter (· != x.el) } }
      let r := S.u.runs.length
      match obtain C S m x false with
      | (S, none) => { S with u := { S.u with failed := true } }
      | (S, some cid) =>
        let S := runTransition C S x.el m false cid x.introRun (some p)
        { S with u := S.u.setMgr m (fun y => { y with outroRun := some r }) }

/-! ## Creating, removing and resuming units -/

mutual
/-- The elements of content with their managers, in document order. -/
def nodesL : List INode → List (Nat × List Nat)
  | [] => []
  | .el iid ms kids :: rest => (iid, ms) :: nodesL kids ++ nodesL rest
  | .slot _ us :: rest => nodesU us ++ nodesL rest
/-- The elements of units with their managers. -/
def nodesU : List IUnit → List (Nat × List Nat)
  | [] => []
  | .mk _ _ _ kids :: rest => nodesL kids ++ nodesU rest
end

/-- The element instances of content. -/
def elsOf (l : List INode) : List Nat := (nodesL l).map (·.1)
/-- The transition managers of content. -/
def mansOf (l : List INode) : List Nat := (nodesL l).flatMap (·.2)

/-- Creates content (sec-instantiatefragment) and inserts it into the document; the intros that
    MaybeScheduleIntro schedules (step 3) are effects of the flush. -/
def create (S : St F) (inn : Option Bool) (path : List Nat) (kids : List UNode) : St F × List INode :=
  let r := MotionU.instL C.u S.u inn path kids
  ({ S with u := r.1, inserted := S.inserted ++ elsOf r.2.1, effs := S.effs ++ r.2.2,
            hist := .insert (elsOf r.2.1) r.2.2 :: S.hist }, r.2.1)

/-- PauseTransitions of a unit (sec-pausetransitions), as `MotionU.pauseUnit`. -/
def pauseUnit (grp : Option Nat) (S : St F) : IUnit → St F × IUnit
  | .mk k _ _ kids =>
    let ms := MotionU.tOfL S.u true kids
    let p := S.u.pends.length
    let S := { S with u := { S.u with pends := S.u.pends ++ [⟨ms.length, true, ms.isEmpty, S.u.view⟩] },
                      hist := .pause (elsOf kids) ms :: S.hist }
    (ms.foldl (transitionOut C p) S, .mk k (.leaving p) grp kids)

/-- A unit selected again while it is being removed (sec-resumetransitions), as
    `MotionU.resumeUnit`. -/
def resumeUnit (S : St F) : IUnit → St F × IUnit
  | .mk k (.leaving p) _ kids =>
    let ms := MotionU.tOfL S.u true kids
    let S := { S with u := S.u.setPend p (fun x => { x with live := false }),
                      hist := .resume (elsOf kids) ms :: S.hist }
    (ms.foldl (transitionIn C) S, .mk k .on none kids)
  | u => (S, u)

/-- Processes the units of a block in order. -/
def mapU (f : St F → IUnit → St F × IUnit) : St F → List IUnit → St F × List IUnit
  | S, [] => (S, [])
  | S, u :: us =>
    let r := f S u
    let r' := mapU f r.1 us
    (r'.1, r.2 :: r'.2)

/-- Creates a unit for each key of `ks` that no unit has. -/
def addU (create : St F → Val → St F × List INode) : St F → List IUnit → List Val → St F × List IUnit
  | S, us, [] => (S, us)
  | S, us, k :: ks =>
    if us.any (fun u => u.key == k) then addU create S us ks
    else
      let r := create S k
      addU create r.1 (us ++ [.mk k .on none r.2]) ks

/-- The update of a block (sec-updatebranchslot, sec-createeachblock) that wants the units with the keys
    `want`: units that are being removed and wanted are resumed, shown units that are not wanted are paused
    (in the outro group `grp`), the content of the wanted ones is updated, and units are created for new
    keys. -/
def blockUpd (S : St F) (want : List Val) (grp : Option Nat)
    (create : St F → Val → St F × List INode)
    (upd : St F → Val → List INode → St F × List INode) (us : List IUnit) : St F × List IUnit :=
  let r := mapU (fun S u => if want.contains u.key then resumeUnit C S u else (S, u)) S us
  let r := mapU (fun S u => if want.contains u.key then (S, u) else match u.st with
    | .on => pauseUnit C grp S u
    | .leaving _ => (S, u)) r.1 r.2
  let r := mapU (fun S u => if want.contains u.key then
      let q := upd S u.key u.kids
      (q.1, u.withKids q.2)
    else (S, u)) r.1 r.2
  addU create r.1 r.2 want

/-- The update of content after a flush wrote variables, in document order; the content of units that are being
    removed is not updated. -/
def updL (S : St F) (path : List Nat) : List UNode → List INode → St F × List INode
  | [], is => (S, is)
  | .el _ _ _ _ kidsT :: restT, .el iid ms kids :: rest =>
    let a := updL S path kidsT kids
    let b := updL a.1 path restT rest
    (b.1, .el iid ms a.2 :: b.2)
  | .ifb _ v kidsT :: restT, .slot sc us :: rest =>
    let a := blockUpd C S (if truthy (S.u.var v) then [[1]] else []) none
      (fun S _ => create C S (some true) path kidsT) (fun S _ ks => updL S path kidsT ks) us
    let b := updL a.1 path restT rest
    (b.1, .slot sc a.2 :: b.2)
  | .keyb _ v kidsT :: restT, .slot sc us :: rest =>
    let a := blockUpd C S [S.u.var v] none
      (fun S k => create C S (some true) (path ++ [k.headD 0]) kidsT)
      (fun S k ks => updL S (path ++ [k.headD 0]) kidsT ks) us
    let b := updL a.1 path restT rest
    (b.1, .slot sc a.2 :: b.2)
  | .each _ v kidsT :: restT, .slot sc us :: rest =>
    let g := S.u.ngroups
    let a := blockUpd C { S with u := { S.u with ngroups := g + 1 } } ((S.u.var v).map (fun k => [k])) (some g)
      (fun S k => create C S (some true) (path ++ [k.headD 0]) kidsT)
      (fun S k ks => updL S (path ++ [k.headD 0]) kidsT ks) us
    let b := updL a.1 path restT rest
    (b.1, .slot sc a.2 :: b.2)
  | _ :: restT, i :: rest =>
    let b := updL S path restT rest
    (b.1, i :: b.2)
  | _ :: _, [] => (S, [])

/-! ## Flushes and the fake clock -/

/-- Runs the scheduled intros (sec-maybescheduleintro step 3), in document order. -/
def runEffs (S : St F) : St F :=
  ((mansOf S.u.tree).filter S.effs.contains).foldl (transitionIn C) { S with effs := [] }

/-- Processes the runs that are due at or before `T`, as `MotionU.settle`. -/
def settle (S : St F) (T : F) : Nat → St F
  | 0 => S
  | fuel + 1 =>
    match MotionU.nextDue S.u T with
    | none => S
    | some (r, d) =>
      let S := { S with u := { S.u with now := d } }
      let S := match S.u.run? r with
        | some x => match x.phase with
          | .wait _ => startRun C S r
          | _ => finishRun C S r
        | none => S
      settle { S with u := MotionU.sweep S.u } T fuel

/-- The end of a flush: the scheduled intros, a failed boundary, the units whose removal is finished already (without
    a transition, or with outros that finished at once), which are destroyed before the microtasks run, the
    microtasks, the units that these finished and the runs without delay. -/
def finish (S : St F) : St F :=
  let S := runEffs C S
  let S := { S with u := MotionU.failCheck S.u }
  let S := { S with u := MotionU.sweep S.u }
  let S := drain C S
  let S := { S with u := MotionU.sweep S.u }
  let S := settle C S S.u.now (MotionU.fuelOf S.u)
  S.ev .flushEnd

/-- The writes of a flush. -/
def writeAll (S : St F) (writes : List (Nat × Val)) : St F :=
  writes.foldl (fun S w =>
    { S with u := { S.u with env := w :: S.u.env }, ds := SvelteReactivity.XM.setS (xg C.globs) w.1 w.2 S.ds,
             hist := .write w.1 w.2 :: S.hist }) S

/-- A flush that writes variables (sec-flush), as `MotionU.flush`. -/
def flush (S : St F) (writes : List (Nat × Val)) : St F :=
  let view := writes.foldl (fun (acc : List (Nat × Val)) w =>
    if acc.any (·.1 == w.1) then acc else acc ++ [(w.1, S.u.var w.1)]) []
  let S := writeAll C (S.ev .flushStart) writes
  let S := { S with u := { S.u with view, ie := true } }
  if S.u.failed then S.ev .flushEnd else
  let r := updL C S [] C.prog S.u.tree
  finish C { r.1 with u := { r.1.u with tree := r.2 } }

/-- An animation frame at clock time `T`, as `MotionU.frame`. -/
def frame (S : St F) (T : F) : St F :=
  let S := settle C S T (MotionU.fuelOf S.u)
  let u := { S.u with now := T }
  { S with u := (List.range u.runs.length).foldl (fun u r =>
      match u.run? r with
      | some x =>
        match x.phase with
        | .play tm =>
          if !x.aborted && (C.u.cfg x.cfg).tick && tm.start < T then
            u.addLog x.el (.tick (tm.progress T))
          else u
        | _ => u
      | none => u) u }

/-- The state before `mount`. -/
def init (intro : Bool) : St F :=
  { u := ⟨0, [], [], intro, intro, [], [], [], [], [], [], [], [], [], [], false, 0, [], [], [], []⟩,
    ds := .init (fun _ => []), loc := [], inserted := [], hist := [.flushStart], effs := [], tasks := [],
    confs := [], objs := [] }

/-- `mount` (sec-term-mount) with the initial values `env0` of the variables and its intro option. -/
def mount (env0 : List (Nat × Val)) (intro : Bool) : St F :=
  let S := writeAll C (init intro) env0
  let r := create C S none [] C.prog
  finish C { r.1 with u := { r.1.u with tree := r.2, ie := true } }

/-- The states of the client: after `mount`, and after any flushes and animation frames. -/
inductive Reach : St F → Prop where
  | mount (env0 : List (Nat × Val)) (intro : Bool) : Reach (mount C env0 intro)
  | flush {S : St F} (h : Reach S) (writes : List (Nat × Val)) : Reach (flush C S writes)
  | frame {S : St F} (h : Reach S) (T : F) : Reach (frame C S T)

end SvelteRender.Pkg13Transitions03
