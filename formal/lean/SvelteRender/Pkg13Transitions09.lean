/-
  Annex D.6 (SvelteRender), package 13-transitions-09: which outros play, what waits for them, and
  what happens when content is selected again (sec-outros, sec-transition-svelte-element).

  The machine instantiates a template of elements with transition directives in every construct that
  adds and removes content (sec-transition-scopes): the scoping blocks `#if`, `#key`, `#await` and
  `#each`, the render tag, the dynamic component and `<svelte:element>`. A flush updates the content
  from the outside to the inside; a construct that no longer selects a unit performs PauseTransitions
  (sec-pausetransitions) and one that selects a unit again ResumeTransitions (sec-resumetransitions).
  An animation frame moves the clock and destroys the units whose outros have finished, with the
  teardown view of the flush that removed them (sec-outros).

  A transition has a linear easing and no delay, so its position is a number of milliseconds between 0
  and its duration, which grows by 1 per millisecond in an intro and shrinks by 1 in an outro
  (sec-runtransition: a run that reverses another one starts at its position and lasts the rest). The
  timing with delays and easings is in `Pkg13Transitions05.lean` and `Pkg13Transitions07*.lean`. The
  directives, the values of variables and MaybeScheduleIntro are those of the units machine
  (`MotionUnits.lean`).
-/
import SvelteRender.MotionUnits

namespace SvelteRender.Pkg13Transitions09

open MotionU (Val UDir truthy schedulesIntro)

/-! ## Templates -/

/-- The constructs whose content is removable units (sec-transition-scopes). `ifb n els` is an if block
    with `n` clauses `{#if}`, `{:else if}` and possibly an `{:else}`; `each els` a keyed each block,
    possibly with an `{:else}`; `render`, `comp` and `dyn` are a render tag, a dynamic component and a
    `<svelte:element>`. -/
inductive Kind where
  | ifb (n : Nat) (els : Bool)
  | keyb
  | awaitb
  | each (els : Bool)
  | render
  | comp
  | dyn
  deriving Repr, DecidableEq

/-- The scoping blocks (sec-transition-scopes). -/
def Kind.scoping : Kind → Bool
  | .ifb _ _ | .keyb | .awaitb | .each _ => true
  | .render | .comp | .dyn => false

/-- The keys of the units that a construct shows for the value of its expression: the index of the
    selected clause (sec-createifblock), the value of the key (sec-createkeyblock), the state of the
    promise (sec-createawaitblock), the keys of the items, or `[]` for the `{:else}`
    (sec-createeachblock), and the snippet, the component or the tag, unless it is nullish. -/
def Kind.wants : Kind → Val → List Val
  | .ifb n els, v =>
    if 1 ≤ v.headD 0 ∧ v.headD 0 ≤ n then [[v.headD 0]] else if els then [[0]] else []
  | .keyb, v => [v]
  | .awaitb, v => [[min (v.headD 0) 2]]
  | .each els, v => if v.isEmpty then (if els then [[]] else []) else v.map (fun k => [k])
  | .render, v | .comp, v | .dyn, v => if truthy v then [v] else []

/-- A transition directive (sec-transition-directive) with the duration of its configuration. -/
structure Dir extends UDir where
  dur : Nat
  deriving Repr, DecidableEq

/-- What a teardown function of an element reads (transition.outro.teardown-view): a source, or a
    derived, whose value is the list of the values of its dependencies. -/
inductive Rd where
  | src (v : Nat)
  | der (vs : List Nat)
  deriving Repr, DecidableEq

/-- The value that is read when the sources have the values `look`. -/
def Rd.eval (look : Nat → Val) : Rd → Val
  | .src v => look v
  | .der vs => vs.flatMap look

/-- The template. `el id dirs inert td kids next` is an element with its transition directives, the
    `inert` attribute and what its teardown function reads; `slot k v body next` is a construct on the
    variable `v` with the content of each of its units. -/
inductive T where
  | nil
  | el (id : Nat) (dirs : List Dir) (inert : Bool) (td : Option Rd) (kids next : T)
  | slot (k : Kind) (v : Nat) (body : Val → T) (next : T)

/-! ## Transition managers -/

/-- The run of a manager that is not aborted: towards 1 (`up`, an intro) or towards 0 (an outro), from
    the position `x0` at the time `t0`. -/
structure Run where
  up : Bool
  x0 : Nat
  t0 : Nat
  deriving Repr, DecidableEq

/-- A transition manager (sec-createtransitionmanager) with its current run, if it has one: a run that
    was reversed or aborted is not kept. -/
structure Mgr where
  d : Dir
  run : Option Run
  deriving Repr, DecidableEq

/-- The position of a transition: its progress × its duration (sec-transition-run). -/
def Mgr.pos (now : Nat) (m : Mgr) : Nat :=
  match m.run with
  | none => m.d.dur
  | some r => if r.up then min m.d.dur (r.x0 + (now - r.t0)) else r.x0 - (now - r.t0)

/-- The manager has an outro that is not aborted: it plays or has finished. -/
def Mgr.outing (m : Mgr) : Bool :=
  match m.run with
  | none => false
  | some r => !r.up

/-- The outro of the manager has finished: it has played for the time that its position needs to get
    to 0. -/
def Mgr.over (now : Nat) (m : Mgr) : Bool :=
  match m.run with
  | none => false
  | some r => !r.up && decide (r.x0 ≤ now - r.t0)

/-- The start position of an intro (sec-transitionin steps 4 to 6): an `in:` directive starts at 0, a
    bidirectional one where its counterpart is. -/
def Mgr.inAt (now : Nat) (m : Mgr) : Nat := if m.d.isOut then m.pos now else 0

/-- TransitionIn (sec-transitionin): an `out:` directive only aborts its outro. -/
def Mgr.tin (now : Nat) (m : Mgr) : Mgr :=
  { m with run := if m.d.isIn then some ⟨true, m.inAt now, now⟩ else none }

/-- The start position of an outro (sec-transitionout step 4). -/
def Mgr.outAt (now : Nat) (m : Mgr) : Nat := if m.d.isIn then m.pos now else m.d.dur

/-- TransitionOut (sec-transitionout): an `in:` directive does nothing. -/
def Mgr.tout (now : Nat) (m : Mgr) : Mgr :=
  if m.d.isOut then { m with run := some ⟨false, m.outAt now, now⟩ } else m

/-- Whether a manager of an element is in TransitionsOf the unit, where `d` says that the element is
    directly in it (sec-transitionsof). -/
def sel (d : Bool) (m : Mgr) : Bool := m.d.global || d

/-! ## Instantiated content -/

/-- An element instance: its template id, the keys of the each items around it, the value of its `inert`
    property when it was created ([[InitialInert]]), and what its teardown reads. -/
structure Rec where
  id : Nat
  path : List Nat
  inert0 : Bool
  td : Option Rd
  deriving Repr, DecidableEq

/-- Values of variables. -/
abbrev Env := List (Nat × Val)

/-- Which units leave the document together: a unit alone, or the items that the flush number `f`
    removed from an each block, an outro group (sec-outros). -/
inductive Grp where
  | own
  | items (f : Nat)
  deriving Repr, DecidableEq

/-- The state of a unit: shown, or being removed, with its group and the teardown view of the flush that
    removes it: the variables that it wrote with the values from before it. -/
inductive USt where
  | on
  | leaving (g : Grp) (view : Env)
  deriving Repr, DecidableEq

/-- The construct of a slot: its number, its kind, its variable, the keys of the items around it, and the
    content of its units. -/
structure Sd where
  b : Nat
  k : Kind
  v : Nat
  path : List Nat
  body : Val → T

/-- The instantiated content. `el e r inert ms kids next` is the element `e` with the current value of
    its `inert` property and its managers; `slot s us next` a construct with its units;
    `unit u key st kids next` the unit `u`. -/
inductive N where
  | nil
  | el (e : Nat) (r : Rec) (inert : Bool) (ms : List Mgr) (kids next : N)
  | slot (s : Sd) (us next : N)
  | unit (u : Nat) (key : Val) (st : USt) (kids next : N)

/-- What happens in an operation. `intro e i x`: TransitionIn starts the intro of the directive `i` of the
    element `e` at the position `x`; `abort e i`: it aborts the outro of an `out:` directive;
    `outro e i x`: TransitionOut starts an outro; `drop u`: the unit `u` is destroyed; `gone e`: the
    element `e` is destroyed and leaves the document; `teardown e v`: its teardown function reads `v`. -/
inductive Ev where
  | create (e : Nat)
  | intro (e i x : Nat)
  | abort (e i : Nat)
  | outro (e i x : Nat)
  | drop (u : Nat)
  | gone (e : Nat)
  | teardown (e : Nat) (v : Val)
  deriving Repr, DecidableEq

/-- A unit of a construct. -/
structure U where
  id : Nat
  key : Val
  st : USt
  kids : N

/-- The units of a construct. -/
def units : N → List U
  | .unit u key st a n => ⟨u, key, st, a⟩ :: units n
  | _ => []

/-- The elements of content, with those of the units that are being removed: all of them are in the
    document. -/
def els : N → List Nat
  | .nil => []
  | .el e _ _ _ a b => e :: (els a ++ els b)
  | .slot _ us n => els us ++ els n
  | .unit _ _ _ a n => els a ++ els n

/-- The managers of an element in TransitionsOf. -/
def mOf (d : Bool) (e : Nat) (ms : List Mgr) : List (Nat × Nat × Mgr) :=
  (ms.zipIdx.filter (fun x => sel d x.1)).map (fun x => (e, x.2, x.1))

/-- TransitionsOf (sec-transitionsof): element, index of the directive and manager. `d` says that the
    content is directly in the unit; the content of units that are being removed is excluded. -/
def tOf (d : Bool) : N → List (Nat × Nat × Mgr)
  | .nil => []
  | .el e _ _ ms a b => mOf d e ms ++ (tOf d a ++ tOf d b)
  | .slot s us n => tOf (d && !s.k.scoping) us ++ tOf d n
  | .unit _ _ st a n => (if st = .on then tOf d a else []) ++ tOf d n

/-- What TransitionOut does (sec-transitionout). -/
def outEv (now : Nat) (x : Nat × Nat × Mgr) : List Ev :=
  if x.2.2.d.isOut then [.outro x.1 x.2.1 (x.2.2.outAt now)] else []

/-- What TransitionIn does (sec-transitionin). -/
def inEv (now : Nat) (x : Nat × Nat × Mgr) : Ev :=
  if x.2.2.d.isIn then .intro x.1 x.2.1 (x.2.2.inAt now) else .abort x.1 x.2.1

/-- PauseTransitions (sec-pausetransitions) for content: TransitionOut for each manager of TransitionsOf
    it; the element of an outro gets inert (sec-transitionout step 2). -/
def pause (now : Nat) (d : Bool) : N → N
  | .nil => .nil
  | .el e r i ms a b =>
    .el e r (i || ms.any (fun m => sel d m && m.d.isOut))
      (ms.map (fun m => if sel d m then m.tout now else m)) (pause now d a) (pause now d b)
  | .slot s us n => .slot s (pause now (d && !s.k.scoping) us) (pause now d n)
  | .unit u key st a n => .unit u key st (if st = .on then pause now d a else a) (pause now d n)

/-- The managers of an element after TransitionIn for those of TransitionsOf the unit that is selected
    again (`some d`), if there is one. -/
def msIn (now : Nat) (rs : Option Bool) (ms : List Mgr) : List Mgr :=
  match rs with
  | none => ms
  | some d => ms.map (fun m => if sel d m then m.tin now else m)

/-- The `inert` property after it (sec-transitionin step 2). -/
def inertIn (rs : Option Bool) (r : Rec) (i : Bool) (ms : List Mgr) : Bool :=
  match rs with
  | none => i
  | some d => if ms.any (sel d) then r.inert0 else i

/-- The managers for which TransitionIn is performed: none if no unit is selected again. -/
def tOfO (rs : Option Bool) (t : N) : List (Nat × Nat × Mgr) :=
  match rs with
  | none => []
  | some d => tOf d t

/-- The same for one element. -/
def mOfO (rs : Option Bool) (e : Nat) (ms : List Mgr) : List (Nat × Nat × Mgr) :=
  match rs with
  | none => []
  | some d => mOf d e ms

/-- The mode of the content of a construct in content with the mode `rs`: a scoping block encloses it. -/
def inner (k : Kind) (rs : Option Bool) : Option Bool := rs.map (· && !k.scoping)

/-- ResumeTransitions (sec-resumetransitions) for content, without an update. -/
def resume (now : Nat) (rs : Option Bool) : N → N
  | .nil => .nil
  | .el e r i ms a b =>
    .el e r (inertIn rs r i ms) (msIn now rs ms) (resume now rs a) (resume now rs b)
  | .slot s us n => .slot s (resume now (inner s.k rs) us) (resume now rs n)
  | .unit u key st a n => .unit u key st (if st = .on then resume now rs a else a) (resume now rs n)

/-- The outros that the removal of a unit waits for have all finished; a manager without [[Outro]] is
    done at once (sec-transitionout step 1). -/
def done (now : Nat) (a : N) : Bool := (tOf true a).all (fun x => !x.2.2.d.isOut || x.2.2.over now)

/-- The unit is being removed in the outro group `f`. -/
def USt.inGroup (f : Nat) : USt → Bool
  | .leaving (.items f') _ => f' == f
  | _ => false

/-- The unit `x` of the units `us` of a construct is destroyed now: its outros have finished, and for an
    item of an outro group those of every item of the group (transition.outro.each-group). -/
def ready (now : Nat) (us : N) (x : U) : Bool :=
  match x.st with
  | .on => false
  | .leaving .own _ => done now x.kids
  | .leaving (.items f) _ => (units us).all (fun y => !y.st.inGroup f || done now y.kids)

/-- The value of a variable. -/
def valOf (env : Env) (v : Nat) : Val := (env.lookup v).getD []

/-- The value of a variable in a teardown view (sec-teardown-view): the value from before the batch for a
    variable that it wrote, the current value for the others. -/
def look (env view : Env) (v : Nat) : Val := (view.lookup v).getD (valOf env v)

/-- The destruction of the elements of content, with their teardown functions, which read the variables
    through `lk`. -/
def goneEvs (lk : Nat → Val) : N → List Ev
  | .nil => []
  | .el e r _ _ a b =>
    .gone e :: ((match r.td with | some rd => [.teardown e (rd.eval lk)] | none => []) ++
      (goneEvs lk a ++ goneEvs lk b))
  | .slot _ us n => goneEvs lk us ++ goneEvs lk n
  | .unit _ _ _ a n => goneEvs lk a ++ goneEvs lk n

/-- The teardown view of a unit. -/
def USt.view : USt → Env
  | .on => []
  | .leaving _ vw => vw

/-- Destroys the units of a construct that `p` gives; `lk` gives the values that their teardown functions
    see, from the teardown view of the unit. -/
def sweep (p : U → Bool) (lk : Env → Nat → Val) : N → N × List Ev
  | .unit u key st a n =>
    if p ⟨u, key, st, a⟩ then
      ((sweep p lk n).1, .drop u :: (goneEvs (lk st.view) a ++ (sweep p lk n).2))
    else (.unit u key st a (sweep p lk n).1, (sweep p lk n).2)
  | t => (t, [])

/-! ## Instantiation (sec-instantiatefragment) -/

/-- What an operation knows: the values of the variables, the teardown view of the flush, the time and
    the number of the flush. -/
structure Cx where
  env : Env
  view : Env
  now : Nat
  f : Nat

/-- New content, what happened, and the next number. -/
structure Out where
  t : N
  evs : List Ev
  n : Nat

/-- The label of the content of a unit: the items of an each block add their key. -/
def ext (k : Kind) (path : List Nat) (key : Val) : List Nat :=
  match k with
  | .each _ => path ++ key
  | _ => path

/-- A manager of a new element, with its intro if MaybeScheduleIntro schedules it
    (sec-maybescheduleintro): `d` says that no scoping block in its first run encloses the element. -/
def newMgr (now : Nat) (ie d : Bool) (x : Dir) : Mgr :=
  ⟨x, if schedulesIntro ie x.toUDir (if d then none else some false) then some ⟨true, 0, now⟩ else none⟩

/-- The intros of a new element. -/
def newEvs (e : Nat) (ms : List Mgr) : List Ev :=
  (ms.zipIdx.filter (fun x => x.1.run.isSome)).map (fun x => .intro e x.2 0)

/-- Creates the units of the keys, with the content that `g` creates. -/
def instKeys (g : Val → Nat → Out) : List Val → Nat → Out
  | [], n => ⟨.nil, [], n⟩
  | key :: ks, n =>
    let A := g key (n + 1)
    let B := instKeys g ks A.n
    ⟨.unit n key .on A.t B.t, A.evs ++ B.evs, B.n⟩

/-- Instantiates content (sec-instantiatefragment) with IntrosEnabled `ie`. -/
def inst (cx : Cx) (ie : Bool) : T → Bool → List Nat → Nat → Out
  | .nil, _, _, n => ⟨.nil, [], n⟩
  | .el id dirs i0 td kids next, d, path, n =>
    let ms := dirs.map (newMgr cx.now ie d)
    let A := inst cx ie kids d path (n + 1)
    let B := inst cx ie next d path A.n
    ⟨.el n ⟨id, path, i0, td⟩ i0 ms A.t B.t, .create n :: (newEvs n ms ++ (A.evs ++ B.evs)), B.n⟩
  | .slot k v body next, d, path, n =>
    let C := instKeys (fun key => inst cx ie (body key) (d && !k.scoping) (ext k path key))
      (k.wants (valOf cx.env v)) (n + 1)
    let B := inst cx ie next d path C.n
    ⟨.slot ⟨n, k, v, path, body⟩ C.t B.t, C.evs ++ B.evs, B.n⟩

/-! ## A flush (sec-flush, sec-updatebranchslot, sec-createeachblock) -/

/-- Appends content. -/
def append : N → N → N
  | .nil, m => m
  | .el e r i ms a b, m => .el e r i ms a (append b m)
  | .slot s us n, m => .slot s us (append n m)
  | .unit u key st a n, m => .unit u key st a (append n m)

/-- The selected keys without a unit. -/
def missing (k : Kind) (val : Val) (us : N) : List Val :=
  (k.wants val).filter (fun key => !((units us).map (·.key)).contains key)

/-- Whether an update of a `<svelte:element>` removes its element at once: it has a new tag name
    (transition.svelte-element.replace). -/
def atOnce (k : Kind) (val : Val) : Bool := k == .dyn && truthy val

/-- Whether a `<svelte:element>` replaces the element that it shows, with IntrosEnabled false. -/
def replaces (k : Kind) (val : Val) (us : N) : Bool :=
  atOnce k val && (units us).any (fun x => x.st == .on && x.key != val)

/-- The group in which a flush removes a unit: the items of an each block together, every other unit and
    the `{:else}` of an each block alone (sec-outros). -/
def grp (f : Nat) (k : Kind) (key : Val) : Grp :=
  match k with
  | .each _ => if key = [] then .own else .items f
  | _ => .own

/-- The end of the update of a construct, whose units `us` have become `X`: it destroys the units that no
    outro keeps, and creates the units of the selected keys that have none. -/
def fill (cx : Cx) (s : Sd) (us : N) (X : Out) : Out :=
  let W := sweep (ready cx.now X.t) (fun _ => look cx.env cx.view) X.t
  let C := instKeys
    (fun key => inst cx (!replaces s.k (valOf cx.env s.v) us) (s.body key) true (ext s.k s.path key))
    (missing s.k (valOf cx.env s.v) us) X.n
  ⟨append W.1 C.t, X.evs ++ (W.2 ++ C.evs), C.n⟩

/-- The mode of the content of a unit that a construct selects: `some true` if it was being removed. -/
def modeOf (rs : Option Bool) : USt → Option Bool
  | .on => rs
  | .leaving _ _ => some true

/-- The update of content for the current values of the variables. `rs` is `some d` in content that is
    selected again with an enclosing unit, where `d` says that it is directly in that unit; TransitionIn
    is then performed for the managers of TransitionsOf that unit, before the blocks nested in it are
    updated. `q` is the kind and the value of the construct whose units are updated. -/
def upd (cx : Cx) : Option Bool → Kind × Val → Nat → N → Out
  | _, _, n, .nil => ⟨.nil, [], n⟩
  | rs, q, n, .el e r i ms a b =>
    let A := upd cx rs q n a
    let B := upd cx rs q A.n b
    ⟨.el e r (inertIn rs r i ms) (msIn cx.now rs ms) A.t B.t,
      (mOfO rs e ms).map (inEv cx.now) ++ (A.evs ++ B.evs), B.n⟩
  | rs, q, n, .slot s us nx =>
    let X := fill cx s us (upd cx (inner s.k rs) (s.k, valOf cx.env s.v) n us)
    let B := upd cx rs q X.n nx
    ⟨.slot s X.t B.t, X.evs ++ B.evs, B.n⟩
  | rs, q, n, .unit u key st a nx =>
    if key ∈ q.1.wants q.2 then
      let A := upd cx (modeOf rs st) q n a
      let B := upd cx rs q A.n nx
      ⟨.unit u key .on A.t B.t, A.evs ++ B.evs, B.n⟩
    else
      let B := upd cx rs q n nx
      match st with
      | .leaving g vw => ⟨.unit u key (.leaving g vw) a B.t, B.evs, B.n⟩
      | .on =>
        if atOnce q.1 q.2 then
          ⟨B.t, (tOfO rs a).map (inEv cx.now) ++
            (.drop u :: (goneEvs (look cx.env cx.view) a ++ B.evs)), B.n⟩
        else
          ⟨.unit u key (.leaving (grp cx.f q.1 key) cx.view) (pause cx.now true (resume cx.now rs a)) B.t,
            (tOfO rs a).map (inEv cx.now) ++
              ((tOf true (resume cx.now rs a)).flatMap (outEv cx.now) ++ B.evs), B.n⟩

/-! ## An animation frame -/

/-- The end of outros: every unit whose outros have finished is destroyed, the inner ones first. The
    teardown functions see the teardown view of the flush that removed the unit
    (transition.outro.teardown-view). -/
def settle (env : Env) (now : Nat) : N → N × List Ev
  | .nil => (.nil, [])
  | .el e r i ms a b =>
    (.el e r i ms (settle env now a).1 (settle env now b).1, (settle env now a).2 ++ (settle env now b).2)
  | .slot s us n =>
    let A := settle env now us
    let W := sweep (ready now A.1) (fun vw => look env vw) A.1
    (.slot s W.1 (settle env now n).1, A.2 ++ (W.2 ++ (settle env now n).2))
  | .unit u key st a n =>
    (.unit u key st (settle env now a).1 (settle env now n).1, (settle env now a).2 ++ (settle env now n).2)

/-! ## The client -/

/-- The client: the variables, the time, the number of the next flush and the next instance, the content,
    and what happened in the last operation. -/
structure World where
  env : Env
  now : Nat
  f : Nat
  n : Nat
  tree : N
  evs : List Ev

/-- The construct around the top level: there is none. -/
def top : Kind × Val := (.keyb, [])

/-- `mount(component, { intro })` (sec-transition-intro-option). -/
def start (P : T) (env : Env) (ie : Bool) : World :=
  let X := inst ⟨env, [], 0, 0⟩ ie P true [] 0
  ⟨env, 0, 0, X.n, X.t, X.evs⟩

/-- The teardown view of a flush that writes `ws`: the values from before it. -/
def olds (env ws : Env) : Env := ws.map (fun w => (w.1, valOf env w.1))

/-- What the flush of the writes `ws` knows. -/
def flushCx (W : World) (ws : Env) : Cx := ⟨ws ++ W.env, olds W.env ws, W.now, W.f⟩

/-- A flush that writes variables (sec-flush). -/
def flush (W : World) (ws : Env) : World :=
  let X := upd (flushCx W ws) none top W.n W.tree
  ⟨ws ++ W.env, W.now, W.f + 1, X.n, X.t, X.evs⟩

/-- An animation frame, `dt` milliseconds later. -/
def frame (W : World) (dt : Nat) : World :=
  let X := settle W.env (W.now + dt) W.tree
  ⟨W.env, W.now + dt, W.f, W.n, X.1, X.2⟩

/-- An operation: a flush or an animation frame. -/
inductive Op where
  | flush (ws : Env)
  | frame (dt : Nat)
  deriving Repr, DecidableEq

/-- Performs an operation. -/
def step (W : World) : Op → World
  | .flush ws => flush W ws
  | .frame dt => frame W dt

/-- Performs operations. -/
def run (W : World) (ops : List Op) : World := ops.foldl step W

/-- The states after `mount` and any operations. -/
def Reach (P : T) (W : World) : Prop := ∃ env ie ops, W = run (start P env ie) ops

end SvelteRender.Pkg13Transitions09
