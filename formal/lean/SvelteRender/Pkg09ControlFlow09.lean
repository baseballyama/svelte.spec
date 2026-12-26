/-
  Annex D.6 (SvelteRender), work package 09-control-flow-09: the await block machine
  (sec-createawaitblock).

  The state of the value of an await block is an oracle in `SvelteRender.Semantics`
  (`RCtx.awaitState`). Here it is computed: a machine runs the block effect of one await block, the
  two callbacks that it passes to `then`, the task that shows the pending fragment, the flushes of
  the component and the destruction of the block, as CreateAwaitBlock describes them. The contents
  of the clauses are created and updated by `SvelteRender.mount` and `SvelteRender.update`.

  The block stands anywhere in the template of a component: `Frame` is one construct around it
  (an element, an if block, a boundary). The flush destroys and creates the block when the tests of
  the if blocks change, and an error of the block goes to the nearest boundary that is able to
  handle it (sec-invokeerrorboundary, sec-boundaryhandleerrornow).

  JavaScript enters as two arguments: `RCtx V` (expressions and patterns) and `Thens V` (what the
  property `then` of a value is, and what its call does). The operations of a schedule (`Op`) are
  arbitrary: writes to the state, flushes, calls of the callbacks at any time and any number of
  times, settlements of promises, microtasks, and the destruction of the component.
-/
import SvelteRender.Blocks
import SvelteRender.WFProofs

namespace SvelteRender.Pkg09ControlFlow09

open SvelteCore SvelteRender

set_option autoImplicit false

/-! ## Thenables -/

/-- A settlement: a call of `onFulfilled` or of `onRejected` with its argument
    (sec-createawaitblock steps 8.c.ii and 8.c.iii). -/
inductive Outcome (V : Type) where
  | fulfilled (v : V)
  | rejected (e : V)

/-- What the method `then` of a thenable does while it is called (await.sync-settle): it calls one
    of the two callbacks, or it throws. -/
inductive Act (V : Type) where
  | settle (o : Outcome V)
  | throws (e : V)

/-- The operations on thenables: `getThen v` is GetV(v, "then"), which can throw; `callable` is
    IsCallable; `acts v` is what the call of `then` does, in order; `promise v` is the identity of
    v if it is a promise, whose reactions run in microtasks (sec-isthenable). -/
structure Thens (V : Type) where
  getThen : V → R V V
  callable : V → Bool
  acts : V → List (Act V)
  promise : V → Option Nat

/-- IsThenable(value) (sec-isthenable, await.thenable). -/
def isThenable {V : Type} (C : RCtx V) (T : Thens V) (v : V) : R V Bool :=
  if C.nullish v then .ok false
  else match T.getThen v with
    | .ok t => .ok (T.callable t)
    | .error e => .error e

/-! ## The block and the constructs around it -/

/-- An await block, as `RNode.await` has it (sec-createawaitblock): an absent pending fragment or
    then clause is an empty fragment without a pattern (`lower_absent`). -/
structure Block where
  e : Js
  pend : List RNode
  thenPat : Option Js
  thenBody : List RNode
  catchPat : Option Js
  catchBody : List RNode
  hasCatch : Bool

/-- The block as a node of the core language. -/
def Block.node (B : Block) : RNode :=
  .await B.e B.pend B.thenPat B.thenBody B.catchPat B.catchBody B.hasCatch

/-- One construct around the block, with the nodes `before` and `after` that stand next to what it
    contains of the block: the fragment of the component, an element, an if block whose first
    branch contains the block, a boundary. -/
inductive Frame where
  | frag (before after : List RNode)
  | elem (ns : Ns) (tag : String) (attrs : List RAttr) (before after : List RNode)
  | cond (test : Js) (alt : List RNode) (before after : List RNode)
  | bound (failed : Option Nat) (before after : List RNode)

/-- The nodes before the block in the fragment of a construct. -/
def Frame.before : Frame → List RNode
  | .frag b _ | .elem _ _ _ b _ | .cond _ _ b _ | .bound _ b _ => b

/-- The nodes after the block in the fragment of a construct. -/
def Frame.after : Frame → List RNode
  | .frag _ a | .elem _ _ _ _ a | .cond _ _ _ a | .bound _ _ a => a

/-- A construct with `x` at the place of the block. -/
def Frame.fill : Frame → List RNode → List RNode
  | .frag b a, x => b ++ x ++ a
  | .elem ns t as b a, x => [.element ns t as (b ++ x ++ a)]
  | .cond t alt b a, x => [.ifb t (b ++ x ++ a) alt]
  | .bound f b a, x => [.boundary f (b ++ x ++ a)]

/-- The template: the constructs around the block, innermost first, with `x` at its place. -/
def plug : List Frame → List RNode → List RNode
  | [], x => x
  | f :: rest, x => plug rest (f.fill x)

/-- Whether a boundary is able to handle errors: it has a `failed` snippet (svelte-boundary.able).
    `onerror` is not in the core language. -/
def Frame.able : Frame → Bool
  | .bound (some _) _ _ => true
  | _ => false

/-- A component with an await block: the program, the operations, the bound of the expansion of
    components and snippets, the block, and the constructs around it, innermost first. -/
structure Sys (V : Type) where
  P : Prog
  C : RCtx V
  T : Thens V
  fuel : Nat
  B : Block
  frames : List Frame

/-! ## The state -/

/-- What the machine records (the observable events of the block): the run `r` of the block effect
    evaluated the expression to `v`; `then` of `v` was called, with the two callbacks of run `r`;
    the content of a branch was created (0 pending, 1 then, 2 catch) for run `r`; a boundary took an
    error; an exception left the runtime (thrown to the caller of `mount`, of the flush or of the
    callback, or an unhandled rejection). -/
inductive Ev (V : Type) where
  | ran (r : Nat) (v : V)
  | callThen (r : Nat) (v : V)
  | enter (r : Nat) (branch : Nat)
  | handled (e : V)
  | thrown (e : V)

/-- The branch slot of the block when it shows a branch (sec-updatebranchslot): the run that
    selected it, the state that it shows, with the then value or the error, and the content. -/
structure Slot (V : Type) where
  run : Nat
  st : AwaitState V
  content : List (Inst V)

/-- What became of the block effect: it lives; the boundary around the constructs that are not in
    `rest` handled the error `e` and shows its snippet `sid` (without content if the snippet threw);
    an if block does not show its first branch; the component is destroyed. The block is destroyed
    in all but the first. -/
inductive Status (V : Type) where
  | live
  | failed (e : V) (sid : Nat) (content : Option (List (Inst V))) (rest : List Frame)
  | off
  | gone

/-- A microtask: the task of step 8.c.vi of CreateAwaitBlock, a reaction of a promise, the flush
    that a write schedules. -/
inductive Job (V : Type) where
  | check (r : Nat)
  | react (r : Nat) (o : Outcome V)
  | flush

/-- The state of the machine: the values of the component's state and those that the DOM shows;
    whether the state was written since the last flush, and whether a value that the expression of
    the block read was; the status of the block effect; `latest` (the current run); the runs whose
    `settled` is true; the slot; the next run and the next generation of DOM nodes; the microtasks;
    the settled promises and the reactions registered on the others; the exception that is
    propagating; a construct outside the model; the events. -/
structure St (V : Type) where
  sc : Scope V
  seen : Scope V
  stale : Bool
  inval : Bool
  status : Status V
  latest : Option Nat
  settled : List Nat
  slot : Option (Slot V)
  next : Nat
  gen : Nat
  jobs : List (Job V)
  proms : List (Nat × Outcome V)
  regs : List (Nat × Nat)
  exn : Option V
  fault : Option String
  log : List (Ev V)

/-- Whether the block effect lives, that is, is not destroyed. -/
def St.live {V : Type} (s : St V) : Bool :=
  match s.status with
  | .live => true
  | _ => false

/-- "run is latest and the block effect is not destroyed" (sec-createawaitblock). -/
def St.current {V : Type} (s : St V) (r : Nat) : Bool := s.live && s.latest == some r

/-- Whether a job is the pending task of a run. -/
def Job.isCheck {V : Type} : Job V → Bool
  | .check _ => true
  | _ => false

section
variable {V : Type} (S : Sys V)

/-! ## Scopes and the DOM around the block -/

/-- The scope at the place of the block: the root scope with the const tags and the snippets of
    the fragments around it (sec-scopes-runtime). -/
def siteScope (C : RCtx V) (sc : Scope V) : List Frame → R V (Scope V)
  | [] => pure sc
  | f :: rest => do
    let s ← siteScope C sc rest
    fragScope C s (f.before ++ f.after)

/-- Whether the test of an if block selects the branch with the block (if.truthiness). A test that
    throws is outside the model: it counts as false. -/
def testOn (C : RCtx V) (s : R V (Scope V)) (t : Js) : Bool :=
  match (do C.eval (← s) t : R V V) with
  | .ok v => C.truthy v
  | .error _ => false

/-- Whether every if block around a place shows the branch with that place. -/
def isOn (C : RCtx V) (sc : Scope V) : List Frame → Bool
  | [] => true
  | .cond t _ _ _ :: rest => testOn C (siteScope C sc rest) t && isOn C sc rest
  | _ :: rest => isOn C sc rest

/-- The DOM of the constructs around a place whose own DOM is `d` (sec-instantiatefragment); it is
    `render` of the whole template (`dom_render`). -/
def wrap (sc : Scope V) : List Frame → R V (List (Tree V)) → R V (List (Tree V))
  | [], d => d
  | f :: rest, d =>
    let site := siteScope S.C sc rest
    let inner : R V (List (Tree V)) := do
      let s' ← fragScope S.C (← site) (f.before ++ f.after)
      let a ← rList S.P S.C (render S.P S.C (S.fuel - 1)) s' f.before
      let x ← d
      let b ← rList S.P S.C (render S.P S.C (S.fuel - 1)) s' f.after
      pure (a ++ (x ++ b))
    wrap sc rest <| match f with
      | .frag _ _ | .bound _ _ _ => inner
      | .elem ns t as _ _ => do
        let at' ← attrsOf S.C false (← site) as
        let kids ← inner
        pure [.elem ns t at' kids]
      | .cond t alt _ _ => do
        let v ← S.C.eval (← site) t
        if S.C.truthy v then inner
        else do
          let s2 ← fragScope S.C (← site) alt
          rList S.P S.C (render S.P S.C (S.fuel - 1)) s2 alt

/-! ## The clauses -/

/-- The fragment of the clause that a state selects (await.missing-clauses). -/
def Block.body (B : Block) : AwaitState V → List RNode
  | .pending => B.pend
  | .value _ => B.thenBody
  | .rejected _ => B.catchBody

/-- The scope of a clause: the pattern bound to the then value or to the error
    (await.value-pattern). -/
def clauseScope (site : Scope V) : AwaitState V → R V (Scope V)
  | .pending => pure site
  | .value w => match S.B.thenPat with
    | none => pure site
    | some p => do pure (valBinds (← S.C.bind site p w) ++ site)
  | .rejected w => match S.B.catchPat with
    | none => pure site
    | some p => do pure (valBinds (← S.C.bind site p w) ++ site)

/-- The DOM that the clause of a state denotes when the component's state is `sc`: `render` of its
    fragment (await.fulfilled, await.rejected, await.pending). -/
def clauseDoc (sc : Scope V) (st : AwaitState V) : R V (List (Tree V)) := do
  let s ← clauseScope S (← siteScope S.C sc S.frames) st
  render S.P S.C S.fuel s (S.B.body st)

/-- The content of the branch of a state after UpdateBranchSlot and the run of its effects: the
    content of the slot updated in place if it shows that branch, and new content otherwise
    (sec-updatebranchslot, await.pending-kept, await.then-update). -/
def build (s : St V) (st : AwaitState V) : R V (List (Inst V)) := do
  let sc ← clauseScope S (← siteScope S.C s.sc S.frames) st
  match s.slot with
  | some sl =>
    if sl.st.branch = st.branch then update S.P S.C s.gen S.fuel [0] sc (S.B.body st) sl.content
    else mount S.P S.C s.gen S.fuel [0] sc (S.B.body st)
  | none => mount S.P S.C s.gen S.fuel [0] sc (S.B.body st)

/-! ## Errors -/

/-- The content of the `failed` snippet `sid` of a boundary inside the constructs `rest`, for the
    error `e` (sec-boundaryfail step 6). -/
def failedContent (s : St V) (rest : List Frame) (sid : Nat) (e : V) : R V (List (Inst V)) := do
  let site ← siteScope S.C s.sc rest
  match S.P.snip sid with
  | some d => do
    let sc ← snippetScope S.C site d [e, S.C.reset]
    mount S.P S.C s.gen S.fuel [1] sc d.body
  | none => throw (.model "unknown snippet")

/-- InvokeErrorBoundary for the error `e` of the block, or of a boundary, inside the constructs
    given (sec-invokeerrorboundary): the nearest boundary that is able to handle errors destroys its
    content, and with it the block, and shows its `failed` snippet (sec-boundaryhandleerrornow,
    sec-boundaryfail); an exception of the snippet goes to the next boundary; without a boundary
    the error propagates. -/
def reportAt : List Frame → V → St V → St V
  | [], e, s => { s with exn := some e }
  | .bound (some sid) _ _ :: rest, e, s =>
    let s' := { s with slot := none, gen := s.gen + 1, log := s.log ++ [Ev.handled e] }
    match failedContent S s rest sid e with
    | .ok c => { s' with status := .failed e sid (some c) rest }
    | .error (.js e2) => reportAt rest e2 { s' with status := .failed e sid none rest }
    | .error (.model m) => { s' with status := .failed e sid none rest, fault := some m }
  | _ :: rest, e, s => reportAt rest e s

/-- "Report e as an error of the block" (sec-createawaitblock step 8.c.iii): an error of a
    destroyed effect is discarded (sec-invokeerrorboundary step 1). -/
def report (e : V) (s : St V) : St V :=
  if s.live then reportAt S S.frames e s else s

/-- The outcome of an evaluation that failed: a JavaScript exception is an error of the block. -/
def failWith (e : Err V) (s : St V) : St V :=
  match e with
  | .js v => report S v s
  | .model m => { s with fault := some m }

/-! ## CreateAwaitBlock -/

/-- Whether the slot shows the branch `b`. -/
def showsBranch (s : St V) (b : Nat) : Bool :=
  match s.slot with
  | some sl => sl.st.branch == b
  | none => false

/-- Set of the value or of the error, and UpdateBranchSlot (sec-createawaitblock): the slot shows
    the branch of the state `st`, for the run `r`. -/
def select (r : Nat) (st : AwaitState V) (s : St V) : St V :=
  match build S s st with
  | .ok c =>
    { s with
      slot := some ⟨r, st, c⟩
      gen := s.gen + 1
      log := s.log ++ (if showsBranch s st.branch then [] else [.enter r st.branch]) }
  | .error e => failWith S e s

/-- The pending fragment is selected, if the run is the current one and has not settled
    (sec-createawaitblock steps 8.c.v and 8.c.vi). -/
def doCheck (r : Nat) (s : St V) : St V :=
  if s.current r && !s.settled.contains r then select S r .pending s else s

/-- The functions onFulfilled and onRejected of run `r` up to their Flush
    (sec-createawaitblock steps 8.c.ii and 8.c.iii). Without a catch clause the slot shows nothing
    and the reason is reported. -/
def settleCore (r : Nat) (o : Outcome V) (s : St V) : St V :=
  if s.current r then
    let s1 := { s with settled := r :: s.settled }
    match o with
    | .fulfilled v => select S r (.value v) s1
    | .rejected e =>
      if S.B.hasCatch then select S r (.rejected e) s1
      else report S e { s1 with slot := none }
  else s

/-- The body of `then` while it is called: an exception, of the thenable or of a callback, ends
    it. A Flush inside a flush does nothing. -/
def runActs (r : Nat) : List (Act V) → St V → St V
  | [], s => s
  | .settle o :: as, s =>
    let s' := settleCore S r o s
    if s'.exn.isSome then s' else runActs r as s'
  | .throws e :: _, s => report S e s

/-- `then` of a promise: the reaction runs in a microtask once the promise is settled
    (ECMA-262, PerformPromiseThen). -/
def register (r : Nat) (v : V) (s : St V) : St V :=
  match S.T.promise v with
  | none => s
  | some k => match s.proms.lookup k with
    | some o => { s with jobs := s.jobs ++ [.react r o] }
    | none => { s with regs := s.regs ++ [(k, r)] }

/-- The rest of step 8 of CreateAwaitBlock for a value `v` of the expression that is a thenable:
    `then` is called; during hydration the pending fragment is selected at once, and otherwise by a
    task, in both cases only if the run has not settled. -/
def runThenable (hyd : Bool) (r : Nat) (v : V) (s : St V) : St V :=
  let s1 := runActs S r (S.T.acts v) { s with log := s.log ++ [.callThen r v] }
  if s1.exn.isSome || !s1.live then s1
  else
    let s2 := register S r v s1
    if hyd then doCheck S r s2 else { s2 with jobs := s2.jobs ++ [.check r] }

/-- One run of the block effect (sec-createawaitblock step 8); `hyd` is whether the component is
    being hydrated. -/
def runBlock (hyd : Bool) (s : St V) : St V :=
  match (do S.C.eval (← siteScope S.C s.sc S.frames) S.B.e : R V V) with
  | .error e => failWith S e s
  | .ok v =>
    let r := s.next
    let s1 := { s with latest := some r, next := r + 1, log := s.log ++ [.ran r v] }
    match isThenable S.C S.T v with
    | .error e => failWith S e s1
    | .ok false => select S r (.value v) s1
    | .ok true => runThenable S hyd r v s1

/-- The creation of the block: a new branch slot and the first run of its effect. An exception that
    no boundary handles propagates to the code that creates the block, which does not exist then. -/
def create (hyd : Bool) (s : St V) : St V :=
  let s' := runBlock S hyd { s with status := .live, slot := none, latest := none }
  if s'.exn.isSome then { s' with status := .gone, slot := none } else s'

/-! ## The flush -/

/-- The effects of the content of the slot run again with the current state. -/
def refresh (s : St V) : St V :=
  match s.slot with
  | none => s
  | some sl =>
    match build S s sl.st with
    | .ok c => { s with slot := some { sl with content := c }, gen := s.gen + 1 }
    | .error e => failWith S e s

/-- The effects of the content of a `failed` snippet run again; an exception is handled by the
    boundary again (svelte-boundary.failed-effect-error). -/
def refreshFailed (e : V) (sid : Nat) (c : Option (List (Inst V))) (rest : List Frame) (s : St V) :
    St V :=
  match c, S.P.snip sid with
  | some c, some d =>
    match (do
      let site ← siteScope S.C s.sc rest
      let sc ← snippetScope S.C site d [e, S.C.reset]
      update S.P S.C s.gen S.fuel [1] sc d.body c : R V (List (Inst V))) with
    | .ok c' => { s with status := .failed e sid (some c') rest, gen := s.gen + 1 }
    | .error (.js e2) => reportAt S (.bound (some sid) [] [] :: rest) e2 s
    | .error (.model m) => { s with fault := some m }
  | _, _ => s

/-- The effects that the writes since the last flush invalidated (sec-flush): the if blocks around
    the block first, then the block effect, if a value that its expression read has changed, then the
    content. -/
def runEffects (s : St V) : St V :=
  if s.stale then
    let s0 := { s with stale := false, seen := s.sc, inval := false }
    match s.status with
    | .live =>
      if isOn S.C s.sc S.frames then
        let s1 := if s.inval then runBlock S false s0 else s0
        if s1.exn.isSome || !s1.live then s1 else refresh S s1
      else { s0 with status := .off, slot := none }
    | .failed e sid c rest =>
      if isOn S.C s.sc rest then refreshFailed S e sid c rest s0
      else { s0 with status := .off }
    | .off => if isOn S.C s.sc S.frames then create S false s0 else s0
    | .gone => s0
  else s

/-- The tasks of step 8.c.vi that are waiting run, in order. -/
def runChecks (s : St V) : St V :=
  s.jobs.foldl (fun s j => match j with
    | .check r => doCheck S r s
    | _ => s) { s with jobs := s.jobs.filter (fun j => !j.isCheck) }

/-- Flush() (sec-flush): the waiting tasks, the invalidated effects, and the tasks that these
    enqueue. An exception ends the flush. -/
def flush (s : St V) : St V :=
  let s1 := runChecks S s
  if s1.exn.isSome then s1
  else
    let s2 := runEffects S s1
    if s2.exn.isSome then s2 else runChecks S s2

/-! ## Schedules -/

/-- An exception that reaches the outside of the runtime. -/
def finish (s : St V) : St V :=
  match s.exn with
  | some e => { s with exn := none, log := s.log ++ [.thrown e] }
  | none => s

/-- A call of onFulfilled or onRejected of run `r` (sec-createawaitblock steps 8.c.ii, 8.c.iii):
    the steps up to the Flush, and the Flush, which is performed also when they throw. -/
def settle (r : Nat) (o : Outcome V) (s : St V) : St V :=
  if s.current r then
    let s1 := settleCore S r o s
    let s2 := flush S { s1 with exn := none }
    finish { s2 with exn := s2.exn <|> s1.exn }
  else s

/-- What can happen to the component: a write to its state (`inval`: to a value that the expression
    of the block read at its last run), a flush, a call of a callback of a run, the settlement of a
    promise, one microtask, the destruction of the component. -/
inductive Op (V : Type) where
  | write (sc : Scope V) (inval : Bool)
  | flush
  | settle (r : Nat) (o : Outcome V)
  | promise (k : Nat) (o : Outcome V)
  | job
  | unmount

/-- Whether the callbacks of run `r` exist: it called `then`. -/
def St.hasCallbacks (s : St V) (r : Nat) : Bool :=
  s.log.any fun
    | .callThen r' _ => r' == r
    | _ => false

/-- One step of a schedule. A callback that does not exist cannot be called. -/
def step (s : St V) : Op V → St V
  | .write sc i =>
    { s with sc := sc, stale := true, inval := s.inval || i, jobs := s.jobs ++ [.flush] }
  | .flush => finish (flush S s)
  | .settle r o => if s.hasCallbacks r then settle S r o s else s
  | .promise k o =>
    if (s.proms.lookup k).isSome then s
    else { s with
      proms := s.proms ++ [(k, o)]
      jobs := s.jobs ++ (s.regs.filter (fun x => x.1 == k)).map (fun x => .react x.2 o) }
  | .job => match s.jobs with
    | [] => s
    | .check r :: js => finish (doCheck S r { s with jobs := js })
    | .react r o :: js => settle S r o { s with jobs := js }
    | .flush :: js => finish (runEffects S { s with jobs := js })
  | .unmount => { s with status := .gone, slot := none }

/-- The state before the component is created. -/
def init (sc : Scope V) : St V :=
  { sc := sc, seen := sc, stale := false, inval := false, status := .off, latest := none,
    settled := [], slot := none, next := 0, gen := 0, jobs := [], proms := [], regs := [],
    exn := none, fault := none, log := [] }

/-- The state after `mount` of the component, or after its hydration (`hyd`), with the promises
    `ps` already settled. -/
def start (hyd : Bool) (ps : List (Nat × Outcome V)) (sc : Scope V) : St V :=
  if isOn S.C sc S.frames then finish (create S hyd { init sc with proms := ps })
  else { init sc with proms := ps }

/-- The state after a schedule. -/
def exec (s : St V) (ops : List (Op V)) : St V := ops.foldl (step S) s

/-- The DOM of the component. -/
def dom (s : St V) : R V (List (Tree V)) :=
  match s.status with
  | .live => wrap S s.seen S.frames (pure (match s.slot with
      | some sl => Inst.viewL sl.content
      | none => []))
  | .off => wrap S s.seen S.frames (pure [])
  | .failed _ _ c rest => wrap S s.seen rest (pure (Inst.viewL (c.getD [])))
  | .gone => pure []

/-- The states of the machine: those that a schedule reaches from a mount or a hydration. -/
def Reachable (s : St V) : Prop := ∃ hyd ps sc ops, s = exec S (start S hyd ps sc) ops

end

end SvelteRender.Pkg09ControlFlow09
