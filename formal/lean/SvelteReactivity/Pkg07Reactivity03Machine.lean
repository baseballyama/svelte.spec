/-
  Annex D.1, package 07-reactivity-03: the machine of `MachineEffects.lean` extended with the values
  that the functions of effects return and with the effects that the evaluation of a derived creates.

  `goO` runs the tasks of `XM.go` (RunEffect, CreateEffect, DestroyEffect, DestroyEffectChildren,
  FlushBatch) with the same elementary operations (`XM.wr`, `XM.abortE`, `XM.teardownE`, `XM.startRun`,
  `XM.commitRun`, ...), and adds:

  * the value that the function of an effect returns (`Rv`), IsCallable, step 8 of RunEffect
    (`commitO`), and a RunTeardown whose Call throws a TypeError if the value stored as [[Teardown]]
    is not callable (`tearO`). Which values step 8.a stores is the parameter `OG.keep`; the
    specification is `OG.Std` (the callable ones), under which `tearO` never throws (a theorem);
  * [[OwnedEffects]] of deriveds (steps 4 to 7 of sec-executederived, step 3 of sec-createeffect):
    an evaluation of a derived destroys the effects that the previous one created, except root
    effects, which are not owned, and creates new ones, children of the owner of the derived.

  `getAbortSignal()` sets the [[AbortController]] of the effect at once (`markReq`) and the end of a run leaves it
  as it is, so that the destruction of an effect during its own run aborts its signal, which `XM.go` does not do
  (step 2.a of sec-destroyeffectchildren; req reactivity.abort.same-run reads as if the signal were aborted only
  when that run ends, as the reference does). The effects that an
  evaluation of a derived creates are created when the Get that evaluated it has its value.

  Clause references: sec-runeffect, sec-runteardown, sec-createeffect, sec-destroyeffect,
  sec-destroyeffectchildren, sec-executederived, sec-updatereaction, sec-flushbatch,
  sec-processbatch, sec-reactivity-abort-runs, sec-effect-root.
-/
import SvelteReactivity.MachineUnifyRootRuns
import SvelteReactivity.MachineUnifyFuel

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity03

open SvelteReactivity SvelteReactivity.XM

/-- What the function of an effect returns (step 8 of sec-runeffect): an ECMAScript value, as far as
  IsCallable distinguishes them. `obj` is any object without a [[Call]] internal method (an array, a
  promise, an object with methods); `fn ws` is a function that makes the writes `ws` when it is
  called. -/
inductive Rv (V : Type) where
  | undef
  | null
  | bool (b : Bool)
  | num (n : Int)
  | str (s : String)
  | symbol
  | bigint (n : Int)
  | obj
  | fn (ws : List (Nat × V))

/-- IsCallable(value) (ECMA-262), used by step 8.a of sec-runeffect. -/
def Rv.callable {V : Type} : Rv V → Bool
  | .fn _ => true
  | _ => false

/-- What a call of the value does (step 4 of sec-runteardown): the writes of a function; `none` for a
  value that cannot be called. -/
def Rv.callee {V : Type} : Rv V → Option (List (Nat × V))
  | .fn ws => some ws
  | _ => none

/-- The function [[Fn]] of an effect (sec-reactivity-effect-records), as `XM.EP`, except that it returns a
  value (`ret`). -/
inductive OP (V X : Type) where
  | ret (v : Rv V)
  | throw
  | read (s : Sig) (k : Except X V → OP V X)
  | readU (s : Sig) (k : Except X V → OP V X)
  | write (i : Nat) (v : V) (next : OP V X)
  | assign (d : Nat) (v : V) (next : OP V X)
  | spawn (t : Nat) (next : OP V X)
  | flush (next : OP V X)
  | signal (next : OP V X)
  | tracking (k : Bool → OP V X)

/-- The static part of the machine: that of `XM.MG`, and
  * `body k n`: the templates of the effects that evaluation number `n` of derived `k` creates, in
    order;
  * `owner k`: [[Owner]] of derived `k` (sec-reactivity-derived-records), an effect or null;
  * `keep v`: whether step 8.a of sec-runeffect stores the returned value `v` as [[Teardown]]
    (IsCallable in the specification, `OG.Std`). -/
structure OG (V X R : Type) where
  x : XGraph V X R
  kind : Nat → EKind
  prog : Nat → OP V X
  listenE : Nat → Nat → List (Nat × V) := fun _ _ => []
  limit : Nat
  server : Bool := false
  body : Nat → Nat → List Nat := fun _ _ => []
  owner : Nat → Option Nat := fun _ => none
  keep : Rv V → Bool := Rv.callable

/-- Step 8.a of RunEffect (sec-runeffect): [[Teardown]] becomes the returned value if it is callable,
  null otherwise. -/
def OG.Std {V X R : Type} (g : OG V X R) : Prop := ∀ v, g.keep v = v.callable

/-- The function of an effect as a function of `XM.EP`, which returns a teardown or none
  (step 8.a of sec-runeffect). -/
def OP.toEP {V X : Type} : OP V X → EP V X
  | .ret v => .done v.callee
  | .throw => .throw
  | .read s k => .read s (fun r => (k r).toEP)
  | .readU s k => .readU s (fun r => (k r).toEP)
  | .write i v next => .write i v next.toEP
  | .assign d v next => .assign d v next.toEP
  | .spawn t next => .spawn t next.toEP
  | .flush next => .flush next.toEP
  | .signal next => .signal next.toEP
  | .tracking k => .tracking (fun b => (k b).toEP)

/-- The graph as a graph of `MachineEffects.lean`, whose elementary operations `goO` performs. -/
def OG.mg {V X R : Type} (g : OG V X R) : MG V X R :=
  { x := g.x, kind := g.kind, prog := fun t => (g.prog t).toEP, listenE := g.listenE, limit := g.limit,
    server := g.server }

/-- The state: that of `MachineEffects.lean`, [[OwnedEffects]] of each derived
  (sec-reactivity-derived-records), and the effects whose [[Teardown]] is a value that is not
  callable (`bad`), which `OG.Std` excludes. -/
structure OS (V X R : Type) where
  m : MS V X R
  owned : Nat → List Nat
  bad : Nat → Bool

/-- The initial state. -/
def OS.init {V X R : Type} (vals : Nat → V) : OS V X R := ⟨MS.init vals, fun _ => [], fun _ => false⟩

/-- An elementary operation of `MachineEffects.lean`. -/
def OS.up {V X R : Type} (st : OS V X R) (f : MS V X R → MS V X R) : OS V X R := { st with m := f st.m }

/-- An exception propagates. -/
def raise {V X R : Type} (m : MS V X R) : MS V X R := { m with exc := true }

/-- [[AbortController]] of effect `e` (sec-reactivity-effect-records) becomes a controller (`b` true) or null. -/
def setReq {V X R : Type} (e : Nat) (b : Bool) (m : MS V X R) : MS V X R :=
  match m.effs e with
  | some r => { m with effs := oset m.effs e { r with req := b } }
  | none => m

/-- Whether effect `e` has an [[AbortController]] that is not aborted. -/
def reqOf {V X R : Type} (m : MS V X R) (e : Nat) : Bool := (m.effs e).any (·.req)

/-- `getAbortSignal()` (sec-getabortsignal) gives the running effect an [[AbortController]] at once; `XM.setRq`
  records the request in the run record. -/
def markReq {V X R : Type} (m : MS V X R) : MS V X R :=
  match m.stk with
  | [] => m
  | f :: _ => setReq f.e true m

/-- `XM.commitRun`, except that the end of a run leaves [[AbortController]] as it is. -/
def commitR {V X R : Type} [Inhabited V] [DecidableEq V] (g : MG V X R) (td : Option (List (Nat × V))) (m : MS V X R) : MS V X R :=
  match m.stk with
  | [] => commitRun g td m
  | f :: _ => setReq f.e (reqOf m f.e) (commitRun g td m)

/-- `XM.abruptRun`, except that the end of a run leaves [[AbortController]] as it is. -/
def abruptR {V X R : Type} (m : MS V X R) : MS V X R :=
  match m.stk with
  | [] => abruptRun m
  | f :: _ => setReq f.e (reqOf m f.e) (abruptRun m)

/-- Steps 1 and 2 of CreateEffect (sec-createeffect) with [[Parent]] `par` (ActiveEffect). -/
def createP {V X R : Type} (par : Option Nat) (t : Nat) (st : MS V X R) : MS V X R :=
  { st with effs := oset st.effs st.next ⟨t, par, [], [], false, false, false, none, 0, false⟩, next := st.next + 1,
            ev := st.ev ++ [MEv.create st.next t par] }

/-- With ActiveEffect as the parent, `createP` is the CreateEffect of `MachineEffects.lean`. -/
theorem createP_top {V X R : Type} (t : Nat) (st : MS V X R) : createP (topEff st) t st = create t st := rfl

/-- The deriveds below `b` that were evaluated between `d` and `d'`, in the order of their numbers. -/
def evald {V X R : Type} (d d' : DS V X R) (b : Nat) : List Nat :=
  (List.range b).filter (fun k => decide (d.runs k ≠ d'.runs k))

/-- A bound of the numbers of the deriveds that Get of `s` can evaluate. -/
def sigB : Sig → Nat
  | .src _ => 0
  | .der k => k + 1

/-- A bound of the numbers of the deriveds that IsDirty of effect `e` can evaluate. -/
def depB {V X R : Type} (st : MS V X R) (e : Nat) : Nat :=
  match st.effs e with
  | some r => r.deps.foldl (fun b d => max b (sigB d.sig)) 0
  | none => 0

section ops
variable {V X R : Type} [Inhabited V] [DecidableEq V] (g : OG V X R)

/-- RunTeardown (sec-runteardown) of effect `e`: `XM.teardownE`, unless the value stored is not
  callable: then its call throws a TypeError. -/
def tearO (e : Nat) (st : OS V X R) : OS V X R :=
  if st.bad e then { st with bad := fset st.bad e false, m := raise st.m } else st.up (teardownE g.mg e)

/-- The end of a run whose function returns `v` (step 8 of sec-runeffect): `XM.commitRun` with the
  function that `v` is, if it is callable. A value that is stored and is not callable is recorded in
  `bad`; if the effect was destroyed during the run, step 8.b calls it at once. -/
def commitO (v : Rv V) (st : OS V X R) : OS V X R :=
  match st.m.stk with
  | [] => st
  | f :: _ =>
    let st1 := st.up (commitR g.mg v.callee)
    if g.keep v && !v.callable then
      if st.m.dead f.e then st1.up raise else { st1 with bad := fset st1.bad f.e true }
    else st1

/-- Whether derived `k` can be evaluated (step 2 of sec-executederived): its owner is null or is not
  destroyed. -/
def canEval (st : MS V X R) (k : Nat) : Bool :=
  match g.owner k with
  | some p => st.live p
  | none => true

/-- The tasks of the machine: those of `XM.Task`, with the parent of the new effect in `spawn`, and
  * `destroyAll cs`: DestroyEffect of each effect of `cs` (step 5 of sec-executederived);
  * `evals ks`: what the evaluations of the deriveds `ks` do with effects;
  * `spawnD k ts`: the CreateEffect calls, with templates `ts`, of an evaluation of derived `k`. -/
inductive OT (V X : Type) where
  | runE (e : Nat)
  | exec (p : OP V X)
  | spawn (par : Option Nat) (t : Nat)
  | destroyE (e : Nat)
  | destroyKids (cs : List Nat)
  | destroyAll (cs : List Nat)
  | evals (ks : List Nat)
  | spawnD (k : Nat) (ts : List Nat)
  | flush
  | round

/-- The machine. Every step consumes one unit of fuel; with no fuel left, an exception propagates. The
  effects of the evaluations made by one Get are destroyed and created when the Get has its value. -/
def goO : Nat → OT V X → OS V X R → OS V X R
  | 0, _, st => st.up raise
  | n + 1, .runE e, st =>
    match st.m.effs e with
    | none => st
    | some r =>
      if r.dead then st else
      let st2 := tearO g e (goO n (.destroyKids r.kids) (st.up (clearKids e)))
      if st2.m.exc || !st2.m.live e then st2 else
      goO n (.exec (g.prog r.t)) (st2.up (startRun g.mg e))
  | n + 1, .exec p, st =>
    match p with
    | .ret v => commitO g v st
    | .throw => st.up abruptR
    | .read s k =>
      let r := readE g.mg (tracksTop g.mg st.m) s st.m
      let st1 := goO n (.evals (evald st.m.d r.1.d (sigB s))) { st with m := r.1 }
      if st1.m.exc then st1.up abruptR else goO n (.exec (k r.2)) st1
    | .readU s k =>
      let r := readE g.mg false s st.m
      let st1 := goO n (.evals (evald st.m.d r.1.d (sigB s))) { st with m := r.1 }
      if st1.m.exc then st1.up abruptR else goO n (.exec (k r.2)) st1
    | .write i v next => goO n (.exec next) (st.up (fun m => wr g.mg (tracksTop g.mg m) m i v))
    | .assign d v next =>
      let m1 := asgE g.mg d v st.m
      let st1 := goO n (.evals (evald st.m.d m1.d (d + 1))) { st with m := m1 }
      if st1.m.exc then st1.up abruptR else goO n (.exec next) st1
    | .spawn t next =>
      let st1 := goO n (.spawn (topEff st.m) t) st
      if st1.m.exc then st1.up abruptR else goO n (.exec next) st1
    | .flush next =>
      let st1 := goO n .flush st
      if st1.m.exc then st1.up abruptR else goO n (.exec next) st1
    | .signal next => goO n (.exec next) (st.up (fun m => setRq (markReq m)))
    | .tracking k => goO n (.exec (k (tracksTop g.mg st.m))) st
  | n + 1, .spawn par t, st =>
    if g.server then st else
    let c := st.m.next
    match g.kind t with
    | .user => st.up (fun m => attach par c (schedule (ensureBatch (createP par t m)) c))
    | _ =>
      let st2 := goO n (.exec (g.prog t)) (st.up (fun m => startRun g.mg c (createP par t m)))
      if st2.m.exc then goO n (.destroyE c) st2 else st2.up (attach par c)
  | n + 1, .destroyE e, st =>
    match st.m.effs e with
    | none => st
    | some r =>
      if r.dead then st else
      (tearO g e (goO n (.destroyKids r.kids) (st.up (clearKids e)))).up (markDead e)
  | _ + 1, .destroyKids [], st => st
  | n + 1, .destroyKids (c :: cs), st =>
    let st1 := st.up (abortE g.mg .destroy c)
    goO n (.destroyKids cs) (match st1.m.effs c with
      | some rc => if g.kind rc.t = .root then st1.up (detach c) else goO n (.destroyE c) st1
      | none => st1)
  | _ + 1, .destroyAll [], st => st
  | n + 1, .destroyAll (c :: cs), st => goO n (.destroyAll cs) (goO n (.destroyE c) st)
  | _ + 1, .evals [], st => st
  | n + 1, .evals (k :: ks), st =>
    if canEval g st.m k then
      let st1 := goO n (.destroyAll (st.owned k)) { st with owned := fset st.owned k [] }
      goO n (.evals ks) (goO n (.spawnD k (g.body k (st.m.d.runs k - 1))) st1)
    else goO n (.evals ks) st
  | _ + 1, .spawnD _ [], st => st
  | n + 1, .spawnD k (t :: ts), st =>
    if st.m.exc then st
    else if g.server then st
    else if g.owner k = none ∧ g.kind t ≠ .root then st.up raise
    else
      let c := st.m.next
      let st1 := goO n (.spawn (g.owner k) t) st
      if st1.m.exc then st1 else
      goO n (.spawnD k ts)
        (if g.kind t = .root then st1 else { st1 with owned := fset st1.owned k (st1.owned k ++ [c]) })
  | n + 1, .flush, st =>
    if g.server then st
    else if st.m.exc then st
    else if st.m.sched = [] then st.up (fun m => { m with bopen := false })
    else if g.limit < st.m.count then st.up raise
    else goO n .flush (goO n .round (st.up (fun m =>
      { m with count := m.count + 1, frames := (m.sched ++ pullE g.mg m) :: m.frames, sched := [] })))
  | n + 1, .round, st =>
    if st.m.exc then st else
    match st.m.frames with
    | [] => st
    | [] :: fs => st.up (fun m => { m with frames := fs })
    | (e :: es) :: fs =>
      let st1 := st.up (fun m => { m with frames := es :: fs })
      if st1.m.live e then
        let r := isDirtyE g.mg e st1.m
        let st2 := goO n (.evals (evald st1.m.d r.2.d (depB st1.m e))) { st1 with m := r.2 }
        if r.1 then goO n .round (goO n (.runE e) st2) else goO n .round st2
      else goO n .round st1

/-- Performs an operation from outside any reaction (`XM.TopOp`); `fuel` bounds what the evaluations of
  deriveds do with effects. -/
def runOp (fuel : Nat) : TopOp V → OS V X R → OS V X R
  | .set i v, st => st.up (fun m => wr g.mg false m i v)
  | .assign d v, st =>
    let m1 := asgE g.mg d v st.m
    (goO g fuel (.evals (evald st.m.d m1.d (d + 1))) { st with m := m1 }).up settle
  | .get s, st =>
    let r := readE g.mg false s st.m
    (goO g fuel (.evals (evald st.m.d r.1.d (sigB s))) { st with m := r.1 }).up settle
  | .flush n, st => (goO g n .flush st).up settle
  | .mount t n, st => (goO g n (.spawn (topEff st.m) t) st).up settle
  | .destroy e n, st => (goO g n (.destroyE e) st).up settle
  | .disconnect k, st => st.up (fun m =>
    if affected m (.der k) = [] then drainD g.mg { m with d := disconnectD g.x k m.d } else m)

/-- The reachable states: the initial state for any values of the sources, and what an operation gives
  in a reachable state. -/
inductive OReach : OS V X R → Prop where
  | init (vals : Nat → V) : OReach (OS.init vals)
  | step {st : OS V X R} (fuel : Nat) (op : TopOp V) : OReach st → OReach (runOp g fuel op st)

end ops

end SvelteReactivity.Pkg07Reactivity03
