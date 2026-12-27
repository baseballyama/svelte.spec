/-
  Annex D.1, package 07-reactivity-12 (sec-reactivity-abort-runs): abort signals of runs that call `flushSync()`, in which
  the same reaction may run again, or be destroyed.

  The machine is that of `Pkg07Reactivity05Machine.lean` (deriveds that own effects, abort signals, error boundaries,
  inert owners) with these changes:
  * a function may call `flushSync()` (`Prog.flushSync`), wherever it is called: in the function of an effect or of a
    derived, in a teardown function, in a listener of an abort signal, or outside all of them. So a reaction may start a
    run while an earlier run of it is in progress, and it may be destroyed during its own run;
  * `endRun`: when a run ends, the signal of the runs that were nested in it is aborted, and that of the run itself if
    its reaction was destroyed, suspended or disconnected during the run;
  * an effect has [[Status]] (`fresh`), since the dependencies of its last run are outdated while it runs again;
  * a flush reaches an effect only from the root of its tree, through [[Children]]: DestroyEffectChildren empties that
    list before it calls teardown functions, which may call `flushSync()`;
  * a derived that is being evaluated is in the list `busy`, and its run starts when its function is called.

  JavaScript functions are programs (`Prog`), which may be cyclic; `go` recurses on the free resources of the host and
  throws `overflow` (the `RangeError` of a host) when there are none left. The theorems hold for every amount.
  The machine is in development mode.

  Clause references: sec-get, sec-adddependency, sec-reconnect, sec-checkmutation, sec-internalset, sec-markreactions,
  sec-isdirty, sec-updatederived, sec-executederived, sec-setderivedvalue, sec-suspendownedeffects,
  sec-resumeownedeffects, sec-createeffect, sec-runeffect, sec-updatereaction, sec-commitdependencies,
  sec-removereaction, sec-runteardown, sec-teardownvalue, sec-teardownwrite, sec-destroyeffect,
  sec-destroyeffectchildren, sec-handleerror, sec-invokeerrorboundary, sec-pauseeffect, sec-reactivity-abort-runs,
  sec-getabortsignal, sec-flush, sec-flushbatch, sec-processbatch, sec-traverseeffecttree, sec-runusereffects.
-/
import SvelteReactivity.Pkg07Reactivity05Machine

namespace SvelteReactivity.Pkg07Reactivity12

open SvelteReactivity
open SvelteReactivity.Pkg05DerivedEffects03 (Dp Acc note stamp)
export SvelteReactivity.Pkg07Reactivity05 (Err EKind Rx Run Why Cfg Ctx onTop validate ctxD ctxE ctxT ctxS ctxA leaves)

/-- A JavaScript function over values `V`:
  * `ret v`: it returns the value `v`, which is not callable; `retTd p`: it returns the function `p`; `throw x`;
  * `read u s k`: Get(s), inside `untrack` if `u`; `k` receives the completion, so the function may catch an
    exception (as in the other operations);
  * `write u i v k`: an assignment to the state variable of source `i`, inside `untrack` if `u`;
  * `mkSrc v k`: `let x = $state(v)`; `mkDer fn k`: `const d = $derived.by(fn)`;
  * `mkEff kind fn h k`: creates an effect; `h` is the `onerror` handler of a boundary;
  * `stop e k`: a call of the function that `$effect.root` returned for effect `e`;
  * `signal k`: `getAbortSignal()`; `listen s p next`: `s.addEventListener('abort', p)`; `aborted s k`: `s.aborted`;
  * `say v next`: `console.log(v)`;
  * `flushSync k`: `flushSync()`; `k` receives its completion. -/
inductive Prog (V : Type) where
  | ret (v : V)
  | retTd (p : Prog V)
  | throw (x : Err V)
  | read (u : Bool) (s : Sig) (k : Except (Err V) V → Prog V)
  | write (u : Bool) (i : Nat) (v : V) (k : Except (Err V) V → Prog V)
  | mkSrc (v : V) (k : Nat → Prog V)
  | mkDer (fn : Prog V) (k : Nat → Prog V)
  | mkEff (kind : EKind) (fn : Prog V) (h : Err V → Prog V) (k : Except (Err V) Nat → Prog V)
  | stop (e : Nat) (k : Except (Err V) V → Prog V)
  | signal (k : Except (Err V) Nat → Prog V)
  | listen (s : Nat) (p : Prog V) (next : Prog V)
  | aborted (s : Nat) (k : Bool → Prog V)
  | say (v : V) (next : Prog V)
  | flushSync (k : Except (Err V) V → Prog V)

/-- The record of a derived (sec-reactivity-derived-records): [[Fn]], [[Owner]], [[Value]] with [[IsError]]
  (`none`: [[HasRun]] is false), [[Version]], [[Deps]], [[OwnedEffects]], [[Connected]], [[Reactions]],
  [[AbortController]] (`ctl`, the number of a signal), and [[Status]]: `clean`; `stale` is the status `dirty` of a
  derived that has run; otherwise it is `maybe-dirty`. `redo`: a disconnection has aborted a signal of the derived, and
  its function has not been called since (reactivity.abort.disconnect). -/
structure DR (V : Type) where
  fn : Prog V
  owner : Option Nat
  val : Option (Except (Err V) V) := none
  ver : Nat := 0
  deps : List Dp := []
  owned : List Nat := []
  conn : Bool := false
  reacts : List Rx := []
  ctl : Option Nat := none
  clean : Bool := false
  stale : Bool := false
  redo : Bool := false

/-- The record of an effect (sec-reactivity-effect-records): [[Kind]], [[Fn]], the handler of a boundary, [[Parent]],
  [[Children]], [[Deps]], [[Teardown]], [[AbortController]], [[Destroyed]], [[HasRun]] (`ran`), [[Inert]]; `dying`: it
  is being destroyed; `pending`: it has not started its first run; `susp`: it is suspended
  (sec-suspendownedeffects); `tk`: DestroyEffectChildren has reached it and destroys it; `fresh`: no signal that it
  depends on has been written since its last run started ([[Status]] is `clean`, step 5 of sec-runeffect). -/
structure ER (V : Type) where
  kind : EKind
  fn : Prog V
  onerr : Err V → Prog V
  parent : Option Nat := none
  kids : List Nat := []
  deps : List Dp := []
  td : Option (Prog V) := none
  ctl : Option Nat := none
  dead : Bool := false
  dying : Bool := false
  pending : Bool := false
  ran : Bool := false
  susp : Bool := false
  inert : Bool := false
  tk : Bool := false
  fresh : Bool := false

/-- An abort signal: whether it is aborted, and its listeners. -/
structure SR (V : Type) where
  aborted : Bool := false
  ls : List (Prog V) := []

/-- Why a signal is aborted: its reaction runs again (step 5 of sec-updatereaction); derived `d` is disconnected (step
  2.b of sec-removereaction); the effect is suspended because `d` is disconnected (step 1.c of
  sec-suspendownedeffects); DestroyEffectChildren of `p` (step 2.a of sec-destroyeffectchildren); a run in which the
  run of the signal was nested has ended (`over`, sec-reactivity-abort-runs); or its own run has ended, during which the
  reaction was destroyed, suspended or disconnected (`late`, steps 1 and 2 of sec-commitdependencies). -/
inductive AWhy where
  | rerun
  | disc (d : Nat)
  | susp (d e : Nat)
  | kid (p e : Nat)
  | over
  | late
  deriving DecidableEq, Repr

/-- What happened, in order: `get d`: Get of derived `d`; `check d`, `checked d`: IsDirty of `d`
  starts to check its dependencies, and has found it up to date; `eval d r`: the function of derived `d` is called, as
  run `r`; `evald d`: the evaluation is complete; `start e r w`: the function of effect `e` is called, as run `r`;
  `fin r`: the function of run `r` has returned or thrown; `done r x`: run `r` of reaction `x` has ended (step 9 of
  sec-updatereaction); `kid p e`: DestroyEffectChildren of `p` destroys `e`; `rerun e w`: RunEffect is performed on `e`; `td e`: the teardown function of `e` is called; `susp e`: `e` is being suspended;
  `destroying e`, `dead e`; `connect d`, `disc d`; `wrote i v`; `inert d`: the warning `derived_inert`; `sig r x s`:
  `getAbortSignal()` in run `r` of reaction `x` returns signal `s`; `abort s w`; `caught b x`: boundary `b` handles the
  exception `x`; `say v`; `out r`: the end of an operation, with the exception `r` if it throws. -/
inductive Ev (V : Type) where
  | get (d : Nat)
  | check (d : Nat)
  | checked (d : Nat)
  | eval (d r : Nat)
  | evald (d : Nat)
  | start (e r : Nat) (w : Why)
  | fin (r : Nat)
  | done (r : Nat) (x : Rx)
  | kid (p e : Nat)
  | rerun (e : Nat) (w : Why)
  | td (e : Nat)
  | susp (e : Nat)
  | destroying (e : Nat)
  | dead (e : Nat)
  | connect (d : Nat)
  | disc (d : Nat)
  | wrote (i : Nat) (v : V)
  | inert (d : Nat)
  | sig (r : Nat) (x : Rx) (s : Nat)
  | abort (s : Nat) (w : AWhy)
  | caught (b : Nat) (x : Err V)
  | say (v : V)
  | out (r : Option (Err V))
  deriving DecidableEq

/-- The state: the sources ([[Value]], [[Version]]; `ns` is the next one), WriteVersion, the deriveds `0 .. nd - 1`,
  the effects `0 .. ne - 1`, the signals `0 .. nc - 1`, the runs in progress (innermost first; `nr` is the number of
  the next), CollectedEffects (`coll`), the effects that the traversal in progress has reached (`seen`), TeardownView
  and [[Previous]] of the batch, for sources (`view`, `batch`), the exceptions that boundaries have still to give to
  their handlers (`tasks`), the runs in progress whose reaction was disconnected or suspended after they had requested a
  signal (`cut`), the deriveds that are being evaluated (`busy`), whether a batch is pending (`due`), whether a traversal is
  in progress that no `flushSync()` has interrupted (`trv`: TraversalUpdates and CollectedEffects are not null), whether
  user code has written during such a traversal (`upd`: TraversalUpdates is not empty), and the log. -/
structure St (V : Type) where
  sval : Nat → V
  sver : Nat → Nat
  ns : Nat
  wv : Nat
  ders : Nat → DR V
  nd : Nat
  effs : Nat → ER V
  ne : Nat
  sigs : Nat → SR V
  nc : Nat
  runs : List Run
  nr : Nat
  coll : Option (List Nat)
  seen : List Nat
  view : Nat → Option V
  batch : Nat → Option V
  tasks : List (Nat × Err V)
  cut : List Nat
  busy : List Nat
  due : Bool
  trv : Bool
  upd : Bool
  log : List (Ev V)

variable {V : Type}

/-! ### Primitive changes of the state -/

/-- Records an event. -/
def St.emit (st : St V) (e : Ev V) : St V := { st with log := st.log ++ [e] }

/-- Changes the record of an effect. -/
def St.setE (st : St V) (e : Nat) (r : ER V) : St V := { st with effs := fset st.effs e r }

/-- Changes the record of a derived. -/
def St.setD (st : St V) (d : Nat) (r : DR V) : St V := { st with ders := fset st.ders d r }

/-- The current [[Version]] of a signal. -/
def St.curVer (st : St V) : Sig → Nat
  | .src i => st.sver i
  | .der d => (st.ders d).ver

/-- [[AbortController]] of a reaction. -/
def St.ctlOf (st : St V) : Rx → Option Nat
  | .eff e => (st.effs e).ctl
  | .der d => (st.ders d).ctl

/-- Whether MarkReactions from source `i` reaches derived `d` (sec-markreactions): `d` depends on the source, directly
  or through deriveds. `n` bounds the length of the path. -/
def St.touches (st : St V) (i : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | n + 1, d => (st.ders d).deps.any (fun p => match p.sig with
      | .src j => decide (j = i)
      | .der k => st.touches i n k)

/-- Whether MarkReactions from source `i` reaches effect `e`. -/
def St.touchesE (st : St V) (i e : Nat) : Bool :=
  (st.effs e).deps.any (fun p => match p.sig with
    | .src j => decide (j = i)
    | .der k => st.touches i (st.nd + 1) k)

/-- Whether a run of effect `e` is in progress. -/
def St.running (st : St V) (e : Nat) : Bool := st.runs.any (fun F => decide (F.rx = .eff e))

/-- Whether MarkReactions from source `i` schedules an effect, while ActiveEffect is `ae`. -/
def St.marks (st : St V) (ae : Option Nat) (i : Nat) : Bool :=
  (List.range st.ne).any (fun e => st.touchesE i e && !(st.effs e).dead && !(decide (ae = some e) && st.running e))

/-- Steps 4 to 7 of InternalSet (sec-internalset): the source takes the value, with a new version, and the deriveds and
  the effects that depend on it are not clean any more, except the effect `ae` whose own run makes the write (step 1.a of
  sec-markreactions). The batch records the previous value; a write in a teardown removes the source
  from the teardown view (sec-teardownwrite). -/
def setSrc (ae : Option Nat) (td : Bool) (i : Nat) (v : V) (st : St V) : St V :=
  { st with
    sval := fset st.sval i v, sver := fset st.sver i (st.wv + 1), wv := st.wv + 1
    ders := fun d => { st.ders d with clean := (st.ders d).clean && !st.touches i (st.nd + 1) d }
    effs := fun e => { st.effs e with fresh := (st.effs e).fresh && (!st.touchesE i e || (decide (ae = some e) && st.running e)) }
    due := st.due || st.marks ae i
    batch := fset st.batch i (some ((st.batch i).getD (st.sval i)))
    view := if td then fset st.view i none else st.view }.emit (.wrote i v)

/-- Set (sec-set) after CheckMutation: an equal value changes nothing but the teardown view. -/
def assignSrc (cf : Cfg V) (ae : Option Nat) (td : Bool) (i : Nat) (v : V) (st : St V) : St V :=
  if cf.eqv v (st.sval i) then { st with view := if td then fset st.view i none else st.view }
  else setSrc ae td i v st

/-- Changes the innermost run record of the state. -/
def St.top (st : St V) (f : Run → Run) : St V := { st with runs := onTop f st.runs }

/-- Step 3 of CreateSource and of CreateDerived: the running reaction owns the signal, if there is an active
  reaction (`tr`). -/
def ownS (tr : Bool) (s : Sig) (st : St V) : St V :=
  if tr then st.top (fun F => { F with own := s :: F.own }) else st

/-- CreateSource (sec-createsource). -/
def newSrc (tr : Bool) (v : V) (st : St V) : St V :=
  ownS tr (.src st.ns) { st with sval := fset st.sval st.ns v, ns := st.ns + 1 }

/-- CreateDerived (sec-createderived): the owner is the current effect; the function is not called. -/
def newDer (tr : Bool) (fn : Prog V) (ae : Option Nat) (st : St V) : St V :=
  ownS tr (.der st.nd) { st with ders := fset st.ders st.nd { fn := fn, owner := ae }, nd := st.nd + 1 }

/-- [[Inert]] of an effect that `ae` creates (step 2 of sec-createeffect). -/
def St.inertOf (st : St V) : Option Nat → Bool
  | none => false
  | some p => (st.effs p).inert

/-- Step 3 of CreateEffect: an effect other than a root is added to [[OwnedEffects]] of the derived that is the active
  reaction. -/
def addOwned (ar : Option Rx) (kind : EKind) (e : Nat) (st : St V) : St V :=
  match ar with
  | some (.der d) => if kind = .root then st else st.setD d { st.ders d with owned := (st.ders d).owned ++ [e] }
  | _ => st

/-- Steps 2 and 4.a of CreateEffect (sec-createeffect): the record; a user effect is collected if a traversal is in
  progress, and scheduled otherwise. -/
def newEff (kind : EKind) (fn : Prog V) (h : Err V → Prog V) (ae : Option Nat) (st : St V) : St V :=
  { st with
    effs := fset st.effs st.ne { kind := kind, fn := fn, onerr := h, parent := ae, pending := true, inert := st.inertOf ae }
    ne := st.ne + 1
    coll := if kind = .user ∧ st.trv = true then st.coll.map (· ++ [st.ne]) else st.coll
    due := st.due || (decide (kind = .user) && !st.trv) }

/-- Step 6.a of CreateEffect: the effect is appended to the children of its parent. -/
def attach (p : Option Nat) (e : Nat) (st : St V) : St V :=
  match p with
  | some p => st.setE p { st.effs p with kids := (st.effs p).kids ++ [e] }
  | none => st

/-- AddDependency (sec-adddependency) in the innermost run. -/
def track (s : Sig) (st : St V) : St V := st.top (fun F => { F with acc := note F.acc s })

/-- Step 4 of Get (sec-get). -/
def stampS (s : Sig) (st : St V) : St V := st.top (fun F => { F with acc := stamp F.acc s (some (st.curVer s)) })

/-- Changes [[AbortController]] of a reaction. -/
def St.setCtl (st : St V) (x : Rx) (c : Option Nat) : St V :=
  match x with
  | .eff e => st.setE e { st.effs e with ctl := c }
  | .der d => st.setD d { st.ders d with ctl := c }

/-- A controller is aborted (sec-reactivity-abort-runs). The listeners are called by the operation `fire`. -/
def markAb (s : Nat) (w : AWhy) (st : St V) : St V :=
  { st with sigs := fset st.sigs s { st.sigs s with aborted := true } }.emit (.abort s w)

/-- "If the last run of reaction `x` that has ended requested an abort signal, abort it". -/
def abortIf (x : Rx) (w : AWhy) (st : St V) : St V :=
  match st.ctlOf x with
  | none => st
  | some s => (markAb s w st).setCtl x none

/-- The listeners of a signal. -/
def St.lsOf (st : St V) : Option Nat → List (Prog V)
  | none => []
  | some s => (st.sigs s).ls

/-- The start of a run of reaction `x` (step 2 of sec-updatereaction). -/
def pushRun (x : Rx) (st : St V) : St V :=
  { st with runs := { id := st.nr, rx := x, called := true } :: st.runs, nr := st.nr + 1 }

/-- Steps 2 to 6 of UpdateReaction (sec-updatereaction) for effect `e`: the signal of its last run is aborted, and its
  function is called; its status is `clean` (step 5 of sec-runeffect), and a suspended effect is not suspended any more
  (step 1.a of sec-resumeownedeffects). -/
def startE (e : Nat) (w : Why) (st : St V) : St V :=
  let st := abortIf (.eff e) .rerun st
  ((pushRun (.eff e) st).setE e { st.effs e with pending := false, susp := false, fresh := true }).emit (.start e st.nr w)

/-- The same for derived `d`. -/
def startD (d : Nat) (st : St V) : St V :=
  let st := abortIf (.der d) .rerun st
  ((pushRun (.der d) st).setD d { st.ders d with redo := false }).emit (.eval d st.nr)

/-- Whether the reaction of run `F` was destroyed, suspended or disconnected during the run: the signal of the run is
  then aborted when the run ends (steps 1 and 2 of sec-commitdependencies). -/
def St.killed (st : St V) (F : Run) : Bool :=
  st.cut.contains F.id || match F.rx with
    | .eff e => (st.effs e).dead || (st.effs e).tk
    | .der _ => false

/-- The signal of run `F` is aborted if `k`. -/
def abortOwn (F : Run) (k : Bool) (st : St V) : St V :=
  match k, F.ctl with
  | true, some s => markAb s .late st
  | _, _ => st

/-- The innermost run ends (sec-reactivity-abort-runs): the controller of the last run of the reaction that ended before
  it, which was nested in it, is aborted, and replaced by the controller of the run, unless that is aborted too. -/
def endRun (st : St V) : St V :=
  match st.runs with
  | [] => st
  | F :: rest =>
    ({ abortOwn F (st.killed F) (abortIf F.rx .over st) with runs := rest }.setCtl F.rx
      (if st.killed F then none else F.ctl)).emit (.done F.id F.rx)

/-- The listeners of the signals that `endRun` aborts. -/
def endLs (st : St V) : List (Prog V) :=
  match st.runs with
  | [] => []
  | F :: _ => st.lsOf (st.ctlOf F.rx) ++ (if st.killed F then st.lsOf F.ctl else [])

/-- GetAbortSignal (sec-getabortsignal) in run `F`, the innermost one: the signal of the run, which is created if the run
  has none. -/
def getSig (F : Run) (rest : List Run) (st : St V) : Nat × St V :=
  match F.ctl with
  | some s => (s, st.emit (.sig F.id F.rx s))
  | none => (st.nc, { st with runs := { F with ctl := some st.nc } :: rest, nc := st.nc + 1, sigs := fset st.sigs st.nc {} }.emit
      (.sig F.id F.rx st.nc))

/-- `addEventListener('abort', p)`: a signal that is aborted already does not call the listener. -/
def addListener (s : Nat) (p : Prog V) (st : St V) : St V :=
  if (st.sigs s).aborted then st
  else { st with sigs := fset st.sigs s { st.sigs s with ls := (st.sigs s).ls ++ [p] } }

/-- The function of the innermost run has returned or thrown. -/
def finish (st : St V) : St V :=
  match st.runs with
  | [] => st
  | F :: rest => { st with runs := { F with done := true } :: rest }.emit (.fin F.id)

/-- Step 3 of CommitDependencies (sec-commitdependencies). -/
def resolve (st : St V) (acc : Acc) : List Dp := acc.map (fun p => ⟨p.1, p.2.getD (st.curVer p.1)⟩)

/-- Step 3 of CommitDependencies for effect `e` and its run `F`. -/
def commitE (e : Nat) (F : Run) (st : St V) : St V := st.setE e { st.effs e with deps := resolve st F.acc, fresh := false }

/-- Whether something that run `F` has read has changed since: the effect is then scheduled when the run ends (steps 7.c and
  7.d of sec-updatereaction). -/
def outdated (F : Run) (st : St V) : St V :=
  { st with due := st.due || (resolve st F.acc).any (fun p => decide (st.curVer p.sig ≠ p.ver)) }

/-- The same for derived `d`, which records the version that each dependency has when the run ends
  (step 3 of sec-commitdependencies). -/
def commitD (d : Nat) (F : Run) (st : St V) : St V :=
  st.setD d { st.ders d with deps := F.acc.map (fun p => ⟨p.1, st.curVer p.1⟩) }

/-- Step 8 of RunEffect (sec-runeffect): `td` is the function that the run returned, if any. `ran`: it returned
  normally. -/
def storeTd (e : Nat) (td : Option (Prog V)) (ran : Bool) (st : St V) : St V :=
  st.setE e { st.effs e with td := td, ran := (st.effs e).ran || ran }

/-- Step 2 of SetDerivedValue (sec-setderivedvalue): whether the new result keeps the value. -/
def sameVal (c : Cfg V) : Option (Except (Err V) V) → Except (Err V) V → Bool
  | some (.ok w), .ok v => c.eqv v w
  | _, _ => false

/-- SetDerivedValue (sec-setderivedvalue). If the derived was disconnected during the run, which had requested a signal, it
  is `dirty` nevertheless, since the signal is aborted (reactivity.abort.disconnect). -/
def setVal (c : Cfg V) (d : Nat) (r : Except (Err V) V) (st : St V) : St V :=
  let q := st.ders d
  let cl := (q.conn || q.deps.isEmpty) && !q.redo
  if sameVal c q.val r then st.setD d { q with clean := cl, stale := q.redo }
  else { st with wv := st.wv + 1 }.setD d { q with val := some r, ver := st.wv + 1, clean := cl, stale := q.redo }

/-- The end of an evaluation. -/
def storeD (c : Cfg V) (d : Nat) (r : Except (Err V) V) (st : St V) : St V := (setVal c d r st).emit (.evald d)

/-- Step 2 of ExecuteDerived (sec-executederived): the warning `derived_inert`. A connected derived, and one without
  dependencies, is clean (step 2.b); another one that a disconnection made `dirty` stays `dirty`. -/
def inertD (d : Nat) (st : St V) : St V :=
  let cl := (st.ders d).conn || (st.ders d).deps.isEmpty
  (st.setD d { st.ders d with clean := cl, stale := !cl && (st.ders d).stale, redo := !cl && (st.ders d).redo }).emit (.inert d)

/-- Step 5 of IsDirty (sec-isdirty). A derived that was disconnected during the check, with a signal, stays `stale`. -/
def setClean (d : Nat) (st : St V) : St V := (st.setD d { st.ders d with clean := (st.ders d).conn && !(st.ders d).stale }).emit (.checked d)

/-- Appends reaction `rx` to [[Reactions]] of a derived, if it is not in it. The machine keeps no [[Reactions]] of
  sources: `touches` follows the dependencies instead, and a flush checks every effect. -/
def addReact (rx : Rx) (s : Sig) (st : St V) : St V :=
  match s with
  | .src _ => st
  | .der k => if (st.ders k).reacts.contains rx then st
      else st.setD k { st.ders k with reacts := (st.ders k).reacts ++ [rx] }

/-- Step 1 of RemoveReaction (sec-removereaction). -/
def delReact (rx : Rx) (k : Nat) (st : St V) : St V :=
  st.setD k { st.ders k with reacts := (st.ders k).reacts.filter (fun r => decide (r ≠ rx)) }

/-- The derived is `dirty`, because a disconnection aborts its signal. -/
def setStale (k : Nat) (st : St V) : St V := st.setD k { st.ders k with stale := true, clean := false, redo := true }

/-- The status `dirty` of step 2.b of RemoveReaction, if a run requested an abort signal. -/
def staleIf (k : Nat) (st : St V) : St V := if (st.ders k).ctl.isSome then setStale k st else st

/-- The same at the end of run `F` of derived `d`, if the derived was disconnected during the run. -/
def staleLate (d : Nat) (F : Run) (st : St V) : St V := if st.killed F && F.ctl.isSome then setStale d st else st

/-- Step 2.b of RemoveReaction, and step 1.c of SuspendOwnedEffects, for the runs in progress of reaction `x`, if any:
  their signals are to be aborted when they end. -/
def cutRun (x : Rx) (st : St V) : St V :=
  { st with cut := (st.runs.filter (fun F => decide (F.rx = x) && F.ctl.isSome)).map (·.id) ++ st.cut }

/-- Steps 2.a and 2.c of RemoveReaction. -/
def disconnect (k : Nat) (st : St V) : St V :=
  (st.setD k { st.ders k with
    conn := false, clean := (st.ders k).val.isSome && !(st.ders k).stale && (st.ders k).deps.isEmpty }).emit (.disc k)

/-- [[Connected]] is set to true (step 3.c of sec-get, step 2 of sec-reconnect). -/
def connect (d : Nat) (st : St V) : St V := (st.setD d { st.ders d with conn := true }).emit (.connect d)

/-- Step 3 of RunTeardown (sec-runteardown). -/
def takeTd (e : Nat) (st : St V) : St V := (st.setE e { st.effs e with td := none }).emit (.td e)

/-- Steps 1.b to 1.f of SuspendOwnedEffects (sec-suspendownedeffects), without the calls: the effect is suspended,
  without teardown function, dependencies and children. -/
def suspE (e : Nat) (st : St V) : St V :=
  (st.setE e { st.effs e with td := none, deps := [], kids := [], pending := false, susp := true }).emit (.susp e)

/-- Step 1 of DestroyEffectChildren (sec-destroyeffectchildren). -/
def clearKids (e : Nat) (st : St V) : St V := st.setE e { st.effs e with kids := [] }

/-- The start of DestroyEffect (sec-destroyeffect). -/
def beginDestroy (e : Nat) (st : St V) : St V :=
  (st.setE e { st.effs e with kids := [], dying := true }).emit (.destroying e)

/-- Step 2.a of DestroyEffectChildren of `p` for its child `e`, which is then destroyed. -/
def takeKid (p e : Nat) (st : St V) : St V :=
  let st := abortIf (.eff e) (.kid p e) st
  (st.setE e { st.effs e with tk := true }).emit (.kid p e)

/-- Step 2.b of DestroyEffectChildren: a root effect becomes independent. -/
def detach (e : Nat) (st : St V) : St V := st.setE e { st.effs e with parent := none }

/-- Step 3 of DestroyEffect, without RemoveReaction. -/
def clearDeps (e : Nat) (st : St V) : St V := st.setE e { st.effs e with deps := [] }

/-- Step 6 of DestroyEffect. The parent keeps the effect in its [[Children]]: nothing visits a destroyed one. -/
def markDead (e : Nat) (st : St V) : St V := (st.setE e { st.effs e with dead := true, deps := [], td := none }).emit (.dead e)

/-- The effect leaves [[OwnedEffects]] of `d` (step 5 of sec-executederived). -/
def popOwned (d e : Nat) (st : St V) : St V :=
  st.setD d { st.ders d with owned := (st.ders d).owned.filter (fun x => decide (x ≠ e)) }

/-- Boundary `b` handles the exception `x` (sec-svelte-boundary): its content is destroyed, and its handler is called in
  a task. -/
def catchB (b : Nat) (x : Err V) (st : St V) : St V :=
  ({ st with tasks := st.tasks ++ [(b, x)] }.setE b { st.effs b with kids := [] }).emit (.caught b x)

/-- The start of a batch: TeardownView has the values from before its writes, and CollectedEffects is an empty List. -/
def beginRound (st : St V) : St V := { st with coll := some [], seen := [], view := st.batch, batch := fun _ => none, due := false, trv := true, upd := false }

/-- The end of the traversal: CollectedEffects is null, and the effects of TraversalUpdates are scheduled in the next batch
  (steps 6 and 7 of sec-processbatch). -/
def endTrav (st : St V) : St V := { st with coll := none, trv := false, upd := false, due := st.due || st.upd }

/-- The end of a flush. -/
def endFlush (st : St V) : St V := { st with coll := none, view := fun _ => none, trv := false, upd := false }

/-- Whether [[Status]] of effect `e` is not `clean`: it has not run yet, or MarkReactions (sec-markreactions) has reached
  it, because a source that it depends on has another version, or a derived that it depends on is not clean or has
  another version. Nothing is evaluated. -/
def St.marked (st : St V) (e : Nat) : Bool :=
  (st.effs e).pending || !(st.effs e).fresh && (st.effs e).deps.any (fun p => decide (st.curVer p.sig ≠ p.ver) || match p.sig with
    | .src _ => false
    | .der k => !(st.ders k).clean)

/-- The traversal reaches effect `e`; a user effect that is not clean is collected (step 2.d of
  sec-traverseeffecttree). -/
def reach (e : Nat) (st : St V) : St V :=
  { st with seen := e :: st.seen,
            coll := if (st.effs e).kind = .user ∧ st.marked e = true then
                match st.coll with
                | some l => some (if l.contains e then l else l ++ [e])
                | none => none
              else st.coll }

/-- Whether `e` is `x` or a descendant of `x`, without passing a root effect; `n` bounds the length of the path. -/
def St.below (st : St V) (x : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | n + 1, e => decide (e = x) || (decide ((st.effs e).kind ≠ .root) && match (st.effs e).parent with
      | some p => st.below x n p
      | none => false)

/-- [[Inert]] of `x` and of its descendants is set to `b` (step 2 of sec-pauseeffect and of sec-resumeeffect). -/
def pause (x : Nat) (b : Bool) (st : St V) : St V :=
  { st with effs := fun e => if e < st.ne ∧ st.below x (e + 1) e then { st.effs e with inert := b } else st.effs e }

/-! ### Checks -/

/-- CheckMutation (sec-checkmutation) for signal `s`, inside `untrack` if `u`: only a derived is a reaction that may not
  write, except its owned signals. -/
def checkMutation (c : Ctx) (u : Bool) (s : Sig) (st : St V) : Option (Err V) :=
  match c.ar with
  | some (.der _) =>
    if u then none
    else match st.runs with
      | F :: _ => if F.own.contains s then none else some .unsafeMutation
      | [] => some .unsafeMutation
  | _ => none

/-- Whether effect `ae` is destroyed. -/
def St.isDead (st : St V) : Option Nat → Bool
  | none => false
  | some e => (st.effs e).dead

/-- Whether the owner of a derived is destroyed or inert (step 2 of sec-executederived). -/
def St.off (st : St V) : Option Nat → Bool
  | none => false
  | some e => (st.effs e).dead || (st.effs e).inert

/-- Step 1 of Get (sec-get): whether the read is recorded. -/
def tracks (c : Ctx) (u : Bool) (s : Sig) (st : St V) : Bool :=
  c.ar.isSome && !u && !st.isDead c.ae && match st.runs with
    | F :: _ => !F.own.contains s
    | [] => false

/-- Whether a reaction is connected (sec-reactivity-connection). -/
def St.connected (st : St V) : Option Rx → Bool
  | none => false
  | some (.eff _) => true
  | some (.der k) => (st.ders k).conn

/-- Whether a signal is among [[Reads]] of a run in progress (step 2 of sec-removereaction). -/
def St.reading (st : St V) (s : Sig) : Bool := st.runs.any (fun F => F.acc.any (fun p => decide (p.1 = s)))

/-- Whether derived `d` is being evaluated (step 3 of sec-executederived). -/
def St.evaluating (st : St V) (d : Nat) : Bool := st.busy.contains d

/-- The nearest error boundary that is neither destroyed nor being destroyed, from effect `e` up (step 2 of
  sec-invokeerrorboundary); `n` bounds the length of the path. -/
def St.boundary (st : St V) : Nat → Option Nat → Option Nat
  | 0, _ => none
  | _ + 1, none => none
  | n + 1, some e => if (st.effs e).kind = .bnd ∧ (st.effs e).dead = false ∧ (st.effs e).dying = false then some e
      else st.boundary n (st.effs e).parent

/-! ### The operations -/

/-- The values of the operations: nothing, a value, a function, an effect, whether a reaction is dirty, or that
  HandleError returns the exception (`keep`). -/
inductive Out (V : Type) where
  | unit
  | val (v : V)
  | fn (p : Prog V)
  | eff (e : Nat)
  | dirty (b : Bool)
  | keep

/-- The operations that `go` performs, with their agent state:
  * `exec c p`: Call of the function `p`; `fire td ps`: the listeners `ps` of an aborted signal are called;
  * `get c u s`: Get (sec-get), inside `untrack` if `u`;
  * `update c d`: UpdateDerived (sec-updatederived); `check c ps`: step 4 of IsDirty (sec-isdirty) for the
    dependencies `ps`; `evalD c d`: ExecuteDerived (sec-executederived);
  * `destroyOwned c d`: step 5 of ExecuteDerived, until [[OwnedEffects]] is empty;
  * `runE c e w`: RunEffect (sec-runeffect); `mk c kind fn h`: the creation of an effect;
  * `destroy c e`: DestroyEffect (sec-destroyeffect); `destroyL c p es`: step 2 of DestroyEffectChildren of `p`;
  * `tear c e`: RunTeardown (sec-runteardown);
  * `drop c rx ss`: RemoveReaction (sec-removereaction) of `rx` from each signal of `ss`;
  * `suspend c d es`, `resume c d es`: SuspendOwnedEffects and ResumeOwnedEffects of `d` for the effects `es`;
  * `reconn c d`: Reconnect (sec-reconnect); `relink c d ps`: its step 3;
  * `handle c x e`: HandleError (sec-handleerror); `invoke c x e`: InvokeErrorBoundary (sec-invokeerrorboundary);
  * `trav es`: TraverseEffectTree (sec-traverseeffecttree) from the effects `es` on; `users es`: RunUserEffects;
  * `handlers bs`: the handlers of boundaries; `round`: a batch (sec-processbatch); `flush`: Flush. -/
inductive Task (V : Type) where
  | exec (c : Ctx) (p : Prog V)
  | fire (td : Bool) (ps : List (Prog V))
  | get (c : Ctx) (u : Bool) (s : Sig)
  | update (c : Ctx) (d : Nat)
  | check (c : Ctx) (ps : List Dp)
  | evalD (c : Ctx) (d : Nat)
  | destroyOwned (c : Ctx) (d : Nat)
  | runE (c : Ctx) (e : Nat) (w : Why)
  | mk (c : Ctx) (kind : EKind) (fn : Prog V) (h : Err V → Prog V)
  | destroy (c : Ctx) (e : Nat)
  | destroyL (c : Ctx) (p : Nat) (es : List Nat)
  | tear (c : Ctx) (e : Nat)
  | drop (c : Ctx) (rx : Rx) (ss : List Sig)
  | suspend (c : Ctx) (d : Nat) (es : List Nat)
  | resume (c : Ctx) (d : Nat) (es : List Nat)
  | reconn (c : Ctx) (d : Nat)
  | relink (c : Ctx) (d : Nat) (ps : List Dp)
  | handle (c : Ctx) (x : Err V) (e : Option Nat)
  | invoke (c : Ctx) (x : Err V) (e : Option Nat)
  | trav (es : List Nat)
  | users (es : List Nat)
  | handlers (bs : List (Nat × Err V))
  | round
  | flush

/-- The state and the completion of an operation. -/
abbrev Res (V : Type) := St V × Except (Err V) (Out V)

/-- `?` (sec-notational-conventions): continues after a normal completion. -/
def andThen (r : Res V) (f : Out V → St V → Res V) : Res V :=
  match r with
  | (st, .ok o) => f o st
  | (st, .error x) => (st, .error x)

/-- The completion of a read of a derived (steps 5 and 6 of sec-get). -/
def readVal (cf : Cfg V) (r : DR V) : Except (Err V) (Out V) :=
  match r.val with
  | some (.ok v) => .ok (.val v)
  | some (.error x) => .error x
  | none => .ok (.val cf.undef)

/-- A completion as the program sees it. -/
def asVal (cf : Cfg V) : Except (Err V) (Out V) → Except (Err V) V
  | .ok (.val v) => .ok v
  | .ok _ => .ok cf.undef
  | .error x => .error x

/-- The value that an evaluation stores (steps 7 and 8 of sec-updatereaction): `r` is the completion of the function,
  `h` that of HandleError, or `r` if the function returned. -/
def derVal (cf : Cfg V) (r h : Except (Err V) (Out V)) : Except (Err V) V :=
  match r, h with
  | .ok o, _ => asVal cf (.ok o)
  | .error x, .ok .keep => .error x
  | .error _, .ok _ => .ok cf.undef
  | .error x, .error _ => .error x

/-- The completion of an operation without a result. -/
def unitOf (r : Except (Err V) (Out V)) : Except (Err V) (Out V) := match r with | .ok _ => .ok .unit | .error x => .error x

/-- The function that a run of an effect returned. -/
def fnOf : Except (Err V) (Out V) → Option (Prog V)
  | .ok (.fn p) => some p
  | _ => none

/-- Steps 4.a of CommitDependencies: `rx` is added to [[Reactions]] of what it read. -/
def addReacts (rx : Rx) (ss : List Sig) (st : St V) : St V := ss.foldl (fun st s => addReact rx s st) st

/-- The roots of the effect trees. -/
def St.roots (st : St V) : List Nat := (List.range st.ne).filter (fun e => (st.effs e).parent.isNone && !(st.effs e).dead)

/-- IsDirty (sec-isdirty) of effect `e`, which has run. -/
def dirtyB (rec : Task V → St V → Res V) (e : Nat) (st : St V) : Res V :=
  if (st.effs e).fresh then (st, .ok (.dirty false)) else rec (.check .top (st.effs e).deps) st

/-- The visit of an effect by a flush, once IsDirty has returned: it runs if it is dirty. -/
def runDirty (rec : Task V → St V → Res V) (e : Nat) (o : Out V) (st : St V) : Res V :=
  match o with
  | .dirty true => rec (.runE .top e .dirty) st
  | _ => (st, .ok .unit)

/-- What a program receives from the creation of an effect. -/
def effOf : Except (Err V) (Out V) → Except (Err V) Nat
  | .ok (.eff e) => .ok e
  | .ok _ => .ok 0
  | .error x => .error x

/-- What a program receives from an operation without a result. -/
def undefOf (cf : Cfg V) : Except (Err V) (Out V) → Except (Err V) V
  | .ok _ => .ok cf.undef
  | .error x => .error x

/-- `flushSync()` in a function (sec-flush). During a traversal, CurrentBatch is the batch that is being processed: it has
  nothing scheduled, since the effects that user code has marked are in TraversalUpdates, so its FlushBatch runs nothing,
  and ends the interval in which effects are collected and marks are deferred (step 4 of sec-flushbatch). Otherwise
  no effect runs if none is scheduled, and the pending one is flushed if there is one, with a traversal and a
  teardown view of its own (step 1 of sec-flushbatch); those of the flush in progress are restored. -/
def nestedB (rec : Task V → St V → Res V) (st : St V) : Res V :=
  if st.trv then ({ st with trv := false, due := false, upd := st.upd || st.due }, .ok .unit)
  else if !st.due && st.tasks.isEmpty then ({ st with batch := fun _ => none }, .ok .unit)
  else
    let r := rec .flush { st with batch := fun i => (st.batch i).orElse fun _ => st.view i }
    ({ r.1 with coll := st.coll, seen := st.seen, view := st.view, trv := false, upd := st.upd }, r.2)

/-- Call of a function (sec-notational-conventions), one step. -/
def execB (cf : Cfg V) (rec : Task V → St V → Res V) (c : Ctx) (p : Prog V) (st : St V) : Res V :=
  match p with
  | .ret v => (st, .ok (.val v))
  | .retTd p => (st, .ok (.fn p))
  | .throw x => (st, .error x)
  | .read u s k =>
    let r := rec (.get c u s) st
    rec (.exec c (k (asVal cf r.2))) r.1
  | .write u i v k =>
    match checkMutation c u (.src i) st with
    | some x => rec (.exec c (k (.error x))) st
    | none => rec (.exec c (k (.ok v))) (assignSrc cf c.ae c.td i v st)
  | .mkSrc v k => rec (.exec c (k st.ns)) (newSrc c.ar.isSome v st)
  | .mkDer fn k => rec (.exec c (k st.nd)) (newDer c.ar.isSome fn c.ae st)
  | .mkEff kind fn h k =>
    let r := rec (.mk c kind fn h) st
    rec (.exec c (k (effOf r.2))) r.1
  | .stop e k =>
    if (st.effs e).kind = .root then
      let r := rec (.destroy c e) st
      rec (.exec c (k (undefOf cf r.2))) r.1
    else rec (.exec c (k (.ok cf.undef))) st
  | .signal k =>
    match c.ar, st.runs with
    | some _, F :: rest => rec (.exec c (k (.ok (getSig F rest st).1))) (getSig F rest st).2
    | _, _ => rec (.exec c (k (.error .outside))) st
  | .listen s p next => rec (.exec c next) (addListener s p st)
  | .aborted s k => rec (.exec c (k (st.sigs s).aborted)) st
  | .say v next => rec (.exec c next) (st.emit (.say v))
  | .flushSync k =>
    let r := nestedB rec st
    rec (.exec c (k (undefOf cf r.2))) r.1

/-- Get (sec-get). -/
def getB (cf : Cfg V) (rec : Task V → St V → Res V) (c : Ctx) (u : Bool) (s : Sig) (st : St V) : Res V :=
  match s with
  | .src i =>
    let tr := tracks c u s st
    (if tr then stampS s (track s st) else st, .ok (.val (if c.vw then (st.view i).getD (st.sval i) else st.sval i)))
  | .der d =>
    if d < st.nd then
      let tr := tracks c u s st
      let should := !(st.ders d).conn && !u && st.connected c.ar
      let hadRun := (st.ders d).val.isSome
      let st := st.emit (.get d)
      let st := if tr then track s st else st
      andThen (rec (.update c d) (if should then connect d st else st)) fun _ st =>
      andThen (if should && hadRun then rec (.reconn c d) st else (st, .ok .unit)) fun _ st =>
        (if tr then stampS s st else st, readVal cf (st.ders d))
    else (st, .error .missing)

/-- UpdateDerived (sec-updatederived) with IsDirty (sec-isdirty). A derived that does not exist is never a dependency. -/
def updateB (rec : Task V → St V → Res V) (c : Ctx) (d : Nat) (st : St V) : Res V :=
  if st.nd ≤ d then (st, .error .missing)
  else if (st.ders d).clean then (st, .ok .unit)
  else if (st.ders d).val.isNone || (st.ders d).stale then rec (.evalD c d) st
  else andThen (rec (.check c (st.ders d).deps) (st.emit (.check d))) fun o st =>
    match o with
    | .dirty true => rec (.evalD c d) st
    | _ => (setClean d st, .ok .unit)

/-- Step 7 of UpdateReaction (sec-updatereaction): the function has completed with `r`; an exception is given to
  HandleError with the owner of the derived, or the effect itself. -/
def handled (rec : Task V → St V → Res V) (c : Ctx) (owner : Option Nat) (r : Res V) : Res V :=
  match r.2 with
  | .ok o => (finish r.1, .ok o)
  | .error x => rec (.handle c x owner) (finish r.1)

/-- CommitDependencies (sec-commitdependencies) of derived `d` after its run `F`. -/
def settleD (rec : Task V → St V → Res V) (c : Ctx) (d : Nat) (F : Run) (st : St V) : Res V :=
  if (st.ders d).conn then
    rec (.drop c (.der d) (leaves (st.ders d).deps F.acc)) (addReacts (.der d) (F.acc.map (·.1)) (commitD d F st))
  else (commitD d F st, .ok .unit)

/-- CommitDependencies of effect `e` after its run `F`; a destroyed effect commits nothing. -/
def settleE (rec : Task V → St V → Res V) (c : Ctx) (e : Nat) (F : Run) (st : St V) : Res V :=
  if (st.effs e).dead then (st, .ok .unit)
  else rec (.drop c (.eff e) (leaves (st.effs e).deps F.acc)) (addReacts (.eff e) (F.acc.map (·.1)) (outdated F (commitE e F st)))

/-- Steps 6 to 9 of UpdateReaction (sec-updatereaction) for derived `d`, and SetDerivedValue: its function `fn` is called,
  in run `F`. -/
def evalTail (cf : Cfg V) (rec : Task V → St V → Res V) (c : Ctx) (d : Nat) (owner : Option Nat) (fn : Prog V) (st : St V) : Res V :=
  let q := rec (.exec (ctxD c owner d) fn) st
  match q.1.runs with
  | [] => (q.1, .error .missing)
  | F :: _ =>
    let h := handled rec c owner q
    let r := settleD rec c d F h.1
    let st1 := staleLate d F r.1
    let q2 := rec (.fire c.td (endLs st1)) (endRun st1)
    andThen (q2.1, r.2) fun _ st => (storeD cf d (derVal cf q.2 h.2) st, unitOf h.2)

/-- ExecuteDerived (sec-executederived) with UpdateReaction (sec-updatereaction). -/
def evalB (cf : Cfg V) (rec : Task V → St V → Res V) (c : Ctx) (d : Nat) (st : St V) : Res V :=
  let owner := (st.ders d).owner
  let fn := (st.ders d).fn
  let busy := st.busy
  if !c.td && (st.ders d).val.isSome && st.off owner then (inertD d st, .ok .unit)
  else if st.evaluating d then (st, .error .selfRef)
  else
    let q0 := rec (.destroyOwned ⟨owner, none, c.td, false⟩ d) { st with busy := d :: busy }
    match q0.2 with
    | .error x => ({ q0.1 with busy := busy }, .error x)
    | .ok _ =>
      let r := evalTail cf rec c d owner fn (rec (.fire c.td (q0.1.lsOf (q0.1.ctlOf (.der d)))) (startD d q0.1)).1
      ({ r.1 with busy := busy }, r.2)

/-- Steps 6 to 9 of UpdateReaction for effect `e`, and the rest of RunEffect (sec-runeffect): its function is called. If
  the effect was destroyed during the run, the function that the run returned is called (step 8.b), after the signal of
  the run is aborted. -/
def runTail (rec : Task V → St V → Res V) (c : Ctx) (e : Nat) (kind : EKind) (fn : Prog V) (st : St V) : Res V :=
  let q := rec (.exec (ctxE c e kind) fn) st
  match q.1.runs with
  | [] => (q.1, .error .missing)
  | F :: _ =>
    let h := handled rec c (some e) q
    let r := settleE rec ⟨some e, none, c.td, c.vw⟩ e F h.1
    let q2 := rec (.fire c.td (endLs r.1)) (storeTd e (fnOf h.2) q.2.isOk (endRun r.1))
    andThen (q2.1, unitOf r.2) fun _ st =>
    andThen (st, unitOf h.2) fun _ st =>
      if (st.effs e).dead then rec (.tear c e) st else (st, .ok .unit)

/-- Steps 4 to 6 of RunEffect: unless the effect has been destroyed, the signal of its last run is aborted, and it
  runs. -/
def runGo (rec : Task V → St V → Res V) (c : Ctx) (e : Nat) (w : Why) (st : St V) : Res V :=
  if (st.effs e).dead || (st.effs e).tk then (st, .ok .unit)
  else runTail rec c e (st.effs e).kind (st.effs e).fn
    (rec (.fire c.td (st.lsOf (st.ctlOf (.eff e)))) (startE e w st)).1

/-- RunEffect (sec-runeffect) with UpdateReaction (sec-updatereaction). -/
def runB (rec : Task V → St V → Res V) (c : Ctx) (e : Nat) (w : Why) (st : St V) : Res V :=
  if (st.effs e).dead || (st.effs e).tk then (st, .ok .unit)
  else
    let c1 : Ctx := ⟨some e, none, c.td, c.vw⟩
    andThen (rec (.destroyL c1 e (st.effs e).kids) (clearKids e (st.emit (.rerun e w)))) fun _ st =>
    andThen (rec (.tear c1 e) st) fun _ st => runGo rec c e w st

/-- The effect `e` is suspended, and its teardown function `td` is called, if it has one (step 1.b of
  sec-suspendownedeffects). -/
def suspTd (rec : Task V → St V → Res V) (c : Ctx) (e : Nat) (td : Option (Prog V)) (st : St V) : Res V :=
  match td with
  | none => (suspE e st, .ok .unit)
  | some p => rec (.exec (ctxS c) p) (suspE e (takeTd e st))

/-- SuspendOwnedEffects (sec-suspendownedeffects) for the effect `e` of `d`. -/
def suspB (rec : Task V → St V → Res V) (c : Ctx) (d e : Nat) (st : St V) : Res V :=
  let r := st.effs e
  if r.dead || (r.td.isNone && r.ctl.isNone && !st.runs.any (fun F => decide (F.rx = .eff e) && F.ctl.isSome)) then
    (st, .ok .unit)
  else
    andThen (suspTd rec c e r.td st) fun _ st =>
    let q := rec (.fire c.td (st.lsOf (st.ctlOf (.eff e)))) (cutRun (.eff e) (abortIf (.eff e) (.susp d e) st))
    andThen (rec (.drop c (.eff e) (r.deps.map (·.sig))) q.1) fun _ st => rec (.destroyL c e r.kids) st

/-- RemoveReaction (sec-removereaction) of `rx` from derived `k`. -/
def dropB (rec : Task V → St V → Res V) (c : Ctx) (rx : Rx) (k : Nat) (st : St V) : Res V :=
  let st := delReact rx k st
  if (st.ders k).reacts.isEmpty && !st.reading (.der k) then
    let q := rec (.fire c.td (st.lsOf (st.ctlOf (.der k)))) (disconnect k (cutRun (.der k) (abortIf (.der k) (.disc k) (staleIf k st))))
    andThen (rec (.suspend c k (q.1.ders k).owned) q.1) fun _ st =>
    rec (.drop c (.der k) ((st.ders k).deps.map (·.sig))) st
  else (st, .ok .unit)

/-- One operation; `rec` performs the operations that it calls. -/
def body (cf : Cfg V) (rec : Task V → St V → Res V) : Task V → St V → Res V
  | .exec c p, st => execB cf rec c p st
  | .fire _ [], st => (st, .ok .unit)
  | .fire td (p :: ps), st => rec (.fire td ps) (rec (.exec (ctxA td) p) st).1
  | .get c u s, st => getB cf rec c u s st
  | .update c d, st => updateB rec c d st
  | .check _ [], st => (st, .ok (.dirty false))
  | .check c (p :: ps), st =>
    match p.sig with
    | .src i => if st.sver i = p.ver then rec (.check c ps) st else (st, .ok (.dirty true))
    | .der k => andThen (rec (.update c k) st) fun _ st =>
        if (st.ders k).ver = p.ver then rec (.check c ps) st else (st, .ok (.dirty true))
  | .evalD c d, st => evalB cf rec c d st
  | .destroyOwned c d, st =>
    match (st.ders d).owned with
    | [] => (st, .ok .unit)
    | e :: _ => andThen (rec (.destroy c e) st) fun _ st => rec (.destroyOwned c d) (popOwned d e st)
  | .runE c e w, st => runB rec c e w st
  | .mk c kind fn h, st =>
    match validate c kind with
    | some x => (st, .error x)
    | none =>
      let e := st.ne
      let st := addOwned c.ar kind e (newEff kind fn h c.ae st)
      if kind = .user then (attach c.ae e st, .ok (.eff e))
      else
        let r := rec (.runE c e .first) st
        match r.2 with
        | .ok _ => (attach c.ae e r.1, .ok (.eff e))
        | .error x => andThen (rec (.destroy c e) r.1) fun _ st => (st, .error x)
  | .destroy c e, st =>
    if (st.effs e).dead then (st, .ok .unit)
    else
      let ds := (st.effs e).deps
      andThen (rec (.destroyL c e (st.effs e).kids) (beginDestroy e st)) fun _ st =>
      andThen (rec (.drop c (.eff e) (ds.map (·.sig))) (clearDeps e st)) fun _ st =>
      andThen (rec (.tear c e) st) fun _ st => (markDead e st, .ok .unit)
  | .destroyL _ _ [], st => (st, .ok .unit)
  | .destroyL c p (e :: es), st =>
    if (st.effs e).dead then rec (.destroyL c p es) st
    else
      let ls := st.lsOf (st.ctlOf (.eff e))
      if (st.effs e).kind = .root then
        rec (.destroyL c p es) (rec (.fire c.td ls) (detach e (abortIf (.eff e) (.kid p e) st))).1
      else andThen (rec (.destroy c e) (rec (.fire c.td ls) (takeKid p e st)).1) fun _ st => rec (.destroyL c p es) st
  | .tear c e, st =>
    match (st.effs e).td with
    | none => (st, .ok .unit)
    | some p =>
      let parent := (st.effs e).parent
      let r := rec (.exec (ctxT c) p) (takeTd e st)
      match r.2 with
      | .ok _ => (r.1, .ok .unit)
      | .error x => rec (.invoke c x parent) r.1
  | .drop _ _ [], st => (st, .ok .unit)
  | .drop c rx (.src _ :: ss), st => rec (.drop c rx ss) st
  | .drop c rx (.der k :: ss), st => andThen (dropB rec c rx k st) fun _ st => rec (.drop c rx ss) st
  | .suspend _ _ [], st => (st, .ok .unit)
  | .suspend c d (e :: es), st => andThen (suspB rec c d e st) fun _ st => rec (.suspend c d es) st
  | .resume _ _ [], st => (st, .ok .unit)
  | .resume c d (e :: es), st =>
    if (st.effs e).susp then andThen (rec (.runE c e (.resume d)) st) fun _ st => rec (.resume c d es) st
    else rec (.resume c d es) st
  | .reconn c d, st =>
    andThen (rec (.resume c d (st.ders d).owned) (st.emit (.connect d))) fun _ st =>
    rec (.relink c d (st.ders d).deps) (connect d st)
  | .relink _ _ [], st => (st, .ok .unit)
  | .relink c d (p :: ps), st =>
    let st := addReact (.der d) p.sig st
    match p.sig with
    | .src _ => rec (.relink c d ps) st
    | .der k =>
      if (st.ders k).conn then rec (.relink c d ps) st
      else andThen (rec (.reconn c k) st) fun _ st => rec (.relink c d ps) st
  | .handle _ _ none, st => (st, .ok .keep)
  | .handle c x (some e), st =>
    if !(st.effs e).ran && decide ((st.effs e).kind ≠ .user) then (st, .error x) else rec (.invoke c x (some e)) st
  | .invoke _ x none, st => (st, .error x)
  | .invoke c x (some e), st =>
    if (st.effs e).dead then (st, .ok .unit)
    else match st.boundary (e + 1) (some e) with
      | none => (st, .error x)
      | some b =>
        if !(st.effs b).ran then (st, .error x)
        else andThen (rec (.destroyL c b (st.effs b).kids) (catchB b x st)) fun _ st => (st, .ok .unit)
  | .trav [], st => (st, .ok .unit)
  | .trav (e :: es), st =>
    if (st.effs e).dead || st.seen.contains e then rec (.trav es) st
    else
      let st := reach e st
      if (st.effs e).kind = .pre ∧ (st.effs e).inert = false then
        andThen (dirtyB rec e st) fun o st =>
        andThen (runDirty rec e o st) fun _ st =>
        rec (.trav ((st.effs e).kids ++ es)) st
      else rec (.trav ((st.effs e).kids ++ es)) st
  | .users [], st => (st, .ok .unit)
  | .users (e :: es), st =>
    if (st.effs e).dead || (st.effs e).inert then rec (.users es) st
    else if (st.effs e).pending then
      andThen (rec (.runE .top e .first) st) fun _ st => rec (.users es) st
    else
      andThen (dirtyB rec e st) fun o st =>
      andThen (runDirty rec e o st) fun _ st =>
      rec (.users es) st
  | .handlers [], st => (st, .ok .unit)
  | .handlers ((b, x) :: bs), st =>
    andThen (rec (.exec .top ((st.effs b).onerr x)) st) fun _ st => rec (.handlers bs) st
  | .round, st =>
    andThen (rec (.trav st.roots) (beginRound st)) fun _ st =>
    rec (.users (st.coll.getD [])) (endTrav st)
  | .flush, st =>
    andThen (rec (.handlers st.tasks) { st with tasks := [] }) fun _ st' =>
    andThen (rec .round st') fun _ st' =>
    if st'.nr = st.nr ∧ st'.wv = st.wv ∧ st'.tasks = [] then (st', .ok .unit) else rec .flush st'

/-- An operation with `n` free resources of the host. -/
def go (cf : Cfg V) : Nat → Task V → St V → Res V
  | 0, _, st => (st, .error .overflow)
  | n + 1, t, st => body cf (go cf n) t st

/-- What happens to the machine: code runs outside every reaction and effect (an event handler, a timer, the top
  level of a module), a flush, or the subtree of an effect is paused or resumed (sec-reactivity-pause). -/
inductive Op (V : Type) where
  | handler (p : Prog V)
  | flush
  | pause (e : Nat) (b : Bool)

/-- The completion of an operation, for the log. -/
def outOf (r : Except (Err V) (Out V)) : Option (Err V) := match r with | .ok _ => none | .error x => some x

/-- One operation, with `n` free resources of the host. -/
def step (cf : Cfg V) (n : Nat) (o : Op V) (st : St V) : St V :=
  match o with
  | .handler p => let r := go cf n (.exec .top p) st; r.1.emit (.out (outOf r.2))
  | .flush => let r := go cf n .flush st; (endFlush r.1).emit (.out (outOf r.2))
  | .pause e b => pause e b st

/-- Performs the operations in order. -/
def steps (cf : Cfg V) (n : Nat) (ops : List (Op V)) (st : St V) : St V := ops.foldl (fun st o => step cf n o st) st

/-- The initial state: nothing exists. The record at the index of an effect that was not created is destroyed. -/
def init (cf : Cfg V) : St V :=
  { sval := fun _ => cf.undef, sver := fun _ => 0, ns := 0, wv := 0,
    ders := fun _ => { fn := .ret cf.undef, owner := none }, nd := 0,
    effs := fun _ => { kind := .user, fn := .ret cf.undef, onerr := fun _ => .ret cf.undef, dead := true }, ne := 0,
    sigs := fun _ => {}, nc := 0, runs := [], nr := 0, coll := none, seen := [],
    view := fun _ => none, batch := fun _ => none, tasks := [], cut := [], busy := [], due := false, trv := false, upd := false, log := [] }

end SvelteReactivity.Pkg07Reactivity12
