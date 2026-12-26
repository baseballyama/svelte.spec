/-
  Annex D.1, package 07-reactivity-05 (sec-reactivity-deriveds, sec-reactivity-derived-owned-effects,
  sec-reactivity-abort-signal, sec-reactivity-errors): deriveds that own effects, with abort signals, error
  boundaries, inert owners and the teardown view of sources.

  The machine extends that of `Pkg05DerivedEffects04Machine.lean` (deriveds with [[Owner]], [[OwnedEffects]],
  [[Connected]] and [[Reactions]]; effects that a program creates; CheckMutation), which has none of these. It adds
  * `getAbortSignal()` with its controllers, the listeners of a signal and their calls: a run has a controller, which
    the reaction keeps when the run ends, and which UpdateReaction, DestroyEffectChildren, RemoveReaction and
    SuspendOwnedEffects abort;
  * error boundaries, HandleError and InvokeErrorBoundary, also for the functions of deriveds and teardown functions;
  * [[Inert]] of effects, and the evaluation of a derived whose owner is destroyed or inert;
  * [[Status]] of deriveds: `clean`, and `stale` for the `dirty` that the abort of a disconnection sets;
  * the teardown view of the sources that the batch being flushed wrote.

  JavaScript functions are programs (`Prog`), which may be cyclic; `go` recurses on the free resources of the host and
  throws `overflow` (the `RangeError` of a host) when there are none left. The theorems hold for every amount.
  A derived that is disconnected during its own run, after the run has requested a signal, is `dirty` when the run ends,
  as reactivity.abort.disconnect requires (step 3 of sec-setderivedvalue).
  The machine is in development mode: `derived_references_self` is thrown.
  No program calls `flushSync()`: a flush is an operation of a history (`Op`), not of a function.

  Clause references: sec-get, sec-adddependency, sec-reconnect, sec-checkmutation, sec-internalset, sec-markreactions,
  sec-isdirty, sec-updatederived, sec-executederived, sec-setderivedvalue, sec-suspendownedeffects,
  sec-resumeownedeffects, sec-createeffect, sec-runeffect, sec-updatereaction, sec-commitdependencies,
  sec-removereaction, sec-runteardown, sec-teardownvalue, sec-teardownwrite, sec-destroyeffect,
  sec-destroyeffectchildren, sec-handleerror, sec-invokeerrorboundary, sec-pauseeffect, sec-reactivity-abort-runs,
  sec-getabortsignal, sec-flushbatch, sec-traverseeffecttree, sec-runusereffects.
-/
import SvelteReactivity.Pkg05DerivedEffects03Machine

namespace SvelteReactivity.Pkg07Reactivity05

open SvelteReactivity
open SvelteReactivity.Pkg05DerivedEffects03 (Dp Acc note stamp)

/-- An exception: a runtime error, a read of a derived that does not exist (which JavaScript has no way to express),
  the `RangeError` of the host, or a value that a program throws. -/
inductive Err (V : Type) where
  | orphan
  | unowned
  | inTeardown
  | unsafeMutation
  | selfRef
  | outside
  | missing
  | overflow
  | user (v : V)
  deriving DecidableEq, Repr

/-- The kinds of effects that a program creates: `$effect`, `$effect.pre`, `$effect.root`, the content of a component
  or of a block, and an error boundary (whose function creates its content). -/
inductive EKind where
  | user
  | pre
  | root
  | branch
  | bnd
  deriving DecidableEq, Repr

/-- A JavaScript function over values `V`:
  * `ret v`: it returns the value `v`, which is not callable; `retTd p`: it returns the function `p`; `throw x`;
  * `read u s k`: Get(s), inside `untrack` if `u`; `k` receives the completion, so the function may catch an
    exception (as in the other operations);
  * `write u i v k`: an assignment to the state variable of source `i`, inside `untrack` if `u`;
  * `mkSrc v k`: `let x = $state(v)`; `mkDer fn k`: `const d = $derived.by(fn)`;
  * `mkEff kind fn h k`: creates an effect; `h` is the `onerror` handler of a boundary;
  * `stop e k`: a call of the function that `$effect.root` returned for effect `e`;
  * `signal k`: `getAbortSignal()`; `listen s p next`: `s.addEventListener('abort', p)`; `aborted s k`: `s.aborted`;
  * `say v next`: `console.log(v)`. -/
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

/-- A reaction (sec-reactivity-reactions). -/
inductive Rx where
  | eff (e : Nat)
  | der (d : Nat)
  deriving DecidableEq, Repr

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
  (sec-suspendownedeffects). -/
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

/-- A run record (sec-updatereaction): its number, [[Reaction]], [[Reads]] with [[ReadVersions]], the owned
  signals (sec-reactivity-owned-sources) and the controller of the run. `called`: the function has been called;
  `done`: it has returned or thrown. -/
structure Run where
  id : Nat
  rx : Rx
  acc : Acc := []
  own : List Sig := []
  ctl : Option Nat := none
  called : Bool := false
  done : Bool := false

/-- An abort signal: whether it is aborted, and its listeners. -/
structure SR (V : Type) where
  aborted : Bool := false
  ls : List (Prog V) := []

/-- Why RunEffect is performed: the effect was created, or a flush found it before its first run (`first`); derived
  `d` is connected again (`resume d`); or a flush found the effect dirty (`dirty`). -/
inductive Why where
  | first
  | resume (d : Nat)
  | dirty
  deriving DecidableEq, Repr

/-- Why a signal is aborted: its reaction runs again (step 5 of sec-updatereaction); derived `d` is disconnected (step
  2.b of sec-removereaction); the effect is suspended because `d` is disconnected (step 1.c of
  sec-suspendownedeffects); DestroyEffectChildren of `p` (step 2.a of sec-destroyeffectchildren); the effect was
  destroyed during the run (step 1 of sec-commitdependencies); or the derived was disconnected during the run. The
  signal of a run in progress is aborted when the run ends. -/
inductive AWhy where
  | rerun
  | disc (d : Nat)
  | susp (d e : Nat)
  | kid (p e : Nat)
  | late (e : Nat)
  | cut (d : Nat)
  deriving DecidableEq, Repr

/-- What happened, in order: `get d`: Get of derived `d`; `check d`, `checked d`: IsDirty of `d`
  starts to check its dependencies, and has found it up to date; `renew d r`: ExecuteDerived of `d` starts run `r`;
  `eval d r`: that run calls the function; `evald d`: the evaluation is complete; `start e r w`: the function of effect
  `e` is called, as run `r`; `fin r`: the function of run `r` has returned or thrown; `rerun e w`: RunEffect is
  performed on `e`; `td e`: the teardown function of `e` is called; `susp e`: `e` is being suspended;
  `destroying e`, `dead e`; `connect d`, `disc d`; `wrote i v`; `inert d`: the warning `derived_inert`; `sig r x s`:
  `getAbortSignal()` in run `r` of reaction `x` returns signal `s`; `abort s w`; `caught b x`: boundary `b` handles the
  exception `x`; `say v`; `out r`: the end of an operation, with the exception `r` if it throws. -/
inductive Ev (V : Type) where
  | get (d : Nat)
  | check (d : Nat)
  | checked (d : Nat)
  | renew (d r : Nat)
  | eval (d r : Nat)
  | evald (d : Nat)
  | start (e r : Nat) (w : Why)
  | fin (r : Nat)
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
  their handlers (`tasks`), the runs in progress whose derived was disconnected after they had requested a signal
  (`cut`), and the log. -/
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
  log : List (Ev V)

/-- The parameters: `undefined`, and IsStrictlyEqual, an oracle. -/
structure Cfg (V : Type) where
  undef : V
  eqv : V → V → Bool

/-- The agent state that a function sees (sec-reactivity-agent-state): ActiveEffect, ActiveReaction, InTeardown, and
  whether its reads of sources see the teardown view. Untracking is a flag of each read and write of a program. -/
structure Ctx where
  ae : Option Nat
  ar : Option Rx
  td : Bool
  vw : Bool

/-- Event handlers, timers, the top level of a module: no current effect and no active reaction. -/
def Ctx.top : Ctx := ⟨none, none, false, false⟩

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

/-- Steps 4 to 7 of InternalSet (sec-internalset): the source takes the value, with a new version, and the deriveds that
  depend on it are not clean any more. The batch records the previous value; a write in a teardown removes the source
  from the teardown view (sec-teardownwrite). -/
def setSrc (td : Bool) (i : Nat) (v : V) (st : St V) : St V :=
  { st with
    sval := fset st.sval i v, sver := fset st.sver i (st.wv + 1), wv := st.wv + 1
    ders := fun d => { st.ders d with clean := (st.ders d).clean && !st.touches i (st.nd + 1) d }
    batch := fset st.batch i (some ((st.batch i).getD (st.sval i)))
    view := if td then fset st.view i none else st.view }.emit (.wrote i v)

/-- Set (sec-set) after CheckMutation: an equal value changes nothing but the teardown view. -/
def assignSrc (cf : Cfg V) (td : Bool) (i : Nat) (v : V) (st : St V) : St V :=
  if cf.eqv v (st.sval i) then { st with view := if td then fset st.view i none else st.view }
  else setSrc td i v st

/-- Changes the innermost run record. -/
def onTop (f : Run → Run) : List Run → List Run
  | [] => []
  | F :: rest => f F :: rest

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
  progress. -/
def newEff (kind : EKind) (fn : Prog V) (h : Err V → Prog V) (ae : Option Nat) (st : St V) : St V :=
  { st with
    effs := fset st.effs st.ne { kind := kind, fn := fn, onerr := h, parent := ae, pending := true, inert := st.inertOf ae }
    ne := st.ne + 1
    coll := if kind = EKind.user then st.coll.map (· ++ [st.ne]) else st.coll }

/-- Step 6.a of CreateEffect: the effect is appended to the children of its parent. -/
def attach (p : Option Nat) (e : Nat) (st : St V) : St V :=
  match p with
  | some p => st.setE p { st.effs p with kids := (st.effs p).kids ++ [e] }
  | none => st

/-- AddDependency (sec-adddependency) in the innermost run. -/
def track (s : Sig) (st : St V) : St V := st.top (fun F => { F with acc := note F.acc s })

/-- Step 4 of Get (sec-get). -/
def stampS (s : Sig) (st : St V) : St V := st.top (fun F => { F with acc := stamp F.acc s (some (st.curVer s)) })

/-- ExecuteDerived starts: the derived is being evaluated (step 3 of sec-executederived, step 2 of
  sec-updatereaction). -/
def pushD (d : Nat) (st : St V) : St V :=
  { st with runs := { id := st.nr, rx := .der d } :: st.runs, nr := st.nr + 1 }.emit (.renew d st.nr)

/-- The function of the derived whose evaluation is the innermost run is called (step 6 of sec-updatereaction). -/
def callD (d : Nat) (st : St V) : St V :=
  match st.runs with
  | [] => st
  | F :: rest => ({ st with runs := { F with called := true } :: rest }.setD d { st.ders d with redo := false }).emit (.eval d F.id)

/-- The start of a run of effect `e` (step 5 of sec-runeffect, steps 2 and 3 of sec-updatereaction); a suspended
  effect is not suspended any more (step 1.a of sec-resumeownedeffects). -/
def pushE (e : Nat) (w : Why) (st : St V) : St V :=
  ({ st with runs := { id := st.nr, rx := .eff e, called := true } :: st.runs, nr := st.nr + 1 }.setE e
    { st.effs e with pending := false, susp := false }).emit (.start e st.nr w)

/-- The controller of reaction `x` is aborted: [[AbortController]] is null, and the signal is aborted
  (sec-reactivity-abort-runs). The listeners are called by the operation `fire`. -/
def abortCtl (x : Rx) (s : Nat) (w : AWhy) (st : St V) : St V :=
  let st := { st with sigs := fset st.sigs s { st.sigs s with aborted := true } }
  (match x with
    | .eff e => st.setE e { st.effs e with ctl := none }
    | .der d => st.setD d { st.ders d with ctl := none }).emit (.abort s w)

/-- "If a run of reaction `x` requested an abort signal, abort it". -/
def abortIf (x : Rx) (w : AWhy) (st : St V) : St V :=
  match st.ctlOf x with
  | none => st
  | some s => abortCtl x s w st

/-- The listeners of a signal. -/
def St.lsOf (st : St V) : Option Nat → List (Prog V)
  | none => []
  | some s => (st.sigs s).ls

/-- The signal of the innermost run is aborted. -/
def abortTop (s : Nat) (w : AWhy) (st : St V) : St V :=
  ({ st with sigs := fset st.sigs s { st.sigs s with aborted := true } }.top (fun F => { F with ctl := none })).emit (.abort s w)

/-- The signal `s` of the innermost run is aborted, if there is one. -/
def abortLate (s : Option Nat) (w : AWhy) (st : St V) : St V :=
  match s with
  | none => st
  | some s => abortTop s w st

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
def commitE (e : Nat) (F : Run) (st : St V) : St V := st.setE e { st.effs e with deps := resolve st F.acc }

/-- The same for derived `d`, which records the version that each dependency has when the run ends
  (step 3 of sec-commitdependencies). -/
def commitD (d : Nat) (F : Run) (st : St V) : St V :=
  st.setD d { st.ders d with deps := F.acc.map (fun p => ⟨p.1, st.curVer p.1⟩) }

/-- The innermost run ends (step 9 of sec-updatereaction). -/
def popRun (st : St V) : St V := { st with runs := st.runs.tail }

/-- The innermost run, of derived `d`, ends; its controller becomes that of the derived. -/
def popD (d : Nat) (st : St V) : St V :=
  match st.runs with
  | [] => st
  | F :: rest => { st with runs := rest }.setD d { st.ders d with ctl := F.ctl }

/-- The innermost run, of effect `e`, ends (step 8 of sec-runeffect): its controller becomes that of the effect, and
  `td` is the function that it returned, if any. `ran`: it returned normally. -/
def popE (e : Nat) (td : Option (Prog V)) (ran : Bool) (st : St V) : St V :=
  match st.runs with
  | [] => st
  | F :: rest => { st with runs := rest }.setE e { st.effs e with ctl := F.ctl, td := td, ran := (st.effs e).ran || ran }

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

/-- The same at the end of a run of derived `k` whose signal is `s`, if the derived was disconnected during the run. -/
def staleLate (k : Nat) (s : Option Nat) (st : St V) : St V := if s.isSome then setStale k st else st

/-- Step 2.b of RemoveReaction for the run in progress of derived `k`, if any: its signal is to be aborted when it
  ends. -/
def cutRun (k : Nat) (st : St V) : St V :=
  { st with cut := (st.runs.filter (fun F => decide (F.rx = .der k) && F.ctl.isSome)).map (·.id) ++ st.cut }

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

/-- Step 2.b of DestroyEffectChildren: a root effect becomes independent. -/
def detach (e : Nat) (st : St V) : St V := st.setE e { st.effs e with parent := none }

/-- Step 3 of DestroyEffect, without RemoveReaction. -/
def clearDeps (e : Nat) (st : St V) : St V := st.setE e { st.effs e with deps := [] }

/-- Step 6 of DestroyEffect. The parent keeps the effect in its [[Children]]: nothing visits a destroyed one. -/
def markDead (e : Nat) (st : St V) : St V := (st.setE e { st.effs e with dead := true, deps := [] }).emit (.dead e)

/-- The effect leaves [[OwnedEffects]] of `d` (step 5 of sec-executederived). -/
def popOwned (d e : Nat) (st : St V) : St V :=
  st.setD d { st.ders d with owned := (st.ders d).owned.filter (fun x => decide (x ≠ e)) }

/-- Boundary `b` handles the exception `x` (sec-svelte-boundary): its content is destroyed, and its handler is called in
  a task. -/
def catchB (b : Nat) (x : Err V) (st : St V) : St V :=
  ({ st with tasks := st.tasks ++ [(b, x)] }.setE b { st.effs b with kids := [] }).emit (.caught b x)

/-- The start of a batch: TeardownView has the values from before its writes, and CollectedEffects is an empty List. -/
def beginRound (st : St V) : St V := { st with coll := some [], seen := [], view := st.batch, batch := fun _ => none }

/-- The end of the traversal: CollectedEffects is null. -/
def endTrav (st : St V) : St V := { st with coll := none }

/-- The end of a flush. -/
def endFlush (st : St V) : St V := { st with coll := none, view := fun _ => none }

/-- Whether [[Status]] of effect `e` is not `clean`: it has not run yet, or MarkReactions (sec-markreactions) has reached
  it, because a source that it depends on has another version, or a derived that it depends on is not clean or has
  another version. Nothing is evaluated. -/
def St.marked (st : St V) (e : Nat) : Bool :=
  (st.effs e).pending || (st.effs e).deps.any (fun p => decide (st.curVer p.sig ≠ p.ver) || match p.sig with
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

/-- ValidateEffectCreation (sec-validateeffectcreation), for `$effect` and `$effect.pre`. -/
def validate (c : Ctx) : EKind → Option (Err V)
  | .user | .pre => match c.ae, c.ar with
    | none, none => some .orphan
    | none, some _ => some .unowned
    | some _, _ => if c.td then some .inTeardown else none
  | _ => none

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
def St.evaluating (st : St V) (d : Nat) : Bool := st.runs.any (fun F => decide (F.rx = .der d))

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

/-- Whether an effect may still run for the reason `w` once its children are destroyed, its teardown function has been
  called and its signal has not been aborted yet; the first two run code. It was not destroyed, and it did not run and
  was not suspended in between. -/
def ready (w : Why) (r : ER V) : Bool :=
  !r.dead && r.td.isNone && match w with
    | .first => r.pending
    | .resume _ => r.susp
    | .dirty => !r.deps.isEmpty && !r.pending && !r.susp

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

/-- The agent state in the function of derived `d` (step 4 of sec-executederived, step 3 of sec-updatereaction). -/
def ctxD (c : Ctx) (owner : Option Nat) (d : Nat) : Ctx := ⟨owner, some (.der d), c.td, false⟩

/-- The agent state in the function of effect `e` (step 2 of sec-runeffect, step 3 of sec-updatereaction): whatever the
  caller is, the active reaction is the effect, or none for the effects that only hold others. -/
def ctxE (c : Ctx) (e : Nat) (kind : EKind) : Ctx :=
  ⟨some e, if kind = .user ∨ kind = .pre then some (.eff e) else none, c.td, false⟩

/-- The agent state in a teardown function that RunTeardown calls (step 4 of sec-runteardown). -/
def ctxT (c : Ctx) : Ctx := ⟨c.ae, none, true, true⟩

/-- The agent state in a teardown function that SuspendOwnedEffects calls: InTeardown is not set. -/
def ctxS (c : Ctx) : Ctx := ⟨c.ae, none, c.td, c.vw⟩

/-- The agent state in a listener of an abort signal: ActiveReaction and ActiveEffect are null
  (sec-reactivity-abort-runs). -/
def ctxA (td : Bool) : Ctx := ⟨none, none, td, false⟩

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

/-- The signals of `ps` that are not among `acc`. -/
def leaves (ps : List Dp) (acc : Acc) : List Sig :=
  (ps.map (·.sig)).filter (fun s => !acc.any (fun p => decide (p.1 = s)))

/-- Steps 4.a of CommitDependencies: `rx` is added to [[Reactions]] of what it read. -/
def addReacts (rx : Rx) (ss : List Sig) (st : St V) : St V := ss.foldl (fun st s => addReact rx s st) st

/-- The effects in creation order. -/
def St.all (st : St V) : List Nat := List.range st.ne

/-- The roots of the effect trees. -/
def St.roots (st : St V) : List Nat := st.all.filter (fun e => (st.effs e).parent.isNone && !(st.effs e).dead)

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
    | none => rec (.exec c (k (.ok v))) (assignSrc cf c.td i v st)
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
  else rec (.drop c (.eff e) (leaves (st.effs e).deps F.acc)) (addReacts (.eff e) (F.acc.map (·.1)) (commitE e F st))

/-- The signal of run `F` of a derived, if the derived was disconnected during the run. -/
def lateD (F : Run) (st : St V) : Option Nat := if st.cut.contains F.id then F.ctl else none

/-- The signal of run `F` of effect `e`, if the effect was destroyed during the run. -/
def lateE (e : Nat) (F : Run) (st : St V) : Option Nat := if (st.effs e).dead then F.ctl else none

/-- Steps 6 to 9 of UpdateReaction (sec-updatereaction) for derived `d`, and SetDerivedValue: its function `fn` is called,
  in run `F`. -/
def evalTail (cf : Cfg V) (rec : Task V → St V → Res V) (c : Ctx) (d : Nat) (owner : Option Nat) (fn : Prog V) (st : St V) : Res V :=
  let q := rec (.exec (ctxD c owner d) fn) st
  match q.1.runs with
  | [] => (q.1, .error .missing)
  | F :: _ =>
    let h := handled rec c owner q
    let r := settleD rec c d F h.1
    let q2 := rec (.fire c.td (r.1.lsOf (lateD F r.1))) (popD d (abortLate (lateD F r.1) (.cut d) (staleLate d (lateD F r.1) r.1)))
    andThen (q2.1, r.2) fun _ st => (storeD cf d (derVal cf q.2 h.2) st, unitOf h.2)

/-- ExecuteDerived (sec-executederived) with UpdateReaction (sec-updatereaction). -/
def evalB (cf : Cfg V) (rec : Task V → St V → Res V) (c : Ctx) (d : Nat) (st : St V) : Res V :=
  let owner := (st.ders d).owner
  let fn := (st.ders d).fn
  if !c.td && (st.ders d).val.isSome && st.off owner then (inertD d st, .ok .unit)
  else if st.evaluating d then (st, .error .selfRef)
  else
    let q0 := rec (.destroyOwned ⟨owner, none, c.td, false⟩ d) (pushD d st)
    match q0.2 with
    | .error x => (popRun q0.1, .error x)
    | .ok _ => evalTail cf rec c d owner fn
        (rec (.fire c.td (q0.1.lsOf (q0.1.ctlOf (.der d)))) (callD d (abortIf (.der d) .rerun q0.1))).1

/-- Steps 6 to 9 of UpdateReaction for effect `e`, and the rest of RunEffect (sec-runeffect): its function is called. -/
def runTail (rec : Task V → St V → Res V) (c : Ctx) (e : Nat) (kind : EKind) (fn : Prog V) (st : St V) : Res V :=
  let q := rec (.exec (ctxE c e kind) fn) st
  match q.1.runs with
  | [] => (q.1, .error .missing)
  | F :: _ =>
    let h := handled rec c (some e) q
    let r := settleE rec ⟨some e, none, c.td, c.vw⟩ e F h.1
    let q2 := rec (.fire c.td (r.1.lsOf (lateE e F r.1)))
      (popE e (fnOf h.2) q.2.isOk (abortLate (lateE e F r.1) (.late e) r.1))
    andThen (q2.1, unitOf r.2) fun _ st =>
    andThen (st, unitOf h.2) fun _ st =>
      if (st.effs e).dead then rec (.tear c e) st else (st, .ok .unit)

/-- Step 5 of RunEffect: if the effect may still run (`ready`), the signal of its last run is aborted, and it runs. -/
def runGo (rec : Task V → St V → Res V) (c : Ctx) (e : Nat) (w : Why) (st : St V) : Res V :=
  if !ready w (st.effs e) then (st, .ok .unit)
  else runTail rec c e (st.effs e).kind (st.effs e).fn
    (rec (.fire c.td (st.lsOf (st.ctlOf (.eff e)))) (pushE e w (abortIf (.eff e) .rerun st))).1

/-- RunEffect (sec-runeffect) with UpdateReaction (sec-updatereaction). -/
def runB (rec : Task V → St V → Res V) (c : Ctx) (e : Nat) (w : Why) (st : St V) : Res V :=
  if (st.effs e).dead then (st, .ok .unit)
  else
    let c1 : Ctx := ⟨some e, none, c.td, c.vw⟩
    andThen (rec (.destroyL c1 e (st.effs e).kids) (clearKids e (st.emit (.rerun e w)))) fun _ st =>
    andThen (if w = .dirty then rec (.tear c1 e) st else (st, .ok .unit)) fun _ st => runGo rec c e w st

/-- The effect `e` is suspended, and its teardown function `td` is called, if it has one (step 1.b of
  sec-suspendownedeffects). -/
def suspTd (rec : Task V → St V → Res V) (c : Ctx) (e : Nat) (td : Option (Prog V)) (st : St V) : Res V :=
  match td with
  | none => (suspE e st, .ok .unit)
  | some p => rec (.exec (ctxS c) p) ((suspE e st).emit (.td e))

/-- SuspendOwnedEffects (sec-suspendownedeffects) for the effect `e` of `d`. -/
def suspB (rec : Task V → St V → Res V) (c : Ctx) (d e : Nat) (st : St V) : Res V :=
  let r := st.effs e
  if r.dead || (r.td.isNone && r.ctl.isNone) then (st, .ok .unit)
  else
    andThen (suspTd rec c e r.td st) fun _ st =>
    let ls := if (st.effs e).ctl = r.ctl then st.lsOf r.ctl else []
    let q := rec (.fire c.td ls) (if (st.effs e).ctl = r.ctl then abortIf (.eff e) (.susp d e) st else st)
    andThen (rec (.drop c (.eff e) (r.deps.map (·.sig))) q.1) fun _ st => rec (.destroyL c e r.kids) st

/-- RemoveReaction (sec-removereaction) of `rx` from derived `k`. -/
def dropB (rec : Task V → St V → Res V) (c : Ctx) (rx : Rx) (k : Nat) (st : St V) : Res V :=
  let st := delReact rx k st
  if (st.ders k).reacts.isEmpty && !st.reading (.der k) then
    let q := rec (.fire c.td (st.lsOf (st.ctlOf (.der k)))) (disconnect k (cutRun k (abortIf (.der k) (.disc k) (staleIf k st))))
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
      let q := rec (.fire c.td (st.lsOf (st.ctlOf (.eff e)))) (abortIf (.eff e) (.kid p e) st)
      if (st.effs e).kind = .root then rec (.destroyL c p es) (detach e q.1)
      else andThen (rec (.destroy c e) q.1) fun _ st => rec (.destroyL c p es) st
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
        andThen (rec (.check .top (st.effs e).deps) st) fun o st =>
        andThen (runDirty rec e o st) fun _ st =>
        rec (.trav ((st.effs e).kids ++ es)) st
      else rec (.trav ((st.effs e).kids ++ es)) st
  | .users [], st => (st, .ok .unit)
  | .users (e :: es), st =>
    if (st.effs e).dead || (st.effs e).inert then rec (.users es) st
    else if (st.effs e).pending then
      andThen (rec (.runE .top e .first) st) fun _ st => rec (.users es) st
    else
      andThen (rec (.check .top (st.effs e).deps) st) fun o st =>
      andThen (runDirty rec e o st) fun _ st =>
      rec (.users es) st
  | .handlers [], st => (st, .ok .unit)
  | .handlers ((b, x) :: bs), st =>
    andThen (rec (.exec .top ((st.effs b).onerr x)) st) fun _ st => rec (.handlers bs) st
  | .round, st =>
    andThen (rec (.trav st.roots) (beginRound st)) fun _ st =>
    andThen (rec (.trav st.all) st) fun _ st =>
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
    view := fun _ => none, batch := fun _ => none, tasks := [], cut := [], log := [] }

end SvelteReactivity.Pkg07Reactivity05
