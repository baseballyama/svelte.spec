/-
  Annex D.1, package 07-reactivity-09 (sec-reactivity-owned-sources, sec-checkmutation,
  sec-reactivity-self-invalidation): a machine whose reactions create sources, deriveds and child effects while they
  run, with the [[Status]] of effects, the scheduled effects of a batch, and reactions of every kind that
  CheckMutation distinguishes.

  The machine of `Pkg05DerivedEffects04Machine.lean` creates signals too, but it has no [[Status]] and schedules
  nothing (a flush compares the versions of all effects), so it cannot say that a write does not schedule an effect;
  the machines that schedule (`Effects.lean`, `MachineEffects.lean`) have a fixed set of sources. This machine has
  * CreateSource and CreateDerived in a run, with the owned signals of the run (sec-createsource, sec-createderived);
  * MarkReactions, with `dirty` for a direct dependency and `maybe-dirty` for one through deriveds, [[Writes]] of a run,
    WeakenPreviousMarks, ScheduleSelfInvalidation, and step 7.d of UpdateReaction;
  * effects of the kinds `user`, `pre`, `render`, `block` and `eager`, and the eager effects that a write runs before
    it completes (sec-reactivity-effect-kinds);
  * the constructs of a template that evaluate an expression in a block effect, in a render effect or in a derived
    (`Site`).

  Two steps are about owned sources:
  * step 1.a of MarkReactions skips an effect that is ActiveEffect *and running*: an effect is ActiveEffect also while a
    derived that it owns is evaluated by another reader, and a write of that derived must reach it. The step also skips a
    running effect if its run owns the source that was written (`ownsRunning`), whatever code makes the write: a child
    effect may write the source, and the effect may depend on it through a derived that its previous run read;
  * step 7.d of UpdateReaction counts only a change that comes from a source that the run does not own: `foreign` is
    ChangedByOthers (sec-changedbyothers). That operation treats a derived with an assigned value like a source; this
    machine has no assignment to a derived.

  Simplifications: outside experimental async mode, in runes mode; no teardown functions, no `flushSync()` inside a
  reaction, no root and branch effects, no assignment to a derived; only an effect of kind `user` or `pre` creates
  effects; the machine has no [[Connected]], and a derived is checked by the versions of its dependencies at every read;
  an exception of the function of a derived is its value and is not given to an error boundary; IsDirty compares the
  versions of the sources once more before it makes an effect clean. JavaScript functions are programs (`Prog`), which may
  be cyclic; `go` recurses on the free resources of the host and throws `overflow` when there are none left. The
  theorems hold for every amount.

  Clause references: sec-get, sec-adddependency, sec-createsource, sec-createderived, sec-checkmutation, sec-set,
  sec-internalset, sec-markreactions, sec-scheduleeffect, sec-scheduleselfinvalidation, sec-reachselfinvalidation,
  sec-isdirty, sec-updatederived, sec-executederived, sec-setderivedvalue, sec-createeffect, sec-runeffect,
  sec-updatereaction, sec-changedbyothers, sec-weakenpreviousmarks, sec-commitdependencies, sec-destroyeffect, sec-flushbatch,
  sec-processbatch, sec-runusereffects.
-/
import SvelteReactivity.Basic

namespace SvelteReactivity.Pkg07Reactivity09

open SvelteReactivity

/-- An exception: `state_unsafe_mutation`, `derived_references_self`, the creation of an effect that this machine does not
  model, a signal that does not exist (JavaScript has no way to express that), the `RangeError` of the host, or a
  value that a program throws. -/
inductive Err (V : Type) where
  | unsafeMutation
  | selfRef
  | noEffectHere
  | missing
  | overflow
  | user (v : V)
  deriving DecidableEq, Repr

/-- [[Kind]] of an effect (sec-reactivity-effect-kinds): `$effect`, `$effect.pre`, a template effect, a block effect, and
  an eager effect (`$inspect`). -/
inductive EKind where
  | user
  | pre
  | render
  | block
  | eager
  deriving DecidableEq, Repr

/-- A JavaScript function over values `V`:
  * `ret v`, `throw x`;
  * `read u s k`: Get(s), inside `untrack` if `u`; `k` receives the completion, so the function may catch an exception;
  * `write u i v k`: an assignment to the state variable of source `i`, inside `untrack` if `u`;
  * `mkSrc v k`: `let x = $state(v)`; `mkDer fn k`: `const d = $derived.by(fn)`;
  * `mkEff kind fn k`: the creation of an effect;
  * `say v next`: `console.log(v)`. -/
inductive Prog (V : Type) where
  | ret (v : V)
  | throw (x : Err V)
  | read (u : Bool) (s : Sig) (k : Except (Err V) V → Prog V)
  | write (u : Bool) (i : Nat) (v : V) (k : Except (Err V) V → Prog V)
  | mkSrc (v : V) (k : Nat → Prog V)
  | mkDer (fn : Prog V) (k : Nat → Prog V)
  | mkEff (kind : EKind) (fn : Prog V) (k : Except (Err V) Nat → Prog V)
  | say (v : V) (next : Prog V)

/-- An element of [[Deps]] (sec-reactivity-reactions): a signal and the version recorded. -/
structure Dp where
  sig : Sig
  ver : Nat
  deriving DecidableEq, Repr

/-- The record of a derived (sec-reactivity-derived-records): [[Fn]], [[Owner]], [[Value]] with [[IsError]] (`none`:
  [[HasRun]] is false), [[Version]] and [[Deps]]. `last` is instrumentation: the number of the run that stored [[Deps]]. -/
structure DR (V : Type) where
  fn : Prog V
  owner : Option Nat
  val : Option (Except (Err V) V) := none
  ver : Nat := 0
  deps : List Dp := []
  last : Option Nat := none

/-- The record of an effect (sec-reactivity-effect-records): [[Kind]], [[Fn]], [[Parent]], [[Children]], [[Deps]],
  [[Status]], [[Destroyed]]; `begun`: its first run has started. `last` is the number of the run that stored
  [[Deps]]; `lost`: its last run threw, or an exception ended a flush that was about to run it (both are
  instrumentation). -/
structure ER (V : Type) where
  kind : EKind
  fn : Prog V
  parent : Option Nat := none
  kids : List Nat := []
  deps : List Dp := []
  status : Status := .clean
  dead : Bool := false
  begun : Bool := false
  last : Option Nat := none
  lost : Bool := false

/-- A run record (sec-updatereaction): its number, [[Reaction]], the ActiveEffect during the run, [[Reads]] with
  [[ReadVersions]], the owned signals (sec-reactivity-owned-sources), [[Writes]] and [[Start]]. -/
structure Run where
  id : Nat
  rx : Rx
  ae : Option Nat
  start : Nat
  acc : List Dp := []
  own : List Sig := []
  ws : List Nat := []

/-- What happened, in order: `start r x`: the function of reaction `x` is called, as run `r`; `own r s`: run `r` creates the
  signal `s`; `read r s u`: run `r` reads `s`, inside `untrack` if `u`; `wrote a i v`: source `i` takes the
  value `v`, and `a` is ActiveEffect; `fail e`: a run of effect `e` throws, or the exception that ends a flush
  drops `e`; `say v`; `out x`: the end of an operation, with its exception, if any. -/
inductive Ev (V : Type) where
  | start (r : Nat) (x : Rx)
  | own (r : Nat) (s : Sig)
  | read (r : Nat) (s : Sig) (u : Bool)
  | wrote (a : Option Nat) (i : Nat) (v : V)
  | fail (e : Nat)
  | say (v : V)
  | out (x : Option (Err V))
  deriving DecidableEq

/-- The state: the sources ([[Value]], [[Version]]; `ns` is the next one), WriteVersion, the deriveds `0 .. nd - 1`, the
  effects `0 .. ne - 1`, the runs in progress (innermost first; `nr` is the number of the next), [[Scheduled]] of
  the current batch, CollectedEffects and the log. -/
structure St (V : Type) where
  sval : Nat → V
  sver : Nat → Nat
  ns : Nat
  wv : Nat
  ders : Nat → DR V
  nd : Nat
  effs : Nat → ER V
  ne : Nat
  runs : List Run
  nr : Nat
  sched : List Nat
  coll : List Nat
  log : List (Ev V)

/-- The parameters: `undefined`, IsStrictlyEqual and ToBoolean, oracles. -/
structure Cfg (V : Type) where
  undef : V
  eqv : V → V → Bool
  truthy : V → Bool

variable {V : Type}

/-! ### Primitive changes of the state -/

/-- Records an event. -/
def St.emit (st : St V) (e : Ev V) : St V := { st with log := st.log ++ [e] }

/-- Changes the record of an effect. -/
def St.setE (st : St V) (e : Nat) (r : ER V) : St V := { st with effs := fset st.effs e r }

/-- The current [[Version]] of a signal. -/
def St.curVer (st : St V) : Sig → Nat
  | .src i => st.sver i
  | .der d => (st.ders d).ver

/-- Whether a signal exists. -/
def St.has (st : St V) : Sig → Bool
  | .src i => decide (i < st.ns)
  | .der d => decide (d < st.nd)

/-- ActiveEffect (sec-reactivity-agent-state). -/
def St.ae (st : St V) : Option Nat := match st.runs with
  | F :: _ => F.ae
  | [] => none

/-- Whether a run of the reaction `x` is in progress. -/
def St.runningRx (st : St V) (x : Rx) : Bool := st.runs.any (fun F => decide (F.rx = x))

/-- Step 3 of CreateSource and of CreateDerived: the running reaction owns the signal. -/
def ownS (s : Sig) (st : St V) : St V :=
  match st.runs with
  | F :: rest => { st with runs := { F with own := s :: F.own } :: rest }.emit (.own F.id s)
  | [] => st

/-- CreateSource (sec-createsource). -/
def newSrc (v : V) (st : St V) : St V :=
  ownS (.src st.ns) { st with sval := fset st.sval st.ns v, sver := fset st.sver st.ns 0, ns := st.ns + 1 }

/-- CreateDerived (sec-createderived): the owner is ActiveEffect; the function is not called. -/
def newDer (fn : Prog V) (st : St V) : St V :=
  ownS (.der st.nd) { st with ders := fset st.ders st.nd { fn := fn, owner := st.ae }, nd := st.nd + 1 }

/-- Steps 1, 2 and 4 of CreateEffect (sec-createeffect). An effect that runs at once is not marked `dirty`: its run starts
  before anything can see that. -/
def newEff (kind : EKind) (fn : Prog V) (st : St V) : St V :=
  { st with
    effs := fset st.effs st.ne { kind := kind, fn := fn, parent := st.ae, status := if kind = .user then .dirty else .clean }
    ne := st.ne + 1
    sched := if kind = .user then st.sched ++ [st.ne] else st.sched }

/-- Step 6.a of CreateEffect: the effect is appended to the children of its parent. -/
def attach (e : Nat) (st : St V) : St V :=
  match (st.effs e).parent with
  | some p => st.setE p { st.effs p with kids := (st.effs p).kids ++ [e] }
  | none => st

/-- Whether the signal is in the list. -/
def hasSig (ps : List Dp) (s : Sig) : Bool := ps.any (fun p => decide (p.sig = s))

/-- Steps 1 and 4 of Get (sec-get), and AddDependency (sec-adddependency): the read of `s` by the innermost run. A signal
  that the run owns is not recorded, and of several reads the first one counts. -/
def record (u : Bool) (s : Sig) (st : St V) : St V :=
  match st.runs with
  | F :: rest =>
    let acc := if (u || F.own.contains s || hasSig F.acc s) = true then F.acc else F.acc ++ [⟨s, st.curVer s⟩]
    { st with runs := { F with acc := acc } :: rest }.emit (.read F.id s u)
  | [] => st

/-- Whether the signal `s` is among the dependencies `ps`, or a dependency of a derived in them, to a depth of `n` deriveds:
  the paths of [[Reactions]] that MarkReactions and ReachSelfInvalidation follow (sec-markreactions,
  sec-reachselfinvalidation), from their end. -/
def reach (st : St V) : Nat → List Dp → Sig → Bool
  | 0, ps, s => hasSig ps s
  | n + 1, ps, s => hasSig ps s || ps.any (fun p => match p.sig with
      | .der d => reach st n (st.ders d).deps s
      | .src _ => false)

/-- Whether a run of the effect `x` is in progress that owns the source `i`. -/
def St.ownsRunning (st : St V) (x i : Nat) : Bool :=
  st.runs.any (fun F => decide (F.rx = .eff x) && F.own.contains (.src i))

/-- MarkReactions reaches the effect `x` from the source `i` (sec-markreactions): it exists and depends on `i`, and it is not
  a running effect that makes the write or that owns the source (step 1.a). -/
def hits (i : Nat) (st : St V) (x : Nat) : Bool :=
  decide (x < st.ne) && !(st.effs x).dead && !(decide (st.ae = some x) && st.runningRx (.eff x) || st.ownsRunning x i) &&
    reach st st.nd (st.effs x).deps (.src i)

/-- The [[Status]] that MarkReactions gives (steps 1.b.i, 1.c.i and 1.d): `dirty` if the source is a dependency,
  `maybe-dirty` if it is one of a derived; a `dirty` effect stays so. -/
def marked (i : Nat) (r : ER V) : Status :=
  if hasSig r.deps (.src i) then .dirty else if r.status = .dirty then .dirty else .maybeDirty

/-- MarkReactions(source, dirty, user) with ScheduleEffect (sec-scheduleeffect). Eager effects are not scheduled: the write
  runs them (`eagerHits`). -/
def mark (i : Nat) (st : St V) : St V :=
  { st with
    effs := fun x => if hits i st x then { st.effs x with status := marked i (st.effs x) } else st.effs x
    sched := st.sched ++ (List.range st.ne).filter (fun x =>
      hits i st x && decide ((st.effs x).kind ≠ .eager) && decide ((st.effs x).status ≠ .dirty) && !st.sched.contains x) }

/-- The eager effects to run once a write to the source `i` completes (step 1.b.ii of sec-markreactions). -/
def eagerHits (i : Nat) (st : St V) : List Nat :=
  (List.range st.ne).filter (fun x => hits i st x && decide ((st.effs x).kind = .eager))

/-- Step 8 of InternalSet (sec-internalset): the source is appended to [[Writes]] of the innermost run. -/
def noteWrite (i : Nat) (st : St V) : St V :=
  match st.runs with
  | F :: rest =>
    let notes : Bool := match F.rx, F.ae with
      | .der _, _ => true
      | .eff _, some a => decide ((st.effs a).status = .clean)
      | .eff _, none => false
    { st with runs := { F with ws := if notes then F.ws ++ [i] else F.ws } :: rest }
  | [] => st

/-- Step 5 of InternalSet (sec-internalset): the source takes the value, with a new version. -/
def put (i : Nat) (v : V) (st : St V) : St V :=
  { st with sval := fset st.sval i v, sver := fset st.sver i (st.wv + 1), wv := st.wv + 1 }.emit (.wrote st.ae i v)

/-- Steps 5, 7 and 8 of InternalSet (sec-internalset). -/
def wr (i : Nat) (v : V) (st : St V) : St V := noteWrite i (mark i (put i v st))

/-- The start of a run of derived `d` (steps 2 and 3 of sec-updatereaction, step 4 of sec-executederived). -/
def beginD (d : Nat) (st : St V) : St V :=
  { st with runs := { id := st.nr, rx := .der d, ae := (st.ders d).owner, start := st.wv } :: st.runs,
            nr := st.nr + 1 }.emit (.start st.nr (.der d))

/-- The start of a run of effect `e` (steps 2 and 5 of sec-runeffect, steps 2 and 3 of sec-updatereaction). The effect is
  not waiting to be run any more. -/
def beginE (e : Nat) (st : St V) : St V :=
  { st with
    effs := fset st.effs e { st.effs e with status := .clean, begun := true, lost := false }
    sched := st.sched.filter (fun x => decide (x ≠ e))
    coll := st.coll.filter (fun x => decide (x ≠ e))
    runs := { id := st.nr, rx := .eff e, ae := some e, start := st.wv } :: st.runs
    nr := st.nr + 1 }.emit (.start st.nr (.eff e))

/-- Step 2 of SetDerivedValue (sec-setderivedvalue): whether the new result keeps the value. -/
def sameVal (c : Cfg V) : Option (Except (Err V) V) → Except (Err V) V → Bool
  | some (.ok w), .ok v => c.eqv v w
  | _, _ => false

/-- Step 7.e of UpdateReaction: [[Writes]] of a run that ends are appended to those of the enclosing run. -/
def pass (ws : List Nat) : List Run → List Run
  | G :: rest => { G with ws := G.ws ++ ws } :: rest
  | [] => []

/-- The end of the innermost run, a run of derived `d` with the result `v` (CommitDependencies, step 3 with the versions at
  the end of the run, and SetDerivedValue). -/
def endD (c : Cfg V) (v : Except (Err V) V) (st : St V) : St V :=
  match st.runs with
  | { id := id, rx := .der d, acc := acc, ws := ws, .. } :: rest =>
    let same := sameVal c (st.ders d).val v
    { st with
      ders := fset st.ders d { st.ders d with
        deps := acc.map (fun p => ⟨p.sig, st.curVer p.sig⟩), last := some id
        val := if same then (st.ders d).val else some v, ver := if same then (st.ders d).ver else st.wv + 1 }
      wv := if same then st.wv else st.wv + 1
      runs := match v with | .ok _ => pass ws rest | .error _ => rest }
  | _ => st

/-- ChangedByOthers (sec-changedbyothers): the signal `s` has changed since the run `F` started because of a source that the run does not own, to a depth of `n`
  deriveds: a source that `F` does not own was written since, or `s` is a derived with such a dependency. -/
def foreign (st : St V) (F : Run) : Nat → Sig → Bool
  | _, .src i => decide (F.start < st.sver i) && !F.own.contains (.src i)
  | 0, .der _ => false
  | n + 1, .der d => (st.ders d).deps.any (fun p => foreign st F n p.sig)

/-- The [[Status]] of effect `e` at the end of its run `F`, whose dependencies are now `F.acc`:
  * WeakenPreviousMarks (sec-weakenpreviousmarks): a `dirty` that comes from an edge of the previous run becomes
    `maybe-dirty`;
  * step 7.c of UpdateReaction, ScheduleSelfInvalidation (sec-scheduleselfinvalidation): `dirty` if the effect depends on
    a source that the run wrote and does not own, `maybe-dirty` if it does so through deriveds;
  * step 7.d: `dirty` if a dependency has not the version that the run read, for a change that is not the run's own. -/
def endStatus (st : St V) (F : Run) (s : Status) : Status :=
  match s with
  | .dirty => if F.acc.any (fun p => match p.sig with | .src i => decide (F.start < st.sver i) | .der _ => false) then .dirty
      else .maybeDirty
  | .maybeDirty => .maybeDirty
  | .clean =>
    let ws := F.ws.filter (fun i => !F.own.contains (.src i))
    if ws.any (fun i => hasSig F.acc (.src i)) then .dirty
    else if ws.any (fun i => reach st st.nd F.acc (.src i)) then .maybeDirty
    else if F.acc.any (fun p => decide (st.curVer p.sig ≠ p.ver) && foreign st F (st.nd + 1) p.sig) then .dirty
    else .clean

/-- The end of the innermost run, a run of an effect whose function returned (steps 7.b to 7.e of sec-updatereaction): the
  effect gets the reads of the run as [[Deps]], and is scheduled if it is not clean. An eager effect is not
  scheduled. -/
def endE (st : St V) : St V :=
  match st.runs with
  | F :: rest => match F.rx with
    | .eff e =>
      let s := if (st.effs e).kind = .eager then .clean else endStatus st F (st.effs e).status
      { st with
        effs := fset st.effs e { st.effs e with deps := F.acc, last := some F.id, status := s }
        sched := if s ≠ .clean ∧ (st.effs e).status = .clean then st.sched ++ [e] else st.sched
        runs := pass F.ws rest }
    | .der _ => st
  | [] => st

/-- The same when the function threw (step 8 of sec-updatereaction). -/
def endErr (st : St V) : St V :=
  match st.runs with
  | F :: rest => match F.rx with
    | .eff e =>
      { st with
        effs := fset st.effs e { st.effs e with deps := F.acc, last := some F.id, lost := true }
        runs := rest }.emit (.fail e)
    | .der _ => st
  | [] => st

/-- Whether effect `x` is below effect `e` in the effect tree, at a distance of at most `n`. -/
def below (st : St V) (e : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | n + 1, x => match (st.effs x).parent with
    | some p => decide (p = e) || below st e n p
    | none => false

/-- DestroyEffectChildren(e), and DestroyEffect(e) if `self` (sec-destroyeffect). No run of a destroyed effect is in
  progress: the function skips one, and never meets it. -/
def kill (self : Bool) (e : Nat) (st : St V) : St V :=
  { st with effs := fun x => if (self && decide (x = e) || below st e st.ne x) && !st.runningRx (.eff x) then
      { st.effs x with dead := true } else st.effs x }

/-- The effect `e` is not waiting to be run any more, if it is destroyed or clean. -/
def drop (e : Nat) (st : St V) : St V :=
  if (st.effs e).dead || decide ((st.effs e).status = .clean) then
    { st with sched := st.sched.filter (fun x => decide (x ≠ e)), coll := st.coll.filter (fun x => decide (x ≠ e)) }
  else st

/-- Whether the sources among the dependencies have the versions recorded. -/
def srcsCurrent (st : St V) (ps : List Dp) : Bool := ps.all (fun p => match p.sig with
  | .src i => decide (st.sver i = p.ver)
  | .der _ => true)

/-- Step 5 of IsDirty (sec-isdirty) for an effect, after the check of its dependencies: it becomes clean. -/
def settle (e : Nat) (st : St V) : St V :=
  if srcsCurrent st (st.effs e).deps then drop e (st.setE e { st.effs e with status := .clean }) else st

/-- The effects of `es` and those below them, in tree order, to a depth of `n`. -/
def treeOrder (st : St V) : Nat → List Nat → List Nat
  | 0, _ => []
  | n + 1, es => es.flatMap (fun e => e :: treeOrder st n (st.effs e).kids)

/-- All live effects in tree order. -/
def St.order (st : St V) : List Nat :=
  (treeOrder st st.ne ((List.range st.ne).filter (fun e => (st.effs e).parent.isNone))).filter (fun e => !(st.effs e).dead)

/-- Step 4 of ProcessBatch: the scheduled user effects become CollectedEffects, in tree order. -/
def takeUsers (st : St V) : St V :=
  { st with coll := st.coll ++ st.order.filter (fun e => st.sched.contains e),
            sched := st.sched.filter (fun e => !st.order.contains e) }

/-- An exception ends a flush: the effects that it was about to run are dropped (sec-flushbatch). -/
def abandon (st : St V) : St V :=
  let l := st.sched ++ st.coll
  { st with effs := fun x => if l.contains x then { st.effs x with lost := true } else st.effs x, sched := [], coll := []
            log := st.log ++ l.map .fail }

/-! ### Checks -/

/-- Whether CheckMutation checks the writes of the reaction `x` (step 4 of sec-checkmutation): a derived, a block effect or an
  eager effect. -/
def checked (st : St V) : Rx → Bool
  | .der _ => true
  | .eff e => decide ((st.effs e).kind = .block ∨ (st.effs e).kind = .eager)

/-- Whether the reaction is an eager effect. -/
def isEager (st : St V) : Rx → Bool
  | .der _ => false
  | .eff e => decide ((st.effs e).kind = .eager)

/-- CheckMutation (sec-checkmutation) of source `i`, inside `untrack` if `u`. -/
def checkMutation (u : Bool) (i : Nat) (st : St V) : Option (Err V) :=
  match st.runs with
  | [] => none
  | F :: _ =>
    if u && !isEager st F.rx then none
    else if checked st F.rx && !F.own.contains (.src i) then some .unsafeMutation
    else none

/-- Whether code may create an effect in this machine: outside every reaction, and in an effect of kind `user` or `pre`. -/
def mayCreate (st : St V) : Bool := match st.runs with
  | [] => true
  | F :: _ => match F.rx with
    | .der _ => false
    | .eff e => decide ((st.effs e).kind = .user ∨ (st.effs e).kind = .pre)

/-! ### The operations -/

/-- The values of the operations: nothing, a value, an effect, or whether a reaction is dirty. -/
inductive Out (V : Type) where
  | unit
  | val (v : V)
  | eff (e : Nat)
  | dirty (b : Bool)

/-- The operations that `go` performs:
  * `exec p`: Call of the function `p`;
  * `get u s`: Get (sec-get), inside `untrack` if `u`;
  * `update d`: UpdateDerived (sec-updatederived); `check ps`: step 4 of IsDirty (sec-isdirty); `evalD d`: ExecuteDerived
    (sec-executederived);
  * `runE fl e`: RunEffect (sec-runeffect); `fl`: a flush performs it, which may run an effect again; otherwise only a new
    effect or an eager effect runs;
  * `mk kind fn`: CreateEffect (sec-createeffect);
  * `eagers es`: the eager effects that a write marked run;
  * `visit fl e`: IsDirty and RunEffect for an effect;
  * `trav es`: the block, render and pre effects of a traversal (sec-traverseeffecttree); `users`: RunUserEffects
    (sec-runusereffects); `flush`: FlushBatch, until nothing is scheduled (sec-flushbatch). -/
inductive Task (V : Type) where
  | exec (p : Prog V)
  | get (u : Bool) (s : Sig)
  | update (d : Nat)
  | check (ps : List Dp)
  | evalD (d : Nat)
  | runE (fl : Bool) (e : Nat)
  | mk (kind : EKind) (fn : Prog V)
  | eagers (es : List Nat)
  | visit (fl : Bool) (e : Nat)
  | trav (es : List Nat)
  | users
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

/-- The completion of the creation of an effect as the program sees it. -/
def asEff : Except (Err V) (Out V) → Except (Err V) Nat
  | .ok (.eff e) => .ok e
  | .ok _ => .ok 0
  | .error x => .error x

/-- One step of a function that has not ended: the rest of the function and the state in which it goes on; `none` for
  `ret` and `throw`. `rec` performs the operations that the step calls. -/
def next (cf : Cfg V) (rec : Task V → St V → Res V) : Prog V → St V → Option (Prog V × St V)
  | .ret _, _ => none
  | .throw _, _ => none
  | .read u s k, st => let r := rec (.get u s) st; some (k (asVal cf r.2), r.1)
  | .write u i v k, st =>
    match checkMutation u i st with
    | some x => some (k (.error x), st)
    | none =>
      if i < st.ns then
        if cf.eqv v (st.sval i) then some (k (.ok v), st)
        else match rec (.eagers (eagerHits i st)) (wr i v st) with
          | (st', .ok _) => some (k (.ok v), st')
          | (st', .error x) => some (k (.error x), st')
      else some (k (.error .missing), st)
  | .mkSrc v k, st => some (k st.ns, newSrc v st)
  | .mkDer fn k, st => some (k st.nd, newDer fn st)
  | .mkEff kind fn k, st => let r := rec (.mk kind fn) st; some (k (asEff r.2), r.1)
  | .say v p, st => some (p, st.emit (.say v))

/-- The completion of a function that has ended. -/
def final : Prog V → Except (Err V) (Out V)
  | .ret v => .ok (.val v)
  | .throw x => .error x
  | _ => .ok .unit

/-- Whether RunEffect may be performed outside a flush: the effect is new, or eager. -/
def fresh (r : ER V) : Bool := !r.begun || decide (r.kind = .eager)

/-- The visit of an effect after the check of its dependencies, whose result is `o`: if none has changed, the effect
  becomes clean. -/
def settleIf (e : Nat) (o : Out V) (st : St V) : St V := match o with
  | .dirty true => st
  | _ => settle e st

/-- One operation; `rec` performs the operations that it calls. -/
def body (cf : Cfg V) (rec : Task V → St V → Res V) : Task V → St V → Res V
  | .exec p, st => match next cf rec p st with
    | some (p', st') => rec (.exec p') st'
    | none => (st, final p)
  | .get u s, st =>
    if st.has s then match s with
      | .src i => (record u (.src i) st, .ok (.val (st.sval i)))
      | .der d => andThen (rec (.update d) st) fun _ st => (record u (.der d) st, readVal cf (st.ders d))
    else (st, .error .missing)
  | .update d, st =>
    if (st.ders d).val.isNone then rec (.evalD d) st
    else andThen (rec (.check (st.ders d).deps) st) fun o st =>
      match o with
      | .dirty true => rec (.evalD d) st
      | _ => (st, .ok .unit)
  | .check [], st => (st, .ok (.dirty false))
  | .check (p :: ps), st =>
    match p.sig with
    | .src i => if st.sver i = p.ver then rec (.check ps) st else (st, .ok (.dirty true))
    | .der k => andThen (rec (.update k) st) fun _ st =>
        if (st.ders k).ver = p.ver then rec (.check ps) st else (st, .ok (.dirty true))
  | .evalD d, st =>
    if st.runningRx (.der d) then (st, .error .selfRef)
    else
      let q := rec (.exec (st.ders d).fn) (beginD d st)
      (endD cf (asVal cf q.2) q.1, .ok .unit)
  | .runE fl e, st =>
    if (st.effs e).dead || !(fl || fresh (st.effs e)) then (st, .ok .unit)
    else
      let q := rec (.exec (st.effs e).fn) (beginE e st)
      match q.2 with
      | .ok _ => (endE q.1, .ok .unit)
      | .error x => (endErr q.1, .error x)
  | .mk kind fn, st =>
    if !mayCreate st then (st, .error .noEffectHere)
    else
      let e := st.ne
      let st := newEff kind fn st
      if kind = .user then (attach e st, .ok (.eff e))
      else
        let r := rec (.runE false e) st
        match r.2 with
        | .ok _ => (attach e r.1, .ok (.eff e))
        | .error x => (kill true e r.1, .error x)
  | .eagers [], st => (st, .ok .unit)
  | .eagers (e :: es), st => andThen (rec (.visit false e) st) fun _ st => rec (.eagers es) st
  | .visit fl e, st =>
    if (st.effs e).dead then (drop e st, .ok .unit)
    else match (st.effs e).status with
      | .clean => (drop e st, .ok .unit)
      | .dirty => rec (.runE fl e) (if fl then kill false e st else st)
      | .maybeDirty => andThen (rec (.check (st.effs e).deps) st) fun o st =>
          if ((settleIf e o st).effs e).status = .clean then (settleIf e o st, .ok .unit)
          else rec (.runE fl e) (if fl then kill false e (settleIf e o st) else settleIf e o st)
  | .trav [], st => (st, .ok .unit)
  | .trav (e :: es), st =>
    andThen (if st.sched.contains e then rec (.visit true e) st else (st, .ok .unit)) fun _ st => rec (.trav es) st
  | .users, st => match st.coll with
    | [] => (st, .ok .unit)
    | e :: _ => andThen (rec (.visit true e) st) fun _ st => rec .users st
  | .flush, st =>
    let st := { st with sched := st.sched.filter (fun e => !(st.effs e).dead) }
    if st.sched.isEmpty && st.coll.isEmpty then (st, .ok .unit)
    else andThen (rec (.trav (st.order.filter (fun e => decide ((st.effs e).kind ≠ .user)))) st) fun _ st =>
      if st.sched.any (fun e => decide ((st.effs e).kind ≠ .user) && !(st.effs e).dead) then rec .flush st
      else andThen (rec .users (takeUsers st)) fun _ st => rec .flush st

/-- An operation with `n` free resources of the host. -/
def go (cf : Cfg V) : Nat → Task V → St V → Res V
  | 0, _, st => (st, .error .overflow)
  | n + 1, t, st => body cf (go cf n) t st

/-- What happens to the machine: code runs outside every reaction (the instance script and the template of a component, an
  event handler), or a flush. -/
inductive Op (V : Type) where
  | handler (p : Prog V)
  | flush

/-- The completion of an operation, for the log. -/
def outOf (r : Except (Err V) (Out V)) : Option (Err V) := match r with | .ok _ => none | .error x => some x

/-- One operation, with `n` free resources of the host. -/
def step (cf : Cfg V) (n : Nat) (o : Op V) (st : St V) : St V :=
  match o with
  | .handler p => let r := go cf n (.exec p) st; r.1.emit (.out (outOf r.2))
  | .flush => match go cf n .flush st with
    | (st', .ok _) => st'.emit (.out none)
    | (st', .error x) => (abandon st').emit (.out (some x))

/-- Performs the operations in order. -/
def steps (cf : Cfg V) (n : Nat) (ops : List (Op V)) (st : St V) : St V := ops.foldl (fun st o => step cf n o st) st

/-- The initial state: nothing exists. The record at the index of an effect that was not created is destroyed. -/
def init (cf : Cfg V) : St V :=
  { sval := fun _ => cf.undef, sver := fun _ => 0, ns := 0, wv := 0,
    ders := fun _ => { fn := .ret cf.undef, owner := none }, nd := 0,
    effs := fun _ => { kind := .user, fn := .ret cf.undef, dead := true }, ne := 0,
    runs := [], nr := 0, sched := [], coll := [], log := [] }

/-! ### Templates -/

/-- `p`, and then `f` with its value; an exception of `p` is the exception of the whole. -/
def Prog.bind : Prog V → (V → Prog V) → Prog V
  | .ret v, f => f v
  | .throw x, _ => .throw x
  | .read u s k, f => .read u s (fun r => (k r).bind f)
  | .write u i v k, f => .write u i v (fun r => (k r).bind f)
  | .mkSrc v k, f => .mkSrc v (fun i => (k i).bind f)
  | .mkDer fn k, f => .mkDer fn (fun d => (k d).bind f)
  | .mkEff kind fn k, f => .mkEff kind fn (fun r => (k r).bind f)
  | .say v p, f => .say v (p.bind f)

/-- The conditions of an `{#if}` block and of its `{:else if}` branches, evaluated in order until one is truthy
  (sec-if-block). -/
def conds (cf : Cfg V) : List (Prog V) → Prog V
  | [] => .ret cf.undef
  | c :: cs => c.bind (fun v => if cf.truthy v then .ret v else conds cf cs)

/-- The expression of a template and where it is (reactivity.set.unsafe-mutation.block, reactivity.set.effects-may-write):
  the conditions of an `{#if}` block, the collection of `{#each}`, the expression of `{#await}` and of `{#key}`, the
  expression that yields the snippet of `{@render}`, the `this` expression of `<svelte:element>`, the expression that names a
  dynamic component, and an expression tag. -/
inductive Site (V : Type) where
  | ifs (cs : List (Prog V))
  | each (e : Prog V)
  | await (e : Prog V)
  | key (e : Prog V)
  | render (e : Prog V)
  | element (e : Prog V)
  | component (e : Prog V)
  | tag (e : Prog V)

/-- What the construct evaluates. -/
def Site.fn (cf : Cfg V) : Site V → Prog V
  | .ifs cs => conds cf cs
  | .each e | .await e | .key e | .render e | .element e | .component e | .tag e => e

/-- The kind of the effect that the construct creates (sec-reactivity-effect-kinds): a block effect if it chooses which
  branches exist, a render effect for an expression tag, which updates a text node. -/
def Site.kind : Site V → EKind
  | .tag _ => .render
  | _ => .block

/-- The read of a derived whose exception is not caught. -/
def readDer (d : Nat) : Prog V := .read false (.der d) (fun r => match r with | .ok v => .ret v | .error x => .throw x)

/-- The creation of the construct while the template runs. `memo`: the template evaluates the expression in a derived, which
  the effect reads; it does so for an expression tag if the expression contains a call (sec-state-unsafe-mutation), and may
  do so for a block. An exception of the first run is not caught. -/
def Site.mount (cf : Cfg V) (memo : Bool) (s : Site V) : Prog V :=
  let eff := fun p => Prog.mkEff s.kind p (fun r => match r with | .ok _ => .ret cf.undef | .error x => .throw x)
  if memo then .mkDer (s.fn cf) (fun d => eff (readDer d)) else eff (s.fn cf)

end SvelteReactivity.Pkg07Reactivity09
