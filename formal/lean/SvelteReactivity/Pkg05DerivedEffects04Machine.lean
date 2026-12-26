/-
  Annex D.1, package 05-derived-effects-04 (sec-effects-in-deriveds, sec-validateeffectcreation,
  sec-derived-unsafe-mutation, sec-effect-root): a machine in which every function may create sources,
  deriveds and effects: the functions of deriveds, the functions of effects and teardown functions.

  The machine of `Pkg05DerivedEffects03Machine.lean` has deriveds with owners, but its functions create no
  effects; those of `MachineEffects.lean` and of the packages 05-06 and 07-03 create effects, but their deriveds
  do not. This machine keeps the records of dependencies of package 03 (`Dp`, `Acc`, `note`, `stamp`) and adds
  * [[OwnedEffects]] and [[Connected]] of deriveds, with [[Reactions]] (sec-reactivity-connection);
  * CreateEffect with ValidateEffectCreation, whose errors a program can catch;
  * SuspendOwnedEffects and ResumeOwnedEffects, called by RemoveReaction and Reconnect;
  * CheckMutation with `untrack` and the owned sources of a run.

  A state changes only through the primitive changes of the first half of this file; `go` composes them. The
  theorems about histories follow from an invariant of the primitive changes
  (`Pkg05DerivedEffects04Micro.lean`).

  JavaScript functions are programs (`Prog`). They may be cyclic and may call each other without end, so `go` is
  defined by recursion on the free resources of the host: with none left it throws `overflow` (the `RangeError`
  of a host). The theorems hold for every amount.

  Clause references: sec-get, sec-adddependency, sec-reconnect, sec-checkmutation, sec-internalset, sec-isdirty,
  sec-updatederived, sec-executederived, sec-setderivedvalue, sec-suspendownedeffects, sec-resumeownedeffects,
  sec-createeffect, sec-runeffect, sec-updatereaction, sec-commitdependencies, sec-removereaction,
  sec-runteardown, sec-destroyeffect, sec-destroyeffectchildren, sec-handleerror, sec-validateeffectcreation,
  sec-createusereffect, sec-createpreeffect, sec-createeffectroot, sec-flushbatch, sec-traverseeffecttree,
  sec-runusereffects.
-/
import SvelteReactivity.Pkg05DerivedEffects03Machine

namespace SvelteReactivity.Pkg05DerivedEffects04

open SvelteReactivity
open SvelteReactivity.Pkg05DerivedEffects03 (Dp Acc note stamp)

/-- An exception: the runtime errors `effect_orphan`, `effect_in_unowned_derived`, `effect_in_teardown`,
  `state_unsafe_mutation` and `derived_references_self`, a read of a derived that does not exist (which JavaScript
  has no way to express), the `RangeError` of the host, or a value that a program throws. -/
inductive Err (V : Type) where
  | orphan
  | unowned
  | inTeardown
  | unsafeMutation
  | selfRef
  | missing
  | overflow
  | user (v : V)
  deriving DecidableEq, Repr

/-- The kinds of effects that a program creates: `$effect`, `$effect.pre` and `$effect.root`. -/
inductive EKind where
  | user
  | pre
  | root
  deriving DecidableEq, Repr

/-- A JavaScript function over values `V`:
  * `ret v`: it returns the value `v`, which is not callable; `retTd p`: it returns the function `p`, which is
    the teardown function if the program is the function of an effect; `throw x`;
  * `read u s k`: Get(s), inside `untrack` if `u`; `k` receives the completion, so the function may catch an
    exception (as in the other operations);
  * `write u i v k`: an assignment to the state variable of source `i`, inside `untrack` if `u`; `assign u d v k`: an
    assignment to the variable of derived `d` (sec-assignderived);
  * `mkSrc v k`: `let x = $state(v)`; `mkDer fn k`: `const d = $derived.by(fn)`;
  * `mkEff kind fn k`: `$effect(fn)`, `$effect.pre(fn)` or `$effect.root(fn)`;
  * `stop e k`: a call of the function that `$effect.root` returned for effect `e`;
  * `say v next`: `console.log(v)`. -/
inductive Prog (V : Type) where
  | ret (v : V)
  | retTd (p : Prog V)
  | throw (x : Err V)
  | read (u : Bool) (s : Sig) (k : Except (Err V) V → Prog V)
  | write (u : Bool) (i : Nat) (v : V) (k : Except (Err V) V → Prog V)
  | assign (u : Bool) (d : Nat) (v : V) (k : Except (Err V) V → Prog V)
  | mkSrc (v : V) (k : Nat → Prog V)
  | mkDer (fn : Prog V) (k : Nat → Prog V)
  | mkEff (kind : EKind) (fn : Prog V) (k : Except (Err V) Nat → Prog V)
  | stop (e : Nat) (k : Except (Err V) V → Prog V)
  | say (v : V) (next : Prog V)

/-- A reaction (sec-reactivity-reactions). -/
inductive Rx where
  | eff (e : Nat)
  | der (d : Nat)
  deriving DecidableEq, Repr

/-- The record of a derived (sec-reactivity-derived-records): [[Fn]], [[Owner]], [[Value]] with [[IsError]]
  (`none`: [[HasRun]] is false), [[Version]], [[Deps]], [[OwnedEffects]], [[Connected]] and [[Reactions]]. -/
structure DR (V : Type) where
  fn : Prog V
  owner : Option Nat
  val : Option (Except (Err V) V) := none
  ver : Nat := 0
  deps : List Dp := []
  owned : List Nat := []
  conn : Bool := false
  reacts : List Rx := []

/-- The record of an effect (sec-reactivity-effect-records): [[Kind]], [[Fn]], [[Parent]], [[Children]], [[Deps]],
  [[Teardown]], [[Destroyed]]; `pending`: it has not started its first run; `susp`: it is suspended
  (sec-suspendownedeffects). `maker` is instrumentation: the derived whose evaluation created it. -/
structure ER (V : Type) where
  kind : EKind
  fn : Prog V
  parent : Option Nat := none
  maker : Option Nat := none
  kids : List Nat := []
  deps : List Dp := []
  td : Option (Prog V) := none
  dead : Bool := false
  pending : Bool := false
  susp : Bool := false

/-- A run record (sec-updatereaction): its number, [[Reaction]], [[Reads]] with [[ReadVersions]], and the owned
  signals (sec-reactivity-owned-sources). `done` is instrumentation: CommitDependencies has stored the reads of the
  run in the effect. -/
structure Run where
  id : Nat
  rx : Rx
  acc : Acc := []
  own : List Sig := []
  done : Bool := false

/-- What happened, in order: `eval d r`, `evald d`: the function of derived `d` is called, as run `r`, and the
  evaluation is complete; `made e k m p`: an effect of kind `k` is created while derived `m` is the active
  reaction (`none`: another reaction or none), with parent `p`; `start e r`: the function of effect `e` is called,
  as run `r`; `ended e r t`: the run returns normally, a teardown function if `t`; `td e`: the teardown function
  of `e` is called; `dead e`: `e` is destroyed; `stop e`: the program calls the function that `$effect.root`
  returned for `e`; `failed e`: the call that created `e` throws; `destroying e`: DestroyEffect is performed on `e`;
  `rerun e`: RunEffect is performed on `e`; `renew d`: ExecuteDerived is performed on `d` (both before anything is
  destroyed); `connect d`, `disc d`: `d` is being connected,
  is disconnected; `track r s`, `own r s`: run `r` records a read of `s`, creates `s`; `wrote i v`: source `i`
  takes the value `v`; `inert d`: the warning `derived_inert`; `say v`; `out r`: the end of an operation, with the exception `r` if it throws. -/
inductive Ev (V : Type) where
  | eval (d r : Nat)
  | evald (d : Nat)
  | made (e : Nat) (k : EKind) (m : Option Nat) (p : Option Nat)
  | start (e r : Nat)
  | ended (e r : Nat) (t : Bool)
  | td (e : Nat)
  | dead (e : Nat)
  | stop (e : Nat)
  | failed (e : Nat)
  | destroying (e : Nat)
  | rerun (e : Nat)
  | renew (d : Nat)
  | connect (d : Nat)
  | disc (d : Nat)
  | track (r : Nat) (s : Sig)
  | own (r : Nat) (s : Sig)
  | wrote (i : Nat) (v : V)
  | inert (d : Nat)
  | say (v : V)
  | out (r : Option (Err V))
  deriving DecidableEq

/-- The state: the sources ([[Value]], [[Version]]; `ns` is the next one), WriteVersion, the deriveds `0 .. nd - 1`,
  the effects `0 .. ne - 1`, the runs in progress (innermost first; `nr` is the number of the next), CollectedEffects
  (`coll`), the effects that the traversal in progress has reached (`seen`), the deriveds for which Reconnect is in
  progress (`recs`, instrumentation), and the log. -/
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
  coll : Option (List Nat)
  seen : List Nat
  recs : List Nat
  log : List (Ev V)

/-- The parameters: `undefined`, and IsStrictlyEqual, an oracle. -/
structure Cfg (V : Type) where
  undef : V
  eqv : V → V → Bool

/-- The agent state that a function sees (sec-reactivity-agent-state): ActiveEffect, ActiveReaction and
  InTeardown. Untracking is a flag of each read and write of a program. -/
structure Ctx where
  ae : Option Nat
  ar : Option Rx
  td : Bool

/-- Event handlers, timers, the top level of a module: no current effect and no active reaction. -/
def Ctx.top : Ctx := ⟨none, none, false⟩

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

/-- Steps 4 and 5 of InternalSet (sec-internalset): the source takes the value, with a new version. -/
def setSrc (i : Nat) (v : V) (st : St V) : St V :=
  { st with sval := fset st.sval i v, sver := fset st.sver i (st.wv + 1), wv := st.wv + 1 }.emit (.wrote i v)

/-- Changes the innermost run record. -/
def onTop (f : Run → Run) : List Run → List Run
  | [] => []
  | F :: rest => f F :: rest

/-- The number of the innermost run. -/
def topId (st : St V) : Nat := match st.runs with
  | [] => st.nr
  | F :: _ => F.id

/-- Step 3 of CreateSource and of CreateDerived: the running reaction owns the signal, if there is an active
  reaction (`tr`). -/
def ownS (tr : Bool) (s : Sig) (st : St V) : St V :=
  match tr, st.runs with
  | true, F :: rest => { st with runs := { F with own := s :: F.own } :: rest }.emit (.own F.id s)
  | _, _ => st

/-- CreateSource (sec-createsource). -/
def newSrc (tr : Bool) (v : V) (st : St V) : St V :=
  ownS tr (.src st.ns) { st with sval := fset st.sval st.ns v, ns := st.ns + 1 }

/-- CreateDerived (sec-createderived): the owner is the current effect; the function is not called. -/
def newDer (tr : Bool) (fn : Prog V) (ae : Option Nat) (st : St V) : St V :=
  ownS tr (.der st.nd) { st with ders := fset st.ders st.nd { fn := fn, owner := ae }, nd := st.nd + 1 }

/-- The derived that is the active reaction, if any. -/
def makerOf (c : Ctx) (st : St V) : Option Nat :=
  match c.ar with
  | some (.der d) => if d < st.nd then some d else none
  | _ => none

/-- Steps 1 to 4 of CreateEffect (sec-createeffect): the record; an effect other than a root is added to
  [[OwnedEffects]] of the derived that is the active reaction; a user effect is collected if a traversal is in
  progress. -/
def newEff (kind : EKind) (fn : Prog V) (c : Ctx) (st : St V) : St V :=
  let m := makerOf c st
  { st with
    effs := fset st.effs st.ne { kind := kind, fn := fn, parent := c.ae, maker := m, pending := true }
    ne := st.ne + 1
    ders := match m with
      | some d => if kind = EKind.root then st.ders
          else fset st.ders d { st.ders d with owned := (st.ders d).owned ++ [st.ne] }
      | none => st.ders
    coll := if kind = EKind.user then st.coll.map (· ++ [st.ne]) else st.coll }.emit (.made st.ne kind m c.ae)

/-- Step 6.a of CreateEffect: the effect is appended to the children of its parent. -/
def attach (p : Option Nat) (e : Nat) (st : St V) : St V :=
  match p with
  | some p => st.setE p { st.effs p with kids := (st.effs p).kids ++ [e] }
  | none => st

/-- AddDependency (sec-adddependency) in the innermost run. -/
def track (s : Sig) (st : St V) : St V :=
  match st.runs with
  | [] => st
  | F :: rest => { st with runs := { F with acc := note F.acc s } :: rest }.emit (.track F.id s)

/-- Step 4 of Get (sec-get). -/
def stampS (s : Sig) (v : Nat) (st : St V) : St V :=
  { st with runs := onTop (fun F => { F with acc := stamp F.acc s (some v) }) st.runs }

/-- The start of a run of derived `d` (steps 2 and 3 of sec-updatereaction). -/
def beginD (d : Nat) (st : St V) : St V :=
  { st with runs := { id := st.nr, rx := .der d } :: st.runs, nr := st.nr + 1 }.emit (.eval d st.nr)

/-- The start of a run of effect `e` (step 5 of sec-runeffect, steps 2 and 3 of sec-updatereaction); a suspended
  effect is not suspended any more (step 1.a of sec-resumeownedeffects). -/
def beginE (e : Nat) (st : St V) : St V :=
  ({ st with runs := { id := st.nr, rx := .eff e } :: st.runs, nr := st.nr + 1 }.setE e
    { st.effs e with pending := false, susp := false }).emit (.start e st.nr)

/-- Step 3 of CommitDependencies (sec-commitdependencies). -/
def resolve (st : St V) (acc : Acc) : List Dp := acc.map (fun p => ⟨p.1, p.2.getD (st.curVer p.1)⟩)

/-- The function of effect `e` has returned or thrown: the reads of its run `F` become [[Deps]], unless it was
  destroyed (steps 1 to 3 of sec-commitdependencies). -/
def commitE (e : Nat) (F : Run) (st : St V) : St V :=
  if (st.effs e).dead then st
  else { st with runs := onTop (fun F => { F with done := true }) st.runs }.setE e
    { st.effs e with deps := resolve st F.acc }

/-- The same for derived `d`, which records the version that each dependency has when the run ends
  (step 3 of sec-commitdependencies). -/
def commitD (d : Nat) (F : Run) (st : St V) : St V :=
  st.setD d { st.ders d with deps := F.acc.map (fun p => ⟨p.1, st.curVer p.1⟩) }

/-- The innermost run ends (step 9 of sec-updatereaction). -/
def popRun (st : St V) : St V := { st with runs := st.runs.tail }

/-- Step 2 of SetDerivedValue (sec-setderivedvalue): whether the new result keeps the value. -/
def sameVal (c : Cfg V) : Option (Except (Err V) V) → Except (Err V) V → Bool
  | some (.ok w), .ok v => c.eqv v w
  | _, _ => false

/-- SetDerivedValue (sec-setderivedvalue). -/
def setVal (c : Cfg V) (d : Nat) (r : Except (Err V) V) (st : St V) : St V :=
  if sameVal c (st.ders d).val r then st
  else { st with wv := st.wv + 1 }.setD d { st.ders d with val := some r, ver := st.wv + 1 }

/-- Appends reaction `rx` to [[Reactions]] of a derived, if it is not in it. The machine keeps no [[Reactions]] of
  sources: nothing reads them (see `flush`). -/
def addReact (rx : Rx) (s : Sig) (st : St V) : St V :=
  match s with
  | .src _ => st
  | .der k => if (st.ders k).reacts.contains rx then st
      else st.setD k { st.ders k with reacts := (st.ders k).reacts ++ [rx] }

/-- Step 1 of RemoveReaction (sec-removereaction). -/
def delReact (rx : Rx) (k : Nat) (st : St V) : St V :=
  st.setD k { st.ders k with reacts := (st.ders k).reacts.filter (fun r => decide (r ≠ rx)) }

/-- Step 2.a of RemoveReaction. -/
def disconnect (k : Nat) (st : St V) : St V := (st.setD k { st.ders k with conn := false }).emit (.disc k)

/-- [[Connected]] is set to true (step 3.c of sec-get, step 2 of sec-reconnect). -/
def connect (d : Nat) (st : St V) : St V := (st.setD d { st.ders d with conn := true }).emit (.connect d)

/-- The start and the end of Reconnect (sec-reconnect). -/
def beginRec (d : Nat) (st : St V) : St V := { st with recs := d :: st.recs }.emit (.connect d)
def endRec (st : St V) : St V := { st with recs := st.recs.tail }

/-- Step 3 of RunTeardown (sec-runteardown), when the effect runs again. -/
def takeTd (e : Nat) (st : St V) : St V := (st.setE e { st.effs e with td := none }).emit (.td e)

/-- The same when it is destroyed: it has no dependencies any more (step 3 of sec-destroyeffect). -/
def takeTdDead (e : Nat) (st : St V) : St V := (st.setE e { st.effs e with td := none, deps := [] }).emit (.td e)

/-- Step 8.c of RunEffect (sec-runeffect): the innermost run, number `r`, ends; it returned the teardown function
  `p`. -/
def setTd (e r : Nat) (p : Prog V) (st : St V) : St V :=
  ((popRun st).setE e { st.effs e with td := some p }).emit (.ended e r true)

/-- Step 8.b of RunEffect: the innermost run, number `r`, ends; it returned a teardown function, and the effect was
  destroyed during the run, so that the teardown function is called at once. -/
def endDead (e r : Nat) (st : St V) : St V := ((popRun st).emit (.ended e r true)).emit (.td e)

/-- Steps 1.b to 1.f of SuspendOwnedEffects (sec-suspendownedeffects) for an effect with a teardown function,
  without the calls: it is suspended, without teardown function, dependencies and children. -/
def suspE (e : Nat) (st : St V) : St V :=
  (st.setE e { st.effs e with td := none, deps := [], kids := [], pending := false, susp := true }).emit (.td e)

/-- Step 1 of DestroyEffectChildren (sec-destroyeffectchildren). -/
def clearKids (e : Nat) (st : St V) : St V := st.setE e { st.effs e with kids := [] }

/-- Step 2.b of DestroyEffectChildren: a root effect becomes independent. -/
def detach (e : Nat) (st : St V) : St V := st.setE e { st.effs e with parent := none }

/-- Step 3 of DestroyEffect (sec-destroyeffect), without RemoveReaction. -/
def clearDeps (e : Nat) (st : St V) : St V := st.setE e { st.effs e with deps := [] }

/-- Step 6 of DestroyEffect. The parent keeps the effect in its [[Children]]: nothing visits a destroyed one. -/
def markDead (e : Nat) (st : St V) : St V :=
  if (st.effs e).dead then st
  else (st.setE e { st.effs e with dead := true, td := none, deps := [] }).emit (.dead e)

/-- The effect leaves [[OwnedEffects]] of `d` (step 5 of sec-executederived). -/
def popOwned (d e : Nat) (st : St V) : St V :=
  st.setD d { st.ders d with owned := (st.ders d).owned.filter (fun x => decide (x ≠ e)) }

/-- The start of a round: CollectedEffects is an empty List (step 4 of sec-processbatch). -/
def beginRound (st : St V) : St V := { st with coll := some [], seen := [] }

/-- The end of the traversal, or of a flush: CollectedEffects is null. -/
def endTrav (st : St V) : St V := { st with coll := none }

/-- The traversal reaches effect `e`; a user effect is collected (step 2.d of sec-traverseeffecttree). -/
def reach (e : Nat) (st : St V) : St V :=
  { st with seen := e :: st.seen,
            coll := if (st.effs e).kind = .user then
                match st.coll with
                | some l => some (if l.contains e then l else l ++ [e])
                | none => none
              else st.coll }

/-! ### Checks -/

/-- ValidateEffectCreation (sec-validateeffectcreation). CreateEffectRoot does not perform it
  (sec-createeffectroot). -/
def validate (c : Ctx) : EKind → Option (Err V)
  | .root => none
  | _ => match c.ae, c.ar with
    | none, none => some .orphan
    | none, some _ => some .unowned
    | some _, _ => if c.td then some .inTeardown else none

/-- CheckMutation (sec-checkmutation) for signal `s` (a source or a derived), inside `untrack` if `u`: only a derived
  is a reaction that may not write, except its owned signals. -/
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
  | some e => decide (e < st.ne) && (st.effs e).dead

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

/-! ### The operations -/

/-- The values of the operations: nothing, a value, a function, an effect, or whether a reaction is dirty. -/
inductive Out (V : Type) where
  | unit
  | val (v : V)
  | fn (p : Prog V)
  | eff (e : Nat)
  | dirty (b : Bool)

/-- Why RunEffect is performed: the effect was created, or a flush found it before its first run (`first`); its
  derived is connected again (`resume`); or a flush found it dirty (`dirty`). -/
inductive Why where
  | first
  | resume
  | dirty
  deriving DecidableEq, Repr

/-- Whether an effect may still run for the reason `w` once its children are destroyed and its teardown function has
  been called, which run code: it was not destroyed, and it was not suspended in between. -/
def ready (w : Why) (r : ER V) : Bool :=
  !r.dead && match w with
    | .first => r.pending
    | .resume => r.susp
    | .dirty => !r.deps.isEmpty && !r.pending

/-- The operations that `go` performs, with their agent state:
  * `exec c p`: Call of the function `p`;
  * `get c u s`: Get (sec-get), inside `untrack` if `u`;
  * `update c d`: UpdateDerived (sec-updatederived); `check c ps`: step 4 of IsDirty (sec-isdirty) for the
    dependencies `ps`; `evalD c d`: ExecuteDerived (sec-executederived);
  * `destroyOwned c d`: step 5 of ExecuteDerived, until [[OwnedEffects]] is empty;
  * `runE c e w`: RunEffect (sec-runeffect);
  * `mk c kind fn`: CreateUserEffect, CreatePreEffect or CreateEffectRoot;
  * `destroy c e`: DestroyEffect (sec-destroyeffect); `destroyL c es`: step 2 of DestroyEffectChildren;
  * `tear c e w`: RunTeardown (sec-runteardown), because the effect runs again (`w`) or is destroyed;
  * `drop c rx ss`: RemoveReaction (sec-removereaction) of `rx` from each signal of `ss`;
  * `suspend c es`, `resume c es`: SuspendOwnedEffects and ResumeOwnedEffects for the effects `es`;
  * `reconn c d`: Reconnect (sec-reconnect); `relink c d ps`: its step 3;
  * `trav es`: TraverseEffectTree (sec-traverseeffecttree) from the effects `es` on; `users es`: RunUserEffects;
  * `round`: a batch (sec-processbatch); `flush`: FlushBatch (sec-flushbatch). -/
inductive Task (V : Type) where
  | exec (c : Ctx) (p : Prog V)
  | get (c : Ctx) (u : Bool) (s : Sig)
  | update (c : Ctx) (d : Nat)
  | check (c : Ctx) (ps : List Dp)
  | evalD (c : Ctx) (d : Nat)
  | destroyOwned (c : Ctx) (d : Nat)
  | runE (c : Ctx) (e : Nat) (w : Why)
  | mk (c : Ctx) (kind : EKind) (fn : Prog V)
  | destroy (c : Ctx) (e : Nat)
  | destroyL (c : Ctx) (es : List Nat)
  | tear (c : Ctx) (e : Nat) (w : Bool)
  | drop (c : Ctx) (rx : Rx) (ss : List Sig)
  | suspend (c : Ctx) (es : List Nat)
  | resume (c : Ctx) (es : List Nat)
  | reconn (c : Ctx) (d : Nat)
  | relink (c : Ctx) (d : Nat) (ps : List Dp)
  | trav (es : List Nat)
  | users (es : List Nat)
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
def ctxD (c : Ctx) (owner : Option Nat) (d : Nat) : Ctx := ⟨owner, some (.der d), c.td⟩

/-- The agent state in the function of effect `e` (step 2 of sec-runeffect, step 3 of sec-updatereaction):
  whatever the caller is, the active reaction is the effect, or none for a root effect. -/
def ctxE (c : Ctx) (e : Nat) (kind : EKind) : Ctx := ⟨some e, if kind = .root then none else some (.eff e), c.td⟩

/-- The agent state in a teardown function that RunTeardown calls (step 4 of sec-runteardown). -/
def ctxT (c : Ctx) : Ctx := ⟨c.ae, none, true⟩

/-- The agent state in a teardown function that SuspendOwnedEffects calls: InTeardown is not set. -/
def ctxS (c : Ctx) : Ctx := ⟨c.ae, none, c.td⟩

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

/-- The result of the function of a derived (steps 7 and 8 of sec-updatereaction, sec-handleerror; there are no
  error boundaries): the value to store, and the exception to propagate. -/
def derRes (cf : Cfg V) (owner : Option Nat) (st : St V) (r : Except (Err V) (Out V)) :
    Except (Err V) V × Option (Err V) :=
  match asVal cf r with
  | .ok v => (.ok v, none)
  | .error x => match owner with
    | none => (.error x, none)
    | some o => if (st.effs o).dead then (.ok cf.undef, none) else (.error x, some x)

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

/-- One operation; `rec` performs the operations that it calls. -/
def body (cf : Cfg V) (rec : Task V → St V → Res V) : Task V → St V → Res V
  | .exec _ (.ret v), st => (st, .ok (.val v))
  | .exec _ (.retTd p), st => (st, .ok (.fn p))
  | .exec _ (.throw x), st => (st, .error x)
  | .exec c (.read u s k), st =>
    let r := rec (.get c u s) st
    rec (.exec c (k (asVal cf r.2))) r.1
  | .exec c (.write u i v k), st =>
    match checkMutation c u (.src i) st with
    | some x => rec (.exec c (k (.error x))) st
    | none => rec (.exec c (k (.ok v))) (if cf.eqv v (st.sval i) then st else setSrc i v st)
  | .exec c (.assign u d v k), st =>
    match checkMutation c u (.der d) st with
    | some x => rec (.exec c (k (.error x))) st
    | none =>
      if d < st.nd then
        let r := rec (.update c d) st
        match r.2 with
        | .ok _ => rec (.exec c (k (.ok v))) (setVal cf d (.ok v) r.1)
        | .error x => rec (.exec c (k (.error x))) r.1
      else rec (.exec c (k (.error .missing))) st
  | .exec c (.mkSrc v k), st => rec (.exec c (k st.ns)) (newSrc c.ar.isSome v st)
  | .exec c (.mkDer fn k), st => rec (.exec c (k st.nd)) (newDer c.ar.isSome fn c.ae st)
  | .exec c (.mkEff kind fn k), st =>
    let r := rec (.mk c kind fn) st
    rec (.exec c (k (match r.2 with | .ok (.eff e) => .ok e | .ok _ => .ok 0 | .error x => .error x))) r.1
  | .exec c (.stop e k), st =>
    if (st.effs e).kind = .root then
      let r := rec (.destroy c e) (st.emit (.stop e))
      rec (.exec c (k (match r.2 with | .ok _ => .ok cf.undef | .error x => .error x))) r.1
    else rec (.exec c (k (.ok cf.undef))) st
  | .exec c (.say v next), st => rec (.exec c next) (st.emit (.say v))
  | .get c u s, st =>
    let tr := tracks c u s st
    let st := if tr then track s st else st
    match s with
    | .src i => (if tr then stampS s (st.sver i) st else st, .ok (.val (st.sval i)))
    | .der d =>
      if d < st.nd then
        let should := !(st.ders d).conn && !u && st.connected c.ar
        let hadRun := (st.ders d).val.isSome
        andThen (rec (.update c d) (if should then connect d st else st)) fun _ st =>
        andThen (if should && hadRun then rec (.reconn c d) st else (st, .ok .unit)) fun _ st =>
          (if tr then stampS s (st.ders d).ver st else st, readVal cf (st.ders d))
      else (st, .error .missing)
  | .update c d, st =>
    if d < st.nd then
      if (st.ders d).val.isNone then rec (.evalD c d) st
      else andThen (rec (.check c (st.ders d).deps) st) fun o st =>
        match o with
        | .dirty true => rec (.evalD c d) st
        | _ => (st, .ok .unit)
    else (st, .error .missing)
  | .check _ [], st => (st, .ok (.dirty false))
  | .check c (p :: ps), st =>
    match p.sig with
    | .src i => if st.sver i = p.ver then rec (.check c ps) st else (st, .ok (.dirty true))
    | .der k => andThen (rec (.update c k) st) fun _ st =>
        if (st.ders k).ver = p.ver then rec (.check c ps) st else (st, .ok (.dirty true))
  | .evalD c d, st =>
    let r := st.ders d
    if !c.td && r.val.isSome && st.isDead r.owner then (st.emit (.inert d), .ok .unit)
    else if st.evaluating d then (st, .error .selfRef)
    else
      andThen (rec (.destroyOwned ⟨r.owner, c.ar, c.td⟩ d) (st.emit (.renew d))) fun _ st =>
        let q := rec (.exec (ctxD c r.owner d) r.fn) (beginD d st)
        match q.1.runs with
        | [] => (q.1, .error .missing)
        | F :: _ =>
          let v := derRes cf r.owner q.1 q.2
          let old := (q.1.ders d).deps
          let st := commitD d F q.1
          let r :=
            if (st.ders d).conn then
              rec (.drop c (.der d) (leaves old F.acc)) (addReacts (.der d) (F.acc.map (·.1)) st)
            else (st, .ok .unit)
          andThen (popRun r.1, r.2) fun _ st =>
          ((setVal cf d v.1 st).emit (.evald d), match v.2 with | some x => .error x | none => .ok .unit)
  | .destroyOwned c d, st =>
    match (st.ders d).owned with
    | [] => (st, .ok .unit)
    | e :: _ => andThen (rec (.destroy c e) st) fun _ st => rec (.destroyOwned c d) (popOwned d e st)
  | .runE c e w, st =>
    if (st.effs e).dead then (st, .ok .unit)
    else
      let r := st.effs e
      let c1 : Ctx := ⟨some e, c.ar, c.td⟩
      andThen (rec (.destroyL c1 r.kids) (clearKids e (st.emit (.rerun e)))) fun _ st =>
      -- in the other cases there is no teardown function (`InvE.pend`, `InvE.susp`)
      andThen (if w = .dirty then rec (.tear c1 e true) st else (st, .ok .unit)) fun _ st =>
      if !ready w (st.effs e) then (st, .ok .unit)
      else
        let id := st.nr
        let q := rec (.exec (ctxE c e r.kind) r.fn) (beginE e st)
        match q.1.runs with
        | [] => (q.1, .error .missing)
        | F :: _ =>
          let old := (q.1.effs e).deps
          let dead := (q.1.effs e).dead
          let st := commitE e F q.1
          let r1 :=
            if dead then (st, .ok .unit)
            else rec (.drop c1 (.eff e) (leaves old F.acc)) (addReacts (.eff e) (F.acc.map (·.1)) st)
          match r1.2, q.2 with
          | .error x, _ => (popRun r1.1, .error x)
          | .ok _, .error x =>
            (popRun r1.1, if (r1.1.effs e).dead && (r.kind = .user || w ≠ .first) then .ok .unit else .error x)
          | .ok _, .ok (.fn p) =>
            if (r1.1.effs e).dead then rec (.exec (ctxT c) p) (endDead e id r1.1)
            else (setTd e id p r1.1, .ok .unit)
          | .ok _, .ok _ => ((popRun r1.1).emit (.ended e id false), .ok .unit)
  | .mk c kind fn, st =>
    match validate c kind with
    | some x => (st, .error x)
    | none =>
      let e := st.ne
      let st := newEff kind fn c st
      if kind = .user then (attach c.ae e st, .ok (.eff e))
      else
        let r := rec (.runE c e .first) st
        match r.2 with
        | .ok _ => (attach c.ae e r.1, .ok (.eff e))
        | .error x => andThen (rec (.destroy c e) (r.1.emit (.failed e))) fun _ st => (st, .error x)
  | .destroy c e, st =>
    if (st.effs e).dead then (st, .ok .unit)
    else
      let ds := (st.effs e).deps
      andThen (rec (.destroyL c (st.effs e).kids) (clearKids e (st.emit (.destroying e)))) fun _ st =>
      andThen (rec (.drop c (.eff e) (ds.map (·.sig))) (clearDeps e st)) fun _ st =>
      andThen (rec (.tear c e false) st) fun _ st => (markDead e st, .ok .unit)
  | .destroyL _ [], st => (st, .ok .unit)
  | .destroyL c (e :: es), st =>
    if (st.effs e).kind = .root then rec (.destroyL c es) (detach e st)
    else andThen (rec (.destroy c e) st) fun _ st => rec (.destroyL c es) st
  | .tear c e w, st =>
    match (st.effs e).td with
    | none => (st, .ok .unit)
    | some p => rec (.exec (ctxT c) p) (if w then takeTd e st else takeTdDead e st)
  | .drop _ _ [], st => (st, .ok .unit)
  | .drop c rx (s :: ss), st =>
    match s with
    | .src _ => rec (.drop c rx ss) st
    | .der k =>
      let st := delReact rx k st
      if (st.ders k).reacts.isEmpty && !st.reading (.der k) then
        andThen (rec (.suspend c (st.ders k).owned) (disconnect k st)) fun _ st =>
        andThen (rec (.drop c (.der k) ((st.ders k).deps.map (·.sig))) st) fun _ st =>
        rec (.drop c rx ss) st
      else rec (.drop c rx ss) st
  | .suspend _ [], st => (st, .ok .unit)
  | .suspend c (e :: es), st =>
    match (st.effs e).td with
    | none => rec (.suspend c es) st
    | some p =>
      let ds := (st.effs e).deps
      let ks := (st.effs e).kids
      andThen (rec (.exec (ctxS c) p) (suspE e st)) fun _ st =>
      andThen (rec (.drop c (.eff e) (ds.map (·.sig))) st) fun _ st =>
      andThen (rec (.destroyL c ks) st) fun _ st => rec (.suspend c es) st
  | .resume _ [], st => (st, .ok .unit)
  | .resume c (e :: es), st =>
    if (st.effs e).susp then andThen (rec (.runE c e .resume) st) fun _ st => rec (.resume c es) st
    else rec (.resume c es) st
  | .reconn c d, st =>
    let r := rec (.resume c (st.ders d).owned) (beginRec d st)
    andThen (endRec r.1, r.2) fun _ st =>
    rec (.relink c d (st.ders d).deps) (if (st.ders d).conn then st else connect d st)
  | .relink _ _ [], st => (st, .ok .unit)
  | .relink c d (p :: ps), st =>
    let st := addReact (.der d) p.sig st
    match p.sig with
    | .src _ => rec (.relink c d ps) st
    | .der k =>
      if (st.ders k).conn then rec (.relink c d ps) st
      else andThen (rec (.reconn c k) st) fun _ st => rec (.relink c d ps) st
  | .trav [], st => (st, .ok .unit)
  | .trav (e :: es), st =>
    if (st.effs e).dead || st.seen.contains e then rec (.trav es) st
    else
      let st := reach e st
      if (st.effs e).kind = .pre then
        andThen (rec (.check .top (st.effs e).deps) st) fun o st =>
        andThen (runDirty rec e o st) fun _ st =>
        rec (.trav ((st.effs e).kids ++ es)) st
      else rec (.trav ((st.effs e).kids ++ es)) st
  | .users [], st => (st, .ok .unit)
  | .users (e :: es), st =>
    if (st.effs e).dead then rec (.users es) st
    else if (st.effs e).pending then
      andThen (rec (.runE .top e .first) st) fun _ st => rec (.users es) st
    else
      andThen (rec (.check .top (st.effs e).deps) st) fun o st =>
      andThen (runDirty rec e o st) fun _ st =>
      rec (.users es) st
  | .round, st =>
    andThen (rec (.trav st.roots) (beginRound st)) fun _ st =>
    andThen (rec (.trav st.all) st) fun _ st =>
    rec (.users (st.coll.getD [])) (endTrav st)
  | .flush, st =>
    andThen (rec .round st) fun _ st' =>
    if st'.nr = st.nr ∧ st'.wv = st.wv then (st', .ok .unit) else rec .flush st'

/-- An operation with `n` free resources of the host. -/
def go (cf : Cfg V) : Nat → Task V → St V → Res V
  | 0, _, st => (st, .error .overflow)
  | n + 1, t, st => body cf (go cf n) t st

/-- What happens to the machine: code runs outside every reaction and effect (an event handler, a timer, the top
  level of a module), or a flush. -/
inductive Op (V : Type) where
  | handler (p : Prog V)
  | flush

/-- The completion of an operation, for the log. -/
def outOf (r : Except (Err V) (Out V)) : Option (Err V) := match r with | .ok _ => none | .error x => some x

/-- One operation, with `n` free resources of the host. A flush that ends with an exception drops what it
  collected (sec-flushbatch). -/
def step (cf : Cfg V) (n : Nat) (o : Op V) (st : St V) : St V :=
  match o with
  | .handler p => let r := go cf n (.exec .top p) st; r.1.emit (.out (outOf r.2))
  | .flush => let r := go cf n .flush st; (endTrav r.1).emit (.out (outOf r.2))

/-- Performs the operations in order. -/
def steps (cf : Cfg V) (n : Nat) (ops : List (Op V)) (st : St V) : St V := ops.foldl (fun st o => step cf n o st) st

/-- The initial state: nothing exists. The record at the index of an effect that was not created is destroyed. -/
def init (cf : Cfg V) : St V :=
  { sval := fun _ => cf.undef, sver := fun _ => 0, ns := 0, wv := 0,
    ders := fun _ => { fn := .ret cf.undef, owner := none }, nd := 0,
    effs := fun _ => { kind := .user, fn := .ret cf.undef, dead := true }, ne := 0,
    runs := [], nr := 0, coll := none, seen := [], recs := [], log := [] }

end SvelteReactivity.Pkg05DerivedEffects04
