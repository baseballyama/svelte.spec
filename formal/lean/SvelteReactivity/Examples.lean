/-
  Annex D.1: executable sanity checks of the model on small programs (checked at build
  time with `#guard`). They mirror examples given in spec/07-reactivity.
-/
import SvelteReactivity.TraceProofs

namespace SvelteReactivity.Examples

/-- A diamond `a → b, a → c, (b, c) → d` (reactivity.derived.glitch-free), an effect that
  reads `d`, and an effect `if (count < 3) count++` on the same source
  (the NOTE under reactivity.set.self-invalidation). Values are natural numbers. -/
def diamond : Graph Nat where
  fn := fun d => match d with
    | 0 => .read (.src 0) (fun a => .pure (a * 2))          -- b = a * 2
    | 1 => .read (.src 0) (fun a => .pure (a % 2))          -- c = a % 2
    | 2 => .read (.der 0) (fun b => .read (.der 1) (fun c => .pure (b + c)))  -- d = b + c
    | _ => .pure 0
  eff := fun e => match e with
    | 0 => .read (.der 2) (fun _ => .done)
    | 1 => .read (.src 0) (fun a => if a < 3 then .write 0 (a + 1) .done else .done)
    | _ => .done
  nEff := 2

def okState : Outcome Nat → Option (St Nat)
  | .ok st => some st
  | .depthExceeded _ => none

def afterMount : Option (St Nat) := okState (flush diamond 1000 (init diamond (fun _ => 0)))

-- The self-incrementing effect runs four times (count = 0, 1, 2, 3), and the flush completes.
#guard (afterMount.map fun st => (st.log.filter (· == 1)).length) == some 4
#guard (afterMount.map fun st => st.src.val 0) == some 3
-- The consistent value of d = 3 * 2 + 3 % 2 = 7.
#guard (afterMount.map fun st => st.ds.val 2) == some (some 7)

-- Writing the current value is not a change: nothing is scheduled.
#guard (afterMount.map fun st => (set diamond st 0 3).sched) == some []

-- Writing a new value: within one Get of d, each derived of the diamond runs once.
#guard (afterMount.map fun st =>
  let st' := set diamond st 0 10
  let ds' := (get diamond st'.src (.der 2) st'.ds).1
  [ds'.runs 0 - st.ds.runs 0, ds'.runs 1 - st.ds.runs 1, ds'.runs 2 - st.ds.runs 2]) == some [1, 1, 1]

-- A derived whose value does not change keeps its version, so its dependents are not re-run:
-- 3 → 5 leaves c = a % 2 unchanged.
#guard (afterMount.map fun st =>
  let st' := set diamond st 0 5
  let ds' := (get diamond st'.src (.der 1) st'.ds).1
  ds'.ver 1 == st.ds.ver 1) == some true

-- With a round limit of 1, the self-incrementing effect exceeds the update depth.
#guard (match flush diamond 1 (init diamond (fun _ => 0)) with
  | .ok _ => false | .depthExceeded _ => true)

/-- The lost update of sec-removereaction (sec-annex-f-inv-disconnected):
  `d = $derived(x); e = $derived(c ? d : 0); $effect(() => { if (!c) log(d); log(e); })`.
  Sources: `x` is `src 0`, `c` is `src 1` (`0` is false). Deriveds: `d` is `der 0`, `e` is
  `der 1`. The run of the effect reads `c`, then `d` if `c` is false, then `e`; the
  re-evaluation of `e` after `c = false` stops reading `d`, while the run of the effect
  has read `d` and not yet committed its dependencies. -/
def lostUpdate : Graph Nat where
  fn := fun d => match d with
    | 0 => .read (.src 0) (fun x => .pure x)                                    -- d = x
    | 1 => .read (.src 1) (fun c => if c == 0 then .pure 0 else .read (.der 0) .pure)  -- e = c ? d : 0
    | _ => .pure 0
  eff := fun e => match e with
    | 0 => .read (.src 1) (fun c =>
        if c == 0 then .read (.der 0) (fun _ => .read (.der 1) (fun _ => .done))
        else .read (.der 1) (fun _ => .done))
    | _ => .done
  nEff := 1

/-- The same program, run with step 2 of RemoveReaction as `svelte@5.59.2` has it
  (`remove_reaction` in `runtime.js`, the variant `innermost`): only the reads of the innermost
  run in progress keep a derived connected. -/
def lostUpdateInnermost : Graph Nat := { lostUpdate with variant := .innermost }

/-- Mount with `x = 0`, `c = 1`, flush; set `c = 0`, flush; set `x = 1`, flush. -/
def scenario (g : Graph Nat) : Option (St Nat) := do
  let st ← okState (flush g 1000 (init g (fun i => if i = 1 then 1 else 0)))
  let st ← okState (flush g 1000 (set g st 1 0))
  okState (flush g 1000 (set g st 0 1))

/-- The conclusion of Theorem H' (`no_lost_updates`) for state `st`, conjunct by conjunct, as a
  decidable check: every effect is clean and has run; every dependency it recorded has its
  recorded version, the value read is the current value (the meaning) of the signal, and Get
  returns it; every signal that a replay of its program reads up to its first write, with every
  read answered by the current value, was recorded with that value, and Get returns it; and if
  that replay reaches no write, the effect recorded nothing else. -/
def noLostUpdates (g : Graph Nat) (st : St Nat) : Bool :=
  (List.range g.nEff).all fun e =>
    st.effStatus e == .clean && st.effRan e &&
    (st.effDeps e).all (fun d =>
      curVer st.src st.ds d.sig == d.ver && d.val == trueVal g st.src d.sig &&
      (get g st.src d.sig st.ds).2 == d.val) &&
    ((g.eff e).pre (trueVal g st.src)).all (fun s =>
      lookup (st.effDeps e) s == some (trueVal g st.src s) &&
      (get g st.src s st.ds).2 == trueVal g st.src s) &&
    ((g.eff e).reachesWrite (trueVal g st.src) ||
      (st.effDeps e).all (fun d => ((g.eff e).pre (trueVal g st.src)).contains d.sig))

-- The specification's RemoveReaction: the effect runs three times (mount, `c = 0`, `x = 1`),
-- its last run read `d = 1`, and the conclusion of `no_lost_updates` holds.
#guard (scenario lostUpdate).map (fun st => st.log) == some [0, 0, 0]
#guard (scenario lostUpdate).map (fun st => (st.effDeps 0).map (fun d => (d.sig, d.val)))
  == some [(.src 1, 0), (.der 0, 1), (.der 1, 0)]
#guard (scenario lostUpdate).map (noLostUpdates lostUpdate) == some true

-- RemoveReaction of svelte 5.59.2 (innermost run only): the re-evaluation of `e` disconnects
-- `d`, so `x` no longer reaches the effect. The last flush completes without running it;
-- its last run read `d = 0` while `d` is now 1. This state violates the conclusion of
-- `no_lost_updates`, whose hypothesis `g.variant = .spec` this graph does not satisfy.
#guard (scenario lostUpdateInnermost).map (fun st => st.log) == some [0, 0]
#guard (scenario lostUpdateInnermost).map (fun st => (st.effDeps 0).map (fun d => (d.sig, d.val)))
  == some [(.src 1, 0), (.der 0, 0), (.der 1, 0)]
#guard (scenario lostUpdateInnermost).map (fun st => trueVal lostUpdateInnermost st.src (.der 0)) == some 1
#guard (scenario lostUpdateInnermost).map (fun st => st.effStatus 0 == .clean && st.sched.isEmpty) == some true
#guard (scenario lostUpdateInnermost).map (noLostUpdates lostUpdateInnermost) == some false
/-- The state after the second flush (`c = 0`). -/
def afterSecond (g : Graph Nat) : Option (St Nat) := do
  let st ← okState (flush g 1000 (init g (fun i => if i = 1 then 1 else 0)))
  okState (flush g 1000 (set g st 1 0))

-- After the second flush, in the variant `d` is disconnected and `x` has no reaction; in the
-- specification `d` stays connected and is a reaction of `x`.
#guard (afterSecond lostUpdateInnermost).map (fun st => (st.ds.conn 0, st.ds.rx (.src 0)))
  == some (false, [])
#guard (afterSecond lostUpdate).map (fun st => (st.ds.conn 0, st.ds.rx (.src 0)))
  == some (true, [.der 0])
-- So in the variant a Set of `x` schedules nothing although the effect depends on `x` through
-- `d` (Theorem E', `propagation_effects`, fails); in the specification it schedules the effect.
#guard (afterSecond lostUpdateInnermost).map (fun st => (set lostUpdateInnermost st 0 1).sched)
  == some []
#guard (afterSecond lostUpdate).map (fun st => (set lostUpdate st 0 1).sched) == some [0]

/-- The first case of sec-annex-f-inv-read-version: `d = $derived(s); $effect(() => {
  if (mode) { log(s); if (s === 0) s = 1; } else log(d); })`. Sources: `mode` is `src 0`, `s` is
  `src 1`; `d` is `der 0`. After `mode = 1`, the run reads `s = 0` and writes `s = 1`; the
  write reaches the effect through `d`, which its previous run read, so the effect is
  `maybe-dirty`, not clean, and step 7.c does not apply. The version of `s` recorded is the one
  the read saw (step 4 of sec-get), so IsDirty finds the change and the effect runs again. -/
def readVersion : Graph Nat where
  fn := fun d => match d with
    | 0 => .read (.src 1) (fun s => .pure s)
    | _ => .pure 0
  eff := fun e => match e with
    | 0 => .read (.src 0) (fun mode =>
        if mode == 0 then .read (.der 0) (fun _ => .done)
        else .read (.src 1) (fun s => if s == 0 then .write 1 1 .done else .done))
    | _ => .done
  nEff := 1

/-- The same program, run with step 3 of CommitDependencies as `svelte@5.59.2` has it
  (`update_dependencies` in `runtime.js`, the variant `atCommit`): the versions at the end of
  the run are recorded. -/
def readVersionAtCommit : Graph Nat := { readVersion with variant := .atCommit }

/-- Mount with `mode = 0`, `s = 0`, flush; set `mode = 1`, flush. -/
def readVersionScenario (g : Graph Nat) : Option (St Nat) := do
  let st ← okState (flush g 1000 (init g (fun _ => 0)))
  okState (flush g 1000 (set g st 0 1))

-- Three runs (mount, `mode = 1` reading `s = 0`, then reading `s = 1`); the last run read `s = 1`.
#guard (readVersionScenario readVersion).map (fun st => st.log) == some [0, 0, 0]
#guard (readVersionScenario readVersion).map (fun st => (st.effDeps 0).map (fun d => (d.sig, d.val)))
  == some [(.src 0, 1), (.src 1, 1)]
#guard (readVersionScenario readVersion).map (noLostUpdates readVersion) == some true

-- Versions at the end of the run (svelte 5.59.2): the run that read `s = 0` records the version
-- that its own write gave `s`, so IsDirty finds nothing changed. The flush completes after two
-- runs, with the effect clean although its last run read `s = 0` and `s` is 1. This state violates
-- the conclusion of `no_lost_updates`, whose hypothesis `g.variant = .spec` this graph does not
-- satisfy (the first case of sec-annex-f-inv-read-version).
#guard (readVersionScenario readVersionAtCommit).map (fun st => st.log) == some [0, 0]
#guard (readVersionScenario readVersionAtCommit).map
  (fun st => (st.effDeps 0).map (fun d => (d.sig, d.val))) == some [(.src 0, 1), (.src 1, 0)]
#guard (readVersionScenario readVersionAtCommit).map
  (fun st => (trueVal readVersionAtCommit st.src (.src 1), st.effStatus 0 == .clean && st.sched.isEmpty))
  == some (1, true)
#guard (readVersionScenario readVersionAtCommit).map (noLostUpdates readVersionAtCommit) == some false

/-- The EXAMPLE under reactivity.set.self-invalidation: `d = $derived(s * 2); $effect(() => {
  const first = d; if (first === 0) s = 1; const second = d; })`. Source `s` is `src 0`; `d` is
  `der 0`. The first run reads `d = 0`, writes `s = 1`, and reads `d = 2`. The write reaches the
  effect, through `d`, once its edges are committed (step 7.c, `maybe-dirty`), and IsDirty
  compares the version of `d` with the one that the first read saw, so the effect runs again,
  although its second read saw the new value. -/
def readWriteRead : Graph Nat where
  fn := fun d => match d with
    | 0 => .read (.src 0) (fun s => .pure (s * 2))
    | _ => .pure 0
  eff := fun e => match e with
    | 0 => .read (.der 0) (fun first =>
        if first == 0 then .write 0 1 (.read (.der 0) (fun _ => .done))
        else .read (.der 0) (fun _ => .done))
    | _ => .done
  nEff := 1

def readWriteReadAtCommit : Graph Nat := { readWriteRead with variant := .atCommit }

-- Two runs (`d = 0`, then `d = 2`); the last run read `d = 2`.
#guard (okState (flush readWriteRead 1000 (init readWriteRead (fun _ => 0)))).map
  (fun st => (st.log, (st.effDeps 0).map (fun d => (d.sig, d.val)))) == some ([0, 0], [(.der 0, 2)])
#guard (okState (flush readWriteRead 1000 (init readWriteRead (fun _ => 0)))).map
  (noLostUpdates readWriteRead) == some true
-- Versions at the end of the run (svelte 5.59.2): the version recorded for `d` is the one that the
-- second read saw, IsDirty finds nothing changed, and the effect runs once; its last run recorded
-- `d = 0` while `d` is 2.
#guard (okState (flush readWriteReadAtCommit 1000 (init readWriteReadAtCommit (fun _ => 0)))).map
  (fun st => (st.log, (st.effDeps 0).map (fun d => (d.sig, d.val)))) == some ([0], [(.der 0, 0)])
#guard (okState (flush readWriteReadAtCommit 1000 (init readWriteReadAtCommit (fun _ => 0)))).map
  (noLostUpdates readWriteReadAtCommit) == some false

/-- Why Theorem H' stops at the first write. Effect 0 is `x = 1; log(s)` with
  `s = $derived(x === 1 ? j : 0)`; effect 1, later in the same round, writes `x = 2` and
  `j = 5`. Sources: `x` is `src 0`, `j` is `src 1`; `s` is `der 0`. Effect 0 reads `s = 0`; the
  writes of effect 1 reach it, and IsDirty finds `s` still 0 (same version), so it does not run
  again. Its last run read the current value of `s`, but a run of it now would write `x = 1`
  and then read `s = 5`. -/
def readAfterWrite : Graph Nat where
  fn := fun d => match d with
    | 0 => .read (.src 0) (fun x => if x == 1 then .read (.src 1) .pure else .pure 0)
    | _ => .pure 0
  eff := fun e => match e with
    | 0 => .write 0 1 (.read (.der 0) (fun _ => .done))
    | 1 => .write 0 2 (.write 1 5 .done)
    | _ => .done
  nEff := 2

def readAfterWriteState : Option (St Nat) :=
  okState (flush readAfterWrite 1000 (init readAfterWrite (fun _ => 0)))

-- Each effect runs once; effect 0 recorded `s = 0`, which is current, and the conclusion of
-- `no_lost_updates` holds.
#guard readAfterWriteState.map (fun st => st.log) == some [0, 1]
#guard readAfterWriteState.map (fun st => (st.effDeps 0).map (fun d => (d.sig, d.val))) == some [(.der 0, 0)]
#guard readAfterWriteState.map (noLostUpdates readAfterWrite) == some true
-- After the write `x = 1` of a new run, `s` would be 5.
#guard readAfterWriteState.map (fun st =>
  trueVal readAfterWrite ⟨fset st.src.val 0 1, st.src.ver⟩ (.der 0)) == some 5

/-- A flush stopped by the round limit (sec-flushbatch, reactivity.error.effect-no-boundary-ends-flush):
  effect `0` reads `a` (`src 0`) and writes `a + 1` while `a < 3`; effect `1` reads `b`
  (`src 1`). -/
def dropped : Graph Nat where
  fn := fun _ => .pure 0
  eff := fun e => match e with
    | 0 => .read (.src 0) (fun a => if a < 3 then .write 0 (a + 1) .done else .done)
    | 1 => .read (.src 1) (fun _ => .done)
    | _ => .done
  nEff := 2

def depthState : Option (St Nat) :=
  match flush dropped 2 (init dropped (fun _ => 0)) with
  | .ok _ => none
  | .depthExceeded st => some st

-- With a round limit of 2, effect `0` runs twice and the flush stops; the batch is dropped:
-- nothing is scheduled and `held` lists effect `0`, which is not clean.
#guard depthState.map (fun st => (st.log, st.sched, st.held, st.effStatus 0 == .clean, st.src.val 0))
  == some ([0, 1, 0], [], [0], false, 2)
-- A later flush with nothing new to flush does not run it, and a write to its dependency does not
-- schedule it, since it is dirty (step 1.d of sec-markreactions).
#guard (do
  let st ← depthState
  let st' ← okState (flush dropped 1000 st)
  some (st'.log, st'.held, (set dropped st' 0 7).sched)) == some ([0, 1, 0], [0], [])
-- A flush that has something new to flush (`b = 1`) visits every effect: effect `0` runs again
-- until `a = 3`, `held` is empty, and the conclusion of Theorem H' holds.
#guard (do
  let st ← depthState
  let st' ← okState (flush dropped 1000 (set dropped st 1 1))
  some (st'.log, st'.held, st'.src.val 0, noLostUpdates dropped st'))
  == some ([0, 1, 0, 0, 1, 0], [], 3, true)

/-! ### The effect tree, teardowns, untrack, pause and owned effects -/

/-- A render effect `0` reading `x` (`src 0`) with three children: a render effect `1` that
  returns a teardown, a user effect `2`, and a root effect `3` (`$effect.root`). -/
def tree : Graph Nat where
  fn := fun _ => .pure 0
  eff := fun e => match e with
    | 0 => .read (.src 0) (fun _ => .done)
    | _ => .done
  nEff := 4
  parent := fun e => match e with | 1 => some 0 | 2 => some 0 | 3 => some 0 | _ => none
  kind := fun e => match e with | 0 => .render | 1 => .render | 2 => .user | _ => .root
  teardown := fun e _ => if e = 1 then some .done else none

def treeMount : Option (St Nat) := okState (flush tree 1000 (init tree (fun _ => 0)))

-- Mount: the run of `0` creates its children; the render and root effects run at once, the user
-- effect `2` runs after the traversal (sec-createeffect, sec-runusereffects).
#guard treeMount.map (fun st => st.ev) == some [.create 0, .run 0 false, .create 1, .run 1 true,
  .create 2, .create 3, .run 3 false, .run 2 false]
-- `x = 1`: the re-run of `0` destroys its children that are not root effects, children first and
-- with the teardown of `1` called (step 3 of sec-runeffect, reactivity.effect.children-destroyed-first),
-- then runs and creates them again; the root effect `3` survives (reactivity.effect.root-independent).
#guard (do
  let st ← treeMount
  let st' ← okState (flush tree 1000 (set tree st 0 1))
  some (st'.ev.drop st.ev.length)) == some [.teardown 1 true, .destroy 1, .destroy 2, .run 0 false,
    .create 1, .run 1 true, .create 2, .run 2 false]
-- Destroying `0` destroys `1` (with its teardown) and `2` before `0`, and not `3`.
#guard treeMount.map (fun st =>
  let st' := destroyTop tree 0 st
  (st'.ev.drop st.ev.length, (List.range 4).map st'.dead))
  == some ([.teardown 1 true, .destroy 1, .destroy 2, .destroy 0], [true, true, true, false])
-- After `unmount`, a new `mount` creates the top-level effect again (`createTop`); the next flush
-- runs it, and it creates its children again.
#guard (do
  let st ← treeMount
  let st' ← okState (flush tree 1000 (createTop tree 0 (destroyTop tree 0 st)))
  some ((List.range 4).map st'.dead, st'.ev.drop (st.ev.length + 4)))
  == some ([false, false, false, false],
    [.create 0, .run 0 false, .create 1, .run 1 true, .create 2, .run 2 false])

/-- A block effect `0` reading `x` (`src 0`) and returning a teardown, with a branch child `1`. -/
def block : Graph Nat where
  fn := fun _ => .pure 0
  eff := fun e => match e with
    | 0 => .read (.src 0) (fun _ => .done)
    | _ => .done
  nEff := 2
  parent := fun e => if e = 1 then some 0 else none
  kind := fun e => if e = 0 then .block else .branch
  teardown := fun e _ => if e = 0 then some .done else none

def blockMount : Option (St Nat) := okState (flush block 1000 (init block (fun _ => 0)))

-- A re-run of the block keeps its branch child (step 3 of sec-runeffect) and calls its teardown
-- (RunEffect, `false`); destroying the block destroys the branch child before the block's teardown
-- is called (DestroyEffect, `true`; reactivity.effect.teardown-on-destroy).
#guard (do
  let st ← blockMount
  let st' ← okState (flush block 1000 (set block st 0 1))
  let st'' := destroyTop block 0 st'
  some (st'.ev.drop st.ev.length, st''.ev.drop st'.ev.length))
  == some ([.teardown 0 false, .run 0 true], [.destroy 1, .teardown 0 true, .destroy 0])
-- The lifecycle automaton accepts the teardown of the block while its branch child exists when a
-- re-run calls it, and rejects it when a destruction calls it.
#guard (Aut.init.run block [.create 0, .run 0 true, .create 1, .run 1 false, .teardown 0 false]).isSome
#guard (Aut.init.run block [.create 0, .run 0 true, .create 1, .run 1 false, .teardown 0 true]).isNone

/-- Effect kinds: a user effect `0`, a render effect `1` and a pre effect `2`, top-level. A round
  runs the render and pre effects in tree order, then the user effects (sec-processbatch). -/
def kinds : Graph Nat where
  fn := fun _ => .pure 0
  eff := fun _ => .done
  nEff := 3
  kind := fun e => match e with | 0 => .user | 1 => .render | _ => .pre

#guard (okState (flush kinds 1000 (init kinds (fun _ => 0)))).map (·.log) == some [1, 2, 0]

/-- Two user effects: `0` reads `y` (`src 1`) and writes `x = y` (`src 0`); `1` reads `x`. -/
def userChain : Graph Nat where
  fn := fun _ => .pure 0
  eff := fun e => match e with
    | 0 => .read (.src 1) (fun y => .write 0 y .done)
    | 1 => .read (.src 0) (fun _ => .done)
    | _ => .done
  nEff := 2

-- After `y = 5`, the batch runs `0` only: its write invalidates `1`, which the writes of the batch
-- did not invalidate, so `1` runs in the next batch of the same flush
-- (reactivity.effect.invalidated-during-user-effects).
#guard (okState (flush userChain 1000 (init userChain (fun _ => 0)))).map (fun st =>
  let st1 := round userChain (set userChain st 1 5)
  (st1.log.drop st.log.length, st1.sched, (round userChain st1).log.drop st.log.length))
  == some ([0], [1], [0, 1])

/-- The teardown view (sec-teardown-view): the teardown of effect `0`, which reads `x`
  (`src 0`), writes the value of `x` it sees to `y` (`src 1`). -/
def tdView : Graph Nat where
  fn := fun _ => .pure 0
  eff := fun e => match e with
    | 0 => .read (.src 0) (fun _ => .done)
    | _ => .done
  nEff := 1
  teardown := fun e _ => if e = 0 then some (.readU (.src 0) (fun v => .write 1 v .done)) else none

-- Start with `x = 3`, `y = 0`. During the flush after `x = 5`, the teardown is called (by the
-- re-run) and sees the value of `x` before the batch, 3 (sec-teardownvalue); destroyed outside a
-- flush after `x = 7`, it sees 7 (reactivity.effect.teardown-current-values-outside-flush).
#guard (do
  let st0 ← okState (flush tdView 1000 (init tdView (fun i => if i = 0 then 3 else 0)))
  let st ← okState (flush tdView 1000 (set tdView st0 0 5))
  let st2 := destroyTop tdView 0 (set tdView st 0 7)
  some (st.ev.drop st0.ev.length, st.src.val 1, st2.src.val 1))
  == some ([.teardown 0 false, .run 0 true], 3, 7)

/-- `untrack` (sec-untrack, reactivity.get.tracks): effect `0` reads `a` (`src 0`) untracked and `b`
  (`src 1`) tracked. -/
def untracked : Graph Nat where
  fn := fun _ => .pure 0
  eff := fun e => match e with
    | 0 => .readU (.src 0) (fun _ => .read (.src 1) (fun _ => .done))
    | _ => .done
  nEff := 1

-- Only `b` is recorded; a write of `a` schedules nothing, a write of `b` schedules the effect.
#guard (okState (flush untracked 1000 (init untracked (fun _ => 0)))).map (fun st =>
  ((st.effDeps 0).map (·.sig), (set untracked st 0 1).sched, (set untracked st 1 1).sched))
  == some ([.src 1], [], [0])

/-- PauseEffect and ResumeEffect (sec-pauseeffect, sec-resumeeffect): effect `0` reads `x`. -/
def pausable : Graph Nat where
  fn := fun _ => .pure 0
  eff := fun e => match e with
    | 0 => .read (.src 0) (fun _ => .done)
    | _ => .done
  nEff := 1

-- Paused, the effect does not run on `x = 1`; resumed, it is scheduled and runs with `x = 1`.
#guard (do
  let st ← okState (flush pausable 1000 (init pausable (fun _ => 0)))
  let st ← okState (flush pausable 1000 (set pausable (pause pausable 0 st) 0 1))
  let l1 := st.log
  let st := resume pausable 0 st
  let s1 := st.sched
  let st ← okState (flush pausable 1000 st)
  some (l1, s1, st.log, (st.effDeps 0).map (·.val))) == some ([0], [0], [0, 0], [1])

/-- An owned effect (sec-suspendownedeffects, sec-resumeownedeffects): effect `0` reads `x`
  (`src 0`) and returns a teardown; it is suspended (its owning derived disconnects) and resumed
  (the derived reconnects). -/
def owned : Graph Nat where
  fn := fun _ => .pure 0
  eff := fun e => match e with
    | 0 => .read (.src 0) (fun _ => .done)
    | _ => .done
  nEff := 1
  teardown := fun e _ => if e = 0 then some .done else none

/-- The same program with step 1.e of SuspendOwnedEffects as `svelte@5.59.2` has it (the variant
  `keepDeps`): [[Deps]] is kept (sec-annex-f-owned-effect-reconnect). -/
def ownedKeep : Graph Nat := { owned with variant := .keepDeps }

def ownedScenario (g : Graph Nat) : Option (St Nat) := do
  let st ← okState (flush g 1000 (init g (fun _ => 0)))
  some (resumeOwned g 0 (suspend g 0 st))

-- Specification: after the suspension (teardown called) and the resumption (run again), the
-- effect is a reaction of `x`, and a write of `x` schedules it.
#guard (ownedScenario owned).map (fun st =>
  (st.ev, st.ds.rx (.src 0), (set owned st 0 1).sched))
  == some ([.create 0, .run 0 true, .suspend 0, .run 0 true], [.eff 0], [0])
-- svelte 5.59.2: the run after the resumption finds its dependencies unchanged and adds no
-- reaction, so the effect depends on `x` but is not a reaction of it, and a write of `x`
-- schedules nothing: Theorems J (`effects_tracked`) and E' (`propagation_effects`) fail; their
-- hypothesis `g.variant = .spec` does not hold.
#guard (ownedScenario ownedKeep).map (fun st =>
  ((st.effDeps 0).map (·.sig), st.ds.rx (.src 0), (set ownedKeep st 0 1).sched))
  == some ([.src 0], [], [])
-- An effect that is scheduled when it is suspended is run by the next flush and stays suspended
-- (step 1.a of sec-resumeownedeffects resumes it later): it has dependencies again, and the
-- conclusion of Theorem H' holds for it.
#guard (do
  let st ← okState (flush owned 1000 (init owned (fun _ => 0)))
  let st ← okState (flush owned 1000 (suspend owned 0 (set owned st 0 1)))
  some (st.susp 0, (st.effDeps 0).map (·.val), noLostUpdates owned st))
  == some (true, [1], true)

end SvelteReactivity.Examples
