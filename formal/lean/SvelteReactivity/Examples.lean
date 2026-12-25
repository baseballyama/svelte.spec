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
  | .error _ => none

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
  | .ok _ => false | .depthExceeded _ => true | .error _ => false)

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
  write reaches the effect through `d`, which its previous run read, but the effect is running, so
  MarkReactions passes over it (step 1.a of sec-markreactions), it stays clean, and step 7.c
  schedules it (`dirty`): it runs again. -/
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

-- Versions at the end of the run: the run that read `s = 0` records the version that its own write
-- gave `s`, but step 7.c has made the effect `dirty`, so it runs again all the same. In svelte
-- 5.59.2 the write marks the running effect `maybe-dirty` through its previous run
-- (sec-annex-f-self-invalidation-dropped), step 7.c is skipped, and IsDirty, which then decides with
-- those versions, loses the update (the first case of sec-annex-f-inv-read-version): that needs
-- both defects. `readWriteReadAtCommit` below loses an update with the versions alone.
#guard (readVersionScenario readVersionAtCommit).map (fun st => st.log) == some [0, 0, 0]
#guard (readVersionScenario readVersionAtCommit).map (noLostUpdates readVersionAtCommit) == some true

/-- The program of sec-annex-f-self-invalidation-dropped: `$effect(() => { if (first) log(source);
  else { log(other); source = 1; } })`. Sources: `first` is `src 0` (1 or 0), `source` is `src 1`,
  `other` is `src 2`. The second run writes `source`, which only the first run read. -/
def droppedDep : Graph Nat where
  fn := fun _ => .pure 0
  eff := fun e => match e with
    | 0 => .read (.src 0) (fun first =>
        if first == 1 then .read (.src 1) (fun _ => .done) else .read (.src 2) (fun _ => .write 1 1 .done))
    | _ => .done
  nEff := 1

-- Mounted with `first = 1`; after `first = 0` the effect runs once, not twice (step 1.a of
-- sec-markreactions; reactivity.set.self-invalidation, reactivity.inv.no-spurious-reruns).
#guard (do
  let st ← okState (flush droppedDep 1000 (init droppedDep (fun i => if i = 0 then 1 else 0)))
  let st' ← okState (flush droppedDep 1000 (set droppedDep st 0 0))
  some (st.log, st'.log, st'.src.val 1, noLostUpdates droppedDep st')) == some ([0], [0, 0], 1, true)

/-- An effect whose first run threw: `$effect(() => { if (d) throw ... })` with `d = $derived(x > 0)`.
  Source `x` is `src 0`, `d` is `der 0`. -/
def firstRunThrew : Graph Nat where
  fn := fun d => match d with
    | 0 => .read (.src 0) (fun x => .pure (if x > 0 then 1 else 0))
    | _ => .pure 0
  eff := fun e => match e with
    | 0 => .read (.der 0) (fun d => if d == 1 then .throw else .done)
    | _ => .done
  nEff := 1

def errState : Outcome Nat → Option (St Nat)
  | .error st => some st
  | _ => none

-- Mounted with `x = 1`, the first run throws. `x = 2` leaves `d` as it is, so the effect does not run
-- again (IsDirty, reactivity.derived.maybe-dirty-check); `x = 0` changes `d`, and it does.
#guard (do
  let st ← errState (flush firstRunThrew 1000 (init firstRunThrew (fun _ => 1)))
  let st1 ← okState (flush firstRunThrew 1000 (set firstRunThrew st 0 2))
  let st2 ← okState (flush firstRunThrew 1000 (set firstRunThrew st1 0 0))
  some (st.log, st.effRan 0, st1.log, st1.effStatus 0 == .clean, st2.log, st2.effRan 0))
  == some ([0], false, [0], true, [0, 0], true)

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
  | .error _ => none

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
  let st1 := step userChain (set userChain st 1 5)
  (st1.log.drop st.log.length, st1.sched, (step userChain st1).log.drop st.log.length))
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

/-! ### Values and equality (sec-reactivity-equality) -/

def okS {V : Type} : Outcome V → Option (St V)
  | .ok st => some st
  | _ => none

/-- A small domain of JavaScript values for the equality examples: integers, `+0`, `-0`, `NaN`,
  and objects, compared by identity (`obj id`). It instantiates the abstract values `V`; the
  JavaScript semantics enters only through the equality functions below, which are [[Equals]] of
  the signals (sec-strictequals, sec-safeequals), not axioms. -/
inductive JV where
  | int (n : Int)
  | posZero
  | negZero
  | nan
  | obj (id : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- StrictEquals (sec-strictequals, `===`) on `JV`. -/
def strictEq : JV → JV → Bool
  | .nan, _ => false
  | _, .nan => false
  | .posZero, .negZero => true
  | .negZero, .posZero => true
  | a, b => decide (a = b)

/-- SafeEquals (sec-safeequals) on `JV`. -/
def safeEq (a b : JV) : Bool :=
  match a with
  | .nan => decide (b = .nan)
  | .obj _ => false
  | _ => strictEq a b

/-- A source `x` (`src 0`) with the given [[Equals]], read by one effect. -/
def eqGraph (eq : JV → JV → Bool) : Graph JV where
  fn := fun _ => .pure .nan
  eff := fun _ => .read (.src 0) (fun _ => .done)
  nEff := 1
  srcEq := some (fun _ => eq)

/-- After the first flush with `x = v0`, Set(x, v1): what is scheduled, and the value of `x`. -/
def eqWrite (eq : JV → JV → Bool) (v0 v1 : JV) : Option (List Nat × JV) := do
  let st ← okS (flush (eqGraph eq) 1000 (init (eqGraph eq) (fun _ => v0)))
  let st' := set (eqGraph eq) st 0 v1
  some (st'.sched, st'.src.val 0)

-- reactivity.equality.nan: with StrictEquals, writing NaN over NaN is a change.
#guard eqWrite strictEq .nan .nan == some ([0], .nan)
-- reactivity.equality.signed-zero: writing -0 over +0 is not a change, and x keeps +0.
#guard eqWrite strictEq .posZero .negZero == some ([], .posZero)
-- reactivity.equality.object-identity: writing the object x holds is not a change.
#guard eqWrite strictEq (.obj 1) (.obj 1) == some ([], .obj 1)
-- SafeEquals (legacy state, stores): any write of an object is a change, and NaN equals NaN.
#guard eqWrite safeEq (.obj 1) (.obj 1) == some ([0], .obj 1)
#guard eqWrite safeEq .nan .nan == some ([], .nan)

/-- Why the theorems assume that [[Equals]] of a derived relates only identical results of its
  function (`Graph.Std`): `d = $derived(x)` with StrictEquals, read by an effect. Its function
  returns both `+0` and `-0`, so the graph does not satisfy `Graph.Std`. After `x = -0` (a change
  for a source whose [[Equals]] is identity), SetDerivedValue keeps `+0` (step 2 of
  sec-setderivedvalue), so the cached value of the clean derived is not its function on the
  current values: the conclusion of Theorem A (`consistency`) holds only up to StrictEquals here,
  and the effect does not run again. -/
def zeroDer : Graph JV where
  fn := fun _ => .read (.src 0) (fun x => .pure x)
  eff := fun _ => .read (.der 0) (fun _ => .done)
  nEff := 1
  derEq := some (fun _ => strictEq)

#guard (do
  let st ← okS (flush zeroDer 1000 (init zeroDer (fun _ => .posZero)))
  let st ← okS (flush zeroDer 1000 (set zeroDer st 0 .negZero))
  some (st.src.val 0, st.ds.status 0 == .clean, st.ds.val 0, (get zeroDer st.src (.der 0) st.ds).2, st.log))
  == some (.negZero, true, some .posZero, .posZero, [0])

/-- A graph whose derived uses StrictEquals and satisfies `Graph.Std`, so that every theorem
  applies to it: `d = $derived(x === 0 ? 0 : x)` never returns `-0`, and StrictEquals relates
  only identical values other than `-0` (sec-strictequals, step 2 of sec-setderivedvalue). -/
def noNegZero : Graph JV where
  fn := fun _ => .read (.src 0) (fun x => .pure (if x = .negZero then .posZero else x))
  eff := fun _ => .read (.der 0) (fun _ => .done)
  nEff := 1
  derEq := some (fun _ => strictEq)

theorem strictEq_eq {v w : JV} (hv : v ≠ .negZero) (hw : w ≠ .negZero) (h : strictEq v w = true) :
    v = w := by
  cases v <;> cases w <;> simp_all [strictEq]

/-- `noNegZero` satisfies the hypothesis `Graph.Std` of the theorems. -/
theorem noNegZero_std : noNegZero.Std := by
  refine ⟨rfl, fun k v w h ⟨ρ, hv⟩ ⟨ρ', hw⟩ => ?_⟩
  have hne : ∀ x : JV, (if x = .negZero then JV.posZero else x) ≠ .negZero := by
    intro x; split <;> simp_all
  have hv' : v ≠ .negZero := by rw [← hv]; exact hne _
  have hw' : w ≠ .negZero := by rw [← hw]; exact hne _
  exact strictEq_eq hv' hw' h

-- After `x = -0` the derived returns `+0` again, which is its value: nothing runs again, and its
-- cached value is its function on the current values (Theorem A).
#guard (do
  let st ← okS (flush noNegZero 1000 (init noNegZero (fun _ => .posZero)))
  let st ← okS (flush noNegZero 1000 (set noNegZero st 0 .negZero))
  some (st.src.val 0, st.ds.status 0 == .clean, st.ds.val 0, trueVal noNegZero st.src (.der 0), st.log))
  == some (.negZero, true, some .posZero, .posZero, [0])

/-! ### Repeated traversals (step 5 of sec-processbatch) -/

/-- `$effect.pre(() => { if (count < 3) count++; })` (effect `0`, kind `pre`) and
  `$effect(() => log(count))` (effect `1`). Every write of the pre effect passes over it (step 1.a
  of sec-markreactions), and at the end of the run ScheduleSelfInvalidation schedules it in the
  batch being processed: the traversal is repeated before the user effect runs (step 5.d of
  sec-processbatch), whether or not the previous run of the effect read `count`. -/
def repeatPre : Graph Nat where
  fn := fun _ => .pure 0
  eff := fun e => match e with
    | 0 => .read (.src 0) (fun a => if a < 3 then .write 0 (a + 1) .done else .done)
    | _ => .read (.src 0) (fun _ => .done)
  nEff := 2
  kind := fun e => if e = 0 then .pre else .user

#guard (okS (flush repeatPre 1000 (init repeatPre (fun _ => 0)))).map (fun st => (st.log, st.src.val 0))
  == some ([0, 0, 0, 0, 1], 3)

-- The conformance test `pre-effect-self-increment`: mounted with `count = 3`, then `count = 0`.
-- Runs of the second flush: pre four times, then user, which reads 3 only. Svelte 5.59.2 marks the
-- running pre effect through its previous run, which defers it to the next batch: it runs pre, user,
-- pre, user, pre, user, pre, and the user effect reads 1, 2 and 3
-- (sec-annex-f-self-invalidation-dropped).
#guard (do
  let st ← okS (flush repeatPre 1000 (init repeatPre (fun _ => 3)))
  let n := st.log.length
  let st' ← okS (flush repeatPre 1000 (set repeatPre st 0 0))
  some (st.log, st'.log.drop n, st'.src.val 0))
  == some ([0, 1], [0, 0, 0, 0, 1], 3)

/-! ### Errors (sec-reactivity-errors) -/

/-- An error boundary (effect `0`, if `b`) whose content is a render effect (`1`) that throws when
  `x > 0`, and a user effect (`2`) outside it that reads `x`. -/
def bnd (b : Bool) : Graph Nat where
  fn := fun _ => .pure 0
  eff := fun e => match e with
    | 0 => .done
    | 1 => .read (.src 0) (fun x => if x > 0 then .throw else .done)
    | _ => .read (.src 0) (fun _ => .done)
  nEff := 3
  parent := fun e => if e = 1 then some 0 else none
  kind := fun e => if e = 0 then .block else if e = 1 then .render else .user
  boundary := fun e => b && e = 0

/-- After the first flush, `x = 1` and a flush: the outcome, the runs, whether the effect that
  threw is destroyed, `held`, `failed`. -/
def errScenario (b : Bool) : Option (Bool × List Nat × Bool × List Nat × List Nat) := do
  let st ← okS (flush (bnd b) 1000 (init (bnd b) (fun _ => 0)))
  match flush (bnd b) 1000 (set (bnd b) st 0 1) with
  | .ok st => some (true, st.log, st.dead 1, st.held, st.failed)
  | .error st => some (false, st.log, st.dead 1, st.held, st.failed)
  | .depthExceeded _ => none

-- reactivity.error.effect-boundary: the boundary takes the exception and destroys its content;
-- the flush goes on and the user effect runs.
#guard errScenario true == some (true, [0, 1, 2, 1, 2], true, [], [1])
-- reactivity.error.effect-no-boundary(-ends-flush): the exception ends the flush; the user effect
-- does not run and is held; the effect that threw keeps the dependencies of its failed run and is
-- left out of Theorems H and H' (`failed`).
#guard errScenario false == some (false, [0, 1, 2, 1], false, [2], [1])

/-- reactivity.error.creation: a render effect whose first run throws is destroyed, and the
  exception goes to the boundary of its parent; with no boundary it propagates out of the flush. -/
def errFirst (b : Bool) : Option (Bool × List Nat × Bool) :=
  match flush (bnd b) 1000 (init (bnd b) (fun _ => 1)) with
  | .ok st => some (true, st.log, st.dead 1)
  | .error st => some (false, st.log, st.dead 1)
  | .depthExceeded _ => none

#guard errFirst true == some (true, [0, 1, 2], true)
#guard errFirst false == some (false, [0, 1], true)

/-- A lost update after an exception that a boundary handles (reported as a defect of
  reactivity.inv.no-lost-updates): effect `2`, under a root effect (`1`, as created by
  `$effect.root`) in the content of a boundary (`0`), reads `c` (`src 1`) and, once `c` is set,
  reads `x` (`src 0`) for the first time, writes it and throws. The
  boundary destroys its content but not the root effect, so effect `2` survives; step 8 of
  sec-updatereaction skips the self-invalidation (and `x` had no reaction to mark), so it stays
  clean with a dependency on `x` whose version is not current, and the flush completes: the conclusion of Theorem H' fails for it, which is not
  `held` but is `failed`. -/
def lostAfterError : Graph Nat where
  fn := fun _ => .pure 0
  eff := fun e => match e with
    | 2 => .read (.src 1) (fun c => if c > 0 then .read (.src 0) (fun x => .write 0 (x + 1) .throw) else .done)
    | _ => .done
  nEff := 3
  parent := fun e => if e = 1 then some 0 else if e = 2 then some 1 else none
  kind := fun e => if e = 0 then .block else if e = 1 then .root else .render
  boundary := fun e => e = 0

#guard (do
  let st ← okS (flush lostAfterError 1000 (init lostAfterError (fun _ => 0)))
  let st ← okS (flush lostAfterError 1000 (set lostAfterError st 1 1))
  some (st.dead 2, st.effStatus 2 == .clean, st.src.val 0,
    (st.effDeps 2).map (fun d => curVer st.src st.ds d.sig == d.ver), st.held, st.failed))
  == some (false, true, 1, [true, false], [], [2])

/-- The [[Parent]] of a root effect that survives the destruction of its parent's [[Children]]
  becomes null (step 2.b of sec-destroyeffectchildren), and InvokeErrorBoundary stops there (step
  2.b of sec-invokeerrorboundary). Effect `2`, under a root effect (`1`, an `$effect.root`) in the
  content of a boundary (`0`), throws when `c > 0` (conformance test
  `effect-error-detached-root-propagates`). The boundary takes the first exception and destroys
  its content but not the root effect, whose [[Parent]] becomes null; effect `2` survives, and its
  next exception reaches no boundary and ends the flush. -/
def detached : Graph Nat where
  fn := fun _ => .pure 0
  eff := fun e => match e with
    | 2 => .read (.src 0) (fun c => if c > 0 then .throw else .done)
    | _ => .done
  nEff := 3
  parent := fun e => if e = 1 then some 0 else if e = 2 then some 1 else none
  kind := fun e => if e = 0 then .block else if e = 1 then .root else .user
  boundary := fun e => e = 0

/-- Mount, then `c = 1` and a flush, then `c = 2` and a flush: whether each of the two flushes
  completes (sec-flushbatch, sec-invokeerrorboundary), which effects are destroyed at the end, and
  the runs. -/
def detachedScenario : Option (Bool × Bool × List Bool × List Nat) := do
  let st ← okS (flush detached 1000 (init detached (fun _ => 0)))
  let (ok1, st) := match flush detached 1000 (set detached st 0 1) with
    | .ok st => (true, st) | .error st => (false, st) | .depthExceeded st => (false, st)
  let (ok2, st) := match flush detached 1000 (set detached st 0 2) with
    | .ok st => (true, st) | .error st => (false, st) | .depthExceeded st => (false, st)
  some (ok1, ok2, [st.dead 0, st.dead 1, st.dead 2], st.log)

#guard detachedScenario == some (true, false, [false, false, false], [0, 1, 2, 2, 2])

end SvelteReactivity.Examples
