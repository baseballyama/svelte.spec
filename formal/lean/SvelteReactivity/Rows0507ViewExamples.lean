/-
  Annex D.1, the teardown view of a flush with several batches (sec-annex-d-lean-rows-05-07):
  executable checks of the base machine (`#guard`) for the cases of `Rows0507View.lean`.

  `torn`: the program of the generated tests `torn-view`: `$effect(() => { if (s === 1) s = 2; })`
  and `$effect(() => { s; t; return () => log(s, t); })`, then the event `t = 1; s = 1` and a
  flush. The sources go through `(s, t)` = `(0, 0)` (before the event), `(0, 1)`, `(1, 1)` (after
  the event), and `(2, 1)` (after the first effect, whose write goes to the next batch, step 6 of
  sec-processbatch); the teardown of the second effect, called while the user effects of the batch
  run (step 9), sees `s = 1` (the entry that the next batch recorded, step 3 of
  sec-recordpreviousvalue) and `t = 0` (the entry of the batch of the event), a pair that `(s, t)`
  never had. `commit_view` and `commit_reads` state this mixture; `svelte@5.59.2` logs the same
  pair (spec defect reported with sec-annex-d-lean-rows-05-07). The order of the writes of the
  event matters for the claim: with `s = 1; t = 1` the pair `(1, 0)` exists between the two writes.

  `other`: the batch writes `x`, so the teardown view has an entry for it; the teardown of another
  effect then writes `x` (TeardownWrite removes the entry, sec-teardownwrite), and a teardown
  called after it sees that write, not the value that the batch's write replaced nor a write of its
  own. reactivity.inv.teardown-view and reactivity.effect.teardown-own-writes state "its own
  writes" only; `traversal_view`, `commit_view` and the read theorems state the algorithm (the set
  `W`); `svelte@5.59.2` agrees (spec defect reported with sec-annex-d-lean-rows-05-07).

  The checks read the values through probe sources that the teardown writes, and through the log
  of reads of `flushL` (`Rows0507Reads.lean`).

  Clause references: sec-teardown-view, sec-recordpreviousvalue, sec-teardownwrite,
  sec-processbatch, reactivity.inv.teardown-view.
-/
import SvelteReactivity.Examples
import SvelteReactivity.Rows0507Reads

namespace SvelteReactivity.TView.Examples

open SvelteReactivity SvelteReactivity.Examples

/-- Sources: `s` (0), `t` (1), and two probes (2, 3) into which the teardown of effect 1 writes
  the values it reads. Effect 0: `if (s === 1) s = 2`. Effect 1 reads `s` and `t` and returns a
  teardown that reads `s` and `t`. Both are top-level user effects, in tree order. -/
def torn : Graph Nat where
  fn := fun _ => .pure 0
  eff := fun e => match e with
    | 0 => .read (.src 0) (fun s => if s == 1 then .write 0 2 .done else .done)
    | 1 => .read (.src 0) (fun _ => .read (.src 1) (fun _ => .done))
    | _ => .done
  nEff := 2
  teardown := fun e _ => match e with
    | 1 => some (.read (.src 0) (fun s => .read (.src 1) (fun t => .write 2 s (.write 3 t .done))))
    | _ => none

/-- Mount with `s = t = 0` and flush; the event writes `t = 1`, then `s = 1`. -/
def tornEvent : Option (St Nat) := do
  let st ← okState (flush torn 1000 (init torn (fun _ => 0)))
  pure (set torn (set torn st 1 1) 0 1)

/-- The flush after the event. -/
def tornRun : Option (St Nat) := do
  let st ← tornEvent
  okState (flush torn 1000 st)

-- Before the flush, `(s, t)` is `(1, 1)`.
#guard tornEvent.map (fun st => (st.src.val 0, st.src.val 1)) == some (1, 1)
-- The teardown of effect 1 saw `s = 1`, `t = 0` (probes).
#guard tornRun.map (fun st => (st.src.val 2, st.src.val 3)) == some (1, 0)
-- The log of the reads of every teardown of the flush is exactly `s = 1`, `t = 0`.
#guard tornEvent.map (fun st => ((TView.flushL torn 1000 st).2.map Prod.snd)) == some [1, 0]
-- The sources end with `s = 2`, `t = 1`; effect 1 ran twice, effect 0 three times (mount, the
-- event, and its self-invalidation by its own write).
#guard tornRun.map (fun st => (st.src.val 0, st.src.val 1)) == some (2, 1)
#guard tornRun.map (fun st => (st.log.filter (· == 1)).length) == some 2

/-- Sources: `c` (0), `x` (1), two probes (2, 3). Effect 0 reads `c` and returns a teardown that
  writes `x = 5`; effect 1 reads `c` and `x` and returns a teardown that writes the values of `c`
  and `x` it reads into the probes. -/
def other : Graph Nat where
  fn := fun _ => .pure 0
  eff := fun e => match e with
    | 0 => .read (.src 0) (fun _ => .done)
    | 1 => .read (.src 0) (fun _ => .read (.src 1) (fun _ => .done))
    | _ => .done
  nEff := 2
  teardown := fun e _ => match e with
    | 0 => some (.write 1 5 .done)
    | 1 => some (.read (.src 0) (fun c => .read (.src 1) (fun x => .write 2 c (.write 3 x .done))))
    | _ => none

/-- Mount with `c = x = 0` and flush; the event writes `c = 1`, `x = 1` (so the batch has an entry
  `x ↦ 0`). -/
def otherEvent : Option (St Nat) := do
  let st ← okState (flush other 1000 (init other (fun _ => 0)))
  pure (set other (set other st 0 1) 1 1)

/-- The flush after the event. -/
def otherRun : Option (St Nat) := do
  let st ← otherEvent
  okState (flush other 1000 st)

-- The teardown of effect 1 saw `c = 0` (the value that the batch's write replaced) and `x = 5`
-- (the write of the teardown of effect 0), not `x = 0` (the value that the batch's write replaced).
#guard otherRun.map (fun st => (st.src.val 2, st.src.val 3)) == some (0, 5)
#guard otherEvent.map (fun st => ((TView.flushL other 1000 st).2.map Prod.snd)) == some [0, 5]
-- `x` ends with 5; effect 1 ran twice (mount and the event).
#guard otherRun.map (fun st => (st.src.val 1, (st.log.filter (· == 1)).length)) == some (5, 2)

end SvelteReactivity.TView.Examples
