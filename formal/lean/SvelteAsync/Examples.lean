/-
  Annex D.9 (SvelteAsync): the model on small programs, checked at build time with `#guard`
  (sec-annex-d-async-examples). Values are integers; the request of an async expression reads
  its sources and combines them into one integer.
-/
import SvelteAsync.Machine

namespace SvelteAsync.Examples

open SvelteAsync
open SvelteReactivity (Sig Graph)

/-- A graph without deriveds or effects (sec-annex-d-async-examples). -/
def g0 : Graph Int := { fn := fun _ => .pure 0, eff := fun _ => .done, nEff := 0 }

/-- `<p>{x} {y} {await f(x, y)}</p>` with `x` source 0 and `y` source 1; the request of
  `f(x, y)` is `10 * x + y` (sec-annex-d-async-variants, async.batch.atomic). -/
def torn (v : Variant) : App Int :=
  { g := g0, init := fun _ => 0, nA := 1,
    areq := fun _ => .read (.src 0) (fun x => .read (.src 1) (fun y => .pure (10 * x + y))),
    nodes := [.sig (.src 0), .sig (.src 1), .aexp 0], variant := v }

/-- The run of expression `j` started in batch `b` with sequence number `n` (sec-annex-d-async-examples). -/
def rid (b j n : Nat) : Rid := ⟨b, j, n⟩

/-- Mount, resolve the first run with 0, write `x = 1` (batch 1), then `y = 1` (batch 2), and
  resolve the run of batch 2 (request `0 * 10 + 1`) first (sec-annex-d-async-variants). -/
def tornTrace : List (Event Int) :=
  [.resolve (rid 0 0 0) 0, .update 1 [(0, 1)], .update 2 [(1, 1)], .resolve (rid 2 0 0) 1]

-- Before the update, the root content is not inserted (async.initial.root-waits).
#guard (init (torn .model)).dom = none
#guard (exec (torn .model) (init (torn .model)) [.resolve (rid 0 0 0) 0]).dom =
  some [some 0, some 0, some 0]

-- The model: batch 2 commits alone (async.batch.independent), with `x` still 0: no torn read.
#guard (exec (torn .model) (init (torn .model)) tornTrace).dom = some [some 0, some 1, some 1]
-- Batch 1 was validated again in its new view and runs the expression with x = 1, y = 1.
#guard ((exec (torn .model) (init (torn .model)) tornTrace).bs.map
    (fun b => b.runs.map (fun r => (r.rid, r.req)))) = [[(rid 1 0 1, 11)]]
-- The obsolete run of batch 1 (request 10) changes nothing when it settles; the new one commits.
#guard (exec (torn .model) (init (torn .model)) (tornTrace ++ [.resolve (rid 1 0 0) 10])).dom =
  some [some 0, some 1, some 1]
#guard (exec (torn .model) (init (torn .model))
    (tornTrace ++ [.resolve (rid 1 0 0) 10, .resolve (rid 1 0 1) 11])).dom =
  some [some 1, some 1, some 11]

-- The variant `literal` (CommitBatch step 2 as written, no validation after a commit): batch 1
-- is merged into batch 2 and the DOM shows x = 1 next to the value computed for x = 0.
#guard (exec (torn .literal) (init (torn .literal)) tornTrace).dom = some [some 1, some 1, some 1]

/-- `<p>{n}: {await slow(n)}</p>`, the program of the tests `batch-resolve-in-order` and
  `batch-resolve-out-of-order`, with `other` (source 1) shown too (async.batch.overlap,
  async.batch.supersede). -/
def slow : App Int :=
  { g := g0, init := fun _ => 0, nA := 1,
    areq := fun _ => .read (.src 0) (fun n => .pure n),
    nodes := [.sig (.src 0), .sig (.src 1), .aexp 0] }

/-- Mount, then two overlapping batches that write `n = 1` and `n = 2` (async.batch.overlap). -/
def slowBase : List (Event Int) := [.resolve (rid 0 0 0) 0, .update 1 [(0, 1)], .update 2 [(0, 2)]]

-- async.batch.overlap: the runs settle in order, and each batch is committed in turn.
#guard (exec slow (init slow) (slowBase ++ [.resolve (rid 1 0 0) 1])).dom = some [some 1, some 0, some 1]
#guard (exec slow (init slow) (slowBase ++ [.resolve (rid 1 0 0) 1, .resolve (rid 2 0 0) 2])).dom =
  some [some 2, some 0, some 2]
-- async.batch.supersede: the later run settles first; batch 2 is merged into batch 1 and
-- committed; the obsolete run of batch 1 is ignored.
#guard (exec slow (init slow) (slowBase ++ [.resolve (rid 2 0 0) 2])).dom = some [some 2, some 0, some 2]
#guard (exec slow (init slow) (slowBase ++ [.resolve (rid 2 0 0) 2, .resolve (rid 1 0 0) 1])).dom =
  some [some 2, some 0, some 2]
#guard (exec slow (init slow) (slowBase ++ [.resolve (rid 2 0 0) 2])).log.contains (.commit [1, 2])

-- async.settled.merged and batch-supersede-merged-writes-kept: the writes of the earlier batch
-- (`other = 1`) are committed with the later one.
#guard (exec slow (init slow)
    [.resolve (rid 0 0 0) 0, .update 1 [(0, 1), (1, 1)], .update 2 [(0, 2)], .resolve (rid 2 0 0) 2]).dom =
  some [some 2, some 1, some 2]

-- async.batch.wait: while batch 1 is pending, its write to `n` is not shown.
#guard (exec slow (init slow) [.resolve (rid 0 0 0) 0, .update 1 [(0, 1)]]).dom = some [some 0, some 0, some 0]
-- async.batch.independent: a write that no async expression reads commits at once.
#guard (exec slow (init slow) [.resolve (rid 0 0 0) 0, .update 1 [(0, 1)], .update 2 [(1, 5)]]).dom =
  some [some 0, some 5, some 0]
-- async.effect-pending.count
#guard pendingCount (exec slow (init slow) slowBase) = 2

-- Forks (sec-async-fork): `fork(() => n = 5)` evaluates `slow(5)` without showing anything.
/-- Mount, then `fork(() => n = 5)` (sec-fork). -/
def forkBase : List (Event Int) := [.resolve (rid 0 0 0) 0, .fork 1 [(0, 5)]]
#guard (exec slow (init slow) forkBase).dom = some [some 0, some 0, some 0]
#guard pendingCount (exec slow (init slow) forkBase) = 1
-- async.fork.speculative: even when its work has settled, a fork is not applied.
#guard (exec slow (init slow) (forkBase ++ [.resolve (rid 1 0 0) 5])).dom = some [some 0, some 0, some 0]
-- async.fork.commit: committing a settled fork applies it at once.
#guard (exec slow (init slow) (forkBase ++ [.resolve (rid 1 0 0) 5, .commitFork 1])).dom =
  some [some 5, some 0, some 5]
-- Committing a pending fork applies it when its work settles.
#guard (exec slow (init slow) (forkBase ++ [.commitFork 1])).dom = some [some 0, some 0, some 0]
#guard (exec slow (init slow) (forkBase ++ [.commitFork 1, .resolve (rid 1 0 0) 5])).dom =
  some [some 5, some 0, some 5]
-- async.fork.discard: after `discard()`, nothing of the fork is left.
#guard (exec slow (init slow) (forkBase ++ [.discard 1, .resolve (rid 1 0 0) 5])).dom =
  some [some 0, some 0, some 0]
#guard pendingCount (exec slow (init slow) (forkBase ++ [.discard 1])) = 0
-- async.fork.commit-superseded: a later batch writes `n` and commits; the fork's write is replaced
-- by the later one in its view (`latest`), so the fork evaluates `slow(1)` again; committing the
-- fork then applies nothing: its batch commits when that run settles, and the DOM is unchanged.
/-- A fork superseded by a later batch that writes the same source and commits
  (async.fork.commit-superseded). -/
def superseded : List (Event Int) := forkBase ++ [.update 2 [(0, 1)], .resolve (rid 2 0 0) 1]
#guard (exec slow (init slow) superseded).dom = some [some 1, some 0, some 1]
#guard ((exec slow (init slow) superseded).bs.map (fun b => b.runs.map (fun r => (r.rid, r.req)))) =
  [[(rid 1 0 1, 1)]]
#guard (exec slow (init slow) (superseded ++ [.commitFork 1])).dom = some [some 1, some 0, some 1]
#guard (exec slow (init slow) (superseded ++ [.commitFork 1, .resolve (rid 1 0 1) 1])).dom =
  some [some 1, some 0, some 1]
#guard (exec slow (init slow) (superseded ++ [.commitFork 1, .resolve (rid 1 0 1) 1])).log.contains
  (.commit [1])

-- A batch that writes `other` only, which no async expression reads, commits at once even while a
-- fork and another batch are pending (async.batch.independent).
#guard (exec slow (init slow) (forkBase ++ [.update 2 [(0, 1)], .update 3 [(1, 7)]])).dom =
  some [some 0, some 7, some 0]

/-- `<p>{x} {z} {await f(x)} {await g(z)}</p>` with `x` source 0 and `z` source 1 (sec-async-commit:
  a batch re-evaluates only the reactions that depend on its own writes). -/
def two : App Int :=
  { g := g0, init := fun _ => 0, nA := 2,
    areq := fun j => if j = 0 then .read (.src 0) (fun x => .pure x) else .read (.src 1) (fun z => .pure z),
    nodes := [.sig (.src 0), .sig (.src 1), .aexp 0, .aexp 1] }

/-- Mount, then a batch that writes `x = 1, z = 1` and stays pending (sec-async-commit). -/
def twoBase : List (Event Int) :=
  [.resolve (rid 0 0 0) 0, .resolve (rid 0 1 1) 0, .update 1 [(0, 1), (1, 1)]]

-- Batch 2 writes `x = 2` while batch 1 (`x = 1, z = 1`) is pending. Its view includes `z = 1`, but
-- `g(z)` does not depend on its writes: it runs `f(2)` only, not `g(1)` again.
#guard ((exec two (init two) (twoBase ++ [.update 2 [(0, 2)]])).bs.map
    (fun b => b.runs.map (fun r => (r.rid, r.req)))) = [[(rid 1 0 0, 1), (rid 1 1 1, 1)], [(rid 2 0 0, 2)]]
#guard pendingCount (exec two (init two) (twoBase ++ [.update 2 [(0, 2)]])) = 3
-- The same for a fork: `fork(() => x = 5)` runs `f(5)` only.
#guard ((exec two (init two) (twoBase ++ [.fork 2 [(0, 5)]])).bs.map
    (fun b => b.runs.map (fun r => (r.rid, r.req)))) = [[(rid 1 0 0, 1), (rid 1 1 1, 1)], [(rid 2 0 0, 5)]]
-- A batch that writes only `x`, when no async expression reads `x`, has no run of its own: it is
-- merged at once into the pending batch 1 and committed with it (async.batch.independent does not
-- hold for it, sec-annex-d-async-variants).
/-- `<p>{x} {z} {await g(z)}</p>`: no async expression reads `x` (async.batch.independent,
  sec-annex-d-async-variants). -/
def oneY : App Int := { two with nA := 1, areq := fun _ => .read (.src 1) (fun z => .pure z),
                                 nodes := [.sig (.src 0), .sig (.src 1), .aexp 0] }
#guard pendingCount (exec oneY (init oneY)
    [.resolve (rid 0 0 0) 0, .update 1 [(0, 1), (1, 1)], .update 2 [(0, 2)]]) = 1
#guard (exec oneY (init oneY)
    [.resolve (rid 0 0 0) 0, .update 1 [(0, 1), (1, 1)], .update 2 [(0, 2)]]).dom = some [some 0, some 0, some 0]
#guard (exec oneY (init oneY)
    [.resolve (rid 0 0 0) 0, .update 1 [(0, 1), (1, 1)], .update 2 [(0, 2)], .resolve (rid 1 0 0) 1]).dom =
  some [some 2, some 1, some 1]

/-- `<p>{b} {await q(d)}</p>` with `d = $derived(a ? b + 1 : 0)`: the dependency of `d` on `b`
  exists only in a view where `a` is truthy (sec-annex-d-async-tests). -/
def leak : App Int :=
  { g := { fn := fun _ => .read (.src 0) (fun a => if a ≠ 0 then .read (.src 1) (fun b => .pure (b + 1))
                                                     else .pure 0),
           eff := fun _ => .done, nEff := 0 },
    init := fun _ => 0, nA := 1,
    areq := fun _ => .read (.der 0) (fun d => .pure d),
    nodes := [.sig (.src 1), .aexp 0] }

-- `a = 1` (batch 1) is pending; `b = 5` (batch 2) changes nothing that `q(d)` reads in its view, so
-- it commits at once. The reference implementation evaluates `q(0)` again in batch 2 and shows
-- `b = 5` only when that promise settles.
#guard (exec leak (init leak) [.resolve (rid 0 0 0) 0, .update 1 [(0, 1)], .update 2 [(1, 5)]]).dom =
  some [some 5, some 0]

end SvelteAsync.Examples
