---
id: sec-annex-d-async
title: Lean model of asynchronous reactivity
---

The library `SvelteAsync` of the Lean project in `formal/lean` ([[ref:sec-annex-d-core]]) models the client side of chapter 08 ([[ref:sec-async]]) on top of the reactivity model of [[ref:sec-annex-d-lean]]: batches and their views, async expressions and their runs ([[ref:sec-createasyncexpression]], [[ref:sec-settlerun]]), the commit of batches ([[ref:sec-commitbatch]]), `$effect.pending()` in the root boundary ([[ref:sec-async-effect-pending]]), abort signals as events ([[ref:sec-async-abort-signal]]) and `fork()` ([[ref:sec-async-fork]]). It proves, for every value type, every program and every order in which promises settle, that the DOM never shows a torn state, that a batch is applied at once, that no update is lost once every promise has settled, and that a fork that is not committed has no observable effect. An executable, `svelte-model async`, runs the model, and a generator produces conformance tests from it. Like the rest of this annex, this clause is informative and adds no requirement.

## Files {#sec-annex-d-async-files}

| File | Content |
|---|---|
| `SvelteAsync/Basic.lean` | programs (`App`), writes, runs, committed values, batches, the state, views (`view`, `ownView`, `folded`, `earlierInter`), the rendering of the template ([[ref:sec-annex-d-async-model]]) |
| `SvelteAsync/Machine.lean` | the operations: validation (`startJ`, `revalJ`, `revalB`, `revalAll`), commit and merge (`commitB`, `mergeSt`, `nearest`, `advance`), the settlement loop (`stab`, `settle`), inputs (`pre`, `step`), mounting (`init`), reachable states (`Reach`) ([[ref:sec-annex-d-async-operations]]) |
| `SvelteAsync/Lemmas.lean` | lemmas on consistency (`cons`), `latest`, the current run of an expression, and what validation establishes (`okJ`, `revalB_spec`) |
| `SvelteAsync/Invariants.lean` | the invariants of reachable states (`Base`, `Valid`, `NoReady`) and their preservation (`reach_inv`) ([[ref:sec-annex-d-async-invariants]]) |
| `SvelteAsync/Theorems.lean` | the theorems on batches ([[ref:sec-annex-d-async-theorems]]) |
| `SvelteAsync/Fork.lean` | the simulation `Rel` between a state with a fork and the state without it, and the theorems on forks and `$effect.pending()` |
| `SvelteAsync/Examples.lean` | `#guard` checks of the model on small programs, including the counterexample of the variant `literal` ([[ref:sec-annex-d-async-examples]]) |
| `SvelteAsync/Exe.lean` | the subcommand `async` ([[ref:sec-annex-d-async-executable]]) |
| `SvelteAsync/Axioms.lean` | the axiom audit: a `#guard_msgs` for each of the 106 theorems |
| `tools/gen-lean-async-tests.js` | the test generator ([[ref:sec-annex-d-async-tests]]) |
| `tools/lean-async-run.lean` | a front end for `async` used by the generator when `svelte-model` is not built |
| `tests/suite/90-formal-async/` | the generated tests |

Every definition cites, in its documentation comment, the clause ids and requirement ids it models; helpers that model no requirement of their own cite the clause of this annex they belong to. `SvelteAsync` imports `SvelteCore` (for the command registry) and `SvelteReactivity.Basic` (programs and the meaning of deriveds), and changes neither.

## The model {#sec-annex-d-async-model}

**Values and programs.** The value type `V` is a parameter. A component (`App V`) has the deriveds of a reactivity graph (`SvelteReactivity.Graph`), the initial values of its sources, async expressions `0 .. nA - 1` and a template, a list of expression tags that show a signal or an async expression. An async expression `await f(args)` is represented by its *request*, a program `SvelteReactivity.Prog V` that reads signals and computes the input of the asynchronous operation; the signals it reads are its dependencies ([[ref:sec-async-dependency-tracking]]). The outcome of the operation is not a function of the program: it is an input of the machine (`resolve r v`), so every theorem holds for every outcome and every order of settlement. The value of a derived for given source values is `SvelteReactivity.trueVal`, the meaning that [[ref:sec-annex-d-lean]] proves the reactivity machine computes. JavaScript is never an axiom: the value type, the functions of deriveds and the requests are arbitrary.

**Batches and runs.** A batch has an id (its creation time), its writes (at most one per source), whether it is a fork, and its current run of each async expression it has run. A run records its request and the values its request read, and its outcome once it has settled. The committed state is a list of committed writes and, for each async expression, its committed value with the run that produced it. The DOM is `none` until the root content is inserted, then the rendering of the committed state ([[ref:async.initial.root-waits]]).

**Views.** The view of a batch is its own writes over the writes of the earlier batches that are not forks and write a source it writes, over the committed writes (`view`). Writes are ordered by the ids of their batches, whatever the order of commits (`latest`): the write of a later batch replaces the write of an earlier one, which is also how a committed fork's write is replaced by a later batch's ([[ref:async.fork.commit-order]]). This is the view of [[ref:sec-async-batch-view]], which was corrected to include the earlier batches that write a common source, as the reference implementation does ([[ref:async.batch.view]]). Only writes of sources count for the overlap; the values that runs record are not writes in the model, one of the choices that [[ref:sec-annex-e-async]] leaves open. Where a source is written both by an included batch and by an earlier batch that is not included, the model gives it the value of the included batch; the specification leaves that value implementation-defined. The *own view* of a batch is its own writes over the committed writes (`ownView`). It decides which expressions a batch re-evaluates; the view decides the values they read.

## Operations {#sec-annex-d-async-operations}

- **Validation** (`revalB`). For every async expression, a batch keeps its current run if the values its request read are those of its view; otherwise the run is obsolete (its abort signal is aborted, [[ref:async.abort.rerun]]) and a new run is started in the view. A batch without a run of the expression starts one only if the committed value was not computed from the values of its own view, that is, only if the expression depends on a change made by the batch ([[ref:sec-async-commit]], [[ref:sec-createasyncexpression]]); the new run reads the values of the view. So a batch that writes `x` while an earlier pending batch writes `x` and `z` does not run `g(z)` again (`two` in `Examples.lean`), as in the reference implementation. A new run in a batch that is not a fork aborts the signal of the committed evaluation; a run in a fork does not ([[ref:async.abort.fork-speculative]]).
- **Commit** (`commitB`). A batch that is not a fork and has no pending run is committed: its writes and the outcomes of its runs become the committed state, the DOM is rendered again, and the `settled()` promises of the batches merged into it resolve (an event `commit ids` in the log) ([[ref:sec-commitbatch]], steps 6 to 8).
- **Merge** (`advance`). A batch without pending work that writes a source written by an earlier batch that is not a fork is merged into the nearest such batch instead of being committed: the earlier batch takes its writes and its runs, which replace its own runs of the same expressions ([[ref:sec-commitbatch]], step 5, [[ref:sec-mergebatch]], [[ref:async.batch.merge]], [[ref:async.batch.supersede]], [[ref:async.settled.merged]]).
- **Settlement** (`settle`). After every input, every batch is validated in its view, then batches without pending work are committed or merged, one at a time, validating every batch again after each ([[ref:sec-settlerun]], step 5, [[ref:sec-commitbatch]], steps 1 and 9, [[ref:async.batch.rebase]]).
- **Inputs** (`step`): an update (a new batch, [[ref:sec-async-commit]]); `fork(() => writes)` (a new batch marked as a fork, [[ref:sec-fork]]); `commit()` of a fork (the batch stops being a fork and is committed when it has no pending work, and the committed evaluations its runs replace are aborted, [[ref:async.fork.commit]], [[ref:async.abort.fork-commit]]); `discard()` (the batch is removed and the signals of its runs are aborted, [[ref:async.fork.discard]], [[ref:async.abort.fork-discard]]); and the settlement of the promise of a run (ignored if the run is not pending in a batch, [[ref:sec-settlerun]], step 2).
- **`$effect.pending()`** (`pendingCount`) is the number of pending runs of all batches, forks included ([[ref:async.effect-pending.count]], for content in the root boundary).

### Variants {#sec-annex-d-async-variants}

The model runs one of two variants of CommitBatch, and every theorem assumes the first.

- **`model`** is [[ref:sec-commitbatch]] as corrected after this model was written: when a batch commits, every other batch is validated again in its new view, which includes the committed writes (step 9); and a batch whose work is done is merged into the nearest earlier batch that writes a source it writes (step 5), which commits it only with its own changes, once all of its work is done, including work that does not depend on the merged batch's writes ([[ref:async.batch.merge]], [[ref:async.batch.supersede]], [[ref:async.fork.commit]]; `oneY` in `Examples.lean`). Step 3 is not modelled: a run of the model never requests an abort signal in the sense of [[ref:sec-getabortsignal]], so a later batch never replaces the run of an earlier batch before it is merged into it, and the model covers the programs in which no evaluation requests a signal ([[ref:async.batch.overlap]]). The abort events of its log are not those of [[ref:async.abort.rerun]] (see [[ref:sec-annex-d-async-not-proved]]).
- **`literal`** is the step 2 that [[ref:sec-commitbatch]] had before the correction (the earlier batches whose runs a batch made obsolete were merged into it), with the abort rule that [[ref:async.abort.rerun]] had then (a run of an earlier batch is obsolete as soon as a later batch runs the same expression) and no validation of the other batches after a commit. It exists for the counterexample below, which led to the correction.

For `<p>{x} {y} {await f(x, y)}</p>`, a batch that writes `x = 1`, then a batch that writes `y = 1` whose run settles first: in the variant `literal`, the first batch's run is obsolete, the first batch is merged into the second, and the DOM shows `x = 1` next to the value computed for `x = 0` (`Examples.lean`). This violates [[ref:async.batch.atomic]]. In the variant `model`, the second batch commits alone (`0 1 f(0, 1)`), and the first one runs `f(1, 1)` in its new view; the reference implementation does the same (the test `scenario-torn`), and the corrected specification requires it ([[ref:async.batch.independent]], [[ref:async.batch.rebase]], test `08-async/batch-independent-same-expression`).

## Invariants {#sec-annex-d-async-invariants}

`reach_inv` proves that every reachable state satisfies `Base` (every run and every committed value recorded its request and the values it read with some oracle; every committed value read the committed source values; the DOM is not inserted or shows the committed state; once inserted, every async expression has a committed value; batch ids are distinct and below the clock; every committed write was made, and every write made is committed, pending in a batch that is not a fork, or replaced by a later write to the same source), `Valid` (the current runs of every batch read the values of its view, and for every other expression the committed value read the values of its own view) and `NoReady` (no batch that is not a fork is without pending work).

## Theorems {#sec-annex-d-async-theorems}

Every theorem holds for every value type `V` with decidable equality and a default value (`Inhabited`, used for the values of signals that no program reads), every component `A` (deriveds, requests, template) in the variant `model`, and every list of inputs, including every order in which promises settle and every outcome.

**No torn reads** ([[ref:async.batch.atomic]], [[ref:async.batch.wait]], [[ref:async.batch.commit]]). In every reachable state the DOM is not inserted or shows the committed state, and every committed value of an async expression was computed by a run whose request read the committed values of the signals it read, so its request is the request evaluated on the committed source values:

```lean
theorem no_torn_reads (A : App V) (hA : A.variant = .model) {st : St V} (h : Reach A st) :
    (st.dom = none ∨ st.dom = some (renderWith A (sigma A st) st.shown)) ∧
    ∀ j c, st.shown j = some c →
      j < A.nA ∧ (∀ p ∈ c.deps, ov A (sigma A st) p.1 = p.2) ∧
        c.req = (A.areq j).eval (ov A (sigma A st))
```

**Updates wait for their batch, and are applied at once** ([[ref:async.batch.wait]], [[ref:async.batch.effects]], [[ref:async.batch.atomic]]). An input that commits no batch changes neither the committed state nor the DOM (for every state and both variants); an input that changes the DOM commits a batch, and the DOM then shows the whole committed state:

```lean
theorem step_wait (A : App V) (st : St V) (e : Event V) :
    ∃ ext, (step A st e).log = st.log ++ ext ∧
      ((∀ ids, Ev.commit ids ∉ ext) →
        (step A st e).done = st.done ∧ (step A st e).shown = st.shown ∧ (step A st e).dom = st.dom)

theorem batch_atomic (A : App V) (hA : A.variant = .model) {st : St V} (h : Reach A st) (e : Event V)
    (hd : (step A st e).dom ≠ st.dom) :
    (∃ ext ids, (step A st e).log = st.log ++ ext ∧ Ev.commit ids ∈ ext) ∧
      (step A st e).dom = some (renderWith A (sigma A (step A st e)) (step A st e).shown)
```

**The root content waits** ([[ref:async.initial.root-waits]]): `root_waits` proves that once the DOM is inserted, every async expression has a committed value.

**No batch is left without pending work** ([[ref:sec-settlerun]], step 5): `pending_or_committed` proves that every batch of a reachable state that is not a fork has a pending run. A batch whose work is done has therefore been committed or merged into an earlier batch. This is [[ref:async.batch.commit]] only for a batch that is not merged; a merged batch waits for the earlier batch ([[ref:sec-annex-d-async-variants]]).

**No lost updates** ([[ref:async.batch.commit]], [[ref:async.batch.supersede]], [[ref:async.fork.commit-order]]). When every run has settled, every batch that is not a fork has been committed, and the value of every source is the value of the latest write to it (by batch creation time) among the writes of updates and committed forks, whatever the order in which the promises settled. That the latest write wins is the definition of `latest`, which the model uses to read the committed writes; what the theorem proves is that no write is missing from the committed writes and that no batch is left. It says nothing about the intermediate states of [[ref:async.batch.overlap]], which only `Examples.lean` checks:

```lean
theorem no_lost_updates (A : App V) (hA : A.variant = .model) {st : St V} (h : Reach A st)
    (hset : ∀ b ∈ st.bs, ∀ r ∈ b.runs, r.out.isSome = true) :
    (∀ b ∈ st.bs, b.fork = true) ∧ ∀ i,
      ((∀ w ∈ st.hist, w.src ≠ i) ∧ sigma A st i = A.init i) ∨
      (∃ w ∈ st.hist, w.src = i ∧ sigma A st i = w.val ∧ ∀ w' ∈ st.hist, w'.src = i → w'.bid ≤ w.bid)
```

**Obsolete outcomes are ignored** ([[ref:async.expr.destroyed]], [[ref:async.batch.supersede]], [[ref:async.abort.discard-outcome]]): `obsolete_ignored` proves that in a reachable state, the settlement of a promise whose run is not pending in a batch leaves the state unchanged.

**A fork is speculative, and discarding it has no observable effect** ([[ref:async.fork.speculative]], [[ref:async.fork.reverted]], [[ref:async.fork.discard]]). `Avoids t e` holds for the inputs that neither commit nor discard the fork created at time `t` and create their batches after it. A fork changes nothing that the same inputs change without it, and after `discard()` the state is the state of the same inputs without the fork, except for the log of abort signals and the clock:

```lean
theorem fork_speculative (A : App V) (hA : A.variant = .model) {st : St V} (h : Reach A st)
    {t : Nat} (ht : st.clock ≤ t) (ws : List (Nat × V)) (es : List (Event V))
    (hes : ∀ e ∈ es, Avoids t e) :
    let sf := exec A st (.fork t ws :: es)
    let sn := exec A st es
    sf.done = sn.done ∧ sf.shown = sn.shown ∧ sf.dom = sn.dom ∧ sf.hist = sn.hist ∧
      sf.bs.filter (fun b => decide (b.id ≠ t)) = sn.bs

theorem fork_discard (A : App V) (hA : A.variant = .model) {st : St V} (h : Reach A st)
    {t : Nat} (ht : st.clock ≤ t) (ws : List (Nat × V)) (es : List (Event V))
    (hes : ∀ e ∈ es, Avoids t e) :
    let sf := exec A st (.fork t ws :: es ++ [.discard t])
    let sn := exec A st es
    sf.done = sn.done ∧ sf.shown = sn.shown ∧ sf.dom = sn.dom ∧ sf.hist = sn.hist ∧ sf.bs = sn.bs
```

The proof is a simulation (`Rel`): the other batches never read a fork's writes (a fork is excluded from every view, from merges and from commits), so every operation maps related states to related states.

**Abort signals and `$effect.pending()`.** `discard_aborts` proves that `discard()` aborts the signal of every run of the fork ([[ref:async.abort.fork-discard]]); `effect_pending_zero` proves that in a reachable state, when `$effect.pending()` in the root boundary is `0`, every batch that is not a fork has been committed (equivalently, the count is positive while such a batch is not committed; it can also be positive because of the runs of forks) ([[ref:async.effect-pending.count]]).

### Not proved {#sec-annex-d-async-not-proved}

- **Progress.** No theorem says that a batch is committed in a bounded number of inputs; `no_lost_updates` assumes that every run has settled. A batch whose run never settles is never committed, as in the specification.
- **The variant `literal`.** The theorems are about the variant `model`. For CommitBatch as it was written before the correction, `Examples.lean` shows a torn read ([[ref:sec-annex-d-async-variants]]).
- **Agreement with the reference beyond the properties.** The theorems state properties that the specification requires; the order in which the model commits batches is one of the orders that satisfy them. The reference implementation decides when a pending batch is validated again by other rules (it re-validates a batch when it is processed, after a commit or a merge, and it tracks dependencies in one graph shared by all views), and the DOM after a given input differs from the model's in 24 of 320 generated programs ([[ref:sec-annex-d-async-tests]]). In every generated program, both satisfy the properties and end in the same state.
- **Overlapping batches.** No theorem states [[ref:async.batch.overlap]] (each intermediate state is shown); `Examples.lean` checks it on one program.
- **Merged batches.** No theorem states when a merged batch is committed; it waits for the batch it was merged into ([[ref:sec-annex-d-async-variants]]).
- **Abort signals.** Only the abort of the runs of a discarded fork is proved; the other abort events of the log are not related to [[ref:async.abort.rerun]] by a theorem.

## Examples {#sec-annex-d-async-examples}

`Examples.lean` checks with `#guard`: the root content waits for the first runs; the counterexample of the variant `literal` and the behavior of the variant `model` on the same inputs; overlapping batches that settle in order and out of order (the programs of `batch-resolve-in-order` and `batch-resolve-out-of-order`), including the writes of a merged batch; an independent batch; a batch that re-evaluates only the expressions that depend on its own writes, also in a fork, and a batch without async work of its own that is merged into a pending batch (`two`, `oneY`); `$effect.pending()`; forks that are created, committed while pending or settled, discarded, and superseded by a later batch ([[ref:async.fork.commit-superseded]]); and a derived whose dependency on a source exists only in one view (`leak`, [[ref:sec-annex-d-async-tests]]).

## The executable {#sec-annex-d-async-executable}

`svelte-model async` reads an object (or an array of objects) with `sources` (initial integer values), `deriveds` and `asyncs` (expressions: `{"src": i}`, `{"der": k}`, `{"lit": n}`, `{"add": [a, b]}`, `{"ite": [c, a, b]}`, which read signals in JavaScript evaluation order and only in the branch taken), `nodes` (`{"src": i}`, `{"der": k}`, `{"async": j}`), `inputs` and optionally `variant`. An input is `{"update": [[i, v], ...]}`, `{"fork": [[i, v], ...]}`, `{"commit": t}`, `{"discard": t}` (the fork created by the input at position `t - 1`), `{"resolve": [j, request, v]}` (every pending run of expression `j` with that request settles with `v`), or `{"pick": k}` (the `k`-th pending run, modulo their number, and every other pending run with the same expression and request, settle with `1000 * (j + 1) + request`). It writes, after mounting and after each input, the DOM (`null` before the root content is inserted), `pending` (`$effect.pending()`), the pending runs as `[expression, request]`, the ids of the committed batches, and for a `pick` the run it resolved.

## Generated tests {#sec-annex-d-async-tests}

`node tools/gen-lean-async-tests.js` writes into `tests/suite/90-formal-async/` (kind `runtime`, mode `client`, `experimental.async`):

- 9 **scenarios** (`scenario-*`), the programs of `Examples.lean`: torn reads, overlapping batches, superseding batches with merged writes, three batches, an independent batch, forks committed after or before their work settles, a discarded fork, a superseded fork. Each asserts the paragraph after every input.
- 60 **random programs** (`gen-01-*`, `--seed`, `--count`): two or three sources, up to two deriveds (sums, constants and conditionals), one to three async expressions `{await q(j, request)}` whose promises the test resolves, and 6 to 13 random inputs (updates, forks, commits and discards, resolutions), followed by resolutions until the model has no pending run.

Each test mounts the component and checks the properties that the theorems prove: the paragraph is absent until the runs of the mount settle ([[ref:async.initial.root-waits]]); after every input, every derived and every async value shown is the one computed from the source values shown (no torn reads, [[ref:async.batch.atomic]], [[ref:async.batch.wait]]); creating or discarding a fork leaves the paragraph unchanged ([[ref:async.fork.speculative]], [[ref:async.fork.discard]]); then it settles every promise that is still pending in the implementation and checks the final paragraph of the model ([[ref:async.batch.commit]], [[ref:async.fork.commit]]; [[ref:async.fork.commit-order]] is listed only when an update after a committed fork writes a source the fork writes). The test reads the paragraph after two `tick()`s; how many microtasks the implementation needs to settle is tuned to the reference implementation, not specified. Neither the order of the calls of `q` nor the number of runs is asserted. With `--exact`, the random tests also assert the paragraph after every input; those assertions are not requirements of the specification ([[ref:sec-annex-d-async-variants]]).

Against svelte 5.59.2, the 69 tests pass. 1,000 further random programs (seeds 9 to 13) also pass. With `--exact`, 296 of 320 random programs (seeds 5 to 8) pass: the others commit a batch at a different input than the model (no torn read, fork or final-state assertion fails), for the reasons listed in [[ref:sec-annex-d-async-not-proved]]. 19 of the 24 have a conditional expression, whose dependencies differ between views; in the others, the model merges batches in a chain (a batch into an earlier one, which then has no pending work and is merged into a still earlier one) at one input, where the reference implementation commits the earliest batch with its own runs and merges the later ones when it processes them. One of them is a dependency that exists only in another batch's view: for `d = $derived(a ? b + 1 : 0)` and `<p>{b} {await q(d)}</p>`, after `a = 1` (pending) and then `b = 5`, the model commits `b = 5` at once, since `q(d)` reads nothing that changed in the view of the second batch; the reference evaluates `q(0)` again in the second batch and shows `b = 5` only when that promise settles (`leak` in `Examples.lean`). The specification leaves this re-evaluation implementation-defined ([[ref:sec-annex-e-async]]), so both behaviors conform.

## Simplifications {#sec-annex-d-async-simplifications}

- **One boundary.** All content is in the root boundary: `svelte:boundary`, `pending` snippets, deferred effects and the count of `$effect.pending()` per boundary ([[ref:sec-async-pending]]) are not modelled, and neither are error boundaries and rejections ([[ref:async.error.boundary]]); every promise fulfills.
- **Flat template.** The template is a list of expression tags. Blocks, new content created by a batch ([[ref:async.batch.new-content]]), untaken branches ([[ref:async.expr.untaken-branch]]), `{#await}` with a suspending expression ([[ref:async.expr.await-block]]), attributes and components are not modelled.
- **Scripts.** Top-level `await` in the instance script, script steps and async deriveds declared in scripts ([[ref:sec-async-script]], [[ref:sec-async-derived]]) are not modelled. `$state.eager`, `settled()` (only its event in the log) and the `await_waterfall` and `await_reactivity_loss` warnings are not modelled.
- **No chained `await`.** The value of an async expression is only shown: no derived and no other async expression reads it. The no-torn-reads theorem therefore covers async values computed from sources and deriveds, not values computed from other async values.
- **Effects.** `$effect` and `$effect.pre` are not modelled; [[ref:async.batch.effects]] follows from `step_wait` only in that nothing of a batch is applied before it commits. The ordering of effects in async mode ([[ref:sec-async-order]]) is not modelled.
- **Batches.** Each update is one batch with its writes; writes inside effects, `flushSync()`, `tick()` and microtask timing are not modelled. Every input is followed by a complete validation and settlement, where the reference implementation validates a pending batch only when it processes it.
- **Dependencies.** A run's dependencies are the signals its request reads in the view of its batch, and whether a batch re-evaluates an expression is decided by the dependencies of its committed value in the batch's own view; the dependency graph of the reference implementation, shared by all views, is not modelled ([[ref:sec-annex-d-async-tests]]). The model follows the reference implementation only where the tests above show it. Equality of values is decidable equality of `V`, not the equality of deriveds of [[ref:sec-derived]].
- **Abort signals** are events of the log, not `AbortSignal` objects; `getAbortSignal()` and its errors are not modelled.
- **`fork()`.** Its errors (`fork_timing`, `experimental_async_required`, `fork_discarded`), a throwing `fn`, the promise of `commit()` and committing a fork twice are not modelled. A `commit()` or `discard()` of a fork that is not pending is ignored.
- **Server and hydration.** Asynchronous server rendering and hydration ([[ref:sec-async-server]]) are not modelled.
- **Executable.** Values are integers and expressions are those of the executable's small language; the theorems do not use this instance.
