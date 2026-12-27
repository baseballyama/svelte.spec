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

These are the simplifications of the base model. The extended model ([[ref:sec-annex-d-async-full]]) lifts several of them (async deriveds, script steps, boundaries with `pending` snippets, nested templates, chained `await`s, `getAbortSignal()` with the immediate merge, server rendering and hydration) and lists its own in [[ref:sec-annex-d-async-full-simplifications]].

- **One boundary.** All content is in the root boundary: `svelte:boundary`, `pending` snippets, deferred effects and the count of `$effect.pending()` per boundary ([[ref:sec-async-pending]]) are not modelled, and neither are error boundaries and rejections ([[ref:async.error.boundary]]); every promise fulfills.
- **Flat template.** The template is a list of expression tags. Blocks, new content created by a batch ([[ref:async.batch.new-content]]), untaken branches ([[ref:async.expr.untaken-branch]]), `{#await}` with a suspending expression ([[ref:async.expr.await-block]]), attributes and components are not modelled.
- **Scripts.** Top-level `await` in the instance script, script steps and async deriveds declared in scripts ([[ref:sec-async-script]], [[ref:sec-async-derived]]) are not modelled. `$state.eager` and `settled()` (only its event in the log) are not modelled. The warnings `await_waterfall` and `await_reactivity_loss` are modelled only in [[ref:sec-annex-d-async-pkg-08-async-04]].
- **No chained `await`.** The value of an async expression is only shown: no derived and no other async expression reads it. The no-torn-reads theorem therefore covers async values computed from sources and deriveds, not values computed from other async values.
- **Effects.** `$effect` and `$effect.pre` are not modelled; [[ref:async.batch.effects]] follows from `step_wait` only in that nothing of a batch is applied before it commits. The ordering of effects in async mode ([[ref:sec-async-order]]) is not modelled.
- **Batches.** Each update is one batch with its writes; writes inside effects, `flushSync()`, `tick()` and microtask timing are not modelled. Every input is followed by a complete validation and settlement, where the reference implementation validates a pending batch only when it processes it.
- **Dependencies.** A run's dependencies are the signals its request reads in the view of its batch, and whether a batch re-evaluates an expression is decided by the dependencies of its committed value in the batch's own view; the dependency graph of the reference implementation, shared by all views, is not modelled ([[ref:sec-annex-d-async-tests]]). The model follows the reference implementation only where the tests above show it. Equality of values is decidable equality of `V`, not the equality of deriveds of [[ref:sec-derived]].
- **Abort signals** are events of the log, not `AbortSignal` objects; `getAbortSignal()` and its errors are not modelled.
- **`fork()`.** Its errors (`fork_timing`, `experimental_async_required`, `fork_discarded`; see [[ref:sec-annex-d-async-pkg-08-async-05]] and [[ref:sec-annex-d-async-pkg-92-annex-c-diagnostics-06]]), a throwing `fn`, the promise of `commit()` and committing a fork twice are not modelled. A `commit()` or `discard()` of a fork that is not pending is ignored.
- **Server and hydration.** Asynchronous server rendering and hydration ([[ref:sec-async-server]]) are not modelled.
- **Executable.** Values are integers and expressions are those of the executable's small language; the theorems do not use this instance.

## The extended model {#sec-annex-d-async-full}

The files `SvelteAsync/Full*.lean` add a second machine, in the namespace `SvelteAsync.Full`, for the parts of chapter 08 that the base model leaves out: async deriveds ([[ref:sec-async-derived]]), top-level `await` and script steps at run time ([[ref:sec-runscriptsteps]]), the pending states of boundaries with several nested boundaries and a nested template ([[ref:sec-async-pending]], [[ref:sec-createboundarycontent]]), chained `await`s, `getAbortSignal()` with the immediate merge of step 3 of [[ref:sec-commitbatch]], and asynchronous server rendering and hydration of async content ([[ref:sec-async-server]], [[ref:sec-async-hydration]]). The base model and its theorems are unchanged. Forks are not part of the extended machine (they stay in the base model).

### Files {#sec-annex-d-async-full-files}

| File | Content |
|---|---|
| `SvelteAsync/FullBasic.lean` | keys (`Key`: signals and async signals), requests that read async signals (`KProg`), the template (`Tok`), programs (`App`, `App.WF`), units, runs, batches, the state, views, the real world (`K`), the rendering (`renderT`, `dom`) ([[ref:sec-annex-d-async-full-model]]) |
| `SvelteAsync/FullMachine.lean` | validation of batches and of held runs (`revalJ`, `revalB`, `revalH`, `revalAll`), commit, merge, the immediate merge (`findConflict`), revealing units (`revealB`), the settlement loop (`advance`, `settle`), inputs (`step`), mounting (`init`), reachable states (`Reach`) ([[ref:sec-annex-d-async-full-operations]]) |
| `SvelteAsync/FullLemmas.lean` | lemmas on requests, consistency and what validation establishes (`okJ`, `revalJ_spec`) |
| `SvelteAsync/FullInvariants.lean` | the invariants (`Base`, `Valid`, `ValidH`, `NoReady`, `Inv`) and their preservation (`reach_inv`) ([[ref:sec-annex-d-async-full-invariants]]) |
| `SvelteAsync/FullTheorems.lean` | the theorems on the client ([[ref:sec-annex-d-async-full-theorems]]) |
| `SvelteAsync/FullSSR.lean` | server rendering (`SSt`, `SReach`, `ssrAwait`), hydration (`HReach`) and their theorems ([[ref:sec-annex-d-async-full-ssr]]) |
| `SvelteAsync/FullExamples.lean` | `#guard` checks on small programs ([[ref:sec-annex-d-async-full-examples]]) |
| `SvelteAsync/FullExe.lean` | the subcommand `async-full` ([[ref:sec-annex-d-async-full-executable]]) |
| `SvelteAsync/AxiomsFull.lean` | the axiom audit: a `#guard_msgs` for each of the 218 theorems of the `Full*` files (152 stated theorems and the 66 fields of the structures of propositions, such as `App.WF` and `Base`) |
| `tools/gen-lean-async-full-tests.js` | the test generator ([[ref:sec-annex-d-async-full-tests]]) |
| `tools/lean-async-full-run.lean` | a front end for `async-full` used by the generator when `svelte-model` is not built |
| `tests/suite/90-formal-async-full/` | the generated tests |

### The model {#sec-annex-d-async-full-model}

**Programs.** A program (`App V`) has the sources and deriveds of a reactivity graph, async expressions `0 .. nA - 1`, boundaries `0 .. nB - 1` (boundary `0` is the root) and a template, a list of tokens: expression tags, await expressions, element starts and ends, and boundary starts and ends, so that boundaries and elements nest. An async expression is either an `{await ...}` of the template or an async derived (`$derived(await ...)`) or top-level `await` of the instance script; its request is a program `KProg V` that reads signals and the values of earlier async expressions (`asy k`), which is how async deriveds and chains of `await`s are modelled. Each async expression has the boundary that contains it (`nb`), the nearest *unit* that encloses it (`pb`: the root or a boundary with a `pending` snippet, [[ref:async.pending.nearest]]), its *gates* (the earlier script steps it waits for on its first evaluation, [[ref:sec-runscriptsteps]]) and whether it calls `getAbortSignal()` (`sig`). `App.WF` requires that an expression read only earlier async expressions of enclosing units, that its gates be earlier and in enclosing units, that units form a tree, and that the template be consistent with the program (`App.TmplOK`): each `{await ...}` `j` is placed inside its unit `pb j` and its nearest boundary `nb j`, an expression tag reads only async deriveds whose unit encloses its position, and a boundary with a `pending` snippet is placed inside the unit `rpar B`. Async deriveds and top-level awaits of the script have no position in the template; their `pb` and `nb` are parameters, constrained only by the reads and gates above. As in the base model, JavaScript enters only as parameters: the value type, the deriveds, the requests and the outcomes, which are inputs.

**State.** The real world (`K`) is the committed writes, the values of the deriveds computed from them, and the committed value of every async expression whose unit shows its content. A unit shows its content (`rev`) once its own work has settled and the unit that encloses it shows its content; the content of a unit that does not show it yet is evaluated by *held runs*, in the real world, which belong to no batch ([[ref:sec-createboundarycontent]], steps 1 to 5: in the reference implementation, work inside a pending boundary does not hold up a batch). Batches have their runs for the expressions of units that show their content. A run is *blocked* (`blk`) while an async value it reads, or a gate, has no value in its view: it starts once that value is there ([[ref:async.derived.independent]], [[ref:async.script.sequential]]). The DOM (`dom`) is `none` until the root unit shows its content, then the template rendered with the real world, each unit that does not show its content being replaced by its `pending` snippet. `renderO` renders the template with a partial oracle instead (a text without a value is `none`), and `PK` is the real world as a partial oracle; they are used to state that the DOM has no missing value.

### Operations {#sec-annex-d-async-full-operations}

- **Validation** (`revalJ`, `revalB`). As in the base model, for every expression of a unit that shows its content, a batch keeps its run while the values it read are those of its view and starts a new one otherwise, and starts a run of an expression without one only if the committed value read a value that the batch's own view changes. Async values are read from the batch's own runs, which is how a change propagates along a chain of `await`s. A blocked run whose expression does not depend on a change of the batch is dropped; in particular, when an async derived settles to its committed value, its reader is not run again ([[ref:async.derived.equal]]). A new run of an expression that calls `getAbortSignal()` aborts the signal of the evaluation it replaces ([[ref:async.abort.rerun]]).
- **Held runs** (`revalH`). For each expression of a unit that does not show its content, a held run is kept while the values it read are those of the real world; otherwise it is replaced.
- **Immediate merge** (`findConflict`). When a batch has a started run of an expression that calls `getAbortSignal()` while an earlier batch included in its view also has one, the later batch is merged into the earlier one at once ([[ref:sec-commitbatch]], step 3, [[ref:sec-mergebatch]]): the later run replaces the earlier one, whose outcome is discarded ([[ref:async.abort.discard-outcome]]).
- **Commit and merge** are those of the base model ([[ref:sec-commitbatch]], steps 4 to 9).
- **Reveal** (`revealB`). A unit whose enclosing unit shows its content and whose held runs have all settled shows its content: the outcomes of its held runs become committed values ([[ref:sec-createboundarycontent]], step 5). Units are revealed top-down.
- **Settlement** (`settle`): after every input, validation, then immediate merges, commits and merges, and reveals, one at a time, until none applies. The loop terminates: each step decreases the number of open batches plus the number of units that do not show their content.
- **Inputs** (`step`): an update (a new batch) and the settlement of the promise of a run (ignored when the run is not a started pending run, [[ref:sec-settlerun]], step 2). Mounting (`init`) starts the held runs of every unit.
- **`$effect.pending()`** (`pendingIn A st B`): the number of started pending runs, of batches and held, of the async expressions whose boundary is `B` ([[ref:async.effect-pending.count]]).

### Invariants {#sec-annex-d-async-full-invariants}

`reach_inv` proves that every reachable state satisfies `Inv`: `Base` (batch ids are fresh and distinct, runs belong to units that show their content, the runs of a batch are one per expression, every run and committed value recorded what its request read, every committed value of a unit that shows its content is consistent with the real world, units that show their content enclose each other, and every abort event is that of an expression with `sig`), `Valid` (every run of a batch is valid in its view), `ValidH` (every held run is valid in the real world), and `NoReady` (no batch is without pending or blocked work, and no unit is ready to show its content).

### Theorems {#sec-annex-d-async-full-theorems}

Every theorem holds for every value type `V` with decidable equality and a default value, every program with `A.WF`, and every list of inputs, including every order in which promises settle and every outcome. The main theorems, verbatim:

```lean
theorem full_no_torn_reads {A : App V} (hA : A.WF) {st : St V} (h : Reach A st) :
    (dom A st = none ↔ 0 ∉ st.rev) ∧
    ∀ j < A.nA, A.pb j ∈ st.rev → ∃ c, st.shown j = some c ∧ (∀ q ∈ c.deps, K A st q.1 = q.2) ∧
      (A.req j).run (fun k => some (K A st k)) = some (c.deps, c.req) ∧ c.req = (A.req j).eval (K A st)

theorem full_dom_coherent {A : App V} (hA : A.WF) {st : St V} (h : Reach A st) {d : List (DTok V)}
    (hd : dom A st = some d) :
    d = renderO A.snip (PK A st) (fun B => decide (B ∈ st.rev)) A.tmpl 0 ∧ DTok.val none ∉ d

theorem full_root_waits {A : App V} (hA : A.WF) {st : St V} (h : Reach A st) (hd : dom A st ≠ none) :
    ∀ j < A.nA, A.pb j = 0 → (st.shown j).isSome = true

theorem full_step_wait (A : App V) (st : St V) (e : Event V) :
    (∃ ext, (step A st e).log = st.log ++ ext ∧ ((∀ ids, Ev.commit ids ∉ ext) → (∀ B, Ev.reveal B ∉ ext) →
      (step A st e).done = st.done ∧ (step A st e).shown = st.shown ∧ (step A st e).rev = st.rev ∧
      dom A (step A st e) = dom A st)) ∧
    ∀ B ∈ st.rev, B ∈ (step A st e).rev

theorem full_unit_waits {A : App V} (hA : A.WF) {st : St V} (h : Reach A st) {B : Nat} (hB : B < A.nB)
    (hu : A.unit B = true) (hr : B ∉ st.rev) (hp : B = 0 ∨ A.rpar B ∈ st.rev) :
    ∃ j < A.nA, A.pb j = B ∧ ∃ r, ownRun st.held j = some r ∧ r.out = none

theorem full_unit_shows {A : App V} (hA : A.WF) {st : St V} (h : Reach A st) {B : Nat} (hB : B < A.nB)
    (hu : A.unit B = true) (hp : B = 0 ∨ A.rpar B ∈ st.rev)
    (hown : ∀ j < A.nA, A.pb j = B → ∃ r, ownRun st.held j = some r ∧ r.out.isSome = true) : B ∈ st.rev

theorem full_only_if_pending {A : App V} (hA : A.WF) {st : St V} (h : Reach A st) :
    ∀ B, B < A.nB → A.unit B = true → (∀ U, AncU A U B → ∀ j < A.nA, A.pb j ≠ U) → B ∈ st.rev

theorem full_blocked_waits {A : App V} (hA : A.WF) {st : St V} (h : Reach A st) :
    ∀ b ∈ st.bs, ∀ r ∈ b.runs, r.blk = true →
      ∃ k < r.rid.expr, (A.req r.rid.expr).waitsOn (bO A st (view A st b) b) = some (.asy k) ∧
        ∃ r', ownRun b.runs k = some r' ∧ r'.out = none

theorem full_held_blocked_waits {A : App V} (hA : A.WF) {st : St V} (h : Reach A st) :
    ∀ r ∈ st.held, r.blk = true →
      ∃ k < r.rid.expr, (k ∈ A.gate r.rid.expr ∨
          (A.req r.rid.expr).waitsOn (hO A st st.held) = some (.asy k)) ∧
        A.pb k ∉ st.rev ∧ ∃ r', ownRun st.held k = some r' ∧ r'.out = none

theorem full_pending_or_committed {A : App V} (hA : A.WF) {st : St V} (h : Reach A st) :
    ∀ b ∈ st.bs, ∃ r ∈ b.runs, r.out = none

theorem full_no_conflict {A : App V} (hA : A.WF) {st : St V} (h : Reach A st) :
    ∀ b ∈ st.bs, ∀ a ∈ st.bs, earlier b a = true → ∀ j < A.nA, A.sig j = true →
      ¬(startedIn a.runs j = true ∧ startedIn b.runs j = true)

theorem full_abort_sig {A : App V} (hA : A.WF) {st : St V} (h : Reach A st) :
    ∀ r, Ev.abort r ∈ st.log → A.sig r.expr = true

theorem full_obsolete_ignored {A : App V} (hA : A.WF) {st : St V} (h : Reach A st) (r : Rid) (v : V)
    (hp : pendingRid st r = false) : step A st (.resolve r v) = st

theorem full_effect_pending_zero {A : App V} (hA : A.WF) {st : St V} (h : Reach A st)
    (hz : ∀ B, pendingIn A st B = 0) :
    st.bs = [] ∧ (∀ B < A.nB, A.unit B = true → B ∈ st.rev) ∧ st.held = [] ∧
      ∀ j < A.nA, (st.shown j).isSome = true
```

- `full_no_torn_reads`: the DOM is absent exactly while the root unit does not show its content, and every async expression and async derived of a unit that shows its content has a committed value whose request read the real world, including values computed from other async values ([[ref:async.derived.value]], [[ref:async.derived.rerun]]).
- `full_dom_coherent`: the DOM itself is the template evaluated in that one state, the real world, and has no text without a value: every expression tag and every `{await ...}` shown, in the root content and in every boundary that shows its content, has its value there. With `full_no_torn_reads`, values shown in the root content and in every boundary that shows its content are those of one state ([[ref:async.batch.atomic]], [[ref:async.batch.wait]]). It relies on `App.TmplOK`; for templates that break it (an `{await ...}` outside its unit, a tag that reads an async derived of a unit that does not show its content), the DOM could show a missing or default value. That `dom` depends only on the committed state is a definition; what the theorems add is that the committed state is consistent and complete wherever it is shown.
- `full_root_waits` ([[ref:async.initial.root-waits]]); `full_unit_waits`, `full_unit_shows` and `full_only_if_pending` ([[ref:async.pending.initial]], [[ref:async.pending.nearest]], [[ref:async.pending.only-if-pending]]); `full_step_wait`: an input that logs no commit and no reveal changes nothing that is shown, and a unit that shows its content keeps showing it ([[ref:async.pending.not-for-updates]]).
- `full_blocked_waits` and `full_held_blocked_waits`: a run is blocked only if its request, evaluated in its view (in the real world for held runs), stops at the async signal of an earlier `k` (`KProg.waitsOn`), or, on its first evaluation, an earlier script step `k` has not settled; and `k` has a pending or blocked run. An evaluation therefore never waits for an async expression that it neither reads nor follows in the script, so expressions that do not read each other are started at once ([[ref:async.derived.independent]], [[ref:async.expr.concurrent]], [[ref:async.script.sequential]]).
- `full_pending_or_committed` ([[ref:async.batch.commit]]); `full_no_conflict`: the immediate merge of step 3 of [[ref:sec-commitbatch]]; `full_obsolete_ignored` ([[ref:async.abort.discard-outcome]], [[ref:sec-settlerun]], step 2). `full_abort_sig` holds by construction (the machine logs an abort only for an expression with `sig`); it is a sanity check of the model, not a proof of [[ref:async.abort.rerun]].
- `full_effect_pending_zero`: when `$effect.pending()` is `0` in every boundary, no batch is open, every unit shows its content and every async expression has a value; so the machine never waits forever on blocked work alone. The hypothesis sums over all boundaries, so the theorem does not depend on `nb`; the count of blocked evaluations differs from the specification (see [[ref:sec-annex-d-async-full-simplifications]], [[ref:async.effect-pending.count]]).

### Server rendering and hydration {#sec-annex-d-async-full-ssr}

Server rendering (`SReach`) starts every async expression outside the boundaries with a `pending` snippet as soon as its gates and the async values it reads have settled, and settles them in any order; `ssrAwait` is its output, with every boundary with a `pending` snippet rendered as its snippet. Hydration (`HReach`) runs the client machine from the server output with the outcomes of the server.

```lean
theorem full_ssr_values {A : App V} (hA : A.WF) {out : Nat → V → V} {s : SSt V} (h : SReach A out s)
    (j : Nat) (v : V) (hv : s.val j = some v) : v = sval A out j

theorem full_ssr_script {A : App V} (hA : A.WF) {out : Nat → V → V} {s : SSt V} (h : SReach A out s)
    (j : Nat) (q : V) (hq : s.req j = some q) : ∀ g ∈ A.gate j, (s.val g).isSome = true

theorem full_ssr_concurrent {A : App V} (hA : A.WF) {out : Nat → V → V} {s : SSt V} (h : SReach A out s) :
    (∀ j < A.nA, A.pb j = 0 → s.req j = none → ∃ k < j,
      (k ∈ A.gate j ∨ (A.req j).waitsOn (sO A s) = some (.asy k)) ∧ A.pb k = 0 ∧ s.val k = none) ∧
    (∀ j, A.pb j ≠ 0 → s.req j = none ∧ s.val j = none)

theorem full_ssr_progress {A : App V} (hA : A.WF) {out : Nat → V → V} {s : SSt V} (h : SReach A out s)
    (hset : ∀ j q, s.req j = some q → (s.val j).isSome = true) :
    ∀ j < A.nA, A.pb j = 0 → (s.val j).isSome = true

theorem full_ssr_order {A : App V} (hA : A.WF) {out : Nat → V → V} {s : SSt V} (h : SReach A out s)
    (hset : ∀ j q, s.req j = some q → (s.val j).isSome = true) :
    renderT A.snip (KS A out) s.val (fun B => B == 0) A.tmpl 0 = ssrAwait A out

theorem full_hydrate {A : App V} (hA : A.WF) {out : Nat → V → V} {st : St V} (h : HReach A out st)
    (hz : ∀ B, pendingIn A st B = 0) :
    (∀ j < A.nA, (st.shown j).map (·.val) = some (sval A out j)) ∧
    dom A st = some (renderT A.snip (KS A out) (fun j => if j < A.nA then some (sval A out j) else none)
      (fun B => decide (B < A.nB)) A.tmpl 0)

theorem full_hydrate_resolved {A : App V} (hA : A.WF) {out : Nat → V → V} {st : St V} (h : HReach A out st)
    (hz : ∀ B, pendingIn A st B = 0) (hns : ∀ B, A.snip B = false) : dom A st = some (ssrAwait A out)
```

They prove that every order of settlement gives the same server values and the same output ([[ref:async.ssr.order]], [[ref:async.ssr.await-render]]), that script steps run in order ([[ref:async.ssr.script]]), that an expression that has not started waits only for an earlier script step or an async value that it reads, and nothing inside a boundary with a `pending` snippet is started ([[ref:async.ssr.concurrent]], [[ref:async.ssr.pending]]). For hydration they prove only the final state: once the client's runs have settled with the server's outcomes, the DOM is the template rendered with the server values, the content of the boundaries replacing their snippets, and without such boundaries it is the server output. They do not model hydration itself: in `HReach` the DOM is `none` until the root unit shows its content, whereas the reference implementation keeps showing the server output; the reuse of the server's nodes and the absence of a mismatch ([[ref:async.hydrate.resolved]]) and hydrating the `pending` snippet before the content ([[ref:async.hydrate.pending]]) are checked only by the generated tests (the root `<p>` element is kept).

### Not proved {#sec-annex-d-async-full-not-proved}

- **Lost updates and progress.** No theorem of the extended model states that no update is lost once every promise has settled (`no_lost_updates` of the base model); `full_effect_pending_zero` gives the final state only when `$effect.pending()` is `0`.
- **Order of steps in the log.** The gates are proved to hold back evaluations; no theorem states the order of script steps in the log.
- **Abort signals.** `full_no_conflict` states the immediate merge; `full_abort_sig` holds by construction. No theorem states which evaluation each abort event belongs to, that the replaced evaluation is the one aborted, or that the outcome of an aborted run is ignored ([[ref:async.abort.rerun]], [[ref:async.abort.discard-outcome]]); these are checked only by `#guard` and by the test `scenario-abort-merge`. An evaluation can be aborted twice in the log (aborting is idempotent).
- **Hydration.** Only the final DOM is proved (see [[ref:sec-annex-d-async-full-ssr]]).
- **`async.derived.equal`.** It is checked by `#guard` and by the test `scenario-derived-equal`; the theorems are those of [[ref:sec-annex-d-async-pkg-08-async-11]].

### Examples {#sec-annex-d-async-full-examples}

`FullExamples.lean` checks with `#guard`: a chain of an async derived and an await expression that reads it, with a boundary whose content cannot show before the root content; updates along the chain; nested boundaries showing their content outward-in, `$effect.pending()` per boundary, and no `pending` snippet for updates; an update while a boundary still shows its snippet (the root content is updated without waiting for the boundary); script steps that start one after the other and later run at once; `getAbortSignal()` with the immediate merge, and the same program without it, where the batches are committed in turn; an async derived that settles to its value; and the server output of two programs.

### The executable {#sec-annex-d-async-full-executable}

`svelte-model async-full` reads an object (or an array of objects) with `sources`, `deriveds` (expressions as in [[ref:sec-annex-d-async-executable]], plus `{"asy": k}`), `asyncs` (`{"expr": e, "sig": bool, "gate": [k, ...], "boundary": B}`), `boundaries` (`{"parent": P, "pending": bool}`, boundary `0` being the root), `template` (a tree of `{"tag": e}`, `{"await": j}`, `{"el": name, "children": [...]}` and `{"boundary": B, "children": [...]}`) and `inputs` (`{"update": [[i, v], ...]}`, `{"resolve": [j, request, v]}`, `{"pick": k}`). It writes, after mounting and after each input, the DOM as tokens, the started pending runs, `$effect.pending()` per boundary, the units that show their content, and the numbers of abort and commit events; and the output of server rendering (`server`) and the DOM after hydration once everything has settled (`hydrated`), with `1000 * (j + 1) + request` as the outcome of every operation.

### Generated tests {#sec-annex-d-async-full-tests}

`node tools/gen-lean-async-full-tests.js` writes into `tests/suite/90-formal-async-full/` (`experimental.async`) 6 scenarios (`scenario-*`, the programs of `FullExamples.lean`, which assert the DOM after every input) and 40 random programs (`gen-01-*`): two or three sources, up to two deriveds, up to two async deriveds in the script, one to three boundaries, nested, most with a `pending` snippet, one to three await expressions, some of whose functions call `getAbortSignal()`, every value in its own `<b>` element, and random updates and settlements. Each program gives a client test that checks: the DOM after mounting is the model's; after every input the DOM is coherent (every value shown, in the root content and in the boundaries that show their content, is the one computed from the source values shown, and the other boundaries show their snippet); a boundary that showed its content never shows its snippet again; and, once the implementation's promises have all settled, the DOM is the model's final DOM. Each program also gives a test (`-ssr`, modes `server` and `hydrate`) whose promises settle by themselves: the server output is the model's, the hydrated root content is kept, and after hydration the DOM is the model's. The scenarios also check the evaluations (`scenario-script-steps`, `scenario-derived-equal`; only the evaluations that the model makes are compared, in order, since the reference implementation also evaluates blocked expressions with the current value) and the aborted signals (`scenario-abort-merge`). The server tests cite only requirements that their output shows ([[ref:async.ssr.await-render]], [[ref:async.ssr.pending]], [[ref:async.hydrate.resolved]], [[ref:async.hydrate.pending]]); the order of script steps and the concurrency of server rendering are not observable in it. `scenario-update-while-boundary-pending` cites only [[ref:async.pending.nearest]]: step 1 of [[ref:sec-addpendingwork]] and step 4 of [[ref:sec-commitbatch]], as written, would make the batch wait for the runs inside the boundary, which neither the reference implementation nor the model does.

Against svelte 5.59.2, the 92 tests pass. Among 750 further random programs (seeds 2 to 5 and 7, 150 each), all server and hydration tests pass and 13 client tests fail on a torn read; they are defects of the reference implementation (reported with this model; minimal examples are listed below). With `--exact`, which also asserts the model's DOM after every input, 5 of the 40 programs of seed 1 and 23 of 156 programs of seed 8 fail, all only on that assertion (no torn read, snippet or final-state assertion fails): the reference implementation commits a batch or shows content at a different input than the model. The 5 of seed 1 were analyzed. In `gen-01-012`, `gen-01-024` and `gen-01-027` an update happens before the root content is shown: the reference implementation, as the specification, shows the root content only once the whole batch of that update has settled, including its runs inside boundaries with a `pending` snippet, whereas the model commits the update at once and shows the root content when the root unit's own runs settle (the root as a unit, below). In `gen-01-005`, when earlier batches are committed, the reference implementation evaluates again, in the view of a later batch, an expression whose dependencies changed but that does not depend on the later batch's writes, and waits for it (implementation-defined, [[ref:sec-async-batch-view]]); the model, as the validation of [[ref:sec-async-batch-view]], evaluates again only the expressions that depend on a change of the batch. In `gen-01-011` the reference implementation does not evaluate again, in a later batch, an expression whose dependencies in an earlier batch's view do not include the source that the later batch writes (its shared dependency graph, [[ref:sec-annex-e-async]]). Of the 23 of seed 8, 4 are again the root as a unit; in `gen-08-141` the reference implementation evaluates an expression that reads a pending async derived with its current value, and that evaluation replaces the run of an earlier batch that requested an abort signal, so the two batches are merged at once (step 3 of [[ref:sec-commitbatch]]), where the model's blocked run replaces nothing (blocked runs, below); in `gen-08-120` the reference implementation counts the outcome of a run as a write of its batch for overlaps ([[ref:sec-annex-e-async]]). The other 17 were not analyzed one by one; 16 of them have conditional expressions, whose dependencies differ between views.

The torn reads have three causes, each reproduced by a minimal component (with promises that the test settles):

- `d = $derived(s0 ? s0 : s1)` and `<p>{s0} {s1} {await q(d)}</p>`: after `s0 = 10` (pending) and then `s1 = 11`, the reference shows `0 11 q(0)` at once, although `d` is `11` for the shown sources. The second batch does not overlap the first, so its view does not contain `s0 = 10`, and it must run `q(11)` ([[ref:async.batch.view]], [[ref:async.batch.wait]]); the reference evaluates `d` once, in the first batch's view, where it does not read `s1`.
- A boundary with a `pending` snippet around `{await q('b', s, getAbortSignal())}`, next to `<p>{s} {await q('a', s)}</p>`: after `a0` settles and `s = 1`, settling `b0` then `b1` shows `b1` in the boundary while the paragraph still shows `0` (the batch of `s = 1` waits for `a1`), against [[ref:async.batch.wait]].
- The same template with `getAbortSignal()` in the paragraph's expression instead: after `s = 1` commits (the boundary still pending, `b1` pending) and `s = 2`, settling `b0` then `b2` shows `b0` in the boundary next to `1`, although `b1` has not settled ([[ref:async.pending.initial]], [[ref:async.batch.wait]]).

### Simplifications {#sec-annex-d-async-full-simplifications}

- **Content that does not show yet.** The content of a unit that shows its `pending` snippet is evaluated by held runs in the real world, which no batch waits for (they are not blocking pending work, [[ref:sec-async-terms]]; an earlier version of [[ref:sec-addpendingwork]] and step 4 of [[ref:sec-commitbatch]] made a batch wait for them, which this model and the test `scenario-update-while-boundary-pending` showed to differ from the reference implementation) and no update replaces with a run of a batch: an update re-runs a held run only once it is committed. The reference implementation also evaluates that content in the views of pending batches (a run there can replace and abort the run of the content); the model does not: a held run is replaced, and its signal aborted, only when a committed change makes it obsolete, so the content never shows a value computed in a view that is not committed.
- **Blocked runs.** An evaluation that reads an async value that is pending in its batch waits for it (`blk`); the specification and the reference implementation evaluate it with the current value and again once the value settles ([[ref:sec-createasyncexpression]]). The committed values are the same, but the evaluations, the calls of the functions of async expressions, the abort events of the extra evaluations, `$effect.pending()` (the extra evaluation is a pending run that [[ref:async.effect-pending.count]] counts; `pendingIn` does not count blocked runs) and the input at which batches are committed differ: the extra evaluation can replace a run of an earlier batch that requested an abort signal, so that the batches are merged at once (step 3 of [[ref:sec-commitbatch]]) where the model commits them in turn (`gen-08-141` with `--exact`).
- **The root as a unit.** The root unit is a unit like the boundaries with a `pending` snippet: until it shows its content, its expressions have held runs, so an update before the root content is inserted is committed at once and re-runs them. The specification and the reference implementation make such an update a batch whose pending work includes the runs inside boundaries with a `pending` snippet that are not created yet, and show the root content only once it has settled; the model can therefore show the root content, with those boundaries' snippets, earlier (3 of the 5 `--exact` differences of seed 1).
- **Replaced runs.** A run that its batch replaces by a new evaluation is removed from the batch's pending work at once, as in the reference implementation (after `s0 = 1` with `q(s0 + s1)` pending, an independent `s1 = 10` committed, and the new run `q(11)` settled, both show `1 10` while `q(1)` is still pending), and as step 2.d of [[ref:sec-createasyncexpression]] now says. An earlier version of that step left an obsolete run in the pending work until its promise settled; this model found the difference.
- **Writes after a merge.** A view takes, for each source, the write of the latest batch by creation (`latest` compares batch ids). After a later batch is merged by step 3 of [[ref:sec-commitbatch]] into an earlier one, its writes therefore take precedence, in the view of an intermediate batch that overlaps the earlier one, over the intermediate batch's own writes, as in the reference implementation (the intermediate batch evaluates again with the later value, and the final value is the last one written), and as [[ref:sec-async-batch-view]] and step 1 of [[ref:sec-mergebatch]] now say. An earlier version gave precedence to the batch's own writes, so that MergeBatch of the intermediate batch into the earlier one replaced the later write with the older one; this model found the difference.
- **Batches.** As in the base model: one batch per update, complete validation after every input, dependencies per view, and the merge of [[ref:sec-commitbatch]], step 5. Forks, `settled()`, `$state.eager` and the warnings are not part of the extended machine.
- **Errors and destruction.** Every promise fulfills; rejections, error boundaries, destroyed effects ([[ref:async.pending.destroyed-work]], [[ref:async.abort.destroy]]) and blocks that create or destroy content are not modelled. The template has no blocks.
- **Effects.** `$effect` and deferred effects ([[ref:async.pending.effects-deferred]]) are not modelled; the reveal of a unit is an event of the log.
- **`getAbortSignal()`** is a flag of the expression; its signal is an event of the log, and its errors are not modelled.
- **Server.** Server rendering awaits every async expression outside the boundaries with a `pending` snippet; `render()` without `await`, server errors and `$effect.pending()` on the server are not modelled. Hydration assumes that the client's operations settle with the server's outcomes.
- **Executable.** Values are integers and expressions those of the executable's small language; the theorems do not use this instance. `svelte-model async-full` does not check `App.WF`; the generator produces only well-formed programs (boundaries nest as their parents, and tags read only the async deriveds of the script, which are in the root unit).

## Extensions {#sec-annex-d-async-ext}

The files `SvelteAsync/Ext*.lean` state, over the two machines above and without changing them, parts of chapters 08 and 05 that [[ref:sec-annex-d-async-full-not-proved]] and [[ref:sec-annex-d-async-full-simplifications]] leave out: the abort signals as the specification aborts them, including the evaluations with the current value that the extended machine does not start, `$effect.pending()` with those evaluations, `getAbortSignal()` and its errors, the failed state of boundaries, the document during hydration, and the value of `$state.eager`. The theorems are listed in `SvelteAsync/AxiomsExt.lean` (131 theorems and the 25 fields of the structures `AInv`, `RJ`, `RB`, `RH` and `OInv`, each with the standard axioms only).

### Files {#sec-annex-d-async-ext-files}

| File | Content |
|---|---|
| `SvelteAsync/ExtPending.lean` | the blocked runs for which the specification starts an evaluation with the current value (`extraEval`) |
| `SvelteAsync/ExtSpec.lean` | the observations of the specification over the extended machine: signals, evaluations with the current value, `$effect.pending()` (`OSt`, `ostep`, `OReach`) ([[ref:sec-annex-d-async-ext-spec]]) |
| `SvelteAsync/ExtAbort.lean` | the invariant on the abort events of the machine (`AInv`) and its preservation (`reach_ainv`) ([[ref:sec-annex-d-async-ext-abort]]) |
| `SvelteAsync/ExtSignal.lean` | the signal of an evaluation (`signalOf`) and `getAbortSignal()` on evaluations with suspending awaits and calls of async functions (`EProg`) ([[ref:sec-annex-d-async-ext-signal]]) |
| `SvelteAsync/ExtError.lean` | rejections and the failed state of boundaries (`FSt`, `fstep`, `FReach`) ([[ref:sec-annex-d-async-ext-error]]) |
| `SvelteAsync/ExtHydrate.lean` | the document during hydration ([[ref:sec-annex-d-async-ext-hydrate]]) |
| `SvelteAsync/ExtEager.lean` | `$state.eager` on the base machine (`eagerSrc`) ([[ref:sec-annex-d-async-ext-eager]]) |
| `SvelteAsync/ExtExe.lean` | the commands `async-ext`, `async-signal` and `async-eager` ([[ref:sec-annex-d-async-ext-executable]]) |
| `SvelteAsync/AxiomsExt.lean` | the axiom audit |

### Observations of the specification {#sec-annex-d-async-ext-spec}

The extended machine logs the abort of an evaluation when it creates the run that replaces it, and holds back an evaluation that reads an async value pending in its batch (`blk`). [[ref:async.abort.rerun]] aborts the signal when the new evaluation *starts*, and [[ref:sec-createasyncexpression]] starts the evaluation of such an expression at once with the current value when it also depends on another change of its batch. `ExtSpec.lean` adds what the specification observes to the machine instead of changing it: `stepSg` and `ostep` run `step` unchanged and compute, beside it, the signals and the evaluations with the current value (`stepSg_fst`, `oreach_reach`: the machine's state is the one that `step` computes, and it is reachable).

- **Started runs.** `specStarted A st b r` holds when the run `r` of batch `b` is started, or when it is blocked, the expression depends on another change of `b` (`extraEval`), and the current values give it a request (`curReq`).
- **Signals** (`Sg`): the aborted signals, and the deferred aborts, each with the batch and the expression whose new evaluation has not started. After the validation of an expression (`relJ`), its abort events are aborts if the new run started in the specification, stay deferred while it has not, and are dropped if the batch no longer has a run of the expression. In content that does not show yet, a blocked held run is started in the specification when its run read a changed value other than a pending async value and every pending async value has a current value (`heldStart`). MergeBatch ([[ref:sec-mergebatch]], step 2) aborts the runs of the earlier batch that the runs of the merged batch replace when those are started in the specification, and defers them otherwise (`mergeG`); CommitBatch drops the deferred aborts of the committed batch (`commitG`).
- **Evaluations with the current value** (`curNow`): one for each blocked run of an open batch for which `curLive` holds: `extraEval`, and no later batch that includes the batch in its view has started an evaluation of an expression that calls `getAbortSignal()` (`supersededIn`, which would replace it). `ostep` keeps them with whether they have settled (`OEvent.settleCur`, the settlement of their promise, changes nothing else, since the batch waits for the run that replaces them), and aborts the signals of those that stop being current (`cab`).
- **Committed evaluations** (`cmtNew`): when a run of an expression that calls `getAbortSignal()` newly starts in the specification, the committed evaluation of the expression is aborted. The machine logs that abort when it creates the run, so it misses it when the committed value changes between the creation and the start.
- `pendingSpecS A s B` is `$effect.pending()` in boundary `B` as [[ref:async.effect-pending.count]] states it: the started pending runs of the machine (`pendingIn`) and the unsettled evaluations with the current value whose nearest boundary is `B`.

`OInv` (preserved by every input, `oreach_inv`) states that every signal names an evaluation that the machine aborted, and that the evaluations with the current value are exactly `curNow`. The theorems:

- `ext_spec_abort_dead`: an evaluation whose signal is aborted is neither a run of an open batch nor a held run, its promise is not awaited, and its settlement, with any outcome, changes nothing ([[ref:async.abort.rerun]], [[ref:async.abort.discard-outcome]]).
- `ext_spec_not_current`: the signal of a run of an open batch or of a held run is neither aborted nor deferred.
- `ext_spec_abort_committed`: an abort of `cmtNew` belongs to the committed evaluation, after the input, of an expression that calls `getAbortSignal()` and has a run of an open batch started in the specification; that evaluation is not current.
- `ext_abort_validation_own`: every abort event of the validation of batch `b` names a run of `b` that it replaced, or a committed evaluation; never a run of another batch.
- `ext_abort_merge_view`: every operation of settlement is a merge of a batch `c` into a batch `a` included in the view of `c`, whose abort events name runs of `a` that a run of `c` of the same expression replaces, or a commit or a reveal, which abort nothing. With `ext_abort_validation_own`, no input aborts the run of an open batch that is not in the view of the batch whose evaluation replaces it (the MUST NOT of [[ref:async.abort.rerun]]).
- `ext_cur_counted`: for every blocked run for which `curLive` holds, the specification has an evaluation with the current value, and while it has not settled, `$effect.pending()` is positive in the nearest boundary of the expression ([[ref:async.effect-pending.count]]).
- `ext_cur_settled`: the settlement of such an evaluation changes nothing in the machine and decreases `$effect.pending()` in that boundary only.
- `ext_spec_pending_zero`: `pendingSpecS` is `0` in every boundary exactly when `pendingIn` is, so the conclusion of `full_effect_pending_zero` holds for the count of the specification.

### Abort events of the machine {#sec-annex-d-async-ext-abort}

`AInv` (preserved by every input, `reach_ainv`) relates the abort events of the machine's log to the runs: every run of an open batch and every held run is current (`Cur`) and has no abort event, and the evaluation of every abort event is neither a run of an open batch nor a held run (`NotLive`). It is the base of the soundness of the signals of [[ref:sec-annex-d-async-ext-spec]], whose aborts are abort events of the machine (`Good`).

- `ext_abort_dead`, `ext_abort_ignored`: the evaluation of an abort event is not live, and its settlement with any outcome leaves the state unchanged ([[ref:async.abort.discard-outcome]]; this composes `full_obsolete_ignored` with `ext_abort_dead`).
- `ext_abort_on_replace`: after any input, a started pending run that requested a signal is still current, or its abort event is in the log, or the input settled it: no evaluation stops being current without an abort event.
- `ext_abort_not_current`: a current run has no abort event.

These theorems are about the machine's log, which aborts at creation; the timing of [[ref:async.abort.rerun]] is that of [[ref:sec-annex-d-async-ext-spec]].

### The signal and `getAbortSignal()` {#sec-annex-d-async-ext-signal}

The signal of evaluation `x` in an observed state is `⟨x, aborted⟩`, aborted once the specification has aborted it as a replaced run (`s.g.1`) or as a committed evaluation (`s.cmt`) (`signalOf`).

- `ext_signal_sticky`: a signal stays aborted after every later input.
- `ext_signal_current`: the signal of a run of an open batch or of a held run is not among the aborted replaced runs.

`getAbortSignal()` is modelled on evaluations written with suspending awaits, calls of async functions and arbitrary continuations (`EProg`), for every awaited value. `EProg.run` keeps the active reaction across the expression's own awaits, where it no longer runs synchronously, and has none after an await inside a called async function, which resumes without an active reaction.

- `ext_get_abort_signal_own`: every call that returns, in evaluation `x`, returns the signal of `x` ([[ref:sec-getabortsignal]]).
- `ext_get_abort_signal_after_await`: after one of the expression's own awaits, a call throws `get_abort_signal_after_await` ([[ref:async.abort.after-await]]).
- `ext_get_abort_signal_nested`: after an await inside a called async function, a call throws `get_abort_signal_outside_reaction`, and that error rejects the evaluation.
- `ext_get_abort_signal_outside`: outside a reaction, the first call throws `get_abort_signal_outside_reaction` ([[ref:async.abort.outside-reaction]]).
- `ext_get_abort_signal_error`: when the outcome of an evaluation that threw is the committed outcome of its expression, the boundary that handles the errors of the expression is failed (`ext_fail_commit`; the error is handled like any other error of the expression, [[ref:async.error.boundary]]).

### Rejections {#sec-annex-d-async-ext-error}

The machine is generic in the outcome type, so a rejection is an outcome for which a parameter `isRej` holds; the boundary that handles the errors of each expression is a parameter `eb`. `FSt` adds the set of failed boundaries to the machine: after each input, every boundary that handles an expression whose committed outcome is a rejection becomes failed (`failNow`), and stays failed (`fstep`).

- `ext_fail_commit`: in every reachable state, the boundary that handles an expression whose committed outcome is a rejection is failed ([[ref:async.error.boundary]]).
- `ext_fail_sticky`: a failed boundary stays failed after any input, whatever later commits.
- `ext_fail_at_commit`: an input after which a boundary is newly failed commits a batch or reveals a unit: the rejection is handled with the other changes of its batch, not when the promise rejects ([[ref:async.batch.wait]], [[ref:async.batch.atomic]]).
- `ext_fail_obsolete`: the settlement of a run that is not pending, in particular one whose signal was aborted, with any outcome, changes neither the machine nor the failed boundaries ([[ref:async.abort.discard-outcome]]).
- `ext_error_waits`, `ext_error_obsolete`, `ext_error_aborted`, `ext_error_real` state the same on the committed outcomes alone (`failedB`); the first two are parts of `full_step_wait` and `full_obsolete_ignored`.

### Hydration {#sec-annex-d-async-ext-hydrate}

`HReach A out st` (from `FullSSR.lean`) is a hydration: from mounting, held runs settle, in any order, with the server outcomes `out`. The theorems are stated for programs whose root unit has no async work of its own (`RootFree`: every async expression is in a boundary with a `pending` snippet; the script has no async derived), for which the root content shows at once (`hydrate_root`).

- `ext_hydrate_values`: every async expression of a unit that shows its content has the server value ([[ref:async.hydrate.resolved]]).
- `ext_hydrate_dom`: in every state of hydration, the DOM of the client (`dom`) is the template rendered with the server values, where each boundary with a `pending` snippet that does not show its content yet shows its snippet ([[ref:async.hydrate.pending]]).
- `ext_hydrate_server`: the server output is the template where every boundary with a `pending` snippet shows its snippet, so the DOM of the client differs from it only inside the boundaries that have shown their content.
- `ext_hydrate_changes_at_reveal`: a settlement changes the DOM only when a unit shows its content; units that show their content keep it.

### `$state.eager` {#sec-annex-d-async-ext-eager}

On the base machine, `eagerSrc A st` is the source values that `$state.eager` reads ([[ref:sec-evaluateeager]], step 5): the writes of the open batches that are not forks over the committed writes.

- `ext_eager_latest`: in every reachable state, `$state.eager` reads, for each source, the latest write made by an update or a committed fork, or the initial value ([[ref:state.eager.pending]]).
- `ext_eager_update`: after an update, `$state.eager` reads a write at least as late as the update's, whether or not its batch waits for async work.
- `ext_eager_fork`: creating a fork, and any later inputs that neither commit nor discard it, leave `eagerSrc` as without the fork ([[ref:async.eager.fork]]).

### Not proved {#sec-annex-d-async-ext-not-proved}

- **Dependencies per view.** The machines keep the dependencies of the shared graph; no theorem is stated for dependencies per view.
- **Blocks and destruction.** The template has no blocks; destroyed effects ([[ref:async.pending.destroyed-work]], [[ref:async.abort.destroy]], [[ref:async.script.destroyed]]) are not modelled.
- **Content that shows its `pending` snippet** is still evaluated only in the real world (as in [[ref:sec-annex-d-async-full-simplifications]]); evaluations with the current value are not modelled there.
- **Step 3 of CommitBatch** ([[ref:sec-commitbatch]]) for evaluations with the current value: when such an evaluation replaces the run of an earlier batch that requested a signal, the specification merges the two batches; the machine does not (its blocked runs replace nothing). `async-ext` reports when this happens (`unmerged`), and the tests stop comparing there.
- **Committed evaluations.** No theorem states that an evaluation of `cmtNew` is never current again; `ext_spec_abort_committed` states it at the input that aborts it.
- **Abort signals.** The abort reason ([[ref:async.abort.reason]]) and the `AbortSignal` interface (DOM Standard) are not modelled; `EProg` is a program of one evaluation, connected to the machine by the evaluation's identity and outcome (`ext_get_abort_signal_own`, `ext_get_abort_signal_error`), not by the code of the template.
- **Rejections.** What a failed boundary shows (its `failed` snippet), and the destruction of its content, are not modelled: the machine keeps the content and its runs.
- **Hydration** is not stated for programs with async work in the root unit or script steps, nor for the reuse of nodes and mismatches.
- **`settled()`** is not formalized.
- **`$state.eager`** is the value that EvaluateEager computes; reactions that read it and what they show are not modelled.

### The executable {#sec-annex-d-async-ext-executable}

`svelte-model async-ext` reads the programs of `async-full` ([[ref:sec-annex-d-async-full-executable]]), where a negative outcome is a rejection, and writes, after mounting and after each input, the DOM, the started pending runs, `$effect.pending()` per boundary as `pendingIn` (`counts`) and as `pendingSpecS` (`countsSpec`), the number of abort events, the signals of every evaluation that requested one (`sigs`, from `signalOf`), the failed boundaries (`failed`), and flags for the cases that the model leaves to the implementation or does not model: the merge of step 3 of CommitBatch (`unmerged`), content that does not show yet evaluated while a batch is open (`held`, `heldBatch`), a run whose dependencies differ from those of the committed evaluation (`depsDiffer`), and two batches that write no common source and have both recorded outcomes of the same async expression (`asyncOverlap`: whether recording an outcome writes the signal is implementation-defined, [[ref:sec-async-batches]], [[ref:sec-annex-e-async]]; the machine takes that it does not). It also writes the documents of a hydration (`hydration`) in which the first started pending held run settles with the server outcome, until none is left. Inputs can settle the evaluations with the current value (`settleKeyS`). `svelte-model async-signal` evaluates `EProg` programs; `svelte-model async-eager` reads the programs of `async` ([[ref:sec-annex-d-async-executable]]) and adds the values that `$state.eager` reads (`eager`) and the committed values (`committed`).

### Generated tests {#sec-annex-d-async-ext-tests}

`node tools/gen-lean-async-ext-tests.js` writes into `tests/suite/90-formal-async-ext/` (`experimental.async`) 95 tests:

- `pending-*` (2 scenarios and 20 random programs of `async-full` without abort signals, with `{$effect.pending()}` first in the root paragraph and in every boundary): the test settles the evaluations of the model by their keys, including the evaluations with the current value; after every input, the DOM is the model's and the counts are `countsSpec`. Comparison stops at the first input after which a key has a different number of settled calls than the model's evaluations of it, or `unmerged`. On svelte 5.59.2 the counts were compared after all 135 inputs that the tests keep (mounting included).
- `hydrate-*` (20 programs, modes `server` and `hydrate`, with `RootFree`): the server settles every promise at once, the client's promises settle one by one in the model's order; the document after each is the model's `hydration` document, and the root paragraph is kept.
- `abort-*` (20 programs with abort signals): after every input, `signal.aborted` of every evaluation is the model's `sigs`; every promise whose signal is aborted settles with a value that no evaluation computes, which must never be shown; once every promise has settled, the DOM is the model's. A key is compared only when the implementation made one call with it and the model one evaluation. On svelte 5.59.2, 195 signals were compared after 175 of the 244 inputs.
- `reject-*` (20 programs where some promises reject, every boundary with a `failed` snippet): after every input, the boundaries that show their `failed` snippet are the model's failed boundaries, up to the first failure.
- `signal-*` (10 random `EProg` programs): the value of the expression, or the error code shown by the `failed` snippet, is the model's.
- `eager-scenario-*` (3 programs of `async`, with forks): after every input, the paragraph is the model's and `$state.eager` of every source is `eager`.

The inputs of `pending-*` and `abort-*` are cut at the first update made while content that does not show yet is evaluated only in the real world, at the first input after which such content is evaluated while a batch is open (`heldBatch`), at `depsDiffer`, and at `asyncOverlap`.

Against svelte 5.59.2, the 95 tests (115 runs) pass.

### Simplifications {#sec-annex-d-async-ext-simplifications}

- **Abort timing per input.** Whether a run has started in the specification is decided at the end of each input, after the validation and settlement of that input.
- **Held content.** `heldStart` uses the dependencies of the replaced held run for the new evaluation, and held content has no evaluations with the current value.
- **Merges** treat a blocked run of the merged batch as a run that replaces the runs of the earlier batch, deferring their aborts until it starts.
- **Hydration order.** As in the extended model, every unit waits for the root unit, and the root unit for every script step; the theorems therefore assume `RootFree`. The reference shows the content of a boundary without async work as soon as hydration starts, while a script step is still pending ([[ref:async.script.suspend]], [[ref:async.hydrate.pending]]).
- **Rejections and signals** are parameters and programs: `isRej`, `eb`, and `EProg` with arbitrary continuations stand for JavaScript, which is not modelled.

## Connected models: `settled()`, `AbortSignal` objects and hydration with root async work {#sec-annex-d-async-int}

These models are built on the extended machine (`step`, `init`, `Reach`, [[ref:sec-annex-d-async-full]]) and on its observations (`ostep`, `OReach`, [[ref:sec-annex-d-async-ext-spec]]) without changing them: each adds state next to the machine and states its theorems as invariants of the states that the machine reaches. They are in the namespace `SvelteAsync.Full.Conn`. What they add to the coverage differs by model: the `settled()` model proves invariants of the machine; the signal model mostly wraps `signalOf` ([[ref:sec-annex-d-async-ext-signal]]) in a transcription of the DOM's `AbortSignal`; the hydration model proves that the client's values are the server's, while its document holds the server values by construction (below).

### Files {#sec-annex-d-async-int-files}

| File | Content |
| --- | --- |
| `SvelteAsync/IntSettled.lean` | the structural invariant `SI` of batch ids, the promises of `settled()` (`TSt`, `tstep`, `TReach`), and the theorems `int_settled_*` |
| `SvelteAsync/IntSignal.lean` | the `AbortSignal` objects of the DOM Standard (`DSig`, `signalAbort`, `throwIfAborted`), the machine with them (`ASt`, `astep`, `AReach`), and the theorems `int_signal_*` |
| `SvelteAsync/IntHydrate.lean` | the document during a hydration with root async work and script steps (`hval`, `hrev`, `hR`, `hdocH`), and the theorems `int_hydrate_*` |
| `SvelteAsync/IntExe.lean` | the command `async-int` of `svelte-model` |
| `SvelteAsync/AxiomsInt.lean` | `#guard_msgs` of `#print axioms` for every theorem of the three model files: 64 theorems and the 9 fields of `SI` |
| `tools/gen-lean-async-int-tests.js` | the generator of `tests/suite/90-formal-async-int/` |
| `tools/lean-async-int-run.lean` | the same command through `lake env lean --run`, for when `svelte-model` is not built |

### `settled()` {#sec-annex-d-async-int-settled}

A batch has an id (its creation time) and the list `ids` of the batches merged into it. `SI` is an invariant of every reachable state (`reach_si`): the ids of the open batches are below the clock and pairwise disjoint, every batch carries its own id, an id that was committed (`Cmtd`: it is in the list of an event `commit` of the log) is carried by no open batch, every write of an open batch has an id of that batch and is in the history, every write of the history is either in an open batch or applied (`done`) with its batch committed, and a batch without writes is a batch of its own without runs. `Tr` relates a state to the next: the log only grows, and every id of an open batch is either still carried by an open batch or in one `commit` event of the extension together with every other id of its batch.

The machine with promises (`TSt`) adds to the state a list of promises `(id, resolved)`. The input `settled ws` is an update (a batch whose id is the clock) whose task calls `settled()`: it adds the promise of that batch ([[ref:async.settled.resolves]], "a new batch if none is"; [[ref:sec-ensurebatch]]). After every input, a promise is resolved once its id is carried by no open batch (`resolveP`). The theorems hold in every reachable state, for every program with `A.WF`:

```lean
theorem int_settled_resolves {A : App V} (hA : A.WF) {ts : TSt V} (h : TReach A ts) {t : Nat}
    (hp : (t, true) ∈ ts.proms) :
    Cmtd ts.st t ∧ (∀ b ∈ ts.st.bs, t ∉ b.ids) ∧ ∀ w ∈ ts.st.hist, w.bid = t → w ∈ ts.st.done
theorem int_settled_waits {A : App V} (hA : A.WF) {ts : TSt V} (h : TReach A ts) {t : Nat}
    (hp : (t, false) ∈ ts.proms) : (∃ b ∈ ts.st.bs, t ∈ b.ids) ∧ ¬ Cmtd ts.st t
theorem int_settled_merged {A : App V} (hA : A.WF) {ts : TSt V} (h : TReach A ts) (i : TIn V) {t : Nat}
    {b : Batch V} (hb : b ∈ ts.st.bs) (htb : t ∈ b.ids) (hr : (t, true) ∈ (tstep A ts i).proms) :
    ∃ ext, (tstep A ts i).st.log = ts.st.log ++ ext ∧ ∃ ids, Ev.commit ids ∈ ext ∧ b.id ∈ ids ∧ ∀ k ∈ b.ids, k ∈ ids
theorem int_settled_idle {A : App V} (hA : A.WF) {ts : TSt V} (h : TReach A ts) :
    (ts.st.clock, true) ∈ (tstep A ts (.settled [])).proms
```

A resolved promise belongs to a committed batch whose writes are all applied ([[ref:async.settled.resolves]], step 8 of [[ref:sec-commitbatch]]); a promise that has not resolved belongs to a batch that is still open and not committed; the input at which the promise of a batch, or of a batch merged into it, resolves commits that batch together with every batch merged into it ([[ref:async.settled.merged]], step 4 of [[ref:sec-mergebatch]]); with `resolveP`, these say that a promise resolves exactly at the input that commits its batch. `settled()` without a change resolves at once: [[ref:sec-ensurebatch]] creates a batch without writes, which has no pending work and overlaps no batch, so [[ref:sec-commitbatch]] commits it at once and resolves its promise (step 8). This is stronger than [[ref:async.settled.idle]], which requires it only when no work is pending: other batches may still wait for their async work.

### `AbortSignal` objects {#sec-annex-d-async-int-signal}

`DSig R` is an `AbortSignal` of the DOM Standard: its abort reason (`none` stands for undefined) and the number of times its abort steps ran. `signalAbort` transcribes the algorithm "signal abort" (return if the signal is aborted; set the reason; run the abort steps, which fire `abort`); the DOM Standard is an external standard and the transcription is not proved. `ASt` is the observed machine (`OSt`) with a signal object per evaluation; after every input, `abortAll` calls `signalAbort` with the runtime's reason `rsn`, a parameter, on the signal of every evaluation that the specification has aborted (`signalOf`, [[ref:sec-annex-d-async-ext-signal]]). In every reachable state:

```lean
theorem int_signal_state {R : Type} {A : App V} {rsn : R} {a : ASt V R} (h : AReach A rsn a) (x : Rid) :
    a.sigs x = if (signalOf a.o x).aborted then ⟨some rsn, 1⟩ else ⟨none, 0⟩
theorem int_signal_aborted {R : Type} {A : App V} {rsn : R} {a : ASt V R} (h : AReach A rsn a) (x : Rid) :
    (a.sigs x).aborted = (signalOf a.o x).aborted
theorem int_signal_reason {R : Type} {A : App V} {rsn : R} {a : ASt V R} (h : AReach A rsn a) (x : Rid) :
    ((a.sigs x).aborted = true → (a.sigs x).reason = some rsn) ∧
      ((a.sigs x).aborted = false → (a.sigs x).reason = none)
theorem int_signal_event_once {R : Type} {A : App V} {rsn : R} {a : ASt V R} (h : AReach A rsn a) (x : Rid) :
    (a.sigs x).fired = if (a.sigs x).aborted then 1 else 0
theorem int_signal_stable {R : Type} {A : App V} {rsn : R} {a : ASt V R} (h : AReach A rsn a) (e : OEvent V)
    (x : Rid) (hx : (a.sigs x).aborted = true) : (astep A rsn a e).sigs x = a.sigs x
theorem int_signal_throw {R : Type} {A : App V} {rsn : R} {a : ASt V R} (h : AReach A rsn a) (x : Rid) :
    (a.sigs x).throwIfAborted = if (signalOf a.o x).aborted then .error rsn else .ok ()
theorem int_signal_listener_obsolete {R : Type} {A : App V} (hA : A.WF) {rsn : R} {a : ASt V R}
    (h : AReach A rsn a) {x : Rid} (hf : (a.sigs x).fired = 1) (hc : x ∉ a.o.cmt) :
    NotLive a.o.st x ∧ pendingRid a.o.st x = false ∧ ∀ v, step A a.o.st (.resolve x v) = a.o.st
```

Since `abortAll` calls "signal abort" exactly on the evaluations for which `signalOf` holds, the first six theorems follow from that construction, from `ext_signal_sticky` and from step 1 of the transcribed DOM algorithm: the `aborted` attribute is `signalOf`, which [[ref:sec-annex-d-async-ext-signal]] already relates to [[ref:async.abort.rerun]]; the reason is `rsn` when the signal is aborted and undefined otherwise, and never changes; `abort` is dispatched once per aborted signal; and `throwIfAborted()` throws the reason. They are a transcription of the `AbortSignal` interface on top of the model, not properties of the specification. That the reason is an `Error` object ([[ref:async.abort.reason]]) is a requirement on the value that the runtime chooses; `rsn` is a parameter and the requirement is not proved. The one result about the specification's machine is `int_signal_listener_obsolete`, a corollary of `ext_spec_abort_dead`: when the `abort` listeners of an evaluation that is not a replaced committed evaluation run, the evaluation is obsolete: it is no run of an open batch nor a held run, and its settlement, with any outcome, changes nothing ([[ref:async.abort.discard-outcome]]).

### Hydration with root async work and script steps {#sec-annex-d-async-int-hydrate}

The extended model states hydration only for programs whose root unit has no async work (`RootFree`, [[ref:sec-annex-d-async-ext-hydrate]]), because the machine reveals the units only after the root unit. `hdocH` is the document during a hydration of every program (`HReach`: from mounting, the held runs settle with the outcome `out` that the server awaited): a boundary shows (`hR`) when it is the root, when the machine has revealed it, or when it is a unit whose parent shows and whose own held runs have all settled (`hrev`); a shown expression has the committed value once its boundary is revealed, the server's value (`sval`) in the root, and otherwise the outcome of its held run. For every program with `A.WF` and every reachable state of a hydration:

```lean
theorem int_hydrate_doc {A : App V} (hA : A.WF) {out : Nat → V → V} {st : St V} (h : HReach A out st) :
    hdocH A out st = renderT A.snip (KS A out) (svals A out) (fun B => decide (B ∈ hR A st)) A.tmpl 0
theorem int_hydrate_agrees {A : App V} (hA : A.WF) {out : Nat → V → V} {st : St V} (h : HReach A out st)
    (h0 : 0 ∈ st.rev) : dom A st = some (hdocH A out st)
theorem int_hydrate_server {A : App V} (hA : A.WF) {out : Nat → V → V} {st : St V} (h : HReach A out st)
    (hn : ∀ B ∈ hR A st, B = 0 ∨ A.snip B = false) : hdocH A out st = ssrAwait A out
theorem int_hydrate_boundary {A : App V} (hA : A.WF) {out : Nat → V → V} {st : St V} (_h : HReach A out st)
    {B : Nat} (hB : B < A.nB) (hB0 : B ≠ 0) :
    B ∈ hR A st ↔ B ∈ st.rev ∨ (A.unit B = true ∧ A.rpar B ∈ hR A st ∧
      ∀ j < A.nA, A.pb j = B → ∃ r, ownRun st.held j = some r ∧ r.out.isSome = true)
theorem int_hydrate_final {A : App V} (hA : A.WF) {out : Nat → V → V} {st : St V} (h : HReach A out st)
    (hz : ∀ B, pendingIn A st B = 0) :
    hdocH A out st = renderT A.snip (KS A out) (svals A out) (fun B => decide (B < A.nB)) A.tmpl 0
```

The key lemma, `hydrate_held_val`, shows by strong induction over the expressions that a settled held run of a hydration has the server's value: the client's requests are the server's. With it, at every point of a hydration, the document is the server's rendering, with the values the server awaited, of the boundaries that show ([[ref:async.hydrate.resolved]], for the document); it is the machine's DOM once the root content is shown (`int_hydrate_agrees`); once nothing is pending, every boundary shows the server's content ([[ref:async.hydrate.pending]]). Two parts hold by construction and are not evidence for the requirements: `hval` gives the root expressions the server value until the root content shows and `HReach` settles the client's runs with the server's outcomes, so `int_hydrate_server` (the document is the server output while no shown boundary other than the root has a `pending` snippet) is a congruence of `renderT`, and a mismatch cannot be expressed; `int_hydrate_boundary` is the definition of `hrev`. `int_hydrate_server` is about the client's document, not the server output of [[ref:async.ssr.await-render]], which `full_ssr_order` ([[ref:sec-annex-d-async-full]]) covers. `hrev` is an overlay for the document, taken from the behaviour of the reference implementation (findings); the machine itself (`st.rev`, `dom`, the pending counts) still reveals units only after the root unit.

### Not proved {#sec-annex-d-async-int-not-proved}

The following topics of the area are not formalized by these models:

- that the abort reason is an `Error` object ([[ref:async.abort.reason]]): the reason is a parameter; the `AbortSignal` interface is transcribed, not proved;
- the dependencies of an expression per view, other than through the machine's existing validation;
- blocks (`{#if}`, `{#each}`) with async work, rejections and error boundaries, the display and destruction of the `failed` snippet, and destroyed work ([[ref:async.pending.destroyed-work]]);
- content that shows its `pending` snippet and `$effect.pending()` there;
- step 3 of [[ref:sec-commitbatch]] for evaluations with the current value, and the unblocking of blocked evaluations: the observations decide them with `extraEval` ([[ref:sec-annex-d-async-ext-spec]]), which compares the dependencies of the committed value, not those of the run that is replaced (findings, below);
- the view and the validation of a batch whose write is superseded by a later committed write (findings, below);
- the root content as more than a unit (the machine still commits an update made before the root content is shown at once), and the order in which the machine itself reveals units during hydration;
- the promises of `settled()` of discarded batches, and the rejection of `settled()`: step 9.a of [[ref:sec-commitbatch]] discards only forks and batches without writes, since step 5 leaves no earlier open batch that is not a fork and overlaps the committed batch, and the machine discards neither;
- the hydration of nodes that differ from the server output (mismatches), since the client and the server compute the same values in the model.

### The executable {#sec-annex-d-async-int-executable}

`svelte-model async-int` reads the programs of `async-full` ([[ref:sec-annex-d-async-full-executable]]) with one more input, `settled` (an update whose task also calls `settled()`; with no writes, a call without a current batch). It runs the observations with the promises (`resolveP`) and the signal objects (`abortAll`, with the reason `()` standing for the runtime's `Error`), and writes after mounting and after each input the DOM, the pending keys, every promise as `[id, resolved]`, every evaluation that requested a signal as `[expression, request, aborted, fired]`, and the flags of `async-ext`, with four more: `asyncOverlap` is also set when the case arises before validation and settlement of an input; `blockedRep` is set when an abort of the specification waits for a blocked replacement, or when a blocked run of an expression that requested a signal is evaluated with the current value (`extraEval`); and `superseded` is set when an open batch has a write that a later committed write supersedes, or when an input commits a batch that carries, through a merge, a write coming after a write of another open batch to the same source (`skipW`, `supStep`); and `rebaseLit` is set when a step of an input replaces the committed evaluation of an expression `j` while an open batch that has no run of `j` keeps a run of an expression gated by `j` (findings). It also writes the server output and the documents `hdocH` of a hydration in which the started held runs settle in the order given by `hydrate`.

### Generated tests {#sec-annex-d-async-int-tests}

`node tools/gen-lean-async-int-tests.js` writes into `tests/suite/90-formal-async-int/` (`experimental.async`) 60 tests:

- `settled-*` (20 programs without `pending` snippets): after every input, the DOM is the model's and the promises of `settled()` that have resolved are exactly the model's resolved promises; once every promise has settled, every promise of `settled()` has resolved. A promise that has not resolved is required by [[ref:async.settled.resolves]] (it resolves after the commit); a promise that has resolved at the commit of its batch by step 8 of [[ref:sec-commitbatch]], and for a merged batch by [[ref:async.settled.merged]] and step 4 of [[ref:sec-mergebatch]]; a call without a change that resolves at once by [[ref:sec-ensurebatch]] and [[ref:sec-commitbatch]], and by [[ref:async.settled.idle]] when no work is pending.
- `signal-*` (20 programs where most expressions request a signal, the first 20 of 100 candidates in which at least one aborted signal is compared): after every input, `getAbortSignal()` has been called once per evaluation of the model that requested a signal, with the same expression and request ([[ref:sec-getabortsignal]], step 5); the calls and the evaluations with the same key are matched in order, and every signal is aborted exactly when the model aborted it ([[ref:async.abort.rerun]]), with its `abort` event dispatched once; the reason of an aborted signal is an `Error` ([[ref:async.abort.reason]], checked by the tests only). `throwIfAborted()` and the stability of the reason are the platform's and are not asserted.
- `hydrate-*` (20 programs with async work in the root content and script steps; 14 of them have script steps, and in 14 a boundary shows before the root work has settled; modes `server` and `hydrate`): the server output is `ssrAwait`, the document after each settlement of the client is `hdocH`, and the root paragraph of the server is kept ([[ref:async.hydrate.resolved]], [[ref:async.ssr.await-render]], [[ref:async.hydrate.pending]]).

The inputs compared are cut at the first input flagged `unmerged`, `asyncOverlap`, `depsDiffer`, `heldBatch`, `blockedRep`, `superseded` or `rebaseLit`: 249 inputs of `settled-*` are compared (8 programs are cut early: 3 at `blockedRep`, 1 at `superseded`, 4 at `rebaseLit`) and 221 of `signal-*` (4 are cut early: 3 at `asyncOverlap`, 1 at `blockedRep`). `rebaseLit` flags a step that replaces the committed evaluation of an expression `j` while an open batch without a run of `j` keeps a run of an expression gated by `j` (a script step); it is a sufficient condition for the case `settled-01-003` of the findings, not a characterization, and it also cuts 3 programs on which the reference implementation was not seen to differ.

Against svelte 5.59.2, the 60 tests (80 runs) pass. `settled-01-003`, which failed before the cut `rebaseLit`, is described in the findings.

### Findings {#sec-annex-d-async-int-findings}

- **Hydration order, for the document.** The reference implementation shows a boundary whose own work has settled while the root work or a script step is still pending. The first version of `hdocH`, in which every unit waits for the root, failed 15 of the 20 `hydrate-*` tests; with `hrev`, all pass. This replaces the simplification "Hydration order" of [[ref:sec-annex-d-async-ext-simplifications]] for the document only: the machine's `rev`, `dom` and pending counts keep the order of that simplification.
- **Evaluations with the current value** (`signal-01-001` and `signal-01-011` of an earlier generation, before the cut `blockedRep`). In both, `extraEval` decides against the reference implementation, which is consistent with [[ref:sec-createasyncexpression]] and [[ref:async.abort.rerun]]. In the first, a batch writes a source that a pending async derived reads; an expression that reads the derived and a source written only by an earlier open batch is not evaluated again by the reference implementation (none of its dependencies changed in the batch), while `extraEval`, which compares with the committed value, evaluates it with the current value and aborts the earlier batch's run. In the second, after an independent batch is committed, the reference implementation evaluates such an expression again, in the view of a later batch, with the current value of the pending derived, and aborts the run of the earlier batch; `extraEval` finds no difference with the committed value, so the blocked run starts nothing. Comparing with the dependencies of the run that is replaced would, by our hypothesis, decide both as the reference implementation does; this was not checked in the Lean code.
- **Evaluations again after a commit** (`settled-01-003`, now cut at `rebaseLit`). After the batch that writes `s0 = 20` is committed, the reference implementation evaluates the async derived `a0 = await q(0, s0)` again, in the view of the later batch that writes `s2 = 42, s1 = 11` (call `0:20`, the request just committed), and again with `0:30` after the batch that writes `s0 = 30` is committed; the later batch, whose run of an expression gated by the script step `a0` waits for them, is committed only after they settle, whereas the model commits it at step 15. `a0` does not depend on that batch's writes, so the validation of [[ref:sec-async-batch-view]] does not evaluate it again. This is the case `gen-01-005` of [[ref:sec-annex-d-async-full-tests]]. [[ref:async.batch.rebase]] used to ask for the evaluation, in contradiction to that clause; it now covers only the expressions that depend on a change of the batch, and whether the others are evaluated again is implementation-defined. So the model and the reference implementation both conform, and the executable cuts the inputs at this case (`rebaseLit`) instead of asserting the model's commit.
- **A write superseded by a merge past an open batch** (`settled-01-016`, now cut at `superseded`; minimized to three batches B1: `s1 = 11`; B2: `settled()` with `s0 = 30`; B3: `s0 = 40, s1 = 21`, where expression 2 reads `s1` and requests a signal). B3's run of expression 2 replaces B1's, so step 3 of [[ref:sec-commitbatch]] merges B3 into B1, past B2, which B3 also overlaps (the reference implementation logs the merge of B3 into B1). When B1 is committed, the committed `s0` is B3's 40, which comes after B2's write of 30 in the order of [[ref:sec-async-batch-view]]. B2 is later than B1, so step 9.a does not discard it, and B2 is not merged, so [[ref:async.settled.merged]] does not apply; its promise resolves when B2 itself is committed. The specification left two questions open, which are now settled. (1) The view of B2 gave "the latest of the writes by B and by the batches included in its view", so `s0 = 30`, and committing B2 would have made 30 current again, undoing the later write of B3; neither the reference implementation (its later writer keeps 40) nor the model (writes ordered by batch id) does so. [[ref:sec-async-batch-view]] and step 6 of [[ref:sec-commitbatch]] now say that such a committed write supersedes B2's write. (2) Whether the expressions that read only a superseded write of B2 are validated again: the reference implementation evaluates them again with the committed requests (`0:347`, `1:40`, `3:2776`), and B2, with its promise, waits for them (the DOM does not change); the model finds that they no longer depend on a change of B2 and commits B2 at once. This is now implementation-defined ([[ref:sec-annex-e-async-list]]), and the inputs are still cut at `superseded`. Earlier reports of this case are corrected: the promise is not of a discarded batch (step 9.a), and the reference implementation does not deviate from [[ref:async.settled.merged]].
- **Implementation-defined async overlap** (`signal-01-004` of an earlier generation). The reference implementation treats the recorded outcomes of the same async expression as an overlap ([[ref:sec-annex-e-async]]); `asyncOverlap` is now also set before settlement, so the case is cut.

### Simplifications {#sec-annex-d-async-int-simplifications}

- **Signal objects** have one reason, a parameter, the same for every abort, and no listeners other than the count of `abort` events; `AbortSignal.any`, `timeout` and the abort algorithms of other specifications are not modelled. "Signal abort" is transcribed from the DOM Standard, not proved.
- **`settled()`** is called only in the task of an update (the input `settled`), or without a change; the order in which the promises resolve within one input is not modelled.
- **Hydration**: the client's values are the server's (`out`) by construction; `hdocH` is stated for the document, not for the identity of its nodes; a unit is shown with `hrev` from the settlement of its own held runs only, as the reference implementation does in the tests, which [[ref:sec-createboundarycontent]] does not state for hydration, and the machine's own order of revealing units is unchanged.
- **Executable cuts**: `blockedRep`, `superseded` and `rebaseLit` cut the inputs at cases that the observations decide differently from the specification, or that the specification leaves open (findings), instead of modelling them.

## Row 08 models: `AbortSignal` as a parameter, step 3 for evaluations with the current value, destroyed content {#sec-annex-d-async-row08}

These models close items of row 08 of [[ref:sec-annex-d-coverage]]. Each is connected to a machine above without changing it: the observed machine of [[ref:sec-annex-d-async-ext-spec]] (`ostep`), or the extended machine of [[ref:sec-annex-d-async-full]] (`step`, `pre`, `revalAll`, `advance`, `mergeSt`, and its invariant `Inv` with its preservation lemmas). They are in the namespace `SvelteAsync.Full.Row08`, and their theorems are invariants of the states that the models reach, unless stated otherwise. The three models are each connected to a machine above, not to each other: the world of signals follows `ostep`, not the machine of `Row08Merge.lean`, and neither has destroyed content.

| File | Content |
| --- | --- |
| `SvelteAsync/Row08Dom.lean` | the `AbortSignal` interface of the DOM Standard as an oracle parameter (`Dom`, `Dom.Lawful`), the evaluations that request a signal (`EvalId`: runs and evaluations with the current value), the machine with a world of signals (`DSt`, `dstep`, `DReach`), the invariant `WI`, the theorems `row08_dom_*`, and a world that satisfies the laws (`Dc`, `Dc_lawful`, `wd0_fresh`) |
| `SvelteAsync/Row08Merge.lean` | the machine with step 3 of [[ref:sec-commitbatch]] for evaluations with the current value (`curConflict`, `advM`, `stepM`, `MReach`), the invariant `MInv` and the theorems `row08_merge_*` |
| `SvelteAsync/Row08Withdraw.lean` | the termination of the settlement of started pending runs: the potential `pot`, the bound `wbound`, and `wbound_step` |
| `SvelteAsync/Row08Fail.lean` | failed boundaries with the destruction of their content and the withdrawal of their work (`ZSt`, `withdraw`, `rounds`, `zstep`, `ZReach`), the invariant `ZInv`, the DOM with the `failed` snippets (`domZ`) and the theorems `row08_fail_*` |
| `SvelteAsync/Row08Exe.lean` | the command `async-row08` of `svelte-model`, modes `merge`, `fail` and `dom` |
| `SvelteAsync/AxiomsRow08.lean` | `#guard_msgs` of `#print axioms` for every theorem of the four model files: 129, the 98 stated theorems and the 31 fields of `Dom.Lawful`, `WI`, `MInv`, `RunsLe`, `RoundsPost` and `ZInv` |
| `tools/gen-lean-async-row08-tests.js` | the generator of `tests/suite/90-formal-async-row08/` |
| `tools/lean-async-row08-run.lean` | the command through `lake env lean --run` |

### `AbortSignal` as a parameter {#sec-annex-d-async-row08-dom}

The DOM Standard is an external standard, like ECMAScript and CSS, so it is a parameter, not a transcription ([[ref:sec-annex-d-async-int-signal]] transcribes "signal abort" for the signals the specification aborts). `Dom E W R` is a world `W` of signals with JavaScript values `R`, for evaluations of type `E`: the reason, the number of times the abort steps ran, the sources and the dependence of every signal, "signal abort" on the signal of a controller, and `AbortSignal.any`. `Dom.Lawful` states only the requirements of the DOM Standard that the proofs use ("signal abort", steps 1 to 5, including the dependent signals; "create a dependent abort signal"), and `Dom.Fresh` a world without signals. `Dc` is a world of functions that satisfies them (`Dc_lawful`, `wd0_fresh`), so the theorems do not hold vacuously; the executable uses it. The evaluations that request a signal are the runs of the machine (`EvalId.run`) and the evaluations with the current value that the specification starts and the machine only observes (`EvalId.cur`). `DSt` is the observed machine with a world; after each input of the machine the runtime aborts, with the reason `rsn`, the controller of every evaluation that the specification has aborted (`abortedEvals`: `signalOf` for runs, the replaced evaluations with the current value `cab` for the others); between inputs, user code creates controllers, aborts them with any reason, and combines any signals, those of evaluations included, with `AbortSignal.any`. That an `Error` is an `Error` is an ECMAScript predicate `isErr`, also a parameter. For every lawful world and every reachable state:

```lean
theorem row08_dom_spec_signal (hL : D.Lawful) (hF : D.Fresh w0) {s : DSt V W} (h : DReach A D rsn w0 s)
    (x : EvalId V) :
    D.aborted s.w (.spec x) = abS s.o x ∧
    D.reason s.w (.spec x) = (if abS s.o x then some rsn else none) ∧
    D.fired s.w (.spec x) = (if abS s.o x then 1 else 0)
theorem row08_dom_reason_error (hL : D.Lawful) (hF : D.Fresh w0) {isErr : R → Prop} (hE : isErr rsn)
    {s : DSt V W} (h : DReach A D rsn w0 s) (x : EvalId V) (hx : D.aborted s.w (.spec x) = true) :
    ∃ r, D.reason s.w (.spec x) = some r ∧ D.throwIfAborted s.w (.spec x) = .error r ∧ isErr r
theorem row08_dom_any_follows (hL : D.Lawful) (hF : D.Fresh w0) {s : DSt V W} (h : DReach A D rsn w0 s)
    {n : Nat} {hs : List (H (EvalId V))} (hp : (n, hs) ∈ s.anys) (hc : ∀ g ∈ hs, D.dependent s.w g = false)
    {x : EvalId V} (hx : H.spec x ∈ hs) (hab : abS s.o x = true) :
    D.aborted s.w (.user n) = true
theorem row08_dom_any_reason (hL : D.Lawful) (hF : D.Fresh w0) {isErr : R → Prop} (hE : isErr rsn)
    {s : DSt V W} (h : DReach A D rsn w0 s) {n : Nat} {hs : List (H (EvalId V))} (hp : (n, hs) ∈ s.anys)
    (hsp : ∀ g ∈ hs, ∃ x, g = .spec x) :
    (D.aborted s.w (.user n) = true ↔ ∃ x, H.spec x ∈ hs ∧ abS s.o x = true) ∧
    ∀ r, D.reason s.w (.user n) = some r → r = rsn ∧ isErr r
theorem row08_dom_user_frame (hL : D.Lawful) (hF : D.Fresh w0) {s : DSt V W} (h : DReach A D rsn w0 s)
    (i : DIn V R) (hi : ∀ e, i ≠ .mach e) (x : EvalId V) :
    (dstep A D rsn s i).o = s.o ∧ D.reason (dstep A D rsn s i).w (.spec x) = D.reason s.w (.spec x) ∧
      D.fired (dstep A D rsn s i).w (.spec x) = D.fired s.w (.spec x)
theorem Dc_lawful (E R : Type) [DecidableEq E] : (Dc E R).Lawful
```

`abS` is `signalOf` for a run and membership in `cab` for an evaluation with the current value (`row08_dom_run_signal`, `row08_dom_cur_signal`). `row08_dom_any_obsolete` adds that the `abort` listeners of a signal made only of signals of evaluations see an aborted evaluation, which, for a run that is not a replaced committed evaluation, is no run of an open batch nor a held run (as `int_signal_listener_obsolete`). The proofs rest on the invariant `WI` of the world (`dreach_wi`): it relates the world to the aborted evaluations and to every call of `AbortSignal.any`, through every interleaving. What is proved is the propagation: whatever user code does, the signal of an evaluation is in the state that the observed machine gives it, and every reason that user code can observe through it, through `throwIfAborted()` or through a signal made of such signals, is the runtime's reason. That the runtime's reason is an `Error` ([[ref:async.abort.reason]]) remains the hypothesis `isErr rsn`: the specification states it as a requirement on the value that the runtime passes, not as a consequence of its algorithms.

### Step 3 of CommitBatch for evaluations with the current value {#sec-annex-d-async-row08-merge}

The extended machine merges two batches at once only when both have a started run of an expression that calls `getAbortSignal()`; when one of the evaluations is one the specification makes with the current value (a blocked run for which `specStarted` holds, [[ref:sec-annex-d-async-ext-spec]]), `async-ext` only flags the case (`unmerged`). `stepM` is the extended machine with one more operation of settlement, tried first: such a pair (`curConflict`) merges the later batch into the earlier one with the machine's own `mergeSt` (which aborts the replaced started runs), and validates everything again. The invariants of the extended machine are proved for every reachable state of `stepM` from the machine's own preservation lemmas (`mreach_inv`), so `row08_merge_no_torn_reads`, `row08_merge_dom_coherent`, `row08_merge_pending_or_committed`, `row08_merge_step_wait` and `row08_merge_obsolete_ignored` hold as for the extended machine, and:

```lean
theorem row08_merge_no_conflict {A : App V} (hA : A.WF) {st : St V} (h : MReach A st) :
    ∀ b ∈ st.bs, ∀ a ∈ st.bs, earlier b a = true → ∀ j < A.nA, A.sig j = true →
      ∀ r r2, ownRun a.runs j = some r → ownRun b.runs j = some r2 →
        ¬(specStarted A st a r = true ∧ specStarted A st b r2 = true)
theorem row08_merge_nosig (A : App V) (hs : ∀ j, A.sig j = false) :
    initM A = init A ∧ ∀ st e, stepM A st e = step A st e
theorem row08_merge_only_cur (A : App V) {st st' : St V} (he : advM A st = some st') :
    advance A st = some st' ∨ ∃ b ∈ st.bs, ∃ a ∈ st.bs, earlier b a = true ∧
      (∃ j < A.nA, A.sig j = true ∧ ∃ r r2, ownRun a.runs j = some r ∧ ownRun b.runs j = some r2 ∧
        specStarted A st a r = true ∧ specStarted A st b r2 = true ∧ (r.blk || r2.blk) = true) ∧
      st' = revalAll A (mergeSt A st a b)
```

No open batch and earlier open batch included in its view both have an evaluation, started in the specification, of the same expression that calls `getAbortSignal()` ([[ref:sec-commitbatch]], step 3; [[ref:async.abort.discard-outcome]]), whether the evaluations are started runs or evaluations with the current value; without `getAbortSignal()` the machine is the extended machine; and every operation that the machine adds is such a merge (`row08_merge_only_cur` is a property of one operation from any state, not an invariant). `row08_merge_no_conflict` is the exit condition of the settlement loop; what makes it an invariant is that settlement terminates (`measure_mergeSt`) and that `MInv` is preserved.

### Destroyed content {#sec-annex-d-async-row08-fail}

`ZSt` is the extended machine with the failed boundaries and the withdrawn runs. A boundary fails when a rejection of an expression that is not destroyed is committed (`failNowX`; `isRej`, `eb`, and `inB B j`, which expressions a failed boundary destroys, are parameters, `FP`). After each input, the runtime runs rounds (`rounds`): the boundaries that handle a committed rejection fail (`addFail`), then every started pending run of a destroyed expression, of a batch or held, is withdrawn, one at a time (`withdraw`): it is settled with the machine's own input `resolve` and the committed value of the expression (or the default value); rounds continue while the commits of a withdrawal fail a further boundary. The machine's state is therefore always a reachable state of the extended machine. Both loops have fuel, and the fuel is proved sufficient: in every reachable state, the settlement of a started pending run decreases `wbound` (`wbound_step`, Row08Withdraw.lean: either settlement commits, merges or reveals something and the machine's `measure` decreases, or validation again replaces no run that has an outcome and starts no run for an expression that had none, so the number of expressions without outcome decreases), so `withdraw` with fuel `wbound + 1` completes (`withdraw_complete`); and every further round fails a new boundary among the `eb j`, so `A.nA + 1` rounds suffice (`rounds_spec`). No theorem assumes that a loop completed. In every reachable state (`zreach_inv`, `ZInv`):

```lean
theorem row08_fail_commit {A : App V} (hA : A.WF) {P : FP V} {f : ZSt V} (h : ZReach A P f)
    {j : Nat} (hj : j < A.nA) (hd : dz P.inB f.failed j = false) {c : Shown V} (hc : f.st.shown j = some c)
    (hr : P.isRej c.val = true) : P.eb j ∈ f.failed
theorem row08_fail_cause {A : App V} (hA : A.WF) {P : FP V} {f : ZSt V} (h : ZReach A P f) (e : Event V)
    {B : Nat} (hB : B ∉ f.failed) (hB' : B ∈ (zstep A P f e).failed) :
    ∃ j < A.nA, P.eb j = B ∧ dz P.inB f.failed j = false ∧
      (∀ c, f.st.shown j = some c → P.isRej c.val = false) ∧
      ∃ s, Reach A s ∧ Follows s (zstep A P f e).st ∧ (∃ c, s.shown j = some c ∧ P.isRej c.val = true) ∧
        ∃ ext, s.log = f.st.log ++ ext ∧ ((∃ ids, Ev.commit ids ∈ ext) ∨ ∃ U, Ev.reveal U ∈ ext)
theorem row08_fail_withdrawn {A : App V} (hA : A.WF) {P : FP V} {f : ZSt V} (h : ZReach A P f) :
    (∀ b ∈ f.st.bs, ∀ r ∈ b.runs, r.blk = false → r.out = none → dz P.inB f.failed r.rid.expr = false) ∧
    (∀ r ∈ f.st.held, r.blk = false → r.out = none → dz P.inB f.failed r.rid.expr = false)
theorem row08_fail_pending_live {A : App V} (hA : A.WF) {P : FP V} {f : ZSt V} (h : ZReach A P f) (B : Nat) :
    pendingIn A f.st B = pendingLive A P f B
theorem row08_fail_waits_live {A : App V} (hA : A.WF) {P : FP V} {f : ZSt V} (h : ZReach A P f) :
    ∀ b ∈ f.st.bs, ∃ r ∈ b.runs, r.out = none ∧ r.blk = false ∧ dz P.inB f.failed r.rid.expr = false
theorem row08_fail_obsolete {A : App V} (hA : A.WF) {P : FP V} {f : ZSt V} (h : ZReach A P f) (x : Rid) (v : V)
    (hp : pendingRid f.st x = false) : zstep A P f (.resolve x v) = f
theorem row08_fail_shown {A : App V} (hA : A.WF) {P : FP V} {f : ZSt V} (h : ZReach A P f) (j : Nat) (hj : j < A.nA) :
    (dz P.inB f.failed j = true → shownX A P f j = none) ∧
    (dz P.inB f.failed j = false → A.pb j ∈ f.st.rev → ∃ c, shownX A P f j = some c.val ∧ f.st.shown j = some c ∧
      (∀ q ∈ c.deps, K A f.st q.1 = q.2) ∧ c.req = (A.req j).eval (K A f.st) ∧ c.rid ∉ f.wd ∧
      (P.Scoped A → ∀ k u, (Key.asy k, u) ∈ c.deps → dz P.inB f.failed k = false ∧
        ∃ c', f.st.shown k = some c' ∧ c'.val = u ∧ c'.rid ∉ f.wd))
theorem row08_fail_dom_nofail (A : App V) (f : ZSt V) (hf : f.failed = []) :
    domZ A f = (dom A f.st).map (·.map ZTok.d)
```

Every committed rejection of an expression that is not destroyed has failed its boundary, and conversely a boundary that an input fails handles an expression that was not destroyed and whose committed outcome, in a reachable state of the machine reached during the input after a commit or a reveal, is a rejection, while before the input it was not ([[ref:async.error.boundary]], [[ref:async.batch.wait]]); a failed boundary stays failed (`zstep_failed_mono`). Destroyed work is withdrawn, stops counting for `$effect.pending()`, and no batch waits for it: every open batch has a started pending run of an expression that is not destroyed ([[ref:async.pending.destroyed-work]], [[ref:sec-createasyncexpression]] step 3; `row08_fail_waits_live` follows a blocked run down the runs it waits for, `full_blocked_waits`); the settlement of withdrawn or obsolete work changes nothing ([[ref:async.expr.destroyed]]). What is shown outside failed boundaries is computed in the real world, and is never the outcome of a withdrawn run; with `FP.Scoped` (an expression that can read an expression destroyed by `B` is itself destroyed by `B`, which the scoping of the content of a boundary gives), every async value it read is the committed value of an expression that is not destroyed, never a withdrawal's placeholder. `domZ` renders the template with each failed boundary as its `failed` snippet in place of its content (whether or not it shows its `pending` snippet); without a failed boundary it is the machine's DOM.

### The executable and the generated tests {#sec-annex-d-async-row08-tests}

`svelte-model async-row08` reads the programs of `async-full` with `mode`: `merge` runs `stepM` and writes the DOM, the started pending runs and whether the input merged batches for an evaluation with the current value (`curMerge`), with the flags of `async-int`; `fail` runs `zstep` with negative outcomes as rejections (input `reject` as in `async-ext`), the nearest boundary as the boundary that handles the errors and a failed boundary destroying the expressions of the boundaries it encloses, and writes `domZ` (a failed boundary `B` as the token `fail:B`), the failed boundaries, the work that is not destroyed, the withdrawn runs, `ok` (no destroyed work left, true by `row08_fail_withdrawn`, checked by the generator) and the flags of `async-ext`; the outcome it reports for a rejection of content that does not show yet is marked; `dom` runs the observations of `async-int` in step with `dstep` over the world `Dc`, with the user code of the tests (`AbortSignal.any([signal])`, a controller, `AbortSignal.any([signal, user.signal])` for every new evaluation, and the abort of every controller with the reason `"user"` from input `userAt` on), and writes for every evaluation the state and reason of each signal.

`node tools/gen-lean-async-row08-tests.js` writes 49 tests (seed 1): `merge-scenario-current-value` and `merge-scenario-no-signal` (the program `{s1} {await q(1, s1 + a0, signal)}` with `a0 = $derived(await q(0, s0))`, with and without `getAbortSignal()`: with it, after `s1 = 1` and then `s1 = 2, s0 = 5`, the settlement of the first batch's run changes nothing, and the two batches are committed together), 20 `merge-*` (random programs in which a merge for an evaluation with the current value happens, compared after every input up to the first commit after the merge, and cut at the flags of `async-int`; they observe only the DOM), 16 `fail-*` (random programs with rejections where a boundary fails, every boundary with a `failed` snippet, compared after every input: the DOM of `domZ` and the failed boundaries shown; the test settles only work that is not destroyed; cut at a rejection of content that does not show yet, and at the flags of `async-ext`), and 11 `dom-*` (random programs of `async-int`, the expectations of the mode `dom`: after every input, the signal of each evaluation, `AbortSignal.any([signal])` and `AbortSignal.any([signal, user.signal])` have the state and the reason of the world `Dc`, the runtime's reason being the signal's own `Error`; halfway, the test aborts every user controller with a string, which aborts no signal of an evaluation). The assertions on the signal and on the identity of the reasons test the implementation; those on the dependent signals and on the user controllers also test the DOM implementation of the test environment. Against svelte 5.59.2 the 49 tests pass. With seeds 2 to 5 (`--count 30`), 304 further tests were run: 297 pass; the 7 failures are analyzed in the findings. No candidate program of `fail` (420 for seeds 1 to 5) left destroyed work.

### Findings {#sec-annex-d-async-row08-findings}

- **An evaluation started again with the request of a run that has just settled** (reference implementation; `fail-03-042` of seed 3, minimized). `d0 = $derived(s2 + s1)`, `<p>{s1} {s2} {await q(d0)}</p>`, `q(n)` settled by the test with `1000 + n`; after mounting and the settlement of `q(0)`: `s1 = 11` (run `q(11)`), `s2 = 22` (a batch that does not overlap it: `q(22)`), settle `q(11)` (the first batch is committed, the paragraph shows `11 0 1011`; the second batch is validated again and runs `q(33)`, replacing `q(22)`), `s2 = 32` (a later batch that overlaps the second: `q(43)`), settle `q(33)`. The second batch then has no pending work left and no earlier open batch overlaps it, so it must be committed and the paragraph must show `11 22 1033` ([[ref:async.batch.commit]], [[ref:async.batch.overlap]], [[ref:sec-settlerun]] step 5). svelte 5.59.2 instead calls `q(33)` again, with the request of the run that has just settled, and keeps `11 0 1011`; if that second `q(33)` is settled it shows `11 22 1033`, and if `q(43)` settles first it shows `11 32 1043`, so `s2 = 22` is never shown. Without the update `s2 = 32` it shows `11 22 1033` at once. The same call with an identical request after a settlement or an update stops `fail-03-027` (`q(0, 41)` and `q(1, 32)` called again), `fail-03-055` (`q(0, 41)`, `q(0, 51)`, `q(0, 61)` and three `q(2, 24)` called again), `merge-03-023` (`q(0, 94)` called again after it settled) and `merge-02-068` (the update `s0 = 20`, which leaves `d0 = (s0 ? s1 : s1) + 5` at 5, calls `a0`'s `q(0, 5)` and `q(3, 1010)` again, with the requests of the committed values, and the update is not shown).
- **Two settlements in one task combine two batches that do not overlap** (reference implementation; `dom-04-097` of seed 4). `a0 = $derived(await q(0, s1 + s2, signal))`, read by `{await q(2, s1 + (s2 + s1) + a0)}`; at step 10 the test settles, in one task, two evaluations with the same key `2:1022`: an evaluation with the current value of the batch `s0 = 10, s1 = 11`, made obsolete when that batch was merged into the batch `s1 = 21, s0 = 20`, and the evaluation with the current value of the batch `s2 = 22`. Neither settlement changes anything in the specification (the first is obsolete, [[ref:async.abort.discard-outcome]]; the second is replaced by the run the batch waits for). svelte 5.59.2 calls `q(0, 43)`, reading `s1 = 21` and `s2 = 22` from two open batches that do not overlap ([[ref:sec-async-batch-view]]), aborts the signals of `q(0, 21)` and `q(0, 22)`, and later commits both batches together, never showing the state `30 21 0` that the model shows after the commit of the first batch. Settling either of the two evaluations alone gives the model's behaviour, step for step. The order of resolution within one input is a gap of row 08 ([[ref:sec-annex-d-async-int-not-proved]]); the generated tests settle every evaluation of a key at once.
- **An update committed without the evaluation its view requires** (reference implementation, not analyzed further; `merge-05-051` of seed 5). `d0 = $derived(s1 ? s1 : s0 + s2)`, `a0 = $derived(await q(0, d0))`; while the batch `s1 = 21` is open, the update `s0 = 10`, which does not overlap it, changes `d0` from 0 to 10 in its view, so `a0` must be evaluated again with `q(0, 10)`. svelte 5.59.2 calls nothing and shows `s0 = 10` at once, while the await expressions that read `d0` keep their values, consistent with `d0` computed with `s1 = 21` from the other open batch. This is the gap "dependencies per view rather than the shared graph" of row 08.
- **When a rejection inside a boundary that shows its `pending` snippet is handled** (specification). [[ref:async.error.boundary]] now requires that the rejection of work that a pending boundary waits for is handled no later than when the other work that the boundary waits for has settled, and leaves an earlier moment implementation-defined; when this model was written, the text did not say when. svelte 5.59.2, with a boundary with `pending` and `failed` snippets and two pending await expressions `a` and `b`, rejecting `a` while `b` is pending: when `a` and `b` are in the same template node or in sibling nodes of the boundary, it waits for `b` and then shows the `failed` snippet; when `b` is inside a nested boundary that has no `pending` snippet, it shows the `failed` snippet at once, although by [[ref:async.pending.nearest]] the work of `b` belongs to the outer boundary. So the timing depends on whether the remaining work is in a nested boundary, which the requirement allows. The model handles the rejection when the unit is revealed, the latest moment allowed, as `ExtError.lean`; the tests stop at such a rejection.

### Simplifications and what is not proved {#sec-annex-d-async-row08-not-proved}

- **`AbortSignal`**: only the requirements of `Dom.Lawful` are used; `AbortSignal.timeout`, event listeners other than the count of abort steps, and the abort algorithms of other specifications (`fetch`) are not modelled. That the reason is an `Error` is the hypothesis `isErr rsn` (equivalently, in [[ref:sec-annex-d-async-row08-destroy]], the law of an ECMAScript oracle). The world follows the observed machine `ostep`, not `stepM`, so the merges of step 3 for evaluations with the current value are only observed there; the observed machine destroys nothing, so the aborts of [[ref:async.abort.destroy]] are not modelled here (they are in [[ref:sec-annex-d-async-row08-destroy]], over the machine with failed boundaries); the runtime aborts after the whole input and user code acts only between inputs, whereas [[ref:async.abort.rerun]] aborts the replaced evaluation when the new run starts, within the input.
- **Step 3 for evaluations with the current value**: which blocked runs the specification evaluates with the current value is decided by `specStarted`, which compares the dependencies of the committed value, not those of the replaced run ([[ref:sec-annex-d-async-int-findings]]); a chain of replaced batches (step 3.b) is merged one pair at a time. The machine still keeps blocked evaluations blocked: the evaluation with the current value starts no run of the machine, its call and its abort are observations only ([[ref:sec-annex-d-async-ext-spec]]). The signals that the `dom` tests observe come from `ostep`, not from `stepM`.
- **Destroyed content**: the only cause of destruction is a failed boundary (there are no blocks); which expressions a boundary destroys (`inB`) and which boundary handles errors (`eb`) are parameters, constrained only by `FP.Scoped` where a theorem says so; that `inB` agrees with the nesting of the template, so that `domZ` hides exactly the destroyed expressions, is not proved here; it is in [[ref:sec-annex-d-async-row08-nest]], for the parameters taken from the template. The withdrawal settles the destroyed runs with a value that is never shown (`row08_fail_shown`), instead of removing them, and their signals are not aborted in this model ([[ref:async.abort.destroy]]; they are in [[ref:sec-annex-d-async-row08-destroy]]); the `fail` tests do not request signals in failed content. A rejection of content that does not show yet is handled when the content is shown (findings). The `failed` snippet's own content (its arguments, `reset`) is not modelled; `domZ` shows a token in its place.
- **Not addressed by these models** (row 08 Gaps that remain): dependencies per view rather than the shared graph; blocks and destroyed effects other than failed boundaries; content that shows its `pending` snippet evaluated in the views of pending batches; node reuse and mismatches in hydration; `settled()` called outside the task of an update, the order of resolution within one input, and `settled()` of discarded batches; the validation of a batch whose write a later committed write supersedes, and the implementation-defined evaluation again of expressions that do not depend on a change of the batch ([[ref:sec-async-batch-view]]); and the root content as a unit.

## Row 08 models, continued: failed boundaries from the template, signals of destroyed content {#sec-annex-d-async-row08b}

These models move the display of the `failed` snippet, which row 08 of [[ref:sec-annex-d-coverage]] listed as only tested, to the proved part, and close part of its gaps. They are connected to the machine with failed boundaries of [[ref:sec-annex-d-async-row08-fail]] (`zstep`, `ZReach`, `ZInv`, `domZ`), and through it to the extended machine, without changing either; they are in the namespace `SvelteAsync.Full.Row08`, and their theorems are invariants of the reachable states unless stated otherwise.

| File | Content |
| --- | --- |
| `SvelteAsync/Row08Nest.lean` | the boundaries of the template (`BAnc`, `bencl`, `TmplNest`, `NestWF`), the boundary that handles an error (`hb`, `heb`, `heb_spec`), the parameters of the failed boundaries taken from the template (`nestFP`), the DOM with the expressions named (`NTok`, `renderN`, `domN`), the marks of a template (`Mark`, `tMarks`, `visM`), the invariant of the rendering (`Chain`, `HidF`, `RInv`), `nest_scoped`, `row08_nest_dom`, `row08_nest_failed` and `row08_nest_commit` |
| `SvelteAsync/Row08Destroy.lean` | `Error` as an ECMAScript oracle (`ErrO`, `ErrO.Lawful`), the machine with failed boundaries and a world of signals (`liveEvals`, `destroyedBy`, `yAborts`, `YSt`, `ystep`, `YReach`), the invariant `AbInv` and the theorems `row08_destroy_*` |
| `SvelteAsync/Row08bExe.lean` | the command `async-row08b` of `svelte-model`, modes `nest` and `destroy`, the instances that show the hypotheses are satisfiable (`strErr_lawful`, `nested_nestWF`, `nestedAsy_nestWF`, `nested_heb`), and that the parameters of mode `fail` of `async-row08` are those of the template when every boundary handles errors (`encl_eq_bencl`, `fparams_nest`) |
| `SvelteAsync/AxiomsRow08b.lean` | `#guard_msgs` of `#print axioms` for every theorem of the three files: 65, the 55 stated theorems and the 10 fields of `NestWF`, `RInv` and `AbInv` |
| `tools/gen-lean-async-row08b-tests.js` | the generator of `tests/suite/90-formal-async-row08b/` |
| `tools/lean-async-row08b-run.lean` | the command through `lake env lean --run` |

### Failed boundaries from the nesting of the template {#sec-annex-d-async-row08-nest}

[[ref:sec-annex-d-async-row08-fail]] takes as parameters the boundary that handles the errors of an expression (`eb`) and the expressions that a failed boundary destroys (`inB`). Here both come from the template (`nestFP`). The parent `bpar B` of a boundary is the nearest boundary at the position of its `<svelte:boundary>`, and `A.rpar B` the unit there; `TmplNest` checks both on the template token by token, as `App.TmplOK` checks `pb`, `nb` and `rpar`. `NestWF` adds that parents are earlier boundaries and that an expression reads only async signals of expressions whose nearest boundary encloses its own (the async deriveds of its component and of the enclosing content, [[ref:sec-async-derived-runtime]]). A boundary handles errors when `hnd B` holds (a truthy `onerror` or `failed`, [[ref:svelte-boundary.able]]); the boundary that handles the errors of `j` is `heb (A.nb j)`, which walks up the parents from the nearest boundary of `j` to the first one that handles errors, and is the root `0` when there is none. `heb_spec` proves that it is the innermost boundary that handles errors and encloses `j` ([[ref:svelte-boundary.nested]], [[ref:svelte-boundary.no-handler]]), and the root exactly when no such boundary exists. A failed boundary other than the root destroys the expressions whose nearest boundary it encloses ([[ref:svelte-boundary.remove-content]]). An error that no boundary handles is thrown out of the flush ([[ref:async.error.no-boundary]]); the machine records it as the failure of the root `0`, which destroys nothing, and from then on the model no longer follows the specification. `renderN` is `renderZ` with the await expressions named (`renderN_erase`: erased, it is `renderZ`); a mark is an await expression `aw j` or the place `fl B` of the `failed` snippet of a boundary (where a boundary with `onerror` only shows nothing, [[ref:svelte-boundary.onerror-only]]), and `tMarks` lists the marks of a template in order.

```lean
theorem heb_spec {bpar : Nat → Nat} {hnd : Nat → Bool} (hlt : ∀ B, B ≠ 0 → bpar B < B) (C : Nat) :
    BAnc bpar (heb bpar hnd C) C ∧ (heb bpar hnd C = 0 ∨ hnd (heb bpar hnd C) = true) ∧
      (∀ D, D ≠ 0 → hnd D = true → BAnc bpar D C → BAnc bpar D (heb bpar hnd C)) ∧
      (heb bpar hnd C = 0 ↔ ∀ D, D ≠ 0 → hnd D = true → ¬ BAnc bpar D C)
theorem nest_scoped {A : App V} {bpar : Nat → Nat} (hN : NestWF A bpar) (isRej : V → Bool) (hnd : Nat → Bool) :
    (nestFP A isRej bpar hnd).Scoped A
theorem row08_nest_dom {A : App V} (hA : A.WF) {bpar : Nat → Nat} (hN : NestWF A bpar) {isRej : V → Bool}
    {hnd : Nat → Bool} {f : ZSt V} (h : ZReach A (nestFP A isRej bpar hnd) f) (h0 : 0 ∈ f.st.rev) :
    domZ A f = some ((domN A f).map NTok.erase) ∧
    (domN A f).filterMap NTok.mark = (tMarks A.tmpl).filter (visM A bpar f.failed f.st.rev) ∧
    ∀ j v, NTok.aw j v ∈ domN A f → j < A.nA ∧ ∃ c, v = some c.val ∧
      shownX A (nestFP A isRej bpar hnd) f j = some c.val ∧ f.st.shown j = some c ∧ c.rid ∉ f.wd ∧
      ∀ k u, (Key.asy k, u) ∈ c.deps → dz (nestFP A isRej bpar hnd).inB f.failed k = false ∧
        ∃ c', f.st.shown k = some c' ∧ c'.val = u ∧ c'.rid ∉ f.wd
theorem row08_nest_failed {A : App V} (hA : A.WF) {bpar : Nat → Nat} (hN : NestWF A bpar) {isRej : V → Bool}
    {hnd : Nat → Bool} {f : ZSt V} (h : ZReach A (nestFP A isRej bpar hnd) f) {B : Nat} (hB : B ∈ f.failed) :
    ∃ j < A.nA, BAnc bpar B (A.nb j) ∧ (B ≠ 0 → hnd B = true) ∧
      (∀ D, D ≠ 0 → hnd D = true → BAnc bpar D (A.nb j) → BAnc bpar D B) ∧
      (B = 0 → ∀ D, D ≠ 0 → hnd D = true → ¬ BAnc bpar D (A.nb j)) ∧
      ∃ s, Reach A s ∧ ∃ c, s.shown j = some c ∧ isRej c.val = true
theorem row08_nest_commit {A : App V} (hA : A.WF) {bpar : Nat → Nat} (hN : NestWF A bpar) {isRej : V → Bool}
    {hnd : Nat → Bool} {f : ZSt V} (h : ZReach A (nestFP A isRej bpar hnd) f) {j : Nat} (hj : j < A.nA)
    (hd : dz (nestFP A isRej bpar hnd).inB f.failed j = false) {c : Shown V} (hc : f.st.shown j = some c)
    (hr : isRej c.val = true) :
    ∃ B ∈ f.failed, BAnc bpar B (A.nb j) ∧ (B ≠ 0 → hnd B = true) ∧
      (∀ D, D ≠ 0 → hnd D = true → BAnc bpar D (A.nb j) → BAnc bpar D B) ∧
      (B = 0 ↔ ∀ D, D ≠ 0 → hnd D = true → ¬ BAnc bpar D (A.nb j))
```

The parameters of the template satisfy `FP.Scoped`, so the strong part of `row08_fail_shown` holds for them. In every reachable state, a failed boundary is the innermost boundary able to handle errors that encloses an expression whose committed outcome was a rejection in a reachable state of the machine, and the root fails only for an expression that no such boundary encloses (`row08_nest_failed`); conversely the committed rejection of an expression that is not destroyed has failed its innermost handler, or the root when there is none (`row08_nest_commit`) ([[ref:async.error.boundary]], [[ref:svelte-boundary.nested]], [[ref:svelte-boundary.no-handler]], [[ref:async.error.no-boundary]]). Once the root content shows, the DOM shows, in the order of the template, the value of exactly the await expressions that are not inside a failed boundary and whose unit shows its content, and the place of the `failed` snippet of exactly the failed boundaries that no other failed boundary (other than the root) encloses and whose position is in content that shows ([[ref:svelte-boundary.remove-content]], [[ref:svelte-boundary.failed]], [[ref:sec-createboundarycontent]]); every await expression shown is an async expression of the program (`tMarks_aw_lt`) and has its committed value, which is not the outcome of a withdrawn run and read no async value of a destroyed expression (`row08_nest_dom`). The proof follows the frames of the open tokens (`RInv`): when the renderer shows content no frame is hidden, and when it skips content the frame where skipping started is in a failed boundary or in a unit that does not show its content, which then encloses every token skipped (`hidden_pos`, by `chain_banc` and `chain_ancU`); the ancestors of the nearest boundary are exactly the boundaries of the frames (`chain_banc_inv`). `nested_nestWF` and `nestedAsy_nestWF` show that `NestWF` holds for a program with two nested boundaries, the second with reads of async signals across both levels; `nested_heb` that an error passes a boundary that does not handle errors; and `fparams_nest` that mode `fail` of `async-row08` uses these parameters when every boundary handles errors.

### Signals of destroyed content and the reason of an abort {#sec-annex-d-async-row08-destroy}

`YSt` is the machine with failed boundaries with the world of signals of [[ref:sec-annex-d-async-row08-dom]] (`Dom`, a parameter constrained by the laws of the DOM Standard, here over run identities). After each input, the runtime aborts, with its reason `rsn`, the controller of every run that the extended machine aborted (the events `abort` of its log), of every committed evaluation that a run started by the input replaces (`cmtNew` of [[ref:sec-annex-d-async-ext-spec]]; both [[ref:async.abort.rerun]]), and of the evaluations whose reaction the input destroys (`destroyedBy`, [[ref:async.abort.destroy]]): when the input destroys an expression that calls `getAbortSignal()`, its evaluations in the state before and after the input (started runs, of batches and held, and the committed evaluation) and its withdrawn runs; and the new evaluations of an expression destroyed earlier, which the machine starts and withdraws in the same input. User code acts between inputs, as in `DSt`.

```lean
theorem row08_destroy_abort (hA : A.WF) (hL : D.Lawful) (hF : D.Fresh w0) {s : YSt V W} (h : YReach A P D rsn w0 s)
    (x : Rid) (hx : x ∈ liveEvals A s.f.st ∨ x ∈ s.f.wd) (hs : A.sig x.expr = true)
    (hd : dz P.inB s.f.failed x.expr = true) :
    D.aborted s.w (.spec x) = true ∧ D.reason s.w (.spec x) = some rsn
theorem row08_destroy_only (hA : A.WF) (hL : D.Lawful) (hF : D.Fresh w0) {s : YSt V W} (h : YReach A P D rsn w0 s)
    (x : Rid) :
    (D.aborted s.w (.spec x) = true →
      Ev.abort x ∈ s.f.st.log ∨ x ∈ s.cm ∨ (A.sig x.expr = true ∧ dz P.inB s.f.failed x.expr = true)) ∧
    (dz P.inB s.f.failed x.expr = false →
      (D.aborted s.w (.spec x) = true ↔ Ev.abort x ∈ s.f.st.log ∨ x ∈ s.cm))
theorem row08_destroy_nest {bpar : Nat → Nat} {isRej : V → Bool} {hnd : Nat → Bool} (hA : A.WF) (hN : NestWF A bpar)
    (hL : D.Lawful) (hF : D.Fresh w0) {s : YSt V W} (h : YReach A (nestFP A isRej bpar hnd) D rsn w0 s)
    {B : Nat} (hB : B ∈ s.f.failed) (h0 : B ≠ 0) (x : Rid) (hx : x ∈ liveEvals A s.f.st ∨ x ∈ s.f.wd)
    (hs : A.sig x.expr = true) (hBx : BAnc bpar B (A.nb x.expr)) :
    hnd B = true ∧ D.aborted s.w (.spec x) = true ∧ D.reason s.w (.spec x) = some rsn
theorem row08_destroy_reason (hL : D.Lawful) (hF : D.Fresh w0) {s : YSt V W} (h : YReach A P D rsn w0 s) :
    (∀ x r, D.reason s.w (.spec x) = some r → r = rsn ∧ D.throwIfAborted s.w (.spec x) = .error rsn) ∧
    (∀ n hs, (n, hs) ∈ s.anys → (∀ g ∈ hs, ∃ x, g = H.spec x) → ∀ r, D.reason s.w (.user n) = some r → r = rsn)
```

For every world that satisfies the laws and every reachable state: every current evaluation and every withdrawn run of a destroyed expression that requested a signal has its signal aborted with the runtime's reason (`row08_destroy_abort`; `row08_destroy_withdrawn`), although the runtime aborts only at the input that destroys the expression or creates the run: the proof is an induction over the reachable states (`yreach_ab`), which uses that failed boundaries stay failed (`zstep_failed_mono`) and the log of the machine only grows (`zstep_log`). With the parameters of the template, this holds for every expression whose nearest boundary a failed boundary encloses, which handles errors (`row08_destroy_nest`), and every signal made with `AbortSignal.any` from such a signal is aborted (`row08_destroy_any`). A signal is aborted only for those reasons, and for an expression that is not destroyed exactly when the evaluation was replaced (`row08_destroy_only`); the signal of every evaluation is in that state whatever user code does (`row08_destroy_signal`, `row08_destroy_user_frame`). Every reason that user code observes through the signal of an evaluation, its `throwIfAborted()`, or a signal made only of such signals, is the runtime's reason (`row08_destroy_reason`). That this reason is an `Error` ([[ref:async.abort.reason]]) is the runtime's choice, which the model transcribes and does not derive: `ErrO` is an oracle of ECMAScript, `newError` the value of `new Error(message)` and `isError` the predicate "is an `Error` object", whose only law, `ErrO.Lawful`, is that every value of `new Error(message)` is an `Error` object (ECMA-262, `Error ( message [ , options ] )`); `row08_destroy_reason_error` is `row08_destroy_reason` with `rsn = J.newError msg`, and is equivalent to taking the hypothesis `isErr rsn` of [[ref:sec-annex-d-async-row08-dom]] (`strErr_lawful` gives such an oracle). svelte 5.59.2 uses one instance of a subclass of `Error`, `StaleReactionError` ([[ref:sec-annex-e-async]]). The proofs rest on the invariant `WI` of [[ref:sec-annex-d-async-row08-dom]], instantiated for run identities (`yreach_wi`), and on `AbInv` (`yreach_ab`).

### The executable and the generated tests {#sec-annex-d-async-row08b-tests}

`svelte-model async-row08b` reads the programs of `async-row08` mode `fail`, with `mode` and, for each boundary, `handles` (default `true`): `nest` runs `zstep` with `nestFP` (the parents are the `parent` fields of the boundaries) and writes the observation of `fail`, whether the template satisfies `TmplNest` (`nestOk`), the marks of `domN` and whether they are the visible marks of the template (`marksOk`, true by `row08_nest_dom`); `destroy` runs `ystep` over the world `Dc` with the reason `"Error"` and, for every new evaluation that requested a signal, makes `AbortSignal.any([signal])`, and writes for each evaluation the state of its signal and of that dependent signal. Both write whether the root has failed (`uncaught`), the expressions inside a failed boundary (`destroyed`), `asyncOverlap` before the settlement of each input, including outcomes that a batch recorded before a merge replaced them (`asyncOverlapPre`), whether a run of an open batch read a synchronous derived with a value other than its committed value (`sharedDer`), and whether an input without a commit changed the view of a batch that stays open so that one of its runs read a value its view no longer has (`mergeView`, findings).

`node tools/gen-lean-async-row08b-tests.js` writes 24 tests (seed 1): 12 `nest-*` (templates with two to five nested boundaries, some with `pending` snippets, each with a `failed` snippet, with `onerror` only, or with neither, and await expressions inside further elements; after every input the DOM and the boundaries that show their `failed` snippet are the model's) and 12 `destroy-*` (await expressions that call `getAbortSignal()`; after every input the DOM, the failed boundaries, and for every evaluation `signal.aborted`, that the reason is an `Error`, and `AbortSignal.any([signal]).aborted` are the model's, no evaluation that the model does not make requests a signal, and the signal of every evaluation of destroyed content is aborted; each test aborts the signal of an evaluation of destroyed content). At the end, both settle every pending promise of an expression inside a failed boundary, alternately fulfilling and rejecting it, and check that nothing changes ([[ref:async.expr.destroyed]], cited when the model has such runs). Each test cites the requirements on boundaries that it exercises: [[ref:svelte-boundary.failed]] or [[ref:svelte-boundary.onerror-only]] for the kinds of the boundaries that fail, and [[ref:svelte-boundary.no-handler]], [[ref:svelte-boundary.able]] and [[ref:svelte-boundary.nested]] when a boundary fails for the rejection of an expression whose nearest boundary does not handle errors. The generator checks `nestOk`, `ok` and `marksOk` for every candidate (0 of 288 against them). The inputs compared stop before an input after which the root has failed (`uncaught`: the error is thrown out of the flush, which the harness reports as a failure of the test), at a rejection of content that does not show yet, at the flags of `async-ext`, at `asyncOverlapPre` and `mergeView`, and at an update made while `sharedDer` holds: those cases are implementation-defined ([[ref:sec-annex-e-async]]) or not specified (findings). Against svelte 5.59.2 the 24 tests pass; with seeds 2 to 9 (`--count 20`), 279 further tests were run, and all pass.

### Findings {#sec-annex-d-async-row08b-findings}

- **svelte 5.59.2 aborts the signals of destroyed content as specified.** When a boundary fails, the signals of the evaluations of its await expressions are aborted, those that are pending and the committed ones, with an `Error` ([[ref:async.abort.destroy]]); a signal is never aborted at another time than the model's in the 303 tests. It also aborts the signal of a committed evaluation when a run of another batch replaces it after a commit (`destroy-05-015` of seed 5 of the earlier generator: after `s0 = 20` is committed with `q(0, 20)`, the earlier batch `s1 = 11` evaluates `q(0, 42)` in its new view, which replaces the committed evaluation), as [[ref:async.abort.rerun]] requires; the log of the extended machine does not contain that abort (its validation logs the abort of the committed evaluation only when it creates a run of an expression the batch had not evaluated), which is why the runtime of `ystep` also aborts `cmtNew`. Errors pass boundaries without `failed` and `onerror` to the next enclosing boundary that has one, and a boundary with `onerror` only removes its content and shows nothing ([[ref:svelte-boundary.no-handler]], [[ref:svelte-boundary.onerror-only]]); the outcomes of runs of destroyed expressions change nothing ([[ref:async.expr.destroyed]]).
- **When a batch evaluates again after a merge changes its view** (specification, not specified). `<p>{s0} {s1}</p>` and, in a boundary with `pending` and `failed` snippets, `{await q(0, s1 + s1, signal)} {await q(1, (s1 ? s0 : s0) + s1)}` (`destroy-01-011` of an intermediate run of the generator, reduced): after `s0 = 10, s1 = 11`, `s1 = 21` and `s1 = 31` (each merged at once into the first batch, [[ref:sec-commitbatch]] step 3, since `q(0)` requests a signal), `s0 = 20` and `s0 = 30` (two batches that include the first in their view and call `q(1, 51)` and `q(1, 61)`), `s1 = 41` (it calls `q(0, 82)`, which replaces `q(0, 62)`, so it is merged into the first batch, and `q(1, 51)`), the rejection of `q(0, 82)` and the settlement of `q(1, 61)`. The merge gives `s1 = 41` to the views of the batches `s0 = 20` and `s0 = 30`. The model evaluates `q(1)` again in them at once (`q(1, 71)` in the batch `s0 = 30`), and after the settlement of `q(1, 61)` it commits every batch and the boundary shows its `failed` snippet; svelte 5.59.2 calls `q(1, 71)` only when `q(1, 61)` settles, and shows `30 41` with the `failed` snippet once `q(1, 71)` settles. [[ref:sec-mergebatch]] moves the writes but does not say when the later batches whose view includes the batch evaluate again in their new view, so both are allowed; Annex E now lists it ([[ref:sec-annex-e-async-list]]). The tests stop at such an input (`mergeView`).
- **Three differences, all implementation-defined.** (1) `d = $derived(s2 + (s1 > 100 ? 1 : 0))` read by `{await q(d)}`: after `s2 = 12` in a batch that stays pending and `s1 = 11` in a later batch, svelte calls `q(0)` again and commits `s1 = 11` only once it settles; the model commits it at once. This is the case of [[ref:sec-annex-e-async]] on deriveds evaluated with another value in the view of another batch (`sharedDer`). (2) `{await q(0, s1 + s2)} {await q(1, s1)}` in a boundary: after `s1 = 11`, the settlement of `q(0, 11)` while `q(1, 11)` is pending, `s2 = 12`, and the settlement of `q(0, 12)`, svelte evaluates `q(0, 23)` in the later batch instead of committing it, with a fulfillment or a rejection; this is the case of [[ref:sec-annex-e-async]] on whether recording an outcome writes the signal of an async expression. The model's flag `asyncOverlap` misses it when a merge has replaced the earlier outcome, so `async-row08b` keeps the outcomes recorded before merges (`asyncOverlapPre`). (3) The machine starts runs of expressions that are already destroyed, which the withdrawal settles in the same input; they are not calls of the component (svelte calls nothing in destroyed content), and the executable does not observe them.
- **An error that no boundary handles** (model). With `nestFP` the machine records such an error as the failure of the root, which destroys nothing, and keeps showing the rejection value as the content ([[ref:async.error.no-boundary]] requires the error to be thrown out of the flush). For `<p><b>{s0}</b><b>{await q(s0)}</b></p>` without a boundary, a rejection of `q(10)` makes svelte 5.59.2 throw out of the flush ("uncaught error during the test"), while the model shows the content. `row08_nest_failed` characterizes these states (`0 ∈ f.failed`), the executable reports them (`uncaught`), and the tests stop before them; the generated programs have no await expression in the root unit.

### Simplifications and what is not proved {#sec-annex-d-async-row08-destroy-not-proved}

- **Nesting**: the parents of the boundaries are a parameter checked against the template (`TmplNest`); that the reads of expressions respect the nesting of boundaries (`NestWF.reads`) is a hypothesis, as the reads of units are in `App.WF`. `row08_nest_dom` is stated once the root content shows; before that the DOM is empty. The `pending` snippets shown are not listed among the marks (they are the machine's). The only cause of destruction is still a failed boundary: there are no blocks.
- **Boundaries**: whether a boundary handles errors is a boolean per boundary (`hnd`): the values of `onerror` and `failed` (truthy or falsy, [[ref:svelte-boundary.able]], [[ref:svelte-boundary.failed-falsy]]) are not modelled, nor the call of `onerror`, the arguments of the `failed` snippet, `reset` ([[ref:svelte-boundary.reset]]: a failed boundary stays failed), `transformError`, or errors thrown by the `failed` snippet itself ([[ref:svelte-boundary.failed-throws]], [[ref:svelte-boundary.failed-effect-error]]); the place of the snippet is a token of `domZ`. An error that no boundary handles is recorded as the failure of the root, after which the model does not follow [[ref:async.error.no-boundary]] (findings); the theorems characterize those states but do not model the error thrown out of the flush.
- **Signals of destroyed content**: the runtime aborts after the whole input, and user code acts only between inputs. The aborts of runs are those of the extended machine's log and of `cmtNew`, not those of the observed machine's signals (`Sg`); the evaluations with the current value of blocked runs, which the specification makes and which request signals ([[ref:sec-annex-d-async-row08-dom]]), are not evaluations of `liveEvals`, so neither their aborts on destruction nor on replacement are covered (the generated tests have no async deriveds, hence no blocked runs). The rule that aborts on destruction is the requirement transcribed (`destroyedBy`); what is proved is that applied at the inputs that destroy, it covers every current evaluation and withdrawn run in every later state, and nothing else. Evaluations that are no longer current (a run that settled and was discarded) are not aborted on destruction. The machine still starts runs of destroyed expressions and withdraws them in the same input; `row08_destroy_abort` covers them, but the specification has no such runs.
- **The reason**: that it is an `Error` is transcribed (`ErrO`), not derived; the identity of the reason (one object for every abort, or one per abort) is not modelled.
- **Not addressed by these models** (row 08 Gaps that remain): dependencies per view rather than the shared graph; blocks and destroyed effects other than failed boundaries; content that shows its `pending` snippet evaluated in the views of pending batches; node reuse and mismatches in hydration; `settled()` called outside the task of an update, the order of resolution within one input, and `settled()` of discarded batches; the validation of a batch whose write a later committed write supersedes, the implementation-defined evaluation again of expressions that do not depend on a change of the batch ([[ref:sec-async-batch-view]]), and when a batch whose view a merge changes evaluates again (findings); evaluations with the current value as runs of the machine; and the root content as a unit.

## Row 08 models, continued: the boundary tasks, step 9.a of CommitBatch {#sec-annex-d-async-row08c}

These models close further items of row 08 of [[ref:sec-annex-d-coverage]]: the truthiness of `onerror` and `failed`, the call of `onerror` (including an `onerror` that is not callable) and the argument of the `failed` snippet, which [[ref:sec-annex-d-async-row08-destroy-not-proved]] left out, the error thrown out of the flush when no boundary handles it, and step 9.a of CommitBatch. They are connected, without changing them, to the machine with failed boundaries whose parameters come from the template ([[ref:sec-annex-d-async-row08-nest]]: `zstep`, `ZReach`, `nestFP`, `domN`), to the extended machine ([[ref:sec-annex-d-async-full]]: `advance`, `stab`, `Reach`, with the invariants `Base`, `Valid`, `ValidH` and `SI` of [[ref:sec-annex-d-async-int-settled]]), to the machine with step 3 of CommitBatch for evaluations with the current value ([[ref:sec-annex-d-async-row08]]: `advM`, `stepM`, `MReach`) and to the machine with the promises of `settled()` ([[ref:sec-annex-d-async-int-settled]]: `tstep`, `TReach`). They are in the namespace `SvelteAsync.Full.Row08`, and their theorems are invariants of the reachable states unless stated otherwise.

| File | Content |
| --- | --- |
| `SvelteAsync/Row08Handle.lean` | the ECMAScript values of the properties of a boundary (`BJ`, `BJ.Lawful`, `HP`, `HP.able`), the errors that failing boundaries take and the history of the run (`errOf`, `newErrs`, `RE`, `roundsE`, `postE`, `ErrPost`), the boundary tasks (`HEv`, `bfail`, `chunk`, `tasks`, `removes`, `HSt`, `hstep`, `HReach`), the invariant `HLog`/`HInv` (with `RejIn`), the DOM with the `failed` snippets and their arguments (`HTok`, `argOf`, `domH`), and the theorems `row08_handle_*` |
| `SvelteAsync/Row08Discard.lean` | the order of the open batches (`Sorted`, `reach_sorted`), the states of the settlement loops of the extended machine and of `stepM` (`LoopSt`, `loopSt_inv`, `LoopStM`, `loopStM_inv`, `Inv5`), the commit of a step of the loop (`commits`, `commits_advance`, `advance_cases`), the batches that step 9.a discards (`discards`), and `row08_no_discard`, `row08_discard_step`, `row08_discard_stepM`, `row08_settled_carried` |
| `SvelteAsync/Row08HandleExe.lean` | the command `async-row08-handle` of `svelte-model`, the oracle of the executable (`PV`, `pvJ`, `pvJ_lawful`) and the flag `lateHide` |
| `SvelteAsync/AxiomsRow08Handle.lean` | `#guard_msgs` of `#print axioms` for every theorem of the three files: 96, the 78 stated theorems and the 18 fields of `ErrPost`, `HLog` and `HInv` |
| `tools/gen-lean-async-row08-handle-tests.js` | the generator of `tests/suite/90-formal-async-row08-handle/` |
| `tools/lean-async-row08-handle-run.lean` | the command through `lake env lean --run` |

### The boundary tasks {#sec-annex-d-async-row08-handle}

In [[ref:sec-annex-d-async-row08-nest]], whether a boundary handles errors is a boolean `hnd`. Here each boundary has the values of its properties `onerror` and `failed`, ECMAScript values of a parameter type `R` with an oracle `BJ` of ECMAScript: `truthy` is ToBoolean, `nullish` says whether a value is undefined or null, and `callable` is IsCallable. The laws the proofs use, `BJ.Lawful`, are that undefined and null are falsy and that a callable value is truthy (ECMA-262, ToBoolean: a function is an object). A boundary is able to handle errors when one of the two is truthy (`HP.able`, [[ref:svelte-boundary.able]]), and the machine is that of [[ref:sec-annex-d-async-row08-nest]] with `hnd = HP.able`. `transformError` is a parameter `tf` that completes normally.

Each boundary that fails takes an error: the committed rejection that makes it fail. `roundsE` is the function `rounds` of [[ref:sec-annex-d-async-row08-fail]] that also records, at each round, for every boundary that the round fails, the committed rejection of the first expression it handles that is not destroyed (`errOf`), and the failed boundaries and the state of the machine at the start of the round; it is the function of the machine (`roundsE_proj`), and what it records is characterized by `ErrPost` (`roundsE_spec`): the boundaries that fail in the rounds are exactly those of the errors, each once, each takes the rejection that an expression it handles has committed in the state at the start of one of the rounds, while that expression was not destroyed by the boundaries failed then, and those states are reachable, in the order of the rounds, between the state before the rounds and the state after. The state `HSt` keeps these states of every input as the history of the run (`tr`), which the runtime does not observe; the theorems locate every error in it.

After each input, the runtime performs the boundary tasks ([[ref:sec-boundaryhandleerrornow]] step 3): for every boundary that failed in the input, in order, the removal of its content (`remove B`, step 1); nothing more if a boundary that failed in the same input encloses it (step 3.a: the boundary has been destroyed); otherwise BoundaryFail with the transformed error (`bfail`, [[ref:sec-boundaryfail]]): when `onerror` is not undefined or null and is callable, a call of `onerror` (`onerror B v`, step 4.a); when it is not undefined or null and not callable (`onerror={false}`, `onerror={0}`), the call throws a TypeError (ECMA-262, Call), which step 4.b passes to InvokeErrorBoundary from the parent of the boundary, that is to the innermost enclosing boundary able to handle errors, or out of the flush when there is none (`throwOn B T`, `T = heb H.bpar H.able (H.bpar B)`, the root `0` in the latter case), and nothing more is done for the boundary ([[ref:svelte-boundary.onerror-throws]]: either the error propagates, or `T` destroys the boundary and step 5 returns); otherwise, when `failed` is truthy, the rendering of the `failed` snippet with the same value (`render B v`, step 6). An error that no boundary handles is thrown out of the flush (`uncaught v`, [[ref:async.error.no-boundary]]). What `T` does with the TypeError is not modelled: after a `throwOn`, as after an `uncaught`, the model no longer follows the specification. The machine's state is always a reachable state of the machine with failed boundaries (`hreach_zreach`), so every theorem of [[ref:sec-annex-d-async-row08-fail]] and [[ref:sec-annex-d-async-row08-nest]] applies to it. For every program with `A.WF` whose boundaries satisfy `NestWF`, every oracle and every reachable state:

```lean
theorem row08_handle_onerror (hA : A.WF) (hN : NestWF A H.bpar) (hr : HReach A H h) {B : Nat} {v : V}
    (hv : HEv.onerror B v ∈ h.log) :
    B ∈ h.z.failed ∧ B ≠ 0 ∧ H.able B = true ∧ H.J.nullish (H.onerror B) = false ∧
      H.J.callable (H.onerror B) = true ∧
      ∃ j < A.nA, BAnc H.bpar B (A.nb j) ∧
        (∀ D, D ≠ 0 → H.able D = true → BAnc H.bpar D (A.nb j) → BAnc H.bpar D B) ∧
        ∃ q ∈ h.tr, Follows q.2 h.z.st ∧ dz (H.fp A).inB q.1 j = false ∧
          ∃ c, q.2.shown j = some c ∧ H.isRej c.val = true ∧ v = H.tf c.val
theorem row08_handle_throw (hA : A.WF) (hN : NestWF A H.bpar) (hr : HReach A H h) {B T : Nat}
    (hv : HEv.throwOn B T ∈ h.log) :
    B ∈ h.z.failed ∧ B ≠ 0 ∧ H.J.nullish (H.onerror B) = false ∧ H.J.callable (H.onerror B) = false ∧
      (∀ v, HEv.onerror B v ∉ h.log) ∧ (∀ v, HEv.render B v ∉ h.log) ∧
      BAnc H.bpar T (H.bpar B) ∧ (T = 0 ∨ H.able T = true) ∧
      (∀ D, D ≠ 0 → H.able D = true → BAnc H.bpar D (H.bpar B) → BAnc H.bpar D T)
theorem row08_handle_render (hA : A.WF) (hN : NestWF A H.bpar) (hr : HReach A H h) {B : Nat} {v : V}
    (hv : HEv.render B v ∈ h.log) :
    B ∈ h.z.failed ∧ B ≠ 0 ∧ H.J.truthy (H.failed B) = true ∧
      (H.J.nullish (H.onerror B) = true ∨ H.J.callable (H.onerror B) = true) ∧
      (H.J.nullish (H.onerror B) = false → HEv.onerror B v ∈ h.log ∧ Before h.log (.onerror B v) (.render B v)) ∧
      ∃ j < A.nA, BAnc H.bpar B (A.nb j) ∧
        (∀ D, D ≠ 0 → H.able D = true → BAnc H.bpar D (A.nb j) → BAnc H.bpar D B) ∧
        ∃ q ∈ h.tr, Follows q.2 h.z.st ∧ dz (H.fp A).inB q.1 j = false ∧
          ∃ c, q.2.shown j = some c ∧ H.isRej c.val = true ∧ v = H.tf c.val
theorem row08_handle_called (hA : A.WF) (hN : NestWF A H.bpar) (hL : H.J.Lawful) (hr : HReach A H h) {B : Nat}
    (hB : B ∈ h.z.failed) (h0 : B ≠ 0) (hh : hidB H.bpar h.z.failed (H.bpar B) = false) :
    HEv.remove B ∈ h.log ∧
      (H.J.callable (H.onerror B) = true → ∃ v, HEv.onerror B v ∈ h.log) ∧
      (H.J.nullish (H.onerror B) = false → H.J.callable (H.onerror B) = false →
        HEv.throwOn B (heb H.bpar H.able (H.bpar B)) ∈ h.log) ∧
      (H.J.truthy (H.failed B) = true → (H.J.nullish (H.onerror B) = true ∨ H.J.callable (H.onerror B) = true) →
        ∃ v, HEv.render B v ∈ h.log) ∧
      ((∃ v, HEv.onerror B v ∈ h.log) ∨ (∃ v, HEv.render B v ∈ h.log) ∨ ∃ T, HEv.throwOn B T ∈ h.log)
theorem row08_handle_once (hA : A.WF) (hr : HReach A H h) :
    (h.log.filterMap onB).Nodup ∧ (h.log.filterMap rdB).Nodup ∧ (h.log.filterMap rmB).Nodup ∧
      (h.log.filterMap thB).Nodup ∧ (h.log.filterMap ucB).length ≤ 1
theorem row08_handle_uncaught (hA : A.WF) (hN : NestWF A H.bpar) (hr : HReach A H h) :
    ((∃ v, HEv.uncaught v ∈ h.log) ↔ 0 ∈ h.z.failed) ∧
    ∀ v, HEv.uncaught v ∈ h.log → ∃ j < A.nA, (∀ D, D ≠ 0 → H.able D = true → ¬ BAnc H.bpar D (A.nb j)) ∧
      ∃ q ∈ h.tr, Follows q.2 h.z.st ∧ dz (H.fp A).inB q.1 j = false ∧
        ∃ c, q.2.shown j = some c ∧ H.isRej c.val = true ∧ v = c.val
theorem row08_handle_trace (hA : A.WF) (hr : HReach A H h) :
    (∀ q ∈ h.tr, Reach A q.2 ∧ Follows q.2 h.z.st) ∧ h.tr.Pairwise (fun a b => Follows a.2 b.2)
theorem row08_handle_dom {R : Type} {A : App V} {H : HP V R} {h : HSt V} (hA : A.WF) (hN : NestWF A H.bpar)
    (hr : HReach A H h) (h0 : 0 ∈ h.z.st.rev) (h0f : 0 ∉ h.z.failed) (hth : ∀ C T, HEv.throwOn C T ∉ h.log)
    (B : Nat) (w : Option V) :
    HTok.snip B w ∈ domH A H h ↔
      Mark.fl B ∈ (tMarks A.tmpl).filter (visM A H.bpar h.z.failed h.z.st.rev) ∧ H.J.truthy (H.failed B) = true ∧
        ∃ v, w = some v ∧ HEv.render B v ∈ h.log
```

Every call of `onerror` is a call for a failed boundary other than the root that is able to handle errors and whose `onerror` is callable, with the transformed value of the rejection that an expression, of which the boundary is the innermost enclosing boundary able to handle errors, committed in a state of the history of this run while it was not destroyed ([[ref:svelte-boundary.onerror]], [[ref:svelte-boundary.able]], [[ref:svelte-boundary.nested]], [[ref:async.error.boundary]], [[ref:async.expr.destroyed]]); the history is a chain of reachable states of the machine that ends before the current state (`row08_handle_trace`). The same holds for every rendering of the `failed` snippet, whose `failed` property is truthy, whose `onerror` is undefined, null or callable, and which comes after the call of `onerror` with the same value when there is one ([[ref:svelte-boundary.failed]]). When the `onerror` of a boundary is neither undefined nor null nor callable, its call throws: the `failed` snippet is not rendered, and the TypeError goes to the innermost enclosing boundary able to handle errors (`row08_handle_throw`, [[ref:svelte-boundary.onerror-throws]]). Conversely, every failed boundary other than the root has had its content removed, and if no other failed boundary encloses it, `onerror` has been called when it is callable, its call has thrown when it is neither undefined nor null nor callable, and the `failed` snippet has been rendered when `failed` is truthy and the call did not throw; with the laws of the oracle, one of the three has happened, since the boundary is able to handle errors (`row08_handle_called`; [[ref:svelte-boundary.failed-falsy]], [[ref:svelte-boundary.onerror-only]]). Each happens at most once per boundary (`row08_handle_once`: the model has no `reset`, so a boundary takes at most one error). An error is thrown out of the flush exactly when the root has failed, at most once, and it is the rejection that an expression no boundary able to handle errors encloses committed in a state of the history while it was not destroyed (`row08_handle_uncaught`, [[ref:async.error.no-boundary]], [[ref:svelte-boundary.no-handler]]). Once the root content shows, the root has not failed and no call of `onerror` has thrown, the DOM (`domH`: `domN` with the place of each `failed` snippet replaced by the snippet with its argument, or by nothing when `failed` is falsy) shows the `failed` snippet of a boundary, with the argument `v`, exactly when the boundary is a visible failed boundary of the template (`row08_nest_dom`), its `failed` property is truthy and the snippet was rendered with `v` (`row08_handle_dom`). The proofs rest on the invariant `HLog` of the log and the history (`hreach_inv`), whose preservation (`hfinish_inv`) uses `ErrPost`, `follows_step` and that failed boundaries stay failed (`zstep_failed_mono`). `pvJ_lawful` shows that the oracle of the executable satisfies the laws.

Not counted as formalization: `row08_handle_order` (the removal of the content comes before `onerror` and the `failed` snippet, [[ref:svelte-boundary.remove-content]]) and the order in the fifth conjunct of `row08_handle_render` hold by the construction of the boundary task, which transcribes [[ref:sec-boundaryhandleerrornow]] and [[ref:sec-boundaryfail]]; the `↔` of `row08_handle_uncaught` follows from the construction and the completeness of `ErrPost`. They are kept as checks of the transcription.

### Step 9.a of CommitBatch {#sec-annex-d-async-row08-discard}

Step 9.a of [[ref:sec-commitbatch]] discards every other open batch that is earlier than the committed batch and every source of which the committed batch writes; a discarded batch is never committed, so the promises that `settled()` returned for it are not resolved by step 8. The extended machine has no step 9.a, and the model of `settled()` ([[ref:sec-annex-d-async-int-settled]]) resolves a promise when its batch, or the batch it was merged into, is committed. `LoopSt` is the set of states of the settlement loop of mounting and of every input from a reachable state, and `commits A s` the batch that the step of the loop from `s` commits, if it commits one. In every such state the invariants of the machine and the order of the open batches by creation hold (`loopSt_inv`, `reach_sorted`), and:

```lean
theorem row08_no_discard {A : App V} (hA : A.WF) {s : St V} (hl : LoopSt A s) {c : Batch V}
    (hc : commits A s = some c) : discards s c = []
theorem row08_discard_step {A : App V} (hA : A.WF) {s s' : St V} (hl : LoopSt A s) (he : advance A s = some s') :
    (∃ c, commits A s = some c ∧ s' = revalAll A (commitB s c) ∧ discards s c = []) ∨
    (commits A s = none ∧ ((∃ a b, s' = revalAll A (mergeSt A s a b)) ∨ ∃ B, s' = revalAll A (revealB A s B)))
theorem row08_discard_stepM {A : App V} (hA : A.WF) {s s' : St V} (hl : LoopStM A s) (he : advM A s = some s') :
    (∃ b a, findCur A s = some (b, a) ∧ s' = revalAll A (mergeSt A s a b)) ∨
    (∃ c, commits A s = some c ∧ s' = revalAll A (commitB s c) ∧ discards s c = []) ∨
    (commits A s = none ∧ ((∃ a b, s' = revalAll A (mergeSt A s a b)) ∨ ∃ B, s' = revalAll A (revealB A s B)))
theorem row08_settled_carried {A : App V} (hA : A.WF) {ts : TSt V} (h : TReach A ts) :
    ∀ p ∈ ts.proms, (p.2 = true ∧ Cmtd ts.st p.1) ∨ (p.2 = false ∧ ∃ b ∈ ts.st.bs, p.1 ∈ b.ids)
```

When the loop commits a batch, no other open batch satisfies the condition of step 9.a: an earlier batch that writes a source of the committed batch is included in its view, so step 5 would have merged the committed batch into it first; an earlier batch that writes nothing has no work (`SI.empty`), so it is ready, and, the batches being ordered by creation, the loop commits it first (`row08_no_discard`). Every step of the loop is classified by `advance_cases`, so `commits` names every commit that the machine performs, not only one direction (`commits_advance`): a step either commits the batch that `commits` names, with nothing for step 9.a to discard, or is a merge or a reveal (`row08_discard_step`). The same holds for the loop of `stepM`, whose first operation is the merge of step 3 for evaluations with the current value, with the invariants of ids and order proved for its reachable states (`mreach_inv5`, `loopStM_inv`, `row08_discard_stepM`). In the machine with the promises of `settled()`, every promise is either resolved, its id having been committed, or pending, its id being carried by an open batch, its own or the one it was merged into (`row08_settled_carried`); a batch removed by step 9.a would leave its promises with neither. What is proved is therefore that the machines never discard a batch, which is what makes the promises of `settled()` outside forks resolve only by commits; the specification discards only forks otherwise ([[ref:sec-async-fork]]), and the findings describe what the reference implementation does.

### The executable and the generated tests {#sec-annex-d-async-row08c-tests}

`svelte-model async-row08-handle` reads the programs of `async-row08b` mode `nest` ([[ref:sec-annex-d-async-row08b-tests]]) where each boundary has, instead of `handles`, the values of `onerror` and `failed` (`"fn"`, `"snippet"`, `"undefined"`, `"null"`, `"false"`, `"0"`), and runs `hstep` with the values `PV` (a function and a snippet are callable), negative outcomes as rejections and `tf` the identity, together with the machine of `async-row08b` for its flags; it writes, after mounting and after each input, the observation of `nest`, the actions of the input (`log`, including `["throwOn", B, T]`), the `failed` snippets of `domH` with their arguments (`snips`), whether the two machines have the same failed boundaries (`agree`, true by `hstep_z`), `multiErr`: a boundary that failed in the input handles more than one expression whose committed outcome is a rejection, so that which error it takes depends on the order in which the runtime meets them, and `lateHide`: the task of a boundary that failed in the input does nothing only because a boundary that failed in a later round of the same input encloses it.

`node tools/gen-lean-async-row08-handle-tests.js` writes 16 tests (seed 1) into `tests/suite/90-formal-async-row08-handle/`: templates with two to five nested boundaries, each with a `failed` snippet and a function `onerror`, a `failed` snippet only, `onerror` only, `onerror` with `failed={false}` or `failed={null}`, `onerror={false}` or `onerror={0}` with a `failed` snippet (able to handle errors, with an `onerror` that throws), or neither handler (no attribute, `onerror={null} failed={false}`, or `onerror={false} failed={0}`). The `failed` snippet renders the message of its first argument and the type of its second; `onerror` records its boundary, the message of its first argument, the type of its second, whether the content of its boundary and its `failed` snippet are in the DOM when it is called, and whether its first argument is a TypeError. After every input, the DOM is `domH`, the calls of `onerror` made during the input are the model's, each receives a function as second argument and finds the content of its boundary removed and its `failed` snippet not yet rendered. An input with a `throwOn` is the last one compared: the test checks that the `failed` snippet of the boundary is not rendered and, when `T` has a function `onerror` and neither failed nor is inside a failed boundary, that it receives a TypeError; when `T` is the root, the test stops before the input. The inputs compared otherwise stop as in [[ref:sec-annex-d-async-row08b-tests]] (including `uncaught`) and at `multiErr`. The generator checks `nestOk`, `ok`, `marksOk` and `agree` for every candidate. With `--late`, it keeps only tests that reach `lateHide`.

Against svelte 5.59.2: the 16 tests pass (two of them end with a throwing `onerror`); with seeds 2 to 9 (`--count 30`), 240 further tests pass, 6 of them ending with a throwing `onerror`. Among 7200 candidates of seeds 11 to 16, 4 reach `lateHide` and 2 tests keep it; one passes and one fails (findings).

### Findings {#sec-annex-d-async-row08c-findings}

- **`settled()` of a discarded batch** (specification: unspecified outcome, now implementation-defined, [[ref:sec-annex-e-async]]). [[ref:async.settled.resolves]] requires the promise to resolve after its batch has been committed, and step 8 of [[ref:sec-commitbatch]] and step 4 of [[ref:sec-mergebatch]] are the only steps that resolve such promises; for a batch that is discarded and never committed (a fork, [[ref:sec-async-fork]], or step 9.a, which `row08_discard_step` and `row08_discard_stepM` show never applies to the machines), the specification neither requires nor forbids that the promise resolves. With svelte 5.59.2, `fork(() => { s = 1; settled().then(...) })` followed by `discard()` resolves the promise when the fork is discarded (`Batch.discard` resolves the deferred of `settled()`). svelte also discards, and so resolves `settled()` for, non-fork batches: an earlier batch that a commit makes obsolete (`#commit`, the condition of step 9.a) and a batch after an error in `#traverse`; neither is reached by the models.
- **A boundary task that runs before an enclosing boundary fails in the same input** (svelte 5.59.2 differs from the model; the specification now leaves the order implementation-defined, [[ref:sec-annex-e-async]]). When a boundary B fails, the destruction of its content withdraws its pending runs at once ([[ref:async.pending.destroyed-work]], [[ref:sec-createasyncexpression]] step 3), and CommitBatch is performed whenever the pending work of a batch changes ([[ref:sec-commitbatch]]); if that commits a batch whose rejection fails a boundary enclosing B, B is destroyed before its boundary task runs, and step 3.a of [[ref:sec-boundaryhandleerrornow]] returns: `onerror` of B is not called. The model follows this reading (`lateHide`). svelte 5.59.2 withdraws the run only in a promise reaction (the teardown of the async derived rejects its deferred with `OBSOLETE`, whose handler calls `Batch.decrement`, which queues the flush of the batch in a microtask), after the boundary task of B queued by `#handle_error`, so `onerror` of B is called while the content of the enclosing boundary is still in the DOM, then the enclosing boundary fails. Reproduction (outer boundary with a `pending` snippet and `onerror`, an expression `{await q('out', y)}` in it, an inner boundary with `onerror` and `{await q('in', x)}`): `x = 1`, then `x = 2, y = 1`, reject `out:1`, reject `in:1`; the specification calls only the outer `onerror`, svelte calls the inner one (`in:1`, the outer content present) and then the outer one (`out:1`). The generated test `handle-14-871` of `--seed 14 --late` fails the same way at its last input. Since [[ref:async.pending.destroyed-work]] and [[ref:sec-commitbatch]] do not settle whether the commit precedes the error handling that is already queued, and the timing of commits is otherwise implementation-defined, the specification leaves this order implementation-defined, and tests that reach `lateHide` are not in the suite.
- **Several rejections for one boundary in one input.** The model takes the rejection of the first expression in the order of the expressions; svelte 5.59.2 calls `onerror` once, and in tests generated without the cut at `multiErr` the argument was the model's in the few cases reached; this is too few to conclude, and the tests keep the cut. Which rejection a boundary takes when several reach it in the same flush is not stated by [[ref:sec-boundaryhandleerror]]: the first destroys the content, so the later ones come from destroyed effects ([[ref:async.expr.destroyed]]).

### Simplifications and what is not proved {#sec-annex-d-async-row08c-not-proved}

- **Properties**: the values of `onerror` and `failed` are constants per boundary, whereas the specification reads their current values (they may depend on state); a callable `onerror` completes normally: an `onerror` that throws when called ([[ref:svelte-boundary.onerror-throws]]) is not modelled, and neither is an `onerror` that destroys its own boundary through state changes (step 5 of [[ref:sec-boundaryfail]]); for a non-callable `onerror`, the TypeError and the boundary `T` that takes it are modelled, but not what `T` then does (its failure is not part of the machine, so after a `throwOn` the model no longer follows the specification, and `row08_handle_dom` assumes no `throwOn`); `transformError` is a parameter that completes normally (its throwing and thenables, [[ref:svelte-boundary.transform-error-throws]], [[ref:svelte-boundary.transform-error-rejects]], are not modelled, and the tests use the identity); `reset` ([[ref:svelte-boundary.reset]] and the following requirements) is not modelled, so a failed boundary stays failed: that the second argument of `onerror` and of the `failed` snippet is a function is checked by the tests only; errors thrown by the `failed` snippet itself are not modelled.
- **Timing**: the boundary tasks run after the whole input, with step 3.a decided by the boundaries failed at the end of the input. This is one of the orders that the specification allows (the other, svelte's, is implementation-defined, findings). [[ref:svelte-boundary.timing]] (before the next `flushSync()` returns or in a microtask, not during the throw) is checked by the tests only, at the granularity of an input.
- **Errors thrown out of the flush**: the model records the error (`uncaught`) and characterizes it, but after it the machine still treats the root as failed and does not follow the specification ([[ref:svelte-boundary.no-handler-update]]); the tests stop before, so `row08_handle_uncaught` has no test.
- **The history** `HSt.tr` is part of the model's state, not of the runtime; the theorems use it to state that the error comes from this run.
- **Step 9.a** is proved inapplicable for the extended machine and for `stepM`, which have no forks; the promises of `settled()` of discarded forks are not modelled (findings).
- **Not addressed by these models** (row 08 Gaps that remain): those of [[ref:sec-annex-d-async-row08-destroy-not-proved]] other than the call of `onerror`, the argument of the `failed` snippet, the truthiness of `onerror` and `failed`, and step 9.a outside forks.

## Values, evaluations and pending counts {#sec-annex-d-async-pkg-08-async-02}

The files `SvelteAsync/Pkg08Async02*.lean` (namespace `SvelteAsync.Full.Pkg08Async02`) prove [[ref:async.expr.value]], [[ref:async.expr.update]], [[ref:async.derived.value]], [[ref:async.derived.independent]], [[ref:async.script.sequential]], [[ref:async.effect-pending.count]] and [[ref:async.effect-pending.root]], and a part of [[ref:async.derived.equal]]. They extend the machine of [[ref:sec-annex-d-async-full]] without changing it, and the command `pkg-08-async-02` of `svelte-model` runs the definitions of the theorems. `AxiomsPkg08Async02.lean` audits the theorems, and `Pkg08Async02Examples.lean` has programs that satisfy the main hypotheses, and one for which the machine breaks [[ref:async.derived.equal]].

### Definitions {#sec-annex-d-async-pkg-08-async-02-defs}

- `Operand` and `op`: the operand of the `await` of an expression for a request is a thenable, whose fulfillment value is an input, or a value, which is then the outcome (`outcome`, `awaited`).
- `ungate A crt`: the program in which the created expressions `crt` have no gates. The machine validates content that does not show yet with it, so the order of a script holds back only the first evaluation of each step. (In the machine of [[ref:sec-annex-d-async-full]] the gates also hold back later evaluations, which contradicts [[ref:async.derived.independent]] before the root content shows.)
- `LEv`: the ledger of evaluations. Each operation of the machine writes the evaluations that it starts, settles or withdraws, with their requests, and whether they are evaluations with the current value of a pending async derived ([[ref:sec-createasyncexpression]], `curNow`).
- `pinit`, `pstep`, `PReach`: the machine, and the states that it reaches with a list of inputs.
- `effectPending A s B`: the counter of boundary `B`, incremented by a start and decremented by a settlement or a withdrawal. `pendEvals A s B` is the list of the pending evaluations of `B`.
- `nearest (openAt [] pre)`: the innermost `svelte:boundary` that is open after the tokens `pre` of the template, or the root boundary `0`.

### Theorems {#sec-annex-d-async-pkg-08-async-02-theorems}

- `expr_value`, `settled_once`, `dom_real`, `derived_value`: every value of an async signal is the fulfillment value of its run, or the operand if it is not a thenable; the DOM shows these values.
- `expr_update`, `expr_update_source`: a change of a dependency gives the expression a run in the batch of the change; once the write is applied, the expression shows the value of an evaluation that read only current values.
- `derived_equal` (a part of [[ref:async.derived.equal]]): a settlement of an async derived with its committed value starts no evaluation of an expression that depends only on it, during the whole input, if no open batch has another value of the derived or a started evaluation of the expression (`Same`).
- `independent_update`, `derived_independent`: an update starts at once a run of every async derived that shows a value computed from another value of a written source and reads no async value; a created async derived waits only for async values that its own expression reads.
- `script_sequential`, `script_progress`: a step starts only after a settlement of every earlier step, and is not held back after that.
- `effect_pending_count`, `effect_pending_root`, `nb_nearest`: the counter is the number of the pending evaluations, without repetition, of the nearest boundary; content outside every boundary belongs to the root boundary.

### Simplifications {#sec-annex-d-async-pkg-08-async-02-simplifications}

- Those of [[ref:sec-annex-d-async-full-simplifications]] apply, except that the order of a script no longer holds back later evaluations. In particular, content that does not show yet is evaluated only in the real world, and an update before the root content shows is committed at once.
- Equality of values is the decidable equality of the value type; `NaN` is not represented, and `+0` and `-0` are one value.
- **Evaluations with the current value** are recorded and counted, but their outcomes are discarded. When the async derived that the evaluation waits for settles with the value that it had, the specification keeps that evaluation, and the machine starts one with the same request; then the evaluations and, if the first one had settled, `$effect.pending()` differ. When the expression is itself an async derived, the specification records the outcome in the batch, and its readers are evaluated with it; in the machine they wait. `curAgain` and `curValue` of the executable mark the first input at which this can happen.
- The gates of a script are given by the program (`App.gate`, `Script`); a plain top-level `await` is a step given as an expression that reads nothing, since it is evaluated once; components created by an update are not modelled.

### Not proved {#sec-annex-d-async-pkg-08-async-02-not-proved}

- **[[ref:async.derived.equal]] in the view of a batch.** The machine reads the async values of a batch from its own runs and from the committed values, not from the batches included in its view. If an async derived has the value 11 in an open batch, and its run in a later batch that includes this one also resolves to 11, the machine starts the evaluations that depend only on the derived again; the specification and svelte 5.59.2 do not (`Examples.equal_in_batch_restarts`). `$effect.pending()` then counts the additional evaluation. The generated tests stop comparing before such an input.
- **Synchronous reactions** that depend only on an async derived (effects, deriveds, template expressions) are not part of `derived_equal`.
- **Pending script steps in visible content.** A script step counts once in `$effect.pending()`, while its evaluation is pending. That is visible only in components created by an update, which are not modelled.

### Generated tests {#sec-annex-d-async-pkg-08-async-02-tests}

`tools/lean-packages/08-async-02.js` writes `tests/suite/90-formal-pkg-08-async-02`: 16 programs for each of the families `value`, `script` (async deriveds and plain awaits), `independent`, `equal`, `pending` and `component` (a component with script steps inside a boundary). Each test compares the DOM, `$effect.pending()` in the root content and in every boundary, the evaluations that each input starts, and the number of pending evaluations that it settles. A program is cut before the first input for which the model is simplified or the result is implementation-defined ([[ref:sec-annex-e-async-list]]).

## Views, commits and merges of batches {#sec-annex-d-async-pkg-08-async-03}

The files `SvelteAsync/Pkg08Async03*.lean` (namespace `SvelteAsync.Full.Pkg08Async03`) prove [[ref:async.batch.view]], [[ref:async.batch.wait]], [[ref:async.batch.commit]], [[ref:async.batch.independent]], [[ref:async.batch.rebase]], [[ref:async.batch.overlap]] and [[ref:async.batch.supersede]], and [[ref:async.batch.merge]] except for the merges of step 3 of [[ref:sec-commitbatch]]. They extend the machine of [[ref:sec-annex-d-async-full]] with forks and effects without changing it, and the command `pkg-08-async-03` of `svelte-model` runs the definitions of the theorems. `AxiomsPkg08Async03.lean` audits the theorems, and `Pkg08Async03Examples.lean` shows that the hypotheses are satisfiable in reachable states.

### Definitions {#sec-annex-d-async-pkg-08-async-03-defs}

- `Comp`: a program of the extended machine with effects, each a program that reads signals and async signals of the root content.
- `FSt`: the state of the extended machine, whose batches are the open batches that are not forks, the forks, the dependencies of the last run of each effect, and the log of the effect runs.
- `FEvent`, `fstep`: an input is an update, the settlement of a run, or `fork`, `commit` or `discard`. After it, every batch and every fork is validated in its view (`fstart`); a committed fork without pending work is committed or merged first (`ffirst`); then the steps of settlement follow (`fadvance`), each with a validation and the runs of the effects (`follow`).
- `FReach`, `FLoop`: the states after an input, and the states between two operations of the machine.
- `Overlap`, `InView`, `LastWrite`: two batches write a common source; the writes in the view of a batch, as [[ref:async.batch.view]] lists them; and the value that a set of writes gives to a source.
- `CommitNow`, `MergeNow`, `Superseded`: what one input does when it commits a batch, merges it, or replaces a run.
- `Unreplaced`: during an input, step 3 of [[ref:sec-commitbatch]] finds nothing. It holds for every program without `getAbortSignal()` (`unreplaced_of_noSig`).
- `Past`, `NotPast`: step 3 of [[ref:sec-commitbatch]] merges the batch that carries `b` into a batch earlier than the one that carries `a`; during an input, it does not.
- `InOrder`: an input settles a run and ends the work of no batch while an earlier batch has pending work.

### Theorems {#sec-annex-d-async-pkg-08-async-03-theorems}

- `batch_view`, `view_excludes`: every evaluation of a batch or a fork read the values that the writes in its view give; no write of another fork, of a later batch, or of a batch that does not overlap is among them.
- `view_evaluated`: every shown expression that depends on a change of a batch has an evaluation in the view of the batch.
- `batch_wait`, `wait_until_commit`: the DOM is that of the state without an open batch; only a commit of a batch without pending runs makes a change visible. `follow_quiet`: without a commit, no effect runs. `wait_inputs`: after any inputs without a commit, the committed state, the DOM and the log of the effects are those from before them.
- `first_op`: after the evaluations that an input starts, at most one batch is without pending work, and CommitBatch for it is the first operation.
- `commit_now`, `last_run`, `open_waits`: a batch whose work is done is committed in the same input if no earlier open batch overlaps it. The theorems give the commits, the value of every source and run, the DOM, and the runs of the effects; the earlier batches keep their runs. Every batch that is open after an input waits for a started run.
- `effects_once`: an operation runs each effect at most once, in the order of the component.
- `batch_rebase`, `commit_in_view`, `never_torn`: after a commit, an expression of an open batch whose dependencies have other values in the new view has a new pending run; a commit shows only values computed from the committed values.
- `merge_now`, `merged_together`, `commit_order`, `merge_order`: a batch whose work is done and that overlaps an earlier open batch is merged into the latest one; afterwards both are hidden, or one commit has committed both. If any write of a batch shows, the earlier batches that it overlapped are committed. `step3_merge`, `merge_order_past`: the same when step 3 of [[ref:sec-commitbatch]] merges batches, as long as it does not merge the later batch past the earlier one.
- `overlap_in_turn`: batches whose work is done in their order are committed one by one, and the DOM shows every intermediate state.
- `supersede`, `supersede_op`: a run that a merge replaces is obsolete for ever: its settlement changes nothing, no shown value is its outcome, and no batch waits for it.

### Simplifications {#sec-annex-d-async-pkg-08-async-03-simplifications}

- Those of [[ref:sec-annex-d-async-full-simplifications]] apply. In particular, content that does not show yet is evaluated only in the real world, evaluations with the current value of a pending async derived are not runs, and a batch reads the async values of its own runs and the committed ones, not those of the batches in its view.
- The machine has no step 9.a of [[ref:sec-commitbatch]], which discards an earlier batch that writes at least one source, all of them superseded ([[ref:sec-annex-d-async-row08-discard]] shows that it never discards a batch that is not a fork). A fork whose writes are all superseded stays a fork; committing it applies nothing.
- Effects belong to the root content, run once it shows, in the order of the component, and write no state. An effect runs again when a value that it read has changed.
- `fork` is an input, so the errors of [[ref:async.fork.timing]] and [[ref:async.fork.throws]] and the promises of `commit()` are not modelled.

### Merges past an open batch {#sec-annex-d-async-pkg-08-async-03-past}

`merge_order_past` has the hypothesis `NotPast`, which is the exception that [[ref:async.batch.merge]] makes for the merges of step 3, and it is necessary (`Examples.jump_past`). Let batch 1 write `a`, batch 2 write `b`, and batch 3 write both, where the expression that reads `a` calls `getAbortSignal()`. Step 3 merges batch 3 into batch 1 at once, past batch 2, which it overlaps too, and the two can be committed while batch 2 is still open. svelte 5.59.2 does the same (tests `past-*`).

### Findings {#sec-annex-d-async-pkg-08-async-03-findings}

- svelte 5.59.2 gives a source a value from before a fork in the views of other batches, if the source was changed between the creation and the commit of the fork. With `{a} {b} {await load(a + b)}`, create a fork with `a = 10` and settle it, create a fork with `a = 20`, commit the first (the DOM shows `10 0 10`), commit the second while its run is pending, and set `b = 1`: the reference calls `load(1)` instead of `load(11)`, and when it settles the DOM shows `0 1 1`, so the committed `a = 10` is reverted. This is the defect [[ref:sec-annex-f-fork-commit-previous]].
- svelte 5.59.2 lets a committed fork overwrite a later write that was merged into an earlier batch. With `{a} {b} {await load(a)}`, set `a = 1; b = 1` (pending), create a fork with `b = 2`, set `b = 3` (merged into the first batch at once), commit the fork, and settle `load(1)`: the DOM shows `1 2 1` instead of `1 3 1`. This is the defect [[ref:sec-annex-f-fork-commit-merged]].

### Generated tests {#sec-annex-d-async-pkg-08-async-03-tests}

`tools/lean-packages/08-async-03.js` writes `tests/suite/90-formal-pkg-08-async-03`: 7 programs for each of the families `view`, `wait`, `independent`, `rebase`, `merge`, `overlap`, `supersede`, `fork`, `signal` (merges of step 3 of [[ref:sec-commitbatch]]) and `past` (such merges past an open batch; from the merge on, the calls are not compared). Each test compares, after the mount and after each input, the DOM, the runs of the effects with the values that they read, and the calls that the input started. The programs are random and are kept if the behavior of their family occurs. A program is cut before the first input for which the result is implementation-defined ([[ref:sec-annex-e-async-list]]) or decided by a defect of the reference ([[ref:sec-annex-f-async-settled-one-task]], and the findings above). Effects read no derived because of [[ref:sec-annex-f-unchanged-derived-loop]].

## Evaluations with suspension points {#sec-annex-d-async-pkg-08-async-04}

The files `SvelteAsync/Pkg08Async04*.lean` (namespace `SvelteAsync.Full.Pkg08Async04`) prove [[ref:async.expr.context-restored]], [[ref:async.expr.function-not-restored]], [[ref:async.derived.rerun]], [[ref:async.abort.after-await]], [[ref:async.script.function-context-lost]], [[ref:async.warn.reactivity-loss]], [[ref:async.warn.reactivity-loss-ignore]], [[ref:async.warn.reactivity-loss-for-await]], [[ref:async.warn.reactivity-loss-for-await-ignore]] and [[ref:async.warn.waterfall]]. The command `pkg-08-async-04` of `svelte-model` runs the definitions of the theorems. `AxiomsPkg08Async04.lean` audits the theorems, and `Pkg08Async04Examples.lean` shows that their hypotheses are satisfiable.

### Definitions {#sec-annex-d-async-pkg-08-async-04-defs}

- `EP`: the code of an evaluation: reads of sources, deriveds and async deriveds (plain, in `untrack`, or by a reaction while a batch is processed), awaits, calls of async functions, awaits of the promises of these calls, `getAbortSignal()`, creations of effects and reads of the component context. What can fail gives its error to the continuation, so that `try` and `catch` are expressible. An await is `watched`, `ignored` (a `svelte-ignore` comment covers it) or `foreign` (in a module that is not compiled). `forAwait` is a `for await` statement with any iterator and any body.
- `exec`, `resume`: the runtime. The expression itself is thread `0`, and each call of an async function is a new thread, so that functions can run concurrently. `exec` runs one synchronous segment of a thread; `resume` continues a thread after an await. The activation `Act` of a thread says whether the context is lost and which awaits have been passed; an await of the expression itself keeps the context, an await of a called function loses it.
- `Lab`, `Walk`: what the code does, without any notion of reaction, and the traces of a program, each label with its thread. `InFunctionAfter good t i`: after the trace `t`, thread `i` is a function that has passed an await for which `good` holds, or was called by one that had. `InCodeAfter` and `InLoopBody` are similar. `Covered t i`: the last compiled await that the code of the thread follows is one that a comment covers; the return to the iterator of a `for await` statement counts as the awaits of that statement.
- `Runs`: the states of an evaluation, for all values, worlds, rejections, and numbers and orders of resumptions.
- `Cmp`, `St`, `step`, `Reach`: components and batches as in [[ref:sec-async-batches]], over evaluations that read, segment by segment, the view that their batch has at that moment. The code of an async derived can read those declared before it; the async deriveds of a script are created one after the other. The inputs are updates, forks that are discarded, and settlements.
- `WOp`, `wstep`, `wrun`: the inputs with reads by other code and timer tasks, and the async deriveds whose new value has not been read.

### Theorems {#sec-annex-d-async-pkg-08-async-04-theorems}

- `runs_core`: in every state of an evaluation, the dependencies, the warnings, the created effects and the results of the calls that need the context are determined by positions of the trace. `runs_stopped`: between two inputs every thread waits or has ended.
- `deps_exact`, `context_restored`, `function_not_restored`, `resume_function`: the dependencies are the plain reads that are not after an await of a function.
- `abort_after_await`, `abort_signal_calls`, `function_context_lost`, `effect_created`: which calls fail after an await, with which error, and that no other call does. `abort_after_await_fails`, `call_rejects`: an error that is not caught is the error of the evaluation.
- `reactivity_loss`, `no_reactivity_loss`: an evaluation warns once if a read of its trace must warn, and otherwise not. `ignored_covers`, `for_await_ignored`: a covered await covers the reads up to the next await, and a covered `for await` statement those of the later calls of `next` that follow only awaits of the statement. `for_await_covered_body`: a covered await in the body of a statement does not cover the next call of `next`. `for_await_warns`, `for_await_first`: which reads of the iterator warn. `forAwait_first`, `forAwait_later`: the traces of `for await` statements have the form that these theorems assume.
- `reach_inv`, `open_valid`, `shown_current`: in every reachable state, all dependencies of the committed evaluations, async deriveds included, have the committed values, and those of the evaluations of an open batch the values of its view.
- `derived_rerun`, `update_starts`, `async_dependency`, `update_committed`, `readers_current`, `open_pending`: a change of a dependency starts an evaluation; once its batch is committed, readers have the outcome of an evaluation that read only committed values.
- `function_not_restored_update`: a change of state that is not a dependency starts nothing.
- `waterfall`: a timer task warns exactly for the async deriveds with a new value that nothing has read. `read_when_shown`: a value that the template shows is read at once.

### Simplifications {#sec-annex-d-async-pkg-08-async-04-simplifications}

- The model records apart (`free`), and gives no warning for, a hidden read in the body of a `for await` statement and a hidden read after an await that started after a covered one, where the warning is implementation-defined ([[ref:sec-async-expressions-warnings]]). This includes the next call of `next` after a covered await in the body of a statement without a comment, for which [[ref:async.warn.reactivity-loss-for-await]] requires the warning; the test `08-async/warn-reactivity-loss-for-await-ignored-await-in-body` checks that case.
- The other cases that [[ref:sec-async-expressions-warnings]] leaves implementation-defined, a rejected await and a function that is called after an earlier suspension, are not distinguished: the model warns there.
- `await Promise.all(...)` is a sequence of awaits of the calls, so that a rejection is seen in the order of the calls. In the executable, an error thrown by the iterator of a `for await` statement cannot be caught in the same function.
- An evaluation that reads an async derived whose new evaluation is pending in the batch reads its last value in the batch, and is evaluated again when the new one is there. An async derived that failed is read as a default value; the content is not shown then. A function without the context reads the committed value of an async derived.
- Step 3 of [[ref:sec-commitbatch]] (the merge caused by an aborted signal), the commit of a fork, destroyed content and `pending` snippets are not modelled.
- An obsolete evaluation goes on, and can warn, but what it reads in its own code are the last written values.

### Generated tests {#sec-annex-d-async-pkg-08-async-04-tests}

`tools/lean-packages/08-async-04.js` writes 45 tests to `tests/suite/90-formal-pkg-08-async-04`. Each one is a component with a list of inputs, and compares, after the mount and after each input, the content, the evaluations that have started, the warnings and the effects. The cases for which the warning is implementation-defined, the ordinary waterfall ([[ref:sec-annex-f-waterfall]]), and own reads after a nested call in development mode ([[ref:sec-annex-f-dev-nested-await]]) are not generated.

## Fork objects and abort signals across batches {#sec-annex-d-async-pkg-08-async-05}

The files `SvelteAsync/Pkg08Async05*.lean` (namespace `SvelteAsync.Full.Pkg08Async05`) prove [[ref:async.fork.commit]], [[ref:async.fork.commit-promise]], [[ref:async.fork.commit-superseded]], [[ref:async.fork.commit-again]], [[ref:async.fork.discard-after-commit]], [[ref:async.fork.commit-discarded]], [[ref:async.fork.timing]], [[ref:async.fork.throws]], [[ref:async.abort.fork-speculative]], [[ref:async.abort.fork-commit]], [[ref:async.abort.rerun]] and [[ref:async.abort.reason]]. They put fork objects, their promises and abort signals around the machine of [[ref:sec-annex-d-async-pkg-08-async-03]] without changing it, and the command `pkg-08-async-05` of `svelte-model` runs the definitions of the theorems. `AxiomsPkg08Async05.lean` audits the theorems, and `Pkg08Async05Examples.lean` shows that the hypotheses are satisfiable in reachable states.

### Definitions {#sec-annex-d-async-pkg-08-async-05-defs}

- `TSt`, `tstep`: the machine with the list of the committed evaluations that an open batch has evaluated again, recorded after every operation (`mark`). `Ab`: the runtime has aborted the signal of an evaluation.
- `Fn`: the function of a fork, a program that writes sources, reads sources and deriveds, throws, and calls `fork()`, whose error it may catch.
- `World`: the machine, the pending changes, the fork objects (active, committed or discarded, and whether step 9.a of [[ref:sec-commitbatch]] has discarded the batch), the promises of `commit()`, and the `AbortSignal` of every evaluation.
- `writeW`, `flushW`, `forkW`, `commitW`, `discardW`, `settleW`: the calls of a program and the settlement of a run. `WReach`: the reachable worlds; `WLater`: the later ones. `World.val`: the value of a source for code outside batches.
- `Evl`, `Cmt`, `Current`: a started run of an open batch, a fork or content that does not show; the committed evaluation of an expression; and an evaluation that nothing has replaced.
- `InViewOf`: an evaluation is part of the view of a batch, as [[ref:sec-getabortsignal]] lists them.
- `NoEffect`: every write of a fork is superseded by a later committed write, or changes no value.
- `SigSync`: the expressions that call `getAbortSignal()` read no async derived.

### Theorems {#sec-annex-d-async-pkg-08-async-05-theorems}

- `commit_reads`, `commit_settled`, `commit_overlap`, `commit_unsettled`, `commit_hidden`, `commit_later`: what `commit()` applies and shows before it returns, and later.
- `promise_fate`, `promise_resolves`, `promise_kept`: the promises of `commit()` in every world.
- `covered_gone`, `commit_superseded_once`, `commit_superseded`, `commit_no_effect`, `superseded_later`: forks of which no write takes effect. `CoveredBy` is the condition of step 9.a of [[ref:sec-commitbatch]].
- `commit_again`, `discard_after_commit`, `commit_discarded`: calls on a fork that is no longer active.
- `fork_timing`, `inner_fork_timing`, `effect_fork_timing`, `fork_flushes`, `fork_throws`: the call of `fork()`.
- `rerun_aborts`, `not_included_kept`: for every component, the evaluations in the view of a batch that has evaluated the expression are aborted, and a run that is still the run of its batch is not. `aborted_iff`, `included_aborts`, `abort_cause`: with `SigSync`, a signal is aborted exactly when its evaluation is replaced, in the same flush, and by nothing else.
- `speculative`, `fork_aborts_nothing`: forks that are not committed abort no signal outside them. `commit_aborts_committed`, `commit_aborts_view`, `commit_aborts`: what `commit()` aborts.
- `rerun_signal`, `kept_signal`, `fork_signal`, `commit_signal`, `commit_signal_included`: the same for the `AbortSignal` objects that a program has, when its calls return.
- `abort_reason`, `abort_reason_destroy`: the reason is an `Error`.

### Simplifications {#sec-annex-d-async-pkg-08-async-05-simplifications}

- Whether an effect is active is a parameter of `forkW`; the text of the error messages is not modelled.
- `commit()` with changes that are not flushed leaves them pending, as the test `fixed-commit-unflushed` checks.
- The evaluations with signals are those of async expressions and async deriveds; effects and synchronous deriveds that call `getAbortSignal()` ([[ref:async.abort.effect]]) are not in this model, but in that of [[ref:sec-annex-d-async-pkg-08-async-11]].
- `SigSync` cannot be dropped from `aborted_iff`: a batch whose evaluation is blocked by an async derived, and then no longer depends on its changes, gives the evaluation up, and the committed evaluation, already aborted, is the only one again.
- When a fork evaluates an expression and is committed while a batch waits for its own, still valid, run of the same expression, the model aborts the signal of the evaluation that the fork has made the committed one at once. When this happens, at the latest at the commit of the batch, is implementation-defined ([[ref:sec-annex-e-async]]).

### Generated tests {#sec-annex-d-async-pkg-08-async-05-tests}

`tools/lean-packages/08-async-05.js` writes `tests/suite/90-formal-pkg-08-async-05` (46 tests). A test compares the DOM, the values and the results of `fork()` before the calls of a step return, the signals that were aborted after a `flushSync()` that follows, and after every step the DOM, the promises of `commit()`, the calls that started, and the signals that were aborted, with their reasons. When the work of a fork is pending at `commit()`, the tests accept that the signals that it replaces are aborted at any time until the batch is committed.

## Effects in async mode {#sec-annex-d-async-pkg-08-async-06}

The files `SvelteAsync/Pkg08Async06*.lean` (namespace `SvelteAsync.Full.Pkg08Async06`) prove [[ref:async.batch.effects]], [[ref:async.order.block-before-pre]], [[ref:async.fork.speculative]], [[ref:async.script.effects-after-await]] and [[ref:async.effect-pending.reactive]], [[ref:async.pending.effects-deferred]], and [[ref:async.abort.effect]] except for synchronous deriveds that read an async derived ([[ref:sec-annex-d-async-pkg-08-async-11]]). They put effects, template expressions and deriveds next to the machine of [[ref:sec-annex-d-async-pkg-08-async-05]] without changing it, and the command `pkg-08-async-06` of `svelte-model` runs the definitions of the theorems. `AxiomsPkg08Async06.lean` audits the theorems, and `Pkg08Async06Examples.lean` shows that the hypotheses are satisfiable in reachable states.

### Definitions {#sec-annex-d-async-pkg-08-async-06-defs}

- `RP`: the body of a reaction, a program that reads signals, async signals, deriveds and `$effect.pending()`, and may call `getAbortSignal()`. `Rx`: a reaction, with its kind, the unit whose content creates it, the script steps before its declaration, and its body. `Prog`: a component with its reactions.
- `wo`: the values that a reaction reads, those of the committed state. `react`: after every operation of the machine, every reaction is visited once; it runs if it has not run yet or a value that it read has changed. `$effect`s wait until their content shows (`mayRun`).
- `tick`: the microtask that writes the counts of `$effect.pending()`. `destroy`: reactions are destroyed.
- `XReach`: the states after the mount and any inputs, microtasks and destructions. `XLoop`: also those between two operations of an input. `XLater`: the later ones.
- `Prog.syn`: expressions that are synchronous deriveds and read no async derived. They are evaluated in the views of batches and forks, and `settleSyn` gives each evaluation its value at once.
- `G`, `gstep`: the current component context and active effect, which any code can change, and the scripts of several components, whose steps run interleaved.
- `ET`, `flushT`: the tree of the effects of an instance, and the flush of a batch with and without async mode.

### Theorems {#sec-annex-d-async-pkg-08-async-06-theorems}

- `effects_wait`, `no_commit_no_run`, `changed_runs`, `effects_current`: effects never see a change of a batch that is not committed, do not run while nothing is committed, and have run with the current values after a commit.
- `rerun_changed`: a reaction runs again only because a value that it read has changed, and no open batch or fork made that change.
- `deferred_waits`, `deferred_not_run`: an `$effect` runs only when its content is shown.
- `fork_speculative`, `commit_runs`: until `commit()`, the DOM and the runs of the effects do not depend on what the function of a fork writes.
- `script_as_sync`, `late_same`, `late_runs`: declarations after an `await` have the context and the owner of the initialisation, and their effects run as if they were declared before it.
- `signal_transparent`: a call of `getAbortSignal()` changes neither the values that a body reads nor its result.
- `effect_signal_iff`, `abort_before_run`, `speculative_keeps_signal`, `derived_signal`: when the signals of effects and synchronous deriveds are aborted.
- `pending_reader_runs`, `pending_reader_hidden`, `pending_reader_current`: readers of `$effect.pending()` run again when the count changes.
- `block_before_pre`, `flush_clean`, `pre_first_sync`: the order of blocks and `$effect.pre` effects in a flush.

### Simplifications {#sec-annex-d-async-pkg-08-async-06-simplifications}

- Those of [[ref:sec-annex-d-async-pkg-08-async-03]] and [[ref:sec-annex-d-async-pkg-08-async-05]] apply.
- Effects write no state. In async mode, svelte 5.59.2 updates a block that a write of an effect has invalidated right after that effect; in the model of the flush such a write would belong to a later batch.
- The order of a flush is a model of its own (`ET`): the machine visits the reactions that are not `$effect`s first, and then the `$effect`s, and has no blocks.
- The counts of `$effect.pending()` are written between inputs. An `$effect` that runs for the first time when a boundary shows its content can read the count before or after that microtask; the tests do not check which.
- `derived_signal` has the hypothesis `SigSync`: a derived that calls `getAbortSignal()` reads no async derived. For other deriveds the model is wrong: it aborts the signal when the async derived starts a new run, and svelte 5.59.2 only when the derived is evaluated again.
- In content that does not show yet, a reaction that reads an async derived whose run is pending again does not run until the run settles. svelte 5.59.2 runs it with the last value of the async derived when something else that it read changes.
- Contents that show in one input show one after the other, and the `$effect`s of each run then. svelte 5.59.2 runs the `$effect`s of all of them in the order of the effect tree.
- An `await` is a statement of its own in the model of scripts.

### Findings {#sec-annex-d-async-pkg-08-async-06-findings}

- svelte 5.59.2 aborts the wrong signal when a fork is committed while another fork has also evaluated the same synchronous derived. With `d = $derived.by(() => { getAbortSignal(); return a; })` and `{await d}`, create a fork with `a = 1` and one with `a = 2`, and commit the second: the signal of its own evaluation, which is now the current one, is aborted, and that of the evaluation with `a = 0`, which it replaces, is not. This violates [[ref:async.abort.effect]].
- svelte 5.59.2 runs the `$effect` of a component before that of a child component inside an `{#if}` block when the root content was waiting for an async expression, in the mount only. This violates [[ref:effect.order.component]].
- svelte 5.59.2 inserts the content of a boundary into the document next to its `pending` snippet if the boundary contains a component with a prop that depends on a top-level await: with `await q("x"); const p = 1;` and `<svelte:boundary><C {p} />{#snippet pending()}pending{/snippet}</svelte:boundary>`, where `C` is `<p>content {await q("y")}</p>`, the document is `pending<p> </p>` when `q("x")` has settled. This violates [[ref:async.pending.initial]]; the `$effect`s of the content are deferred correctly.

### Generated tests {#sec-annex-d-async-pkg-08-async-06-tests}

`tools/lean-packages/08-async-06.js` writes `tests/suite/90-formal-pkg-08-async-06` (31 tests). The programs are written by hand, one for each kind of situation, and the expectations are those of the model. A test compares, after the mount and after each input, the DOM, the runs of the effects with their values and the aborts of their signals, in one list with their order, and the aborted signals of deriveds that async expressions read; `context-*` compares the contexts and the owners of declarations, and `order-*` the runs of the blocks and effects of a flush in both modes. Random programs (effects in up to three boundaries, forks, signals, counts, and trees of blocks in both modes) were compared with svelte 5.59.2 as well and are not kept as tests: the trees agreed in all runs, and the differences of the other programs that were examined are the simplifications above, those of [[ref:sec-annex-d-async-pkg-08-async-03]], known defects of `$effect.pending()` ([[ref:sec-annex-f-effect-pending-const]]), and aspects that [[ref:sec-annex-e-async-list]] leaves to the implementation.

## Blocks that create and destroy async content {#sec-annex-d-async-pkg-08-async-07}

The files `SvelteAsync/Pkg08Async07*.lean` (namespace `SvelteAsync.Full.Pkg08Async07`) prove [[ref:async.expr.untaken-branch]], [[ref:async.expr.destroyed]], [[ref:async.expr.await-block]], [[ref:async.batch.new-content]], [[ref:async.pending.destroyed-work]] and [[ref:async.abort.destroy]]. The other machines of the library have a fixed set of async expressions; here the set is a function of the values of the signals. The command `pkg-08-async-07` of `svelte-model` runs the definitions of the theorems. `AxiomsPkg08Async07.lean` audits the theorems, and `Pkg08Async07Examples.lean` shows that the hypotheses are satisfiable in reachable states.

### Definitions {#sec-annex-d-async-pkg-08-async-07-defs}

- `T`: templates: expression tags, `{await q(id, request)}`, elements, `{#if}`, `{#each}` (keyed or not), `{#await}`, `svelte:boundary` with or without a `pending` snippet, components with an `$effect`, and `{$effect.pending()}`. `App`: a component, with its deriveds and what JavaScript does with conditions and collections as parameters.
- `walk`, `Selected`: the instances of the content that the blocks select for given values. An instance is identified by its place (`Path`): the position with the branches and items on the way. Nothing says when an effect is created or destroyed: it exists while some world has its instance.
- `St`: the committed writes and runs, the latest evaluations of the operands of await blocks, the boundaries that show their content, the effects that have run, and the open batches with their writes and runs.
- `step`: an update, which creates a batch, or the settlement of a promise. `validate` gives every open batch a run for the instances of its view that need one, and withdraws the others; `advance` merges or commits; `post` shows boundaries and runs effects. `Reach`: the states after the mount and any inputs.
- `latestOp`, `stale`: an await block uses the promise of its latest evaluation as long as the block exists, also when the batch that made it no longer has the block; and a batch evaluates the operand again when the run it would use has been superseded by a later evaluation that is not of another open batch.
- `begun`, `Passes`: the state in which an input is recorded, and the states that its settlement passes. `unmount`: the state after `unmount`.
- `dom`: the DOM. `srvInit`, `srvBody`: the runs and the body of a server render.
- `Gone`: no world has an async expression at the place.

### Theorems {#sec-annex-d-async-pkg-08-async-07-theorems}

- `reach_inv`: the invariants of every reachable state: every run belongs to an instance that exists, and every instance has a valid run.
- `untaken_blocks`, `untaken_started`, `untaken_validate`, `untaken_runs`, `untaken_server`: only selected async expressions are evaluated, on the client and on the server.
- `destroyed_ignored`: the outcome of a run whose content is gone changes nothing, however late it comes.
- `destroyed_aborted`: the signals of removed content are aborted, and stay aborted. `unmount_destroys`: `unmount` aborts the signals of all evaluations, and later outcomes change nothing.
- `outcome_iff`: a run is pending exactly while its promise has not settled, and its outcome is that of its promise.
- `open_waits`, `unit_shows_iff`, `counted_exists`, `await_not_pending`: a batch waits for a pending async expression of its view, a boundary for one of its own content, and `$effect.pending()` counts them; never the operand of an await block, nor a run of removed content.
- `withdrawn_shows`, `effects_deferred`, `effects_only_shown`, `effects_run`: a boundary whose remaining work is withdrawn shows its content, and its deferred effects have run.
- `new_content_runs`, `begun_same`, `content_waits`, `update_kept`, `commit_dom`, `commit_no_snippet`, `dom_values`: new content is evaluated in the batch that creates it. Nothing of the batch shows before its commit, which happens only when all expressions of its view whose boundaries show have settled; then the new content appears complete, with the other changes. No write is lost.
- `await_latest`, `await_current`, `await_settles`, `await_server`: what an await block shows for a suspending operand: the state of the promise of its latest evaluation, which is the one for the committed values unless an open batch made a later one.

### Simplifications {#sec-annex-d-async-pkg-08-async-07-simplifications}

- Conditions, collections and requests read signals and the items of the enclosing `{#each}` blocks, not the values of other async expressions; these are in the models of the files `Full*.lean`.
- Each branch of an await block is one token with the value: it has no content of its own. If the block has no pending branch, its token stands for nothing.
- An async expression whose promise rejected is a token that says that it throws. What a boundary does with the error is modelled in `Row08Fail.lean`.
- When a merge or a commit changes the runs of a batch, svelte 5.59.2 sometimes evaluates the operand of an await block again with the same request, where the model keeps the run (implementation-defined, [[ref:sec-annex-e-async]]); the generated tests avoid these inputs.
- The signals of runs of async expressions that an update withdraws from another open batch are aborted when the batches are validated. svelte 5.59.2 aborts some of them only when that batch is committed; the moment is implementation-defined ([[ref:sec-annex-e-async]]).
- Updates while the mount or an outer boundary is still waiting are handled as batches like later ones; the generated tests avoid interleavings for which the order is implementation-defined.
- Transitions, forks, `$state.eager` and the teardowns of effects are not modelled here.

## Async mode of the runtime {#sec-annex-d-async-pkg-92-annex-c-diagnostics-06}

`Pkg92AnnexCDiagnostics06.lean` and `Pkg92AnnexCDiagnostics06Thm.lean` (package 92-annex-c-diagnostics-06) model a runtime instance with its async mode ([[ref:sec-async-runtime-mode]]) and the calls that it gates ([[ref:sec-diagnostics-async-required]]).

**Definitions.** `Code` is a program: it loads code, reads and writes state, runs code in effects, in components that are mounted or hydrated and in server renders, and calls `fork(fn)` and `hydratable(key, fn)`, where `fn` is a program too; the continuation of a call receives its result or its exception. `St` is a runtime instance: the flag `asyncMode`, which only `St.load` sets, the world of [[ref:sec-annex-d-async-pkg-08-async-05]], the hydratable table of the current render, and a trace of events (`Ev`): loads, calls, errors that a call raises, entries of the functions of calls. `Code.run` runs a program for a runtime (`Side`) and a mode (`dev`). In async mode, `fork` is `forkW` and `hydratable` is `hydratableSrv` or `hydratableCli` ([[ref:sec-annex-d-ssr-full-hydratable]]). `traceOf` is the trace of a program on a new instance.

**Theorems.**

- `fork_requires_async`, `hydratable_requires_async`: in the trace of any program, a call of `fork` in the client runtime, or of `hydratable` in either runtime, before which no code compiled with `experimental.async` was loaded, is followed at once by its error `experimental_async_required`, and its function is never called.
- `fork_throws`, `hydratable_throws`: the program continues as after an exception at the place of the call; state, pending changes, forks and the hydratable table are unchanged. The check comes before those for `fork_timing` and `server_context_required`.
- `required_only_then`: no other call raises the error. `asyncMode_iff`: the runtime is in async mode if and only if such code has been loaded. `code_iff`: `Err.asyncRequired` is the only error of the model whose code is `experimental_async_required`.
- `run_seg`: the induction over programs from which these follow. `hydStart_client`: the start of `hydratable` agrees with `hydratableCli` for every result of the function.

**Simplifications.** A program does not wait: a load runs the code of the file at once, and every load is of a file that has not been loaded before. An effect runs at its place in the program; the generated tests create the effect of a component last. The program does not commit forks. The comparisons that the server runtime makes in development mode for a second call with the same key ([[ref:api.hydratable.server.clobbering]]) are not kept, since they concern the result of the render. `mount` and `hydrate` throw in the server runtime; a render in the client runtime is not meaningful. Whether a Svelte module compiled with the option puts the runtime in async mode when no component does is implementation-defined ([[ref:sec-annex-e-05-derived-effects]]): `load true` stands for a file that does, so the theorems hold for both choices.

**Generated tests.** `tools/lean-packages/92-annex-c-diagnostics-06.js` writes `tests/suite/90-formal-pkg-92-annex-c-diagnostics-06` (8 tests) from the subcommand `pkg-92-annex-c-diagnostics-06`: the same calls without the option (`off-*`) and with it (`on-*`), in a module and in a component that is mounted, hydrated and rendered on the server, each in a worker process of its own, and calls before and after an async component is loaded (`load`). A test compares the whole log, so a function that is called, a write that is applied or another code is found.

## Instance scripts with steps {#sec-annex-d-async-pkg-08-async-08}

The files `SvelteAsync/Pkg08Async08*.lean` (namespace `SvelteAsync.Pkg08Async08`) prove [[ref:async.script.suspend]], [[ref:async.script.context-restored]], [[ref:async.script.set-context]], [[ref:async.script.destroyed]], [[ref:async.script.exports]], [[ref:async.derived.in-step]], [[ref:async.derived.orphan]], [[ref:async.derived.server-module]] and [[ref:async.ssr.script]]. The other machines of the library take the steps of a script as given; here a script is code, whose steps, calls and exceptions follow from its execution. The command `pkg-08-async-08` of `svelte-model` runs the definitions of the theorems. `AxiomsPkg08Async08.lean` audits the theorems, and `Pkg08Async08Examples.lean` shows that the hypotheses are satisfiable in reachable states.

### Definitions {#sec-annex-d-async-pkg-08-async-08-defs}

- `Code`: the code of a script, a function, an event handler or a module, by its effects on Svelte: logging, reading and setting variables, `throw`, `getContext`, `setContext`, `await load(p)`, `$derived(await load(p, s))`, and calls of async functions with and without `await`. What follows an operation is an arbitrary function of its result.
- `exec`: the synchronous execution of code until it ends, throws or suspends. It depends on the global variables of the runtime (`Amb`): the current component context, and whether a step is running.
- `Thread`: a suspended execution, with the frames of the functions that await each other. `resume`: its continuation; a script gets its captured context back, unless its component is destroyed (sec-runscriptsteps).
- `Prog`: the components, with their scripts, templates (texts and child components, with the variables on which they depend) and exports, on the client or on the server.
- `Ev`, `step`: the mount, the creation of a node, the settlement of a promise, the resumption of a thread, a run of an event handler or module, a write of state, the destruction of a component, and the display of the content. `Reach`: the states after any events in any order.
- The log records what was done, by whom, and in which synchronous execution (`Pos`); nothing in the machine depends on it. `Path`: the runs of a script.
- `Returns`: the values that code can return, whatever it reads and awaits. `DoneAfter`: a function has returned a value after the last action of a script.
- `Inl`: two scripts that differ in that one awaits functions which create an async derived (`Creates`) where the other has their statements (`Code.bind`).

### Theorems {#sec-annex-d-async-pkg-08-async-08-theorems}

- `script_follows`, `resumes_after`, `await_value`, `called_value`, `suspended_goes_on`, `awaited_goes_on`: a script runs its steps in order; what follows an await runs after the fulfillment of the awaited promise, with its value, which is the value that the function returned if the script awaits a function.
- `content_after`, `text_value`, `text_rendered`, `reveal_waits`: content is created after the variables on which it depends are set, has their values, and is not shown while a script is suspended.
- `get_context`, `context_found`, `set_context_before`, `set_context_throws`, `set_context_reported`: the context functions before and after awaits.
- `destroyed_silent`: after the destruction of a component, its script does nothing and reports nothing.
- `instance_eq`, `export_available`, `export_early`: the exports on the instance.
- `created_as_declared`, `create_in_step`, `created_by_step`, `step_not_refused`, `derived_follows`: an async derived that a function creates in a step is that of the declaration in the script.
- `orphan_iff`, `exec_orphan`, `orphan_handler`, `orphan_module`, `orphan_script`, `orphan_after_await`, `orphan_rejects`: no other code creates one on the client.
- `server_module`, `module_goes_on`, `server_not_refused`: async deriveds of modules on the server.
- `server_as_client`: a server render goes through the states of the client.

### Simplifications {#sec-annex-d-async-pkg-08-async-08-simplifications}

- JavaScript enters only as the functions in `Code`. Every declaration with an await is a step of its own; the statements between two of them run without an interruption.
- The context is restored for all code after an await of the script. svelte 5.59.2 does not restore it for the rest of the statement that contains the await ([[ref:sec-annex-f-script-await-context]]).
- An exception of a script destroys the whole tree: there is one error boundary, around the root. Its handler and the `failed` snippet are not modelled.
- Expressions of async deriveds read at most one source, and an async derived keeps the outcome of its latest call; batches, views and outdated runs are those of the other machines of the library. The texts are the current values, also while an evaluation is pending; the tests do not compare them then.
- The order in which nodes are created, promises settle and threads resume is arbitrary in the theorems. The executable resumes threads in the order of their suspension and creates nodes in document order.
- The template has no blocks other than those that the destruction of a component stands for, and components have no props.
- `getContext` stands for the functions that read context; one test uses `hasContext` and `getAllContexts` instead.
- There are no declaration tags. While one is evaluated, an async derived can be created as in a step ([[ref:sec-async-derived-runtime]]).

### Findings {#sec-annex-d-async-pkg-08-async-08-findings}

- In production mode, a constant that is exported after a top-level await is never available on the instance ([[ref:sec-annex-f-exports-const-after-await]]).
- A component that is destroyed while its script waits for an async derived keeps the boundary around it pending ([[ref:sec-annex-f-pending-const-destroyed]]).

### Generated tests {#sec-annex-d-async-pkg-08-async-08-tests}

`tools/lean-packages/08-async-08.js` writes `tests/suite/90-formal-pkg-08-async-08` (23 tests). The programs are written by hand, one for each kind of situation, and the expectations are those of the model: after the mount and after each input, a test compares what the code has logged, called and thrown, in order, the texts of the document, and the exports of the instance. Two of the tests are expected failures (`defect-*`).

## The focus rule of bound inputs and selects {#sec-annex-d-async-pkg-11-11}

`Pkg11Bindings11.lean` and `Pkg11Bindings11{Thm,Exe,Examples,Axioms}.lean`; command `bindings-focus`; the same generator.

**Definitions.** `X` is a state of the extended machine ([[ref:sec-annex-d-async-full]]) with an element that is bound to one source, whether it has the focus, and, for each task, whether its last write to the source was made by the binding (`own_last`). Every step of the machine is made by its own functions; after a commit that gives the source another write, `effX` runs the binding effect. A `Host` says how an element is read and written: a text input, a number-like input, a `select`, or a `select multiple`. Tasks (`Act`: the user, step 4 of BindValue, other code), settlements, the tick of step 2.d of BindValue and changes of the focus come in any order.

**Theorems.** `runX_reach`: the machine reaches every state of the component. `focused_deferred`, `effect_idle`: at the commit of a batch, the element is kept exactly if it is focused and the binding made the last write of the batch to the bound value, and written with the committed value otherwise. `typed_stays`, with `text_stays`, `number_stays`, `select_stays`, `select_many_stays` and `stays_from_start`: while the focus stays and only the binding writes the source, the element shows what the user gave it last, whatever is pending and in whatever order it settles ([[ref:bind.value.focused-deferred]], [[ref:bind.select.focused-deferred]]).

**Simplifications.** The element exists from the start, also while the content that contains it does not show. Each task has its own batch. The bound value is a source, and the setter of a function binding a function of the assigned value. The selection inside an input, the rule for dates are not modelled. The command runs a `select multiple` as a `select` whose value is an array with one item.

## `$state.eager` in reactions and handlers (package 04-state-12) {#sec-annex-d-async-pkg-04-state-12}

The files `SvelteAsync/Pkg04State12*.lean` (namespace `SvelteAsync.Pkg04State12`) prove [[ref:state.eager.outside-reaction]], [[ref:state.eager.no-pending]], [[ref:state.eager.pending]], [[ref:state.eager.failed-read]] and [[ref:state.eager.once]] over the machine of batches of this annex. The command `pkg-04-state-12` of `svelte-model` runs the definitions of the theorems. `Pkg04State12Axioms.lean` audits the theorems, and `Pkg04State12Examples.lean` shows that the hypotheses hold in reachable states.

**Definitions.** `Arg` is the argument of a rune call and `Code` the code of a reaction or handler: programs that read signals and may throw. `evalEager` is EvaluateEager ([[ref:sec-evaluateeager]]), with the current view and the latest values (`eagerSrc`). `Rx` is a reaction with the condition of the block around it; `estep` is an input of the machine followed by the flush that commits (`commitPhase`) and the microtask of step 6 (`eagerPhase`). `runH` runs a handler or a script. `Waits`: the batch created at a time, or the one it was merged into, is open.

**Theorems.**

- `reach_fresh`: in every reachable state, what a reaction has recorded is what a run in that state gives. `run_congr`: a run is determined by the values that it recorded.
- `outside_reaction`: outside a reaction `$state.eager(e)` is `e`, for an expression and for whole handlers.
- `no_pending`, `no_pending_updated`: without a pending batch it is `e` in the reactions too, after every change.
- `pending_shows`, `pending_until`: while a batch waits, `$state.eager(e)` shows the latest values, and reactions without it do not run. `update_waits`: nothing is committed by an update whose batch waits after the flush.
- `every_position`, `pending_position`: a reaction shows what its code gives in the current view with each `$state.eager(e)`, at any position, replaced by the value of `e` for the latest values, or by `e` if that throws (`Code.known`).
- `failed_read`, `failed_unchanged`: an exception of the evaluation with the latest values is ignored.
- `once`, `once_signal`, `at_most_once`: one change of a source or derived that a reaction reads directly runs the reaction once.
- `own_reach`: every write is committed or in the open batch that has its id, and no committed write has the id of an open batch.

**Simplifications.** The argument of `$state.eager` contains no `$state.eager`. The content of a block is one reaction with the condition of the block. An exception of a reaction stays in it as its result; no error boundary is modelled. The eager version source is not a number, but the fact that its increment runs the reaction. Forks are inputs of the machine, but the tests of this package do not use them.

**Generated tests.** `tools/lean-packages/04-state-12.js` writes `tests/suite/90-formal-pkg-04-state-12` (12 tests, 6 of them for this section): programs written by hand, whose reactions, conditions, logs of handlers and of the script, and numbers of runs are compared with the model after each input. `eager-failed-read`, `eager-once` and `eager-once-async` are expected failures ([[ref:sec-annex-f-eager-failed-read]], [[ref:sec-annex-f-eager-duplicate-run]]).

## `$inspect` and forks {#sec-annex-d-async-pkg-06-props-12}

The files `SvelteAsync/Pkg06Props12*.lean` (namespace `SvelteAsync.Pkg06Props12`) prove [[ref:inspect.fork]]. They add the eager effects of `$inspect(...).with(callback)` ([[ref:sec-evaluateinspect]]) to the base machine of [[ref:sec-annex-d-async-model]], which has batches, async expressions and forks. The command `pkg-06-props-12` of `svelte-model` runs the definitions of the theorems. `Pkg06Props12Axioms.lean` audits the 83 theorems, and `Pkg06Props12Examples.lean` shows that the hypotheses hold in reachable states.

### Definitions {#sec-annex-d-async-pkg-06-props-12-defs}

- `Insp`, `Call`, `ISt`: an evaluated `$inspect` with the dependencies of its last run and the values that they had; a call of a callback; the state of the base machine with the `$inspect`s and all calls so far.
- `world`: the values that an eager effect reads, those of the real world (`eagerSrc`, [[ref:sec-annex-d-async-ext-eager]]).
- `runI`, `pass`: an eager effect runs again if a signal that it read has another value now; the pass over all of them.
- `drop`: an input without the writes that do not change their source ([[ref:sec-internalset]], step 1).
- `worlds`, `istep`: an input makes its writes one after the other, with a pass after each; `commit()`, `discard()` and a settlement are followed by one pass; then the base machine flushes, evaluates and commits. The writes of the function of a fork are followed by the same passes as those of an update: nothing in the definitions excepts forks.
- `IReach`: the states after any inputs. An `$inspect` can be evaluated at any time, also while a fork is pending.

### Theorems {#sec-annex-d-async-pkg-06-props-12-theorems}

- `eagerSrc_step`, `eagerSrc_fork`, `eagerSrc_discard`, `eagerSrc_resolve`, `eagerSrc_update`: what leaves the real world as it is. `commit_applies`, `commit_keeps`: what `commit()` changes.
- `ireach_cur`: in every reachable state, every eager effect has last run with the values that the real world has now.
- `fork_silent`, `discard_silent`, `resolve_silent`, `unrelated_silent`: creating a fork, discarding one, settling async work, and an update of sources on which no inspected expression depends (with any forks pending) call no callback.
- `fork_invisible`, `discard_invisible`: whatever happens while a fork is pending, and after it is discarded, the calls are those of the same inputs without the fork.
- `commit_calls`: `commit()` calls the callback once for each `$inspect` that reads a signal whose value the commit changes, with the new values, before async work of the fork settles, and calls no other.
- `commit_update`: this is the case for a source that the fork wrote with another value, unless a later batch wrote it. `commit_superseded`, `commit_gone`: the cases in which `commit()` calls nothing.
- `open_exec`: a pending fork keeps the writes that its function made, whatever is flushed, merged, committed or discarded meanwhile. `fork_commit_src`: the sources after its commit, given by these writes and the state that the same inputs reach without the fork (`applied`).
- `fork_commit_calls`, `fork_commit_update`: the calls of a fork from its creation to its commit, for any inputs between: those of the inputs without the fork, and then exactly one `"update"` for each `$inspect` that reads a signal which the writes of the function change, with the values written. The statements do not mention the batch of the fork, so they also exclude a machine that loses its writes.
- `keep_assign`: the writes that `drop` leaves out change nothing.

### Simplifications {#sec-annex-d-async-pkg-06-props-12-simplifications}

- The writes of a fork and of an update are lists of sources and values. The inspected expressions are programs that read sources and synchronous deriveds; they do not throw, and the callbacks write no state. State proxies, snapshots and errors are the subject of the packages 06-props-08 and 06-props-09.
- Whether a dependency changed is decided by its value, as in [[ref:sec-internalset]]; the reference implementation compares versions ([[ref:sec-annex-f-inspect-fork-same-value]]).
- No effect writes state during a flush, and an `$inspect` is not destroyed ([[ref:inspect.destroy]]).
- The pass goes over the `$inspect`s in the order of their evaluation; the order is implementation-defined, and the tests do not compare it.

### Generated tests {#sec-annex-d-async-pkg-06-props-12-tests}

`tools/lean-packages/06-props-12.js` writes `tests/suite/90-formal-pkg-06-props-12` (15 tests): 9 programs written by hand, 3 random ones, and 3 random ones with an async expression whose work is settled in any order. After each input, a test compares the calls made before the input returns, checks that the flush adds none, and compares the DOM. `defect-same-value` is an expected failure ([[ref:sec-annex-f-inspect-fork-same-value]]). With other seeds, 9 of 200 random programs with async work fail on 5.59.2, because of the defects of [[ref:sec-annex-f-fork-commit-merged]] and [[ref:sec-annex-f-fork-commit-previous]]; `commit()` then also calls `$inspect` for a write that a later one has replaced.

## Declaration tags with `await` {#sec-annex-d-async-pkg-10-template-tags-12}

The modules `SvelteAsync/Pkg10TemplateTags12*.lean` (package 10-template-tags-12) are about declaration tags whose initializers contain `await`. The subcommand `declaration-tags-async` runs the machine.

**Definitions.**

- `Ini`: the evaluation of an initializer, as what it reads (state variables, bindings, `getContext`) and awaits; what follows is an arbitrary function of the result.
- `Inst`: an instance of a fragment, which evaluates its declarators one after the other; `Der`: an async derived ([[ref:sec-async-derived]]); `W.amb`: the current component context and active effect.
- `step`: the creation and the destruction of an instance, the fulfillment of a promise, a change of state, the resumption of an instance or of a derived, and other code, which leaves any context. `Reach` are the states after any events in any order.
- `Path`: the evaluations of a code; `Gives`: its value for the current state.

**Theorems.**

- `reach_inv`: the invariant; `steps_grow`: the log and the bindings are only extended.
- `await_at_most_once`, `await_once`, `await_keeps` ([[ref:decl.await.once]]); `derived_shown`, `derived_again`, `derived_settled` ([[ref:decl.await.derived]]).
- `context_restored`, `owner_restored`, `no_context_error`, `goes_on`, `goes_on_ordered` ([[ref:decl.await.context]]). The only error is a ReferenceError, and only of an evaluation that comes to the read of its own binding or of a later one (`Forward`).
- `destroyed_stops` ([[ref:decl.await.destroyed]]): after the destruction of an instance the initializers of no further declarators are evaluated and their deriveds are not created, whatever happens later.

**Simplifications.**

- A promise is given by its request and is not rejected. A text changes when the value of its derived arrives, not with the rest of the batch ([[ref:sec-async-batches]]).
- A `$derived` without `await` is evaluated when it is created. The bindings are not assigned, and there are no patterns, which are the matter of the synchronous model.
- A destroyed instance finishes its suspended initializer and evaluates no further declarator. For the remaining declarators of the same tag this is implementation-defined.

## Client boundary tasks {#sec-annex-d-lean-pkg-16-special-elements-12}

The modules `SvelteAsync/Pkg16SpecialElements12*.lean` (package 16-special-elements-12) model how `<svelte:boundary>` handles an exception on the client: [[ref:sec-boundaryhandleerror]], [[ref:sec-boundaryhandleerrornow]] and [[ref:sec-boundaryfail]], with `transformError`, the reset function and forks. `svelte-model pkg-16-special-elements-12` runs the definitions below; `tools/lean-packages/16-special-elements-12.js` generates `90-formal-pkg-16-special-elements-12` from it.

**Definitions.**

- `T` is a template (texts, elements, `{#if}`, effects, boundaries) and `F` an instance of it. `mk` instantiates; `walk` performs the traversal of a flush, its user effects, or an action at one boundary. An exception unwinds to the innermost boundary that is able to handle errors, which destroys what it shows and queues a boundary task (`St.take`).
- `Page` has the instance, the state of the program, the queue of boundary tasks, the tasks that wait for a thenable, the reset functions and the forks. `Page.step` is one step: a write, a boundary task, a traversal, a settlement, a call of a reset function, `fork`, `commit`, `discard`, `unmount`. `Page.flush` is Flush: tasks in the order queued, then a traversal, until no task is left.
- `St.log` records the runs and teardown functions of effects, the exceptions taken, and the calls and results of every task. `Fin` lists the sequences of events that a task can have.
- `look b` finds a boundary and the boundaries around it, `fill b l` is the document with the nodes `l` in the place of what the boundary shows, and `firstAble` is the next enclosing boundary that is able to handle errors.
- `scan` is what a fork computes, with the exceptions that it keeps.

**Theorems**, for every template, state, functions of the program and run (`Reach`):

- `reach_story`: the events of every boundary task are one of the sequences of `Fin`, or the task is queued or waits. `onerror_args` ([[ref:svelte-boundary.onerror]], [[ref:svelte-boundary.transform-error]]), `shown_args` ([[ref:svelte-boundary.failed]], [[ref:svelte-boundary.failed-read]]), `last_event`: consequences for the log.
- `teardown_before` and `content_removed` ([[ref:svelte-boundary.remove-content]]): the teardown functions run before `onerror` is called; and from the step in which the boundary takes the exception on, no node that it showed is in the document again. `place_fresh`: what is in its place after that was created later.
- `update_takes`, `create_takes` ([[ref:svelte-boundary.onerror-only]], [[ref:svelte-boundary.failed-effect-error]]): a boundary takes an exception of its content or of its failed snippet.
- `onerror_called`, `failed_rendered`, `nothing_rendered` ([[ref:svelte-boundary.failed-falsy]]), `onerror_throws`, `onerror_junk` ([[ref:svelte-boundary.onerror-throws]]), `failed_throws` ([[ref:svelte-boundary.failed-throws]]), `transform_throws` ([[ref:svelte-boundary.transform-error-throws]]), `transform_rejects` ([[ref:svelte-boundary.transform-error-rejects]]): what the step of a task does to the page, and where exceptions go. `onerror_called_any`, `failed_rendered_any` and `nothing_rendered_any` are the forms for every run, `onerror_unmounts_throws` and `failed_junk` two more cases.
- `not_during_throw`, `step_handles`, `flush_handles`, `queued_handled` ([[ref:svelte-boundary.timing]]); `destroyed`, `onerror_unmounts` ([[ref:svelte-boundary.destroyed-before-handled]]).
- `fork_pending`, `fork_discarded`, `scan_complete`, `commit_handles`, `fork_commit` ([[ref:svelte-boundary.fork-deferred]]).
- `safe_hold`: a boundary with a task in progress shows nothing and has no second task, in the runs in which no reset function of it is called, and no fork that keeps an exception for it is committed, in the meantime (`Safe`). `content_gone`, `onerror_called`, `failed_rendered` and `nothing_rendered` use it: in these runs nothing is in the place of the content. In the other runs the algorithms let the reset function create new content next to the task, and the failed snippet comes after it (`failed_rendered_any`).

**Simplifications.** Expressions are functions of the state that run again when the value that they read changes; there are no deriveds. Each blocks, components with props, the `pending` snippet, async expressions, outros and hydration are left out. A traversal visits the instance in tree order, and the user effects run after it. A fork computes the conditions of blocks and new branches, not the expressions and effects of existing content. The warning and the error of the reset function are not modelled: a second call, or one for a destroyed boundary, does nothing. That a microtask runs is an assumption about the host. The generated tests do not compare the order of an effect created outside a flush with a boundary task, which is implementation-defined, and do not go on after an exception that leaves a flush while other tasks are queued, where the reference loses them.

## Reset functions of boundaries {#sec-annex-d-lean-pkg-16-special-elements-13}

The modules `SvelteAsync/Pkg16SpecialElements13*.lean` (package 16-special-elements-13) model the calls of the reset function of a `<svelte:boundary>` ([[ref:sec-svelte-boundary-client]]). They extend the pages of [[ref:sec-annex-d-lean-pkg-16-special-elements-12]]. `svelte-model pkg-16-special-elements-13` runs the definitions below; `tools/lean-packages/16-special-elements-13.js` generates `90-formal-pkg-16-special-elements-13` from it.

**Definitions.**

- `Prog` is the body of a function of the program, `onerror` or a teardown function: it reads and writes the state, calls reset functions and can catch what they throw, unmounts, or throws. `exec` runs it.
- `Pg` is a page with the reset functions that are in their onerror call (`busy`), the boundaries that are being destroyed (`dying`), the record of all calls (`calls`), and where the failed snippet of a boundary begins (`keep`). `Pg.reset` is the call of a reset function: it is ignored, warns, throws, or creates the content. `Pg.split` gives the two parts of what a boundary shows: what a reset leaves, and the failed snippet, which it removes; `Pg.renew` removes the snippet and creates the content.
- `Pg.step` is one step: one of the page, a boundary task, a call, a pending teardown function, or the `onerror` call of a hydrated boundary. `hydrate` starts a page from the output of a server that rendered some boundaries as failed.

**Theorems**, for every template, state, functions of the program and run (`Reach`), from a mount or a hydration:

- `reset_creates`, `call_creates` ([[ref:svelte-boundary.reset]]): the first call removes the failed snippet, whose teardown functions run and of which no node stays in the document, and creates the content that the boundary has in the present state, in new nodes. `split_parts`, `display_split`: what is removed is exactly the instance of the snippet. Content that another reset function of the boundary has created stays.
- `reset_again`, `task_calls` ([[ref:svelte-boundary.reset-again]]): the boundary takes an exception of the new content, and `onerror` gets a reset function that is new.
- `reset_noop`, `calls_word` ([[ref:svelte-boundary.reset-noop]]): later calls only warn; the results of all calls of one reset function in a run.
- `onerror_reset`, `onerror_calls`, `onerror_reset_uncaught`, `hyd_calls`, `never_threw` ([[ref:svelte-boundary.reset-onerror]]): the call in `onerror` throws and creates nothing, and no other call throws this error.
- `after_onerror_threw` ([[ref:svelte-boundary.reset-after-onerror-throws]]).
- `reset_destroyed`, `teardown_reset`, `destroyed_calls` ([[ref:svelte-boundary.reset-destroyed]]).
- `hydrate_failed_reset` ([[ref:svelte-boundary.hydrate.failed-reset]]).

**Simplifications.** Those of [[ref:sec-annex-d-lean-pkg-16-special-elements-12]] hold, except those about hydration and the results of a second call. Outros of the failed snippet are left out. The teardown functions of a step run after it, in the order of the reference; they do not throw or unmount. All boundaries in the part that a step destroys count as being destroyed, also one that the destruction has not reached when the teardown function of an earlier sibling runs, which is implementation-defined ([[ref:sec-annex-e-special-elements-list]]). When the content of a boundary is there twice, because the program called a second reset function of it, and the boundary takes an exception, the model removes both, as [[ref:svelte-boundary.remove-content]] says; the reference leaves the first one in the document ([[ref:sec-annex-f-boundary-content-twice]]). `effect_in_teardown` for effects of content that a teardown function creates is not modelled. The generated tests avoid these cases and the order of effects created outside a flush, which is implementation-defined.

## Evaluations of all kinds of reactions {#sec-annex-d-async-pkg-08-async-11}

The files `SvelteAsync/Pkg08Async11*.lean` (namespace `SvelteAsync.Pkg08Async11`) prove [[ref:async.derived.equal]] and [[ref:async.abort.effect]]. They have a machine of their own, in which every reaction, also a synchronous derived, has evaluations in the real world and in the view of every open batch and fork. The command `pkg-08-async-11` of `svelte-model` runs the definitions of the theorems. `Pkg08Async11Axioms.lean` audits the theorems, and `Pkg08Async11Examples.lean` shows that the hypotheses are satisfiable in reachable states.

### Definitions {#sec-annex-d-async-pkg-08-async-11-defs}

- `Prog`: sources and reactions of the kinds `sync` (a derived without `await`), `asy` (an async expression or async derived), `block` and `eff`, in the order of their creation; `par` gives the block around a reaction and the value with which it shows this content. `Body`: what a reaction does, which can depend on every value read: read a source or an earlier reaction, call `getAbortSignal()`, return a value.
- `World`: writes with the number of the batch that made them, the last outcomes of async expressions, and evaluations (`Eval`: the values read, whether a signal was requested, the result). There is one for the real world and one for each open batch and fork. `viewW`, `den`: the view of a batch ([[ref:sec-async-batch-view]]) and the value of a reaction in a view.
- `visit`: a reaction is brought up to date in a view; it is evaluated if a value that it read has changed there. `start`: an evaluation starts and aborts the signals of those that it replaces ([[ref:sec-getabortsignal]]).
- `validate`, `merge`, `commitW`, `effects`, `discard`, `act`: the operations of [[ref:sec-commitbatch]] and [[ref:sec-mergebatch]]. `prune`: reactions that exist in no view are destroyed, and synchronous deriveds that no evaluation reads are disconnected. `step`: an input (an update, `fork()`, `commit()`, `discard()`, a settlement) and all the operations that follow. `Reach`: the states after inputs; `Mid`: those between two operations.
- `log`: a record of all starts, which only the theorems use.

### Theorems {#sec-annex-d-async-pkg-08-async-11-thms}

- `reach_g`: the invariant `G` of all states: an evaluation is used in one place, and its signal is aborted only as `aborted_iff` says. `reach_mrg`: after an input no batch waits for a merge.
- [[ref:async.derived.equal]]: `rerun_changed`, a reaction that depends only on an async derived (`DependsOnly`) is evaluated again only in a view in which the derived has another value than in the replaced evaluation. `derived_equal`, an outcome equal to the value in the view of the batch leaves the view as it is, starts no evaluation of the reaction there and keeps the one that was started with this value, in particular when an included open batch gave the value (`view_val`). `derived_equal_input`, the same for the whole input when no other value of the derived is around.
- [[ref:async.abort.effect]], for reactions of every kind: `signal_values`, `signal_requested`, `aborted_iff`, `held_live`, `current_live`; `rerun_aborts`, `merge_aborts`, `commit_aborts` and `discard_aborts`, which say exactly which signals an operation aborts, and `effects_aborts` the same for the effects of a commit; `validate_fresh` and `effects_fresh` (what is evaluated again), `dead_aborted` and `unread_aborted`.

### Simplifications {#sec-annex-d-async-pkg-08-async-11-simplifications}

- Outcomes are values: no evaluation throws and no promise is rejected. Values are compared by a decidable equality.
- Effects run only when a batch is committed, and write no state. A template effect in new content, which can run in the view of the batch that creates the content, has to be written as a `block` without content. A reaction is evaluated again when a value that it read differs, not when it was written; so an effect does not run again after `a = 1; a = 0`.
- There are no boundaries with a `pending` snippet, and content that a batch removes and shows again before a commit keeps its evaluations.
- Of the implementation-defined points of [[ref:sec-annex-e-async]]: an outcome does not count as a write for the overlap of batches, so the exception of [[ref:async.derived.equal]] does not arise; the evaluations of a fork replace the others when its batch is committed; a committed evaluation is replaced when that of the later batch is committed; the batch of the mount overlaps all others.

### Generated tests {#sec-annex-d-async-pkg-08-async-11-tests}

`tools/lean-packages/08-async-11.js` writes the 23 tests of `tests/suite/90-formal-pkg-08-async-11/`. They compare, after every input, the values shown, the evaluations started and the aborted signals. All pass against svelte 5.59.2. Random programs of the same form have found the defects that the generator avoids:

- An evaluation of a synchronous derived with a signal for a batch aborts the signal of its evaluation in an earlier batch that does not overlap it, and the two batches are combined ([[ref:sec-annex-f-abort-derived-independent-batch]]).
- When a batch is committed while a later one that writes the same source is open, the signal of the new, current evaluation of a template effect, or of a derived that only an effect reads, is aborted at once ([[ref:sec-annex-f-abort-derived-commit]]).

## Async expressions at every position {#sec-annex-d-async-pkg-08-async-12}

The files `SvelteAsync/Pkg08Async12*.lean` (namespace `SvelteAsync.Pkg08Async12`) and `SvelteStatic/Pkg08Async12*.lean` (namespace `SvelteStatic.Pkg08Async12`) prove [[ref:async.suspending.positions]], with the acceptance of [[ref:async.enable.option]] from package 08-async-01. In the machine of package 08-async-07 only expression tags and the operands of await blocks are async; here every expression of a template can be. The command `pkg-08-async-12` of `svelte-model` runs the definitions of the theorems, and `pkg-08-async-12-syntax` runs them for the template that `comp` gives for a parsed component. `Pkg08Async12Axioms.lean` audits the theorems, and `Pkg08Async12Examples.lean` shows that the hypotheses are satisfiable in reachable states.

### Definitions {#sec-annex-d-async-pkg-08-async-12-defs}

- `Prg`: the body of an async expression. It reads, awaits, continues with the outcome, and so on; its continuations are arbitrary functions. `go`, `eval`: what it did, given the outcomes that it has received.
- `T`: a template. Expression tags, `{@html}`, attributes, spreads, `class:` and `style:` directives, the tag of a `svelte:element`, the expressions of `{#if}`, `{:else if}`, `{#each}` and `{#key}`, props, arguments of `{@render}` tags and `{@const}` tags have an expression that is synchronous or async (`Ex`); await blocks have an operand. `Pos` are the positions.
- `walk`: the async expressions in the content that the blocks select, for signal values and the outcomes of the evaluations. `Sel`: the way to a node of this content. `Shown`: the part of it that shows.
- `Run`, `table`: an evaluation, and the evaluations of a world: the real world, or the view of an open batch. A table is always computed from the template; a run is taken over from another world if everything that it read is the same.
- `step`, `Reach`: updates and settlements in any order, from any mount. `dom`: what shows.
- `comp`: the template of a fragment of the syntax ([[ref:sec-fragments-syntax]]); `Lang` is what the semantics takes from JavaScript, and `Respects` says that an expression or an argument with a suspending `await` is an async expression. `Listed`: the positions of the requirement. `Sub`: a node is in the source of a template.

### Theorems {#sec-annex-d-async-pkg-08-async-12-theorems}

- `suspending_positions`: a component in async mode without a forbidden `await` is accepted, and every expression with a suspending `await` at a listed position is evaluated and shown there, and so is every argument with one of a `{@render}` tag. `listed_evaluated` and `await_evaluated` are the parts for one position; `listed_complete`: the listed positions are all at which the early errors accept `await`, but for declaration tags ([[ref:decl.await.once]], [[ref:decl.await.derived]]) the key of an each block, `{@debug}` tags (whose arguments cannot have an `await`), `on:` directives, and the chunks of a `this` attribute that are not the tag expression; `call_split`: in a `{@render}` tag, it is in an argument or in the callee, which is not listed. `inside_sub`: they are found at every depth.
- `position_evaluated`, `run_selected`, `calls_selected`: the evaluations of a world are those of the async expressions in the content that its values select, each with the values of the world and the outcomes of its own calls; nothing is evaluated in a branch that is not selected.
- `position_shown`, `no_hole`: where a node shows, each of its expressions has settled for the committed values, and the DOM has the value or the reason of the rejection.
- `update_written`, `step_written`, `update_waits`, `dom_waits`, `nothing_left`: the writes of an update are kept until they are committed; an open batch waits for an async expression that would show, at any position; what shows changes only with a commit or when a boundary shows its content; when no promise is pending, everything is committed and the component shows.
- `position_await`, `await_current`: an await block evaluates its operand in the same way, but nothing waits for it, and the block shows the state of its latest evaluation.
- `obsolete_ignored`: the outcome of an evaluation that no world has changes nothing.

### Simplifications {#sec-annex-d-async-pkg-08-async-12-simplifications}

- No forks, `$state.eager`, abort signals, effects or transitions. The instance script has no steps ([[ref:sec-annex-d-async-pkg-08-async-08]]).
- Components and snippets are expanded where they are used. The content of a component and the body of a snippet are parameters of `comp`; the theorems hold for the fragments that they consist of.
- The content of a component or of a `{@render}` tag exists when all its props or arguments have values. An expression in content that a pending expression decides on is evaluated only when that is known; the reference starts some of these earlier, and both are allowed.
- A rejection shows as a token at its position. What a boundary does with it is in [[ref:sec-annex-d-async-row08]]. Synchronous expressions do not throw.
- A change of the branch of an await block is a batch without writes, which waits for the async expressions of the new branch.

- Only the client is modelled. The values on the server are the subject of [[ref:async.ssr.await-render]]; the generated tests check them at the positions.

### Findings {#sec-annex-d-async-pkg-08-async-12-findings}

- An event attribute with an `await` does not compile to valid code ([[ref:sec-annex-f-event-attribute-await]]), and neither does an attribute of a `svelte:boundary` ([[ref:sec-annex-f-boundary-attribute-await]]).
- An expression next to a `{@const}` tag with an `await` is started only when the constant has settled, although it does not read it ([[ref:sec-annex-f-async-expression-blocked]]).

### Generated tests {#sec-annex-d-async-pkg-08-async-12-tests}

`tools/lean-packages/08-async-12.js` writes `tests/suite/90-formal-pkg-08-async-12` (37 tests), one program for each position and some for pending snippets, overlapping updates, destroyed content and rejections. The model runs each program twice, as a template and from the source text of the component (`comp`), and the script fails if the results differ. After the mount and after each input, a test compares the calls and the DOM with those of the model. The tests `server-*` compare the awaited HTML, and the calls, with what the model has when every call has settled. `event-attributes` and `boundary-attribute` are expected failures.
