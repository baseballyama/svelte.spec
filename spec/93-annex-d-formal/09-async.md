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
- **Scripts.** Top-level `await` in the instance script, script steps and async deriveds declared in scripts ([[ref:sec-async-script]], [[ref:sec-async-derived]]) are not modelled. `$state.eager`, `settled()` (only its event in the log) and the `await_waterfall` and `await_reactivity_loss` warnings are not modelled.
- **No chained `await`.** The value of an async expression is only shown: no derived and no other async expression reads it. The no-torn-reads theorem therefore covers async values computed from sources and deriveds, not values computed from other async values.
- **Effects.** `$effect` and `$effect.pre` are not modelled; [[ref:async.batch.effects]] follows from `step_wait` only in that nothing of a batch is applied before it commits. The ordering of effects in async mode ([[ref:sec-async-order]]) is not modelled.
- **Batches.** Each update is one batch with its writes; writes inside effects, `flushSync()`, `tick()` and microtask timing are not modelled. Every input is followed by a complete validation and settlement, where the reference implementation validates a pending batch only when it processes it.
- **Dependencies.** A run's dependencies are the signals its request reads in the view of its batch, and whether a batch re-evaluates an expression is decided by the dependencies of its committed value in the batch's own view; the dependency graph of the reference implementation, shared by all views, is not modelled ([[ref:sec-annex-d-async-tests]]). The model follows the reference implementation only where the tests above show it. Equality of values is decidable equality of `V`, not the equality of deriveds of [[ref:sec-derived]].
- **Abort signals** are events of the log, not `AbortSignal` objects; `getAbortSignal()` and its errors are not modelled.
- **`fork()`.** Its errors (`fork_timing`, `experimental_async_required`, `fork_discarded`), a throwing `fn`, the promise of `commit()` and committing a fork twice are not modelled. A `commit()` or `discard()` of a fork that is not pending is ignored.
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
- **`async.derived.equal`.** It is checked by `#guard` and by the test `scenario-derived-equal`, not stated by a theorem.

### Examples {#sec-annex-d-async-full-examples}

`FullExamples.lean` checks with `#guard`: a chain of an async derived and an await expression that reads it, with a boundary whose content cannot show before the root content; updates along the chain; nested boundaries showing their content outward-in, `$effect.pending()` per boundary, and no `pending` snippet for updates; an update while a boundary still shows its snippet (the root content is updated without waiting for the boundary); script steps that start one after the other and later run at once; `getAbortSignal()` with the immediate merge, and the same program without it, where the batches are committed in turn; an async derived that settles to its value; and the server output of two programs.

### The executable {#sec-annex-d-async-full-executable}

`svelte-model async-full` reads an object (or an array of objects) with `sources`, `deriveds` (expressions as in [[ref:sec-annex-d-async-executable]], plus `{"asy": k}`), `asyncs` (`{"expr": e, "sig": bool, "gate": [k, ...], "boundary": B}`), `boundaries` (`{"parent": P, "pending": bool}`, boundary `0` being the root), `template` (a tree of `{"tag": e}`, `{"await": j}`, `{"el": name, "children": [...]}` and `{"boundary": B, "children": [...]}`) and `inputs` (`{"update": [[i, v], ...]}`, `{"resolve": [j, request, v]}`, `{"pick": k}`). It writes, after mounting and after each input, the DOM as tokens, the started pending runs, `$effect.pending()` per boundary, the units that show their content, and the numbers of abort and commit events; and the output of server rendering (`server`) and the DOM after hydration once everything has settled (`hydrated`), with `1000 * (j + 1) + request` as the outcome of every operation.

### Generated tests {#sec-annex-d-async-full-tests}

`node tools/gen-lean-async-full-tests.js` writes into `tests/suite/90-formal-async-full/` (`experimental.async`) 6 scenarios (`scenario-*`, the programs of `FullExamples.lean`, which assert the DOM after every input) and 40 random programs (`gen-01-*`): two or three sources, up to two deriveds, up to two async deriveds in the script, one to three boundaries, nested, most with a `pending` snippet, one to three await expressions, some of whose functions call `getAbortSignal()`, every value in its own `<b>` element, and random updates and settlements. Each program gives a client test that checks: the DOM after mounting is the model's; after every input the DOM is coherent (every value shown, in the root content and in the boundaries that show their content, is the one computed from the source values shown, and the other boundaries show their snippet); a boundary that showed its content never shows its snippet again; and, once the implementation's promises have all settled, the DOM is the model's final DOM. Each program also gives a test (`-ssr`, modes `server` and `hydrate`) whose promises settle by themselves: the server output is the model's, the hydrated root content is kept, and after hydration the DOM is the model's. The scenarios also check the evaluations (`scenario-script-steps`, `scenario-derived-equal`; only the evaluations that the model makes are compared, in order, since the reference implementation also evaluates blocked expressions with the current value) and the aborted signals (`scenario-abort-merge`). The server tests cite only requirements that their output shows ([[ref:async.ssr.await-render]], [[ref:async.ssr.pending]], [[ref:async.hydrate.resolved]], [[ref:async.hydrate.pending]]); the order of script steps and the concurrency of server rendering are not observable in it. `scenario-update-while-boundary-pending` cites only [[ref:async.pending.nearest]]: step 1 of [[ref:sec-addpendingwork]] and step 4 of [[ref:sec-commitbatch]], as written, would make the batch wait for the runs inside the boundary, which neither the reference implementation nor the model does.

Against svelte 5.59.2, the 92 tests pass. Among 750 further random programs (seeds 2 to 5 and 7, 150 each), all server and hydration tests pass and 13 client tests fail on a torn read; they are defects of the reference implementation (reported with this model; minimal examples are listed below). With `--exact`, which also asserts the model's DOM after every input, 5 of the 40 programs of seed 1 and 23 of 156 programs of seed 8 fail, all only on that assertion (no torn read, snippet or final-state assertion fails): the reference implementation commits a batch or shows content at a different input than the model. The 5 of seed 1 were analyzed. In `gen-01-012`, `gen-01-024` and `gen-01-027` an update happens before the root content is shown: the reference implementation, as the specification, shows the root content only once the whole batch of that update has settled, including its runs inside boundaries with a `pending` snippet, whereas the model commits the update at once and shows the root content when the root unit's own runs settle (the root as a unit, below). In `gen-01-005`, when earlier batches are committed, the reference implementation evaluates again, in the view of a later batch, an expression whose dependencies changed but that does not depend on the later batch's writes, and waits for it ([[ref:async.batch.rebase]] read literally); the model, as the validation of [[ref:sec-async-batch-view]], evaluates again only the expressions that depend on a change of the batch. In `gen-01-011` the reference implementation does not evaluate again, in a later batch, an expression whose dependencies in an earlier batch's view do not include the source that the later batch writes (its shared dependency graph, [[ref:sec-annex-e-async]]). Of the 23 of seed 8, 4 are again the root as a unit; in `gen-08-141` the reference implementation evaluates an expression that reads a pending async derived with its current value, and that evaluation replaces the run of an earlier batch that requested an abort signal, so the two batches are merged at once (step 3 of [[ref:sec-commitbatch]]), where the model's blocked run replaces nothing (blocked runs, below); in `gen-08-120` the reference implementation counts the outcome of a run as a write of its batch for overlaps ([[ref:sec-annex-e-async]]). The other 17 were not analyzed one by one; 16 of them have conditional expressions, whose dependencies differ between views.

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
