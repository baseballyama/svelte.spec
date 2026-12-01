---
id: sec-annex-d-model
title: Executable model and differential testing
---

The directory `formal/model` holds an executable model of the reactivity machine of [[ref:sec-reactivity]], written in plain JavaScript with no dependency on Svelte, and a differential tester that runs randomly generated programs both in the model and in the reference runtime and compares what they observably do. The model checks the algorithms of the specification against the reference implementation; it adds no requirement.

## Running it {#sec-annex-d-model-running}

```sh
pnpm test:model                               # node formal/model/fuzz.js --runs 2000 --seed 1
node formal/model/fuzz.js --runs 500 --seed 7000 --summary
node formal/model/fuzz.js --show 580          # one program, shrunk, with both traces side by side
```

The tester runs under the `browser` export condition, so that `svelte` resolves to the client runtime; it restarts itself with `--conditions=browser` when needed. Seeds are deterministic: a seed always gives the same program. `--summary` prints one line per disagreement, `--show SEED` prints the shrunk program of a seed and both traces, `--multi-root` also generates programs with two independent effect roots ([[ref:sec-annex-d-model-roots]]). The exit code is 1 if a disagreement is not explained by one of the reference defects of [[ref:sec-annex-d-model-defects]]. The repository's CI workflow runs `pnpm test:model`.

| File | Content |
|---|---|
| `reactivity.js` | The model: one function per abstract operation |
| `program.js` | The program generator and the printer |
| `fuzz.js` | Running both sides, comparing, classifying and shrinking disagreements; the command line |

## The model {#sec-annex-d-model-model}

`reactivity.js` implements each abstract operation of [[ref:sec-reactivity]] as a function with the same name (`Get`, `Set`, `InternalSet`, `MarkReactions`, `IsDirty`, `UpdateDerived`, `ExecuteDerived`, `UpdateReaction`, `CommitDependencies`, `RemoveReaction`, `RunEffect`, `RunTeardown`, `TeardownValue`, `DestroyEffect`, `EnsureBatch`, `ScheduleEffect`, `FlushBatch`, `ProcessBatch`, `ResolveRoots`, `TraverseEffectTree`, `RunUserEffects`, `Flush`, and the others), over records whose fields have the names of the specification (`[[Value]]` is `Value`, `[[Reactions]]` is `Reactions`). Every step is a comment with the step number and text of the algorithm, followed by the code that performs it, so that the model can be read side by side with the clause it implements. The agent state of [[ref:sec-reactivity-agent-state]] is one object. The rune-level operations that the generated programs need are implemented from [[ref:sec-derived-effects]]: `ValidateEffectCreation`, `CreateUserEffect`, `CreatePreEffect`, `CreateEffectRoot` and `InitializeDerivedDeclarator`.

The model covers runes mode with experimental async mode off, and the parts of the machine that programs without a DOM can reach: sources, deriveds (connection and disconnection, owners, owned sources, inert owners), user, pre and root effects (the effect tree, teardowns, destruction), untracked reads, self-invalidation, batches, the microtask flush and `flushSync`, including `flushSync` called by an effect, the teardown view, and the update depth limit. Block, branch, render and eager effects, error boundaries, abort signals, assigned deriveds, legacy mode and async mode are out of scope; the steps that only concern them are present as comments.

Where the tester showed that an algorithm of the specification did not describe the reference, the model implements the corrected text of [[ref:sec-annex-d-model-spec-findings]], and the comment of most of these steps says so ("proposed"). These corrections have since been applied to the specification.

The model also contains an emulation of one reference defect, `compat.staleEdges`, disabled by default. It is not part of the model of the specification: the tester only enables it to classify a disagreement ([[ref:sec-annex-d-model-defects]]).

## Generated programs {#sec-annex-d-model-programs}

A program is a small abstract syntax tree (`program.js`) that is printed twice:

- as a Svelte module, compiled with `compileModule` of `svelte/compiler` (`generate: 'client'`, `dev: false`) and run against the client runtime of the pinned `svelte` package, with runes (`$state`, `$derived.by`, `$effect`, `$effect.pre`, `$effect.root`) and the functions `flushSync` and `untrack` of `svelte`;
- as JavaScript that calls the operations of the model in place of the runes (`R.get(s0)` for a read of `s0`, `R.set(s0, v)` for an assignment, and so on).

Both prints have the same statements in the same order, so ECMAScript evaluation order is the same on both sides. A program has:

- one to four sources (`let sN = $state(v)`), declared in an async function, outside any reaction;
- up to five deriveds with random pure functions of the sources and of earlier deriveds: sums modulo 5, conditionals (`c % 2 ? a : b`, so the dependency set of a run depends on the values read), and `untrack` around any sub-expression. A derived is declared either outside any effect (its owner is null) or inside the function of the effect root (its owner is the root);
- one effect root, whose function creates `user` and `pre` effects. The function of an effect is a list of statements: reads of expressions over the signals in scope, conditionals, `untrack` blocks, writes, nested effects (up to three levels), deriveds declared in the effect (`const lN = $derived.by(...)`), sources created by the effect (`let lsN = $state(v)`), and, rarely, a call of `flushSync()`. Half of the effects return a teardown function, which reads signals and sometimes writes one;
- a sequence of steps after the root is created: writes of literals to sources, `flushSync()`, `flushSync(fn)` with writes in `fn`, reads of deriveds, `await Promise.resolve()` (so that the microtask flush runs), and destruction of the root. Every program ends with `flushSync()`, destruction of the root, and `flushSync()`.

Writes made by effects and teardowns only increase a value (`if (s < v) s = v`, `if (s < 4) s = s + 1`) or write the value that is already there (`s = s`, `s = untrack(() => s)`), with the read either tracked or untracked. Within a flush, the sources therefore take finitely many values and most programs settle, but a write of the current value can still be a change when a teardown sees the value from before the batch ([[ref:reactivity.effect.teardown-previous-values]]), so some programs keep invalidating effects and end with `effect_update_depth_exceeded`, which both sides must then throw at the same point. Both sides stop a trace at 100000 events.

## The trace {#sec-annex-d-model-trace}

The trace is the list of the observable events of a run, in order:

- `eN run`: an effect function starts; `eN.i v`: the effect function read the value `v` (the `i`-th read statement of `eN`);
- `eN teardown`, `eN.td.i v`: a teardown function starts, and the values it reads;
- `dN eval`, `lN eval`: a derived function is called. The moment and the number of evaluations of a derived are observable through its side effects ([[ref:reactivity.derived.lazy]], [[ref:reactivity.derived.memo]], [[ref:reactivity.derived.evaluated-by-dependents]]), so they are part of the trace;
- `read dN v`: a step read a derived outside any reaction; `tick`, `destroy r0`, `end`: markers of the steps;
- `warn code`: a runtime warning (`console.warn`; the reference prints the documentation URL of the code in production mode);
- `error code`, `uncaught code`: an exception thrown by a step, or by a microtask flush.

Two runs agree when their traces are equal.

The reference runtime keeps global state between programs, and a program in which the reference crashes can leave that state broken ([[ref:sec-annex-d-model-defects]]), so every disagreement is run again in a new process before it counts. A disagreement is shrunk by removing steps, deriveds, statements and teardowns while it stays a disagreement of the same class, which usually leaves a program of 10 to 30 lines.

## Results {#sec-annex-d-model-results}

With the corrections of [[ref:sec-annex-d-model-spec-findings]], the 2000 programs of `pnpm test:model` (seeds 1 to 2000, about 300000 trace events) give:

| Outcome | Programs |
|---|---|
| traces equal | 1958 |
| differ by the reference defect "retained edges" | 10 |
| differ by the reference defect "self-invalidation after flushSync" | 22 |
| differ by the reference defect "lost effects after a nested flushSync" | 10 |
| unexplained | 0 |

Before the corrections, about 3 % of the programs disagreed in ways that the defects do not explain; each such disagreement was reduced to a small program and led to one of the findings below. The next 3000 seeds (2001 to 5000, about 360000 trace events) give 2944 equal traces, 14, 25 and 17 programs for the three defects, and no unexplained disagreement.

### Findings in the specification {#sec-annex-d-model-spec-findings}

Each of these was found by a disagreement, confirmed with a small program against the reference, and is implemented in the model as the corrected text. All corrections have been applied to the clauses named; the descriptions below state the text before the correction.

1. **Deriveds declared in an effect are owned by its run.** The reference makes a derived declared with `$derived` while an effect runs an owned source of that run, like a source created by `$state` ([[ref:sec-createsource]] step 3): the effect does not depend on the derived. In `$effect(() => { const l = $derived(s * 2); log(l); $effect(() => log(l)); })`, writing `s` re-runs only the inner effect. [[ref:sec-createderived]] step 3 only does this when the running reaction is a derived, and [[ref:sec-initializederiveddeclarator]] performs CreateDerived alone. The model implements an added step of InitializeDerivedDeclarator.
2. **`derived_inert` in production mode.** [[ref:sec-executederived]] step 2.a emits the warning in development mode only; the reference also emits it in production mode, as [[ref:derived.inert]] says.
3. **Teardowns outside a flush.** A teardown that runs outside a flush (for example when an effect root is destroyed) and reads a derived that is not up to date evaluates the derived without storing the result, like a teardown during a flush; the next read evaluates it again. [[ref:sec-teardownvalue]] step 1 sends such a read to Get, which stores the result.
4. **Cached deriveds of the teardown view.** The reference clears the deriveds cached by the teardown view each time it starts processing a batch; [[ref:sec-processbatch]] does not, so a teardown run by a later batch of the same flush saw a derived cached by an earlier one.
5. **The value from before a batch, written by a teardown.** [[ref:sec-recordpreviousvalue]] returns before recording the value from before the batch when the write is made by a teardown. The reference records it. With `$effect(() => { const v = s0; if (s1 < v) s1 = v; return () => { s1 = untrack(() => s1); }; })`, `s0` and `s1` initially 3, and `s1 = 1; flushSync()`, the reference runs the effect three times; the algorithm as written never settles and throws `effect_update_depth_exceeded`.
6. **Versions of deriveds evaluated in the teardown view.** [[ref:sec-teardownvalue]] step 3 decides from "a different value" whether a derived must be evaluated in the view, but does not say which version the value evaluated in the view has, which decides whether the deriveds that read it are evaluated too. The reference gives it the greatest version, in the view, of what the evaluation read, and keeps the derived's own version for an equal value only when that version is the smaller one.
7. **`flushSync()` called during a traversal.** [[ref:sec-processbatch]] step 6 reads TraversalUpdates, which a `flushSync()` called by a `pre` effect during step 5 has set to null (step 4 of [[ref:sec-flushbatch]]). The reference keeps the list in a local variable of the processing of the batch.
8. **Rune-level effect creation.** Read with [[ref:sec-createeffect]], the algorithms of [[ref:sec-effects]] run effects twice: [[ref:sec-createpreeffect]] step 3 runs the effect that CreateEffect already ran, [[ref:sec-createeffectroot]] steps 2 to 5 call the function that CreateEffect already called, and [[ref:sec-createusereffect]] step 5 schedules the effect that step 4 of CreateEffect already scheduled. The model performs each once, and performs step 6 of CreateEffectRoot (EnsureBatch) before the root is created, as the reference does.

9. **Commit deferral after a nested `flushSync()`.** Step 3 of [[ref:sec-scheduleeffect]] tests ProcessingBatch, which a `flushSync()` called by a user effect has set to null (step 4 of [[ref:sec-flushbatch]]). So after such a call, a write in the rest of the same commit invalidated the effects that the committing batch had collected, and they ran in that commit, against [[ref:reactivity.effect.invalidated-during-user-effects]]. The reference restores the batch when `flushSync()` returns (`previous_view_batch` in `batch.js`, commit dd3f1c2ad, sveltejs/svelte#19030), and its test `flush-sync-nested-view` asserts the result. The corrected text and the model keep a separate ViewBatch for this step: ProcessBatch sets it to the batch, FlushBatch step 4 sets it to null, and Flush restores the value it had before the call, or null if that was CurrentBatch. The test `07-reactivity/flushsync-nested-commit-deferral` covers it. Before the correction, seeds 643, 1410 and 1570 were wrongly counted as the defect "lost effects after a nested flushSync".

### Independent effect roots {#sec-annex-d-model-roots}

With `--multi-root`, a quarter of the programs have two effect roots. A few of them (2 of 500 with seeds 1 to 500, besides the reference defects) differ in the relative order of the effects of the two trees: ResolveRoots ([[ref:sec-resolveroots]]) returns the roots in the order in which writes reached their effects, which follows the order of the [[Reactions]] of the written sources. The reference removes a reaction from that list by moving the last element into its place (`remove_reaction` in `runtime.js`), and re-adds edges in an order of its own when a reaction runs again, so [[Reactions]] is not in the order that [[ref:sec-removereaction]] and [[ref:sec-commitdependencies]] give it. Making RemoveReaction swap with the last element fixes some of these programs and breaks others, so the order cannot be fixed by RemoveReaction alone. Programs with one root do not observe this order: all their scheduled effects resolve to the same root, which is traversed in tree order.

### Defects of the reference implementation {#sec-annex-d-model-defects}

The remaining disagreements are classified automatically into three classes of defects of the reference implementation (`svelte@5.59.2`); a fourth defect was found in the last class. Each one violates a property that Svelte documents or tests ([[ref:sec-annex-d-lean-violated]]). All four reproduce unchanged on svelte main at b3d8f3e68. The commits after it up to bb1b2017a change neither `batch.js` nor `runtime.js`. Each cause was checked by patching a copy of main: with the patch named below, the programs of the class agree with the model, with the exceptions stated.

**Retained edges.** While a flush has another batch pending (writes made by user effects during the flush), a derived that runs keeps the edges of its previous run (`keep_global_run` and `update_record` in `runtime.js`): a signal that its latest run no longer read still reaches it and marks it `dirty`, so it is re-evaluated without comparing versions. This contradicts [[ref:reactivity.derived.memo]] and [[ref:reactivity.get.dynamic]]. When the derived creates an object, or reads state with `untrack`, effects run again although nothing they depend on changed:

```js
let useA = $state(true), a = $state(1), b = $state(1), n = $state(0);
const d = $derived(useA ? { v: a } : { v: b });
$effect.root(() => {
	$effect(() => { useA; untrack(() => n++); });
	$effect(() => { log('E ' + d.v); });
});
flushSync(); // E 1
useA = false;
flushSync(); // E 1 (d's last run read useA and b)
a = 2;
flushSync(); // reference: E 1 again; specification and svelte 5.58.0: nothing runs
```

> NOTE: This is a regression of 5.58.1: 5.58.0 behaves as specified, and sveltejs/svelte#19030 (commit dd3f1c2ad) introduced the records. sveltejs/svelte#19460 reported that the edges accumulate without bound; sveltejs/svelte#19461 (commit bdae50e5b, after 5.59.2) fixes that, and states that the latest retained run keeps its edges until the next global run. That retention is deliberate, so it is not itself the defect. The design documents that sveltejs/svelte#19030 added say what an extra edge may cause: writes "notify dependent reactions that they may need attention", and a run is "current in a view when all its recorded dependency versions match" (`documentation/internals/reactivity-overview.md`). What remains, and what neither the PR nor the comments of `update_record` ("so that changes to any of them reach the reaction") accept, is that a write through such an edge re-evaluates the derived. No issue about it was found. The ten programs of this class all still disagree on main, and all agree when `keep_global_run` is not called outside async mode, where `batch_values` is always null.

A related consequence is that a dirty derived of which a batch keeps a previous run is checked against that run, which evaluates its derived dependencies first ([[ref:reactivity.derived.check-order]] only applies to `maybe-dirty` reactions). The tester classifies a disagreement as this defect when the model agrees with the reference once `compat.staleEdges` is enabled, which approximates `keep_global_run`, `update_record` and the use of kept runs by `update_derived`.

**Self-invalidation after flushSync.** An effect that writes a source that it read for the first time in the same run, and then calls `flushSync()`, crashes with a `TypeError` thrown by `schedule_possible_effect_self_invalidation` (`runtime.js`), which casts the current batch to non-null although the nested flush has set it to null. [[ref:batch.flushsync.nested]] allows `flushSync()` in an effect, and [[ref:reactivity.set.self-invalidation]] requires the effect to run again:

```js
let s = $state(1);
$effect.root(() => {
	$effect.pre(() => { if (s < 2) s = 2; flushSync(); }); // TypeError in the reference
});
```

> NOTE: sveltejs/svelte#18850 reports this crash with the same cause, and sveltejs/svelte#18956 reaches it by another route; both are open. It was introduced by sveltejs/svelte#17805 (commit 6fb7b4d26, "chore: refactor scheduling"); svelte 5.53.0 runs the effect again. sveltejs/svelte#18863 (open) schedules in `Batch.ensure()` instead. With that patch, 14 of the first 20 programs of the class agree; with the patch of the next defect too, 18 of 20. In the other two (seeds 1015 and 1858) an effect is re-entered by its own flush, see below.

**Lost effects after a nested flushSync.** Outside async mode, when `flushSync()` is called by a user effect, the batch that is committing is still linked. A batch that the nested flush processes and that wrote one of its sources is merged into it (`#find_earlier_batch` and `#merge` in `batch.js`). If `pre` effects wrote sources while that batch was traversed, their dependents have been scheduled in a third batch, which is the current batch; returning the earlier batch replaces it, and its effects are dropped. They stay `dirty`, so later writes do not schedule them either:

```js
let count = $state(0);
$effect.root(() => {
	$effect.pre(() => { log('pre ' + count); if (count < 3) count++; });
	$effect(() => { flushSync(); });
});
count = 0;
flushSync();
// reference: count is 2, the pre effect last saw 1, and count = 10 does not run it again;
// specification, svelte 5.53.0 and the reference in async mode: the pre effect runs until count is 3
```

> NOTE: This is a regression of 5.55.6 (sveltejs/svelte#18205, commit 5122936ed, which merges batches to order async work): svelte 5.55.5 behaves as specified, 5.56.0 does not. The branch just before, for a batch with pending async work, does handle the third batch (it returns the current batch if there are updates), and the branch for earlier batches does not. A comment of the same function says of a related problem that "In sync mode flushSync can cause #commit to wrongfully think that there needs to be a rebase" and asks to fix the underlying cause (sveltejs/svelte#18040, commit d86cb5cc3). No issue about this program was found; sveltejs/svelte#18761, closed as completed by sveltejs/svelte#19030, reports another case in which the exit through the same merge leaves dirty effects that no batch owns, and the design documents state that processing one view "must not consume another batch's pending invalidations". The open sveltejs/svelte#19457 stops merging outside async mode, for bundle size, and says that no observable difference was found; that change fixes this program, and nine of the thirteen programs that were in the class (the other four are seeds 643, 1410 and 1570, see finding 9, and 778, undecided).

The tester classifies a disagreement as this defect when the program calls `flushSync()` in an effect and no other explanation applies; this classification is by construction, not by emulation, so the class also contains the next defect and the programs left undecided below. Of the 27 programs counted in the class with seeds 1 to 5000, 18 agree when the reference does not merge batches outside async mode.

**Lost dependencies of an effect re-entered by its own flush.** When an effect calls `flushSync()` and a write of that flush invalidates the effect, it is run again before its first run ends. `update_reaction` in `runtime.js` sets `REACTION_IS_UPDATING` with `|=` and clears it with `^=`, so the inner run clears the flag of the outer run, whose later reads are then not recorded as reads of the run; and the refresh of read versions is skipped when the previous reaction is the same reaction, so a signal that the inner run read is taken to be recorded already by the outer run. The dependencies that remain are those that the outer run read before `flushSync()`, against [[ref:reactivity.get.tracks]]:

```js
let s = $state(0), t = $state(0);
$effect.root(() => {
	$effect(() => {
		if (t === 1) { t = 2; flushSync(); }
		log('read ' + s);
	});
});
flushSync(); // read 0
t = 1;
flushSync(); // read 0, more than once
s = 5;
flushSync(); // reference: nothing; specification: read 5
```

> NOTE: This program loses the dependency in svelte 5.53.0, 5.55.5, 5.58.0, 5.59.2 and on main at b3d8f3e68, in async mode too, so it is not a recent regression: the `^=` dates from sveltejs/svelte#15844 (commit 0672e4822) and the condition on the previous reaction from sveltejs/svelte#15777 (commit ea4843c5a). A variant in which a `pre` effect, not the effect itself, writes `t` re-enters the effect only since 5.58.1. No issue was found for this case; the open sveltejs/svelte#19484 and sveltejs/svelte#19486 report effects re-entered by a nested `flushSync`, and sveltejs/svelte#19509 dependencies lost through the same condition. Seeds 3180, 3548, 4446 and 4523, and the rest of the crashing seed 1858, agree when the flag is restored to its previous value and the refresh is not skipped. No theorem of [[ref:sec-annex-d-lean]] covers it; E' is the property it breaks.

**Not decided.** In seed 778, and in seed 1015 after its crash has been patched away, an effect is also re-entered by its own flush and the two sides disagree on whether it runs once more. In seeds 4041, 4079, 4343 and 4666 the reference exceeds the stack size with nested flushes, which the model's round limit does not count. None of these has been reduced to a cause.
