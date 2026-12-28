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

The reference runs in child processes under the `browser` export condition, so that `svelte` resolves to the client runtime. Both sides run with a larger stack than the default, so that programs whose effects flush themselves reach the update depth limit instead of exceeding the stack. Seeds are deterministic: a seed always gives the same program. `--summary` prints one line per disagreement, `--show SEED` prints the program of a seed, shrunk unless its disagreement is unexplained, and both traces, `--controls` runs the controls of [[ref:sec-annex-d-model-attribution]], and `--multi-root` also generates programs with two independent effect roots ([[ref:sec-annex-d-model-roots]]).

The exit code is 1 if

- a disagreement has no attribution, or one of its smallest attributions is not to confirmed defects of the reference only ([[ref:sec-annex-f-confirmed]]), and `baseline.json` does not list its seed with the attribution found and a reason;
- a seed that `baseline.json` lists agrees, or is attributed in another way;
- a disagreeing program gives another trace in a process of its own;
- the model leaves effects out of date in a program that `baseline.json` does not list for that, or does not in one that it lists ([[ref:sec-annex-d-model-invariant]]); or
- the programs that run differently after the others in one process are not those that `baseline.json` lists (none for other ranges than the one of CI), or some of them do so for another reason than the one of [[ref:sec-annex-d-model-history]].

The repository's CI workflow runs `pnpm test:model`. `baseline.json` only covers its seeds; other ranges exit with 1 if they contain anything that would have to be listed, which every range of 3000 or 5000 programs below does.

| File | Content |
|---|---|
| `reactivity.js` | The model: one function per abstract operation |
| `program.js` | The program generator and the printer |
| `fuzz.js` | Running both sides, comparing, attributing and shrinking disagreements; the command line |
| `reference-process.js` | Runs compiled programs in the reference, each in an instance of the runtime of its own |
| `trace.js` | Recording a trace |
| `interventions.js` | The hypotheses that disagreements are attributed to |
| `invariant.js` | A check of the model by itself ([[ref:sec-annex-d-model-invariant]]) |
| `oracle.js`, `oracle-run.js`, `oracle-process.js`, `oracle-fuzz.js` | The invariant check: the requirements of [[ref:sec-reactivity-invariants]] checked on the model and on the reference, each side by itself ([[ref:sec-annex-d-model-invariant]]) |
| `baseline.json` | The disagreements of the CI seeds that are not attributed to confirmed defects only, and the programs that fail the check of the model or depend on earlier programs, with reasons |

## The model {#sec-annex-d-model-model}

`reactivity.js` implements each abstract operation of [[ref:sec-reactivity]] as a function with the same name (`Get`, `Set`, `InternalSet`, `MarkReactions`, `IsDirty`, `UpdateDerived`, `ExecuteDerived`, `UpdateReaction`, `CommitDependencies`, `WeakenPreviousMarks`, `RemoveReaction`, `RunEffect`, `RunTeardown`, `TeardownValue`, `DestroyEffect`, `EnsureBatch`, `ScheduleEffect`, `FlushBatch`, `ProcessBatch`, `ResolveRoots`, `TraverseEffectTree`, `RunUserEffects`, `Flush`, and the others), over records whose fields have the names of the specification (`[[Value]]` is `Value`, `[[Reactions]]` is `Reactions`). Every step is a comment with the step number and text of the algorithm, followed by the code that performs it, so that the model can be read side by side with the clause it implements. The agent state of [[ref:sec-reactivity-agent-state]] is one object. The rune-level operations that the generated programs need are implemented from [[ref:sec-derived-effects]]: `ValidateEffectCreation`, `CreateUserEffect`, `CreatePreEffect`, `CreateEffectRoot` and `InitializeDerivedDeclarator`.

The model covers runes mode with experimental async mode off, and the parts of the machine that programs without a DOM can reach: sources, deriveds (connection and disconnection, owners, owned sources, inert owners), user, pre and root effects (the effect tree, teardowns, destruction), untracked reads, self-invalidation, batches, the microtask flush and `flushSync`, including `flushSync` called by an effect, the teardown view, and the update depth limit. Block, branch, render and eager effects, error boundaries, abort signals, assigned deriveds, legacy mode and async mode are out of scope; the steps that only concern them are present as comments.

Where the tester showed that an algorithm of the specification did not describe the reference, the model implements the corrected text of [[ref:sec-annex-d-model-spec-findings]], and the comment of most of these steps says so ("proposed"). These corrections have since been applied to the specification.

The model also contains variants of steps (`variants`), disabled by default: the former text of step 1.a of [[ref:sec-markreactions]], without the operation [[ref:sec-weakenpreviousmarks]] (`mark-running-effect`), the former text of the seven steps that the invariant check showed to lose updates or to run effects too often or forever, which the reference still has (`innermost-run-disconnect`, `drop-nested-batch`, `versions-at-commit`, `clean-before-teardown`, `drop-teardown-of-destroyed-run`, `no-schedule-on-attach`, `reset-rounds-in-nested-flush`), RunTeardown without its step 3, which the Lean model showed to call a teardown twice (`keep-teardown-after-call`), and the former step 2.d of [[ref:sec-traverseeffecttree]], which the Lean model showed to run an effect twice in one round (`collect-twice`). They are not part of the model of the specification: the tester only enables them to find the cause of a disagreement ([[ref:sec-annex-d-model-attribution]]).

## Generated programs {#sec-annex-d-model-programs}

A program is a small abstract syntax tree (`program.js`) that is printed twice:

- as a Svelte module, compiled with `compileModule` of `svelte/compiler` (`generate: 'client'`, `dev: false`) and run against the client runtime of the pinned `svelte` package, with runes (`$state`, `$derived.by`, `$effect`, `$effect.pre`, `$effect.root`) and the functions `flushSync` and `untrack` of `svelte`;
- as JavaScript that calls the operations of the model in place of the runes (`R.get(s0)` for a read of `s0`, `R.set(s0, v)` for an assignment, and so on).

Both prints have the same statements in the same order, so ECMAScript evaluation order is the same on both sides. A program has:

- one to four sources (`let sN = $state(v)`), declared in an async function, outside any reaction;
- up to five deriveds with random pure functions of the sources and of earlier deriveds: sums modulo 5, conditionals (`c % 2 ? a : b`, so the dependency set of a run depends on the values read), and `untrack` around any sub-expression. A derived is declared either outside any effect (its owner is null) or inside the function of the effect root (its owner is the root);
- one effect root, whose function creates `user` and `pre` effects. The function of an effect is a list of statements: reads of expressions over the signals in scope, conditionals, `untrack` blocks, writes, nested effects (up to three levels), deriveds declared in the effect (`const lN = $derived.by(...)`), sources created by the effect (`let lsN = $state(v)`), and, rarely, a call of `flushSync()`. Half of the effects return a teardown function, which reads signals and sometimes writes one;
- a sequence of steps after the root is created: writes of literals to sources, `flushSync()`, `flushSync(fn)` with writes in `fn`, reads of deriveds, `await Promise.resolve()` (so that the microtask flush runs), and destruction of the root. Every program ends with `flushSync()`, destruction of the root, and `flushSync()`.

Writes made by effects and teardowns only increase a value (`if (s < v) s = v`, `if (s < 4) s = s + 1`) or write the value that is already there (`s = s`, `s = untrack(() => s)`), with the read either tracked or untracked. Within a flush, the sources therefore take finitely many values and most programs settle, but a write of the current value can still be a change when a teardown sees the value from before the batch ([[ref:reactivity.effect.teardown-previous-values]]), so some programs keep invalidating effects and end with `effect_update_depth_exceeded`, which both sides must then throw at the same point. A trace is cut off after 100000 events; a program that is equal up to there is counted separately, because what it does after that is not compared.

## The trace {#sec-annex-d-model-trace}

The trace is the list of the observable events of a run, in order:

- `eN run`: an effect function starts; `eN.i v`: the effect function read the value `v` (the `i`-th read statement of `eN`);
- `eN teardown`, `eN.td.i v`: a teardown function starts, and the values it reads;
- `dN eval`, `lN eval`: a derived function is called. The moment and the number of evaluations of a derived are observable through its side effects ([[ref:reactivity.derived.lazy]], [[ref:reactivity.derived.memo]], [[ref:reactivity.derived.evaluated-by-dependents]]), so they are part of the trace;
- `read dN v`: a step read a derived outside any reaction; `tick`, `destroy r0`, `end`: markers of the steps;
- `warn code`: a runtime warning (`console.warn`; the reference prints the documentation URL of the code in production mode);
- `error code`, `uncaught code`: an exception thrown by a step, or by a microtask flush.

Two runs agree when their traces are equal, including the evaluations of deriveds.

The reference runtime keeps its state in module-level variables, so each program runs in an instance of its own of all modules of the runtime. Each disagreement is confirmed in a process of its own. A disagreement is shrunk by removing steps, deriveds, statements and teardowns while it stays a disagreement that the same hypotheses explain, which usually leaves a program of 10 to 30 lines.

## Attribution {#sec-annex-d-model-attribution}

A disagreement is attributed by intervention, not by its symptom. `interventions.js` lists hypotheses. Each is meant to change one mechanism: a patch of the source text of the reference (a condition that removes the mechanism outside async mode), a variant of one step of the model, or both. The tester runs the program with every set of hypotheses, smallest sets first, up to six, and attributes the disagreement to a set if the whole traces are then equal; if several sets of the same size have this effect, it reports all of them. The comparison stays the same as without hypotheses, and the model is the unchanged model of the specification unless a hypothesis names a variant. A disagreement that no set removes is `unexplained`.

| Hypothesis | What is changed | Status |
|---|---|---|
| `retained-edges` | reference: a write through an edge to a signal that the latest run of a derived did not read asks for a check; the edges are still retained | confirmed, [[ref:sec-annex-f-model-retained]] |
| `retained-self-invalidation` | reference: a write through such an edge is not followed by self-invalidation | open |
| `self-invalidation` | reference: the self-invalidation uses a new batch if there is no current one | confirmed, [[ref:sec-annex-f-model-self]] |
| `lost-effects` | reference: a third batch that a merge would drop is processed after the earlier batch; the merge still happens | confirmed, [[ref:sec-annex-f-model-lost-effects]] |
| `reentered` | reference: a re-entered reaction keeps its updating flag and its recorded reads | confirmed, [[ref:sec-annex-f-model-lost-deps]] |
| `kept-run` | reference: a dirty derived is not checked against a previous run that a batch keeps | open |
| `dropped-batch` | reference: a batch created during the traversal, after a nested flush, is processed (as step 6 of [[ref:sec-processbatch]] now says) | confirmed, [[ref:sec-annex-f-inv-dropped-batch]] |
| `disconnected` | reference: a derived that an enclosing run has read is not disconnected (as step 2 of [[ref:sec-removereaction]] now says) | confirmed, [[ref:sec-annex-f-inv-disconnected]] |
| `versions-at-commit` | model: the former step 3 of [[ref:sec-commitdependencies]] (versions at the end of the run), as in the reference | confirmed, [[ref:sec-annex-f-inv-read-version]] |
| `clean-before-teardown` | model: the former order of [[ref:sec-runeffect]] (clean before the teardown), as in the reference | confirmed, [[ref:sec-annex-f-inv-teardown-write]] |
| `teardown-of-destroyed-run` | model: the former step 8 of [[ref:sec-runeffect]] (the teardown of a destroyed run is stored), as in the reference | confirmed, [[ref:sec-annex-f-inv-destroyed-run-teardown]] |
| `teardown-repeated` | model: [[ref:sec-runteardown]] without step 3 (a called teardown stays the teardown of its effect), as in the reference | confirmed, [[ref:sec-annex-f-teardown-repeated]] |
| `collect-twice` | model: the former step 2.d of [[ref:sec-traverseeffecttree]] (an effect that the traversal creates is collected twice), as in the reference | confirmed, [[ref:sec-annex-f-effect-collected-twice]] |
| `schedule-on-attach` | model: [[ref:sec-createeffect]] without step 6.b, as in the reference | confirmed, [[ref:sec-annex-f-inv-detached]] |
| `nested-rounds` | model: the former step 4 of [[ref:sec-flushbatch]] (every flush resets the round counter), as in the reference | confirmed, [[ref:sec-annex-f-inv-nested-rounds]] |
| `mark-running-effect` | model: the former step 1.a of [[ref:sec-markreactions]] (only legacy mode passes over the running effect), as in the reference | confirmed, [[ref:sec-annex-f-self-invalidation-dropped]] |
| `reentered-deps` | reference: the outer run of a re-entered reaction does not take its reads for a prefix of the inner run's dependencies | open |
| `unlinked` | reference: an effect that is still to run is not removed from the tree | open |
| `merge` | reference: no batches are merged outside async mode | open, wide |
| `retention` | reference: no previous runs are retained outside async mode | open, wide |

The hypotheses marked "model" change the model, not the reference: no reviewed patch of the reference exists for them, so the hypothesis restores the step that the specification had in common with the reference before the invariant check ([[ref:sec-annex-d-model-invariant]]); a disagreement that this removes is caused by that step. "Open" means that the cause is known, but not whether the reference, the specification or neither is wrong ([[ref:sec-annex-d-model-open]]); such a disagreement is only accepted if `baseline.json` lists it. The two wide hypotheses remove a whole mechanism, so they only name it; they are tried when no set of the others works.

`--controls` applies each hypothesis to every agreeing program. With seeds 1 to 2000, none of the thirteen hypotheses that existed before the invariant check makes any of the 1958 programs that then agreed disagree; the control was not run again with the model hypotheses that were added since. This control has little power: the two wide hypotheses, which remove whole mechanisms, pass it too, and most hypotheses change few traces or none of agreeing programs. So it does not show that a hypothesis is narrow. An attribution shows that the traces are equal without the mechanism. It does not show that the mechanism is wrong, nor that a smaller change would not have the same effect.

> NOTE: `lost-effects` is an example. Its patch formerly skipped the merge whenever there was a third batch, which removed the reordering of `merge` as well; 154, 580, 827 and 1313 were attributed to that confirmed defect, alone, and 212, 756, 778, 1518 and 1858 in part. With the third batch processed and the merge kept, none of these is attributed to `lost-effects`; they are `merge`, which is open. An acceptance of seeds of which only one of several smallest attributions was to confirmed defects was corrected as well. The narrowed patch is not a reviewed fix of the reference.

## Results {#sec-annex-d-model-results}

The hypotheses were found with seeds 1 to 2000, except `reentered-deps` and `unlinked` (from seeds 100001 to 105000), `retention` (seed 2441), `retained-self-invalidation` (split off `retained-edges` for seed 739695), `mark-running-effect` (from a test of [[ref:sec-annex-f-self-invalidation-dropped]]), the five model hypotheses of the invariant check (from seeds 1 to 5000 and 100001 to 105000, with and without `--multi-root`), and `teardown-repeated` (from the Lean model, [[ref:sec-annex-f-teardown-repeated]]). Step 1.a of [[ref:sec-markreactions]] and step 4 of [[ref:sec-isdirty]] were corrected last ([[ref:sec-annex-f-self-invalidation-dropped]], [[ref:reactivity.derived.maybe-dirty-check]]); only seeds 1 to 2000 were run after that, and again after step 2.d of [[ref:sec-traverseeffecttree]] was corrected and the flush got its hard limit ([[ref:batch.depth-exceeded-boundary]]): with the present model 1805 programs give equal traces, 185 are attributed to confirmed defects only, 10 not to confirmed defects only, and none is unexplained. The other tables are from before these two corrections; the first of them was run after the corrections of [[ref:sec-reactivity-invariants]], the second before them, when the model had the former steps:

| Seeds (after the corrections) | equal traces | equal until cut off | attributed to confirmed defects only | attributed, not to confirmed defects only | unexplained |
|---|---|---|---|---|---|
| 1 to 2000 | 1918 | 0 | 71 | 11 | 0 |
| 2001 to 5000 | 2882 | 0 | 105 | 13 | 0 |
| 100001 to 105000 | 4791 | 0 | 189 | 20 | 0 |
| 910001 to 915000 | 4774 | 0 | 206 | 20 | 0 |

The range 910001 to 915000 was run once after the corrections, which were found with other seeds. After step 3 of [[ref:sec-runteardown]] was added, only seeds 1 to 2000 were run again; the other rows of this part are from before it. In the four ranges, `invariant.js` reports 3, 0, 4 and 5 programs that leave effects out of date; the programs of the other ranges were not analyzed one by one.

| Seeds (before the corrections) | equal traces | equal until cut off | attributed to confirmed defects only | attributed, not to confirmed defects only | unexplained |
|---|---|---|---|---|---|
| 1 to 2000 | 1957 | 1 | 26 | 16 | 0 |
| 2001 to 5000 | 2944 | 0 | 38 | 18 | 0 |
| 100001 to 105000 | 4896 | 2 | 73 | 29 | 0 |
| 200001 to 205000 | 4872 | 1 | 88 | 39 | 0 |
| 300001 to 305000 | 4870 | 0 | 90 | 40 | 0 |
| 737001 to 742000 | 4874 | 0 | 97 | 28 | 1 (739995) |
| 5500001 to 5505000 | 4870 | 0 | 103 | 27 | 0 |
| 910001 to 915000 | 4884 | 0 | 88 | 28 | 0 |

Only the last row is held-out data: it was run once, after the model and the hypotheses were final. Afterwards the search for attributions that include a wide hypothesis was extended from three hypotheses to four, which can only affect unexplained programs; it attributed 200889 (two sets of four, open). It was extended to five when the confirmed defect `teardown-repeated` was added, which seed 1518 needs besides four others, and to six when `mark-running-effect` was added, which seed 1518 needs as well: its two smallest sets are the former ones with this hypothesis added. "0 unexplained" in a row therefore says little about other seeds: every other range was used to find hypotheses, or errors of the tester or the model, at some point.

- Seeds 100001 to 105000 and 200001 to 205000 had 4 and 1 unexplained programs when they were first run: 101154 exceeded the stack and is `merge` with a larger one, 104803 differed only after the trace limit, 103112 and 104451 led to `unlinked` and `reentered-deps`, and 200889 needed four hypotheses.
- Seeds 737001 to 742000 had two when they were first run, by a reviewer of the tester. 738934 was an error of the model (finding 10 of [[ref:sec-annex-d-model-spec-findings]]).
- **739995 is unexplained.** No set of up to four hypotheses, nor of five when the reviewer tried that with the former `lost-effects`, makes the traces equal. With the self-invalidation crash patched away, the reference runs a `pre` effect nested in an effect before its parent, where the model runs the parent first. The program has a `pre` effect that calls `flushSync()` and whose teardown writes a source, and an effect that writes the same source with a nested `pre` effect that reads it and calls `flushSync()`. The cause was not found, and it is not known which side is wrong.

With the present model, the disagreements of seeds 1 to 2000 that are attributed to confirmed defects only are `mark-running-effect` (103), `clean-before-teardown+mark-running-effect` (17), `self-invalidation` (11), `versions-at-commit` (8), `dropped-batch` (8), `retained-edges` (6), `versions-at-commit+mark-running-effect` (3), `retained-edges+mark-running-effect` (3), `self-invalidation+teardown-repeated+mark-running-effect` (1221, 1943), and eleven other sets with one program each. No program is attributed to `clean-before-teardown` alone any more: a write of the teardown that RunEffect calls is made while the effect is ActiveEffect, so with the corrected step 1.a it does not mark the effect, whatever its status. The other eleven are in `baseline.json`; they are the same programs as before the correction, eight of them with `mark-running-effect` added to their set, and 778, which no longer needs the former hypothesis `first-run-threw`. The 103 programs that agreed before this correction and disagree now are the 103 attributed to `mark-running-effect` alone; 1909, formerly attributed to `versions-at-commit`, agrees now.

After the corrections of [[ref:sec-reactivity-invariants]], and before the correction of MarkReactions, the disagreements of seeds 1 to 2000 that were attributed to confirmed defects only were `clean-before-teardown` (17), `self-invalidation` (12), `versions-at-commit` (12), `retained-edges` (9), `dropped-batch` (8), `schedule-on-attach` (351, 548), `teardown-repeated` (1032, 1536), `self-invalidation+teardown-repeated` (1221, 1943), `self-invalidation+versions-at-commit` (1601), `self-invalidation+versions-at-commit+teardown-repeated` (1814), `nested-rounds` (188), `teardown-of-destroyed-run` (1804), `clean-before-teardown+teardown-of-destroyed-run` (1754), `retained-edges+dropped-batch` (1713) and `retained-edges+self-invalidation+reentered+versions-at-commit` (1015). The other eleven were: `merge` (154, 580, 1313), `self-invalidation+merge` (212, 756), `self-invalidation+clean-before-teardown+merge` (773), `teardown-of-destroyed-run+first-run-threw+merge` (778), `clean-before-teardown+teardown-of-destroyed-run+merge` (827), `teardown-of-destroyed-run+teardown-repeated+merge` (1197), `self-invalidation+reentered+merge` (1858), and 1518, which has two smallest sets, `self-invalidation+versions-at-commit+teardown-repeated+merge` with `kept-run` or `retention`. The 38 programs that agreed before the corrections (one of them, 188, until it was cut off) and disagree now are programs in which the reference has one of the defects of the invariant check; the four `dropped-batch` programs of `baseline.json` (391, 609, 659, 1611) and 1713 are now attributed to confirmed defects only. No seed of this range is attributed to `lost-effects` or `disconnected`; seeds of other ranges are attributed to `lost-effects`.

Before the corrections, the disagreements of seeds 1 to 2000 that were attributed to confirmed defects only were `self-invalidation` (16), `retained-edges` (9) and `retained-edges+self-invalidation+reentered` (1015); the other sixteen were `merge` (154, 580, 827, 1197, 1313), `self-invalidation+merge` (212, 756, 773), `dropped-batch` (391, 609, 659, 1611), `first-run-threw+merge` (778), `self-invalidation+reentered+merge` (1858), `retained-edges+disconnected` (1713), and 1518.

> NOTE: Earlier versions of this clause reported 10 programs as retained edges, 22 as the self-invalidation crash and 10 as lost effects, none unexplained. The last class contained every disagreement of a program with a `flushSync()` call in an effect, so "unexplained" could only contain programs without one. Of its ten programs, none is attributed to the loss of effects now; four of them (154, 580, 827, 1313) are `merge`. The crash class was decided by the exception; in six of its 22 programs the crash is not the only cause. 1713 was a wrong attribution. In addition, 24 programs that disagreed in the process of the tester but not in a new one were counted as agreeing ([[ref:sec-annex-d-model-history]]). For seeds 2001 to 5000 the figures were 14, 25 and 17, none unexplained. In that range seeds 4041, 4079, 4343 and 4666 were reported as exceeding the stack because the round limit of the model does not count nested flushes; it does count them, and with a larger stack both sides throw `effect_update_depth_exceeded`, the reference after about half as many events, because it processes merged batches again (`merge`).

Before the corrections of [[ref:sec-annex-d-model-spec-findings]], about 3 % of the programs disagreed in other ways; each such disagreement was reduced to a small program and led to one of the findings below.

### Dependence on earlier programs {#sec-annex-d-model-history}

The tester also runs all programs one after the other against one instance of the runtime. With seeds 1 to 2000, 26 of them then give another trace than by themselves, of which 17 agree with the model by themselves (24 before the corrections of [[ref:sec-annex-d-model-invariant]], 21 before that of step 1.a of [[ref:sec-markreactions]]). This is neither the tester nor an accident of a crash: a batch that the runtime can no longer process stays in its list of linked batches. 23 of the programs leave such batches behind. Batches are left when an exception leaves a flush (a user effect that throws is enough), and they can be left when a merge or the traversal drops a batch (`merge`, `dropped-batch`). From then on the list never has a single batch, and the runtime takes every run of a derived for a run that another batch may still see: it retains the previous run and its edges for good. So the retained edges of [[ref:sec-annex-f-model-retained]], which otherwise need another pending batch, become permanent for the whole application:

```js
let bad = $state(0);
$effect.root(() => { $effect(() => { if (bad) throw new Error('boom'); }); });
flushSync();
bad = 1;
try { flushSync(); } catch {}

let useA = $state(true), a = $state(1), b = $state(1);
const d = $derived(useA ? { v: a } : { v: b });
$effect.root(() => { $effect(() => { log('E ' + d.v); }); });
flushSync(); // E 1
useA = false;
flushSync(); // E 1
a = 2;
flushSync(); // reference since 5.58.1: E 1 again, also for each later write of a; 5.58.0 and before: nothing
```

The first three statements are the only history; without them the program agrees with the specification. If batches that are still linked when a batch is created outside any flush are unlinked (`unlink-leaked` in `interventions.js`), no program runs differently after the others, in any of the ranges of [[ref:sec-annex-d-model-results]] (26, 37, 63, 70, 67, 73, 74 and 50 programs without it). The tester also lists other state of the runtime that programs leave set (`untracked_writes` in 74 programs of seeds 1 to 2000, `eager_block_effects` in 2); the comparison does not show an effect of it. The program above gives the same on main at b3d8f3e68. No issue about it was found.

### Agreement on a lost effect {#sec-annex-d-model-invariant}

Equal traces show that the model describes the reference, not that the algorithm is right: the algorithms of [[ref:sec-reactivity]] were transcribed from the reference, so a defect they share cannot show up as a disagreement. Two checks look at each side by itself.

`invariant.js`: after each flush that completes, the tester checks that every live effect of the model is clean and has seen the current values of its dependencies, as Theorems G, A'' and H' of [[ref:sec-annex-d-lean]] state for the Lean model. With seeds 1 to 2000 it fails in three programs (188, 383, 778), all after a flush that was stopped by the update depth limit, which [[ref:reactivity.inv.no-lost-updates]] excludes; `baseline.json` lists them. Before the corrections below it failed in nine (351, 383, 391, 548, 659, 778, 941, 1147, 1713), and in five of them the reference gave the same trace. The check compares the versions that the model recorded, so it could not see the defects of [[ref:sec-annex-f-inv-read-version]], which made the recorded versions wrong.

The **invariant check** (`oracle.js`, run by `oracle-fuzz.js`) checks the requirements of [[ref:sec-reactivity-invariants]] on the trace of the model, of the reference, and optionally of a checkout of svelte. It keeps its own record of the truth (a copy of each source and the function of each derived, evaluated without side effects), so it checks both sides the same way, and compares neither with the other. After each completed flush it checks that every live effect has last run with the current values of what it read ([[ref:reactivity.inv.no-lost-updates]]), and it checks the other requirements where generated programs can express them (consistent reads, memoization, the order of updates and effects, re-runs, termination, teardowns). Its keys name the requirement and the case, for example `INV-A:stale` (an effect saw an old value) or `INV-L:teardown-never-ran`. It does not cover inert effects, error boundaries, async mode and forks, which the generated programs do not have.

```sh
node formal/model/oracle-fuzz.js --runs 5000 --seed 1               # the model only
node formal/model/oracle-fuzz.js --runs 5000 --seed 1 --svelte      # also the reference
node formal/model/oracle-fuzz.js --show 1943 --shrink-key INV-A:stale
node formal/model/oracle-fuzz.js --runs 5000 --seed 1 --variants versions-at-commit   # a former step
```

On seeds 1 to 5000, the same with `--multi-root`, and 100001 to 105000 (15000 programs), the former algorithms failed it in the following ways that the reference shares (counted in programs; the reference was run on the same programs, and its counts are within a few programs of the model's):

| Case | Former algorithm | Cause | Corrected algorithm | Defect |
|---|---|---|---|---|
| an effect saw an old value (`INV-A:stale`) | 195 | the version at the end of the run; a disconnected derived; a dropped batch | 18 | [[ref:sec-annex-f-inv-read-version]], [[ref:sec-annex-f-inv-disconnected]], [[ref:sec-annex-f-inv-dropped-batch]] |
| an effect never ran (`INV-A:never-ran`) | 23 | an effect below a `pre` effect that flushed in its first run | 9 | [[ref:sec-annex-f-inv-detached]] |
| a run with unchanged inputs (`INV-D`) | 150 | a teardown write after the status was set to clean | 15 | [[ref:sec-annex-f-inv-teardown-write]] |
| a teardown never called (`INV-L:teardown-never-ran`) | 35 | the teardown of a run destroyed during the run | 5 | [[ref:sec-annex-f-inv-destroyed-run-teardown]] |
| a flush that did not end (`INV-E:cut-off`) | 5 | nested flushes reset the round counter | 0 | [[ref:sec-annex-f-inv-nested-rounds]] |

Each correction is a step of [[ref:sec-reactivity]] (step 4 of [[ref:sec-get]] with step 3 of [[ref:sec-commitdependencies]] and step 7.d of [[ref:sec-updatereaction]]; step 2 of [[ref:sec-removereaction]]; step 6 of [[ref:sec-processbatch]]; step 6.b of [[ref:sec-createeffect]]; steps 5 and 8 of [[ref:sec-runeffect]]; steps 3.b.ii and 4 of [[ref:sec-flushbatch]]), and the model implements it. The program of the task that started the check (the effect that reads `d` and then `e`) is the test of [[ref:sec-annex-f-inv-disconnected]]; in the random programs the reference's retained edges hide that defect, so it shows up as a disagreement in none of seeds 1 to 2000.

What the corrected algorithms still fail:

- **Re-entered effects** (`INV-X:reentered`, 152 programs, and the remaining `INV-A:stale` and `INV-A:never-ran`, except 103185, and `INV-L:teardown-twice`, 89). An effect that a `flushSync()` in its own run runs again can be left with out-of-date dependencies, and its teardown can run twice. [[ref:reactivity.inv.no-lost-updates]] and [[ref:reactivity.inv.teardown-once]] exclude these effects; whether the inner run is to be deferred is an open question ([[ref:sec-annex-f-unclear]]). The reference has the same cases and more ([[ref:sec-annex-f-model-lost-deps]]).
- **After an exception left a flush** (`INV-A:*-after-error`, 17 programs, all after `effect_update_depth_exceeded`): [[ref:reactivity.error.effect-no-boundary-ends-flush]] leaves the effects that the flush did not run until they are next scheduled. [[ref:reactivity.inv.no-lost-updates]] excludes them. Whether they are to run in the next flush instead is an open question: `effect-loop-infinite` of the reference asserts that a later `flushSync()` does not throw, but no documentation says that the effects are to stay stale.
- **Order of updates** (`INV-B2`, about 1400 programs): a `pre` effect below a `user` effect runs before its parent re-runs, and effects invalidated during the flush run before their invalidated ancestors. These are the ordering rules of [[ref:reactivity.effect.order-update]] and [[ref:reactivity.effect.invalidated-during-traversal]], which [[ref:reactivity.inv.update-order]] lists as exceptions; whether they are intended was not reviewed.
- **Nested flushes in a commit** (`INV-G`, about 1150 programs): a `flushSync()` called by a `user` effect returns while effects that the commit defers are still pending. This is the deliberate design of ViewBatch ([[ref:sec-flush]], sveltejs/svelte#19030), which [[ref:batch.inv.flush-completeness]] states as an exception.
- **Deriveds created by the same run** (`CARVE-OUT:owned-derived`, 149 programs) are not dependencies outside async mode, which [[ref:reactivity.inv.no-lost-updates]] excludes (sveltejs/svelte#15564, sveltejs/svelte#16823).
- A few cases that were not analyzed one by one: `INV-D` (15 programs, among them 778 after a depth error), `INV-L:teardown-never-ran` (5), `INV-L:dead-ran` (1), `INV-O:user-before-stale-pre` (5, up from 3) and `INV-A:stale` in 103185.

The reference fails the check in further ways that the specification does not: the crash of [[ref:sec-annex-f-model-self]] (109 programs), the retained edges of [[ref:sec-annex-f-model-retained]] (63, as re-evaluations of deriveds), and the lost effects and dependencies of [[ref:sec-annex-f-model-lost-effects]] and [[ref:sec-annex-f-model-lost-deps]].

### Open questions {#sec-annex-d-model-open}

These mechanisms were isolated by the tester. Each has a small program below or in `baseline.json`; none had the second review that [[ref:sec-annex-f]] asks for, and the algorithms of the body of this document were not changed for them.

- **`disconnected`** and **`dropped-batch`** were open questions until the invariant check showed that they lose updates; they are now defects of the reference and the steps of the specification were corrected ([[ref:sec-annex-f-inv-disconnected]], [[ref:sec-annex-f-inv-dropped-batch]]).
- **`first-run-threw`** was an open question until step 4 of [[ref:sec-isdirty]] was corrected to agree with [[ref:reactivity.derived.maybe-dirty-check]]: an effect whose first run threw is checked with the versions that the run recorded, as the reference does since 5.58.1 (5.57.0 and 5.58.0 run it again). The hypothesis was removed.
- **`reentered-deps`.** When the inner run of an effect re-entered by its own flush reads fewer signals than the outer run had read before the call, the reference throws a `TypeError` ("Cannot read properties of undefined (reading 'wv')") when the outer run ends. 5.58.1, 5.59.2 and main at b3d8f3e68 throw; 5.53.0, 5.55.5 and 5.58.0 do not. It is related to, but not the same code as, [[ref:sec-annex-f-model-lost-deps]]:

```js
let t = $state(0), a = $state(0), b = $state(0);
function w() { a++; b++; }
$effect.root(() => {
	$effect(() => {
		const x = t;
		if (x !== 2) log(a + b);
		if (x === 1) { t = 2; flushSync(); }
	});
});
flushSync();
t = 1;
flushSync(); // TypeError in the reference
```

- **`unlinked`.** In the reference, an effect that writes a source which it read in its previous run, but not in this one, is invalidated by the edge of the previous run and runs again ([[ref:sec-annex-f-self-invalidation-dropped]]; the specification no longer runs it). If this run read nothing at all, the reference since 5.58.1 removes the effect from the tree before that. The documentation ("An effect only depends on the values that it read the last time it ran") does not ask for the run.
- **`kept-run`.** A dirty derived of which a batch keeps a previous run is checked against that run, which evaluates its derived dependencies first; [[ref:reactivity.derived.check-order]] only covers `maybe-dirty` reactions. That batches keep previous runs is deliberate (sveltejs/svelte#19030). In the nine programs attributed to it alone when it was found, only evaluations of deriveds differed.
- **`merge`, `retention`.** What remains after the narrower hypotheses. `merge`: merging a batch into the one that is committing collects effects without duplicates and processes them again, which can change the order and number of runs, and the number of rounds that count towards the update depth limit. For most of the programs attributed to it, what the merge changes was not analyzed. `retention`: one program (seed 2441) with several effects re-entered by nested flushes; which use of the retained runs matters was not found.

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

9. **Commit deferral after a nested `flushSync()`.** Step 3 of [[ref:sec-scheduleeffect]] tests ProcessingBatch, which a `flushSync()` called by a user effect has set to null (step 4 of [[ref:sec-flushbatch]]). So after such a call, a write in the rest of the same commit invalidated the effects that the committing batch had collected, and they ran in that commit, against [[ref:reactivity.effect.invalidated-during-user-effects]]. The reference restores the batch when `flushSync()` returns (`previous_view_batch` in `batch.js`, commit dd3f1c2ad, sveltejs/svelte#19030), and its test `flush-sync-nested-view` asserts the result. The corrected text and the model keep a separate ViewBatch for this step: ProcessBatch sets it to the batch, FlushBatch step 4 sets it to null, and Flush restores the value it had before the call, or null if that was CurrentBatch. The test `07-reactivity/flushsync-nested-commit-deferral` covers it. Before the correction, seeds 643, 1410 and 1570 were wrongly counted as the defect "lost effects after a nested flushSync", which the classification of that time gave to every program that called `flushSync()` in an effect.

10. **The effect most recently scheduled.** Not a finding in the specification but an error of the model, found by seed 738934: for step 5.a.ii of [[ref:sec-processbatch]] the model took the last element of [[Scheduled]], which after step 5.d can be an effect that was collected again and has been destroyed. The error was then swallowed and the model looped until the trace was cut off. The model now records the last argument of [[ref:sec-scheduleeffect]], as the reference does (`last_scheduled_effect`); no result of seeds 1 to 2000 changed.

### Independent effect roots {#sec-annex-d-model-roots}

With `--multi-root`, a quarter of the programs have two effect roots. With seeds 1 to 500, 8 of the 500 programs are attributed to confirmed defects only, 7 not to confirmed defects only, and 3 are unexplained (18, 24, 331). At least some of the unexplained ones differ in the relative order of the effects of the two trees: ResolveRoots ([[ref:sec-resolveroots]]) returns the roots in the order in which writes reached their effects, which follows the order of the [[Reactions]] of the written sources. The reference removes a reaction from that list by moving the last element into its place (`remove_reaction` in `runtime.js`), and re-adds edges in an order of its own when a reaction runs again, so [[Reactions]] is not in the order that [[ref:sec-removereaction]] and [[ref:sec-commitdependencies]] give it. Making RemoveReaction swap with the last element fixes some of these programs and breaks others, so the order cannot be fixed by RemoveReaction alone. Programs with one root do not observe this order: all their scheduled effects resolve to the same root, which is traversed in tree order.

### Defects of the reference implementation {#sec-annex-d-model-defects}

Four defects of the reference implementation (`svelte@5.59.2`) were found in the disagreements and confirmed by a review of their history (seven more, which the specification shared, were found by the invariant check and are described in [[ref:sec-annex-f-chapter-07-reactivity]], and one more that it shared by the Lean model, [[ref:sec-annex-f-teardown-repeated]]); disagreements are attributed to them by the interventions of [[ref:sec-annex-d-model-attribution]]. Each one violates a property that Svelte documents or tests ([[ref:sec-annex-d-lean-violated]]). The four tests of Annex F fail on svelte main at b3d8f3e68 too. The commits after it up to bb1b2017a change neither `batch.js` nor `runtime.js` (they were not run).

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

> NOTE: This is a regression of 5.58.1: 5.58.0 behaves as specified, and sveltejs/svelte#19030 (commit dd3f1c2ad) introduced the records. sveltejs/svelte#19460 reported that the edges accumulate without bound; sveltejs/svelte#19461 (commit bdae50e5b, after 5.59.2) fixes that, and states that the latest retained run keeps its edges until the next global run. That retention is deliberate, so it is not itself the defect. The design documents that sveltejs/svelte#19030 added say what an extra edge may cause: writes "notify dependent reactions that they may need attention", and a run is "current in a view when all its recorded dependency versions match" (`documentation/internals/reactivity-overview.md`). What remains, and what neither the PR nor the comments of `update_record` ("so that changes to any of them reach the reaction") accept, is that a write through such an edge re-evaluates the derived. No issue about it was found.

While batches that can no longer be processed stay linked, every derived is affected for the rest of the application's life ([[ref:sec-annex-d-model-history]]). A related consequence, the check of a dirty derived against a kept run, is listed separately (`kept-run`, [[ref:sec-annex-d-model-open]]).

**Self-invalidation after flushSync.** An effect that writes a source that it read for the first time in the same run, and then calls `flushSync()`, crashes with a `TypeError` thrown by `schedule_possible_effect_self_invalidation` (`runtime.js`), which casts the current batch to non-null although the nested flush has set it to null. [[ref:batch.flushsync.nested]] allows `flushSync()` in an effect, and [[ref:reactivity.set.self-invalidation]] requires the effect to run again:

```js
let s = $state(1);
$effect.root(() => {
	$effect.pre(() => { if (s < 2) s = 2; flushSync(); }); // TypeError in the reference
});
```

> NOTE: sveltejs/svelte#18850 reported this crash with the same cause, and sveltejs/svelte#18956 reached it by another route; both are closed. It was introduced by sveltejs/svelte#17805 (commit 6fb7b4d26, "chore: refactor scheduling"); svelte 5.53.0 runs the effect again. sveltejs/svelte#18863 (commit 9774d5431), which guards against the missing batch, fixes sveltejs/svelte#18850 in svelte 5.61.0. Of the 22 programs of seeds 1 to 2000 that need this intervention, 11 agree with it alone; 212, 756, 773, 1015, 1221, 1395, 1518, 1601, 1814, 1858 and 1943 need others as well ([[ref:sec-annex-d-model-results]]).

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

> NOTE: This is a regression of 5.55.6 (sveltejs/svelte#18205, commit 5122936ed, which merges batches to order async work): svelte 5.55.5 behaves as specified, 5.56.0 does not. The branch just before, for a batch with pending async work, does handle the third batch (it returns the current batch if there are updates), and the branch for earlier batches does not. A comment of the same function says of a related problem that "In sync mode flushSync can cause #commit to wrongfully think that there needs to be a rebase" and asks to fix the underlying cause (sveltejs/svelte#18040, commit d86cb5cc3). No issue about this program was found; sveltejs/svelte#18761, closed as completed by sveltejs/svelte#19030, reports another case in which the exit through the same merge leaves dirty effects that no batch owns, and the design documents state that processing one view "must not consume another batch's pending invalidations". The open sveltejs/svelte#19457 stops merging outside async mode, for bundle size, and says that no observable difference was found; that change fixes this program.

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

> NOTE: This program loses the dependency in svelte 5.53.0, 5.55.5, 5.58.0, 5.59.2 and on main at b3d8f3e68, in async mode too, so it is not a recent regression: the `^=` dates from sveltejs/svelte#15844 (commit 0672e4822) and the condition on the previous reaction from sveltejs/svelte#15777 (commit ea4843c5a). A variant in which a `pre` effect, not the effect itself, writes `t` re-enters the effect only since 5.58.1. No issue was found for this case; the open sveltejs/svelte#19484 and sveltejs/svelte#19486 report effects re-entered by a nested `flushSync`, and sveltejs/svelte#19509 dependencies lost through the same condition. Seeds 3180 and 3548 agree when the flag is restored to its previous value and the refresh is not skipped, and nothing else is changed; 1015, 1858, 4446, 4523 and others need this and other interventions. No theorem of [[ref:sec-annex-d-lean]] covers it; E' is the property it breaks.
