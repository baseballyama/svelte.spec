---
id: sec-annex-d-lean
title: Lean proofs of the reactivity model
---

The Lean 4 project in `formal/lean` models the abstract machine of [[ref:sec-reactivity]] (sources, deriveds, effects, versions, statuses, the dependency graph, Set, Get, IsDirty, UpdateDerived and Flush) and proves its main properties. Every definition cites, in a comment, the clause ids of the operations it models. The project uses only the Lean core library (no Mathlib, no other dependency), and every theorem is checked by the Lean kernel.

## Checking the proofs {#sec-annex-d-lean-checking}

The toolchain is pinned in `formal/lean/lean-toolchain` (Lean `v4.36.0`). With [elan](https://github.com/leanprover/elan) installed:

```sh
cd formal/lean
lake build --wfail       # elaborate and check every file; fail on any warning
lake env leanchecker     # re-check every declaration with the kernel checker
```

`lake build` also runs the axiom audit in `SvelteReactivity/Axioms.lean`: for each theorem of [[ref:sec-annex-d-lean-theorems]], a `#guard_msgs` command asserts the exact output of `#print axioms`, so the build fails if a theorem depends on `sorryAx` or on any axiom other than Lean's standard `propext`, `Classical.choice` and `Quot.sound`. The `lean` job of the repository's CI workflow runs the same build, with `--wfail` and `leanchecker`, using `leanprover/lean-action`.

`SvelteReactivity/Examples.lean` runs the model on small programs at build time (with `#guard`): a diamond of deriveds, and the effect `if (count < 3) count++` of the NOTE under [[ref:reactivity.set.self-invalidation]], which the model runs four times before the flush completes, as the NOTE says.

## Files {#sec-annex-d-lean-files}

| File | Content |
|---|---|
| `Basic.lean` | Signals, statuses, the functions of deriveds and effects, dependency records, the meaning `trueDer` of a derived |
| `Derived.lean` | Get, AddDependency, IsDirty, UpdateDerived, ExecuteDerived, CommitDependencies and SetDerivedValue for deriveds |
| `DerivedProofs.lean` | The invariant of the deriveds and its preservation by UpdateDerived |
| `Effects.lean` | Set, MarkReactions, IsDirty and RunEffect for effects, ScheduleEffect, self-invalidation, Flush |
| `EffectProofs.lean` | Preservation of the invariants by Set, Get, RunEffect and Flush; propagation; reachable states |
| `Theorems.lean` | The theorems of [[ref:sec-annex-d-lean-theorems]] |
| `Axioms.lean` | The axiom audit |
| `Examples.lean` | Executable checks on small programs |

## The model {#sec-annex-d-lean-model}

### Values and functions {#sec-annex-d-lean-values}

Values are an abstract type `V` with a decidable equality, which plays the role of the equality function [[Equals]] of every signal ([[ref:sec-reactivity-equality]]), and a default element (used only for reads that cannot happen in an acyclic graph). Sources and deriveds are identified by natural numbers (`Sig.src i`, `Sig.der i`); effects by the numbers `0` to `nEff - 1`.

The function of a derived is a program `Prog V`: either `pure v`, or `read s k`, which reads the signal `s` and continues with `k` applied to the value read. The continuation may branch on the value, so the set of signals a run reads depends on the values it reads, as the dependencies of a JavaScript function do ([[ref:reactivity.get.dynamic]]). The function of an effect is a program `Eff V` that may also `write i v` (Set of source `i` to `v`).

The **meaning** of a derived `d` for given source values, `trueDer g σ d`, is its program evaluated with every read of a source answered by the source's value and every read of a derived answered by the meaning of that derived. `trueVal g σ s` extends it to all signals. The theorems below say that the machine computes these meanings.

### Acyclic graphs {#sec-annex-d-lean-acyclic}

A graph is **acyclic** (`Graph.Acyclic`) when every read of a derived made by the program of derived `d`, on every path of the program, reads a derived with a number smaller than `d`. A dependency graph is acyclic exactly when its deriveds can be numbered this way, so this is no loss of generality; a derived that reads itself is an error in development mode ([[ref:reactivity.derived.self-reference]]) and does not terminate otherwise. Effects may read any signal.

### State {#sec-annex-d-lean-state}

| Specification | Lean |
|---|---|
| source [[Value]], [[Version]] ([[ref:sec-reactivity-sources]]) | `Src.val`, `Src.ver` |
| derived [[Value]] (the *uninitialized* marker is `none`), [[Version]], [[Deps]], [[Status]] ([[ref:sec-reactivity-derived-records]]) | `DSt.val`, `DSt.ver`, `DSt.deps`, `DSt.status` |
| WriteVersion ([[ref:sec-reactivity-agent-state]]) | `DSt.wv` |
| effect [[Deps]], [[Status]], [[HasRun]] ([[ref:sec-reactivity-effect-records]]) | `St.effDeps`, `St.effStatus`, `St.effRan` |
| [[Scheduled]] of the current batch ([[ref:sec-reactivity-batches]]) | `St.sched` |
| a (signal, version) pair of [[Deps]] | `Dep` (with a ghost field `val`, see [[ref:sec-annex-d-lean-invariants]]) |

Two fields are instrumentation that the specification does not have: `DSt.runs` counts the runs of the function of each derived, and `St.log` lists the effects run so far. Sources are kept in a separate record that the operations on deriveds receive read-only; this is how the model expresses CheckMutation ([[ref:sec-checkmutation]]) for deriveds: a derived never writes a source.

### Operations {#sec-annex-d-lean-operations}

| Specification | Lean |
|---|---|
| Get ([[ref:sec-get]]), outside any reaction | `get` |
| Get inside a run of derived `k`, with AddDependency ([[ref:sec-adddependency]]) | `getBelow`, `record` |
| IsDirty ([[ref:sec-isdirty]]) of a derived; its step 4.b | `isDirtyDer`; `checkDeps` |
| UpdateDerived ([[ref:sec-updatederived]]) | `upd` (with one step `updStep`) |
| ExecuteDerived ([[ref:sec-executederived]]) and the call of the function in UpdateReaction ([[ref:sec-updatereaction]]) | `executeDer`, `runProg` |
| CommitDependencies ([[ref:sec-commitdependencies]]) and SetDerivedValue ([[ref:sec-setderivedvalue]]) for a derived | `commitDer` |
| NewVersion ([[ref:sec-newversion]]) | `wv + 1` in `commitDer` and `set` |
| Set and InternalSet ([[ref:sec-set]], [[ref:sec-internalset]]) | `set` |
| MarkReactions ([[ref:sec-markreactions]]) | `mark`, with `affDer`, `directDer`, `affEff`, `directEff`, `markStatus` |
| ScheduleEffect ([[ref:sec-scheduleeffect]]) | `scheduleEffect`, and the schedule part of `mark` |
| IsDirty of an effect | `isDirtyEff`, `checkDepsTop` |
| RunEffect ([[ref:sec-runeffect]]) with UpdateReaction and CommitDependencies for an effect | `runEff`, `execEff` |
| ScheduleSelfInvalidation and ReachSelfInvalidation ([[ref:sec-scheduleselfinvalidation]], [[ref:sec-reachselfinvalidation]]) | `selfInval` |
| one round of step 5 of ProcessBatch ([[ref:sec-processbatch]]): TraverseEffectTree ([[ref:sec-traverseeffecttree]]) and RunUserEffects ([[ref:sec-runusereffects]]) | `round`, `todo`, `visit` |
| Flush and FlushBatch ([[ref:sec-flush]], [[ref:sec-flushbatch]]), with the round limit of [[ref:batch.depth-limit]] | `flush` (result `ok` or `depthExceeded`) |
| the initial state: every effect created ([[ref:sec-createeffect]]) and scheduled, no derived evaluated | `init` |

UpdateDerived is defined by well-founded recursion on the number of the derived: while derived `k` is checked or evaluated, it brings up to date only deriveds with a smaller number. MarkReactions is given in closed form, pointwise: a derived reached from the written source through the recorded dependencies (`affDer`) becomes `dirty` if it depends on the source directly and `maybe-dirty` otherwise, a `dirty` status is never lowered, and each reached effect that is not already `dirty` is appended to the schedule. The specification states that the result of the recursive algorithm does not depend on the number of paths; the closed form is that result.

The states considered by the theorems are the **reachable** states (`Reachable`): the initial state for any source values, and every state obtained from a reachable state by a Set, by a Get made outside any reaction, or by a Flush (completed or stopped by the round limit).

## Invariants {#sec-annex-d-lean-invariants}

The proofs rest on two invariants, both proved to hold in every reachable state (`reachable_inv`).

`Good` is the invariant of the deriveds:

1. every version, of a source, of a derived, or recorded in [[Deps]], is at most WriteVersion;
2. a version identifies a value: if a recorded dependency still has its recorded version, it still has the value it had when it was read (the ghost field `Dep.val`, which no operation reads);
3. the recorded dependencies of derived `x` that are deriveds have numbers smaller than `x`;
4. the cached value of a derived is the result of its program when every read is answered by the value recorded in its [[Deps]], and every signal that this replay reads is recorded;
5. a clean derived has a value, every dependency it recorded still has the recorded version, and every derived it depends on is clean.

`SchedInv` is the invariant of the schedule: every effect that is not clean is scheduled.

UpdateDerived also satisfies a frame condition (`Frame`): it never changes a clean derived, it changes only deriveds with a number not greater than its argument, and it runs the function of each derived at most once, leaving each derived whose function ran clean.

## Theorems {#sec-annex-d-lean-theorems}

In the following, `g` is an acyclic graph, `st` a reachable state, `σ` the source values of `st`, and "the meaning" of a signal is `trueVal g σ` of it. All theorems are in `SvelteReactivity/Theorems.lean`.

### Consistency and glitch-freedom {#sec-annex-d-lean-consistency}

- **Theorem A** (`consistency`). If derived `x` is clean in `st`, its cached value is its function evaluated on the meanings of the signals it reads: `st.ds.val x = some ((g.fn x).eval (trueVal g σ))`. ([[ref:reactivity.derived.glitch-free]], [[ref:reactivity.derived.memo]].)
- **Theorem A'** (`consistency_deps`). If derived `x` is clean in `st`, every dependency it recorded still has its recorded version, and its meaning is the recorded value; and the cached value is the function evaluated on the recorded values.
- **Theorem A''** (`flush_consistent`). If a flush of `st` completes in state `st'`, nothing is scheduled in `st'`, every effect is clean in `st'`, and every clean derived of `st'` satisfies Theorem A for the source values of `st'`. ([[ref:batch.flushsync.applies]].)
- **Theorem B'** (`pull`). Get of any signal `s` in `st` returns the meaning of `s`, also right after a Set and before any flush. ([[ref:reactivity.derived.pull]], [[ref:reactivity.source.read-after-write]].)
- **Theorem B''** (`at_most_once_per_get`). One Get in `st` runs the function of each derived at most once, whatever the number of paths from the read derived to it (for example in a diamond). ([[ref:reactivity.derived.glitch-free]].)

Because the effects of the model read signals with Get, Theorem B' also means that every value an effect reads is consistent with the current source values.

### Memoization {#sec-annex-d-lean-memo}

- **Theorem B** (`memo`). If derived `x` is clean in `st`, Get of `x` returns the state `st` unchanged (in particular, no function runs and no run counter changes) and a value equal to the function of `x` evaluated on the meanings of the signals it reads. ([[ref:reactivity.derived.memo]].)

### Writes {#sec-annex-d-lean-writes}

- **Theorem C** (`set_equal`). For any state, a Set whose value is equal to the current value of the source returns the same state: no version, status or schedule changes, and no effect is scheduled. ([[ref:reactivity.equality.strict]].) This holds for every state, reachable or not.
- **Theorem E** (`propagation_deriveds`). If a Set changes the value of source `i`, then afterwards every derived that depends on `i` through its recorded dependencies, directly or through other deriveds (`DependsOn`), is not clean, and every derived that recorded `i` itself is `dirty`. ([[ref:sec-markreactions]].)
- **Theorem E'** (`propagation_effects`). If a Set changes the value of source `i`, then afterwards every effect that depends on `i`, directly or through deriveds (`EffDependsOn`), is not clean and is scheduled. ([[ref:reactivity.set.schedules]], [[ref:reactivity.get.tracks]].)
- **Theorem E''** (`propagation_exact`). A Set reaches nothing else: a derived that does not depend on source `i` keeps its status, and an effect that does not depend on it keeps its status and is not scheduled. Here "depends" means through the dependencies of the last run, directly or through other deriveds. This holds for every state, reachable or not. ([[ref:reactivity.get.dynamic]], [[ref:reactivity.derived.memo]].)
- **Theorem F** (`new_version`). If a Set changes the value of source `i`, the new version of `i` is greater than the old one and differs from every version recorded by any derived, so a change followed by a change back still invalidates the dependents. ([[ref:reactivity.version.new-on-change]].)

### Flush {#sec-annex-d-lean-flush}

- **Theorem D** (`round_at_most_once`). In one round of a flush of `st`, each effect runs at most once, and only if it was scheduled when the round started: the effects run form a list without duplicates.
- **Theorem D'** (`flush_terminates_no_writes`). If no effect writes a source, a flush of `st` with a round limit of at least one completes, and each effect runs at most once during the whole flush.
- **Theorem D''** (`flush_terminates`). With the round limit, every flush terminates: it either completes with nothing scheduled, or stops with `effect_update_depth_exceeded`. ([[ref:batch.depth-exceeded]].) In Lean, termination of the definition is itself checked; the theorem states the two possible outcomes.

- **Theorem G** (`dirty_scheduled`). In every reachable state, an effect that is not clean is scheduled, so the next flush visits it: no effect is lost. ([[ref:batch.flushsync.applies]], [[ref:batch.cascade]].)

An effect may legitimately run more than once in one flush when effects write sources (for example the self-incrementing effect of [[ref:reactivity.set.self-invalidation]]); Theorem D bounds the runs per round, and Theorem D'' bounds the rounds.

### Theorems that the reference implementation violates {#sec-annex-d-lean-violated}

The defects of [[ref:sec-annex-d-model-defects]] show that `svelte@5.59.2` does not have some of these properties. In each case the property is one that the Svelte documentation or the reference's own tests and comments state, so the theorems describe the intended behavior. The Lean model has no `flushSync()` call inside an effect (see the simplifications), so for the defects that involve `flushSync()` the theorem is the property of the model that the reference's extension to nested flushes fails to keep.

| Theorem | Defect | Where the property is stated by Svelte |
|---|---|---|
| E'' | retained edges | `$derived` documentation, "Derived expressions are recalculated when their dependencies change"; `$effect` documentation, "An effect only depends on the values that it read the last time it ran" |
| D'' | self-invalidation after flushSync | a flush completes or throws `effect_update_depth_exceeded`; an effect that writes what it reads runs again (tests `schedules rerun when writing to signal before reading it` and following in `packages/svelte/tests/signals/test.ts`, sveltejs/svelte#14989); `flushSync` is allowed in effects (sveltejs/svelte#17139) |
| A'', G | lost effects after a nested flushSync | `flushSync` documentation, "Synchronously flush any pending updates"; `$effect` documentation, "When those dependencies change, the `$effect` schedules a re-run" |
| E' | lost dependencies of a re-entered effect | `$effect` documentation, "registers them as dependencies. When those dependencies change, the `$effect` schedules a re-run" |

The four defects were not found to violate Theorems A, A', B, B', B'', C, D, D', E and F (retained edges make more deriveds dirty than necessary, which Theorems A, B and E allow). The disagreements that are open or unexplained ([[ref:sec-annex-d-model-results]]) were not examined for this.

## Simplifications {#sec-annex-d-lean-simplifications}

The model leaves out the following parts of [[ref:sec-reactivity]]. The theorems say nothing about them.

- **Values and equality.** Values are abstract, and the equality function of every signal is the decidable equality of `V`, an equivalence relation. StrictEquals is not reflexive (`NaN`, [[ref:reactivity.equality.nan]]) and SafeEquals is not either; neither is modelled. Exceptions as values ([[IsError]], [[ref:reactivity.derived.error-value]]) are not modelled.
- **Connection.** Every derived is treated as connected ([[ref:sec-reactivity-connection]]): the [[Reactions]] of a signal are the reactions whose recorded dependencies contain it. Reconnect, RemoveReaction, the `maybe-dirty` status of disconnected deriveds, owned effects and their suspension are not modelled. A disconnected derived checks its dependencies on every read, so this changes when deriveds are evaluated. But it also decides which effects a write reaches: the algorithms of the specification lose an effect through it (`disconnected`, [[ref:sec-annex-d-model-open]]), which Theorem E' does not show because the model leaves it out.
- **Recorded versions of deriveds.** The model records the version of a dependency of a derived at its first read in the run; CommitDependencies records the version at the end of the run. They are equal, because a derived cannot write a source (CheckMutation) and so no version changes during its run. For effects, which may write, the model records the versions at the end of the run, as the specification does.
- **Effect tree and kinds.** Effects form a flat list whose order is the tree order; there are no parents, children, branches or roots, no teardowns, no destruction, pausing or inert effects, no eager effects, and no difference between `pre`, `render`, `block` and `user` effects. A round visits the effects scheduled when it starts, in tree order, and runs those that IsDirty finds dirty; effects scheduled during the round are visited in the next round. In the specification, block, render and pre effects invalidated during the traversal run in the same traversal when they come later in tree order ([[ref:reactivity.effect.invalidated-during-traversal]]); this ordering detail is not modelled.
- **Nested flushes.** The program of an effect cannot call `flushSync()` ([[ref:batch.flushsync.nested]]). The executable model covers it ([[ref:sec-annex-d-model]]).
- **Batches.** There is one batch: writes made during a flush schedule effects for the next round of the same flush, as writes of user effects schedule them in the next batch of the same FlushBatch. Step 4 of ScheduleEffect (outside a flush, the status is `maybe-dirty`) is not modelled; the model keeps the status that MarkReactions gives, and the NOTE under ScheduleEffect explains why this makes no difference to which effects run. Microtask flushes, `tick`, `settled`, previous values, teardown views, and async work ([[ref:sec-async]]) are not modelled.
- **Reads inside reactions from outside.** Get is modelled outside any reaction (the top-level Get of the theorems) and inside the runs of deriveds and effects; `Untrack`, owned sources and writable deriveds (assignments to `$derived`) are not modelled.
- **Errors.** Error boundaries and `derived_references_self` are not modelled; the round limit is a parameter of `flush` (the specification requires at least 1000 rounds, [[ref:batch.depth-limit]]).
- **Legacy mode.** Only runes mode is modelled.
