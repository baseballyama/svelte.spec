---
id: sec-reactivity-tracking
title: Reading signals and dependency tracking
---

## Reading a signal {#sec-reactivity-reading}

### Get ( signal ) {#sec-get}

Get is what reading a `$state` variable, a state proxy property or a `$derived` variable does on the client.

```algorithm
Get(signal)
1. If ActiveReaction is not null and Untracking is false, then
   a. If ActiveEffect is not null and ActiveEffect has been destroyed, do nothing.
   b. Else, if signal is an owned source of ActiveReaction (see [[ref:sec-reactivity-owned-sources]]), do nothing.
   c. Else, perform AddDependency(ActiveReaction, signal).
2. If InTeardown is true, then
   a. Let held be TeardownValue(signal) ([[ref:sec-teardownvalue]]).
   b. If held is not empty, then
      i. If held is an error value, throw held's value.
      ii. Return held's value.
3. If signal is a derived, then
   a. Let shouldConnect be true if signal.[[Connected]] is false, Untracking is false, ActiveReaction is not null and ActiveReaction is connected; otherwise false.
   b. Let hadRun be signal.[[HasRun]].
   c. If shouldConnect is true, set signal.[[Connected]] to true.
   d. Let updated be Completion(UpdateDerived(signal)).
   e. If shouldConnect is true and hadRun is true, perform ? Reconnect(signal) ([[ref:sec-reconnect]]).
   f. Perform ? updated.
4. If step 1.c was performed, let run be the record of the run of ActiveReaction in progress; if run.[[ReadVersions]] has no entry for signal, set run.[[ReadVersions]][signal] to signal.[[Version]].
5. If signal.[[IsError]] is true, throw signal.[[Value]].
6. Return signal.[[Value]].
```

Step 4 records the version that the first tracked read of the run saw, after a derived was brought up to date. It is not performed if step 3 completes abruptly; step 3 of CommitDependencies then falls back to the version at the end of the run. CommitDependencies ([[ref:sec-commitdependencies]]) records it as the version of the dependency, so that a change made later in the same run is a change for IsDirty.

An effect is always connected; a derived is connected as defined in [[ref:sec-reactivity-connection]].

### AddDependency ( reaction, signal ) {#sec-adddependency}

While a reaction runs, the machine accumulates the list of signals it reads, in order of first read, and the version that each first read saw (step 4 of Get). The list replaces the reaction's [[Deps]] when the run ends ([[ref:sec-commitdependencies]]).

```algorithm
AddDependency(reaction, signal)
1. Let run be the record of the run of reaction in progress ([[ref:sec-updatereaction]]).
2. If run.[[Reads]] contains signal, return.
3. Append signal to run.[[Reads]].
```

- [[req:reactivity.get.tracks]] A read of a signal while a reaction runs, outside `untrack`, MUST make the signal a dependency of the reaction: when the signal changes, the reaction is invalidated. A change to a signal that the reaction did not read MUST NOT invalidate it.
- [[req:reactivity.get.dynamic]] The dependencies of a reaction MUST be exactly the signals read by its most recent run. A signal read by an earlier run but not by the latest one is no longer a dependency.
- [[req:reactivity.get.dedupe]] Reading the same signal several times in one run MUST record it once; a change of the signal invalidates the reaction once.
- [[req:reactivity.get.no-reaction]] A read made while ActiveReaction is null records nothing. This is the case in event handlers, in timers and promise callbacks, at the top level of a component's script, in the function of a branch or root effect (in particular the template code that creates DOM, as opposed to the effects that update it), and in teardown functions.
- [[req:reactivity.get.teardown-untracked]] Reads made by a teardown function MUST NOT record dependencies, also when the teardown runs while a reaction is active (for example the teardown of an effect owned by a derived, run because the derived is re-evaluated while another reaction reads it): ActiveReaction is null while a teardown runs ([[ref:sec-runteardown]]).

> NOTE: A read made after an `await` inside a reaction is specified by [[ref:sec-async]].

## Owned sources {#sec-reactivity-owned-sources}

The **owned sources** of a running reaction are the sources (and, outside experimental async mode, the deriveds) created by CreateSource or CreateDerived while it runs (step 3 of [[ref:sec-createsource]]). They exist only for the duration of the run: they are owned by the run of the reaction, not by any other run.

- [[req:reactivity.owned.derived]] A source created while a derived is evaluated MUST NOT become a dependency of that derived when it reads it during the same evaluation, and writing it during that evaluation is allowed ([[ref:reactivity.set.unsafe-mutation.owned]]).
- [[req:reactivity.owned.effect-sync]] Outside experimental async mode, a source created while an effect runs MUST NOT become a dependency of that effect when it reads it during the same run (nor a derived declared with `$derived` during the run, [[ref:derived.deps.created-in-reaction]]), and writing such a source during that run MUST NOT schedule the effect again ([[ref:sec-scheduleselfinvalidation]]), also when the effect reads a value computed from the source through a derived created elsewhere.
- [[req:reactivity.owned.nested-effect]] A source owned by the run of an effect is an ordinary source for every other reaction: a child effect created by that run (whose own runs are distinct runs) that reads it MUST depend on it and re-run when it changes.

> NOTE: In experimental async mode, sources created while an effect runs are ordinary dependencies of it: an effect that creates a source, reads it and then writes it is scheduled again. This is specified and tested by [[ref:sec-async]].

## Untracked reads {#sec-reactivity-untracked}

### Untrack ( fn ) {#sec-untrack}

`untrack(fn)`, exported by `svelte`, performs Untrack(fn).

```algorithm
Untrack(fn)
1. Let previous be Untracking.
2. Set Untracking to true.
3. Let result be Completion(Call(fn, undefined)).
4. Set Untracking to previous.
5. Return ? result.
```

- [[req:untrack.reads]] Reads made while fn runs MUST NOT record dependencies, including reads of deriveds (which are still evaluated if needed, [[ref:sec-updatederived]]).
- [[req:untrack.returns]] `untrack(fn)` MUST call fn exactly once, with no arguments, and return its result.
- [[req:untrack.nested]] Calls of `untrack` nest: when an inner call returns, reads are still untracked until the outermost call returns; after that, reads are tracked again.
- [[req:untrack.throws]] If fn throws, `untrack` MUST propagate the exception after restoring the previous tracking state.

Untrack also exempts writes from the `state_unsafe_mutation` check ([[ref:reactivity.set.unsafe-mutation.untracked]]), except in eager effects ([[ref:reactivity.set.unsafe-mutation.eager]]).

## Connection {#sec-reactivity-connection}

A derived is **connected** when it is reachable from an effect through the [[Reactions]] lists: some effect depends on it, directly or through other connected deriveds. Only connected reactions appear in the [[Reactions]] of their dependencies, so only they are reached by MarkReactions ([[ref:sec-markreactions]]).

- A derived becomes connected when it is read (outside `untrack`) by a running reaction that is connected (step 3 of Get).
- A derived becomes disconnected when the last reaction in its [[Reactions]] is removed from it (RemoveReaction, [[ref:sec-removereaction]]). Then its own dependencies drop it from their [[Reactions]], recursively, and its status becomes `maybe-dirty` if it has dependencies. If a run of it requested an abort signal, the signal is aborted ([[ref:reactivity.abort.disconnect]]), and its status becomes `dirty`. Its owned effects are suspended ([[ref:sec-suspendownedeffects]]).

### Reconnect ( derived ) {#sec-reconnect}

```algorithm
Reconnect(derived)
1. Perform ? ResumeOwnedEffects(derived) ([[ref:sec-resumeownedeffects]]).
2. Set derived.[[Connected]] to true.
3. For each (dep, version) of derived.[[Deps]], do
   a. If dep.[[Reactions]] does not contain derived, append derived to dep.[[Reactions]].
   b. If dep is a derived and dep.[[Connected]] is false, perform ? Reconnect(dep).
```

Connection is not observable through values: a disconnected derived checks the versions of its dependencies on every read ([[ref:sec-isdirty]]) and so never returns a stale value. It is observable through the moment a derived is re-evaluated ([[ref:reactivity.derived.evaluated-by-dependents]]), through abort signals, and through the suspension of owned effects ([[ref:reactivity.derived.disconnect-owned-effects]]).
