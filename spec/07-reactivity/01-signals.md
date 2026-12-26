---
id: sec-reactivity-signals
title: Signals
---

A **signal** is a source or a derived. A **reaction** is a derived or an effect. A derived is both a signal and a reaction.

## Versions {#sec-reactivity-versions}

Every value that a signal takes is identified by a **version**, an integer. Versions are compared for equality, with one exception (step 3.c of [[ref:sec-teardownvalue]], which takes the greatest of several versions): a reaction records the version of each signal it read, and a later difference between the recorded version and the signal's version is what makes the reaction **dirty**.

### NewVersion ( ) {#sec-newversion}

```algorithm
NewVersion()
1. Set WriteVersion to WriteVersion + 1.
2. Return WriteVersion.
```

- [[req:reactivity.version.new-on-change]] Each change of a source ([[ref:sec-set]]) MUST give it a new version, even if the new value is equal to a value the source held earlier. Consequently, a reaction that read a source is invalidated by a change followed by a change back to the original value, before any flush: an effect that depends on the source re-runs, and sees the original value.
- [[req:reactivity.version.derived-keeps-version]] When a derived is re-evaluated and its new value is equal ([[ref:sec-reactivity-equality]]) to its previous value, it MUST keep its version; reactions whose only changed dependency is that derived are not re-run.

> NOTE: The second rule is what stops change propagation at a derived whose value does not change. The first rule means that propagation from a source is decided by versions, not by values: `count++; count--` re-runs the effects that read `count`, while a derived of `count` re-evaluates to an equal value and stops the propagation there.

## Equality {#sec-reactivity-equality}

Each signal has an **equality function** `equals(a, b)`. A write ([[ref:sec-set]]) or a re-evaluation of a derived ([[ref:sec-executederived]]) whose new value is equal to the current value is not a change.

### StrictEquals ( a, b ) {#sec-strictequals}

```algorithm
StrictEquals(a, b)
1. Return IsStrictlyEqual(a, b).
```

[IsStrictlyEqual](https://tc39.es/ecma262/#sec-isstrictlyequal) is the ECMAScript `===` operator.

- [[req:reactivity.equality.strict]] Sources created for `$state` and `$state.raw` and deriveds created for `$derived` and `$derived.by` MUST use StrictEquals. Writing a value that is `===` to the current value MUST NOT schedule or re-run anything.
- [[req:reactivity.equality.nan]] Because StrictEquals is `===`, `NaN` is not equal to `NaN`: writing `NaN` to a source whose value is `NaN` is a change.
- [[req:reactivity.equality.signed-zero]] Because StrictEquals is `===`, `+0` and `-0` are equal: writing `-0` to a source whose value is `+0` is not a change, and the source keeps the value `+0`.
- [[req:reactivity.equality.signed-zero-derived]] Likewise for a derived that uses StrictEquals: an evaluation that returns `-0` when the value of the derived is `+0` (or `+0` when it is `-0`) is not a change; the derived keeps its value and its version ([[ref:sec-setderivedvalue]]), and every read returns the kept value.
- [[req:reactivity.equality.object-identity]] Objects are compared by identity: writing the object a source already holds is not a change, even if the object was mutated in between.

> NOTE: The deep reactivity of `$state` comes from state proxies, whose properties are separate sources ([[ref:sec-state]]), not from the equality function.

### SafeEquals ( a, b ) {#sec-safeequals}

```algorithm
SafeEquals(a, b)
1. If a is NaN (a is not IsStrictlyEqual to itself), return true if b is NaN, false otherwise.
2. If IsStrictlyEqual(a, b) is false, return false.
3. If a is an Object (including a function), return false.
4. Return true.
```

SafeEquals is used by legacy-mode component state ([[ref:sec-annex-b-legacy]]): any write of an object is a change, and `NaN` is equal to `NaN`.

## Sources {#sec-reactivity-sources}

A **source** is a record with the following fields.

| Field | Value |
|---|---|
| [[Value]] | any ECMAScript value |
| [[Version]] | integer |
| [[Equals]] | an equality function |
| [[Reactions]] | a List of reactions: the connected reactions that depend on the source |
| [[IsError]] | Boolean: whether [[Value]] is an exception to be thrown when read (only async values set it, [[ref:sec-async]]) |

### CreateSource ( v [ , equals ] ) {#sec-createsource}

```algorithm
CreateSource(v, equals)
1. If equals is not present, set equals to StrictEquals.
2. Let source be a new source with [[Value]] v, [[Version]] 0, [[Equals]] equals, [[Reactions]] a new empty List, [[IsError]] false.
3. If ActiveReaction is not null, and ActiveReaction is a derived or (experimental async mode is off and ActiveReaction is running), append source to the owned sources of the running reaction (see [[ref:sec-reactivity-owned-sources]]).
4. Return source.
```

Step 3 applies to the sources created by `$state` and `$state.raw` declarations, and to the sources that CreateStateProxy ([[ref:sec-state]]) and the reactive classes of `svelte/reactivity` (such as `SvelteMap`, `SvelteSet`, `SvelteDate` and `SvelteURL`) create during the run in which the proxy or the instance was created: the property sources and the version source of a proxy, and the internal sources of an instance. A source that a proxy or an instance creates later, outside the run that created it (for example for a property added afterwards by another reaction), is created as if ActiveReaction were null and is not owned.

- [[req:reactivity.owned.proxy]] The sources of a state proxy and of an instance of a reactive class of `svelte/reactivity` created while a derived is evaluated MUST be owned by that evaluation: mutating the proxy or the instance during the same evaluation does not throw `state_unsafe_mutation`.

- [[req:reactivity.source.read-after-write]] A source's value MUST change as soon as Set returns: Get of the source, from any code, returns the new value immediately, without waiting for a flush. A write of a value that is equal to the current value by the source's [[Equals]] does not change the source (step 1 of [[ref:sec-internalset]]): Get then returns the value the source already had, for example `+0` after `-0` was written to a StrictEquals source holding `+0` ([[ref:reactivity.equality.signed-zero]]).

## Deriveds {#sec-reactivity-derived-records}

A **derived** is a record with the fields of a source plus:

| Field | Value |
|---|---|
| [[Fn]] | the function that computes the value |
| [[Deps]] | a List of (signal, version) pairs: what the last evaluation read, in order of first read; or empty if it never ran |
| [[Status]] | `clean`, `maybe-dirty` or `dirty` |
| [[Connected]] | Boolean: whether the derived is in the [[Reactions]] of its dependencies |
| [[Owner]] | the effect that was ActiveEffect when the derived was created, or null |
| [[OwnedEffects]] | a List of effects created while it was evaluated |
| [[HasRun]] | Boolean |
| [[AbortController]] | an AbortController or null ([[ref:sec-reactivity-abort-signal]]) |

A derived that has never been evaluated has [[Value]] set to an internal *uninitialized* marker that user code never observes, except that reading a prop of a destroyed component is implementation-defined ([[ref:sec-writepropreference]]).

### CreateDerived ( fn [ , equals ] ) {#sec-createderived}

```algorithm
CreateDerived(fn, equals)
1. If equals is not present, set equals to StrictEquals.
2. Let derived be a new derived with [[Value]] uninitialized, [[Version]] 0, [[Equals]] equals, [[Reactions]] a new empty List,
   [[IsError]] false, [[Fn]] fn, [[Deps]] a new empty List, [[Status]] `dirty`, [[Connected]] false,
   [[Owner]] ActiveEffect, [[OwnedEffects]] a new empty List, [[HasRun]] false, [[AbortController]] null.
3. If ActiveReaction is not null, experimental async mode is off, and ActiveReaction is a derived or is running, append derived to the owned sources of the running reaction (see [[ref:sec-reactivity-owned-sources]]).
4. Return derived.
```

Creating a derived never calls fn ([[ref:reactivity.derived.lazy]]).

## Reactions {#sec-reactivity-reactions}

A reaction (a derived or an effect, [[ref:sec-reactivity-effect-records]]) has the fields [[Fn]], [[Deps]] and [[Status]]. Its status means:

- `clean`: none of its dependencies has changed since it last ran;
- `dirty`: a dependency that it read directly has changed, so it must run again;
- `maybe-dirty`: a derived it depends on may have changed; whether the reaction must run again is decided by IsDirty ([[ref:sec-isdirty]]), which evaluates the derived dependencies and compares versions.

A derived that is not connected ([[ref:sec-reactivity-connection]]) is not reached by MarkReactions; after evaluation its status is `maybe-dirty` (if it has dependencies) so that every read checks the versions of its dependencies.
