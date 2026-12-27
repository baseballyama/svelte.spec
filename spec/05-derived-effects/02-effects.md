---
id: sec-effects
title: Effects
---

The runes `$effect` and `$effect.pre` create effects: functions that run after (respectively before) the DOM is updated, and that re-run when the reactive values they read change. Effects only run on the client.

## Syntax {#sec-effects-syntax}

An effect rune call has no grammar of its own; it is an ECMAScript `CallExpression` matched by `@Program` ([[ref:sec-runes]]). The single argument of `$effect(fn)` or `$effect.pre(fn)` is the **effect function**.

## Static semantics: early errors {#sec-effects-early-errors}

The rules of [[ref:sec-runes-early-errors]] apply. In addition:

- [[req:effect.placement]] It is a compile error with code `effect_invalid_placement` if a rune call of `$effect` or `$effect.pre` is not the expression of an `ExpressionStatement`. For example `const x = $effect(fn)`, `return $effect(fn)`, `f($effect.pre(fn))` and `(0, $effect(fn))` are rejected, while `$effect(fn);` is accepted anywhere a statement may appear: at the top level of a script, in nested functions and blocks, and inside the function of another effect.
- [[req:effect.placement.ts]] When the component is parsed as TypeScript, a non-null assertion, a `satisfies` expression, an `as` expression or an angle-bracket type assertion around a rune call of `$effect` or `$effect.pre` is ignored when determining whether the call is the expression of an `ExpressionStatement` ([[ref:ts.erase.static]]): `$effect(fn)!;` and `($effect(fn) satisfies any);` are accepted, and `const x = $effect(fn) as any;` is rejected.
- [[req:effect.arguments]] It is a compile error with code `rune_invalid_arguments_length` if a rune call of `$effect` or `$effect.pre` does not have exactly one argument.

> NOTE: `$effect.root`, `$effect.tracking` and `$effect.pending` have no placement restriction: they are ordinary expressions ([[ref:sec-effect-root]], [[ref:sec-effect-tracking]], [[ref:sec-effect-pending]]).

## Runtime semantics: client {#sec-effects-runtime-client}

Evaluating `$effect(fn)` evaluates `fn` and performs `CreateUserEffect(fn)`; the value of the call expression is `undefined`. Evaluating `$effect.pre(fn)` evaluates `fn` and performs `CreatePreEffect(fn)`.

- [[req:effect.not-callable]] Outside development mode, the value of `fn` is not checked when the rune call is evaluated: a `$effect` call whose argument is neither callable nor `null` MUST NOT throw. When the effect runs, Call in step 6 of UpdateReaction ([[ref:sec-updatereaction]]) throws a `TypeError`, which is handled as any exception of an effect function.

In development mode, whether the `TypeError` is thrown by the rune call or when the effect runs, and, in every mode, whether `null` as the argument causes a `TypeError` or has no effect, is implementation-defined (Annex E).

### ValidateEffectCreation ( rune ) {#sec-validateeffectcreation}

```algorithm
ValidateEffectCreation(rune)
1. If the current effect is null, then
   a. If the active reaction is null, throw a runtime error with code effect_orphan.
   b. Throw a runtime error with code effect_in_unowned_derived.
2. If a teardown function is being called (InTeardown is true, [[ref:sec-runteardown]]), throw a runtime error with code effect_in_teardown.
3. Return unused.
```

- [[req:effect.orphan]] Calling `$effect` or `$effect.pre` when there is no current effect and no active reaction (for example in an event handler, a timer callback, or a function of a Svelte module called outside any effect) MUST throw a runtime error with code `effect_orphan`.
- [[req:effect.unowned-derived]] Calling `$effect` or `$effect.pre` during the evaluation of a derived whose owner is null MUST throw a runtime error with code `effect_in_unowned_derived`.
- [[req:effect.in-teardown]] Calling `$effect` or `$effect.pre` while a teardown function is being called, when there is a current effect, MUST throw a runtime error with code `effect_in_teardown`, except for a teardown function that is called because the derived that owns its effect is disconnected ([[ref:sec-suspendownedeffects]]), which creates the effect.

> NOTE: A teardown function called during a flush (because its effect re-runs or is destroyed by a block) has a current effect, so creating an effect there throws `effect_in_teardown`. A teardown function called outside a flush, for example when an effect root is destroyed from an event handler or when a component is destroyed by `unmount`, may run with no current effect and no active reaction; creating an effect there throws `effect_orphan` (step 1 of `ValidateEffectCreation` is checked first).

> NOTE: Component initialization runs with the effect that contains the component element (a block, branch or root effect, [[ref:sec-instantiatecomponent]]) as the current effect, so effects created while a component is being initialized (including in functions and class constructors called during initialization) are children of that component. `$effect.root` ([[ref:sec-effect-root]]) creates effects outside this structure.

### CreateUserEffect ( fn ) {#sec-createusereffect}

```algorithm
CreateUserEffect(fn)
1. Perform ? ValidateEffectCreation("$effect").
2. Let ctx be CurrentComponentContext().
3. If the active reaction is null, ctx is not null, the initialization of ctx has not finished, and the current effect is the effect that was current when InstantiateComponent was called for ctx ([[ref:sec-instantiatecomponent]]; the block, branch or root effect that contains the component element, or the root effect of `mount`), then
   a. Append fn to the deferred effects of ctx.
   b. Return unused.
4. Perform CreateEffect(user, fn) ([[ref:sec-createeffect]]). The new effect is a child of the current effect; step 4 of CreateEffect adds it to the user effects collected by the flush in progress, or schedules it.
5. Return unused.
```

When the initialization of a component instance finishes (after its instance script and its template have been evaluated, see `InstantiateComponent`), `CreateEffect(user, f)` is performed for each function `f` of its deferred effects, in order, as children of the effect that was current when InstantiateComponent was called. They are therefore placed after every effect created by the component's template, including the effects of its child components.

### CreatePreEffect ( fn ) {#sec-createpreeffect}

```algorithm
CreatePreEffect(fn)
1. Perform ? ValidateEffectCreation("$effect.pre").
2. Perform CreateEffect(pre, fn) ([[ref:sec-createeffect]]). The new effect is a child of the current effect, and step 5 of CreateEffect runs it.
3. Return unused.
```

An effect of kind `pre` is executed immediately when it is created, and thereafter in the same phase of a flush as the template updates (effects of kind `render` and `block`).

### Running and destroying effects {#sec-effects-destroy}

An effect created by `$effect` or `$effect.pre` runs by RunEffect ([[ref:sec-runeffect]]): its children are destroyed (an effect of kind `root` is detached instead), its teardown function is called (RunTeardown, [[ref:sec-runteardown]]), and its function is called with the effect as the current effect and the active reaction (UpdateReaction, [[ref:sec-updatereaction]]); the value it returns becomes its teardown function if it is callable. An exception of the function or of a teardown function is propagated to the nearest error boundary ([[ref:sec-handleerror]], [[ref:sec-invokeerrorboundary]]). Destroying an effect (DestroyEffect, [[ref:sec-destroyeffect]]) destroys its children in order, removes its dependencies, calls its teardown function, and marks it destroyed. A destroyed effect never runs again.

### Requirements {#sec-effects-requirements}

**Timing.**

- [[req:effect.timing.mount]] The effect function of a top-level `$effect` of a component MUST NOT run during the initialization of the component nor during `mount` or `hydrate`; it runs during the next flush, after the DOM of the component has been inserted into the document. Effects of content created during a flush (for example a newly rendered `{#if}` branch) run in that same flush, after the content is in the document.
- [[req:effect.timing.update]] When an effect re-runs because of changes, the DOM updates caused by the same changes MUST have been applied before the effect function is called. This covers the changes made before the round of the flush in which the effect runs ([[ref:sec-effect-ordering]]). It does not cover a write made during phase 1 of this round, for example by a `$effect.pre` function, after the traversal has passed the affected DOM update ([[ref:reactivity.effect.invalidated-during-traversal]]), nor a write that the function or the teardown function of a user effect makes during phase 2 of this round ([[ref:effect.order.rounds]]): their DOM updates are applied in the next round, although an effect of this round can already see the written value ([[ref:effect.order.rounds.observed-write]]).
- [[req:effect.timing.microtask]] Writing to a dependency of an effect MUST NOT run the effect synchronously. The effect re-runs in a flush that the implementation schedules in a microtask, or earlier if `flushSync()` is called.
- [[req:effect.batching]] Several writes to dependencies of an effect performed before a flush MUST cause at most one re-run of the effect in that flush; the effect observes the last values written. Writes that effects and teardown functions make during the flush can cause further re-runs ([[ref:effect.self-invalidation]], [[ref:effect.order.rounds]]).

**Dependencies.**

- [[req:effect.deps.sync]] The dependencies of an effect are the reactive values read synchronously by its most recent run, including reads performed by functions that the effect function calls. Values read after an `await`, or in callbacks that run later (timers, promise reactions, event handlers registered by the effect), are not dependencies. Values read by a teardown function (RunTeardown sets the active reaction to null, [[ref:sec-runteardown]]) are not dependencies of the effect, nor of any other effect.
- [[req:effect.deps.dynamic]] A value that was read by an earlier run of an effect but not by its most recent run MUST NOT be a dependency of the effect.
- [[req:effect.deps.untrack]] Values read inside `Untrack(fn)` during a run of an effect MUST NOT be dependencies of the effect.
- [[req:effect.deps.granularity]] An effect depends on each individual source it reads. Reading a variable that holds a state proxy depends only on the variable, not on the properties of the proxy; reading a property depends on that property. A derived that evaluates to a new object is a change ([[ref:derived.equality]]).

**Teardown.**

- [[req:effect.teardown.rerun]] If the previous run of an effect returned a function, that function MUST be called immediately before the next run of the effect function.
- [[req:effect.teardown.destroy]] If the last run of an effect returned a function, that function MUST be called when the effect is destroyed: when its parent effect re-runs or is destroyed, when the component that contains it is destroyed (for example by an `{#if}` block or by `unmount`), or when its effect root is destroyed.
- [[req:effect.teardown.non-function]] A return value of the effect function that is not callable (for example `undefined`, a number, or the promise returned by an `async` function) MUST be ignored.
- [[req:effect.teardown.this]] A teardown function MUST be called with `this` set to `null` and no arguments.
- [[req:effect.teardown.order]] When an effect re-runs or is destroyed, the effects it created during its previous run, other than effect roots ([[ref:effect.root.independent]]), MUST be destroyed (and their teardown functions called) before its own teardown function is called. Sibling effects are destroyed in the order in which they were created.
- [[req:effect.teardown.values]] When a teardown function is called during a flush, because its effect re-runs or is destroyed as a consequence of writes, the state and deriveds it reads MUST have the values they had before those writes. The exceptions are: a write made by a teardown function is visible ([[ref:effect.teardown.write]]), and, while the user effects of a round run, a source that a user effect has written since they started has the value it had when they started, which can be a value written by the writes that caused the flush ([[ref:reactivity.inv.teardown-view]]). When an effect calls `flushSync()` during the flush, and for the teardown functions that an eager re-run of a block calls ([[ref:reactivity.effect.eager-block]]), [[ref:reactivity.inv.teardown-view]] specifies which writes are visible. Writes made in earlier flushes, and writes made in an earlier round of the same flush before the last run of the effect, are not undone: the teardown sees their values ([[ref:sec-teardown-view]] defines the values precisely).
- [[req:effect.teardown.write]] A write performed by a teardown function called during a flush MUST take effect: teardown functions called after it in the same flush, and all code that runs after the flush, observe the written value, unless the source is written again. A value written by a teardown function replaces the value that was written before the flush, even when the teardown computed it from the earlier value it observed ([[ref:effect.teardown.values]]).

**Nesting.**

- [[req:effect.nested.rerun]] An effect created during the run of another effect is a child of it. When the parent re-runs, the child is destroyed, unless it is an effect root ([[ref:effect.root.independent]]), and the parent's new run creates new children.
- [[req:effect.nested.destroy]] When an effect is destroyed, all its descendants are destroyed, except the effect roots among them and the descendants of those roots ([[ref:effect.root.independent]]). A destroyed effect MUST NOT run again, even if one of its dependencies was written in the same flush in which it is destroyed.
- [[req:effect.class]] An effect created by a function or a class constructor called during the initialization of a component is a child of that component and is destroyed with it.

**Self-invalidation.**

- [[req:effect.self-invalidation]] If an effect writes to a value that it depends on, so that the value changes, the effect MUST be scheduled to run again; it re-runs in the same flush. An effect that writes values without reading them (or only reads them inside `Untrack`) is not re-run by its own writes.
- [[req:effect.update-depth]] If a flush keeps scheduling effects without settling, the implementation MUST stop and throw a runtime error with code `effect_update_depth_exceeded` (propagated to the nearest error boundary, if any). When an error boundary handles the error and the flush still does not settle, for example because each round creates the boundary again, the flush MUST end by throwing the error itself ([[ref:batch.depth-exceeded]]). The numbers of iterations after which this happens are implementation-defined.

**`$effect.pre`.**

- [[req:effect.pre.init]] A `$effect.pre` called during the initialization of a component MUST run its effect function synchronously, before the call returns (and therefore before the template of the component has been created).
- [[req:effect.pre.immediate]] A `$effect.pre` called at any other time when it does not throw (inside the function of another effect while it runs during a flush, or inside the function of a `$effect.root` called from an event handler) MUST also run its effect function synchronously, before the call returns (step 2 of `CreatePreEffect`). A `$effect.pre` nested in another `$effect.pre`, or in a `$effect`, therefore runs in the middle of the outer effect function. The nested `$effect.pre` is a child of the outer effect: when both depend on a changed value, the existing nested `$effect.pre` runs in the first phase of the round ([[ref:sec-effect-ordering]]), before the outer `$effect` re-runs, destroys it and creates a new one, which runs immediately.
- [[req:effect.pre.timing]] When a dependency of a `$effect.pre` changes, its effect function MUST run in the next flush, before the template updates of the same component that follow it in tree order, and before the `$effect` functions of the same round of that flush ([[ref:sec-effect-ordering]]). If a `$effect` function makes the change during a flush, this holds for the next round of that flush. It does not hold for a write made during phase 1 of a round after the traversal has passed the `$effect.pre`, for example by a later `$effect.pre`: the function then runs in the next round of the same flush, after the template updates that the traversal applied and after the `$effect` functions of the current round ([[ref:reactivity.effect.invalidated-during-traversal]]). Nor does it hold for a write that the function itself makes ([[ref:reactivity.set.self-invalidation]]).
- [[req:effect.pre.like-effect]] Apart from its timing, `$effect.pre` MUST behave as `$effect`: it tracks the same dependencies, its teardown function is called before it re-runs and when it is destroyed, and it may create nested effects.

## Effect ordering {#sec-effect-ordering}

Within one flush ([[ref:sec-reactivity]]), the effects of the effect tree are processed in one or more **rounds**. Each round has two phases:

1. The tree is traversed in tree order. Every dirty effect of kind `pre`, `render` or `block` that is reached is executed with RunEffect immediately (so its children, if it creates new ones, are then traversed). Every dirty effect of kind `user` that is reached is collected. Children of an effect that is inert are not traversed.
2. The collected user effects are executed with RunEffect, in the order in which they were collected, skipping those that have been destroyed or have become inert since. User effects created during this phase are scheduled and executed in a later round of the same flush.

An effect is collected at most once in a round.

If effects were scheduled during these phases (for example because a user effect wrote to a dependency of another effect, or created a new user effect), the flush performs another round, until no effect is scheduled ([[ref:effect.update-depth]]).

- [[req:effect.order.rounds]] User effects created during phase 2 of a round of a flush, and effects invalidated by writes in user effects, MUST run in a later round of the same flush (before `flushSync()` returns), after all user effects of the current round. This does not cover a user effect that is already among the effects of the current round and has not run yet, which includes an effect that observed a write of the previous round ([[ref:effect.order.rounds.observed-write]]): it runs in the current round. An effect invalidated during phase 1 runs in the same round if its phase has not reached it.
- [[req:effect.order.rounds.observed-write]] A user effect that depends on a value written by an earlier user effect of the same round, and that runs after that write in the same round, observes the written value; it MUST NOT be run again in a later round because of that write.
- [[req:effect.order.siblings]] User effects that existed before a round of a flush and run in it MUST run in tree order, regardless of the order in which their dependencies were written; a user effect that is created during the round takes the place at which it is created ([[ref:reactivity.effect.order-update]]). In particular sibling effects of one component run in the order in which they were created, and an effect created by an earlier `$effect.pre` runs before one created by a later part of the template. A user effect created by another user effect runs in a later round, after the later siblings of its parent ([[ref:effect.order.rounds]]).
- [[req:effect.order.component]] The top-level `$effect`s of a component MUST run after the `$effect`s of the components rendered by its template, on mount and on later flushes (see [[ref:sec-createusereffect]]). Only the effects deferred by step 3 of `CreateUserEffect` are placed after the child components: a `$effect` created during initialization inside the function of a `$effect.root` or of a `$effect.pre` is created immediately, and runs before the effects of the child components and before the top-level `$effect`s of the component.
- [[req:effect.order.pre-before-user]] In each round of a flush, every `$effect.pre` function that the traversal of the round runs ([[ref:sec-traverseeffecttree]]) MUST run before every `$effect` function of the round; `$effect.pre` functions run in tree order. A `$effect.pre` created while a `$effect` function runs is not run by the traversal: it runs during that function ([[ref:effect.pre.immediate]]). A `$effect.pre` invalidated by a `$effect` function runs in a later round of the same flush, after the `$effect` functions of the earlier round.

> NOTE: Because a component's template effects are created after the child components that appear before them, the relative order of a child component's `$effect.pre` and the updates of the parent's template is a consequence of tree order. The documentation states that "DOM of parent components may already be updated"; the exact interleaving is implementation-defined ([[ref:sec-annex-e-05-derived-effects]]).

> NOTE: When `experimental.async` is enabled, template effects and `$effect.pre` effects are collected during the traversal and run after it, before user effects ([[ref:sec-async]]).

## Runtime semantics: server {#sec-effects-runtime-server}

- [[req:effect.server]] During server rendering, `$effect` and `$effect.pre` MUST NOT call their effect function, and their teardown functions are never called. `$effect.tracking()` evaluates to `false` ([[ref:sec-effect-tracking]]), and the function passed to `$effect.root` is not called ([[ref:sec-effect-root]]).
- [[req:effect.server.arguments]] On the server, the argument expression of a rune call of `$effect`, `$effect.pre` or `$effect.root` MUST NOT be evaluated, whether the call is an expression statement or part of a larger expression (for example `const stop = $effect.root(make())`). This is an observable difference from the client, which evaluates the argument.

## Runtime semantics: hydration {#sec-effects-runtime-hydration}

When a component is hydrated, effects run as if the component had been mounted by the client: top-level `$effect` functions run in the first flush after `hydrate`, when the hydrated DOM is in place, and `$effect.pre` functions run during initialization.
