---
id: sec-legacy-lifecycle
title: beforeUpdate and afterUpdate
---

`beforeUpdate(fn)` and `afterUpdate(fn)` are exported by the `svelte` module. They register callbacks that run before and after the component updates. They are deprecated: in runes mode `$effect.pre` and `$effect` replace them, and calling them during the initialization of a runes-mode component is an error ([[ref:sec-beforeupdate-afterupdate]]).

## Registration {#sec-legacy-lifecycle-registration}

```algorithm
beforeUpdate(fn)   (afterUpdate(fn) is identical, with list [[AfterUpdate]])
1. Let context be CurrentComponentContext().
2. If context is null, throw a runtime error with code lifecycle_outside_component.
3. If context belongs to a component in runes mode, throw a runtime error with code lifecycle_legacy_only.
4. Append fn to context.[[BeforeUpdate]].
```

## Runtime semantics: client {#sec-legacy-lifecycle-client}

At the end of the initialization of a legacy component instance whose context has callbacks registered with `beforeUpdate`, `afterUpdate` or `onMount` (after the instance script and its reactive statements, [[ref:sec-legacy-reactive-client]], and before the template is instantiated), the runtime creates, in this order:

1. if [[BeforeUpdate]] is not empty, an effect of kind `pre` ([[ref:sec-createeffect]]) that reads the **update signals** of the component and then calls every function of [[BeforeUpdate]] in order;
2. an effect of kind `user` that calls the `onMount` callbacks ([[ref:sec-onmount]]);
3. if [[AfterUpdate]] is not empty, an effect of kind `user` that reads the update signals and then calls every function of [[AfterUpdate]] in order.

The two `user` effects are created with CreateUserEffect ([[ref:sec-createusereffect]]), so they are deferred effects of the instance: they are created at the end of its initialization, after the effects of its template (step 4.c of [[ref:sec-instantiatecomponent]]), in this order.

An `onMount` callback that is registered while the template is created ([[ref:lifecycle.during-init]]) is called by the effect of step 2, after the callbacks registered before it. If no lifecycle callback was registered when the instance script ended, that effect is created when the first such callback is registered.

The `pre` effect runs as soon as it is created, synchronously, during the instantiation of the component (so during `mount` or `hydrate`, or during the instantiation of the parent's template for a child component). The `user` effects run at the next flush, after the template has been created; the effects of a child component run before those of its parent.

The **update signals** of a legacy component instance, at the time one of these effects runs, are the sources that the instance has created so far for its legacy state bindings, its implicitly declared reactive bindings ([[ref:sec-legacy-state]]) and its store subscriptions ([[ref:sec-store-subscriptions]]), the deriveds of its declared props that the parent did not bind (step 6 of [[ref:sec-createlegacyprop]]), which an assignment by the component itself changes, and the signals that ReadNestedState of its props object reads (the value of every prop, and the state nested in it, [[ref:sec-readnestedstate]]). Imports are not among them ([[ref:legacy.state.import-mutation]]). A store subscription whose source is first created by the template (after the first run of the `pre` effect) is therefore not a dependency of the `beforeUpdate` effect until that effect runs again for another reason.

In an immutable component ([[ref:sec-legacy-immutable]]), the deriveds of the props and the signals that ReadNestedState reads are not update signals. The two effects instead read one derived, which they share. Each evaluation of this derived compares the value of every prop with its value at the previous evaluation, and changes the derived if one of them is not StrictEquals to the previous one ([[ref:sec-strictequals]]); a prop that the parent no longer passes has the value undefined. As for every derived, the evaluation takes place when one of the two effects is about to run or is checked ([[ref:sec-isdirty]]), not when a prop changes. A change that is undone before any evaluation therefore runs no callback by itself (a callback that reads the prop depends on it in addition, like the function of any effect). A change that the `beforeUpdate` callbacks have seen, and that is undone before the `afterUpdate` callbacks run, runs both lists: the `afterUpdate` callbacks run although the props are those of their own previous run, and the `beforeUpdate` callbacks run again.

When a signal changes that the value of an attribute of the component element reads, and the value is the same primitive value as before (for example `p={x < 3 ? x : 3}` when `x` changes from 3 to 4), whether the change runs the callbacks of the child is implementation-defined (Annex E), unless the value of the attribute is a single identifier or member expression: then the signal is an update signal of the child, and the callbacks run.

> NOTE: In the reference implementation (svelte 5.59.2), the comparison of an immutable component visits only the props that the parent passes at that time. When a property disappears from a spread attribute (`<Child {...o} />` after `o = {}`), the prop becomes undefined and the template is updated, but the callbacks do not run. This is a defect ([[ref:sec-annex-f-lifecycle-immutable-spread]]); the test `91-legacy/lifecycle-immutable-spread-removed` is an expected failure.

> NOTE: In the reference implementation (svelte 5.59.2), an assignment by the component to its own prop runs no callback if the parent did not bind the prop, although the template is updated. This is a defect ([[ref:sec-annex-f-lifecycle-own-prop]]): the callbacks ran in Svelte 4 and up to svelte 5.34.9. The tests `91-legacy/lifecycle-own-prop-assignment` and `91-legacy/lifecycle-own-prop-mutation` are expected failures.

Like every effect, these effects do not run again because of writes that they make themselves ([[ref:sec-legacy-lifecycle-self-write]]).

- [[req:legacy.lifecycle.before-update]] A `beforeUpdate` callback MUST run once synchronously during the instantiation of the component, after its reactive statements have run and before its template is created (so before `mount` returns), and then before the DOM of the component is updated for each change of its update signals.
- [[req:legacy.lifecycle.after-update]] An `afterUpdate` callback MUST run once after the `onMount` callbacks, and then after the DOM of the component has been updated for each change of its update signals.
- [[req:legacy.lifecycle.order]] At initialization the order MUST be: the instance script, the reactive statements, the `beforeUpdate` callbacks (synchronously, during instantiation), then, at the next flush, the `onMount` callbacks and the `afterUpdate` callbacks.
- [[req:legacy.lifecycle.reactive-before]] In each flush, the reactive statements of a component that need to run MUST run before its `beforeUpdate` callbacks.
- [[req:legacy.lifecycle.nesting]] For a legacy parent with a legacy child, at initialization the order MUST be: the parent's reactive statements and `beforeUpdate` callbacks; the child's instance script, reactive statements and `beforeUpdate` callbacks; then, at the flush, the child's `onMount` and `afterUpdate` callbacks, and then the parent's `onMount` and `afterUpdate` callbacks. When a change affects both, the order of an update MUST be: the parent's reactive statements and `beforeUpdate` callbacks, the child's reactive statements and `beforeUpdate` callbacks, the child's `afterUpdate` callbacks, the parent's `afterUpdate` callbacks.
- [[req:legacy.lifecycle.triggers]] The callbacks MUST run again when legacy state of the component or one of its props changes, whether the parent passes a new value for the prop or the component assigns the prop itself, and MUST NOT run when a variable that is not legacy state is assigned.
- [[req:legacy.lifecycle.store]] An `afterUpdate` callback MUST run again when the value of a store subscription of the component changes. A `beforeUpdate` callback MUST run again for such a change only if the subscription existed when the `beforeUpdate` callbacks last ran (for a subscription first read by the template, not until the callbacks have run again for another change).
- [[req:legacy.lifecycle.update-signals]] The update signals MUST be those that exist when the callbacks run, as defined above.
- [[req:legacy.lifecycle.immutable-props]] In an immutable component, a mutation by the parent of an object passed as a prop MUST NOT run the `beforeUpdate` and `afterUpdate` callbacks of the child; passing a different value MUST run them, and so MUST no longer passing a prop whose value was not undefined. In a component that is not immutable, a different object MUST run them, and so MUST a mutation by a parent that is not immutable; a mutation by an immutable parent invalidates nothing ([[ref:legacy.immutable.equality]]) and MUST NOT run them.

### Writes made by the callbacks {#sec-legacy-lifecycle-self-write}

- [[req:legacy.lifecycle.self-write]] A write to legacy state made by a `beforeUpdate` or `afterUpdate` callback MUST NOT by itself cause the callbacks of the same list to run again in the same flush; they run again only if other code that runs because of the write, such as a reactive statement that depends on the written binding, then changes an update signal. The template is updated with the written value, and a write made by an `afterUpdate` callback to an update signal causes the `beforeUpdate` callbacks to run once more (and the template to be updated) before the flush ends; the `afterUpdate` callbacks do not run again because of their own write alone. One case is excepted: when an effect that ran earlier in the same batch ([[ref:sec-processbatch]]) has already changed an update signal of the component, so that its `afterUpdate` callbacks are to be checked again in the next batch, whether their own write to an update signal then makes them run once more is implementation-defined (Annex E).

Step 3 of the registration algorithm is required by [[ref:lifecycle.legacy-only]].

## Runtime semantics: server {#sec-legacy-lifecycle-server}

- [[req:legacy.lifecycle.server]] During server rendering, `beforeUpdate` and `afterUpdate` MUST do nothing: their callbacks are never called.
