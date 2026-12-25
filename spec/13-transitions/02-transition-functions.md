---
id: sec-transition-functions
title: Transition functions
---

A transition function is an ordinary JavaScript function. The implementation calls it with the target, the parameters and an options object, and it returns a transition configuration, or a function that returns one.

```ts
type TransitionFunction = (
	node: Element,
	params: any,
	options: { direction: 'in' | 'out' | 'both' }
) => TransitionConfig | ((options: { direction: 'in' | 'out' }) => TransitionConfig);
```

## Transition configurations {#sec-transition-configuration}

A transition configuration is any ECMAScript value. When the implementation runs a transition with a configuration *config* ([[ref:sec-runtransition]]), it reads the following properties of *config*, using the default when *config* is `undefined` or `null` or when the property's value is `undefined`:

| Property | Default | Meaning |
|---|---|---|
| `delay` | `0` | Milliseconds to wait before the transition starts. |
| `duration` | `0` | Milliseconds that a full transition (from progress 0 to 1 or from 1 to 0) lasts. |
| `easing` | the identity function | A function from the linear time fraction (0 to 1) to the progress fraction. |
| `css` | absent | A function `(t, u) => string` returning CSS declarations for progress `t`. |
| `tick` | absent | A function `(t, u) => void` called on every animation frame while the transition runs. |

- [[req:transition.config.defaults]] A configuration that is `undefined`, `null`, or an object without any of these properties MUST describe a transition with no delay, no duration, no CSS and no `tick` function: it starts and finishes immediately ([[ref:transition.run.zero]]).

`css` and `tick` are used when their values are truthy; `delay` and `duration` are used as numbers. The behavior when `css`, `tick` or `easing` is truthy but not callable, or when `delay` or `duration` is not a non-negative finite number, is implementation-defined (Annex E).

> NOTE: The same configuration format is returned by animation functions ([[ref:sec-animate-directive]]) and by the built-in functions of [[ref:sec-stdlib-motion]].

## The transition manager {#sec-transition-manager}

Each transition directive of an element created on the client has a **transition manager**, a Record with the fields:

| Field | Value |
|---|---|
| `[[Element]]` | The target. |
| `[[Directive]]` | The transition directive. |
| `[[Intro]]` | true for `transition:` and `in:` directives, false for `out:`. |
| `[[Outro]]` | true for `transition:` and `out:` directives, false for `in:`. |
| `[[Global]]` | true if the directive is global ([[ref:transition.modifier.global]]). |
| `[[Config]]` | The configuration obtained from the transition function, or empty. |
| `[[IntroRun]]`, `[[OutroRun]]` | The transition runs ([[ref:sec-transition-run-record]]) of the latest intro and outro, or empty. |
| `[[InitialInert]]` | The value of the target's `inert` property when the manager was created. |

### CreateTransitionManager ( directive, element ) {#sec-createtransitionmanager}

```algorithm
CreateTransitionManager(directive, element)
1. Let manager be a new transition manager with [[Element]] element, [[Directive]] directive, [[Intro]] and [[Outro]] given by the kind of directive, [[Global]] true if directive is global and false otherwise, [[Config]] empty, [[IntroRun]] empty, [[OutroRun]] empty, and [[InitialInert]] the result of Get(element, "inert").
2. Associate manager with the content that element belongs to ([[ref:sec-transition-scopes]]).
3. If manager.[[Intro]] is true, perform MaybeScheduleIntro(manager) ([[ref:sec-maybescheduleintro]]).
4. Return manager.
```

### GetTransitionConfiguration ( manager ) {#sec-gettransitionconfiguration}

```algorithm
GetTransitionConfiguration(manager)
1. If manager.[[Config]] is not empty, return manager.[[Config]].
2. Let direction be "both" if manager.[[Intro]] and manager.[[Outro]] are both true, "in" if only manager.[[Intro]] is true, and "out" otherwise.
3. Perform the following steps with no active reaction and no active effect ([[ref:sec-reactivity-agent-state]]):
   a. Let fn be ? Evaluate(the function reference of manager.[[Directive]]).
   b. If manager.[[Directive]] has a parameters expression, let params be ? Evaluate(that expression); otherwise let params be undefined.
   c. If params is undefined or null, set params to OrdinaryObjectCreate(%Object.prototype%).
   d. Let options be OrdinaryObjectCreate(%Object.prototype%) with the data property "direction" set to direction.
   e. Let config be ? Call(fn, undefined, « manager.[[Element]], params, options »).
4. Set manager.[[Config]] to config.
5. Return config.
```

- [[req:transition.fn.arguments]] A transition function MUST be called with three arguments: the target element, the value of the parameters expression, and an object whose `direction` property is `"both"` for a `transition:` directive, `"in"` for an `in:` directive and `"out"` for an `out:` directive.
- [[req:transition.fn.params-default]] When the directive has no parameters expression, or its value is `undefined` or `null`, the second argument MUST be a new empty object.
- [[req:transition.fn.untracked]] The function reference, the parameters expression and the transition function MUST be evaluated with no active reaction and no active effect: signals read by them do not become dependencies of any reaction, and `$effect.tracking()` returns false inside them.
- [[req:transition.fn.error]] When GetTransitionConfiguration throws an exception (because evaluating the function reference or the parameters expression, or calling the transition function, throws), the exception MUST be handled as an exception of the reactivity model ([[ref:sec-invokeerrorboundary]]): for an intro of newly created content, it is passed to the nearest error boundary that encloses the target; for an outro, and for an intro of content that is selected again while it is being removed, it is thrown by the update of the construct that removes the content or selects it again, and is passed to the nearest error boundary that encloses that construct.
- [[req:transition.fn.timing]] The transition function of an intro MUST be called during the flush that inserts the target into the document ([[ref:sec-flush]]), after the target has been inserted; the transition function of an outro MUST be called during the flush that removes the content containing the target, while the target is still in the document. A transition function is not called before a transition of its directive is requested; in particular it is not called for an element that is created and removed without any of its transitions playing.

### Reuse of the configuration {#sec-transition-config-reuse}

[[Config]] caches the configuration while a transition is in progress, so that a reversed transition continues with the same configuration. It is reset to empty in these cases:

1. when an intro finishes ([[ref:sec-transitionin]]);
2. when an outro is requested from a manager whose [[Outro]] is false ([[ref:sec-transitionout]]).

- [[req:transition.fn.reuse]] When a transition of a bidirectional directive is reversed before it has finished ([[ref:sec-transition-reversal]]), the reversed transition MUST use the configuration obtained when the first of them was requested; the transition function is not called again and the parameters expression is not evaluated again.
- [[req:transition.fn.fresh]] When an intro has finished, the next transition of the same manager MUST obtain a new configuration: the function reference and the parameters expression are evaluated again and the transition function is called again.

> NOTE: An `out:` manager whose outro is aborted keeps its configuration. Whether a later outro of the same element calls the transition function again is implementation-defined (Annex E). It is also implementation-defined whether a configuration that is `undefined` or `null` is kept: this matters when the content is selected again after an outro with such a configuration has finished, while the content still waits for other outros.

## Deferred transitions {#sec-transition-deferred}

A transition function may return a function instead of a transition configuration. Such a **deferred configuration** is called when a transition run starts ([[ref:sec-runtransition]]):

- [[req:transition.fn.deferred]] When the configuration is callable, the implementation MUST call it, in a microtask after the transition is requested (and before the `flushSync()` that requested it returns, [[ref:sec-flush]]), with a single argument: an object whose `direction` property is `"in"` for an intro and `"out"` for an outro (never `"both"`). The value it returns is used as the configuration of that run. It is not called when the run is aborted before the microtask, for example because the target is destroyed in the same flush (step 2.b of [[ref:sec-runtransition]]).
- [[req:transition.fn.deferred-each-run]] A deferred configuration MUST be called once per transition run that is not aborted before the microtask ([[ref:transition.fn.deferred]]): when a bidirectional transition is reversed, the transition function is not called again ([[ref:transition.fn.reuse]]) but the deferred configuration is called again with the new direction.

Deferred configurations let several transitions that are requested in the same flush coordinate, for example to animate an element from the position of another element that is being removed ([[ref:sec-stdlib-motion]], `crossfade`).
