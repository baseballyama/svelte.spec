---
id: sec-async-script
title: Top-level await in the instance script
---

In async mode, the instance script of a component may contain suspending await expressions at its top level, including `$derived` declarations with `await` ([[ref:sec-async-derived]]). Such a script is evaluated in *steps*.

## Static semantics: script steps {#sec-async-script-steps}

If the instance script contains a top-level suspending await expression or an async derived, the compiler splits the top-level statements into an ordered list of steps. A new step begins at each top-level statement that contains a suspending await expression. The statements before the first such statement, and the template, are not part of any step. Template nodes that read a binding declared or assigned in a step depend on that step. Whether template nodes also depend on a step because it contains a call that could change the value of a binding that they read, for example a call with the binding as an argument, is implementation-defined (Annex E).

> NOTE: How statements are grouped into steps is not observable beyond the ordering rules below, and is implementation-defined.

## Runtime semantics: client {#sec-async-script-runtime}

### RunScriptSteps ( steps ) {#sec-runscriptsteps}

```algorithm
RunScriptSteps(steps)
1. Let context be the current component context, effect and batch.
2. Let previous be a promise for the completion of steps[0], started synchronously.
3. For each subsequent step s of steps, do
   a. Let previous be the promise that, when the preceding step's promise fulfills and the
      component has not been destroyed, restores context and evaluates s.
4. If any step throws or its promise rejects, the remaining steps are not evaluated, and the
   error is passed to the nearest error boundary of the component ([[ref:async.error.boundary]]).
5. Register the pending steps as pending work of the batch of context (see
   [[ref:sec-addpendingwork]]) until the last step settles.
6. Return the list of the promises of the steps.
```

Template content that depends on a step is created only after that step's promise has fulfilled ([[ref:sec-async-template-instantiation]]). The component's root content is therefore shown only when all steps it depends on have completed, subject to [[ref:sec-async-pending]].

- [[req:async.script.suspend]] A top-level suspending await MUST suspend the evaluation of the instance script: the statements that follow it MUST run only after the awaited promise fulfills, with its fulfillment value as the value of the `await` expression. Content of the template that depends on bindings set after the `await` MUST NOT be shown before then.
- [[req:async.script.sequential]] The steps of a script MUST run in order: an async derived declared after another top-level suspending await (including another async derived) is created, and its expression first evaluated, only after the earlier one has settled.
- [[req:async.script.effects-after-await]] When the script resumes after a top-level await, the component context and the owning effect MUST be restored, so that `$effect`, `$effect.pre` and `$derived` declarations after the `await` behave as during synchronous component initialization.
- [[req:async.script.context-restored]] `getContext` (and the other context functions that read context) MUST work after a top-level await. Context set with `setContext` before the first top-level await MUST be visible to child components.
- [[req:async.script.set-context]] Calling `setContext` after a top-level await of the instance script, on the client or on the server, MUST throw a runtime error with code `set_context_after_init`. (On the client, an error thrown by a step propagates as specified in step 4 of [[ref:sec-runscriptsteps]]; without an error boundary it is reported as an unhandled rejection.)
- [[req:async.script.destroyed]] When the component is destroyed while its instance script is suspended, the remaining steps MUST NOT be evaluated, and an error MUST NOT be reported for them, even when the awaited promise settles later.
- [[req:async.script.exports]] An export of the instance script (`export function`, `export const`, ...) declared in a step MUST be available on the component instance (the value returned by `mount` or `hydrate`, or bound with `bind:this`) once that step has run; exports declared before the first step are available as in a synchronous script.

> NOTE: In production mode, the reference implementation copies the value of an exported constant when the script is suspended, so a constant declared in a step is undefined on the instance for ever; in development mode, and for `let`, it exports a getter. This is a defect; the test `08-async/script-export-const-after-await-production` is an expected failure.

- [[req:async.script.function-context-lost]] The context is restored only at top-level suspension points. Inside an async function called by the script, the code after an `await` of that function runs without a component context or active effect: creating an effect there MUST throw the error `effect_orphan` ([[ref:sec-effects]]), while effects created before the function's first `await` are created normally.

> NOTE: The context functions themselves are specified in [[ref:sec-context]].
