---
id: sec-async-pending
title: Pending states
---

## Initial rendering {#sec-async-initial}

When a component tree is mounted (or a block's branch is created) and some of its content depends on async expressions or script steps that are pending, that content cannot be created yet ([[ref:sec-async-template-instantiation]]).

- [[req:async.initial.root-waits]] On the client, if content outside any boundary with a `pending` snippet has pending async work when `mount` creates it, nothing of the component's root fragment MUST be inserted into the target until all that work has settled; the whole root fragment, including its static parts, is then inserted at once.

## Pending snippets {#sec-async-pending-snippet}

A `svelte:boundary` may have a `pending` snippet ([[ref:sec-svelte-boundary]]). On the client it is used as follows.

### CreateBoundaryContent ( boundary ) {#sec-createboundarycontent}

```algorithm
CreateBoundaryContent(boundary)
1. Create the content of boundary (its children), recording the pending work started while
   doing so whose nearest boundary with a pending snippet is boundary.
2. If boundary has no pending snippet, or no such work is pending, insert the content and
   return unused.
3. Keep the content out of the document, render the pending snippet in its place, and mark
   boundary as pending.
4. `$effect` effects created inside the content are deferred: they do not run while boundary
   is pending. Render effects, block effects and `$effect.pre` effects are not deferred.
5. When all the recorded work (including work started later inside the content while it is
   pending) has settled or has been withdrawn because its effect was destroyed
   ([[ref:sec-createasyncexpression]], step 3), remove the pending snippet, insert the content, mark boundary as no
   longer pending, and run the deferred effects.
6. Return unused.
```

- [[req:async.pending.initial]] When a boundary with a `pending` snippet is created and its content has pending async work, the `pending` snippet MUST be shown instead of the content until all that work has settled; then the content MUST replace the `pending` snippet.
- [[req:async.pending.only-if-pending]] On the client, if the content of a boundary with a `pending` snippet has no pending async work when the boundary is created, the content MUST be shown immediately and the `pending` snippet MUST NOT be rendered.
- [[req:async.pending.not-for-updates]] Once the content of a boundary has been shown, the `pending` snippet MUST NOT be shown again for later updates: updates of the content are synchronized as specified in [[ref:sec-async-batches]], and the current content stays visible until they are committed.
- [[req:async.pending.nearest]] Pending work MUST be attributed to the nearest enclosing boundary that has a `pending` snippet. Work inside an inner boundary with a `pending` snippet MUST NOT delay the content of an outer boundary.
- [[req:async.pending.destroyed-work]] When the effect of a pending run is destroyed (for example, because the enclosing `{#if}` branch is removed), its work MUST be withdrawn at once: it stops counting for `$effect.pending()`, and a boundary that waits only for withdrawn work MUST stop showing its `pending` snippet, show its content and run its deferred effects, even if the promise of the run never settles.

When a boundary fails and the destruction of its content withdraws the work that a batch was waiting for, whether the commit of that batch, and the failure of an enclosing boundary that the commit can cause, happen before or after the boundary's own error handling runs ([[ref:sec-boundaryhandleerrornow]]) is implementation-defined (Annex E). The reference implementation commits the batch in a later microtask, after the error handling of the inner boundary, so the `onerror` of an inner boundary can be called before an enclosing boundary fails and destroys it.
- [[req:async.pending.effects-deferred]] `$effect` effects created inside the content of a boundary that shows its `pending` snippet MUST NOT run before the content is shown. `$effect.pre` effects are not deferred: they run when they are created ([[ref:effect.pre.immediate]]), and again when a dependency changes, before the content is shown. Effects outside the boundary are not affected.

## `$effect.pending()` {#sec-async-effect-pending}

The `$effect.pending()` rune takes no arguments. It is specified in [[ref:sec-effect-pending]]; this clause specifies what it counts in async mode.

- [[req:async.effect-pending.count]] On the client, `$effect.pending()` MUST return the number of runs of async expressions (and pending script steps) whose nearest boundary is the nearest boundary of the reading effect, that are pending and belong to batches that have not been committed. It is `0` when no such work is pending. A pending script step counts once, while it is evaluated: an async derived that the step declares is not counted in addition, and steps that have not started are not counted. The nearest boundary is the nearest enclosing `svelte:boundary` whether or not it has a `pending` snippet: work inside an inner boundary without a `pending` snippet is counted by `$effect.pending()` read in that inner boundary, not by one read in an outer boundary. A `pending` snippet is not inside its own boundary: the nearest boundary of an effect in it is the one that encloses that boundary.
- [[req:async.effect-pending.reactive]] Reading `$effect.pending()` in a template expression, derived or effect MUST make the reader depend on the count, so that the reader is updated when the count changes.
- [[req:async.effect-pending.root]] Content that is not inside any `svelte:boundary` belongs to the root boundary of the component tree, so `$effect.pending()` read there MUST count the pending work of that content.

Calling `$effect.pending()` when no effect is active throws `effect_pending_outside_reaction` ([[ref:effect.pending.outside]]).

> NOTE: The count changes in a microtask after the work starts or settles, not synchronously.
