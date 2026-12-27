---
id: sec-async-expressions
title: Await expressions in the template
---

A template expression that contains a suspending await expression ([[ref:sec-issuspendingawait]]) is an *async expression*. This clause specifies how async expressions are evaluated on the client. The server is specified in [[ref:sec-async-server]].

> EXAMPLE
>
> ```svelte
> <script>
> 	let a = $state(1);
> 	let b = $state(2);
>
> 	async function add(a, b) {
> 		await new Promise((f) => setTimeout(f, 500));
> 		return a + b;
> 	}
> </script>
>
> <p>{a} + {b} = {await add(a, b)}</p>
> ```

## Runtime semantics: client {#sec-async-expressions-runtime}

### CreateAsyncExpression ( fn ) {#sec-createasyncexpression}

The abstract operation CreateAsyncExpression takes a function `fn` (the compiled async expression, which returns a promise or another value) and returns an *async signal*: a source ([[ref:sec-reactivity]]) whose value is initially *uninitialized*, together with the effect that keeps it up to date.

```algorithm
CreateAsyncExpression(fn)
1. Let signal be CreateSource(uninitialized).
2. Let effect be CreateEffect(block, the steps below), owned by the active effect.
   a. Let batch be CurrentBatch().
   b. Let result be ? Call(fn), tracking dependencies as specified in
      [[ref:sec-async-dependency-tracking]].
   c. Let promise be ! PromiseResolve(%Promise%, result).
   d. Let run be a new run of signal in batch. Any earlier run of signal in batch becomes obsolete,
      and is removed from the pending work of batch and of its boundary as in step 3.
      The evaluation also replaces runs of signal in other batches as specified in
      [[ref:async.abort.rerun]]; a replaced run that requested an abort signal becomes obsolete
      ([[ref:async.abort.discard-outcome]]).
   e. Perform AddPendingWork(batch, run, effect).
   f. When promise settles, perform SettleRun(signal, run, outcome), where outcome is the
      fulfillment value or the rejection reason.
3. When effect is destroyed, every pending run of signal becomes obsolete, and is removed at once
   from the pending work of its batch and of its boundary, decrementing the pending counts that
   AddPendingWork incremented (see [[ref:async.pending.destroyed-work]]). Its promise is no
   longer waited for.
4. Return signal.
```

### AddPendingWork ( batch, run, effect ) {#sec-addpendingwork}

```algorithm
AddPendingWork(batch, run, effect)
1. Add run to the pending work of batch.
2. Let boundary be the nearest boundary of effect (see [[ref:sec-svelte-boundary]]); if the
   root of the component tree has no explicit boundary, this is the root boundary created
   by mount or hydrate.
3. Increment the pending count of boundary that is observed by $effect.pending()
   ([[ref:sec-async-effect-pending]]).
4. Let pendingBoundary be the nearest boundary, starting at boundary and going outwards,
   that has a pending snippet, if any. If pendingBoundary exists and is showing its
   pending snippet, record run as work that pendingBoundary waits for
   ([[ref:sec-async-pending]]).
5. Return unused.
```

### SettleRun ( signal, run, outcome ) {#sec-settlerun}

```algorithm
SettleRun(signal, run, outcome)
1. If run is still part of the pending work of its batch, remove it and decrement the pending
   counts that AddPendingWork incremented.
2. If run is obsolete, return unused. The outcome is discarded.
3. If outcome is a rejection, then
   a. Record, in the batch of run, that reading signal throws the rejection reason, which
      is then handled as specified by [[ref:async.error.boundary]].
4. Else, record outcome as the value of signal in the batch of run. If it is equal to the
   value that signal had in the view of that batch (by the equality of deriveds, see
   [[ref:sec-derived]]),
   reactions that depend only on signal are not marked dirty.
5. If the batch of run is open and has no blocking pending work left, perform CommitBatch(batch)
   ([[ref:sec-async-batches]]). The batch of run is the batch that run belongs to when it
   settles, which is the batch into which the batch that started it was merged, if any
   ([[ref:sec-mergebatch]]). If the batch of run was committed while a boundary that shows its
   pending snippet waited for run, the outcome recorded in steps 3 and 4 is the current value of
   signal, which that boundary's content shows once it is inserted ([[ref:sec-createboundarycontent]]).
6. Return unused.
```

### Instantiating template content that uses async expressions {#sec-async-template-instantiation}

When a template node (an expression tag, an attribute, a block, a component with props, ...) uses one or more async expressions, the runtime creates an async signal for each of them with CreateAsyncExpression, all at the same time, and creates the DOM content that depends on them only once every one of those signals has a value. Until then the content does not exist. Synchronous expressions of the same template node are evaluated together with it.

- [[req:async.expr.value]] The value used for an async expression is the fulfillment value of the promise of its run. If the awaited operand is not a thenable, its value is used, as for ECMAScript `await`.
- [[req:async.expr.untaken-branch]] An async expression inside content that is not rendered MUST NOT be evaluated: this includes the branches of an `{#if}` block that are not selected, the body of an `{#each}` block whose collection is empty, and the `{:else}` branch of an `{#each}` block whose collection is not empty. A promise that such an expression would have awaited is not awaited, and its rejection is not an error. This applies on the client and on the server. In the view of a batch ([[ref:sec-async-batch-view]]), the content that is rendered is the content that the blocks select in that view: an expression in a branch that the batch, or an earlier batch included in its view, removes MUST NOT be evaluated for the batch, although the branch is still in the DOM.
- [[req:async.expr.concurrent]] Async expressions of the same template that do not depend on each other MUST be evaluated without waiting for each other: each is started when the template is instantiated, before any of them has settled. This includes an expression next to content that waits for an async `{@const}` tag or for a step of the instance script which the expression does not depend on.
- [[req:async.expr.update]] When a dependency of an async expression changes, the expression MUST be evaluated again in the batch of the change, and the DOM MUST show the new value once that batch is committed ([[ref:sec-async-batches]]).
- [[req:async.expr.destroyed]] When the effect of an async expression is destroyed (for example, because the enclosing `{#if}` branch is removed) while a run is pending, the outcome of that run MUST be ignored: it changes nothing in the DOM and is not reported as an error.
- [[req:async.error.boundary]] When the promise of a run that is not obsolete rejects, the rejection reason MUST be handled as an error thrown by the content that uses the expression: it is passed to the nearest `svelte:boundary` that handles errors, as specified in [[ref:sec-svelte-boundary]]. This applies to async expressions in the template, to async deriveds and to top-level awaits of instance scripts. When a boundary that shows its `pending` snippet waits for the run ([[ref:sec-createboundarycontent]]), the rejection MUST be handled no later than when the other work that the boundary waits for has settled, and the content that uses the expression MUST NOT be shown.
- [[req:async.error.no-boundary]] When no `svelte:boundary` that handles errors encloses the content, the rejection reason MUST propagate as an error of an effect without a boundary ([[ref:reactivity.error.effect-no-boundary]]): it is thrown out of the flush that processes the settlement, and is therefore reported as an uncaught exception.

Whether a rejection of work that a boundary showing its `pending` snippet waits for is handled at once, or only when the other work that the boundary waits for has settled, is implementation-defined.

> NOTE: The reference implementation does both. For a boundary with `pending` and `failed` snippets whose content is `<p>{await a}</p><i>{await b}</i>`, a rejection of `a` is handled when `b` settles; the `pending` snippet is shown until then. When `<i>{await b}</i>` is inside a nested boundary without a `pending` snippet, the rejection of `a` is handled at once, although the work of `b` belongs to the outer boundary ([[ref:async.pending.nearest]]).

> NOTE: The reference implementation starts such an expression only when the constant or the step has settled, if the compiler combines it with an expression that reads the binding ([[ref:sec-annex-f-async-expression-blocked]]).

> NOTE: A run is obsolete only in the cases listed in [[ref:sec-createasyncexpression]], [[ref:sec-mergebatch]] and [[ref:async.abort.discard-outcome]]. In particular, when two batches each start a run of the same expression, the run of the earlier batch did not request an abort signal, and it settles before the later batch is merged into the earlier one, that run is not obsolete: its batch can be committed with it ([[ref:async.batch.overlap]]), and if the run rejected, the rejection is handled as above.

### The expression of an await block {#sec-async-await-block}

The expression of an `{#await}` block ([[ref:sec-await-block]]) is an exception to the rules above. When it contains a suspending await expression, it is still evaluated as an async expression, but the block does not wait for it: the promise of each run is the operand of the await block.

- [[req:async.expr.await-block]] When the expression of an `{#await}` block contains a suspending await expression, the promise of the run of that expression MUST be used as the thenable of the await block, and MUST NOT be pending work of the batch or of any boundary: on creation and on every update, the block shows its pending branch while the run is pending (other changes of the update are applied without waiting for it), then its then or catch branch. On the server, the block is rendered as for any thenable ([[ref:await.server.pending]]): its pending branch, or nothing if it has none.
- [[req:async.expr.await-block-latest]] The evaluations of the expression in the views of open batches count for the block at once, as an exception to [[ref:async.batch.wait]]: while a batch is open, the block MUST show the branch for the promise of the latest evaluation of the expression, as long as the block exists for the committed values or in the view of an open batch, also when the batch that made this evaluation no longer has the block in its view. When no batch is open, the block MUST show the branch for the promise of an evaluation for the committed values.

Whether the expression is evaluated again with the values it was last evaluated with, so that the block shows its pending branch again, when batches are merged or the view of a batch changes, is implementation-defined ([[ref:sec-annex-e-async]]).

## Runtime semantics: dependency tracking across `await` {#sec-async-dependency-tracking}

ECMAScript resumes an async function after an `await` in a new job, in which no reaction is active. Async expressions are compiled so that the reactive context is restored after each suspending await of the expression itself: when the evaluation resumes after a suspending await, the runtime makes the effect of the async expression the active reaction again (as well as the component context and the batch), until the next suspension point. Reads of signals in each synchronous segment of the expression are therefore dependencies of the expression.

- [[req:async.expr.context-restored]] State read after a suspending await in a template expression or a `$derived` expression MUST be a dependency of that expression, exactly like state read before the first `await`.
- [[req:async.expr.function-not-restored]] The context is not restored inside functions called by the expression. State read by an async function after one of its own `await`s MUST NOT become a dependency of the async expression that called the function.

> NOTE: Pass the state the function needs as arguments, so that it is read before the function suspends: `{await sum(a, b)}` rather than `{await sum()}`.

## Runtime semantics: warnings {#sec-async-expressions-warnings}

The warning below concerns `await` expressions that the implementation compiles: those in components and in `.svelte.js`/`.svelte.ts` modules. An async function in a plain JavaScript module is not compiled, so reads after its `await`s are not detected.

- [[req:async.warn.reactivity-loss]] In development mode, when state is read without `untrack` inside an async function called by an async expression, after an `await` of that function that is in a component or in a `.svelte.js`/`.svelte.ts` module, while no batch is being processed, and the state is not already a direct dependency of the async expression, the runtime MUST emit the runtime warning `await_reactivity_loss` (at most once per run), except in the cases that this clause leaves implementation-defined. It MUST NOT emit it for state that is passed as arguments, read before the function's first `await`, or read with `untrack`.
- [[req:async.warn.reactivity-loss-ignore]] The warning MUST NOT be emitted for reads that follow an `await` covered by a `svelte-ignore await_reactivity_loss` comment (see [[ref:sec-svelte-ignore]]), up to the next `await` of the function. A covered `await` in the body of a `for await` statement does not cover the reads of the next call of `next`, which follow the awaits of that statement ([[ref:async.warn.reactivity-loss-for-await]]).

A `for await` statement awaits the result of each call of the `next` method of its iterator ([ForIn/OfBodyEvaluation](https://tc39.es/ecma262/#sec-runtime-semantics-forin-div-ofbodyevaluation-lhs-stmt-iterator-lhskind-labelset)); for a synchronous iterable, such as an array, the iterator is the synchronous iterator of the iterable and its `next` method is called in the same way. The first call of `next` is made when the statement starts, before the statement has awaited anything; every later call is made after the statement has awaited the result of the previous call.

- [[req:async.warn.reactivity-loss-for-await]] For a `for await` statement in an async function that is in a component or in a `.svelte.js`/`.svelte.ts` module, the awaits of the results of `next` are awaits of that function for the purposes of [[ref:async.warn.reactivity-loss]]. In development mode, state read without `untrack` by the iterator during the second or a later call of `next` (for example, the element that the array iterator of a state array reads) MUST cause the warning `await_reactivity_loss` under the conditions of [[ref:async.warn.reactivity-loss]]. A read made during the first call of `next` is not made after an await of the statement; when no `await` of the function precedes the statement, it is tracked as a dependency of the async expression and MUST NOT cause the warning.
- [[req:async.warn.reactivity-loss-for-await-ignore]] The warning MUST NOT be emitted for reads made by the iterator of a `for await` statement covered by a `svelte-ignore await_reactivity_loss` comment, if the reads follow only awaits of that statement. The comment does not cover other awaits: the first call of `next` still follows an earlier `await` of the function, and a read that `next` makes after an `await` of its own still follows that `await`; such reads cause the warning under the conditions of [[ref:async.warn.reactivity-loss]].

> NOTE: Whether state read in the body of a `for await` statement, in the `return` method of its iterator when the loop exits early (`break`, `return` or a thrown exception), or after the statement, causes the warning is implementation-defined ([[ref:sec-annex-e-async]]).

The warning is an aid that an implementation cannot give in every case. It is implementation-defined (Annex E) whether it is emitted when the read follows an `await` whose operand was rejected (for example in the `catch` clause of a `try` statement), or when the function is called after an earlier suspension of the evaluation: after a suspending await of the async expression itself, as in `{(await a) + (await f())}`, or after an `await` in a function of a plain JavaScript module; or when the last `await` before the read is not covered by a `svelte-ignore await_reactivity_loss` comment but started after a covered one, in the same function or in a function that called it.

> NOTE: The reference implementation emits no warning in these cases. A comment in its source (`track_reactivity_loss` in `reactivity/async.js`) accepts missing warnings as the price of avoiding false ones ([[ref:sec-annex-f-unclear]]).
