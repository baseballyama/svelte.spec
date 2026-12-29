---
id: sec-await-block
title: The await block
---

## Syntax {#sec-await-block-syntax}

```grammar
AwaitBlock ::= "{" _ "#await" __ @Expression _ AwaitBlockRest
AwaitBlockRest ::= "then" AwaitBlockInlineValue "}" Fragment AwaitBlockCatch? AwaitBlockClose
    / "catch" AwaitBlockInlineValue "}" Fragment AwaitBlockThen? AwaitBlockClose
    / "}" Fragment (AwaitBlockThen AwaitBlockCatch? / AwaitBlockCatch AwaitBlockThen?)? AwaitBlockClose
AwaitBlockInlineValue ::= _ &"}" / __ @Pattern _
AwaitBlockThen ::= "{" _ ":then" AwaitBlockClauseValue Fragment
AwaitBlockCatch ::= "{" _ ":catch" AwaitBlockClauseValue Fragment
AwaitBlockClauseValue ::= "}" / __ @Pattern _ "}"
AwaitBlockClose ::= "{" _ "/await" _ "}"
```

- [[req:await.syntax]] An implementation MUST accept every await block matched by `AwaitBlock`, subject to the early errors below, and MUST reject every other text that starts an await block.

The parts of an await block are:

- the **expression**, the expression of the opening tag;
- the **pending fragment**, the `Fragment` after an opening tag that ends with the expression (third alternative of `AwaitBlockRest`), if present;
- the **then clause**, if present: its fragment, and its **value pattern** (the `@Pattern` of `AwaitBlockInlineValue` after `then` in the opening tag, or of `AwaitBlockClauseValue` in `{:then}`), if any;
- the **catch clause**, if present: its fragment, and its **error pattern**, if any.

An await block has at most one then clause and at most one catch clause, in either order. In the opening tag, `then` or `catch` may be followed directly by `}` or by white space and `}`, in which case the clause has no pattern. In a `{:then}` or `{:catch}` tag, the keyword must be followed either immediately by `}` or by white space and a pattern.

> NOTE: `{#await p then }` has no value pattern, but `{:then }` is a syntax error (`expected_pattern`): the reference reads white space after `then` in the opening tag up to `}`, while in a continuation tag white space after `then` is always followed by a pattern.

## Static semantics: syntax error codes {#sec-await-block-syntax-errors}

In addition to [[ref:sec-blocks-syntax-errors]]:

- [[req:await.pattern]] When `then` or `catch` (in the opening tag or in a continuation tag) and white space are followed by something that is neither `}` (allowed only in the opening tag), nor an identifier, nor `{` or `[`, the code is `expected_pattern`. Otherwise the pattern is read with `@Pattern` and the codes are those of ExternalPattern ([[ref:sec-externalpattern]]): a template reserved word (as in `{#await p then class}` or `{:catch if}`) is `unexpected_reserved_word` ([[ref:sec-identifier-syntax-errors]]), brackets that do not match are `expected_token`, an unclosed bracket at the end of the source text is `unexpected_eof` ([[ref:block.eof-in-tag]]), and a bracketed text that is not a valid destructuring pattern is `js_parse_error`.
- [[req:await.clause-duplicate]] When a `{:then}` tag occurs in an await block that already has a then clause, or a `{:catch}` tag occurs in an await block that already has a catch clause (including one given in the opening tag), the code is `block_duplicate_clause`.
- [[req:await.continuation-invalid]] When the `:` of a continuation tag of an await block is followed by neither `then` nor `catch` (for example `{:else}`), the code is `expected_token`.
- [[req:await.continuation-precedence]] A continuation tag whose `:` is immediately followed by `then` (or `catch`) is a `{:then}` (or `{:catch}`) tag for [[ref:await.clause-duplicate]], whatever follows that word. So when [[ref:await.clause-duplicate]] applies, it determines the code before [[ref:await.pattern]] and the defaults: when the block already has a then clause, `{:thenx}`, `{:then1}` and `{:then` at the end of the source text are rejected with `block_duplicate_clause`, while without a then clause `{:thenx}` is `expected_whitespace`.

The defaults apply otherwise: for example, `{:thenv}` and `{#await p thenx}` are `expected_whitespace`, and a second pattern (`{#await p then v, i}`) is `expected_token`.

## Static semantics: early errors {#sec-await-block-early-errors}

- [[req:await.opening-whitespace]] In runes mode, it is a compile error with code `block_unexpected_character` if white space occurs between `{` and `#` in the opening tag of an await block, or between `{` and `:` in a `{:then}` or `{:catch}` tag that has a pattern. White space before `:` of a `{:then}` or `{:catch}` tag without a pattern, and before `/` of the closing tag, is allowed; in legacy mode all of these are allowed.

> NOTE: The reference implementation detects white space before `:then` and `:catch` only when the `{` lies within the 10 code units that precede the pattern, so `{          :then v}` is accepted. The check was added by sveltejs/svelte#12342 (commit 14cbb65d852869802b927a19281004a02ae126b8) to "disallow characters between `{` and `#` / `:` / `@` in runes mode", and the window is an artifact of that implementation; white space of any length is rejected before `:else if` and `#`. This is a defect of the reference implementation; the conformance test `await-then-whitespace-long` is an expected failure.

- [[req:await.value-binding]] The identifiers declared by the value pattern and by the error pattern are constant bindings in the scope of their clause fragment: an assignment to one of them is rejected with `constant_assignment` ([[ref:scope.assign.const]]) and a `bind:` directive with `constant_binding` ([[ref:scope.assign.binding-const]]). The expression is in the scope that encloses the block.

## Runtime semantics: client {#sec-await-block-runtime}

### IsThenable ( value ) {#sec-isthenable}

```algorithm
IsThenable(value)
1. If value is undefined or null, return false.
2. Let then be ? GetV(value, "then").
3. Return IsCallable(then).
```

### CreateAwaitBlock ( block, anchor ) {#sec-createawaitblock}

The branch keys `pending`, `then` and `catch` below are three distinct values.

```algorithm
CreateAwaitBlock(block, anchor)
1. Let slot be CreateBranchSlot(anchor).
2. Let value be CreateSource(undefined).
3. Let error be CreateSource(undefined).
4. Let latest be empty.
5. Let RenderThen be empty if block has no then clause, and otherwise a closure that instantiates the then fragment before its argument, with the value pattern (if any) bound to Get(value).
6. Let RenderCatch be empty if block has no catch clause, and otherwise a closure that instantiates the catch fragment before its argument, with the error pattern (if any) bound to Get(error).
7. Let RenderPending be empty if block has no pending fragment, and otherwise a closure that instantiates the pending fragment before its argument.
8. Perform CreateEffect(block, a closure that performs the following steps when run):
   a. Let input be ? Evaluate(the expression of block).
   b. Let run be a new unique value, and set latest to run.
   c. If ? IsThenable(input) is true, then
      i. Let settled be false.
      ii. Let onFulfilled be a new function of one argument v that performs: if run is latest and the block effect is not destroyed, then set settled to true, perform Set(value, v), perform UpdateBranchSlot(slot, then, RenderThen), and perform Flush().
      iii. Let onRejected be a new function of one argument e that performs: if run is latest and the block effect is not destroyed, then set settled to true, perform Set(error, e), perform UpdateBranchSlot(slot, catch, RenderCatch); if RenderCatch is empty, report e as an error of the block ([[ref:sec-algorithm-completions]]); perform Flush().
      iv. Perform ? Invoke(input, "then", « onFulfilled, onRejected »).
      v. If the component is being hydrated and settled is false, perform UpdateBranchSlot(slot, pending, RenderPending).
      vi. Else, enqueue a task that runs at the next microtask checkpoint or during the next Flush, whichever comes first, and performs: if settled is false and run is latest, perform UpdateBranchSlot(slot, pending, RenderPending).
   d. Else,
      i. Perform Set(value, input).
      ii. Perform UpdateBranchSlot(slot, then, RenderThen).
   e. Return unused.
9. Return unused.
```

- [[req:await.thenable]] A value is treated as a promise if and only if IsThenable is true for it. Its `then` method is called once per evaluation of the expression, with a fulfilment and a rejection callback.
- [[req:await.non-thenable]] When the value of the expression is not a thenable, the block MUST render the then clause with the value as the then value, at the same time as any other change of the flush in which the block runs; the pending and catch fragments are not rendered. Without a then clause, nothing is rendered.
- [[req:await.pending]] When the value of the expression is a thenable that has not notified the block of its settlement, the pending fragment MUST replace any other branch of the block no later than the end of the next flush ([[ref:sec-term-flush]]) after the block runs.
- [[req:await.fulfilled]] When the thenable fulfils, the then clause MUST be rendered with the fulfilment value as the then value; the DOM is updated synchronously in the callback that observes the fulfilment, without waiting for another flush.
- [[req:await.rejected]] When the thenable rejects and the block has a catch clause, the catch clause MUST be rendered with the rejection reason as the error, synchronously in the callback that observes the rejection.
- [[req:await.rejected-without-catch]] When the thenable rejects and the block has no catch clause, the rejection reason MUST be reported as an error thrown by the block: it is handled by the nearest enclosing error boundary ([[ref:sec-special-elements]]).
- [[req:await.sync-settle]] When the thenable calls the fulfilment (or rejection) callback synchronously from within its `then` method, the block MUST render the then (or catch) clause as in [[ref:await.fulfilled]] (or [[ref:await.rejected]]) and MUST NOT render the pending fragment afterwards. This applies during hydration too.
- [[req:await.destroyed]] A settlement observed after the block has been destroyed MUST be ignored: nothing is rendered, the then and catch content is not instantiated, and a rejection is not reported, even if the block has no catch clause.
- [[req:await.pending-kept]] When the block runs again with another thenable that has not settled while the pending fragment is rendered, the content of the pending fragment MUST be kept (its DOM nodes are not recreated).
- [[req:await.latest]] Only the settlement of the thenable produced by the most recent evaluation of the expression is used: when an earlier thenable settles after the expression has been evaluated again, the settlement MUST be ignored.
- [[req:await.then-update]] When the block runs again and selects the then clause while the then clause is rendered (for example when a non-thenable value changes), the content of the then clause MUST be kept and the then value updated.
- [[req:await.missing-clauses]] When the clause for the current state is absent (no pending fragment, no then clause, or no catch clause with a rejection that is then reported), nothing is rendered for that state and the content of the previous branch is removed.
- [[req:await.value-pattern]] When the value pattern or the error pattern is a destructuring pattern, it is bound as a BindingPattern to the then value or the error. When the evaluation of a default value reads an identifier declared later in the same pattern (as `c` in `{ a, b = c, c }`) or the identifier that it is the default value of, it MUST throw a ReferenceError during server rendering; on the client its value is implementation-defined, and so is whether a value that the pattern cannot take apart, such as `null`, throws a `TypeError` when the fragment reads no identifier of the pattern (Annex E).

The block does not guard against a thenable that calls its callbacks more than once: every call that is made while its run is the latest one performs the steps of onFulfilled or onRejected, so the last call determines what is rendered.

> NOTE: In the reference implementation (5.59.2) a thenable that calls a callback inside its `then` method leaves changes unflushed: after such a settlement during the creation of the block, the block ignores every later value of its expression; when the block already shows the same clause, it keeps the old value; and without a catch clause the reason of a rejection is lost. The settlement handler treats the call as the continuation of asynchronous work and clears the context of the run in progress. This is a defect, corrected by sveltejs/svelte#19556 in svelte 5.60.2; the tests `90-formal-pkg-09-control-flow-09/defect-sync-stuck`, `defect-sync-same-clause` and `defect-sync-uncaught` are expected failures.

## Runtime semantics: server {#sec-await-block-server}

- [[req:await.server.pending]] When the value of the expression is a thenable, server rendering MUST output the HTML of the pending fragment (nothing if there is none), even if the thenable has already settled. The then and catch clauses are never rendered for a thenable.
- [[req:await.server.value]] When the value of the expression is not a thenable, server rendering MUST output the HTML of the then clause with the value as the then value (nothing if there is no then clause).
- [[req:await.server.rejection]] Server rendering MUST perform ? Invoke(*value*, `"then"`, « null, *noop* ») exactly once for a thenable it renders, where *noop* is a function that does nothing, so that a rejection of it does not become an unhandled rejection. The first argument is `null`: a thenable that calls its first argument unconditionally throws a TypeError during server rendering.

> NOTE: With the `experimental.async` compile option, when the expression of an await block contains an `await` expression, the block does not wait for it: the promise of the run of the expression is the thenable of the block ([[ref:async.expr.await-block]]), so server rendering outputs the pending fragment as for any thenable.

## Runtime semantics: hydration {#sec-await-block-hydration}

> NOTE: When a thenable fulfils synchronously from within `then` during hydration, the reference implementation adopts the pending fragment after the then branch has been selected, and the DOM ends up as the server-rendered pending element containing the then content. Outside hydration the reference renders the pending fragment only if the thenable has not settled, and its test `await-block-sync-thenable` (sveltejs/svelte#19030, commit dd3f1c2ad) covers synchronous fulfilment on the client; the hydration path, unchanged in this respect since the block was rewritten in sveltejs/svelte#16977 (commit b8627e511), omits the check. The same happens when the thenable rejects synchronously: the server-rendered pending element ends up containing the catch content, and the reference reports `hydration_mismatch`. This is a defect of the reference implementation ([[ref:await.sync-settle]]); the hydrate modes of the conformance tests `await-sync-thenable` and `await-sync-reject-thenable-initial` are expected failures.

- [[req:await.hydrate.pending]] During hydration, when the value of the expression is a thenable, the block MUST adopt the server-rendered pending fragment immediately, and then behave as on the client when the thenable settles.
- [[req:await.hydrate.mismatch]] When, during hydration, the value of the expression is a thenable but the server rendered the then clause, or vice versa, the implementation MUST remove the server-rendered content of the block and render it as on the client, without throwing. This includes nodes that a `svelte:head` in that content rendered in `document.head`.

> NOTE: The reference implementation leaves the head content of the server's branch in `document.head`. This is a defect ([[ref:sec-annex-f-mismatch-hydrate-head]]).
