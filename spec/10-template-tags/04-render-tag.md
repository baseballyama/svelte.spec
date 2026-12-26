---
id: sec-render-tag
title: The render tag
---

## Syntax {#sec-render-tag-syntax}

```grammar
RenderTag ::= "{" _ "@render" __ @Expression _ "}"
```

The **expression** of a render tag is the `@Expression`. When the early errors below are satisfied it is a call expression, or an optional chain whose outermost operation is a call. Its **call** is that call expression; its **callee** is the callee of the call and its **arguments** are the arguments of the call. The render tag is **optional** if the expression is an optional chain.

- [[req:render.syntax]] An implementation MUST accept every render tag matched by `RenderTag`, subject to the early errors below, including `{@render f()}`, `{@render f(a, b)}`, `{@render f?.()}`, `{@render obj.f()}`, `{@render obj?.f()}`, `{@render (cond ? f : g)()}` and `{@render f()()}`.

## Static semantics: early errors {#sec-render-tag-early-errors}

The early errors apply to the expression after TypeScript erasure ([[ref:sec-typescript-erasure]]), so when [TS] is true `{@render f() as any}` and `{@render f()!}` are accepted like `{@render f()}`.

- [[req:render.invalid-expression]] It is a compile error with code `render_tag_invalid_expression` if the expression (with redundant parentheses removed) is not a call expression and not an optional chain whose outermost operation is a call. This rejects for example an identifier (`{@render f}`), a member expression, `new f()`, a tagged template, an optional chain that ends with a property access (`{@render f()?.x}`) and a sequence expression (`{@render (f(), g())}`).
- [[req:render.spread-argument]] It is a compile error with code `render_tag_invalid_spread_argument` if an argument of the call is a spread element.
- [[req:render.call-apply-bind]] It is a compile error with code `render_tag_invalid_call_expression` if the callee is a member expression whose property is an identifier named `call`, `apply` or `bind`, whether the member access is computed or not (`{@render f.call(this)}`, `{@render f?.apply(null)}`, `{@render o[call]()}` where `call` is a variable). A computed member access whose property is not an identifier (`f['call'](...)`) a call of the result of `bind` (`{@render f.bind(null)()}`) and a callee that is an optional chain in parentheses (`{@render (f?.call)()}`), which is not a member expression, are not rejected by this rule. The rule is syntactic: the value of a computed property is not considered.
- The opening tag of a render tag is subject to [[ref:render.special.opening-whitespace]] in both modes.

> NOTE: The reference implementation checks the expression of a render tag and the arguments of a debug tag while it parses them, before the TypeScript syntax is removed, and rejects them if they are wrapped in a TypeScript-only expression ([[ref:sec-annex-f-tag-typescript-wrapper]]).

## Runtime semantics: client {#sec-render-tag-runtime}

### RenderRenderTag ( tag, anchor ) {#sec-renderrendertag}

```algorithm
RenderRenderTag(tag, anchor)
1. Let argumentThunks be a List containing, for each argument a of the call of tag, an abstract closure that returns ? Evaluate(a) in the scope of tag.
2. Let slot be CreateBranchSlot(anchor).
3. Perform CreateEffect(block, a closure that performs the following steps when run):
   a. Let snippet be ? Evaluate(the callee of tag), where the callee of an optional call is evaluated as in its optional chain (the result is undefined if a link of the chain is nullish).
   b. If snippet is undefined or null, then
      i. If tag is optional, perform UpdateBranchSlot(slot, null, empty) and return unused.
      ii. Throw an error (see [[ref:render.nullish]]).
   c. Perform UpdateBranchSlot(slot, snippet, a closure that, given an anchor a, performs RenderSnippet(snippet, a, argumentThunks)).
4. Return unused.
```

The block effect depends only on the signals read while evaluating the callee. The arguments are evaluated inside the rendered snippet, when it reads its parameters ([[ref:sec-rendersnippet]]).

- [[req:render.renders]] A render tag MUST render the snippet that its callee evaluates to, with the arguments of its call ([[ref:sec-rendersnippet]]), at the position of the render tag.
- [[req:render.args-reactive]] When only the values of the arguments change, the rendered content MUST be updated in place (see [[ref:snippet.params.reactive]]); the snippet is not rendered again.
- [[req:render.callee-change]] When the callee evaluates to a different snippet (for example `{@render (flag ? a : b)()}`, or a snippet prop that the parent replaces), the content rendered for the previous snippet MUST be destroyed and the new snippet rendered in its place. When the callee evaluates to the same snippet again, the content MUST be kept.
- [[req:render.optional]] When the render tag is optional and the callee evaluates to `undefined` or `null`, nothing MUST be rendered; when it later evaluates to a snippet, that snippet is rendered, and when it becomes nullish again, the content is removed.
- [[req:render.nullish]] In development mode, on the client, when the render tag is not optional and the callee evaluates to `undefined` or `null`, rendering MUST fail with an exception. The exception is a runtime error with code `invalid_snippet` unless the callee is an identifier that resolves to a **non-reactive binding**: a snippet block, an import, a function declaration, a class declaration, or a variable declared without a rune that the compiler does not treat as state (in runes mode, a `let` or `const` of a script or of a declaration tag that is not initialized with `$state`, `$state.raw`, `$derived`, `$derived.by` or `$props`; in legacy mode, a variable of the instance script that is not reactive, Annex B). In legacy mode, a function or class declaration that is legacy state ([[ref:sec-islegacystate]]) is not a non-reactive binding. In particular the exception is `invalid_snippet` when the callee is a member expression (even of a `const` object, `{@render o.s()}`), a global, a prop, a state variable, a derived, an each block item, a const tag binding or a snippet parameter. The rule is syntactic: the value of the callee is not considered.
- A render tag whose callee evaluates to a function that is not a snippet (and was not created by `createRawSnippet`) has implementation-defined behavior.

What happens when a non-optional callee evaluates to `undefined` or `null` outside development mode on the client, or on the server, is implementation-defined (Annex E), as is which exception is thrown in development mode on the client when the callee is an identifier that resolves to a non-reactive binding.

> NOTE: The reference implementation throws a `TypeError` on the server and for an identifier callee that resolves to a non-reactive binding; outside development mode on the client, for any other callee, it renders nothing.

## Runtime semantics: server {#sec-render-tag-server}

- [[req:render.server]] On the server, a render tag MUST output the HTML of the snippet its callee evaluates to, rendered with the values of its arguments; an optional render tag whose callee is `undefined` or `null` outputs nothing.
