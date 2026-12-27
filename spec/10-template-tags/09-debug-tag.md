---
id: sec-debug-tag
title: The debug tag
---

## Syntax {#sec-debug-tag-syntax}

```grammar
DebugTag ::= "{" _ "@debug" (_ "}" / @Expression _ "}")
```

The **arguments** of a debug tag are empty if the first alternative matches. Otherwise, where X is the expression of the match of `@Expression` ([[ref:sec-externalexpression]]) with redundant parentheses around it removed, they are the operands of X if X is a sequence expression, and X itself if it is not. So `{@debug (a, b)}` has the arguments `a` and `b`, and `{@debug a, (b)}` the arguments `a` and `(b)`.

- [[req:debug.syntax]] An implementation MUST accept every debug tag matched by `DebugTag`, subject to the early errors below, including `{@debug}`, `{@debug x}` and `{@debug x, y, z}`.

When the source text ends inside a debug tag, the code is that of the missing part ([[ref:sec-grammar-notation-syntax-errors]]): `js_parse_error` where an expression is missing or not complete (`{@debug`, `{@debug a,`), and `expected_token` where only the `}` is missing (`{@debug a`).

> NOTE: No white space is required between `@debug` and the first argument: the reference implementation reads `{@debugx}` as a debug tag with the argument `x`.

## Static semantics: early errors {#sec-debug-tag-early-errors}

The early error applies to the arguments after TypeScript erasure ([[ref:sec-typescript-erasure]]), so when [TS] is true `{@debug x as any}` and `{@debug x!}` are accepted like `{@debug x}`; the reference implementation rejects them ([[ref:sec-annex-f-tag-typescript-wrapper]]).

- [[req:debug.invalid-arguments]] It is a compile error with code `debug_tag_invalid_arguments` if an argument is not an identifier (with redundant parentheses removed), for example a member expression, a literal, a call or a unary expression.
- In runes mode, the opening tag is subject to [[ref:render.special.opening-whitespace]].

## Runtime semantics: client {#sec-debug-tag-runtime}

### RenderDebugTag ( tag ) {#sec-renderdebugtag}

```algorithm
RenderDebugTag(tag)
1. Perform CreateEffect(render, a closure that performs the following steps when run):
   a. Let object be OrdinaryObjectCreate(%Object.prototype%).
   b. For each argument a of tag, in order, do
      i. Let value be ? Evaluate(a).
      ii. Perform ! CreateDataPropertyOrThrow(object, the name of a, $state.snapshot(value)) ([[ref:sec-state-snapshot]]).
   c. Perform ? Call(console.log, console, « object »).
   d. Execute a debugger statement (ECMA-262 DebuggerStatement).
2. Return unused.
```

In runes mode the snapshot reads are tracked, so the effect depends on the arguments, including the properties of state proxies that the snapshot reads.

- [[req:debug.log]] When the fragment that contains a debug tag is instantiated, the client MUST call `console.log` once with a single argument: an object with one property per argument, in order, named after the argument and whose value is a snapshot ([[ref:sec-state-snapshot]]) of its value. A debug tag without arguments logs an empty object.
- [[req:debug.log.uncloneable]] In development mode, when the snapshot of an argument contains a value that cannot be cloned (for example a function), the client MUST emit the runtime warning `state_snapshot_uncloneable` ([[ref:state.snapshot.warning]]); the logged property keeps that value as is ([[ref:state.snapshot.uncloneable]]).
- [[req:debug.rerun]] In runes mode, when the value of an argument changes, including a deep change inside a state proxy, the client MUST log again (once per flush in which a change occurred). Changes of state that is not an argument do not cause a new log.
- [[req:debug.legacy-rerun]] In legacy mode, when the value of an argument changes, the client MUST log again.
- After logging, a `debugger` statement is executed; its effect depends on the host (it has no effect when no debugger is attached).

> NOTE: The reference implementation reads the arguments untracked in legacy mode, so that a debug tag logs only once and never again. It has done so since commit ad578a5da (sveltejs/svelte#13690, svelte 5.0.5); until then the read was tracked. In that pull request a maintainer asked to untrack so that the tag would not "fire for every change within" (deep state) and then limited this to legacy mode, but the emitted code also untracks the read of the argument itself, which contradicts the documentation ("logs the values of specific variables whenever they change"). A Svelte maintainer decided that the loss of the re-run is a defect: the untrack was meant only for the deep reads that the snapshot makes, not for the read of the argument itself, so a reassignment of an argument logs again ([[ref:sec-annex-f-debug-legacy]]).

> NOTE: The reference implementation has three more defects here: a debug tag without arguments in an element with only static content does not log on the client ([[ref:sec-annex-f-debug-empty-static]]), an argument named `__proto__` is missing from the logged object ([[ref:sec-annex-f-debug-proto]]), and a debug tag among several static children of an element makes hydration fail, so that it logs twice ([[ref:sec-annex-f-static-children-next]]).

Whether a debug tag without arguments logs again when other state changes is implementation-defined (Annex E); the reference implementation logs only once.

> NOTE: The documentation contradicts the reference implementation in both cases, but the two cases are treated differently on purpose. For a debug tag with arguments, the intended behavior is precise (log again when an argument changes), the reference implementation does exactly this in runes mode, and only legacy mode omits it, so the legacy behavior is an inconsistency and is treated as a defect. For a debug tag without arguments, the documentation says that it is triggered "when any state changes"; in the fine-grained reactivity model of Svelte 5 there is no component-wide update to which this could refer, and no implementation of the reference version gives the phrase a precise meaning (which state: of the component, of the fragment, of the whole application?), so this specification does not choose one and leaves it implementation-defined.

## Runtime semantics: server {#sec-debug-tag-server}

- [[req:debug.server]] On the server, a debug tag MUST call `console.log` once, when it is rendered, with an object whose properties are the arguments' values, and then execute a `debugger` statement. The debug tags of a fragment log in source order, after the const tags and declaration tags of the fragment have been evaluated and before the nodes that follow them. Whether a debug tag logs before or after the nodes that precede it in the fragment is implementation-defined (Annex E).
