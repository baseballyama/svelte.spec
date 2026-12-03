---
id: sec-inspect-trace
title: The `$inspect.trace` rune
---

## Syntax {#sec-inspect-trace-syntax}

`$inspect.trace()` and `$inspect.trace(label)` mark the enclosing function as traced:

```svelte
<script>
	$effect(() => {
		$inspect.trace('my effect');
		doSomeWork();
	});
</script>
```

## Static semantics: early errors {#sec-inspect-trace-early-errors}

- [[req:inspect.trace.early.placement]] It is a compile error with code `inspect_trace_invalid_placement` unless the `$inspect.trace` call is the expression of an `ExpressionStatement` that is the first statement of the body (a `FunctionBody` block) of a function declaration, function expression, method, or arrow function with a block body. A directive prologue counts as statements, so `$inspect.trace` cannot follow `'use strict'`. Functions in the instance script, the module script, template expressions and `.svelte.js` modules all qualify; `async` functions qualify.
- [[req:inspect.trace.early.generator]] It is a compile error with code `inspect_trace_generator` if the function is a generator function, in development and in production mode.
- [[req:inspect.trace.early.arguments]] It is a compile error with code `rune_invalid_arguments_length` if the call has more than one argument, and with code `rune_invalid_spread` if its argument is a `SpreadElement`.

## Runtime semantics {#sec-inspect-trace-runtime}

In development mode on the client, every invocation of a traced function runs its body with tracing enabled. When the body completes, the implementation writes to the console which signals the body read and which of them changed since the reaction that invoked the function last ran. The content, format and console methods of this output are implementation-defined. The label is the value of the argument, if any, or an implementation-defined description of the function.

- [[req:inspect.trace.transparent]] A traced function returns the same value, throws the same exceptions, reads and writes the same signals and performs the same side effects as it would without `$inspect.trace`, in every mode, apart from the evaluation of the label expression in development mode on the client ([[ref:inspect.trace.label]]), whose own side effects, if any, are added.
- [[req:inspect.trace.label]] In development mode on the client, the label expression is evaluated untracked at most once per invocation of the traced function, and exactly once when the body completes normally (for an `async` function, when the body returns its promise). Whether it is evaluated when the body throws is implementation-defined; the reference implementation does not evaluate it in that case. During server rendering, it is never evaluated.
- [[req:inspect.trace.production]] In production mode, `$inspect.trace` evaluates nothing and produces no output.
