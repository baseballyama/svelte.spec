---
id: sec-annex-e-06-props
title: $props, $bindable, $host and $inspect
---

## Implementation-defined aspects of props and inspection {#sec-annex-e-06-props-list}

- The set of implementation-reserved keys of the props object (all starting with `$$`; the reference implementation uses `$$slots`, `$$events`, `$$legacy` and, for custom elements, `$$host`) ([[ref:sec-props-conventions]]).
- The behavior of the internal methods of the rest props object and of the identifier-form props object other than `get`, `set`, `has`, `getOwnPropertyDescriptor` and `ownKeys` ([[ref:sec-createrestprops]]).
- Whether a fallback expression made only of literals and of identifiers that do not refer to reactive state is evaluated eagerly at initialization or lazily ([[ref:sec-props-fallback]]).
- The value read from a prop after its component has been destroyed, and from a teardown function after a local assignment ([[ref:sec-readpropreference]]).
- Whether `$bindable(undefined)`, with the identifier `undefined` as its argument, counts as a fallback expression for `props_invalid_value`. The reference implementation treats it as no fallback, but treats other expressions that evaluate to undefined (such as `void 0`) as a fallback ([[ref:bindable.bind-undefined]]).
- Whether server rendering detects a `bind:` of an undefined value to a bindable prop with a fallback. The reference implementation does not: it renders the fallback and writes it back to the parent ([[ref:sec-bindable-rune-server]]).
- The format of the strings produced by `$props.id()` on the client and on the server, and how the server output carries them to hydration. The reference implementation produces `c1`, `c2`, ... on the client (a counter shared by all copies of the runtime in the realm), `s1`, `s2`, ... on the server (prefixed with `idPrefix` and `-` when that option is given), and stores the value in a comment before the component's content ([[ref:sec-props-id]]).
- The output of `$inspect(...)` without `.with`: the console methods used, their arguments, and whether a stack trace is printed on updates. The reference implementation calls `console.log` with the snapshotted values on the client (followed on updates by a collapsed group with a stack trace), and `console.log('$inspect(', ...values, ')')` during server rendering ([[ref:sec-evaluateinspect]]).
- Whether and how an exception thrown while evaluating the inspected expressions is reported. The reference implementation passes it to `console.error` if the component's render effects run again afterwards ([[ref:inspect.exception]]).
- The output of `$inspect.trace`: its content, format, console methods, the default label, and the time at which the label expression is evaluated within an invocation. The reference implementation evaluates the label after the function body completes and uses the function's name and source location as the default label ([[ref:sec-inspect-trace-runtime]]).
- Which code is reported when a source text violates several of the early errors of this chapter at once.
- The wording of the messages of `props_invalid_placement`, `props_duplicate`, `props_invalid_identifier`, `props_invalid_pattern`, `props_illegal_name`, `props_id_invalid_placement`, `bindable_invalid_location`, `host_invalid_placement`, `inspect_trace_invalid_placement`, `inspect_trace_generator`, `custom_element_props_identifier`, `props_rest_readonly` and `props_invalid_value`.
