---
id: sec-hydratable
title: Hydratable values
---

`hydratable(key, fn)`, exported by `svelte`, computes a value during server rendering and transfers it to the hydrating client, so that the client does not compute it again. It is typically used for data loaded asynchronously, and for values that must not change between the server and the client (random numbers, the current time).

```svelte
<script>
	import { hydratable } from 'svelte';
	import { getUser } from './db.js';

	const user = await hydratable('user', () => getUser());
</script>

<h1>{user.name}</h1>
```

`hydratable` is only available when the runtime is in async mode; otherwise it throws a runtime error with code `experimental_async_required` ([[ref:sec-async-enabling]]). *key* is a String that identifies the value within a render; keys of libraries should be prefixed with the name of the library to avoid collisions.

## Runtime semantics: server {#sec-hydratable-server}

Each asynchronous render ([[ref:sec-rendercomponent]]) has a **hydratable table**: an ordered map from keys to entries, initially empty. An entry holds the value returned by *fn*.

The **current render** of a call of `hydratable` is the asynchronous render whose RenderComponent started the evaluation that performs the call. It is propagated along the asynchronous execution context of the render, in the way that Node's [`AsyncLocalStorage`](https://nodejs.org/api/async_context.html#class-asynclocalstorage) propagates a store: it is the same for code that runs synchronously during the render and for the continuations of the render (the code after an `await` in an instance script or in the template, the instance scripts of components rendered after asynchronous work, and the reactions of promises created by the render). A call that is not in the asynchronous execution context of any asynchronous render (for example a call outside of any render, a call during a synchronous render that no asynchronous render started, or a call of a function created during a render from code that is not itself part of a render, such as the code that awaited the render) has no current render. A synchronous render has no hydratable table of its own: when code of an asynchronous render starts it, for example by reading the `body` of a render result in an instance script, a call during it has that asynchronous render as its current render.

```algorithm
hydratable(key, fn)   (server)
1. If the call has no current render, throw a runtime error with code `server_context_required`.
2. Let table be the hydratable table of the current render.
3. If table has an entry for key, then
   a. In development mode, let other be ? Call(fn), and perform ? Serialize(other) ([[ref:sec-hydratable-serialize]]); record the pair of the value of the entry and other in the list of **comparisons** of the render, which SerializeHydratables checks ([[ref:sec-serializehydratables]]).
   b. Return the value of the entry.
4. Let value be ? Call(fn).
5. Perform ? Serialize(value) ([[ref:sec-hydratable-serialize]]).
6. Add an entry for key with value to table.
7. Return value.
```

Because step 5 serializes the value when `hydratable` is called, a value that is not serializable makes `hydratable` itself throw: the exception can be caught by the caller, or by an error boundary ([[ref:sec-svelte-boundary-server]]), in which case the render does not fail and the key has no entry. A value that is not serializable inside a promise is only detected when the promise is fulfilled, and makes the render fail with `hydratable_serialization_failed` (SerializeHydratables).

### Serialize ( value ) {#sec-hydratable-serialize}

**Serializable values** are those that the `uneval` function of the [`devalue`](https://github.com/sveltejs/devalue) library serializes (primitives including `undefined`, `-0`, `NaN`, `Infinity` and BigInts, arrays, plain objects, `Map`, `Set`, `Date`, `RegExp`, `URL`, `URLSearchParams`, `ArrayBuffer`, typed arrays, objects that wrap a primitive value (such as `new Number(1)`), and cyclic or repeated references among them), and promises, at any depth, whose fulfillment value is serializable. Functions, symbols, objects with an own `__proto__` key or with symbol keys, and instances of other classes are not serializable.

```algorithm
Serialize(value)
1. If value, ignoring the fulfillment values of the promises that it contains, is not serializable, throw an exception.
2. Return a serialization of value: a representation from which a value equal to value can be reconstructed, in which each promise that value contains is represented by the serialization of its fulfillment value once the promise is fulfilled.
```

Two values **serialize identically** when their serializations, after every promise that they contain has been fulfilled, are equal. Equal serializations reconstruct equal values: the same primitive values (with `-0`, `NaN` and BigInts preserved), the same keys of plain objects and the same elements and entries of arrays, `Map` and `Set` objects, the same prototypes among the supported classes, and the same structure of repeated and cyclic references. Own properties of an array, a `Map`, a `Set` or a `Date` other than its elements, entries or time value are not part of the serialization: `Object.assign([1], { foo: 2 })` is reconstructed as `[1]`.

### SerializeHydratables ( render ) {#sec-serializehydratables}

```algorithm
SerializeHydratables(render)
1. Let table be the hydratable table of render. If table is empty, return the empty String.
2. For each promise p contained in the value of an entry of table that has not settled when the content of the render has been produced, emit a runtime warning with code `unresolved_hydratable`.
3. For each comparison (value, other) of the render, in the order of the calls of `hydratable` that recorded them, do
   a. Wait until every promise contained in value or in other has settled. If one of them is rejected, or its fulfillment value is not serializable, throw a runtime error with code `hydratable_serialization_failed`.
   b. If value and other do not serialize identically, throw a runtime error with code `hydratable_clobbering`.
4. Wait until every promise contained in the value of an entry of table has settled.
5. If one of them is rejected, or its fulfillment value is not serializable, throw a runtime error with code `hydratable_serialization_failed`.
6. Return the HTML of one `script` element whose text, when executed as a classic script in the document before `hydrate` is called, makes the serialization of every entry of table (key and value) available to `hydratable` on the client ([[ref:sec-hydratable-client]]), and whose attributes are given by [[ref:sec-hydratable-csp]].
```

A promise that only the fulfillment value of another promise contains is contained in the value from the time when that other promise is fulfilled: in step 2, a pending promise counts once, whatever it will be fulfilled with.

A render fails with the first failure in this order: an exception of its content (SerializeHydratables is not performed then, [[ref:sec-rendercomponent]] step 7), the comparisons in the order of the calls, and the entries of the table.

- [[req:api.hydratable.server.value]] During an asynchronous render, a call of `hydratable` with a key that has no entry in the hydratable table MUST call *fn* once and return its result. A call that throws adds no entry, so the next call with the same key calls its *fn* too.
- [[req:api.hydratable.server.same-key]] A call of `hydratable` with a key that has an entry in the hydratable table of the render MUST return the value of that entry, which is the value of the first call that added one, except as [[ref:api.hydratable.server.same-key-throws]] states.
- [[req:api.hydratable.server.same-key-throws]] In development mode, a call of `hydratable` with a key that has an entry MUST throw when *fn* throws, or when the value that *fn* returns is not serializable, ignoring the fulfillment values of the promises that it contains (step 3.a). The entry is not changed.
- [[req:api.hydratable.server.clobbering]] In development mode, when a later call with the same key produces a value that does not serialize identically to that of the entry, including when they differ only in the fulfillment value of a promise, the render MUST fail with a runtime error with code `hydratable_clobbering`, unless a failure that comes first in the order of [[ref:sec-serializehydratables]] (an exception of the content, or an earlier comparison) makes it fail.
- [[req:api.hydratable.server.clobbering-equal]] Later calls with the same key whose values serialize identically MUST NOT make the render fail, even when their promises settle at different times.
- [[req:api.hydratable.server.context]] Calling `hydratable` when the call has no current render, including during a synchronous render that was not started by code of an asynchronous render, outside any render, and from a function created during a render but called from code that is not part of any render, MUST throw a runtime error with code `server_context_required`.
- [[req:api.hydratable.server.async-context]] Calling `hydratable` after an `await` in an instance script, or in a component rendered after asynchronous work, MUST add the entry to the hydratable table of the render that is being performed.
- [[req:api.hydratable.server.isolation]] Concurrent asynchronous renders MUST have independent hydratable tables: a call of `hydratable` in one render never returns, compares with or transfers a value of another render.
- [[req:api.hydratable.server.script]] When the hydratable table of a render is not empty, the `head` of the server output MUST start, after inter-element white space, with one `script` element that transfers the entries to the client as specified by SerializeHydratables; when it is empty, no such element is added.
- [[req:api.hydratable.server.promise]] The render MUST wait for every promise contained in a hydratable value, and the transferred value MUST contain, at the place of each promise, a promise fulfilled with the reconstruction of its fulfillment value.
- [[req:api.hydratable.server.rejected]] When a promise contained in a hydratable value is rejected, the render MUST fail with a runtime error with code `hydratable_serialization_failed`, unless a failure that comes first in the order of [[ref:sec-serializehydratables]] (an exception of the content, or a failed comparison) makes it fail.
- [[req:api.hydratable.server.unserializable]] When the value returned by *fn* is not serializable, ignoring the fulfillment values of the promises that it contains, the call of `hydratable` MUST throw; the exception propagates to the caller like any other exception of the component, and the value is not added to the table.
- [[req:api.hydratable.server.unserializable-promise]] When the fulfillment value of a promise contained in a hydratable value is not serializable, `hydratable` MUST NOT throw because of it, and the render MUST fail with a runtime error with code `hydratable_serialization_failed`.
- [[req:api.hydratable.server.unresolved]] When a promise contained in a hydratable value has not settled once the content of the render has been produced (because no part of the rendered content awaited it), the implementation MUST emit a runtime warning with code `unresolved_hydratable`, and still wait for it as specified above. A promise that has settled by then, for example because the instance script awaited it, or that no entry of the table contains, for example because the call of `hydratable` threw, MUST NOT cause the warning.
- [[req:api.hydratable.server.escape]] The text of the `script` element MUST NOT contain the sequence `</script`, compared ASCII case-insensitively (as the HTML tokenizer compares it when it ends script data), or the sequence `<!--`, produced by a serialized key or value, whatever the strings contained in the keys and values.

> NOTE: The reference implementation also emits `unresolved_hydratable` in two cases in which every hydratable value was used: when the instance script awaited the promise and nothing in the template waits for the rest of the script, because the content is complete a few microtasks before the runtime takes note that the promise has settled; and for a promise in a value for which `hydratable` threw. These are defects; the tests `18-ssr-hydration/hydratable-server-unresolved-awaited-script`, `18-ssr-hydration/hydratable-server-unresolved-awaited-script-dev` and `18-ssr-hydration/hydratable-server-unresolved-no-entry` are expected failures.

Which exception `hydratable` throws for a value that is not serializable (the reference propagates the exception of `devalue`), whether *fn* is called again for a key that is already in the table in production mode, the text of the `script` element, and what happens when `hydratable` is called after the content of the render has been produced, from asynchronous work that was started by the render, that nothing in the content waits for, and that therefore still runs in its asynchronous execution context, are implementation-defined (Annex E). In the last case the reference does not throw and adds the entry to the table of the render: the entry is transferred when the call is made while SerializeHydratables still waits for a promise, and it is never serialized when the call is made after the render has completed.

## Content Security Policy {#sec-hydratable-csp}

The `script` element of SerializeHydratables is an inline script, which a [Content Security Policy](https://www.w3.org/TR/CSP3/) may block. The `csp` option of `render` ([[ref:sec-render-options]]) allows it:

- [[req:api.hydratable.csp.nonce]] When the `csp` option has a non-empty `nonce` String, the `script` element MUST have a `nonce` attribute whose value is that String.
- [[req:api.hydratable.csp.nonce-empty]] A `nonce` that is the empty String MUST behave as an absent `nonce`: the `script` element has no `nonce` attribute, and the `csp` option may also have a truthy `hash` ([[ref:api.render.csp-invalid]]).

The value of `nonce` SHOULD match the `base64-value` production of [CSP3](https://www.w3.org/TR/CSP3/#grammardef-base64-value), whose characters never need escaping in an attribute value. The `nonce` attribute produced for a value that contains characters that need escaping in an attribute value (`"`, `&`, `<`) is implementation-defined (Annex E).

> NOTE: The reference implementation inserts the nonce into the attribute without escaping it, so a nonce that contains `"` produces markup whose `nonce` attribute is a prefix of the given String.
- [[req:api.hydratable.csp.hash]] When the `csp` option has a truthy `hash`, the `hashes.script` list of the awaited render result MUST contain, for the `script` element, the String `sha256-` followed by the base64 encoding of the SHA-256 digest of the UTF-8 encoding of the text of the element, and the element MUST NOT have a `nonce` attribute.
- [[req:api.hydratable.csp.none]] Without the `csp` option, the `script` element MUST NOT have a `nonce` attribute and `hashes.script` MUST be empty.

## Runtime semantics: client {#sec-hydratable-client}

```algorithm
hydratable(key, fn)   (client)
1. If the runtime is hydrating, then
   a. If the entries transferred by the server include key, return the transferred value for key (a deserialized copy of the server value, in which each promise is a promise for the deserialized fulfillment value).
   b. In development mode, throw a runtime error with code `hydratable_missing_but_required`.
   c. Emit a runtime warning with code `hydratable_missing_but_expected`.
2. Return ? Call(fn).
```

- [[req:api.hydratable.client.transferred]] During hydration, when the server transferred a value for the key, `hydratable` MUST return a deserialized copy of it (equal under the serialization) and MUST NOT call *fn*.
- [[req:api.hydratable.client.not-hydrating]] When the runtime is not hydrating (in an instance created by `mount`, or after hydration has finished), `hydratable` MUST call *fn* and return its result.
- [[req:api.hydratable.client.missing-dev]] In development mode, during hydration, when the server transferred no value for the key, `hydratable` MUST throw a runtime error with code `hydratable_missing_but_required`.
- [[req:api.hydratable.client.missing-prod]] In production mode, during hydration, when the server transferred no value for the key, `hydratable` MUST emit a runtime warning with code `hydratable_missing_but_expected`, then call *fn* and return its result.

The mechanism by which the executed `script` element makes the values available (the reference stores them in a `Map` on a global property of `window`) is implementation-defined (Annex E). The values are available only if the `head` of the server output was inserted in the document so that its `script` element runs before `hydrate` is called.

Whether a call of `hydratable` that an instance script makes after an `await`, while the instance is being hydrated, counts as made during hydration (and therefore returns the transferred value) is implementation-defined (Annex E). The reference does not treat it as made during hydration: it calls *fn* and does not emit a warning or throw. A component that needs the transferred value should call `hydratable` before its first `await`, as in the example at the start of this clause.
