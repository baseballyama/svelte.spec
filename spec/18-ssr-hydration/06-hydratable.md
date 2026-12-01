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

```algorithm
hydratable(key, fn)   (server)
1. If there is no current asynchronous render (hydratable is called outside of the rendering of a component that is awaited, or during a synchronous render), throw a runtime error with code `server_context_required`.
2. Let table be the hydratable table of the current render.
3. If table has an entry for key, then
   a. In development mode, let other be ? Call(fn); once the promises in other and in the entry have settled, if Serialize(other) differs from Serialize(entry value), the render fails with a runtime error with code `hydratable_clobbering`.
   b. Return the value of the entry.
4. Let value be ? Call(fn).
5. Add an entry for key with value to table.
6. Return value.
```

**Serializable values** are those that the `uneval` function of the `devalue` library serializes (primitives including `undefined`, `-0`, `NaN`, `Infinity` and BigInts, arrays, plain objects, `Map`, `Set`, `Date`, `RegExp`, `URL`, typed arrays, and cyclic or repeated references among them), and promises, at any depth, whose fulfillment value is serializable. Functions, symbols and instances of other classes are not serializable.

### SerializeHydratables ( render ) {#sec-serializehydratables}

```algorithm
SerializeHydratables(render)
1. Let table be the hydratable table of render. If table is empty, return the empty String.
2. For each promise p contained in the value of an entry of table that has not settled when the content of the render has been produced, emit a runtime warning with code `unresolved_hydratable`.
3. Wait until every promise contained in the value of an entry of table has settled.
4. If one of them is rejected, throw a runtime error with code `hydratable_serialization_failed`.
5. If the value of an entry is not serializable, throw an exception.
6. Return the HTML of one `script` element whose text, when executed as a classic script in the document before `hydrate` is called, makes every entry of table (key and value) available to `hydratable` on the client ([[ref:sec-hydratable-client]]), and whose attributes are given by [[ref:sec-hydratable-csp]].
```

- [[req:api.hydratable.server.value]] During an asynchronous render, the first call of `hydratable` with a key MUST call *fn* once and return its result.
- [[req:api.hydratable.server.same-key]] Later calls of `hydratable` with the same key during the same render MUST return the value of the first call.
- [[req:api.hydratable.server.clobbering]] In development mode, when a later call with the same key produces a value whose serialization differs from that of the first call, the render MUST fail with a runtime error with code `hydratable_clobbering`.
- [[req:api.hydratable.server.clobbering-equal]] Later calls with the same key whose values serialize identically MUST NOT make the render fail.
- [[req:api.hydratable.server.context]] Calling `hydratable` outside an asynchronous render, including during a synchronous render and outside any render, MUST throw a runtime error with code `server_context_required`.
- [[req:api.hydratable.server.script]] When the hydratable table of a render is not empty, the `head` of the server output MUST start with one `script` element that transfers the entries to the client as specified by SerializeHydratables; when it is empty, no such element is added.
- [[req:api.hydratable.server.promise]] The render MUST wait for every promise contained in a hydratable value, and the transferred value MUST contain, at the place of each promise, a promise fulfilled with the serialization of its fulfillment value.
- [[req:api.hydratable.server.rejected]] When a promise contained in a hydratable value is rejected, the render MUST fail with a runtime error with code `hydratable_serialization_failed`.
- [[req:api.hydratable.server.unserializable]] When a hydratable value is not serializable, the render MUST fail.
- [[req:api.hydratable.server.unresolved]] When a promise contained in a hydratable value has not settled once the content of the render has been produced (because no part of the rendered content awaited it), the implementation MUST emit a runtime warning with code `unresolved_hydratable`, and still wait for it as specified above.
- [[req:api.hydratable.server.escape]] The text of the `script` element MUST NOT contain the sequence `</script` or `<!--` produced by a serialized value, whatever the strings contained in the values.

Which exception is thrown for a value that is not serializable (the reference propagates the exception of `devalue`), whether *fn* is called again for a key that is already in the table in production mode, and the text of the `script` element, are implementation-defined (Annex E).

## Content Security Policy {#sec-hydratable-csp}

The `script` element of SerializeHydratables is an inline script, which a [Content Security Policy](https://www.w3.org/TR/CSP3/) may block. The `csp` option of `render` ([[ref:sec-render-options]]) allows it:

- [[req:api.hydratable.csp.nonce]] When the `csp` option has a `nonce` String, the `script` element MUST have a `nonce` attribute whose value is that String.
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
