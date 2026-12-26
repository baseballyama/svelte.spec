---
id: sec-mediaquery
title: MediaQuery
---

A `MediaQuery` object exposes whether a [media query](https://drafts.csswg.org/mediaqueries/) matches as its property `current`, which is a reactive read on the client.

## MediaQuery ( query [ , fallback ] ) {#sec-mediaquery-constructor}

In the client variant:

```algorithm
MediaQuery(query, fallback)
1. If NewTarget is undefined, throw a TypeError exception.
2. Let finalQuery be NormalizeMediaQuery(query).
3. Let list be ? Call(? Get(window, "matchMedia"), window, « finalQuery »).
4. Let O be ? OrdinaryCreateFromConstructor(NewTarget, "%MediaQuery.prototype%", « [[List]], [[Subscribe]] »).
5. Set O.[[List]] to list.
6. Set O.[[Subscribe]] to createSubscriber(start), where start is a new function with parameter update whose steps are:
   a. Return AddManagedListener(list, "change", update) ([[ref:sec-addmanagedlistener]]), a function that removes the listener.
7. Return O.
```

The argument fallback is not used by the client variant.

### NormalizeMediaQuery ( query ) {#sec-normalizemediaquery}

```algorithm
NormalizeMediaQuery(query)
1. If query contains a code unit "(" followed by one or more code units that are not line terminators and then a code unit ")", return query.
2. Let words be the result of splitting query at every maximal run of white space and "," code units.
3. If some element of words is one of "all", "print", "screen", "and", "or", "not", "only", return query.
4. Return the string-concatenation of "(", query and ")".
```

The comparison of step 3 is case-sensitive.

### The current accessor of MediaQuery instances {#sec-mediaquery-current}

In the client variant, a `MediaQuery` instance has an accessor property `current`, reached through its prototype chain. Whether the accessor is defined on `MediaQuery.prototype` or on another object of the prototype chain is implementation-defined ([[ref:sec-createreactivevalue]]); in the reference implementation it is defined on the prototype of an internal superclass of `MediaQuery`, and `MediaQuery.prototype` has no own property `current`. Its getter performs the following steps:

```algorithm
1. Let O be the this value.
2. Perform ? Call(O.[[Subscribe]], undefined).
3. Return ? Get(O.[[List]], "matches").
```

In the server variant, `new MediaQuery(query, fallback)` creates an object whose own data property `current` has the value fallback, or false if fallback is undefined; `window.matchMedia` is not called.

- [[req:lib.reactivity.mediaquery.normalize]] The constructor MUST pass to `window.matchMedia` the query wrapped in parentheses, unless it already contains a parenthesized part (as defined by step 1 of [[ref:sec-normalizemediaquery]]: `()` is not one) or one of the words `all`, `print`, `screen`, `and`, `or`, `not`, `only` (as a whole word separated by white space or commas), in which case it MUST pass the query unchanged.
- [[req:lib.reactivity.mediaquery.construct]] `window.matchMedia` MUST be called once, by the constructor.
- [[req:lib.reactivity.mediaquery.current]] `current` MUST return the `matches` property of the media query list, also outside a reaction.
- [[req:lib.reactivity.mediaquery.reactive]] A reaction that read `current` MUST re-run when the media query list fires a `change` event, also when the event is fired during the run that read `current`. A derived that is being evaluated when the event is fired is excepted, whether it read `current` itself or read a derived that did, as in [[ref:lib.reactivity.subscriber.update]]; a derived that it read is evaluated again when it is next read.

> NOTE: When the first run of an effect reads `current` and then makes the list fire `change`, the reference implementation does not run the effect again; in later runs it does. This is a defect ([[ref:sec-annex-f-inv-read-version]]); the test `20-stdlib-reactivity/mediaquery-change-in-first-run` is an expected failure.

- [[req:lib.reactivity.mediaquery.listener]] The `change` listener MUST be added when the first reaction reads `current` and removed when no reaction depends on `current` any longer ([[ref:lib.reactivity.subscriber.stop]]).
- [[req:lib.reactivity.mediaquery.server]] In the server variant, `current` MUST be the fallback argument, or false when it is undefined.

> NOTE: Because the server cannot evaluate media queries, a component that renders `current` may render different content on the server and on the client. Hydration does not repair such text ([[ref:sec-ssr]]).
