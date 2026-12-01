---
id: sec-svelteurlsearchparams
title: SvelteURLSearchParams
---

`SvelteURLSearchParams` is a subclass of `URLSearchParams` ([URL Standard, interface URLSearchParams](https://url.spec.whatwg.org/#interface-urlsearchparams)). In the client variant, an instance has the internal state of a `URLSearchParams` object (its **list** of name-value pairs) and the following internal slots:

| Slot | Value |
|---|---|
| [[VersionSource]] | a source holding a counter: written whenever the list changes |
| [[URLObject]] | the `SvelteURL` whose `searchParams` the instance is ([[ref:sec-svelteurl]]), or null |
| [[Updating]] | Boolean, initially false: whether the instance is synchronizing with [[URLObject]] |

In the server variant, `SvelteURLSearchParams` behaves as `URLSearchParams` ([[ref:lib.reactivity.variants.server-builtins]]).

## SvelteURLSearchParams ( [ init ] ) {#sec-svelteurlsearchparams-constructor}

```algorithm
SvelteURLSearchParams(init)
1. If NewTarget is undefined, throw a TypeError exception.
2. Let params be ? Construct(%URLSearchParams%, « init », NewTarget).
3. Set params.[[VersionSource]] to CreateSource(0).
4. Set params.[[URLObject]] to ConstructingURL (null unless the constructor is called by step 6 of the SvelteURL constructor, [[ref:sec-svelteurl-constructor]]).
5. Set params.[[Updating]] to false.
6. Return params.
```

- [[req:lib.reactivity.params.constructor]] `new SvelteURLSearchParams(init)` MUST accept the same arguments as `new URLSearchParams(init)` (a string with or without a leading `?`, a sequence of pairs, a record, or nothing) and create the same list.

## Reading {#sec-svelteurlsearchparams-reading}

For each name *m* of « `get`, `getAll`, `has`, `keys`, `values`, `entries`, `forEach`, `toString` », `SvelteURLSearchParams.prototype[m]` performs the following steps when called with arguments *args*:

```algorithm
1. Let params be the this value.
2. Perform ? RequireInternalSlot(params, [[VersionSource]]).
3. Perform Get(params.[[VersionSource]]).
4. Return ? Call(%URLSearchParams.prototype%[m], params, args).
```

The getter `size` of `SvelteURLSearchParams.prototype` performs the same steps with the built-in `size` getter. `SvelteURLSearchParams.prototype[@@iterator]` returns ? Invoke(params, "entries").

- [[req:lib.reactivity.params.read]] A reaction that called `get`, `getAll`, `has`, `keys`, `values`, `entries`, `forEach` or `toString`, read `size`, or iterated the instance MUST re-run when the list is changed by `append`, `delete`, `set` or `sort`.

## Writing {#sec-svelteurlsearchparams-writing}

### UpdateURL ( params ) {#sec-svelteurlsearchparams-updateurl}

```algorithm
UpdateURL(params)
1. If params.[[URLObject]] is null or params.[[Updating]] is true, return.
2. Set params.[[Updating]] to true.
3. Let query be ! Call(%URLSearchParams.prototype.toString%, params).
4. If query is the empty String, let search be the empty String; otherwise let search be the string-concatenation of "?" and query.
5. Perform ? Set(params.[[URLObject]], "search", search, true).
6. Set params.[[Updating]] to false.
```

Step 5 uses the `search` setter of `SvelteURL`, which updates the URL and notifies its readers ([[ref:sec-svelteurl-setters]]).

### SvelteURLSearchParams.prototype.append ( name, value ) {#sec-svelteurlsearchparams-append}

```algorithm
1. Let params be the this value.
2. Perform ? RequireInternalSlot(params, [[VersionSource]]).
3. Perform ? CheckMutation(params.[[VersionSource]]).
4. Perform ? Call(%URLSearchParams.prototype.append%, params, « name, value »).
5. Perform ? UpdateURL(params).
6. Perform IncrementSource(params.[[VersionSource]]).
```

### SvelteURLSearchParams.prototype.delete ( name [ , value ] ) {#sec-svelteurlsearchparams-delete}

```algorithm
1. Let params be the this value.
2. Perform ? RequireInternalSlot(params, [[VersionSource]]).
3. Perform ? CheckMutation(params.[[VersionSource]]).
4. Let had be ? Call(%URLSearchParams.prototype.has%, params, « name, value »).
5. Perform ? Call(%URLSearchParams.prototype.delete%, params, « name, value »).
6. If had is true, then
   a. Perform ? UpdateURL(params).
   b. Perform IncrementSource(params.[[VersionSource]]).
```

### SvelteURLSearchParams.prototype.set ( name, value ) {#sec-svelteurlsearchparams-set}

```algorithm
1. Let params be the this value.
2. Perform ? RequireInternalSlot(params, [[VersionSource]]).
3. Perform ? CheckMutation(params.[[VersionSource]]).
4. Let previous be ? Call(%URLSearchParams.prototype.getAll%, params, « name »).
5. Perform ? Call(%URLSearchParams.prototype.set%, params, « name, value »).
6. Let current be ! Call(%URLSearchParams.prototype.getAll%, params, « name »).
7. If previous and current differ in length or in any element, then
   a. Perform ? UpdateURL(params).
   b. Perform IncrementSource(params.[[VersionSource]]).
```

### SvelteURLSearchParams.prototype.sort ( ) {#sec-svelteurlsearchparams-sort}

```algorithm
1. Let params be the this value.
2. Perform ? RequireInternalSlot(params, [[VersionSource]]).
3. Perform ? CheckMutation(params.[[VersionSource]]).
4. Perform ! Call(%URLSearchParams.prototype.sort%, params).
5. Perform ? UpdateURL(params).
6. Perform IncrementSource(params.[[VersionSource]]).
```

`sort` notifies even when it leaves the order unchanged; whether an implementation does so is implementation-defined.

- [[req:lib.reactivity.params.no-change]] `set(name, value)` when the values of `name` are already exactly « value », and `delete(name)` or `delete(name, value)` when no pair matches, MUST NOT re-run any reaction.
- [[req:lib.reactivity.params.set-collapse]] `set(name, value)` MUST notify when it changes the list of values of `name`, even when the values joined into one string are unchanged (for example from « "ab", "c" » to « "abc" »).
- [[req:lib.reactivity.params.write-no-read]] The writing methods MUST NOT read [[VersionSource]]: a reaction that only writes an instance does not depend on it.

### ReplaceParams ( params, source ) {#sec-svelteurlsearchparams-replace}

ReplaceParams is used by `SvelteURL` when its query changes ([[ref:sec-svelteurl-setters]]).

```algorithm
ReplaceParams(params, source)
1. If params.[[Updating]] is true, return.
2. If ! Call(%URLSearchParams.prototype.toString%, source) is ! Call(%URLSearchParams.prototype.toString%, params), return.
3. Perform ? CheckMutation(params.[[VersionSource]]).
4. Set params.[[Updating]] to true.
5. Replace the list of params with a copy of the list of source.
6. Perform IncrementSource(params.[[VersionSource]]).
7. Set params.[[Updating]] to false.
```
