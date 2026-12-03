---
id: sec-svelteurl
title: SvelteURL
---

`SvelteURL` is a subclass of `URL` ([URL Standard, interface URL](https://url.spec.whatwg.org/#url-class)). In the client variant, an instance has the internal state of a `URL` object (its URL record and its own built-in query object) and the following internal slots:

| Slot | Value |
|---|---|
| [[ProtocolSource]], [[UsernameSource]], [[PasswordSource]], [[HostnameSource]], [[PortSource]], [[PathnameSource]], [[HashSource]], [[SearchSource]] | one **component source** per component: a source holding the value of the built-in getter of the same name (`protocol`, `username`, ...) |
| [[HrefSource]], [[OriginSource]] | sources holding the values of the built-in getters `href` and `origin` |
| [[SearchParams]] | a `SvelteURLSearchParams` ([[ref:sec-svelteurlsearchparams]]) |

In the server variant, `SvelteURL` behaves as `URL` ([[ref:lib.reactivity.variants.server-builtins]]).

The **component names** are `protocol`, `username`, `password`, `hostname`, `port`, `pathname`, `hash` and `search`. For a component name *c*, [[*c*Source]] denotes its component source and %URL.prototype%.*c* the built-in accessor property.

## SvelteURL ( url [ , base ] ) {#sec-svelteurl-constructor}

ConstructingURL is an agent-wide value, initially null.

```algorithm
SvelteURL(url, base)
1. If NewTarget is undefined, throw a TypeError exception.
2. Let parsed be ? Construct(%URL%, « url, base »).
3. Let O be ? Construct(%URL%, « parsed », NewTarget).
4. For each component name c, set O.[[cSource]] to CreateSource(the value of the built-in getter c of O). Set O.[[HrefSource]] and O.[[OriginSource]] to CreateSource(the value of the built-in getter `href`, respectively `origin`, of O).
5. Set ConstructingURL to O.
6. Set O.[[SearchParams]] to ! Construct(%SvelteURLSearchParams%, « the built-in searchParams object of parsed »).
7. Set ConstructingURL to null.
8. Return O.
```

- [[req:lib.reactivity.url.constructor]] `new SvelteURL(url, base)` MUST accept the same arguments as `new URL(url, base)`, including a `URL` or `SvelteURL` object as url, and MUST throw a `TypeError` when the URL cannot be parsed.

## Getters {#sec-svelteurl-getters}

For each component name *c*, the getter *c* of `SvelteURL.prototype` performs:

```algorithm
1. Let O be the this value.
2. Perform ? RequireInternalSlot(O, [[cSource]]).
3. Return Get(O.[[cSource]]).
```

The getters that combine components read all the components they depend on:

| Getter | Reads | Returns |
|---|---|---|
| `host` | [[HostnameSource]], [[PortSource]] | the built-in `host` of O |
| `origin` | [[ProtocolSource]], [[HostnameSource]], [[PortSource]], [[OriginSource]] | the built-in `origin` of O |
| `href` | all eight component sources, [[HrefSource]] | the built-in `href` of O |

The components do not determine `href` and `origin`: a query or fragment that is empty is not shown by `search` and `hash` but is part of `href` (`https://a.test/p?` and `https://a.test/p` have the same components), and the origin of a `blob:` URL comes from its path. [[HrefSource]] and [[OriginSource]] make the readers of `href` and `origin` depend on their values.

The getter `searchParams` returns O.[[SearchParams]] and reads no source. `SvelteURL.prototype.toString()` and `SvelteURL.prototype.toJSON()` return ? Get(O, "href").

- [[req:lib.reactivity.url.component]] A reaction that read one of the component getters MUST re-run when a write changes that component, and MUST NOT re-run when a write changes only other components.
- [[req:lib.reactivity.url.composite]] A reaction that read `href`, `toString()` or `toJSON()` MUST re-run when any component changes; one that read `host` when the hostname or the port changes; one that read `origin` when the protocol, the hostname or the port changes. A reaction that read `href`, `toString()`, `toJSON()` or `origin` MUST also re-run when a write changes the value that it returned, also when no component changed (for example `search = '?'` on a URL without a query, or a `blob:` URL whose path changes the origin).
- [[req:lib.reactivity.url.search-params-identity]] `url.searchParams` MUST always return the same object, which is an instance of `SvelteURLSearchParams`.

## Setters {#sec-svelteurl-setters}

For each component name *c* other than `search`, and for `host` and `href`, the setter of `SvelteURL.prototype` performs the following steps when called with value *V*:

```algorithm
1. Let O be the this value.
2. Let affected be the component names written by the setter: « hostname, port » for host; « protocol, port » for protocol; all eight for href; « c » otherwise.
3. Perform ? RequireInternalSlot(O, [[the first element of affected]Source]).
4. Perform ? CheckMutation(O.[[the first element of affected]Source]).
5. Perform ? the built-in setter of the same name with O as this value and V as argument.
6. For each component name a of affected, perform InternalSet(O.[[aSource]], the value of the built-in getter a of O). Then perform InternalSet(O.[[HrefSource]], the value of the built-in getter `href` of O) and InternalSet(O.[[OriginSource]], the value of the built-in getter `origin` of O).
7. If the setter is href, perform ? ReplaceParams(O.[[SearchParams]], the built-in searchParams object of O).
```

The setter `search` performs steps 1 and 3 to 6 with affected « search », and then ? ReplaceParams(O.[[SearchParams]], the built-in searchParams object of O). For href, the first element of affected is `protocol`.

- [[req:lib.reactivity.url.set-same]] A setter that leaves a component unchanged (after the normalization performed by the built-in setter, for example `pathname = 'p'` when the pathname is `/p`) MUST NOT re-run the reactions that read that component.
- [[req:lib.reactivity.url.protocol-port]] Setting `protocol` to a scheme whose default port is the current port MUST re-run the reactions that read `port`.
- [[req:lib.reactivity.url.url-to-params]] Setting `search` or `href` MUST replace the list of `url.searchParams` with the new query; the reactions that read `url.searchParams` MUST re-run if and only if the serialization of the list changed.
- [[req:lib.reactivity.url.params-to-url]] A change of the list of `url.searchParams` by `append`, `delete`, `set` or `sort` MUST update the query of the URL (to the empty string when the list becomes empty) and re-run the reactions that read `search`, `href`, `toString()` or `toJSON()` if the query changed.
