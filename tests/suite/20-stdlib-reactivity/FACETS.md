# Facet checklist: 20-stdlib-reactivity

One section per requirement of `spec/20-stdlib-reactivity`. Each line is a facet (pos = positive case, bnd = boundary or edge input, neg = negative or error path, mode, ctx = interaction with other constructs, dyn = dynamic update, alg = algorithm branch) followed by the tests that cover it, or `n/a` with the reason. Test names are directories of this folder unless prefixed with another area. Tests marked (EF) are expected failures of the reference implementation (see `tests/adapters/reference.expected-failures.json`).

Mode conventions:

- Module tests (`main.svelte.js`) run in the client and the server mode. In the server mode only `testServer` runs; tests without it check the client variant only, and the server variant is covered by the dedicated `*-server` tests and by `server-builtins`. The module tests of `writable`, `readable`, `derived`, `readonly` and `get` (`writable-*`, `readable-*`, `derived-*`, `readonly`, `get-value`) run the same checks in both variants (`test: run, testServer: run`), because the spec gives `svelte/store` the same behavior in both. `derived-diamond-many` fails in both variants (the reference defect of Annex F `sec-annex-f-store-diamond`; the expected-failures file lists only its client mode).
- Component tests run in client, server and hydrate unless restricted (the reason is in the description). Tests are compiled in production mode unless `dev: true`; development mode is covered where behavior differs (constructor validation) and once for the whole class set (`builtins-dev-mode`).
- Legacy mode: the classes and bridges have no mode-specific behavior; `map-template-legacy` and `store-bridges-legacy` check that they work in a legacy component. For unsafe mutation, CheckMutation returns at step 3 when the runes flag is false, so a write made while a block effect of a legacy component evaluates its expression is allowed: `unsafe-mutation-legacy`.
- `experimental.async`: only the unsafe-mutation check depends on it (step 4 of CheckMutation includes async reactions); `unsafe-mutation-async-derived` writes a SvelteMap in an async derived before its first `await` (it kills the mutant that drops ASYNC from the check, verified on a scratch copy of the reference), and `unsafe-mutation-refused-writes-async` repeats the refused-writes test with the option on (its deriveds are synchronous, so it does not exercise the async-reaction branch). Other requirements are n/a (no async code path).
- Diagnostic codes: no test reads an error code in its own code. The `*-unsafe-mutation` tests and `subscriber-update-unsafe` catch any error (language level); the code `state_unsafe_mutation` is checked by the `unsafe-mutation-code-*` tests, which let the error escape the flush and declare `runtimeError`, so the harness reads the code with `adapter.errorCode` (as in 15-components).

## Variants and common operations ([[sec-stdlib-reactivity]])

### lib.reactivity.variants.server-builtins
- pos (Map, Set, Date, URL, URLSearchParams behave as built-ins on the server): server-builtins
- mode (server render of a component that uses the classes): map-template, set-template, date-template, url-template, builtins-iterators (server mode)
- neg (server constructors validate like the natives): map-constructor-falsy, set-constructor-falsy, map-constructor-string-entry

### lib.reactivity.owned.derived
- pos per class: map-owned-in-derived, set-owned-in-derived, date-owned-in-derived, url-owned-in-derived (including searchParams), params-owned-in-derived
- ctx (all classes in one derived; a source created lazily by a nested derived still belongs to the instance): unsafe-mutation-refused-writes, 07-reactivity/derived-owned-proxy-mutation-allowed
- mode (experimental.async on, synchronous deriveds): unsafe-mutation-refused-writes-async

### lib.reactivity.owned.effect
- pos: map-owned-in-effect, set-owned-in-effect, date-url-owned-in-effect (SvelteDate, SvelteURL with its searchParams, SvelteURLSearchParams)

### lib.reactivity.unsafe-mutation
- neg per class, in a derived (any error, no-op writes too): map-unsafe-mutation, set-unsafe-mutation, date-unsafe-mutation, url-unsafe-mutation, params-unsafe-mutation
- neg per class, the code is `state_unsafe_mutation` (runtimeError): unsafe-mutation-code-map, unsafe-mutation-code-set, unsafe-mutation-code-date, unsafe-mutation-code-url, unsafe-mutation-code-params
- neg, every writing method including no-op writes, instance left unchanged: unsafe-mutation-refused-writes
- alg (block effect: {#if} condition and {#each} collection without a call, so the block effects evaluate them themselves, runes; initial and re-evaluated; kills the mutant that drops BLOCK_EFFECT from the check, verified on a scratch copy of the reference): unsafe-mutation-block
- alg (async reaction before its first await, refused; after the await, allowed; initial and re-evaluated): unsafe-mutation-async-derived
- alg, mode (legacy component: runes flag false, the block-effect write is allowed; all modes, initial and re-evaluated): unsafe-mutation-legacy
- bnd (inside untrack it is allowed): map-unsafe-mutation, map-cache-untrack-in-derived, map-cache-untrack-local
- mode (experimental.async on, synchronous deriveds): unsafe-mutation-refused-writes-async
- mode (server): n/a, the server variant has no deriveds that check writes

## svelte/reactivity ([[sec-svelte-reactivity]])

### lib.reactivity.exports
- pos, mode (client and server variants): exports-reactivity

### lib.reactivity.builtins.subclass
- pos per class: map-instanceof-map, set-instanceof-set, date-instanceof-date, url-constructor, params-constructor
- ctx (built-in forEach arguments and this value, delete result): map-set-foreach-args

### lib.reactivity.builtins.iterators
- pos (Map and Set iterators by toString and prototype), mode (client, server, hydrate): builtins-iterators

### lib.reactivity.builtins.shallow
- pos: map-shallow, set-shallow

### lib.reactivity.builtins.untracked
- pos SvelteMap: map-untracked-read
- pos SvelteSet, SvelteDate, SvelteURL, SvelteURLSearchParams: builtins-untracked-all
- ctx (whole-map read outside a reaction does not disconnect readers): map-read-all-keeps-key-sources

### lib.reactivity.builtins.brand
- neg per class: map-brand-check, set-brand-check, date-brand-check, url-brand-check, params-brand-check

## SvelteMap ([[sec-sveltemap]])

### lib.reactivity.map.constructor
- pos (entries in order), bnd (no argument, undefined, null): map-constructor
- bnd (generator, iterable once, dev and prod): set-constructor-generator-dev, set-constructor-generator
- alg (size source initialized from the entries; empty map): map-size-initial

### lib.reactivity.map.constructor-invalid
- neg (dev: non-iterable, falsy non-iterable, non-object entry): map-constructor-invalid-dev
- neg (prod: non-iterable entry): map-constructor-string-entry

### lib.reactivity.map.constructor-unvalidated
- bnd (prod: 0, false, NaN, 0n, empty string): map-constructor-falsy
- bnd (prod: string entry 'ab'): map-constructor-string-entry

### lib.reactivity.map.get-present
- pos (value change, delete, clear): map-get-present
- bnd (value undefined): map-undefined-value
- dyn (re-insertion after delete): map-delete-reinsert
- alg (key source created by set only; by a whole-map read): map-set-unread-key, map-read-all-keeps-key-sources
- ctx (template, each block): map-template; (legacy template): map-template-legacy; (dev): builtins-dev-mode

### lib.reactivity.map.get-present-isolated
- pos (other key added, changed, deleted): map-get-present-isolated
- dyn (other key deleted and re-inserted): map-delete-reinsert

### lib.reactivity.map.get-absent
- pos (get and has): map-get-absent
- bnd (key deleted, then re-added: the get and has readers re-run with the exact new value): map-delete-reinsert, map-undefined-value
- ctx (cache filled inside untrack in a derived): map-cache-untrack-in-derived, map-cache-untrack-local

### lib.reactivity.map.keys
- pos (add, delete, clear): map-keys
- neg (absent delete, empty clear): map-delete-absent, map-clear-empty
- alg (value change of a key without readers, step 8 with s.reactions empty): map-set-unread-key

### lib.reactivity.map.values
- pos (values, entries, forEach, for...of; add, delete, clear, value change): map-values-entries
- ctx (each block): map-template; legacy: map-template-legacy

### lib.reactivity.map.size
- pos: map-size
- bnd (empty constructed map; deletion of the last constructed entry; clear of a constructed map): map-size-initial
- neg (value change does not re-run): map-size

### lib.reactivity.map.set-same
- pos (same object, -0 over +0 stored silently): map-set-same

### lib.reactivity.map.set-nan
- pos: map-set-nan

### lib.reactivity.map.set-returns
- pos: map-set-returns-map

### lib.reactivity.map.delete-absent
- pos/neg (false, no re-run): map-delete-absent; return values: map-set-foreach-args

### lib.reactivity.map.clear-empty
- neg: map-clear-empty

### lib.reactivity.map.getorinsert
- pos, bnd (present key unchanged): map-getorinsert
- dyn (reader re-inserts a deleted key when it re-runs): map-delete-reinsert
- neg (in a derived): unsafe-mutation-refused-writes

### lib.reactivity.map.getorinsertcomputed
- pos (callback called once with the key, not called for a present key): map-getorinsertcomputed
- neg (throws before calling the callback): map-unsafe-mutation, unsafe-mutation-refused-writes
- dyn: map-delete-reinsert

### lib.reactivity.map.getorinsert-tracks
- pos: map-getorinsert, map-getorinsertcomputed, map-delete-reinsert

## SvelteSet ([[sec-svelteset]])

### lib.reactivity.set.constructor
- pos, bnd (duplicates, no argument, undefined, null), neg (truthy non-iterable): set-constructor
- neg (dev, falsy non-iterable): set-constructor-invalid-dev
- bnd (generator, dev and prod): set-constructor-generator-dev, set-constructor-generator
- alg (size source initialized from the elements): set-size-initial

### lib.reactivity.set.constructor-unvalidated
- bnd (prod falsy arguments): set-constructor-falsy

### lib.reactivity.set.has-present
- pos, neg (other elements): set-has-present
- dyn (delete and re-add): set-delete-reinsert
- ctx (template): set-template; dev: builtins-dev-mode

### lib.reactivity.set.has-absent
- pos: set-has-absent; dyn: set-delete-reinsert; ctx: set-template; ctx (a chain of deriveds, elements added until none is absent): set-has-derived-chain

### lib.reactivity.set.iterate
- pos (values, keys, entries, forEach, iteration): set-iterate
- ctx (each block, legacy): set-template, map-template-legacy
- ctx (set created by a $derived class field, deleted from in an onDestroy teardown; the each block follows in the same flush): set-delete-in-teardown

### lib.reactivity.set.size
- pos: set-size; bnd (empty constructed, last element, clear): set-size-initial; ctx: set-template

### lib.reactivity.set.set-methods
- pos (receiver and SvelteSet argument): set-set-methods

### lib.reactivity.set.set-like-result
- pos: set-set-like-result

### lib.reactivity.set.add-present
- pos: set-add-present

### lib.reactivity.set.delete-absent
- pos: set-delete-absent; return values: map-set-foreach-args

### lib.reactivity.set.methods-installed
- pos: set-date-methods-installed
- n/a: before the first construction (implementation-defined, Annex E)

## SvelteDate ([[sec-sveltedate]])

### lib.reactivity.date.constructor
- pos: date-instanceof-date, date-template

### lib.reactivity.date.getter
- pos: date-getter
- alg (every writing method of the host, with its matching reading method): date-every-setter
- bnd (overflow into another field): date-setter-overflow
- ctx (template): date-template; legacy: map-template-legacy

### lib.reactivity.date.getter-isolated
- pos: date-getter; bnd (setSeconds(60) leaves the seconds unchanged): date-setter-overflow

### lib.reactivity.date.getter-read-between
- pos (writes that change the result back, with and without a call of the method outside any reaction in between): date-getter-read-between

### lib.reactivity.date.getter-args
- pos: date-getter-args

### lib.reactivity.date.coercion
- pos (+date, template literal, concatenation): date-coercion

### lib.reactivity.date.shared
- pos: date-shared-deriveds

### lib.reactivity.date.setter-returns
- pos: date-setter-returns, date-every-setter

### lib.reactivity.date.setter-same
- pos: date-setter-same, date-every-setter (every setter called twice); neg (NaN to NaN is a change): date-invalid

### lib.reactivity.date.invalid
- bnd (NaN to NaN): date-invalid

### lib.reactivity.date.methods-installed
- pos: set-date-methods-installed, date-every-setter

### lib.reactivity.date.other-properties
- pos (constructor of the prototype and of an instance, @@toPrimitive), mode (both variants): date-other-properties
- n/a: which other own properties `SvelteDate.prototype` has (implementation-defined, Annex E)

## SvelteURLSearchParams ([[sec-svelteurlsearchparams]])

### lib.reactivity.params.constructor
- pos (string with and without "?", pairs, record, nothing): params-constructor

### lib.reactivity.params.read
- pos (every reading member, every writing method): params-read
- ctx (through url.searchParams, URL-side writes): url-url-to-params, url-template

### lib.reactivity.params.no-change
- pos: params-no-change

### lib.reactivity.params.set-collapse
- pos: params-set-collapse; through a SvelteURL: url-params-write-in-effect

### lib.reactivity.params.write-no-read
- pos: params-write-no-read; through url.searchParams in an effect: url-params-write-in-effect

## SvelteURL ([[sec-svelteurl]])

### lib.reactivity.url.constructor
- pos, neg (invalid URL), bnd (URL and SvelteURL argument): url-constructor

### lib.reactivity.url.component
- pos (each component setter): url-component
- alg (host setter writes hostname and port): url-host-setter
- alg (href setter writes every component): url-href-setter
- bnd (search normalization): url-search-normalize
- pos (value of origin, also blob: and opaque origins): url-origin
- ctx (template): url-template

### lib.reactivity.url.composite
- pos: url-composite
- bnd (origin on a port-only change; on other changes no re-run): url-origin
- alg (host and href setters): url-host-setter, url-href-setter

### lib.reactivity.url.search-params-identity
- pos: url-search-params-identity

### lib.reactivity.url.set-same
- pos: url-set-same; href with an unchanged URL: url-href-setter; search: url-search-normalize

### lib.reactivity.url.protocol-port
- pos: url-protocol-port

### lib.reactivity.url.url-to-params
- pos, neg (serialization unchanged): url-url-to-params; ctx: url-template

### lib.reactivity.url.params-to-url
- pos (append, delete, set, sort; empty list): url-params-to-url; ctx: url-template, url-params-write-in-effect

## createSubscriber ([[sec-createsubscriber]])

### lib.reactivity.subscriber.untracked
- pos (outside a reaction, inside untrack): subscriber-untracked

### lib.reactivity.subscriber.start
- pos: subscriber-start; ctx (object created by a derived): subscriber-instance-in-derived

### lib.reactivity.subscriber.shared
- pos: subscriber-start

### lib.reactivity.subscriber.update
- pos (effects, deriveds read by effects): subscriber-update; legacy template: store-bridges-legacy; dev: builtins-dev-mode

### lib.reactivity.subscriber.update-unsafe
- neg (throws in a derived), bnd (inside untrack it does not throw and re-runs the readers): subscriber-update-unsafe
- neg (the code is `state_unsafe_mutation`, runtimeError): unsafe-mutation-code-subscriber

### lib.reactivity.subscriber.start-untracked
- pos: subscriber-start-untracked

### lib.reactivity.subscriber.stop
- pos (destroyed, after a microtask; restart): subscriber-stop
- pos (re-run without subscribing): subscriber-stop-no-longer-called
- dyn (replaced instance in a derived, stop called once): subscriber-instance-in-derived
- ctx (fromStore and MediaQuery): fromstore-reactive, mediaquery-listener, fromstore-template-branches

### lib.reactivity.subscriber.rerun
- pos: subscriber-rerun

### lib.reactivity.subscriber.resubscribe-derived
- pos: subscriber-resubscribe-derived; through fromStore in a template: fromstore-template-branches

### lib.reactivity.subscriber.server
- pos: subscriber-server

## MediaQuery ([[sec-mediaquery]])

### lib.reactivity.mediaquery.normalize
- pos, bnd (every keyword alone and combined, commas and white space, case, `notprint`, empty and line-break parentheses): mediaquery-normalize

### lib.reactivity.mediaquery.construct
- pos: mediaquery-current

### lib.reactivity.mediaquery.current
- pos (outside a reaction too): mediaquery-current

### lib.reactivity.mediaquery.reactive
- pos: mediaquery-reactive; ctx (component): mediaquery-component

### lib.reactivity.mediaquery.listener
- pos: mediaquery-listener

### lib.reactivity.mediaquery.server
- pos (fallback, default false, matchMedia not called): mediaquery-server, mediaquery-component

## svelte/reactivity/window ([[sec-svelte-reactivity-window]])

### lib.window.exports
- pos, mode: window-exports

### lib.window.value
- pos: window-values

### lib.window.scroll
- pos, listener removal: window-scroll

### lib.window.resize
- pos, neg (other events): window-resize; ctx (component): window-component

### lib.window.online
- pos (both events): window-online

### lib.window.screen
- pos (polled per frame): window-screen-position
- pos (polling stops when the last reader is gone; restarts): window-screen-stop

### lib.window.dpr
- pos (re-watching the new ratio): window-device-pixel-ratio
- neg (change event with an unchanged ratio does not re-run; the test first changes the ratio and back so that the stored ratio does not depend on earlier tests of the worker): window-dpr-same-ratio

### lib.window.server
- pos: window-server, window-component (server render; upstream server-side-rendering/reactivity-window)

## svelte/store ([[sec-svelte-store]])

### lib.store.exports
- pos, mode: store-exports

### lib.store.queue.reentrant
- pos: writable-reentrant-set
- mode (server variant): the same tests, through testServer

### lib.store.queue.snapshot
- pos: writable-unsubscribe-during-notification
- n/a: a throwing subscriber (implementation-defined state, Annex E)
- mode (server variant): the same tests, through testServer

### lib.store.safe-not-equal
- pos (primitives, NaN, objects, functions, null, undefined, -0): writable-safe-not-equal
- through update: writable-update-safe-not-equal
- through derived: derived-object-result, derived-unchanged-dependency
- mode (server variant): the same tests, through testServer

### lib.store.subscribe-to-store
- pos (object with unsubscribe, for get and derived): derived-observable
- mode (server variant): the same tests, through testServer

### lib.store.untracked-subscribe
- pos: get-untracked
- mode (server variant): n/a, the server variant has no reactions to add dependencies to

### lib.store.writable.shape / lib.store.writable.initial
- pos (undefined initial value too): writable-shape
- edge (run sets the store in its first call): writable-set-during-first-run; (in start, during a delivery, in an invalidate callback): writable-first-run-set-delivered-later
- mode (server variant): the same tests, through testServer

### lib.store.writable.set
- pos: writable-set-notifies; dyn (after unsubscribe nothing): writable-unsubscribed-not-notified
- edge (-0 on 0; queue not empty; store not started): writable-set-negative-zero, writable-first-run-set-delivered-later, writable-stop-subscribes-again
- mode (server variant): the same tests, through testServer

### lib.store.writable.order
- pos (duplicate function): writable-set-notifies
- mode (server variant): the same tests, through testServer

### lib.store.writable.invalidate
- pos: writable-invalidate
- mode (server variant): the same tests, through testServer

### lib.store.writable.idle-set
- pos: writable-no-subscribers, writable-unsubscribed-not-notified, readable-start-set-update; neg (-0 on 0): writable-set-negative-zero
- mode (server variant): the same tests, through testServer

### lib.store.writable.update
- pos: writable-update, writable-update-safe-not-equal, readable-start-set-update
- mode (server variant): the same tests, through testServer

### lib.store.writable.start / lib.store.writable.stop
- pos, restart: writable-start-stop, writable-start-sets-resubscribe
- edge (the store is used while its stop function runs, after it threw, or it is not callable): writable-stop-subscribes-again, writable-stop-called-again
- mode (server variant): the same tests, through testServer

### lib.store.writable.start-set
- pos: writable-start-sets, writable-start-sets-resubscribe
- edge (run sets the store in its first call): writable-set-during-first-run
- edge (the first subscriber joins in an invalidate callback; start is called by the stop function): writable-first-subscriber-during-invalidate, writable-stop-subscribes-again
- mode (server variant): the same tests, through testServer

### lib.store.writable.stop-result
- neg (falsy, non-callable truthy): writable-start-falsy-result
- n/a: a start function that throws (implementation-defined, Annex E)
- mode (server variant): the same tests, through testServer

### lib.store.writable.invalidate-unsubscribe / lib.store.writable.invalidate-subscribe / lib.store.writable.invalidate-set
- pos: writable-unsubscribe-during-invalidate, writable-subscribe-during-invalidate, writable-set-during-invalidate
- mode (server variant): the same tests, through testServer

### lib.store.writable.unsubscribe-idempotent
- pos: writable-unsubscribe-twice
- mode (server variant): the same tests, through testServer

### lib.store.readable
- pos: readable-shape, readable-start-set-update
- mode (server variant): the same tests, through testServer

### lib.store.derived.single / array / auto / manual
- single: derived-single, derived-unsubscribed-not-notified; array (empty array too): derived-array, derived-unsubscribed-not-notified
- auto (default parameter, rest parameter): derived-default-param, derived-single
- manual (initial value, async set, conditional set/update): derived-set-update, derived-manual-sequence
- mode (server variant): the same tests, through testServer

### lib.store.derived.cleanup
- pos: derived-cleanup, derived-cleanup-sequence; neg (non-function): derived-cleanup-non-function, derived-cleanup-sequence
- mode (server variant): the same tests, through testServer

### lib.store.derived.lazy
- pos: derived-cleanup, derived-unsubscribed-not-notified, derived-manual-sequence, derived-cleanup-sequence
- mode (server variant): the same tests, through testServer

### lib.store.derived.stopped
- pos: derived-late-callback
- edge (stopped by its own cleanup function during a recomputation): derived-cleanup-stops-store
- mode (server variant): the same tests, through testServer

### lib.store.derived.glitch-free
- pos: derived-diamond, derived-unchanged-dependency; bnd (more than 32 dependencies): derived-diamond-many (EF in the client and server modes, the same reference defect)
- edge (the cleanup function writes a dependency; a dependency sets its value twice): derived-cleanup-writes-dependency, derived-dependency-sets-twice
- mode (server variant): the same tests, through testServer

### lib.store.derived.reentrant-write
- pos (a subscriber of the dependency writes it again while its notification is queued): derived-reentrant-write; mode (server variant): the same test, through testServer

### lib.store.derived.unequal-paths
- pos: derived-unequal-paths; near miss (the longer path is recomputed first, or does not change): derived-unequal-paths-recomputed-first
- mode (server variant): the same tests, through testServer

### lib.store.derived.restart
- pos: derived-restart-keeps-value
- mode (server variant): the same tests, through testServer

### lib.store.derived.falsy
- neg (falsy store, null and 0 in an array): derived-falsy-store
- n/a: holes and undefined elements (undefined behavior, Annex E)
- mode (server variant): the same tests, through testServer

### lib.store.readonly
- pos: readonly
- mode (server variant): the same tests, through testServer

### lib.store.get
- pos, bnd (nullish store, store that delivers nothing synchronously): get-value
- mode (server variant): the same tests, through testServer

## toStore and fromStore ([[sec-store-bridges]])

### lib.store.tostore.readable
- pos: tostore-readable

### lib.store.tostore.initial
- pos: tostore-readable, tostore-set-before-subscribe; restart: tostore-restart (EF)

### lib.store.tostore.outlives-parent
- pos: tostore-outlives-parent

### lib.store.tostore.update
- pos: tostore-updates-on-flush; legacy: store-bridges-legacy
- neg (get yields the same primitive value) and the same object: tostore-same-value
- neg (get not run after the subscribing component is destroyed): tostore-teardown-with-parent

### lib.store.tostore.writable
- pos: tostore-writable, store-component, tostore-set-before-subscribe

### lib.store.tostore.server
- pos: tostore-server, tostore-set-before-subscribe (server mode)

### lib.store.fromstore.untracked
- pos: fromstore-untracked, fromstore-derived-read-untracked-first

### lib.store.fromstore.reactive
- pos: fromstore-reactive, store-component
- ctx (derived, {@const}, class field, legacy template): fromstore-in-derived, fromstore-const-tag, fromstore-class-field-derived, store-bridges-legacy
- dyn (reader hidden and shown again): fromstore-template-branches
- bnd (asynchronous delivery): fromstore-async-delivery

### lib.store.fromstore.setter
- pos, neg (readable store): fromstore-setter, fromstore-server

### lib.store.fromstore.server
- pos: fromstore-server

## Mutation testing (Annex G, `tools/mutation/triage.json`)

Gaps of this chapter, with the tests that kill them (checked against each mutant applied to a copy of the reference):

- `src/reactivity/map.js:272` (UnaryOperator, lib.reactivity.map.keys): map-read-all-keeps-key-sources
- `src/reactivity/media-query.js:17` (`'not'`): mediaquery-normalize (`not monochrome`)
- `src/reactivity/url.js:96` (host setter, hostname): url-host-setter
- `src/reactivity/url.js:203` (value of origin): url-origin
- `src/reactivity/window/index.js:102` (cancelAnimationFrame of screenTop; the same for screenLeft at line 80): window-screen-stop
- `src/reactivity/url.js:202:2:RemoveCall` (origin reads the port): no test can kill it in the harness. On Node (checked on v26) the `URL.prototype.origin` getter, called on a SvelteURL, reads only the overridden `host` getter, which reads the hostname and the port, so the mutant is equivalent on Node; in browsers the built-in getter uses internal state and the mutant is a gap. url-origin covers the facet. For the same reason the read of the hostname at `url.js:201` is redundant on Node, and its RemoveCall mutant (not in the triage sample) would survive the same way.

Other survivors of `src/reactivity` (not in the triage sample) now killed: `map.js:63` and `map.js:84` (size source initial value): map-size-initial; `map.js:216` (`?.` of s.reactions): map-set-unread-key; `url.js:97`, `url.js:129`, `url.js:130`: url-host-setter, url-href-setter; `date.js:73` (`'get'` prefix): date-other-properties (by the constructor check).

Not killed, limited by the harness: `window/index.js:132` (initial stored ratio of devicePixelRatio). The object is a module singleton created once per realm and the tests of a worker share one realm, so only the first test in a fresh realm could observe the initial value; a test that ran first would kill it only by its position in the worker. window-dpr-same-ratio now first changes the ratio and back so that it does not depend on the order, and therefore does not kill this mutant.

Survivors judged equivalent (not killable by a conforming test): development labels (`create-subscriber.js:61`, `map.js:110`, `map.js:145`, `map.js:146`, `set.js:140`, `url.js:65`, `url.js:68`); `set.js:56` (initial version value, only increments matter); `set.js:99` (re-installing the whole-set methods at each construction: only the identity of the prototype methods changes, which is not specified); `url-search-params.js:66` (the search and href setters perform CheckMutation on a source created in the same run first, so the check of ReplaceParams never decides). `src/store/utils.js:18` belongs to `store.sub.nullish` (03-scoping).

Not killable in this harness, order-dependent (static inference, not run): `set.js:58` (UnaryOperator, `-1` to `1`, initial `#update_version`). Outside reactions the global update version is 0, so the mutant gives a set created there `#update_version` 1; in the first reaction run of a fresh realm the update version is also 1, so `has` would create an owned source and that reaction would not depend on the element. Only a test that runs first in a new realm could kill it, and the workers of the harness share one realm between tests.

## Svelte samples reviewed

- tests/store/test.ts: writable (writable-unsubscribed-not-notified, writable-shape, writable-start-stop, writable-update-safe-not-equal, writable-start-sets-resubscribe, writable-unsubscribe-twice), readable (readable-shape, readable-start-set-update), derived (derived-unsubscribed-not-notified, derived-manual-sequence, derived-diamond, derived-unchanged-dependency, derived-object-result, derived-cleanup-sequence, derived-observable, derived-late-callback, derived-falsy-store), get (get-value, derived-observable), readonly (readonly), toStore (tostore-readable, tostore-writable, tostore-updates-on-flush), fromStore (fromstore-reactive, fromstore-setter, fromstore-async-delivery).
- src/reactivity/map.test.ts: map-values-entries, map-delete-reinsert, map-undefined-value, map-size-initial, map-get-absent, map-set-foreach-args, map-instanceof-map.
- src/reactivity/set.test.ts: set-iterate, set-has-present, set-has-absent, set-delete-reinsert, map-set-foreach-args, set-instanceof-set.
- src/reactivity/date.test.ts: date-every-setter (every setter), date-setter-overflow (edge cases, propagated changes), date-getter (fine grained), date-getter-args (toLocaleString), date-coercion (valueOf), date-instanceof-date, date-owned-in-derived, date-shared-deriveds.
- src/reactivity/url.test.ts and url-search-params.test.ts: url-component, url-composite, url-url-to-params, url-params-to-url, url-search-normalize, url-params-write-in-effect, url-protocol-port, params-constructor, params-read, params-no-change, params-set-collapse, params-write-no-read.
- runtime-runes: reactive-map (map-template), reactive-set (set-template), reactive-date (date-template), reactive-url (url-template), reactive-to-string (builtins-iterators), svelte-set-generators (set-constructor-generator-dev), reactivity-refused-write (unsafe-mutation-refused-writes; the `$state` writes belong to 04-state/07-reactivity), side-effect-derived-map, -set, -date, -url, -url-search-params (the *-unsafe-mutation tests), derived-map (map-cache-untrack-in-derived), untracked-derived-local (map-cache-untrack-local), media-query (mediaquery-normalize), derived-unowned-10 (fromstore-class-field-derived), effect-tracking-unowned (fromstore-derived-read-untracked-first), store-from-state (fromstore-in-derived), store-from-state-2 (fromstore-const-tag), store-inside-derived (fromstore-template-branches), toStore-subscribe (tostore-set-before-subscribe), toStore-subscribe2 (store-component), toStore-teardown (tostore-teardown-with-parent), each-updates-9 (subscriber-instance-in-derived), props-derived-teardown (set-delete-in-teardown), inspect-derived-4 (set-has-derived-chain, without `$inspect`; its console output is covered by 06-props as n/a).
- server-side-rendering/reactivity-window: window-server, window-component.
- Ported by other chapters: state-snapshot-svelte-date (04-state/snapshot-svelte-date), inspect-map-set (06-props/inspect-svelte-map-set), state-in-template (04-state/decl-in-event-handler), props-spread-operator (06-props/props-read-reactive-spread-array). Samples that use stores only through `$name` subscriptions (store-*, each-updates-4/5, binding-property-store, async-store-*, ...): 03-scoping (store.sub.*). tests/types: n/a (type tests).
