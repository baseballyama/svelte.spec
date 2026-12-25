---
id: sec-reactivity-server
title: Scheduling functions on the server
---

During server rendering ([[ref:sec-ssr-hydration]]) no effect runs and writes schedule nothing, so the scheduling functions exported by `svelte` have trivial behavior in the server build of the runtime.

- [[req:reactivity.server.flushsync]] `flushSync()` without an argument MUST do nothing and return undefined.
- [[req:reactivity.server.untrack]] `untrack(fn)` MUST call fn and return its result.
- [[req:reactivity.server.tick]] `tick()` MUST return a promise that resolves to undefined.
- [[req:reactivity.server.settled]] `settled()` MUST return a promise that resolves to undefined.
- [[req:reactivity.server.abort-signal]] `getAbortSignal()` MUST NOT throw. Inside a server rendering it returns the signal of the rendering ([[ref:sec-ssr-hydration]]); outside one it returns a new signal that is not aborted.

Whether `flushSync(fn)` calls fn during server rendering, and what it then returns, is implementation-defined (Annex E).

> NOTE: The reference implementation's server `flushSync(fn)` ignores fn and returns undefined, unlike the client. Code shared between client and server should not rely on fn being called during server rendering.
