---
id: sec-svelte-reactivity-window
title: The svelte/reactivity/window module
---

The module `svelte/reactivity/window` exports objects whose property `current` is a reactive view of a property of the global `window` object (or of `navigator`). Unlike `svelte/reactivity`, the module has a single variant: each object decides when it is created whether it runs in a browser.

## Exports {#sec-svelte-reactivity-window-exports}

| Export | Value of `current` in a browser | Re-read when |
|---|---|---|
| `scrollX` | `window.scrollX` | a `scroll` event is dispatched at `window` |
| `scrollY` | `window.scrollY` | a `scroll` event is dispatched at `window` |
| `innerWidth` | `window.innerWidth` | a `resize` event is dispatched at `window` |
| `innerHeight` | `window.innerHeight` | a `resize` event is dispatched at `window` |
| `outerWidth` | `window.outerWidth` | a `resize` event is dispatched at `window` |
| `outerHeight` | `window.outerHeight` | a `resize` event is dispatched at `window` |
| `screenLeft` | `window.screenLeft` | its value changed between two animation frames |
| `screenTop` | `window.screenTop` | its value changed between two animation frames |
| `online` | `navigator.onLine` | an `online` or `offline` event is dispatched at `window` |
| `devicePixelRatio` | `window.devicePixelRatio` | the resolution media query of the current ratio changes |

- [[req:lib.window.exports]] The module `svelte/reactivity/window` MUST export exactly the ten bindings of the table above, in both the client and the server environment. Each is an object with a property `current`.

**In a browser** means that the module was loaded through the client variant selection of [[ref:sec-stdlib-reactivity-variants]]; how this is determined is implementation-defined (the reference implementation uses the `browser` export condition of its `esm-env` dependency).

## CreateReactiveValue ( read, start ) {#sec-createreactivevalue}

```algorithm
CreateReactiveValue(read, start)
1. Let subscribe be createSubscriber(start) ([[ref:sec-createsubscriber-function]]).
2. Let O be a new object with an accessor property "current" whose getter performs the following steps:
   a. Perform ? Call(subscribe, undefined).
   b. Return ? Call(read, undefined).
3. Return O.
```

Whether `current` is an own property of O or is inherited from its prototype is implementation-defined. `MediaQuery` ([[ref:sec-mediaquery]]) has the same shape.

## Event-driven values {#sec-svelte-reactivity-window-events}

For each row of the table whose last column names events, the export is CreateReactiveValue(read, start), where:

- read returns the property of the second column if the module runs in a browser, and undefined otherwise;
- start is a function with parameter update that adds update as a listener for each named event with AddManagedListener(window, type, update) ([[ref:sec-addmanagedlistener]]) and returns a function that removes every listener it added.

The read of `current` is never cached: it returns the live value of the property even when no event has been dispatched since it last changed. A reaction re-runs only when a listed event is dispatched; between two such events it observes no change.

- [[req:lib.window.value]] In a browser, `current` of each export MUST return the current value of the property named in the table, read when `current` is accessed, both inside and outside a reaction.
- [[req:lib.window.scroll]] A reaction that read `scrollX.current` or `scrollY.current` MUST re-run when a `scroll` event is dispatched at `window`, and the listener MUST be removed once no reaction depends on it ([[ref:lib.reactivity.subscriber.stop]]).
- [[req:lib.window.resize]] A reaction that read `current` of `innerWidth`, `innerHeight`, `outerWidth` or `outerHeight` MUST re-run when a `resize` event is dispatched at `window`, and MUST NOT re-run on other events.
- [[req:lib.window.online]] A reaction that read `online.current` MUST re-run when an `online` or an `offline` event is dispatched at `window`.

## Polled values {#sec-svelte-reactivity-window-polled}

`screenLeft` and `screenTop` have no change event. Each is CreateReactiveValue(read, start), where read is as above and start is a function with parameter update whose steps are:

```algorithm
1. Let P be "screenLeft" for `screenLeft` and "screenTop" for `screenTop`.
2. Let last be ? Get(window, P).
3. Let check be a new function whose steps are:
   a. Request an animation frame with callback check (HTML requestAnimationFrame), and record its handle.
   b. Let value be ? Get(window, P).
   c. If IsStrictlyEqual(value, last) is false, then
      i. Set last to value.
      ii. Perform ? Call(update, undefined).
4. Request an animation frame with callback check, and record its handle.
5. Return a function that cancels the recorded animation frame request (HTML cancelAnimationFrame).
```

- [[req:lib.window.screen]] While at least one reaction depends on `screenLeft.current` or `screenTop.current`, the implementation MUST compare the property with its previous value once per animation frame and re-run those reactions when it differs; once no reaction depends on it, polling MUST stop.

## devicePixelRatio {#sec-svelte-reactivity-window-dpr}

`devicePixelRatio` is an object with an internal slot [[Source]] and an accessor property `current`. When the module is evaluated:

```algorithm
1. Let O be the devicePixelRatio object.
2. If the module runs in a browser, set O.[[Source]] to CreateUnownedSource(window.devicePixelRatio) and perform WatchResolution(O).
3. Otherwise, set O.[[Source]] to CreateUnownedSource(undefined).
```

### WatchResolution ( O ) {#sec-watchresolution}

```algorithm
WatchResolution(O)
1. Let list be ? Call(window.matchMedia, window, « the string-concatenation of "(resolution: ", ToString(window.devicePixelRatio) and "dppx)" »).
2. Let off be AddManagedListener(list, "change", handler), where handler is a new function whose steps are:
   a. Perform Set(O.[[Source]], window.devicePixelRatio).
   b. Perform ? Call(off, undefined).
   c. Perform WatchResolution(O).
```

### get devicePixelRatio.current {#sec-devicepixelratio-current}

```algorithm
1. Perform Get(O.[[Source]]).
2. If the module runs in a browser, return window.devicePixelRatio; otherwise return undefined.
```

The listener is installed when the module is evaluated and is never removed; it does not depend on whether any reaction reads `current`.

- [[req:lib.window.dpr]] A reaction that read `devicePixelRatio.current` MUST re-run when the media query list for `(resolution: Xdppx)`, where X is the ratio at the time the list was created, fires a `change` event and `window.devicePixelRatio` then differs from the value stored before; after such a change, the implementation MUST watch the media query for the new ratio instead.

> NOTE: In a browser, evaluating the module calls `window.matchMedia`, so the module cannot be loaded in a browser-like environment that lacks it.

## Server behavior {#sec-svelte-reactivity-window-server}

- [[req:lib.window.server]] When the module does not run in a browser, `current` of every export MUST be undefined, and no listener MUST be added.
