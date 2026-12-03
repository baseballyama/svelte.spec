---
id: sec-ssr-hydration
title: Server rendering, hydration and the imperative API
---

A Svelte application is started by imperative calls: on the client, a root component instance is created in a DOM element with `mount` or `hydrate`, and destroyed with `unmount`; on the server, `render` produces the HTML of a root instance as text. This chapter specifies those functions, the model of server rendering, and the model of hydration, which turns server-rendered HTML into a live client instance without recreating its DOM.

This chapter specifies:

- the complete imperative component API: a summary of every function and option, the requirements on `mount` and `unmount` that the components chapter does not state, and the errors and warnings for misuse of the API ([[ref:sec-imperative-api]]);
- `render` of `svelte/server`: its options, its result object, synchronous and asynchronous use, and its errors ([[ref:sec-api-render]]);
- the model of server rendering: what runs on the server, how the `body` and `head` strings are composed, and where the HTML produced for each construct is specified ([[ref:sec-ssr]]);
- `hydrate`: its options, recovery from failed hydration, and its errors ([[ref:sec-api-hydrate]]);
- the model of hydration: adoption of server-rendered nodes, which differences between the server and client renders are repaired, and the hydration warnings ([[ref:sec-hydration]]);
- the `hydratable` function, which transfers values computed during server rendering to the hydrating client ([[ref:sec-hydratable]]).

The following related subjects are specified elsewhere:

- the basic behavior of `mount` and `unmount`, and the unavailability of `mount`, `hydrate` and `unmount` during server rendering ([[ref:sec-component-mount]]);
- lifecycle functions on the server ([[ref:sec-lifecycle]]) and effects on the server ([[ref:sec-effects-runtime-server]]);
- asynchronous server rendering and the hydration of asynchronous content ([[ref:sec-async-server]]);
- the server rendering and hydration of each construct, in the clause of the construct (see the table in [[ref:sec-ssr-construct-output]]);
- `$props.id()` ([[ref:sec-props-id]]);
- the `renderer` option of `mount` ([[ref:sec-custom-renderers]]).

## Conventions {#sec-ssr-hydration-conventions}

In this chapter, **development mode** means that the runtime of the implementation runs in development mode, which happens when the component is compiled with `dev: true` ([[ref:sec-term-development-mode]]); **production mode** is the other case.

The **server output** of a render is the pair of strings (`head`, `body`) that `render` produces ([[ref:sec-render-result]]). The **target** of `mount` or `hydrate` is the value of its `target` option.

A **Svelte runtime error** is a runtime error with a code ([[ref:sec-term-runtime-error]]). Any other exception, for example one thrown by user code, is a **user exception**.

When this chapter says that a function throws, rethrows or propagates a user exception, or that a promise is rejected with it, the value is the same value that user code threw (for an object, the same object). In development mode, the implementation MAY change the `message` and `stack` properties of such an object before it propagates, for example to add the components through which it passed; whether and how it does so is implementation-defined (Annex E).
