---
id: sec-custom-element-server
title: Server rendering of custom element components
---

Custom element classes exist only on the client: server rendering never produces a shadow root or a definition. A custom element component that is server-rendered (as the root component passed to `render`, or as a child component) is rendered as an ordinary component ([[ref:sec-ssr-hydration]]), and can be hydrated as one; `$host()` returns undefined on the server ([[ref:host.not-custom-element]]).

- [[req:ce.server.ordinary]] Server rendering a custom element component MUST produce the same HTML as server rendering the same component compiled without the custom element option; in particular, its `slot` elements render the content passed by the parent or their fallback content in place ([[ref:ce.slot.regular-instance]]).
- [[req:ce.server.no-css]] Server rendering a custom element component MUST NOT add the component's style sheet to the `head` of the result, even when the `css` option is `"injected"` (compare [[ref:options.css.injected]]). On the client, the styles are added when the instance is created ([[ref:ce.compile.css-injected]]).
