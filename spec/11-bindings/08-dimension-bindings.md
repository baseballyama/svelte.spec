---
id: sec-bind-dimensions
title: Dimension bindings
---

Dimension bindings are read-only bindings that report the size of an element. They are observed with a [ResizeObserver](https://drafts.csswg.org/resize-observer/) and are not rendered on the server.

- [[req:bind.dimensions.element-size]] `bind:clientWidth`, `bind:clientHeight`, `bind:offsetWidth` and `bind:offsetHeight` MUST assign the corresponding property of the element in an effect after the element has been inserted (untracked), and again whenever a resize observer with the `border-box` box option reports the element, reading the property of the element (not of the observer entry).
- [[req:bind.dimensions.resize-observer]] `bind:contentRect`, `bind:contentBoxSize`, `bind:borderBoxSize` and `bind:devicePixelContentBoxSize` MUST assign the property of the same name of the ResizeObserverEntry each time a resize observer reports the element, with the box option `content-box` for `contentRect` and `contentBoxSize`, `border-box` for `borderBoxSize`, and `device-pixel-content-box` for `devicePixelContentBoxSize`. They assign nothing before the first report.
- [[req:bind.dimensions.unobserve]] When the binding is destroyed, the element MUST stop being observed for that binding.

The implementation may share one ResizeObserver per box option among all elements, and delivers each entry to every dimension binding of its target. Elements that are not rendered (for example with `display: contents` or `display: none`) are not reported by resize observers; inline elements have zero `client*` sizes. These are properties of the host ([CSSOM View](https://drafts.csswg.org/cssom-view/)).

> NOTE: Conformance tests run without layout. They replace `ResizeObserver` with a mock that records the observed elements and the box options, and deliver entries explicitly.
