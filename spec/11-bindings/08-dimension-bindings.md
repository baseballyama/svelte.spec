---
id: sec-bind-dimensions
title: Dimension bindings
---

Dimension bindings are read-only bindings that report the size of an element. They are observed with a [ResizeObserver](https://drafts.csswg.org/resize-observer/) and are not rendered on the server.

- [[req:bind.dimensions.element-size]] `bind:clientWidth`, `bind:clientHeight`, `bind:offsetWidth` and `bind:offsetHeight` MUST assign the corresponding property of the element in an effect after the element has been inserted (untracked), and again whenever a resize observer with the `border-box` box option reports the element, reading the property of the element (not of the observer entry).
- [[req:bind.dimensions.resize-observer]] `bind:contentRect`, `bind:contentBoxSize`, `bind:borderBoxSize` and `bind:devicePixelContentBoxSize` MUST assign the property of the same name of the ResizeObserverEntry each time a resize observer reports the element, with the box option `content-box` for `contentRect` and `contentBoxSize`, `border-box` for `borderBoxSize`, and `device-pixel-content-box` for `devicePixelContentBoxSize`. They assign nothing before the first report.
- [[req:bind.dimensions.unobserve]] When the binding is destroyed, the element MUST stop being observed for that binding.

> NOTE: This includes a binding that is destroyed before the effects of its element have run, for example because later content of an error boundary throws. The reference implementation then keeps observing the element for `bind:clientWidth`, `bind:clientHeight`, `bind:offsetWidth` and `bind:offsetHeight` ([[ref:sec-annex-f-size-binding-early-destroy]]).

The implementation may share one ResizeObserver per box option among all elements, and delivers each entry to every dimension binding of its target. Elements that are not rendered (for example with `display: contents` or `display: none`) are not reported by resize observers; inline elements have zero `client*` sizes. These are properties of the host ([CSSOM View](https://drafts.csswg.org/cssom-view/)).

> NOTE: The bindings read the element only when a resize observer reports it, so they do not see changes of the property that change no observed box. `clientWidth` and `clientHeight` change without a change of the border box when a scrollbar appears or disappears, so the bound value can be stale (sveltejs/svelte#17457, open); `offsetWidth` and `offsetHeight` of a non-replaced inline element change while Resize Observer reports nothing for it (the Svelte documentation says that inline elements cannot be observed); and `contentRect.x` and `contentRect.y` (the padding) change without a report when only the padding changes. These follow from the requirements and from the host, and are not defects of the reference implementation. They were found by the Lean model of [[ref:sec-annex-d-render-rows-1112-thr-covers]] and reproduced in Chromium; the conformance harness has no layout to test them.

> NOTE: Conformance tests run without layout. They replace `ResizeObserver` with a mock that records the observed elements and the box options, and deliver entries explicitly.
