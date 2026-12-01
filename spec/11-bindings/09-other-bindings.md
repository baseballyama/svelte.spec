---
id: sec-bind-other
title: Other element bindings
---

## bind:open {#sec-bind-open}

- [[req:bind.open]] `bind:open` on a `details` element is BindProperty(details, `open`, « `toggle` », accessors, two-way) ([[ref:sec-bindproperty]]): the open property is set to the bound value when the binding is set up and whenever the bound value changes, and the binding assigns the open property after each `toggle` event.

## bind:focused {#sec-bind-focused}

- [[req:bind.focused]] `bind:focused` MUST assign whether the element is the active element of the document (`element === document.activeElement`) when the binding is set up and after each `focus` and `blur` event on the element. It is read-only.

On `svelte:window` and `svelte:document`, `bind:focused` is accepted ([[ref:bind.target.general]]) and the same operation is performed with the window or document object, which is never the active element.
