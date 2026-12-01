---
id: sec-nested-style-elements
title: Nested style elements
---

A `style` element that is not at the top level of the component (inside an element, a block, a snippet, `svelte:head`, ...) is an ordinary element of the template ([[ref:source.structure.nested-style]]) with raw text content ([[ref:sec-raw-text-elements]]).

- [[req:css.nested-style.as-is]] The content of a nested `style` element MUST be inserted into the DOM as written: it is not parsed by the compiler, not scoped, and not subject to the early errors and warnings of this chapter. Its rules apply to the whole document (or shadow tree), like any `style` element.
- [[req:css.nested-style.raw-text]] `{` in the content of a nested `style` element MUST be text: `{x}` is not an expression tag.
- [[req:css.nested-style.lifecycle]] A nested `style` element MUST be created and removed with its enclosing block like any other element: while a conditional block containing it is not rendered, its rules do not apply.
- [[req:css.nested-style.server]] Server rendering MUST output a nested `style` element with its content unchanged, at its position in the body (or in the head, inside `svelte:head`).
- [[req:css.nested-style.element]] A nested `style` element is itself an element of the component: selectors of the component's style sheet may match it, in which case it bears the component scope.
