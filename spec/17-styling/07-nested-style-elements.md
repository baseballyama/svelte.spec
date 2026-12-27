---
id: sec-nested-style-elements
title: Nested style elements
---

A `style` element that is not at the top level of the component (inside an element, a block, a snippet, `svelte:head`, ...) is an ordinary element of the template ([[ref:source.structure.nested-style]]) with raw text content ([[ref:sec-raw-text-elements]]).

- [[req:css.nested-style.as-is]] The content of a nested `style` element MUST be inserted into the DOM as written: it is not parsed by the compiler, not scoped, and not subject to the early errors and warnings of this chapter. Whether the client keeps white space at the start and at the end of the content is implementation-defined (Annex E). Its rules apply to the whole document (or shadow tree), like any `style` element.
- [[req:css.nested-style.raw-text]] `{` in the content of a nested `style` element MUST be text: `{x}` is not an expression tag.
- [[req:css.nested-style.lifecycle]] A nested `style` element MUST be created and removed with its enclosing block like any other element: while a conditional block containing it is not rendered, its rules do not apply.
- [[req:css.nested-style.server]] Server rendering MUST output a nested `style` element with its content unchanged, at its position in the body (or in the head, inside `svelte:head`).
- [[req:css.nested-style.element]] A nested `style` element is itself an element of the component: selectors of the component's style sheet may match it, in which case it bears the component scope.

The content of a nested `style` element ends at the first `</style>` ([[ref:markup.raw-text.content]]), but an HTML parser also ends it at an end tag in another form, such as `</STYLE>` or `</style >`. For content with such an end tag (a match of the regular expression `</style[\t\n\f\r />]` with flag `i`), no HTML text can express the element; what the client inserts into the DOM and what server rendering outputs is implementation-defined (Annex E).

> NOTE: The reference client removes the white space at the start and at the end of the content, as for the content of other elements ([[ref:sec-whitespace]]); its server output keeps it. The white space has no effect on the rules of the style sheet.
