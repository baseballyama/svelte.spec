---
id: sec-annex-e-10-template-tags
title: Snippets and template tags
---

## Implementation-defined aspects of snippets and template tags {#sec-annex-e-10-template-tags-list}

- The wording of the messages of `snippet_invalid_rest_parameter`, `snippet_parameter_assignment`, `snippet_invalid_export`, `snippet_shadowing_prop`, `snippet_conflict`, `render_tag_invalid_expression`, `render_tag_invalid_spread_argument`, `render_tag_invalid_call_expression`, `const_tag_invalid_expression`, `const_tag_invalid_placement`, `const_tag_cycle`, `const_tag_invalid_reference`, `declaration_tag_invalid_type`, `declaration_tag_no_legacy_mode`, `debug_tag_invalid_arguments`, `expected_tag`, `block_unexpected_character`, `invalid_snippet`, `invalid_snippet_arguments`, `snippet_without_render_tag`, `invalid_raw_snippet_render` and `hydration_html_changed`.
- The representation of a snippet value: its `length`, `name`, prototype and own properties, and what happens when it is called other than by a render tag, or converted to a string, outside development mode ([[ref:sec-snippet-values]]).
- What happens when a non-optional render tag's callee is `undefined` or `null` on the server and outside development mode on the client (an exception, or rendering nothing), and which exception is thrown in development mode on the client when the callee cannot change ([[ref:render.nullish]], [[ref:sec-render-tag-runtime]]). The reference implementation throws a `TypeError` on the server and renders nothing outside development mode on the client for a callee that can change.
- The behavior of a render tag whose callee is a function that is not a snippet ([[ref:sec-render-tag-runtime]]).
- How many times an argument expression of a render tag, a default value of a snippet parameter, or the initializer of a const tag is evaluated, beyond the minimum required by [[ref:sec-rendersnippet]] and [[ref:const.lazy]]; in particular whether the initializer of a const tag whose bindings are never read is evaluated (the reference implementation does not evaluate it on the client outside development mode, and evaluates it eagerly on the server and in development mode).
- The order of the properties of the props object that results from attributes, snippet props and the implicit `children` snippet ([[ref:sec-componentsnippetprops]]).
- The hydration markers emitted around render tags, snippets and HTML tags, including the hash of the HTML value that development-mode server rendering embeds for [[ref:html-tag.hydrate.warning]], and the hash function used.
- Whether a debug tag without arguments logs again when state changes ([[ref:sec-debug-tag-runtime]]), and the effect of the `debugger` statement executed by a debug tag.
- Whether `createRawSnippet` can be used with a custom renderer (the reference implementation throws `invalid_snippet_in_custom_renderer`), and what is inserted when the HTML returned by `render` does not start with an element ([[ref:sec-createrawsnippet]]).
- Whether an HTML tag that is the only child of an element replaces the element's children wholesale (through `innerHTML`) or inserts and removes nodes next to an anchor; this is observable only through node identity. The fragment parsing context is not implementation-defined ([[ref:html-tag.only-child]]).
