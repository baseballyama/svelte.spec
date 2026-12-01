---
id: sec-template-tags
title: Snippets and template tags
---

This chapter specifies the snippet block and the **template tags**, the tags of a fragment that are neither expression tags ([[ref:sec-expression-tag]]) nor block tags ([[ref:sec-blocks]]):

- the snippet block `{#snippet ...}` ([[ref:sec-snippet-block]]), which declares a **snippet**, a reusable piece of template that can be rendered any number of times with arguments;
- snippets passed to components, including the implicit `children` snippet ([[ref:sec-snippets-children]]);
- the render tag `{@render ...}` ([[ref:sec-render-tag]]), which renders a snippet;
- the function `createRawSnippet` of the module `svelte` ([[ref:sec-create-raw-snippet]]), which creates a snippet from an HTML string;
- the HTML tag `{@html ...}` ([[ref:sec-html-tag]]), which inserts markup computed at runtime;
- the const tag `{@const ...}` ([[ref:sec-const-tag]]), which declares a derived constant in a fragment;
- the declaration tag `{let ...}` / `{const ...}` ([[ref:sec-declaration-tag]]), which declares variables in a fragment;
- the debug tag `{@debug ...}` ([[ref:sec-debug-tag]]), which logs values when they change.

[[ref:sec-special-tags]] gives the syntax that the tags starting with `{@` have in common.
