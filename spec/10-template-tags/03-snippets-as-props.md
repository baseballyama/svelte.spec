---
id: sec-snippets-children
title: Snippets passed to components
---

A snippet is a value and can be passed to a component like any other prop (`<Table {row} />`, `<Table row={row} />`). In addition, the content of a component element ([[ref:sec-components]]) is turned into props as specified in this clause.

## Static semantics: component content {#sec-snippets-children-content}

The **content** of a component element is its fragment (the nodes between its start tag and its end tag). This clause applies to elements that are components, `svelte:component` elements and `svelte:self` elements; it does not apply to regular elements or to `svelte:boundary` ([[ref:sec-svelte-boundary]]), whose snippet children have their own meaning.

- A snippet block that is a direct child of the content is a **snippet prop**.
- The other nodes of the content form the **implicit children content**, excluding text nodes that consist only of white space, comments, and nodes whose `slot` attribute names another slot than `default` ([[ref:sec-slot-attribute]]; an element, `svelte:element`, a component or `svelte:fragment` with such an attribute is passed to a legacy named slot instead, Annex B). In this clause **white space** has the meaning of [[ref:sec-whitespace]] (U+0020, U+0009, U+000D and U+000A only); other code points, such as U+00A0 NO-BREAK SPACE (`&nbsp;`) or U+2003 EM SPACE, are content. Const tags and declaration tags are nodes of the implicit children content.

### ComponentSnippetProps ( element ) {#sec-componentsnippetprops}

```algorithm
ComponentSnippetProps(element)
1. Let props be a new empty List of Records { [[Name]], [[Value]] }.
2. For each snippet block s that is a direct child of the content of element, do
   a. Append { [[Name]]: the name of s, [[Value]]: the snippet of s } to props.
3. Let children be the implicit children content of element. If white space processing is preserved for the content ([[ref:sec-whitespace]]), add its text nodes that consist only of white space to children, at their positions; if the `preserveComments` compile option is true, add its comments in the same way.
4. If children contains at least one node and element has no attribute named children, then
   a. If props contains a Record whose [[Name]] is "children", remove it from props.
   b. Append { [[Name]]: "children", [[Value]]: a snippet with no parameters whose body is the content of element without its direct snippet blocks and the nodes whose `slot` attribute names another slot than `default` } to props. (Step 3 decides only whether the prop exists; the body also has the white space between the nodes, [[ref:sec-whitespace]].)
5. Return props.
```

The snippet props, and the implicit `children` snippet, are passed to the component in addition to its attributes ([[ref:sec-component-props-object]]).

- [[req:snippet.props.named]] A snippet block that is a direct child of the content of a component MUST be passed to the component as a prop whose name is the snippet's name; the child component receives it through `$props()` and can render it with a render tag.
- [[req:snippet.props.named-scope]] A snippet prop is declared in the scope of the component's content: it MUST NOT be visible outside the component element (it is not a sibling binding of the component element).
- [[req:snippet.props.children]] When the implicit children content contains at least one node (and the element has no attribute named `children`), the component MUST receive a prop named `children` whose value is a snippet with no parameters that renders the implicit children content, with the white space between its nodes. When every node of the implicit children content is a `svelte:fragment` that is empty or contains only white space text, whether the component receives the prop is implementation-defined (Annex E).
- [[req:snippet.props.children-whitespace]] When the content consists only of white space, comments, snippet blocks and nodes whose `slot` attribute names another slot than `default`, the component MUST NOT receive a `children` prop from its content, unless white space processing is preserved for the content and it contains a text node ([[ref:component.props.children-preserve-whitespace]]), or the `preserveComments` compile option is true and it contains a comment ([[ref:component.props.children-absent]]).
- [[req:snippet.props.children-explicit]] A snippet block named `children` that is a direct child of the content MUST be passed as the `children` prop; it can have parameters, to which the child component passes arguments with `{@render children(...)}`. The exception is [[ref:snippet.props.children-override]].
- [[req:snippet.props.children-override]] When the content has a snippet block named `children` next to text nodes that consist only of white space, and white space processing is preserved for it (with the `preserveWhitespace` option, or inside a `pre` element of the same component, [[ref:sec-whitespace]]), or next to comments, and the `preserveComments` option is true (these nodes are then content, [[ref:component.props.children-preserve-whitespace]], [[ref:component.props.children-absent]], and are not a conflict, [[ref:snippet.props.conflict]]), the value of the `children` prop MUST be the snippet that renders that content; the snippet block is not passed to the component.
- [[req:snippet.props.children-reactive]] The implicit children content MUST be reactive like any other part of the parent's template: it is evaluated in the parent's scope, and updates when the parent's state changes.
- [[req:snippet.props.children-attribute]] When the component element also has an attribute named `children` (and no snippet block named `children`), the value of that attribute MUST be the `children` prop; the implicit children content is not passed as the `children` prop.

> NOTE: In the case of [[ref:snippet.props.children-attribute]] the reference implementation passes the implicit children content as the legacy default slot (Annex B). Authors should not combine a `children` attribute with content.

## Static semantics: early errors {#sec-snippets-children-early-errors}

- [[req:snippet.props.shadowing]] It is a compile error with code `snippet_shadowing_prop` if a snippet block that is a direct child of the content of a component element that is neither `svelte:component` nor `svelte:self` (a component name, including a dotted name such as `x.C`) has the same name as an attribute of that element (`name={...}`, `name="..."`, `{name}` or `bind:name`). Spread attributes and `on:` directives are not considered.
- [[req:snippet.props.shadowing-dynamic]] For `svelte:component` and `svelte:self`, a snippet block with the same name as an attribute is not an error: the component MUST receive the snippet as the value of the prop of that name (the snippet prop replaces the attribute).
- [[req:snippet.props.let-conflict]] It is a compile error with code `let_directive_snippet_conflict` if a component, `svelte:component` or `svelte:self` element that has no `slot` attribute has a `let:` directive (Annex B) and a snippet block named `children` that is a direct child of its content. A snippet block with another name, or a `slot` attribute on the element, does not cause the error.
- [[req:snippet.props.conflict]] It is a compile error with code `snippet_conflict` if a snippet block named `children` is a direct child of the content of a component element (a component, `svelte:component` or `svelte:self`) whose implicit children content contains at least one node. Text nodes that consist only of white space (U+0020, U+0009, U+000D and U+000A, after character references are decoded) are not part of it and do not cause the error, also with the `preserveWhitespace` option ([[ref:snippet.props.children-override]]); every other code point is content, so a text node that consists of `&nbsp;` (U+00A0) causes the error. Const tags and declaration tags count as nodes of the implicit children content. In addition, for this rule only, a node of the content that has a `slot` attribute (an element, `svelte:element`, a component or `svelte:fragment` passed to a legacy named slot) counts as content: `<C><div slot="x">a</div>{#snippet children()}b{/snippet}</C>` is rejected, although the `div` is not part of the implicit children content.

> NOTE: The reference implementation ignores, for [[ref:snippet.props.conflict]], every code point that `String.prototype.trim` removes, a superset of the white space of this clause, while the code that builds the `children` prop treats code points such as U+00A0 as content. So `<C>&nbsp;{#snippet children()}...{/snippet}</C>` is accepted and the `&nbsp;` replaces the snippet without a diagnostic. A Svelte maintainer decided that this is a defect: the check and the transform must agree on what white space is, and such content is a `snippet_conflict` ([[ref:sec-annex-f-snippet-conflict-nbsp]]). White space made significant by `preserveWhitespace` is a different case: maintainers closed a report of it as working as designed ("if you don't want the whitespace, don't add it", sveltejs/svelte#18659, sveltejs/svelte#18658), which is [[ref:snippet.props.children-override]].

> NOTE: [[ref:snippet.props.conflict]] does not apply to regular elements, where a snippet named `children` is an ordinary local snippet.

## Static semantics: const tags in component content {#sec-snippets-children-const}

Lexically, the implicit children content and the snippet props of a component element are in the same scope ([[ref:sec-template-declarations]]). A const tag or declaration tag of the implicit children content belongs to the `children` snippet, which is rendered by the child component independently of the snippet props. Its bindings are therefore not available to the snippet props of the same element.

- [[req:snippet.props.const-reference-async]] When the `experimental.async` compile option is enabled, it is a compile error with code `const_tag_invalid_reference` if a snippet prop of a component element (or a `failed` or `pending` snippet that is a direct child of `svelte:boundary`) references a binding declared by a const tag or a declaration tag of the implicit children content of the same element. References from snippets nested deeper (inside an element, a block, another component or a boundary in the content) and declarations inside the snippet itself are allowed. Whether a reference from a snippet prop of a component nested inside the snippet prop is rejected is implementation-defined ([[ref:sec-annex-e-10-template-tags]]); when it is accepted, evaluating it behaves as in [[ref:snippet.props.const-reference]].
- [[req:snippet.props.const-reference]] When `experimental.async` is not enabled, the same reference from a snippet prop of a component element MUST be accepted by the compiler. The binding does not exist where the snippet prop is evaluated: if no other binding of that name is in scope and the value of the const tag is not known at compile time, evaluating the reference MUST throw a `ReferenceError`. A snippet prop of a component nested in the content can read the const tags of the outer content.
- [[req:snippet.props.boundary-const-reference]] When `experimental.async` is not enabled, a `failed` or `pending` snippet that is a direct child of `svelte:boundary` MUST be able to read the bindings of the const tags and declaration tags of the boundary content, and it sees their current values when it is rendered.

> NOTE: The difference between the two modes is deliberate. sveltejs/svelte#16643 (commit a60995abe) added `const_tag_invalid_reference` and made `svelte:boundary` consistent with components, "where this already does not work", but only with `experimental.async`, because the change is breaking. Without it, the const tags and declaration tags of `svelte:boundary` are copied into the `failed` and `pending` snippets, which is why [[ref:snippet.props.boundary-const-reference]] holds.

> NOTE: With `experimental.async` the reference implementation also rejects, with `const_tag_invalid_reference`, a reference from a snippet block that is nested in an element or a block of the implicit children content (`<C>{@const x = 1}<div>{#snippet s()}{x}{/snippet}{@render s()}</div></C>`). Such a snippet is part of the `children` snippet, the binding is in scope and initialized where it is evaluated, and the same component works without `experimental.async`. The reference stops its check only at a nested component or boundary; this is a defect of the reference implementation: the code comment of the check (commit a60995abe, sveltejs/svelte#16643) limits it to a reference that is "inside a snippet block at the same level".

## Runtime semantics: `let:` directives and the children snippet {#sec-snippets-children-let}

- [[req:snippet.props.invalid-default]] When a parent uses a `let:` directive on a component element (Annex B) and has no explicit `children` snippet, the `children` prop that the component receives is a function that throws a runtime error with code `invalid_default_snippet` when it is rendered with a render tag (`{@render children(...)}`); the content is only available to the component as the legacy default slot.
