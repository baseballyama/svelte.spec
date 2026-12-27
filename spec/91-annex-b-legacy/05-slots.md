---
id: sec-legacy-slots
title: Slots
---

Before snippets ([[ref:sec-snippet-block]]), content was passed to components through **slots**. A component renders slot content with **slot elements**; the parent passes **slot content** as the content of the component element, optionally divided into named slots with the `slot` attribute and `svelte:fragment`. Data flows back from the slot element to the slot content through **slot props** received with `let:` directives. Slots work in both modes; in runes mode, slot elements are deprecated.

## Slot elements {#sec-slot-element}

A `slot` element that is not inside a regular element having an attribute named `shadowrootmode` is a **slot element** ([[ref:sec-classifyelement]]); it has the syntax of a regular element ([[ref:sec-elements-syntax]]). Its **slot name** is the text of its `name` attribute, or `default` if it has none. Its attributes other than `name` and `slot`, and its spread attributes, define its **slot props** (the `slot` attribute is used for forwarding, [[ref:legacy.slot.forward]]); its content is its **fallback content**.

- [[req:legacy.slot.shadowroot]] A `slot` element inside a regular element with a `shadowrootmode` attribute MUST be rendered as a regular `slot` element, not as a slot element.

### Static semantics: early errors {#sec-slot-element-early-errors}

- [[req:legacy.slot.early.name]] It is a compile error with code `slot_element_invalid_name` if the `name` attribute of a slot element has no value or a value that is not text (an expression value, including a quoted single expression).
- [[req:legacy.slot.early.name-default]] It is a compile error with code `slot_element_invalid_name_default` if the `name` attribute of a slot element is the text `default`. Any other text, including `Default`, is a valid name.
- [[req:legacy.slot.early.attribute]] It is a compile error with code `slot_element_invalid_attribute` if a slot element has an item other than an attribute, a spread attribute or a `let:` directive (for example an `on:`, `bind:`, `class:` or `use:` directive).
- [[req:legacy.slot.early.snippet-conflict]] It is a compile error with code `slot_snippet_conflict` if a component contains a render tag ([[ref:sec-render-tag]]) and either contains a reference to `$$slots` that does not resolve to a binding ([[ref:sec-resolvebinding]]), or is not a custom element and contains a slot element. (In a custom element, slot elements and render tags may be combined, [[ref:ce.compile.slot-and-render-tag]], but `$$slots` and render tags may not.) Snippet blocks without render tags do not cause the error.

### Static semantics: warnings {#sec-slot-element-warnings}

- [[req:legacy.slot.deprecated]] In runes mode, the compiler MUST emit the warning `slot_element_deprecated` for each slot element, unless the component is a custom element.
- [[req:legacy.slot.runes-mode]] Slot elements MUST render slot content in runes mode as in legacy mode.

### Runtime semantics: client {#sec-slot-element-runtime}

The slot content passed to a component instance is held in its props object as a **slot map**: a Record from slot names to **slot functions**, or to the value true for a slot filled by a snippet ([[ref:sec-legacy-slots-interop]]). It is not visible through `$$props` or `$props()`.

#### RenderSlotElement ( slot, anchor ) {#sec-renderslotelement}

```algorithm
RenderSlotElement(slot, anchor)
1. Let props be the props object of the current component instance.
2. Let name be the slot name of slot.
3. Let slotProps be an object whose properties are the slot props of slot: for each attribute a other than `name` and `slot`, in source order, a property named by a whose value is the value of a ([[ref:sec-attributepropdefinition]]), read each time it is accessed; and the properties of each spread attribute, in source order. A property of a spread attribute replaces a slot prop of the same name, whether it comes from an earlier spread attribute or from an attribute before or after the spread attribute.
4. Let f be the slot map of props for name, or absent.
5. If f is true, then
   a. Let s be ? Get(props, "children") if name is "default", and ? Get(props, name) otherwise.
   b. Perform RenderSnippet(s, anchor, « a function returning slotProps ») ([[ref:sec-rendersnippet]]).
6. Else, if f is present, call f with anchor and slotProps: the slot content is instantiated before anchor, in the scope of the parent, with the bindings of its let: directives set from slotProps ([[ref:sec-let-directive]]).
7. Else, if slot has fallback content, instantiate the fallback content before anchor.
8. Return unused.
```

For a custom element component, slot elements are rendered as native `slot` elements instead ([[ref:sec-custom-elements]]).

- [[req:legacy.slot.default]] A slot element without a `name` attribute MUST render the default slot content passed by the parent.
- [[req:legacy.slot.named]] A slot element with a name MUST render the content passed by the parent for that slot name.
- [[req:legacy.slot.fallback]] When the parent passes no content for a slot, the slot element MUST render its fallback content. Default slot content that consists only of white space text is no content.
- [[req:legacy.slot.multiple]] Each slot element (including each rendering of a slot element inside an each block) MUST render its own instance of the slot content; each instance is updated independently.
- [[req:legacy.slot.content-scope]] Slot content MUST be evaluated in the scope of the parent component and stay bound to the parent's state: it updates when the parent's state changes.
- [[req:legacy.slot.props]] The slot props of a slot element MUST be the values of its attributes other than `name` and `slot`, and the properties of its spread attributes; a `slot` attribute of a slot element is not a slot prop, whether or not the slot element forwards a slot; they are available to the slot content through `let:` directives.
- [[req:legacy.slot.props-reactive]] When the value of a slot prop changes, the slot content that uses it through a `let:` directive MUST be updated. This includes a change by a mutation in place of the object that is the value, if the component that contains the directive is in legacy mode ([[ref:sec-let-directive-runtime]]).

### Runtime semantics: server {#sec-slot-element-server}

- [[req:legacy.slot.server]] Server rendering MUST render slot elements as the client does: the slot content (with its `let:` bindings), or the fallback content.

## The slot attribute {#sec-slot-attribute}

The **slot content** of a component element (a component, `svelte:component` or `svelte:self`) is its content, divided by slot name:

- a direct child that is a regular element, a `svelte:element`, a component, `svelte:component`, `svelte:self`, a `svelte:fragment` or a slot element, and that has an attribute named `slot` whose value is text, belongs to the slot named by that text;
- the other nodes, except snippet blocks, belong to the `default` slot.

Comments are not nodes of the template unless the `preserveComments` compile option is true ([[ref:options.preserve-comments]]); when they are kept, a comment among the children of a component element is a node of the `default` slot like any other node, wherever it appears.

Each slot whose content renders at least one node (a node other than white space text, after the content of a `svelte:fragment` is put in its place) becomes a slot function in the slot map of the child's props object. A slot named `default` that consists only of white space text is absent. Whether a slot whose content renders nothing (for example an empty `svelte:fragment`, or one that contains only white space text) is present is implementation-defined ([[ref:sec-annex-e-legacy]]).

> NOTE: For a `svelte:fragment slot="x"` whose content renders nothing, the reference client omits the slot (the fallback content is rendered and `$$slots.x` is absent) but the reference server includes it (no fallback, `$$slots.x` is true), so hydrating such a component does not match the server output.

A slot element with a `slot` attribute that is a direct child of a component element **forwards** a slot: its own content (as rendered by RenderSlotElement in the enclosing component, including its fallback content) is the slot content of the named slot of the inner component.

- [[req:legacy.slot.forward]] A slot element with `slot="name"` that is a direct child of a component element MUST be passed as content of the slot `name` of that component: the inner component renders the slot content that the enclosing component received for the slot element's own slot name, or the slot element's fallback content when there is none.
- [[req:legacy.slot.comments]] When comments are preserved, a comment that is a direct child of a component element MUST be part of the default slot content (so the default slot is present and its fallback content is not rendered); when they are not preserved, a comment MUST NOT make the default slot present.

- [[req:legacy.slot.attribute]] A direct child of a component element with a `slot="name"` attribute MUST be passed to the slot named `name` of the child (`slot="default"` passes it to the default slot).
- [[req:legacy.slot-attr.rendered]] The `slot` attribute of a regular element passed as slot content MUST be rendered as an attribute of that element.
- [[req:legacy.slot.attribute-component]] A component element with a `slot` attribute that is a direct child of a component element MUST be passed as content of that slot; it is also passed `slot` as a prop.

### Static semantics: early errors {#sec-slot-attribute-early-errors}

The rules of this clause do not apply to slot elements.

- [[req:legacy.slot-attr.slot-element]] An attribute named `slot` on a slot element MUST NOT cause any of the errors of this clause: it may appear on a slot element anywhere, with the same value as another `slot` attribute of a sibling, or with an expression value (a slot element whose `slot` attribute is not text belongs to the default slot).

> NOTE: The reference implementation (svelte 5.59.2) throws an internal `TypeError` when it compiles a component element with such a slot element as a direct child for the server. The client output is correct.

Let *a* be an attribute named `slot` of a regular element, `svelte:element`, component, `svelte:component`, `svelte:self` or `svelte:fragment` *e*, and let *owner* be the nearest ancestor of *e* that is a component, `svelte:component`, `svelte:self`, `svelte:element` or a custom element (a regular element whose name contains a hyphen or that has an `is` attribute).

- [[req:legacy.slot-attr.early.static]] If the parent of *e* is a component, `svelte:component`, `svelte:self` or snippet block, it is a compile error with code `slot_attribute_invalid` if *a* has no value or a value that is not text.
- [[req:legacy.slot-attr.early.placement]] Unless *e* is a component, `svelte:component` or `svelte:self`, it is a compile error with code `slot_attribute_invalid_placement` if *owner* does not exist, or if *owner* is a component, `svelte:component` or `svelte:self` that is not the parent of *e*. When the parent of *e* is a snippet block, or *owner* is a `svelte:element` or a custom element, the `slot` attribute is an ordinary attribute. A component, `svelte:component` or `svelte:self` *e* with a `slot` attribute that is not a direct child of a component element or of a snippet block is not an error, whatever the value of the attribute; the attribute is then only a prop.
- [[req:legacy.slot-attr.early.duplicate]] It is a compile error with code `slot_attribute_duplicate` if two direct children of the same component element have `slot` attributes with the same value.
- [[req:legacy.slot-attr.early.default-duplicate]] It is a compile error with code `slot_default_duplicate` if a direct child of a component element has `slot="default"` and the element has another direct child (other than the child itself) that is not white space text (text that consists only of the code points U+0009, U+000A, U+000C, U+000D and U+0020) and is not a regular element or `svelte:fragment` that has a `slot` attribute. Any other node, including a component, `svelte:element` or slot element with a `slot` attribute, or a comment, causes the error. For this rule a comment in the source counts as a direct child whether or not comments are preserved ([[ref:options.preserve-comments]]).

## svelte:fragment {#sec-legacy-svelte-fragment}

The syntax of `svelte:fragment` is specified by [[ref:sec-special-elements-legacy]]. A `svelte:fragment` element passes its content to a slot without a wrapper element.

- [[req:legacy.fragment.slot]] A `svelte:fragment` with `slot="name"` that is a direct child of a component element MUST pass its content (without any element for itself) to the slot `name`.
- [[req:legacy.fragment.default]] A `svelte:fragment` without a `slot` attribute MUST be part of the default slot content; its `let:` directives receive the slot props of the default slot.

> NOTE: The reference implementation (svelte 5.59.2) has two defects when such a `svelte:fragment` has siblings in the default slot content. The client renders its content at the end of the slot instead of its place, or throws a `TypeError`; and the client and the server make the bindings of its `let:` directives visible to the siblings, although [[ref:sec-let-directive-scoping]] and the scope analysis of the reference limit them to the fragment.

- [[req:legacy.fragment.early.placement]] It is a compile error with code `svelte_fragment_invalid_placement` if a `svelte:fragment` is not a direct child of a component or of `svelte:component`. (A direct child of `svelte:self` is rejected too.)
- [[req:legacy.fragment.early.attribute]] It is a compile error with code `svelte_fragment_invalid_attribute` if a `svelte:fragment` has an item other than an attribute or a `let:` directive. Attributes other than `slot` are accepted and have no effect.

> NOTE: The reference implementation rejects `svelte:fragment` as a direct child of `svelte:self` although it accepts elements with a `slot` attribute there. This specification follows the reference implementation.

## The let directive {#sec-let-directive}

### Syntax {#sec-let-directive-syntax}

```grammar
LetDirective ::= "let:" AttributeName? _ ("=" _ AttributeValue / !["'])
```

As for `on:` directives, the directive text is split at `|`; the part before the first `|` is the **slot prop name** and the other parts (modifiers) are ignored. The `AttributeValue`, if present, is the directive value; its expression is the **pattern** of the directive, an identifier, an object literal or an array literal interpreted as a destructuring pattern. A directive without a value has the pattern that is the identifier named by the slot prop name.

The expression of a directive value MUST be an identifier, or an object or array literal that is valid as a destructuring binding pattern whose targets are identifiers (with optional default values and rest elements). Other expressions (a member expression, an assignment expression, a literal, a call, or a literal containing such targets) are not valid `let:` values; whether and how the compiler rejects them is implementation-defined ([[ref:sec-annex-e-legacy]]).

> NOTE: The reference implementation throws an internal `TypeError` without an error code for values such as `let:x={y.z}` and `let:x={y = 1}` when the bindings are used, reports `js_parse_error` for an object literal with a shorthand initializer (`let:x={{ a = 1 }}`), which is not a valid expression, and accepts `let:x={1}` and `let:x={f()}` when the content does not use any binding.

- [[req:legacy.let.syntax]] An implementation MUST accept every `let:` directive matched by `LetDirective`, subject to the early errors below.

### Static semantics: early errors {#sec-let-directive-early-errors}

- [[req:legacy.let.early.missing-name]] It is a compile error with code `directive_missing_name` if the slot prop name is empty.
- [[req:legacy.let.early.value]] It is a compile error with code `directive_invalid_value` if the directive value contains text or more than one expression tag: an unquoted text value, an empty quoted value, a quoted value that contains anything besides one expression tag, or an unquoted value of several expression tags (`let:x={a}{b}`).
- [[req:legacy.let.early.placement]] It is a compile error with code `let_directive_invalid_placement` if a `let:` directive is on an element other than a component, a regular element, a slot element, a `svelte:element`, `svelte:component`, `svelte:self` or `svelte:fragment`. (Special elements that accept no directives report their own codes, [[ref:sec-special-elements]].)
- [[req:legacy.let.constant]] The bindings declared by a `let:` directive are constants: assigning them is a compile error with code `constant_assignment`, and binding them with `bind:` is a compile error with code `constant_binding` ([[ref:sec-assignments]], [[ref:scope.assign.binding-const]]).

A `let:` directive on a component whose content also has an explicit `children` snippet block is rejected with code `let_directive_snippet_conflict` by [[ref:snippet.props.let-conflict]].

### Static semantics: scoping {#sec-let-directive-scoping}

Each identifier of the pattern of a `let:` directive is declared as a template binding ([[ref:sec-scopes]]):

- on a component element (a component, `svelte:component` or `svelte:self`) without a `slot` attribute, in the scope of the default slot content of the element ([[ref:sec-slot-attribute]]), which includes a direct child with `slot="default"`. The start tag of the component element and its content for other slots do not see the binding;
- on a component element that has a `slot` attribute, and on a regular element, `svelte:element`, slot element or `svelte:fragment` with or without a `slot` attribute, in the scope of that element, so that its own attributes and its content can use it.

> NOTE: The reference implementation (svelte 5.59.2) does not support `slot="default"` here, which is a defect. For `<C let:v><p slot="default">{v}</p></C>` the compiler resolves `v` outside the component element (it accepts an assignment to `v`), the server output refers to an undeclared variable or to a variable of the script, and the client shows the slot prop but does not update it. For `<C><p slot="default" let:v>{v}</p></C>` the client passes the content as the `children` snippet, whose argument is not the slot props object, so `v` is undefined; the server is correct. Svelte 4 supported both: it copied the `let:` directives of the component to its content for `slot="default"`, "as they are for `slot="default"` only" (`InlineComponent.js`). The scope analysis (sveltejs/svelte#10395, commit 255693e78) treats every child with a `slot` attribute as named slot content, the server lost the directives of the component in sveltejs/svelte#12611 (commit c66d2cfcc), and the choice between slot and snippet (sveltejs/svelte#12421, commit 51f12d243) looks only at the directives of the component and of `svelte:fragment`.

### Runtime semantics {#sec-let-directive-runtime}

When slot content is rendered with slot props *slotProps*, each binding declared by a `let:` directive with slot prop name *n* has the value obtained by destructuring the current value of *slotProps*[*n*] with the pattern of the directive; it is re-evaluated when the slot prop changes.

A component in legacy mode that is not immutable can change a slot prop by mutating in place the object that is its value ([[ref:legacy.state.mutation]]): the slot prop then has the same object as before. A binding declared by a `let:` directive in a component in legacy mode has changed in this case ([[ref:sec-safeequals]]), whether or not the component that contains the directive is immutable. In a component in runes mode, whether the content is updated is implementation-defined if the object is not a state proxy ([[ref:sec-annex-e-legacy]]).

A default value or computed key of the pattern can refer to the identifiers that the same pattern declares before it, as in ECMAScript. What a name in a default value or computed key refers to when another `let:` directive of the same start tag declares that name is implementation-defined ([[ref:sec-annex-e-legacy]]).

- [[req:legacy.let.default]] A `let:name` directive on a component element MUST make the slot prop `name` of the default slot available to the default slot content as `name`.
- [[req:legacy.let.rename]] `let:name={local}` MUST make the slot prop `name` available as `local`. The slot prop name need not be an identifier (`let:data-x={x}`).
- [[req:legacy.let.destructure]] `let:name={pattern}` with an object or array literal MUST destructure the slot prop `name` into the identifiers of the pattern, applying the default values of the pattern.

> NOTE: The reference client (svelte 5.59.2) fails this requirement for patterns with default values (`let:x={[a = 1]}`, `let:x={{ k: a = 1 }}`) and for rest elements of array patterns (`let:x={[...a]}`), which is a bug: the compiler accepts the pattern without an error and the server applies it, but the client never registers the identifiers as bindings of the directive, so the content refers to a variable declared only inside a derived and instantiating it throws a `ReferenceError`. The helper that collects the identifiers (`extract_identifiers_from_destructuring`, commit fe8a9ce31) is marked "TODO This isn't complete" and has no case for default values or array rest elements. Svelte 4 rejected these patterns (and object rest elements, which the reference supports) with a compile error `invalid-let`, so rejecting default values would be another way to repair the inconsistency.
- [[req:legacy.let.named-slot]] A `let:` directive on an element or `svelte:fragment` with a `slot` attribute MUST receive the slot props of the slot that the attribute names (the default slot for `slot="default"`).
- [[req:legacy.let.slotted-component]] A `let:` directive on a component element that has a `slot` attribute MUST receive the slot props of that named slot, and the bindings MUST be usable in the attributes of that component element.
- [[req:legacy.let.children-invalid]] When the parent uses `let:` directives on a component element (or on a `svelte:fragment` of its default slot), the default content is passed only as the default slot, and the `children` prop is a function that throws a runtime error with code `invalid_default_snippet` when rendered ([[ref:snippet.props.invalid-default]]).
- [[req:legacy.let.runes-mode]] `let:` directives MUST work in runes mode without a warning.

## $$slots {#sec-legacy-dollar-slots}

In a component (in either mode), the identifier `$$slots` (when not shadowed) refers to an object computed once at initialization: it has the property `default` with the value true if the props object has a `children` property whose value is truthy, and the property *n* with the value true for each key *n* of the slot map.

- [[req:legacy.slots-object]] `$$slots` MUST have a truthy property for each slot for which the parent passed content (`default` for the default content), and no property for other slots.
- [[req:legacy.slots-object.children-attribute]] A truthy `children` prop passed as an attribute of the component element (`children={s}`) MUST make `$$slots.default` true, although it does not fill the default slot: a slot element of the default slot then renders its fallback content ([[ref:sec-renderslotelement]] step 7, [[ref:legacy.slot.interop-snippet]]).
- [[req:legacy.slots-object.runes]] `$$slots` MAY be used in runes mode; snippet blocks passed as children of the component element, and the implicit `children` content, count as slots.

## Interoperability with snippets {#sec-legacy-slots-interop}

Slots and snippets can be mixed across components:

- the default slot content of a component element is also passed as the `children` snippet when the parent uses no `let:` directives on it ([[ref:sec-component-children]]);
- a snippet block that is a direct child of a component element marks the slot of the same name (`default` for a snippet named `children`, which does not fill a slot named `children`) as filled with the value true in the slot map. If other content belongs to the same slot ([[ref:sec-slot-attribute]]), before or after the snippet block, the slot map has the slot function of that content instead: the slot element renders the content, and the snippet is passed only as a prop. (For the default slot this is a compile error, [[ref:snippet.props.conflict]].)

- [[req:legacy.slot.interop-snippet]] A slot element whose slot is filled by a snippet block passed as a child of the component element MUST render that snippet with the slot props object as its single argument (so `{#snippet item(props)}` receives the slot props as `props`), and what the snippet renders from a slot prop MUST be updated when the slot prop changes. A snippet passed as an ordinary attribute does not fill a slot.
- [[req:legacy.slot.interop-children]] The default slot content passed by a parent (in either mode, without `let:` directives) MUST be available to a runes-mode child as the `children` snippet.

> NOTE: In a marked legacy component, the reference client (svelte 5.59.2) does not update a template expression that reads a slot prop as a property of the snippet parameter (`{#snippet item(props)}{props.v}{/snippet}`) when the slot prop changes, which is a defect. With a destructured parameter (`{#snippet item({ v })}`), and in a runes-mode parent, the expression is updated.
