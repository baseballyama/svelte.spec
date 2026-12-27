---
id: sec-svelte-element
title: The svelte:element element
---

The `<svelte:element>` element renders an element whose tag name is the value of an expression, evaluated at runtime. It may appear anywhere a regular element may appear.

```svelte
<svelte:element this={tag} class="box" onclick={handle}>content</svelte:element>
```

## Static semantics {#sec-svelte-element-static-semantics}

The **`this` attribute** of a `svelte:element` is its first attribute (not a directive) named `this`. It is removed from the attributes of the element; the remaining attributes, directives and attachments are the element's **attributes**. A `bind:this` directive is not the `this` attribute: `<svelte:element this={tag} bind:this={el}>` has both, and does not violate the uniqueness of attribute names ([[ref:sec-attributes-early-errors]]).

The **tag expression** of a `svelte:element` is determined from the value of its `this` attribute:

1. If the value is a single expression, unquoted or quoted (`this={tag}`, `this="{tag}"`), the tag expression is that expression.
2. Otherwise the value is a text value or a sequence of chunks (`this="div"`, `this=div`, `this="h{level}"`, `this={a}{b}`); the tag expression is the first chunk: a string literal with the decoded text of a text chunk, or the expression of an expression chunk.

> NOTE: In case 2, `this="h{level}"` uses only the text `h`. The reference implementation keeps this behavior of earlier versions of Svelte for compatibility and warns about it; a future version is expected to reject such values.

## Static semantics: early errors {#sec-svelte-element-early-errors}

- [[req:svelte-element.missing-this]] It is a compile error with code `svelte_element_missing_this` if a `svelte:element` has no attribute named `this`, or if its `this` attribute has no value (`<svelte:element this>`).
- [[req:svelte-element.bind-this-ok]] A `svelte:element` with both a `this` attribute and a `bind:this` directive MUST be accepted.

The other attributes, directives and attachments of a `svelte:element` are subject to the rules that apply to regular elements ([[ref:sec-attributes]], [[ref:sec-directives]]). A shorthand `{this}` is a syntax error, since `this` is a reserved word ([[ref:sec-attributes]]).

## Static semantics: warnings {#sec-svelte-element-warnings}

- [[req:svelte-element.invalid-this-warning]] The compiler MUST emit the warning `svelte_element_invalid_this` if the value of the `this` attribute of a `svelte:element` is not a single expression (case 2 above), including a quoted text value such as `this="div"` and an empty value `this=""`.
- [[req:svelte-element.expression-no-warning]] No such warning is emitted for `this={expression}` or `this="{expression}"`.

## Static semantics: namespace {#sec-svelte-element-namespace}

### SvelteElementNamespace ( element ) {#sec-svelteelementnamespace}

The **static namespace** of a `svelte:element` is determined at compile time:

```algorithm
SvelteElementNamespace(element)
1. If element has an attribute named `xmlns` whose value is a text value v, then
   a. If v is the SVG namespace (`http://www.w3.org/2000/svg`), return SVG.
   b. If v is the MathML namespace (`http://www.w3.org/1998/Math/MathML`), return MathML.
   c. Return HTML.
2. For each ancestor a of element, from the innermost outwards, do
   a. If a is a component, `svelte:component`, `svelte:fragment` or a snippet block, return the namespace given by the `namespace` compile option ([[ref:options.namespace]]).
   b. If a is a regular element named `foreignObject`, return HTML.
   c. If a is a regular element or a `svelte:element`, return the namespace in which a is created (for a `svelte:element`, its static namespace).
3. Return the namespace given by the `namespace` compile option.
```

### ElementCreationNamespace ( element, tag ) {#sec-elementcreationnamespace}

```algorithm
ElementCreationNamespace(element, tag)
1. If element has an attribute named `xmlns` whose value is not a text value, then
   a. Let v be the current value of that attribute.
   b. If v is undefined or null, return the HTML namespace.
   c. Return ToString(v).
2. Let ns be SvelteElementNamespace(element).
3. If ns is SVG, or tag is `svg`, return the SVG namespace.
4. If ns is MathML, return the MathML namespace.
5. Return the HTML namespace.
```

When *a* in step 2.c of SvelteElementNamespace is a regular element whose classification by name ([[ref:sec-namespace-classification]]) is not the namespace in which it is created, the static namespace of element is implementation-defined (Annex E). This concerns markup such as `<svg><foo><svelte:element this={tag} /></foo></svg>`, `<div><rect><svelte:element this={tag} /></rect></div>` and an `svg` element inside a MathML element.

The namespace of the content of a `svelte:element` is determined from its static namespace as for a regular element ([[ref:sec-namespaces]]).

- [[req:svelte-element.ns.svg-parent]] A `svelte:element` without an `xmlns` attribute MUST create its element in the SVG namespace if its nearest enclosing element in the same component (found through blocks, but not through components and snippet blocks, step 2) is an SVG element other than `foreignObject`, or a `svelte:element` whose static namespace is SVG. A `svelte:element` that is an SVG element only because of its runtime tag or of an `xmlns` expression does not count: in `<svelte:element this={'svg'}><svelte:element this={'g'} /></svelte:element>`, the inner element is an HTML element.
- [[req:svelte-element.ns.foreign-object]] A `svelte:element` without an `xmlns` attribute whose nearest enclosing element is a `foreignObject` element MUST create its element in the HTML namespace, unless its tag is `svg` ([[ref:svelte-element.ns.svg-tag]]).
- [[req:svelte-element.ns.svg-tag]] A `svelte:element` whose tag is `svg` MUST create an element in the SVG namespace, whatever its static namespace, unless its `xmlns` attribute is an expression ([[ref:svelte-element.ns.dynamic-xmlns]]).
- [[req:svelte-element.ns.xmlns]] A `svelte:element` with a text `xmlns` attribute equal to the SVG namespace MUST create its element in the SVG namespace, even at the top level of an HTML component.
- [[req:svelte-element.ns.xmlns-other]] A `svelte:element` with a text `xmlns` attribute that is neither the SVG nor the MathML namespace (for example the HTML namespace) MUST create its element in the HTML namespace, even inside an SVG element (step 1c), unless its tag is `svg` ([[ref:svelte-element.ns.svg-tag]]).
- [[req:svelte-element.ns.mathml]] A `svelte:element` whose static namespace is MathML (inside a MathML element, or with a text `xmlns` attribute equal to the MathML namespace) MUST create its element in the MathML namespace, unless its tag is `svg` ([[ref:svelte-element.ns.svg-tag]]) or its `xmlns` attribute is an expression.
- [[req:svelte-element.ns.option]] A `svelte:element` at the top level of a component, or directly in the content of a component or snippet, MUST use the namespace of the `namespace` compile option ([[ref:options.namespace]]), unless it has an `xmlns` attribute or its tag is `svg`.
- [[req:svelte-element.ns.dynamic-xmlns]] A `svelte:element` whose `xmlns` attribute is an expression MUST create its element in the namespace given by the value of that expression when the element is created, whatever its tag and its static namespace; undefined and null give the HTML namespace.

> NOTE: The reference implementation creates a `svelte:element` whose static namespace is MathML in the SVG namespace on the client, whether the namespace comes from a MathML ancestor or from a text `xmlns` attribute (tests `16-special-elements/element-ns-mathml` and `16-special-elements/element-ns-xmlns-mathml`; it passes a single "foreign namespace" flag to the runtime, which interprets it as SVG). Server rendering and hydration are not affected, because the element is created by the HTML parser. This is a defect of the MathML support added by sveltejs/svelte#11387 (commit 8be6fdde54bb36d514c4295f5c9260ca45320d33), which records MathML separately from SVG for `svelte:element` but passes either to the `is_svg` parameter of the runtime; sveltejs/svelte#19295 (commit 64fd0ce62, svelte 5.60.1) fixed it, and the documentation says that `xmlns` makes the namespace explicit; [[ref:svelte-element.ns.mathml]] specifies the intended behavior.

## Runtime semantics: client {#sec-svelte-element-client}

### CreateSvelteElement ( element, anchor ) {#sec-createsvelteelement}

```algorithm
CreateSvelteElement(element, anchor)
1. If the component is compiled in development mode, then
   a. Let initial be ? Evaluate(the tag expression of element).
   b. If ToBoolean(initial) is true and initial is not a String, throw a runtime error with code `svelte_element_invalid_this_value`.
   c. If ToBoolean(initial) is true, initial is a void element name ([[ref:sec-void-elements]]), and element has any content (any node, including white space text), emit a warning with code `dynamic_void_element_content`.

   The number of times the tag expression is evaluated by step 1 is implementation-defined (Annex E): the reference evaluates it once for step 1b and, when element has content, once more for step 1c.
2. Let slot be CreateBranchSlot(anchor) ([[ref:sec-blocks]]).
3. Let previous be null.
4. Perform CreateEffect(block, a closure that performs the following steps when run):
   a. Let tag be ? Evaluate(the tag expression of element).
   b. If ToBoolean(tag) is false, then
      i. Set previous to null.
      ii. Perform UpdateBranchSlot(slot, null, empty).
      iii. Return unused.
   c. Let replacing be true if previous is not null, and false otherwise.
   d. Set previous to tag.
   e. If replacing is true, save IntrosEnabled and set it to false.
   f. Let result be Completion(UpdateBranchSlot(slot, tag, a closure that, given an anchor a, performs CreateDynamicElement(element, tag, a), true)).
   g. If replacing is true, restore IntrosEnabled.
   h. Return ? result.
5. Return unused.
```

A falsy tag selects no branch (step 4.b): the element that was shown is paused and removed after its outros ([[ref:transition.svelte-element.toggle]]). A String tag selects the branch of that tag, and the other branches that are not being removed are destroyed at once, without outros, and the new element is created while IntrosEnabled is false if an element was selected by the run before ([[ref:transition.svelte-element.replace]]); an element of the same tag that is being removed is selected again ([[ref:transition.svelte-element.reselect]]), and one of another tag keeps playing its outros.

### CreateDynamicElement ( element, tag, anchor ) {#sec-createdynamicelement}

```algorithm
CreateDynamicElement(element, tag, anchor)
1. Let ns be ElementCreationNamespace(element, tag).
2. Let el be the result of creating an element with local name tag in namespace ns (as by `document.createElementNS(ns, tag)`; in the HTML namespace, as by `document.createElement(tag)`, which converts tag to ASCII lowercase).
3. Apply the attributes, directives and attachments of element to el as for a regular element with a spread attribute ([[ref:sec-attribute-runtime]], [[ref:sec-event-svelte-element]]).
4. Instantiate the content of element into el.
5. Insert el before anchor.
6. Return unused.
```

UpdateBranchSlot keys the branch on tag: the element is kept while the tag is the same String, and recreated when it changes ([[ref:sec-blocks]]).

- [[req:svelte-element.create]] A `svelte:element` whose tag expression evaluates to a non-empty String MUST render one element with that tag name (lowercased as by `document.createElement` in the HTML namespace), with its attributes, directives and content applied as for a regular element with a spread attribute ([[ref:svelte-element.attributes]]).
- [[req:svelte-element.falsy]] A `svelte:element` whose tag expression evaluates to a value for which ToBoolean is false (undefined, null, `false`, `0`, the empty String) MUST render nothing: neither the element nor its content. Its attributes and directives are not applied. Whether an expression that is the value of an `xmlns` attribute is evaluated all the same is implementation-defined (Annex E).
- [[req:svelte-element.tag-change]] When the value of the tag expression changes to a different String, the existing element and its content MUST be destroyed and a new element with the new tag name MUST be created, with its attributes and content instantiated anew, unless an element of the `svelte:element` with the new tag name is still being removed ([[ref:transition.svelte-element.reselect]]). `bind:this` is updated to the new element.
- [[req:svelte-element.tag-same]] When the tag expression is evaluated again and yields the same String, the existing element MUST be kept.
- [[req:svelte-element.tag-toggle]] When the value changes from a falsy value to a String, the element MUST be created; when it changes from a String to a falsy value, the element MUST be removed.
- [[req:svelte-element.bind-this-null]] When the element is removed because the value of the tag expression became falsy, a `bind:this` directive of the `svelte:element` MUST set its bound expression to null.
- [[req:svelte-element.intro]] When the element is recreated because the tag changed from one String to another, intro transitions of the new element MUST NOT run; when it is created because the value changed from a falsy value to a String, they run as for an element created by a block ([[ref:sec-transitions]]).
- [[req:svelte-element.attributes]] The attributes, event attributes, `class:` and `style:` directives, `use:` actions, attachments and `bind:this` of a `svelte:element` MUST apply to the created element, and MUST be serialized by server rendering, as on a regular element with a spread attribute ([[ref:sec-spread-attributes]]). For example, an attribute without a value has the value `true`, so `data-x` gives `data-x="true"`, and an attribute whose value is a function is omitted.

> NOTE: The server output of the reference treats the attributes as those of a regular element without a spread attribute: it has `data-x=""`, and the source text of a function. This is a defect ([[ref:sec-annex-f-element-server-attributes]]), like the difference for a quoted `class` value ([[ref:sec-annex-f-class-quoted-dynamic]]).

- [[req:svelte-element.custom-element-props]] Because the attributes are applied as with a spread attribute, when the tag is the name of a custom element, an attribute whose name is a property of the created element MUST be set as that property; when the element is recreated with an HTML tag that has no such property, the same attribute MUST be set as a content attribute ([[ref:sec-attribute-runtime]]).
- [[req:svelte-element.void]] When the tag is a void element name, the element MUST be rendered without children in server output, and, if the element that the client creates is an HTML element other than `command`, its HTML serialization on the client MUST have no children. Whether the HTML serialization on the client shows the content of a `command` element, or of an element in another namespace, is implementation-defined (Annex E): the HTML standard does not serialize these elements as void.
- [[req:svelte-element.invalid-this-value]] In development mode, if the initial value of the tag expression is truthy and not a String, a runtime error with code `svelte_element_invalid_this_value` MUST be thrown when the element is instantiated (on the client and on the server).
- [[req:svelte-element.void-content-warning]] In development mode, when the initial value of the tag expression is a void element name and the `svelte:element` has content, the runtime MUST emit the warning `dynamic_void_element_content`, on the client and during server rendering. This warning is development-only.
- [[req:svelte-element.invalid-name-client]] On the client, if the tag is a String that is not a valid element name for the DOM ([DOM, createElement](https://dom.spec.whatwg.org/#dom-document-createelement)), creating the element MUST throw the DOM exception (`InvalidCharacterError`); such an exception is handled like any other exception thrown while rendering ([[ref:sec-reactivity-errors]]).

Whether the tag expression is validated again (step 1) when its value changes after instantiation is implementation-defined (Annex E).

## Runtime semantics: server {#sec-svelte-element-server}

- [[req:svelte-element.server]] Server rendering MUST output a `svelte:element` whose tag is truthy as a start tag with that name and the serialized attributes ([[ref:sec-attribute-runtime-server]]), its content, and an end tag; if the tag is a void element name, the content and end tag are omitted. If the tag is falsy, nothing is output.
- [[req:svelte-element.server.placement-dev]] In development mode, the rendered tag of a `svelte:element` MUST take part in the server-side nesting check of [[ref:html.placement.ssr-dev]], both as the parent and as the child of other elements, as a regular element with that tag name would.
- [[req:svelte-element.server.rcdata]] When the tag is `title` or `textarea` (whose content an HTML parser reads as escapable raw text) and the client creates no element in the content, the server output of the content MUST be such that parsing it yields, as the text of the element, the same text that the client creates, whether the text comes from text, expression tags, blocks, components, snippets or `{@html}` tags. This includes values that contain `<`, `&` or an end tag such as `</title>`, and a line feed at the start of the content of a `textarea`, which the HTML parser drops if it directly follows the start tag. Nothing that the implementation adds to the output for hydration may become part of the text.

When the client creates elements in a `title` or `textarea` element, for example those of a nested `svelte:element`, no HTML text can express the result; the server output of that content, and the result of hydrating it, is implementation-defined (Annex E).

> NOTE: The reference writes the comments that mark blocks, components and `{@html}` tags for hydration also into the content of a `title` or `textarea` element, where an HTML parser reads them as text: `<svelte:element this={'title'}>{#if true}a{/if}</svelte:element>` shows the title `<!--[0-->a<!--]-->` until the application is hydrated, which then reports `hydration_mismatch` ([[ref:sec-annex-f-element-rcdata-markers]]). It also loses a line feed at the start of a `textarea` ([[ref:sec-annex-f-element-textarea-newline]]). Both are defects; the tests `16-special-elements/element-rcdata-block`, `element-rcdata-html-tag` and `element-textarea-newline` are expected failures.

> NOTE: For a tag that is `script` or `style` (raw text, in which an HTML parser does not decode character references), how the server serializes the values of expression tags in the content, and therefore whether parsing the output yields the text that the client creates when a value contains `<` or `&`, is implementation-defined (Annex E). The reference implementation escapes such values as in any other content (`{'a<b&c'}` is output as `a&lt;b&amp;c`), so that the parsed text differs from the client's text; this keeps a value such as `</style>` from ending the element early. Static text and values without `<` or `&` are output as they are.

- [[req:svelte-element.server.invalid-tag]] If the tag is truthy and does not match the regular expression of valid tag names below, server rendering MUST throw a runtime error with code `dynamic_element_invalid_tag`, in development and production mode.

The valid tag names for server rendering are those that match, in their entirety, `^[a-zA-Z][a-zA-Z0-9]*(-[a-zA-Z0-9.\-_·À-ÖØ-öø-ͽͿ-῿‌-‍‿-⁀⁰-↏Ⰰ-⿯、-퟿豈-﷏ﷰ-�\u{10000}-\u{EFFFF}]*)?$` (flag `u`), the third form of IsValidElementName ([[ref:sec-isvalidelementname]]). This prevents a value such as `div onclick=alert(1)` from injecting markup.

Server rendering compares the tag with the void element names, and with `title` and `textarea` ([[ref:svelte-element.server.rcdata]]), exactly (case-sensitively, [[ref:sec-void-elements]]), while the client creates HTML elements with the lowercased tag.

> NOTE: For a tag such as `BR` that matches a void element name only ASCII case-insensitively, the reference implementation outputs the content and an end tag on the server (`<BR>x</BR>`), while the client creates a `br` element; hydrating that output reports `hydration_mismatch`. The server output and the hydration of such a tag, and of one that matches `title` or `textarea` only ASCII case-insensitively, are implementation-defined (Annex E).

## Runtime semantics: hydration {#sec-svelte-element-hydration}

- [[req:svelte-element.hydrate]] When hydrating, a `svelte:element` whose tag on the client is truthy and is the tag that server rendering used for the server-rendered element MUST claim that element instead of creating a second one, and hydrate its attributes, directives and content; the result is the same DOM as after a client-side mount. In particular, [[ref:attr.runtime.hydration-remove-defaults]] applies to a `svelte:element` whose tag is `input`.

> NOTE: The reference does not remove the server-rendered `value` and `checked` content attributes of a `svelte:element` whose tag is `input`, as it does for a regular `input` element with or without a spread attribute, so the element keeps defaults that it does not have after a client-side mount. This is a defect ([[ref:sec-annex-f-element-input-defaults]]); the test `16-special-elements/element-hydrate-remove-defaults` is an expected failure.

When the tag on the client differs from the tag that server rendering used, including when exactly one of them is nullish, the result of hydration is implementation-defined (Annex E), like other differences in the static structure of the template ([[ref:sec-hydration-repairs]]).

> NOTE: The reference claims the server-rendered element before it evaluates the tag, and keeps it in place whatever the tag is. For `<div><svelte:element this={tag}>x</svelte:element></div>`, rendered on the server with `tag = 'b'` and hydrated with `tag = null`, the DOM after hydration is `<div><b>x</b></div>`, while a client-side mount gives `<div></div>`. A Svelte maintainer described keeping the server's element for a different tag as expected (sveltejs/svelte#14272); whether a nullish client tag is to remove the element is an open question ([[ref:sec-annex-f-unclear]]).
