---
id: sec-custom-renderer-rendering
title: Rendering with a custom renderer
---

## The renderer option of mount {#sec-custom-renderer-mount}

`mount(component, options)` ([[ref:sec-mount]]) accepts a `renderer` option. When it is given (and not nullish), the `target` and the optional `anchor` are nodes of that renderer: usually a fragment created with its `createFragment`.

```js
import { mount, unmount } from 'svelte';
import renderer from './renderer.js';
import Scene from './Scene.svelte';

const root = renderer.createFragment();
const app = mount(Scene, { target: root, renderer, props: { speed: 0.1 } });
```

```algorithm
MountWithRenderer(component, options)
1. Let renderer be options.renderer.
2. Let previous be the current renderer. Set the current renderer to renderer.
3. Perform the steps of mount ([[ref:sec-mount]]) with component and options, with these differences:
   a. the content is inserted into options.target (before options.anchor, if given) with the operations of renderer;
   b. no delegation root is created for options.target ([[ref:sec-delegation-roots]]).
4. Set the current renderer to previous (also when step 3 throws).
5. Return the instance exports object returned by step 3.
```

- [[req:renderer.mount.target]] Without an `anchor`, the content of the instance MUST be inserted at the end of `target`, after the nodes it already has, using the renderer.
- [[req:renderer.mount.anchor]] With an `anchor`, the content MUST be inserted before the anchor.
- [[req:renderer.mount.unmount]] `unmount` ([[ref:sec-unmount]]) MUST remove from the target, with the renderer, every node that the instance inserted, and no other node.
- [[req:renderer.mount.props-exports]] Props, the instance exports object and reactivity MUST work as they do for a DOM mount.
- [[req:renderer.mount.context]] The entries of the `context` option of `mount` ([[ref:sec-mount]]) MUST be visible to `getContext` in the instance and its descendants, as for a DOM mount, also when the instance is rendered across a crossing ([[ref:renderer.cross.mount-dom-target]]); the given `Map` is not modified ([[ref:api.mount.context-copy]]).
- [[req:renderer.mount.identity]] The renderer is compared by identity. When it is not the renderer of the component (for example a wrapper or proxy of the renderer object, another custom renderer, or a custom renderer used to mount a DOM component), the component is rendered across a crossing whose host is the given renderer ([[ref:sec-renderer-crossings]]).

`hydrate` has no `renderer` option ([[ref:sec-custom-renderer-hydration]]).

### Class components and custom elements {#sec-custom-renderer-class-components}

The class component API ([[ref:sec-legacy-component-api]]) has no `renderer` option, and neither have custom elements.

- [[req:renderer.mount.class-component]] Creating an instance of a custom renderer component with a DOM target with `createClassComponent` of `svelte/legacy` MUST render it across a crossing whose host is the DOM, as `mount` without the `renderer` option does ([[ref:renderer.cross.mount-dom-target]]).
- [[req:renderer.mount.class-component-new]] When a custom renderer component compiled with `compatibility.componentApi` set to 4 is called with `new` ([[ref:legacy.api.v4.new]]), the instance MUST be created as by MountWithRenderer ([[ref:sec-custom-renderer-mount]]) with the renderer of the component as the renderer: the `target` and the optional `anchor` are nodes of that renderer, the content is inserted into the target with its operations, and no crossing is created. `$set`, `$destroy` and the other members of the instance work as for a DOM component.
- [[req:renderer.mount.class-component-new-dom-target]] In the same case, the `target` and the `anchor` MUST be passed to the operations of the renderer as they are, even if they are DOM nodes: the implementation MUST NOT render the component across a crossing whose host is the DOM, as `mount` and `createClassComponent` do. When an operation of the renderer throws for such a node, the exception MUST propagate out of the constructor, and the renderer that was current before the call MUST be current again.
- [[req:renderer.ce.crossing]] A custom renderer component compiled as a custom element ([[ref:sec-custom-elements]]) MUST render its content across a crossing whose host is the DOM, at its position in the shadow root (or in the element, without a shadow root).

> NOTE: In short, `new Component({ target })` on a custom renderer component means `mount(Component, { target, renderer })` with the component's own renderer, so the target must be created by that renderer. To render such a component into a DOM element, use `mount` without the `renderer` option, or `createClassComponent`, which create a crossing ([[ref:renderer.mount.class-component]], [[ref:renderer.cross.mount-dom-target]]). The only difference from MountWithRenderer is that the target is still treated as a delegation root ([[ref:sec-delegation-roots]], [[ref:sec-annex-e-custom-renderers]]). A Svelte maintainer decided that this behavior is intended ([[ref:sec-annex-f-intended]]). The type `ComponentConstructorOptions` describes DOM targets only, and the crossing check of sveltejs/svelte#19309 explicitly skips `new`.

> EXAMPLE: With `Scene.svelte` using `<svelte:options customRenderer="./renderer.js" />` and compiled with `compatibility: { componentApi: 4 }`:
>
> ```js
> import renderer from './renderer.js';
> import Scene from './Scene.svelte';
>
> // works: the target is a node of the component's renderer
> const root = renderer.createFragment();
> const scene = new Scene({ target: root, props: { speed: 0.1 } });
>
> // throws: a DOM element is not a node of the renderer, and no crossing is created
> new Scene({ target: document.body });
> ```

## Component instantiation {#sec-custom-renderer-component-instantiation}

When the feature is enabled, InstantiateComponent ([[ref:sec-component-instantiation]]) begins with the following steps, where renderer is the renderer of the component (null for a DOM component):

```algorithm
1. If renderer is not the current renderer, then
   a. Return CrossRenderers(renderer, anchor, a step list that instantiates the component at the anchor it is given) ([[ref:sec-crossrenderers]]).
2. Let previous be the current renderer. Set the current renderer to renderer.
3. Continue with the steps of InstantiateComponent; set the current renderer to previous when they complete (also abruptly).
```

- [[req:renderer.construct.components]] A component whose renderer is the current renderer MUST be rendered in place, as a component is rendered in the DOM: its nodes are inserted with the current renderer directly into the parent element (or fragment) of its position, without a crossing.

## Nodes {#sec-custom-renderer-nodes}

The template of a custom renderer component is built from the same tree that a DOM component builds from the same markup ([[ref:sec-markup]]), with each node created by the renderer:

- [[req:renderer.tree.elements]] Each element MUST be created with `createElement(name)`, where name is the element name exactly as written in the markup, including its case and any `-` or `:` it contains. Element names have no meaning to the implementation: there are no void elements other than by self-closing syntax, no namespace is passed to the renderer, and there are no special elements such as `template`, `select`, `option`, `selectedcontent`, `noscript` or elements whose names contain a hyphen (but see [[ref:sec-elements]] for the names that the parser itself treats specially).
The compile-time classification of element names ([[ref:sec-namespaces]]) still applies to custom renderer content where it decides the structure of the tree, as it does for the same markup in a DOM component: it decides which white-space-only text nodes are removed ([[ref:renderer.tree.text]], [[ref:markup.whitespace.removable]], [[ref:markup.whitespace.svg-text]]; for example between the children of elements named `svg`, `table`, `tr` or `select`, but not inside an element named `text` within `svg`), and the wrapper of a component with custom properties ([[ref:renderer.attr.custom-properties]]). It has no other effect: in particular it does not change the names passed to `createElement`.

- [[req:renderer.tree.template]] The children of a `template` element MUST be children of the element created for it.
- [[req:renderer.tree.text]] Text MUST be created with `createText`. Each run of adjacent text and expression tags MUST be one text node, and its text MUST be the same String as the data of the corresponding text node that the same markup produces in a DOM component, after white space handling ([[ref:sec-whitespace]]).
- [[req:renderer.tree.text-update]] When the value of an expression tag changes, the text MUST be updated by calling `setText` on the existing text node with the new text of the whole run.
- [[req:renderer.tree.comments]] HTML comments of the markup MUST be created with `createComment(data)`, with their data, when the `preserveComments` compile option is true; otherwise they are not rendered. Two cases are implementation-defined (Annex E): whether a fragment that consists of a single comment creates that comment or an empty one, and whether comments that are the only content of a component element are passed as `children` ([[ref:component.props.children-absent]]) and so rendered.
- [[req:renderer.tree.markers]] Every other node that the implementation creates in content of a custom renderer, to mark the positions of blocks, components, snippets and similar constructs, MUST be a comment created with `createComment`. The implementation MUST NOT create empty text nodes or additional elements as markers (but see [[ref:sec-custom-renderer-custom-properties]]).

The number, positions and data of marker comments are implementation-defined (Annex E); the reference implementation creates them with the empty String as data. A renderer may treat every comment as invisible.

> NOTE: The reference implementation creates an element named exactly `noscript` (case-sensitively) without its attributes, event attributes and children, as it does for the `noscript` element of a DOM component ([[ref:markup.element.noscript]]). This contradicts [[ref:renderer.tree.elements]] and the documentation of the reference implementation, which states that the elements of a custom renderer component have no special meaning; it is a reference bug: the author of sveltejs/svelte#18042 stated there that "every special case for the DOM should be skipped in custom renderers", and that pull request removed the other ones (for example commits f68d6af17 for `template`, 8f8ac035c for `select` and `option` values and 84ee6a0e5 for `selectedcontent`), but the early return for `noscript` (which dates from sveltejs/svelte#9953, long before custom renderers) was left; it is unchanged on main at bb1b2017a. See also the related open issue sveltejs/svelte#19385. The test `element-noscript` checks the intended behavior.

> NOTE: In development mode, the reference implementation emits the runtime warning `dynamic_void_element_content` for a `<svelte:element>` in a custom renderer component whose `this` value is the name of an HTML void element and that has children, although the children are rendered. Whether this warning is emitted in custom renderer content is implementation-defined (Annex E).

## Attributes {#sec-custom-renderer-attributes}

Attributes of elements in custom renderer components are not converted to DOM attributes or properties. Each attribute is set by calling `setAttribute(element, name, value)` with the value as computed by the component, and removed by calling `removeAttribute(element, name)`.

- [[req:renderer.attr.name-case]] The name passed to the renderer MUST be the attribute name as written (or, for a spread attribute, the property key), without changing its case.
- [[req:renderer.attr.value-as-is]] The value of an attribute whose value is an expression MUST be passed as it is: a number, a boolean, an array, an object, a function and so on are not converted to Strings. This includes the attributes that a DOM component sets as properties, such as `value`, `checked`, `selected`, `defaultValue` and `defaultChecked`. The exception is `autofocus` in a spread or on a `svelte:element`: whether a value that is falsy but not nullish is passed to `setAttribute`, or the attribute is removed, is implementation-defined (Annex E).
- [[req:renderer.attr.text-value]] The value of an attribute whose value is a single expression tag, quoted or not, MUST be the value of the expression. The value of an attribute whose value is text MUST be that String, and the value of an attribute whose value mixes text and expression tags MUST be the String concatenation ([[ref:sec-attributes]]).
- [[req:renderer.attr.boolean]] The value of an attribute without a value MUST be either the empty String or true. Which one is implementation-defined (Annex E).
- [[req:renderer.attr.nullish]] When the value of an attribute (or of a spread property) changes to null or undefined, `removeAttribute` MUST be called instead of `setAttribute`. `setAttribute` MUST NOT be called for an initial value that is null or undefined; whether `removeAttribute` is called for it is implementation-defined (Annex E). The value false is passed to `setAttribute` like any other value.
- [[req:renderer.attr.update]] When the value of an attribute changes, `setAttribute` (or `removeAttribute`) MUST be called with the new value.
- [[req:renderer.attr.class]] The `class` attribute, the `class:` directives and the scoping class of an element MUST be combined as for a DOM element ([[ref:sec-class-attribute]], [[ref:sec-class-directive]]) into one String, which is set as the `class` attribute; when the `class` attribute is null or undefined and there are no other classes, the attribute is removed.
- [[req:renderer.attr.style]] The `style` attribute and the `style:` directives of an element that has at least one `style:` directive, or whose `style` attribute has an expression tag, MUST be combined into one String of declarations ([[ref:sec-style-directive]]), which is set as the `style` attribute whenever any of them changes. When the result has no declarations, the attribute is removed; on an element without `style:` directives, an implementation may instead set it to the value converted to a String (such as the empty String) if that value is neither null nor undefined (Annex E).
- [[req:renderer.attr.style-static]] A `style` attribute whose value is text, on an element without `style:` directives, MUST be set to that text like any other text attribute, also when the text is empty.
- [[req:renderer.attr.spread]] The attributes and spread properties of an element with a spread attribute are merged as specified by ApplySpreadAttributes ([[ref:sec-applyspreadattributes]]). Each property of the merged object MUST be set as an attribute named after the property key, with its value as is (a function included), except: a key that begins with `$$` is ignored; a key whose first two code points are `on` (the key `on` included, [[ref:event.spread.handler]]) is an event handler ([[ref:renderer.event.spread]]), whatever its value; and a key longer than two code points whose first two code points are another case variant of `on` (such as `On` or `ON`) is ignored, also when it comes from an attribute of the element rather than from a spread object. A property whose value becomes nullish, or that is no longer present after an update, MUST be removed with `removeAttribute`.

The ignored keys of a spread follow the rules for DOM elements ([[ref:attr.runtime.event-not-attribute]], [[ref:attr.spread.skipped]]); without a spread attribute, an attribute named for example `Onfoo` is an ordinary attribute and is passed to `setAttribute`.

> NOTE: The reference implementation at the pinned version does not pass a spread property whose value is a function (and whose key is not an event handler) to `setAttribute`, as it does for DOM elements ([[ref:attr.spread.skipped]]). This contradicts [[ref:renderer.attr.value-as-is]], and was reported as sveltejs/svelte#19431 and fixed after the pinned version by sveltejs/svelte#19433 (commit 35753ba31); the test `attribute-spread-function-value` checks the intended behavior.

The implementation-defined aspects of attributes (Annex E) are: the order in which the attributes of an element are set; whether `setAttribute` is called again with an unchanged value; whether `removeAttribute` is called for an initial nullish value (the reference implementation calls it for null but not for undefined, except for `class` and `style`, for which it is called for both); the exact formatting of the `class` and `style` Strings (the reference implementation separates classes with one space and writes each declaration as `name: value;`); the treatment of the spread key `__value` (which the reference implementation passes as the attribute `value`); and the treatment of a falsy value that is not nullish of the attribute `autofocus` in a spread or on a `svelte:element` (the reference implementation removes the attribute, [[ref:renderer.attr.value-as-is]]).

> NOTE: The reference implementation at the pinned version passes `value` as `value ?? ""` when it is written directly, so a nullish `value` is set to the empty String rather than removed, and passes `checked`, `selected` and `defaultChecked` as the empty String when truthy and removes them otherwise. In a spread, `value`, `checked` and `selected` are passed as they are. The conversions contradict [[ref:renderer.attr.value-as-is]] and [[ref:renderer.attr.nullish]], which are also what the documentation of the reference implementation states; they were reported as sveltejs/svelte#19435 and removed after the pinned version by sveltejs/svelte#19437 (commit 0f61bdd1b). The test `attribute-form-values-direct` checks the intended behavior.

### Custom properties {#sec-custom-renderer-custom-properties}

- [[req:renderer.attr.custom-properties]] A component with custom property attributes ([[ref:sec-component-custom-properties]]) rendered in content of a custom renderer MUST be wrapped in one element created by the renderer that is current at the position of the component (the renderer of the enclosing content, also when the component itself is rendered across a crossing), whose `style` attribute is a String with one declaration `name: value` for each custom property whose value is not null, undefined or the empty String ([[ref:css.custom-property.nullish]]); the attribute is set again when a custom property changes. The content of the component is rendered inside the wrapper. The order of the custom property declarations and the formatting of the String (white space, the final `;`) are implementation-defined, as for the `style` attribute (Annex E).
- [[req:renderer.attr.custom-properties-dom-content]] A custom renderer component with custom property attributes in DOM content MUST be wrapped as a DOM component is ([[ref:sec-component-custom-properties]]): the wrapper is a DOM element, and the crossing of the component ([[ref:sec-renderer-crossings]]) is created inside it.
- [[req:renderer.attr.custom-properties-wrapper]] When the namespace of the position of the component, determined from the names of the surrounding elements and the `namespace` option exactly as for a DOM component ([[ref:sec-fragment-namespace]]), is HTML or MathML, the wrapper MUST be created with `createElement("svelte-css-wrapper")`, and its `style` String MUST begin with the declaration `display: contents`, followed by the custom properties. This holds inside an element named `svg` when the component is inside a descendant element whose name is not an SVG element name, or inside `foreignObject`.

When that namespace is SVG (inside an element named `svg` or another SVG element name, at the top level of a template whose other elements all have SVG element names, or with `namespace="svg"`), the name of the wrapper element and whether its `style` String contains `display: contents` are implementation-defined (Annex E); the reference implementation then creates the wrapper with `createElement("g")`, and its `style` String has only the custom properties, as for a DOM component ([[ref:css.custom-property.svg]]).

> NOTE: Whether element names should affect the wrapper in custom renderer content is an open question. For the wrapper being `svelte-css-wrapper` in every position: the documentation of the reference implementation states that the elements of a custom renderer component have no special meaning to Svelte, and the author of sveltejs/svelte#18042 stated that "every special case for the DOM should be skipped in custom renderers"; the choice between `g` and `svelte-css-wrapper` (`3-transform/client/visitors/shared/component.js`) does not look at the renderer. For the reference behavior: the white space rules, which also depend on the inferred namespace, were kept for custom renderers by the same pull request ([[ref:renderer.tree.text]]), and the custom renderer branch that the pull request added to the runtime half of the feature (`css_props`) reads the base `style` of the wrapper and removes the attribute when there is nothing to set, which only happens for a wrapper without `display: contents`, that is the `g` wrapper (its type annotation also names `SVGGElement`). No issue reports the behavior. The question is therefore left implementation-defined rather than treated as a reference defect.

## Events {#sec-custom-renderer-events}

Event attributes ([[ref:sec-event-attributes]]) of elements in custom renderer content are never delegated ([[ref:sec-event-delegation]]): each is attached directly with the renderer's `addEventListener`.

- [[req:renderer.event.listener]] For an event attribute named `on` followed by type, on an element without a spread attribute, the implementation MUST call `addEventListener(element, type, listener, options)` once, where type keeps its case and listener is a function. The listener calls the current handler of the attribute.
- [[req:renderer.event.capture]] When the name ends with `capture` (other than `ongotpointercapture` and `onlostpointercapture`), type MUST be the name without the `capture` suffix and options MUST have a `capture` property whose value is true; otherwise options MUST NOT have a truthy `capture` property.
- [[req:renderer.event.arguments]] When the renderer calls the listener, the handler MUST be called with the same this value and the same arguments, whatever they are (the renderer decides what an event is). The handler runs outside any reactive context, as event handlers do in the DOM.
- [[req:renderer.event.handler-update]] When the expression of an event attribute of an element without a spread attribute evaluates to a different handler, the implementation MUST NOT call `removeEventListener` or `addEventListener` again: the existing listener calls the new handler.
- [[req:renderer.event.spread]] A property of a spread attribute whose name is an event attribute name, and an event attribute of an element that has a spread attribute (which is merged with the spread properties, step 2 of [[ref:sec-applyspreadattributes]]), MUST add a listener in the same way, except that none is added while the handler is nullish. The event attributes of a `<svelte:element>` follow this requirement ([[ref:event.svelte-element]]), and not [[ref:renderer.event.listener]] and [[ref:renderer.event.handler-update]], also when it has no spread attribute. When the property becomes nullish or disappears, the listener MUST be removed with `removeEventListener(element, type, listener, options)`, with the arguments used to add it.
- [[req:renderer.event.no-remove-on-destroy]] When an element is removed because its content is destroyed, the implementation MUST NOT call `removeEventListener` for its listeners: an element and its listeners are discarded together.

Whether options has a `passive` property, and its value, is implementation-defined (Annex E); the reference implementation passes `passive: true` for `ontouchstart` and `ontouchmove` attributes that are not spread.

### The on function {#sec-custom-renderer-on}

- [[req:renderer.event.on]] When `on(element, type, handler, options)` of `svelte/events` ([[ref:sec-events-on]]) is called while a custom renderer is current (for example in an action or an attachment of an element of custom renderer content), it MUST add a listener with that renderer's `addEventListener(element, type, listener, options)`; when the listener is called, handler MUST be called with the same this value and the same arguments. The function returned by `on` MUST remove the listener with the `removeEventListener` of the renderer that added it, with the same arguments, whichever renderer is current when it is called, or none.

> NOTE: The reference implementation uses the renderer that is current when the function is called, or the DOM method of the node when there is none. This is a defect ([[ref:sec-annex-f-renderer-on-off]]); the test `22-custom-renderers/event-on-remove-renderer` is an expected failure.

When `on` is called with a node of a custom renderer while no custom renderer is current (for example in an event handler), the behavior is undefined: the reference implementation calls the DOM method `addEventListener` of the node.

## Other constructs {#sec-custom-renderer-constructs}

Unless this chapter says otherwise, every construct accepted in a custom renderer component has the semantics specified for it elsewhere in this document, with nodes created, inserted, moved and removed through the renderer.

- [[req:renderer.construct.blocks]] `{#if}`, `{#each}`, `{#key}` and `{#await}` blocks ([[ref:sec-blocks]]) MUST render and update their content through the renderer.
- [[req:renderer.construct.keyed-each]] When the items of a keyed each block are reordered, the nodes of the items that are kept MUST be moved with `insert`; they are not recreated.
- [[req:renderer.construct.svelte-element]] `<svelte:element>` MUST create its element with `createElement` and the value of its `this` expression, and recreate it when that value changes ([[ref:sec-svelte-element]]).
- [[req:renderer.construct.bind-component]] `bind:` directives on components ([[ref:sec-bind-component-props]]), including `bind:this`, MUST work as in DOM components.
- [[req:renderer.construct.use-attach]] Actions ([[ref:sec-use-directive]]) and attachments ([[ref:sec-attach-tag]]) MUST be called with the element created by the renderer.
- [[req:renderer.construct.boundary]] `<svelte:boundary>` ([[ref:sec-svelte-boundary]]) MUST render its content, its `pending` snippet while the content is pending ([[ref:sec-async-expressions]]), and its `failed` snippet when an error is handled, through the renderer.
- [[req:renderer.construct.legacy]] Legacy-mode custom renderer components (Annex B), including reactive statements, `export let` props and slots, MUST render through the renderer. A `slot` attribute of an element is passed to the renderer like any other attribute.
- [[req:renderer.construct.async]] `await` expressions ([[ref:sec-async-expressions]]) MUST work in custom renderer components when `experimental.async` is enabled.
- [[req:renderer.construct.effects]] Effects, `$effect.pre`, `onMount`, `onDestroy` and teardown functions MUST run in the same order as in a DOM component.
