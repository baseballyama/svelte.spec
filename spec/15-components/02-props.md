---
id: sec-component-props-object
title: Passing props
---

When a component element is instantiated, its attributes, spread attributes, `bind:` directives, attach tags, snippet blocks and content are turned into a single **props object**, which is passed to the child instance ([[ref:sec-instantiatecomponent]]) and read by the child through `$props()` ([[ref:sec-props-rune]]).

## The props object {#sec-component-props-layers}

The props object of a component element is defined by an ordered List of **layers**. Each layer is one of:

- a **static layer**: a Record mapping prop names (Strings, or Symbols for attach tags) to **prop definitions**, each of which is either a *value* or a *getter* (an abstract closure that computes the current value, [[ref:sec-createcomponentprops]]) optionally paired with a *setter*;
- a **spread layer**: a spread attribute, whose expression is evaluated to an object (or to null or undefined) each time the layer is consulted when it depends on reactive state, and once otherwise.

The props object is an exotic object whose observable internal methods are:

- **[[Get]](key)**: for each layer from the last to the first, if the layer has *key* (for a spread layer: its current value is an object and *key* is in it, as by the `in` operator), return the value of *key* in that layer (calling the getter of a getter definition). If no layer has *key*, return undefined.
- **[[HasProperty]](key)**: true if some layer has *key*.
- **[[OwnPropertyKeys]]()**: the keys of all layers, each listed once, in the order of its first occurrence when the layers are visited from the first to the last (for a spread layer: its own enumerable string-keyed properties, in the order of EnumerableOwnProperties). The position in that List of keys that are array indices ([ECMA-262](https://tc39.es/ecma262/#array-index)) or Symbols is implementation-defined (Annex E).
- **[[Set]](key, value)**: for each layer from the last to the first, if the layer defines *key* with a setter, call the setter with *value* and return true. Otherwise return false.

> NOTE: A spread layer contributes its properties as they are when the layer is consulted. Null and undefined spread values contribute nothing.

What a spread layer contributes beyond the own enumerable string-keyed properties of a non-callable object is implementation-defined (Annex E): inherited enumerable properties and own Symbol-keyed properties of an object, and any property of a value that is callable or that is a primitive other than null and undefined. In the reference implementation the client includes inherited enumerable properties and own Symbol-keyed properties of an object, while server rendering copies only `Object.keys` of the value; on the client a callable value is called and its result used for [[Get]], while [[OwnPropertyKeys]] lists the keys of the function itself, and server rendering copies the function's own keys.

Implementation-reserved properties whose keys start with `$$` may be added to the props object ([[ref:sec-props-conventions]]).

### CreateComponentProps ( element ) {#sec-createcomponentprops}

```algorithm
CreateComponentProps(element)
1. Let layers be a new empty List. Let bindings be a new empty List.
2. For each attribute a of element's attributes, in source order, do
   a. If a is an attribute whose name starts with `--`, then
      i. It is a CSS custom property ([[ref:sec-component-custom-properties]]); it does not contribute a prop.
   b. Else, if a is an attribute, add to the last layer of layers (appending a new static layer if layers is empty or its last element is a spread layer) the definition of name of a given by AttributePropDefinition(a).
   c. Else, if a is a spread attribute, append a new spread layer for the expression of a to layers.
   d. Else, if a is a `bind:` directive other than `bind:this`, append a to bindings.
   e. Else, if a is an attach tag, add to the last static layer (as in step 2.b) a definition whose key is a new attachment key and whose value is the attachment ([[ref:sec-attach-component]]).
   f. Else, a is `bind:this`, an `on:` directive or a `let:` directive; it does not contribute a prop here ([[ref:sec-bind-this]], Annex B).
3. For each directive d of bindings, add to the last static layer (as in step 2.b) the definition of name of d with the getter and setter of BindingAccessors(d) ([[ref:sec-bindingaccessors]], [[ref:sec-bind-component-props]]).
4. For each snippet block s that is a direct child of element, in source order, add to the last static layer the definition of the name of s whose value is the snippet ([[ref:sec-snippet-block]]).
5. Let content be the nodes of the content of element that belong to its default slot ([[ref:sec-slot-attribute]]): neither the snippet blocks that are direct children of element, nor the direct children whose `slot` attribute names another slot. If content contains a node other than a comment and a text node consisting only of children white space (U+0020, U+0009, U+000A and U+000D after character references are decoded, [[ref:sec-component-elements-early-errors]]; where white space processing is preserved for the content, by the `preserveWhitespace` option or because element is inside a `pre` element of the same component, [[ref:sec-whitespace]], no text node is excluded; with the `preserveComments` option, no comment is excluded), and element has no attribute named `children`, add to the last static layer the definition of `children` whose value is a snippet with no parameters whose body is content ([[ref:sec-component-children]]).
6. Return the props object whose layers are layers.
```

Because bindings, snippet props and the `children` snippet are added after every attribute and spread attribute (steps 3 to 5), they take precedence over spread properties of the same name ([[ref:bind.component.precedence]]). Step 5 looks only for an attribute named `children`: a `children` property of a spread attribute does not prevent the content from being passed as `children`, and is overridden by it.

### AttributePropDefinition ( a ) {#sec-attributepropdefinition}

The value of an attribute *a* is computed as follows ([[ref:sec-attribute-values]]):

- an attribute without a value has the value true;
- an attribute whose value is a single expression (`a={expr}`, `{a}`, or, in quotes, `a="{expr}"`) has the value of the expression, unconverted;
- an attribute whose value consists only of text has the decoded text as a String (character references are decoded as in attribute values, [[ref:sec-character-references]]);
- an attribute whose value consists of several chunks has the String concatenation of its chunks, where a text chunk contributes its decoded text and an expression chunk whose value *v* is null or undefined contributes the empty String, and otherwise ToString(*v*).

If the value does not depend on reactive state, the definition MAY be a value computed when the props object is created; otherwise it is a getter that computes the value from the current state each time it is called.

- [[req:component.props.attribute-value]] The value of a prop given by an attribute MUST be: true for an attribute without a value; the String of the decoded text for a text value; the value of the expression for an expression value; and the concatenation described above for a value of several chunks (with null and undefined contributing the empty String).
- [[req:component.props.quoted-single-expression]] A quoted attribute value consisting of exactly one expression (`a="{x}"`) MUST pass the value of the expression unconverted, exactly like `a={x}`.
- [[req:component.props.names]] The name of an attribute MUST be used as the prop name verbatim: case is preserved, and names such as `class`, `style`, `data-*`, `aria-*` or `on*` have no special meaning on a component element (an `on*` attribute is a callback prop, [[ref:event.component.prop]]). The name may contain any code points allowed in attribute names.

> NOTE: In the reference, an attribute named `__proto__` sets the prototype of the props object instead of a prop. This is a defect ([[ref:sec-annex-f-proto-name]]); the test `15-components/props-name-proto` is an expected failure.

- [[req:component.props.order]] Attributes and spread attributes MUST be applied in source order: when several of them provide the same prop name, the value of the last one wins; `Object.keys` of the props object lists each name once, in the order of its first occurrence, except that the position of names that are array indices, such as `0` or `12`, is implementation-defined (Annex E). (Two attributes with the same name are an error, [[ref:component.attr.duplicate]], so several definitions of a name come from spread attributes, or from a spread attribute and an attribute.)
- [[req:component.props.spread]] A spread attribute whose value is an object that is not callable MUST contribute its own enumerable string-keyed properties; a value that is null or undefined contributes nothing. When the expression depends on reactive state, properties added to, removed from or replaced in that state MUST be reflected in the props of the child; a spread of an object that is not reactive is not tracked. Whenever the spread expression itself is evaluated (Annex E), the properties of its value MUST NOT be read when the props object is created: the value the child obtains by its first read of a prop is the value of the property at that read (for an accessor property, what the accessor returns when that read calls it).
- [[req:component.props.live]] When the value of an attribute or spread attribute depends on reactive state, the child MUST observe the current value each time it reads the prop: a change of the state updates what depends on the prop in the child, without creating a new instance of the child.
- [[req:component.props.custom-properties]] An attribute whose name starts with `--` MUST NOT be passed as a prop: it sets a CSS custom property for the component ([[ref:sec-component-custom-properties]]).

Bindings of component props are specified by [[ref:sec-bind-component-props]], attachments on components by [[ref:sec-attach-component]].

## Snippets and children {#sec-component-children}

The content of a component element is passed to the child as snippets ([[ref:sec-snippet-block]]):

- [[req:component.props.snippets]] A snippet block that is a direct child of a component element MUST be passed as a prop whose name is the name of the snippet and whose value is the snippet. A snippet block named `children` provides the `children` prop, except as [[ref:snippet.props.children-override]] states. A snippet block nested deeper (for example inside a regular element of the content) is part of the content, not a prop.
- [[req:component.props.children]] When the content of a component element, without its direct snippet blocks and the direct children whose `slot` attribute names another slot than `default` ([[ref:sec-slot-attribute]]), contains other nodes than those of [[ref:component.props.children-absent]], that content MUST be passed as a prop named `children` whose value is a snippet without parameters that renders that content. It may be rendered any number of times by the child (with `{@render children()}`, [[ref:sec-render-tag]]); each rendering renders the content in the scope of the component element, so expressions in it read the state of the parent and stay live.
- [[req:component.props.children-absent]] When the content consists only of children white space (U+0020, U+0009, U+000A and U+000D, after character references are decoded; U+00A0 is content), comments (unless the `preserveComments` compile option is true, which makes them content), direct snippet blocks and direct children whose `slot` attribute names another slot than `default` (in particular, for a self-closing element), there MUST be no `children` prop unless one is given by an attribute, a spread attribute or a snippet block named `children`, or [[ref:component.props.children-preserve-whitespace]] applies.
- [[req:component.props.children-preserve-whitespace]] When white space processing is preserved for the content of a component element ([[ref:sec-whitespace]]), that is, when the component is compiled with the `preserveWhitespace` option or the component element is inside a `pre` element of the same component, at any depth, content that contains a text node MUST be passed as the `children` prop even if the text is only white space; when the content also has a snippet block named `children`, the content is passed instead of the snippet ([[ref:snippet.props.children-override]]).
- [[req:component.props.children-attribute]] When a component element has an attribute named `children`, the `children` prop MUST be the value of that attribute, and the content of the element MUST NOT be passed as the `children` prop.

> NOTE: In the case of [[ref:component.props.children-attribute]], the reference implementation passes the content to legacy `slot` elements of the child (Annex B).
