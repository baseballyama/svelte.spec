---
id: sec-component-elements
title: Component elements
---

A **component element** is an element whose tag name is a component name ([[ref:sec-iscomponentname]], [[ref:sec-element-classification]]). It creates an instance of the component that its name evaluates to, at its position in the template.

```svelte
<script>
	import Button from './Button.svelte';
	import * as ui from './ui.js';
</script>

<Button label="ok" />
<ui.Card title="hello">content</ui.Card>
```

## Syntax {#sec-component-elements-syntax}

```grammar
ComponentElement ::= "<" &RegularElementComponentName $tag:ElementName StartTag
    ("/>" / ">" Fragment EndTag)
```

A component element starts with `<` followed by a tag name that is a component name, that is, a name matched in its entirety by `RegularElementComponentName` ([[ref:sec-elements-syntax]]): either a name that starts with an uppercase letter (General_Category `Lu`) and continues with identifier code points, `$`, U+200C, U+200D and `.`, or a dotted path of identifiers such as `ui.button`. The tag name is followed by the attributes and directives of `StartTag` ([[ref:sec-attributes-syntax]]). A self-closing component element (ending with `/>`) has no content. Otherwise the start tag ends with `>`, and the content is a `Fragment` followed by an end tag that names the component element exactly.

The abstract syntax of a component element consists of:

- its **component name**, the tag name;
- its **attributes**: the attributes, spread attributes, directives and attach tags of the start tag, in source order;
- its **content**: the nodes of the `Fragment`, or an empty list for a self-closing element.

- [[req:component.syntax]] An implementation MUST accept every component element matched by `ComponentElement`, subject to the early errors below, and MUST reject a start tag with a component name that is not followed by `/>` or by `>`, content and a matching end tag. The `/` of a self-closing tag MUST be immediately followed by `>` (otherwise the compile error is `expected_token`). A start tag cut off by the end of the source text, after the component name or after an attribute, is the compile error `unexpected_eof` ([[ref:markup.error.unexpected-eof]]); when an attribute before that point has an error of its own (as in `<Foo bind:` or `<Foo a="1" a="2"`), which of the codes is reported is implementation-defined ([[ref:sec-annex-e-15-components]]).
- [[req:component.syntax.end-tag]] The end tag of a component element MUST repeat the tag name exactly, including case and dots. An end tag that names another element while the component element is the innermost open element is the compile error `element_invalid_closing_tag`, except in the following cases: `expected_token` if no `>` follows the name of the end tag and optional white space (`</Bar a>`, `</ Foo>`, [[ref:markup.error.expected-token]]); otherwise `void_element_invalid_content` if the name is that of a void element ([[ref:markup.void.end-tag]]), and `element_invalid_closing_tag_autoclosed` if it is the name of an element that a start tag closed implicitly ([[ref:html.autoclose.end-tag-error-autoclosed]]).
- [[req:component.syntax.no-implicit-close]] A component element MUST NOT be closed implicitly: an end tag of an enclosing element, met while the component element is open, is the compile error `element_invalid_closing_tag`, with the exceptions of [[ref:component.syntax.end-tag]]. Conversely, the end tag of a component element closes every regular element left open in its content, as for any end tag ([[ref:sec-implicitly-closed-elements]]).
- [[req:component.syntax.unclosed]] When the source text ends while a component element is the innermost open element, the compile error is `block_unclosed`. This is about a source text that ends after complete nodes of the content, or after text. When it ends inside a node, a tag or an expression of the content or inside the end tag, the code is that of the incomplete construct, for example `unexpected_eof` for `<Foo><` and `<Foo><b` ([[ref:markup.error.unexpected-eof]]) and `expected_token` for `<Foo></Foo` ([[ref:markup.error.expected-token]]).

> NOTE: The end tag is matched by back-reference to the captured tag name ([[ref:sec-elements-syntax]]). The component name is not validated by IsValidElementName ([[ref:sec-isvalidelementname]]): `<Foo$>` is a component element, and so, syntactically, are `<Foo.>`, `<a.1/>` and `<A..b/>`, whose names have a `.`-separated part that is not an *IdentifierName* (see [[ref:sec-componentnameexpression]]).

## Static semantics: early errors {#sec-component-elements-early-errors}

- [[req:component.directive.invalid]] It is a compile error with code `component_invalid_directive` if a component element has a directive other than a `bind:`, `on:` or `let:` directive, that is, a `class:`, `style:`, `use:`, `transition:`, `in:`, `out:` or `animate:` directive. Attributes, spread attributes and attach tags are allowed.
- [[req:component.on.modifiers]] It is a compile error with code `event_handler_invalid_component_modifier` if an `on:` directive of a component element has a modifier other than `once`, or more than one modifier. (The meaning of `on:` on components is specified in Annex B.)
- [[req:component.attr.sequence-expression]] In runes mode, it is a compile error with code `attribute_invalid_sequence_expression` if the value of an attribute of a component element (also `svelte:self`, and `svelte:component` except for its `this` attribute, [[ref:sec-legacy-dynamic-components]]) is a single expression value, quoted or not, whose expression is a sequence expression that is not parenthesized (an expression in a value of several chunks is not checked), and a compile error with code `attribute_unquoted_sequence` if an unquoted attribute value consists of more than one chunk ([[ref:attr.unquoted-sequence]]). In legacy mode neither is an error for attribute values.
- [[req:component.attr.sequence-expression.attach]] In runes mode and in legacy mode, it is a compile error with code `attribute_invalid_sequence_expression` if the expression of an attach tag of a component element is a sequence expression that is not parenthesized. (On a regular element, an unparenthesized sequence expression in an attach tag is not an error in legacy mode.)

**Children white space** is U+0020, U+0009, U+000A and U+000D, after character references are decoded: the text that does not produce a `children` prop, unless white space is preserved ([[ref:component.props.children-absent]], [[ref:component.props.children-preserve-whitespace]]). A snippet block named `children` that is a direct child of a component element (or of `svelte:component` or `svelte:self`) conflicts with any other content of that element other than comments and text that consists only of children white space ([[ref:snippet.props.conflict]]), and a snippet block that is a direct child of a component element must not have the name of an attribute or a `bind:` directive of that element ([[ref:snippet.props.shadowing]]); both rules are owned by [[ref:sec-snippets-children-early-errors]]. Text such as `&nbsp;` is not children white space, so it conflicts with a `children` snippet block.

Attribute names are subject to the rules of [[ref:sec-attributes-early-errors]] and binding expressions to those of [[ref:sec-bind-directive-early-errors]]. In particular:

- [[req:component.attr.duplicate]] It is a compile error with code `attribute_duplicate` if a component element has two attributes with the same name (also when a spread attribute separates them, and also for two CSS custom properties `--name`), or an attribute and a `bind:` directive with the same name. The name `this` is exempt, as in [[ref:attr.duplicate]] and [[ref:bind.early.duplicate]]: attributes named `this` and `bind:this` directives may occur any number of times.

 The warning `attribute_quoted` for a quoted value made of a single expression applies to component elements ([[ref:attr.warning.quoted]]).

## Static semantics: the component reference {#sec-component-reference}

### ComponentNameExpression ( element ) {#sec-componentnameexpression}

The **component name expression** of a component element is the ECMAScript expression obtained from its component name: the name itself, as an *IdentifierReference*, if it contains no `.`; otherwise the member expression obtained by reading each `.`-separated part as an *IdentifierName* property access on the expression for the parts before it (`a.b.c` is `(a.b).c`). Its **root identifier** is the part before the first `.`, or the whole name.

When a `.`-separated part of the component name is not an *IdentifierName* (it is empty, as in `<Foo.>` and `<A..b/>`, or starts with a digit, as in `<a.1/>`), the component name expression is not defined. An implementation MAY reject such a component element at compile time; what happens otherwise is implementation-defined (Annex E). The reference implementation accepts it and generates JavaScript that is not syntactically valid, so the compiled module fails to load.

The root identifier is resolved in the scope of the component element ([[ref:sec-identifier-resolution]]): it may refer to an import, a declaration of the instance or module script, a template declaration (an each block item or index, a `{@const}` tag, a declaration tag, a snippet block or parameter, an await block value) or, if no binding is found, to a global variable.

- [[req:component.name.capitalized]] A component element whose name contains no `.` MUST refer to the binding of that name in scope, whatever its first uppercase letter (including non-ASCII letters), and the name MAY contain `$` and other identifier code points.
- [[req:component.name.dotted]] A component element whose name contains `.` MUST refer to the value of the corresponding member expression, at any depth, including when its root identifier starts with a lowercase letter.
- [[req:component.name.evaluation]] The component of a component element MUST be the result of evaluating its component name expression in the scope of the element when the element is instantiated (and again when it is dynamic, see below).
- [[req:component.name.unresolved]] If the root identifier resolves to no binding, the component name expression MUST be evaluated as a reference to a global variable (a property of the global object); if there is no such global variable, evaluating it throws a ReferenceError (ECMA-262 [GetValue](https://tc39.es/ecma262/#sec-getvalue)). This is not a compile error.

### IsDynamicComponentElement ( element ) {#sec-isdynamiccomponentelement}

A binding is **ordinary** if it is an import binding, the binding of a function or class declaration, the binding of the name of a snippet block, or a variable declared in the instance or module script or in a declaration tag ([[ref:decl.evaluate-once]]) whose declaration does not use a rune that creates reactive state or reads props (`$state`, `$state.raw`, `$derived`, `$derived.by`, `$props`, [[ref:sec-runes]]) and that is not a store subscription ([[ref:sec-store-subscriptions]]). Every other binding (state, derived and prop bindings, also those of declaration tags, each block items and indexes, `{@const}` declarations, snippet parameters, await block values) is **reactive**.

```algorithm
IsDynamicComponentElement(element)
1. If the component containing element is not in runes mode, return false.
2. Let root be the root identifier of the component name expression of element.
3. Let binding be the binding that root resolves to in the scope of element, or empty if there is none.
4. If binding is empty, return false.
5. If the component name of element contains `.`, return true.
6. If binding is reactive, return true.
7. Return false.
```

A component element for which IsDynamicComponentElement returns true is a **dynamic component element**; the component it renders may change during the lifetime of the parent instance ([[ref:sec-instantiatecomponentelement]]). Every other component element is **static**: its component name expression is evaluated once, when the element is instantiated.

- [[req:component.dynamic.static]] A static component element MUST NOT switch to another component when its binding is later reassigned. In particular, in runes mode a plain `let` variable without a rune that is reassigned does not switch the component (the compiler emits the warning `non_reactive_update` for such a variable, [[ref:sec-state-warnings]]).
- [[req:component.dynamic.legacy]] In legacy mode, every component element MUST be static, including when its binding is a top-level variable that is reassigned. (In legacy mode, a component that changes is written with `svelte:component`, Annex B.)

> NOTE: A dotted name whose root identifier is an import, such as the namespace import `ui` in `<ui.Card>`, is dynamic by this definition. Its value normally never changes, so this is not observable unless the object is mutated through a state proxy.
