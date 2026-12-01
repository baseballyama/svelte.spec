---
id: sec-element-directives
title: Actions, attachments, class and style directives
---

This chapter specifies four constructs that appear in the start tag of an element and that give the element behavior or presentation beyond its attributes:

- the `use:` directive ([[ref:sec-use-directive]]), which calls an **action** function with the element when the element is mounted;
- the attach tag `{@attach ...}` ([[ref:sec-attach-tag]]), which calls an **attachment** function with the element in an effect, and which can be passed to components and spread onto elements through **attachment keys**;
- the `class:` directive ([[ref:sec-class-directive]]), which adds or removes one class name according to the truthiness of a value;
- the `style:` directive ([[ref:sec-style-directive]]), which sets or removes one CSS property in the inline style of the element.

[[ref:sec-element-directive-ordering]] specifies when actions and attachments run relative to each other, to the content of the element, and to effects, and in which order they are cleaned up.

The other directives are specified elsewhere: `bind:` in [[ref:sec-bindings]], `transition:`, `in:`, `out:` and `animate:` in [[ref:sec-transitions]], and the legacy `on:` and `let:` directives in [[ref:sec-annex-b-legacy]]. The `class` and `style` attributes, with which `class:` and `style:` directives combine, are specified in [[ref:sec-class-and-style-attributes]].

## Common terminology {#sec-element-directives-terminology}

Each of the `use:`, `class:` and `style:` directives is one item of a start tag ([[ref:sec-attributes]]). Its text before the value is an attribute name in the sense of [[ref:attr.syntax.name]]; the part of that name before the first `:` is the directive **prefix** (`use`, `class` or `style`, compared case-sensitively, [[ref:attr.syntax.directive-precedence]]). The text after the first `:` is split at each `|`: the first part is the directive **name** and the remaining parts, in source order, are its **modifiers**. The name may itself contain `:` and `.`.

A directive **value** is an attribute value ([[ref:sec-attribute-values]]). A value is a **single expression value** if it is an expression value (`{expr}`) or a quoted value consisting of exactly one expression chunk (`"{expr}"` or `'{expr}'`); its **expression** is then that expression. Unlike the expression of an attribute ([[ref:attr.sequence-expression]]), the expression of a directive value on an element is allowed to be an unparenthesized sequence expression ([[ref:use.sequence]], [[ref:class.sequence]], [[ref:style.sequence]]).

The **host** of a directive or attach tag is the element it is written on: a regular element ([[ref:sec-elements]]), a `<svelte:element>` (the element it currently renders), or, where allowed, `<svelte:window>`, `<svelte:document>` or `<svelte:body>` (the `Window` object, the `Document` object, or the `body` element of the document) ([[ref:sec-special-elements]]).
