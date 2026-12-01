---
id: sec-markup
title: 'Markup: fragments, text, elements, attributes, expression tags'
---

The markup of a component is a sequence of nodes: text, comments, expression tags, blocks, special tags and elements. This chapter defines the syntax of fragments, text, comments, expression tags, elements and attributes, the classification of elements, the restrictions that keep the markup compatible with the HTML parser, the treatment of white space, the determination of namespaces, and the runtime semantics of regular elements and their attributes.

Blocks are defined in [[ref:sec-control-flow]], special tags in [[ref:sec-template-tags]], directives in [[ref:sec-directives]], components in [[ref:sec-component-elements]] and special elements (`svelte:*`) in [[ref:sec-special-elements]]. The top-level `script` and `style` elements and `svelte:options` are defined in [[ref:sec-source-text]].

In this chapter, the **source text** is the component source after the preprocessing of [[ref:sec-source-text]]. A **regular element** is a node produced by `RegularElement`. "The HTML parser" means the parsing algorithm of the [HTML standard](https://html.spec.whatwg.org/multipage/parsing.html).
