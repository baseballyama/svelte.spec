---
id: sec-namespaces
title: Namespaces
---

Each regular element is created in one of three namespaces: the HTML namespace (`http://www.w3.org/1999/xhtml`), the SVG namespace (`http://www.w3.org/2000/svg`) or the MathML namespace (`http://www.w3.org/1998/Math/MathML`).

The **SVG element names** are `altGlyph`, `altGlyphDef`, `altGlyphItem`, `animate`, `animateColor`, `animateMotion`, `animateTransform`, `circle`, `clipPath`, `color-profile`, `cursor`, `defs`, `desc`, `discard`, `ellipse`, `feBlend`, `feColorMatrix`, `feComponentTransfer`, `feComposite`, `feConvolveMatrix`, `feDiffuseLighting`, `feDisplacementMap`, `feDistantLight`, `feDropShadow`, `feFlood`, `feFuncA`, `feFuncB`, `feFuncG`, `feFuncR`, `feGaussianBlur`, `feImage`, `feMerge`, `feMergeNode`, `feMorphology`, `feOffset`, `fePointLight`, `feSpecularLighting`, `feSpotLight`, `feTile`, `feTurbulence`, `filter`, `font`, `font-face`, `font-face-format`, `font-face-name`, `font-face-src`, `font-face-uri`, `foreignObject`, `g`, `glyph`, `glyphRef`, `hatch`, `hatchpath`, `hkern`, `image`, `line`, `linearGradient`, `marker`, `mask`, `mesh`, `meshgradient`, `meshpatch`, `meshrow`, `metadata`, `missing-glyph`, `mpath`, `path`, `pattern`, `polygon`, `polyline`, `radialGradient`, `rect`, `set`, `solidcolor`, `stop`, `svg`, `switch`, `symbol`, `text`, `textPath`, `tref`, `tspan`, `unknown`, `use`, `view` and `vkern`.

The **MathML element names** are `annotation`, `annotation-xml`, `maction`, `math`, `merror`, `mfrac`, `mi`, `mmultiscripts`, `mn`, `mo`, `mover`, `mpadded`, `mphantom`, `mprescripts`, `mroot`, `mrow`, `ms`, `mspace`, `msqrt`, `mstyle`, `msub`, `msubsup`, `msup`, `mtable`, `mtd`, `mtext`, `mtr`, `munder`, `munderover` and `semantics`.

## Static semantics: element classification {#sec-namespace-classification}

### IsSvgElement ( element ) {#sec-issvgelement}

```algorithm
IsSvgElementByAncestry(element)
1. If the tag name of element is an SVG element name, return true.
2. If the tag name is `a` or `title`, and element has an enclosing regular element in its component (walking towards the root through blocks, snippet blocks, components and special elements), return IsSvgElementByAncestry(the nearest such element).
3. Return false.

IsSvgElement(element)
1. If IsSvgElementByAncestry(element) is true, return true.
2. If the tag name is `a` and element has no nearest enclosing regular element in the sense of [[ref:sec-content-restrictions]] (that walk stops at components, `svelte:element`, `svelte:fragment` and snippet blocks), then for each node c of element's content that is a regular element: if IsSvgElement(c) is true and c's tag name is not `svg`, return true.
3. Return false.
```

The two tests are independent: an `a` element inside a snippet block, a component's children, `svelte:element` or `svelte:fragment` is classified by its children even when an HTML element encloses that construct.

IsMathMLElement(element) is true if and only if the tag name of element is a MathML element name.

- [[req:ns.svg-names]] An element whose tag name is an SVG element name MUST be classified as an SVG element; the comparison is case-sensitive.
- [[req:ns.svg-a-title]] An `a` or `title` element MUST be classified as an SVG element if its nearest enclosing regular element in its component (found through blocks, snippet blocks, components and special elements) is classified as an SVG element by IsSvgElementByAncestry.
- [[req:ns.svg-a-children]] An `a` element that has no nearest enclosing regular element in the sense of [[ref:sec-content-restrictions]] (for example at the top level, or directly inside a snippet block or the children of a component, whatever encloses that construct) MUST be classified as an SVG element if one of its child regular elements, other than `svg`, is an SVG element.
- [[req:ns.mathml-names]] An element whose tag name is a MathML element name MUST be classified as a MathML element.

## Static semantics: namespace of a fragment {#sec-fragment-namespace}

### ChildNamespace ( element ) {#sec-childnamespace}

```algorithm
ChildNamespace(element)
1. If the tag name of element is `foreignObject`, return HTML.
2. If IsSvgElement(element) is true, return SVG.
3. If IsMathMLElement(element) is true, return MathML.
4. Return HTML.
```

### InferFragmentNamespace ( inherited, parent, nodes ) {#sec-inferfragmentnamespace}

inherited is the namespace of the enclosing fragment; for the component root it is the namespace given by the compile option `namespace` or `<svelte:options namespace>` ([[ref:sec-compile-options]]), HTML by default.

```algorithm
InferFragmentNamespace(inherited, parent, nodes)
1. If parent is a regular element (or `svelte:element`), return ChildNamespace(parent).
2. If parent is the component root, a component, `svelte:component`, `svelte:fragment`, a snippet block or a slot element, then
   a. Let ns be keep.
   b. For each node n of nodes, walk n and its descendants in document order, descending into `if`, `each`, `await` and `key` blocks but not into elements. In this walk a `svelte:element` counts as an SVG element if its static namespace ([[ref:sec-svelteelementnamespace]]) is SVG, as a MathML element if it is MathML, and as neither otherwise:
      i. If the walk reaches a regular element or `svelte:element` that is neither an SVG nor a MathML element, set ns to HTML and stop the walk.
      ii. If it reaches an SVG (MathML) element or `svelte:element` and ns is keep, set ns to SVG (MathML).
      iii. If it reaches a text node whose decoded value contains a code point that is neither ECMAScript WhiteSpace nor LineTerminator (that is, `String.prototype.trim` does not give the empty String), set ns to maybe-HTML.
      iv. If ns is HTML, stop.
   c. If ns is SVG, MathML or HTML, return ns.
3. Let result be none.
4. For each node n of nodes that is a regular element, do
   a. If n is a MathML element, set result to MathML if result is none or MathML, and to HTML otherwise.
   b. Else if n is an SVG element, set result to SVG if result is none or SVG, and to HTML otherwise.
   c. Else return HTML.
5. If result is none, return inherited; otherwise return result.
```

The **namespace of a fragment** is InferFragmentNamespace(the namespace of the enclosing fragment, the fragment's parent node, the fragment's nodes).

### ElementNamespace ( element, fragmentNamespace ) {#sec-elementnamespace}

```algorithm
ElementNamespace(element, fragmentNamespace)
1. If fragmentNamespace is HTML, or element has no enclosing regular element in its component, then
   a. If the tag name of element is `svg`, return SVG.
   b. If the tag name of element is `math`, return MathML.
2. If the tag name of element is `svg` and its nearest enclosing regular element in its component is an `annotation-xml` element, return SVG.
3. Return fragmentNamespace.
```

Inside the content of an SVG or MathML element, an `svg` or `math` element takes the namespace of its fragment, as the HTML parser does for foreign content (a `math` element inside an `svg` element is an SVG element). The exception is an `svg` element directly inside an `annotation-xml` element, which the HTML parser creates in the SVG namespace ([HTML, tree construction dispatcher](https://html.spec.whatwg.org/multipage/parsing.html#tree-construction-dispatcher)).

- [[req:ns.element]] A regular element MUST be created in the namespace ElementNamespace(element, the namespace of the fragment that contains it), except where this clause leaves its namespace implementation-defined: for elements outside foreign content, the elements after them and the descendants of both ([[ref:sec-namespace-foreign-breakout]]), for the children of an element whose classification is not the namespace in which it is created (below), and for the other cases that Annex E lists.
- [[req:ns.children-svg]] The children of an SVG element other than `foreignObject` MUST be in the SVG namespace, except elements outside foreign content and the elements after them ([[ref:sec-namespace-foreign-breakout]]).
- [[req:ns.foreign-object]] The children of a `foreignObject` element MUST be in the HTML namespace, except `svg` and `math` elements ([[ref:ns.svg-root-element]]).
- [[req:ns.children-mathml]] The children of a MathML element MUST be in the MathML namespace, except an `svg` element in an `annotation-xml` element ([[ref:ns.nested-foreign]]), and elements outside foreign content and the elements after them ([[ref:sec-namespace-foreign-breakout]]).
- [[req:ns.children-html]] The children of an element that is neither an SVG nor a MathML element MUST be in the HTML namespace, except `svg` and `math` elements ([[ref:ns.svg-root-element]]). For example, a `rect` written directly inside a `div` is an HTML element.

When the classification of an element by its name ([[ref:sec-namespace-classification]]) is not the namespace in which the element is created, as for an unknown element inside `svg` (`<svg><foo><g></g></foo></svg>`) or a `rect` inside a `div` (`<div><rect><g></g></rect></div>`), [[ref:ns.children-svg]], [[ref:ns.children-mathml]] and [[ref:ns.children-html]] do not apply to its children. Their namespace is implementation-defined (Annex E).

- [[req:ns.root-inferred]] A component root fragment (or block branch, component children or snippet body) whose regular elements are all SVG elements MUST be in the SVG namespace, even without a namespace option; a fragment that contains any element that is neither SVG nor MathML is in the HTML namespace. For a component root fragment, component children or snippet body, a `svelte:element` counts by its static namespace: with the compile option `namespace: 'svg'`, a `svelte:element` without an `xmlns` attribute next to SVG elements keeps the fragment in the SVG namespace.
- [[req:ns.option]] The compile option `namespace` (or `<svelte:options namespace>`) MUST be used as the namespace of the root fragment when InferFragmentNamespace finds no element to decide it.
- [[req:ns.svg-root-element]] An `svg` element MUST be in the SVG namespace and a `math` element in the MathML namespace when the namespace of its fragment is HTML or it has no enclosing regular element in its component, whatever namespace InferFragmentNamespace gives its fragment.
- [[req:ns.nested-foreign]] An `svg` or `math` element inside the content of an SVG or MathML element (other than `foreignObject`) MUST be created in the namespace of its fragment: `math` inside `svg` is an SVG element, and `svg` inside `math` is a MathML element. An `svg` element whose nearest enclosing regular element in its component is an `annotation-xml` element MUST be created in the SVG namespace, and its content is SVG content. This requirement does not apply to elements outside foreign content ([[ref:sec-namespace-foreign-breakout]]).

> NOTE: The inference is a heuristic. In particular, with `namespace: 'svg'`, a root fragment that contains an element that is not an SVG element name (for example a top-level `a`) is nevertheless in the HTML namespace, and the branch of a block inside an `svg` element that contains an unknown element name is in the HTML namespace.

> NOTE: The reference creates the elements of a fragment by parsing an HTML template in the context of the fragment's namespace. When InferFragmentNamespace gives a root fragment (or block branch, component children or snippet body) the MathML namespace and it also contains an `svg` element, this creates the `svg` element in the MathML namespace, and when it gives the SVG namespace and the fragment also contains a `math` element (for example `<svg></svg><math><mi>x</mi></math>`), this creates the `math` element and its content in the SVG namespace, contrary to [[ref:ns.svg-root-element]]. Server rendering followed by the HTML parser gives them their own namespace, and so does the reference client with the compile option `fragments: 'tree'`, which maps `svg` and `math` to their own namespaces whatever the fragment's namespace is (sveltejs/svelte#15538, commit d1141a19b). The comments in the reference say that a namespace other than HTML is chosen only for consistent elements ("we only find svg nodes"); MathML support (sveltejs/svelte#11387, commit 8be6fdde5) made a `math` element no longer count as an inconsistency. This is a defect of the reference. The namespace of an `svg` or `math` element at the top level of a block branch, component children or snippet body whose enclosing element (or, across components, whose enclosing element in another component) is an SVG or MathML element is implementation-defined (Annex E). Elements outside foreign content are restructured or given the HTML namespace by the HTML parser; see [[ref:sec-namespace-foreign-breakout]].

> NOTE: During hydration, the reference adopts the elements that the host HTML parser created from the server output. An element that [[ref:ns.root-inferred]] or [[ref:ns.svg-a-children]] places in the SVG namespace without an enclosing `svg` element is therefore an HTML element after hydration. Which namespace such an element has after hydration is implementation-defined (Annex E).

## Elements outside foreign content {#sec-namespace-foreign-breakout}

The HTML parser does not keep every element that is written inside SVG or MathML content in that content ([HTML, the rules for parsing tokens in foreign content](https://html.spec.whatwg.org/multipage/parsing.html#parsing-main-inforeign)). A regular element E is **outside foreign content** if its nearest enclosing regular element P in its component (found through blocks, snippet blocks, components and special elements) is an SVG or MathML element other than `foreignObject`, and one of the following holds:

1. P is an HTML integration point: an SVG `desc` or `title` element, or a MathML `annotation-xml` element whose `encoding` attribute is, ASCII case-insensitively, `text/html` or `application/xhtml+xml`;
2. P is a MathML text integration point (`mi`, `mo`, `mn`, `ms` or `mtext`) and the tag name of E is neither `mglyph` nor `malignmark`;
3. neither 1 nor 2 holds, and the tag name of E is one of `b`, `big`, `blockquote`, `body`, `br`, `center`, `code`, `dd`, `div`, `dl`, `dt`, `em`, `embed`, `h1`, `h2`, `h3`, `h4`, `h5`, `h6`, `head`, `hr`, `i`, `img`, `li`, `listing`, `menu`, `meta`, `nobr`, `ol`, `p`, `pre`, `ruby`, `s`, `small`, `span`, `strong`, `strike`, `sub`, `sup`, `table`, `tt`, `u`, `ul` and `var`, or it is `font` with a `color`, `face` or `size` attribute.

In cases 1 and 2 the parser gives E the HTML namespace (unless its tag name is `svg` or `math`); in case 3 it closes the open SVG and MathML elements first, up to the nearest HTML element or integration point, so that E and every node after it in the content of the elements closed in this way end up outside them, and the elements among these nodes other than `svg` and `math` are HTML elements (for example the `rect` in `<svg><g><b>x</b></g><rect></rect></svg>`). These nodes are the nodes that **follow** E. The namespace of an element outside foreign content, of the elements that follow it in case 3, and of the descendants of both, and where these elements and the nodes that follow them are placed in the DOM, on the client, in the DOM parsed from server output and after hydration, are implementation-defined (Annex E).

- [[req:ns.foreign-breakout]] [[ref:ns.element]], [[ref:ns.children-svg]], [[ref:ns.children-mathml]] and [[ref:ns.nested-foreign]] MUST NOT be applied to an element outside foreign content, to an element that follows it in case 3, or to a descendant of these.
- [[req:ns.foreign-breakout.render]] The implementation MUST still render the elements outside foreign content, their content and the nodes after them, in order, and MUST update them when the state they depend on changes.

> NOTE: The reference creates the DOM of a fragment by parsing an HTML template, so with the default compile option `fragments: 'html'` it gives the elements of cases 1 and 2 the HTML namespace and moves those of case 3 after the outermost `svg` or `math` element; with `fragments: 'tree'` it creates every one of them in the namespace of its parent. For case 3 with dynamic content, the generated code then walks the template as written: mounting and hydrating `<svg><g><b>{n}</b></g></svg>` throws a `TypeError`. The test `02-markup/ns-foreign-breakout` is an expected failure in client and hydrate modes for this reason ([[ref:sec-annex-f-ns-foreign-breakout]]). Dynamic content of an `annotation-xml` element with an `encoding` attribute that makes it an HTML integration point throws on the client too, because the attribute is not part of the template.

## Runtime semantics: server {#sec-namespaces-server}

- [[req:ns.server-case]] Server rendering MUST preserve the case of the tag names of elements in the SVG and MathML namespaces, and ASCII-lowercase them in the HTML namespace. The case of attribute names depends on the classification of the element ([[ref:sec-namespace-classification]]), not on its namespace: it MUST be preserved for an SVG or a MathML element, and the names are lowercased for any other element ([[ref:attr.server.serialize]]), also for an element with an unknown name inside `svg` or `math`.
