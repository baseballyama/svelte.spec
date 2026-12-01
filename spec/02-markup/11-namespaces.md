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
   b. For each node n of nodes, walk n and its descendants in document order, descending into `if`, `each`, `await` and `key` blocks but not into elements:
      i. If the walk reaches a regular element or `svelte:element` that is neither an SVG nor a MathML element, set ns to HTML and stop the walk.
      ii. If it reaches an SVG (MathML) element and ns is keep, set ns to SVG (MathML).
      iii. If it reaches a text node whose value contains a non-white-space code point, set ns to maybe-HTML.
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
2. Return fragmentNamespace.
```

Inside the content of an SVG or MathML element, an `svg` or `math` element takes the namespace of its fragment, as the HTML parser does for foreign content (a `math` element inside an `svg` element is an SVG element).

- [[req:ns.element]] A regular element MUST be created in the namespace ElementNamespace(element, the namespace of the fragment that contains it).
- [[req:ns.children-svg]] The children of an SVG element other than `foreignObject` MUST be in the SVG namespace.
- [[req:ns.foreign-object]] The children of a `foreignObject` element MUST be in the HTML namespace.
- [[req:ns.children-mathml]] The children of a MathML element MUST be in the MathML namespace.
- [[req:ns.children-html]] The children of an element that is neither an SVG nor a MathML element MUST be in the HTML namespace (for example a `rect` written directly inside a `div` is an HTML element).
- [[req:ns.root-inferred]] A component root fragment (or block branch, component children or snippet body) whose regular elements are all SVG elements MUST be in the SVG namespace, even without a namespace option; a fragment that contains any element that is neither SVG nor MathML is in the HTML namespace.
- [[req:ns.option]] The compile option `namespace` (or `<svelte:options namespace>`) MUST be used as the namespace of the root fragment when InferFragmentNamespace finds no element to decide it.
- [[req:ns.svg-root-element]] An `svg` element MUST be in the SVG namespace and a `math` element in the MathML namespace when the namespace of its fragment is HTML or it has no enclosing regular element in its component, whatever namespace InferFragmentNamespace gives its fragment.
- [[req:ns.nested-foreign]] An `svg` or `math` element inside the content of an SVG or MathML element (other than `foreignObject`) MUST be created in the namespace of its fragment: `math` inside `svg` is an SVG element, and `svg` inside `math` is a MathML element.

> NOTE: The inference is a heuristic. In particular, with `namespace: 'svg'`, a root fragment that contains an element that is not an SVG element name (for example a top-level `a`) is nevertheless in the HTML namespace, and the branch of a block inside an `svg` element that contains an unknown element name is in the HTML namespace.

> NOTE: The reference creates the elements of a fragment by parsing an HTML template in the context of the fragment's namespace. When InferFragmentNamespace gives a root fragment (or block branch, component children or snippet body) the MathML namespace and it also contains an `svg` element, this creates the `svg` element in the MathML namespace, and when it gives the SVG namespace and the fragment also contains a `math` element (for example `<svg></svg><math><mi>x</mi></math>`), this creates the `math` element and its content in the SVG namespace, contrary to [[ref:ns.svg-root-element]]. Server rendering followed by the HTML parser gives them their own namespace, and so does the reference client with the compile option `fragments: 'tree'`, which maps `svg` and `math` to their own namespaces whatever the fragment's namespace is (sveltejs/svelte#15538, commit d1141a19b). The comments in the reference say that a namespace other than HTML is chosen only for consistent elements ("we only find svg nodes"); MathML support (sveltejs/svelte#11387, commit 8be6fdde5) made a `math` element no longer count as an inconsistency. This is a defect of the reference. The namespace of an `svg` or `math` element at the top level of a block branch, component children or snippet body whose enclosing element (or, across components, whose enclosing element in another component) is an SVG or MathML element is implementation-defined (Annex E). HTML elements written directly inside SVG elements other than `foreignObject` are restructured by the HTML parser; their rendering is implementation-defined (Annex E).

> NOTE: During hydration, the reference adopts the elements that the host HTML parser created from the server output. An element that [[ref:ns.root-inferred]] or [[ref:ns.svg-a-children]] places in the SVG namespace without an enclosing `svg` element is therefore an HTML element after hydration. Which namespace such an element has after hydration is implementation-defined (Annex E).

## Runtime semantics: server {#sec-namespaces-server}

- [[req:ns.server-case]] Server rendering MUST preserve the case of tag names and attribute names of elements in the SVG and MathML namespaces, and ASCII-lowercase them in the HTML namespace.
