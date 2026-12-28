---
id: sec-html-structure
title: HTML structure rules
---

Components are rendered on the server to HTML that the browser parses with the HTML parser, and on the client from HTML templates. The markup must therefore have the same structure under the HTML parser as in the component tree. This clause defines which end tags may be omitted, and which nestings are rejected or warned about because the HTML parser would restructure them.

## Implicitly closed elements {#sec-implicitly-closed-elements}

### Supplemental syntax: elements closed by a start tag {#sec-closed-by-start-tag}

The following table lists, for each **closable** element name, the start tag names that close it. It is based on the [optional end tag rules](https://html.spec.whatwg.org/multipage/syntax.html#optional-tags) of the HTML standard, but it does not contain all of them: for `p` it lacks `details`, `dialog`, `figcaption`, `figure` and `search`.

| element | closed by a start tag named |
|---|---|
| `li` | `li` |
| `dt`, `dd` | `dt`, `dd` |
| `p` | `address`, `article`, `aside`, `blockquote`, `div`, `dl`, `fieldset`, `footer`, `form`, `h1`, `h2`, `h3`, `h4`, `h5`, `h6`, `header`, `hgroup`, `hr`, `main`, `menu`, `nav`, `ol`, `p`, `pre`, `section`, `table`, `ul` |
| `rt`, `rp` | `rt`, `rp` |
| `optgroup` | `optgroup` |
| `option` | `option`, `optgroup` |
| `thead`, `tbody` | `tbody`, `tfoot` |
| `tfoot` | `tbody` |
| `tr` | `tr`, `tbody` |
| `td`, `th` | `td`, `th`, `tr` |

### ClosesByStartTag ( parentName, childName ) {#sec-closesbystarttag}

ClosesByStartTag(parentName, childName) is true if and only if parentName is a closable element name and childName is listed for it in the table. Names are compared case-sensitively.

- [[req:html.autoclose.start-tag]] When a start tag with name *c* occurs directly in the content of the innermost open element, a regular element with name *p*, and ClosesByStartTag(*p*, *c*) is true, the element *p* MUST end immediately before that start tag, and the new element MUST become the next sibling of *p* (this is what the grammar expresses with the `RegularElementClosedBy...` lookaheads).
- [[req:html.autoclose.direct-only]] Only the innermost open element is closed this way: a closing start tag inside a nested element, block or component of *p* does not close *p*, and a start tag that closes *p* does not also close the parent of *p*: in `<tr><td>a<tr>` the second `tr` element is a child of the first.
- [[req:html.autoclose.warning-start]] The compiler MUST emit the warning `element_implicitly_closed` when an element is closed by a start tag.

> NOTE: The reference implementation throws an internal `TypeError` when an element whose name is the name of a property of `Object.prototype`, such as `constructor`, directly contains another element: it finds the inherited property in its table. This is a defect ([[ref:sec-annex-f-autoclose-prototype]]); the test `92-diagnostics/prototype-names-child-element` is an expected failure.

> EXAMPLE
>
> ```svelte
> <ul>
> 	<li>one
> 	<li>two
> </ul>
> ```
>
> is a list with two `li` elements, and the compiler emits `element_implicitly_closed` twice: the second `li` start tag closes the first `li`, and the `</ul>` end tag closes the second.

### Supplemental syntax: elements closed by an end tag {#sec-closed-by-end-tag}

- [[req:html.autoclose.end-tag]] When an end tag `</`*n*`>` occurs in the content of an open regular element whose tag name is not *n*, that element MUST end immediately before the end tag, without consuming it; the end tag then applies to the enclosing node. This repeats until the end tag matches an open regular element, which it closes.
- [[req:html.autoclose.end-tag-error]] It is a compile error with code `element_invalid_closing_tag` if this process reaches a node that is not a regular element (the component root, a block, a component or a special element) before the end tag matches an element.
- [[req:html.autoclose.end-tag-error-autoclosed]] The code is `element_invalid_closing_tag_autoclosed` instead when the end tag names the element that was most recently closed by a start tag ([[ref:sec-closed-by-start-tag]]), and HandleEndTag has not cleared *lastAutoClosed* since. Step 5 clears it at the first end tag after which the parent of that element is no longer open: the end tag that closes the parent or, when the end of a block closed the parent, the next end tag of any element. The end of a block is not an end tag: in `{#if true}<p><div></div>{/if}</p>` the `{/if}` closes the parent of the `p`, and `</p>` is still rejected with `element_invalid_closing_tag_autoclosed`, but in `{#if true}<p><div></div>{/if}<b></b></p>` the end tag `</b>` clears *lastAutoClosed*, and the code is `element_invalid_closing_tag`.
- [[req:html.autoclose.warning-end]] The compiler MUST emit the warning `element_implicitly_closed` for each regular element that is closed by an end tag that does not name it, except when the end tag names the element most recently closed by a start tag (in which case no warning is emitted for it).

> EXAMPLE
>
> `<div><p>text</div>` is a `div` containing a `p` that ends before `</div>`. `<p><div></div></p>` is rejected with `element_invalid_closing_tag_autoclosed`: the `div` start tag closes the `p`, so `</p>` has nothing to close.

The algorithm below is the normative definition of both supplemental rules, in terms of a stack of open nodes maintained while the markup is read from left to right. HandleStartTag runs for the start tag of every element, and HandleEndTag for every end tag matched by `EndTag`. The end tag of a nested `script` or `style` element or of a `textarea` element is read together with the content of the element ([[ref:sec-raw-text-elements]]): these elements are never on the stack, and HandleEndTag does not run for them.

```algorithm
HandleStartTag(stack, name)
1. Let parent be the top of stack.
2. If parent is a regular element and ClosesByStartTag(parent.name, name) is true, then
   a. Emit the warning `element_implicitly_closed`.
   b. Pop parent from stack.
   c. Set lastAutoClosed to the record { tag: parent.name, depth: the number of entries of stack }.

HandleEndTag(stack, name)
1. If name is a void element name, throw a compile error with code `void_element_invalid_content`.
2. Let parent be the top of stack.
3. Repeat, while parent.name is not name,
   a. If parent is a regular element, then
      i. If lastAutoClosed is not empty and lastAutoClosed.tag is name, do nothing.
      ii. Else, emit the warning `element_implicitly_closed`.
   b. Else if lastAutoClosed is not empty and lastAutoClosed.tag is name, throw a compile error with code `element_invalid_closing_tag_autoclosed`.
   c. Else throw a compile error with code `element_invalid_closing_tag`.
   d. Pop parent from stack and let parent be the new top of stack.
4. Pop parent from stack.
5. If lastAutoClosed is not empty and the number of entries of stack is less than lastAutoClosed.depth, set lastAutoClosed to empty.
```

- [[req:html.autoclose.unclosed]] A regular element that is still open at the end of the source text MUST be reported with the compile error `element_unclosed`; reaching the end of the source text never closes an element implicitly.

## Content restrictions {#sec-content-restrictions}

For a node *n* of the component tree, its **nearest enclosing regular element** is found by walking from *n* towards the root: the walk stops (with no result) at a component, `svelte:component`, `svelte:self`, `svelte:element`, `svelte:fragment` or a snippet block, and otherwise returns the first regular element. The walk passes through blocks (`if`, `each`, `await`, `key`) and other special elements such as `svelte:boundary`. A regular element at the top level of the component has no nearest enclosing regular element.

### The content model table {#sec-content-model-table}

The **disallowed children** of an element name are given by this table. A `direct` entry lists names that must not be children; a `descendant` entry lists names that must not be children or descendants; an `only` entry lists the only names allowed as children; a `reset` entry lists ancestor names that allow the descendants again.

| element | rule |
|---|---|
| `li` | direct: `li` |
| `dt`, `dd` | descendant: `dt`, `dd`; reset: `dl` |
| `p` | descendant: the names that close `p` ([[ref:sec-closed-by-start-tag]]) |
| `rt`, `rp` | descendant: `rt`, `rp` |
| `optgroup` | descendant: `optgroup` |
| `option` | descendant: `option`, `optgroup` |
| `thead` | direct: `tbody`, `tfoot`; only: `tr`, `style`, `script`, `template` |
| `tbody` | direct: `tbody`, `tfoot`; only: `tr`, `style`, `script`, `template` |
| `tfoot` | direct: `tbody`; only: `tr`, `style`, `script`, `template` |
| `tr` | direct: `tr`, `tbody`; only: `th`, `td`, `style`, `script`, `template` |
| `td`, `th` | direct: `td`, `th`, `tr` |
| `form` | descendant: `form` |
| `a` | descendant: `a` |
| `button` | descendant: `button` |
| `h1` … `h6` | descendant: `h1`, `h2`, `h3`, `h4`, `h5`, `h6` |
| `colgroup` | only: `col`, `template` |
| `table` | only: `caption`, `colgroup`, `tbody`, `thead`, `tfoot`, `style`, `script`, `template` |
| `head` | only: `base`, `basefont`, `bgsound`, `link`, `meta`, `title`, `noscript`, `noframes`, `style`, `script`, `template` |
| `html` | only: `head`, `body`, `frameset` |
| `frameset` | only: `frame` |

### IsValidChild ( child, parent ) {#sec-isvalidchild}

```algorithm
IsValidChild(child, parent)
1. If child contains `-` or parent contains `-`, return true.
2. If parent is `template`, return true.
3. If the table has a direct or descendant entry for parent that lists child, return false.
4. If the table has an only entry for parent, return true if it lists child, and false otherwise.
5. If child is one of `body`, `caption`, `col`, `colgroup`, `frameset`, `frame`, `head`, `html`, `thead`, `tbody`, `tfoot`, `td`, `th`, `tr`, return false.
6. Return true.
```

Text is represented by the child name `#text` (see [[ref:html.text-placement]]).

### IsValidDescendant ( child, ancestors ) {#sec-isvaliddescendant}

ancestors is the list of names of the enclosing regular elements from the parent up to and including the ancestor *a* being checked (at least two entries).

```algorithm
IsValidDescendant(child, ancestors)
1. If child contains `-`, return true.
2. Let a be the last element of ancestors. If the table has no entry for a, return true.
3. If the entry for a has a reset list, then for each name m of ancestors except the last, from the last-but-one to the first: if m contains `-`, return true; if m is in the reset list, return true.
4. If the entry for a has a descendant list that contains child, return false.
5. Return true.
```

### Static semantics: early errors and warnings {#sec-content-restrictions-errors}

For a regular element *e* with tag name *c* whose nearest enclosing regular element is *p*:

- [[req:html.placement.parent]] If IsValidChild(*c*, *p*.name) is false, it is a compile error with code `node_invalid_placement`, unless a block lies between *e* and *p*.
- [[req:html.placement.ancestor]] For each regular element *a* enclosing *p* (walking outwards from *p* and stopping at the boundaries listed above), if IsValidDescendant(*c*, the names from *p* to *a*) is false, it is a compile error with code `node_invalid_placement`, unless a block lies between *e* and *a*.
- [[req:html.placement.block-warning]] In the two cases above, when an `if`, `each`, `await` or `key` block lies between *e* and the offending element, the compiler MUST instead emit the warning `node_invalid_placement_ssr`.
- [[req:html.placement.custom-elements]] A child or parent whose name contains `-` (a custom element) MUST NOT cause either diagnostic for the parent check; an ancestor whose name contains `-` stops the reset search of IsValidDescendant only for `dt` and `dd`.
- [[req:html.placement.template]] Children of a `template` element MUST NOT be subject to the parent check.
- [[req:html.placement.top-level]] A regular element without a nearest enclosing regular element MUST NOT be subject to these checks (for example a component consisting of a lone `<td>`).
- [[req:html.placement.boundary]] Components, `svelte:element`, `svelte:fragment` and snippet blocks MUST end the walk: an element in the children of a component is not checked against the elements outside the component.

The content model table does not list every nesting that the HTML parser restructures. A nesting that it does not list is accepted without a diagnostic, and how the elements of such a nesting and the nodes after them are rendered on the client, by server rendering followed by the HTML parser, and by hydration is implementation-defined (Annex E).

> NOTE: Examples are `center`, `details`, `dialog`, `figure`, `search` or `li` inside `p`, `<li><span><li>x</li></span></li>`, `<dt><my-e><dd>x</dd></my-e></dt>`, `rt` in `<ruby><p><rt>x</rt></p></ruby>`, and `nobr` inside `nobr`. The reference parses the template of the client as HTML, so `<p><details>x</details></p>` gives an empty `p` element, and dynamic content of the `details` element throws a `TypeError`. Whether these nestings are to be rejected is an open question ([[ref:sec-annex-f-unclear]]). Conversely, the table has no scopes, so it also rejects some nestings that the HTML parser keeps as written, such as a `p` inside a `button` inside a `p`.

> NOTE: Blocks only downgrade the diagnostic to a warning because the client creates the content of a block from a separate template, so the browser does not restructure it on the client, while server-rendered HTML is still parsed as a whole.

### Runtime semantics: server, dev mode {#sec-content-restrictions-server}

- [[req:html.placement.ssr-dev]] When a component compiled with `dev: true` is rendered on the server and a regular element is rendered inside another regular element such that IsValidChild or IsValidDescendant (over the rendered ancestors, across component boundaries) is false, the server renderer MUST report it by adding to the head output a `script` element that, when executed in the browser, reports an error message containing the code `node_invalid_placement_ssr` (the reference calls `console.error`). The renderer also reports the message on the server (the reference calls `console.error`).

> NOTE: The wording and location format of the message, and whether a message identical to one already reported earlier in the same process is reported again, are implementation-defined (Annex E). The reference reports each distinct message once per process.

> NOTE: Unlike compile-time checking, this check sees the actual rendered nesting, including elements rendered by child components and snippets.
