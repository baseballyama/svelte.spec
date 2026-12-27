---
id: sec-elements
title: Elements
---

## Syntax {#sec-elements-syntax}

```grammar
Element ::= SvelteOptionsElement / SpecialElement / ComponentElement / RegularElement
ElementName ::= [^\t\n\u{B}\f\r \u{A0}\u{1680}\u{2000}-\u{200A}\u{2028}\u{2029}\u{202F}\u{205F}\u{3000}\u{FEFF}/>]+
ElementNameEnd ::= __ / "/" / ">" / !.
EndTag ::= "</" $=tag _ ">"
```

`ElementName` is the **tag name**: the code points after `<` up to (not including) the first white space code point, `/` or `>`. Every element production captures its tag name under `tag`; `EndTag` matches only an end tag whose name is exactly (case-sensitively) the tag name of the element it closes.

```grammar
RegularElement ::=
    &("<" RegularElementVoidName) "<" $tag:ElementName StartTag "/"? ">"
  / &("<" RegularElementRawTextName) "<" $tag:ElementName StartTag
      ("/>" / ">" (!("</" $=tag ">") .)* "</" $=tag ">")
  / &("<" "textarea" ElementNameEnd) "<" $tag:ElementName StartTag
      ("/>" / ">" RegularElementTextareaContent RegularElementTextareaEnd)
  / &("<" "li" ElementNameEnd) "<" $tag:ElementName StartTag
      ("/>" / ">" RegularElementLiContent (EndTag / &RegularElementClosedByLi / RegularElementMismatchedEnd))
  / &("<" ("dt" / "dd") ElementNameEnd) "<" $tag:ElementName StartTag
      ("/>" / ">" RegularElementDtContent (EndTag / &RegularElementClosedByDt / RegularElementMismatchedEnd))
  / &("<" "p" ElementNameEnd) "<" $tag:ElementName StartTag
      ("/>" / ">" RegularElementPContent (EndTag / &RegularElementClosedByP / RegularElementMismatchedEnd))
  / &("<" ("rt" / "rp") ElementNameEnd) "<" $tag:ElementName StartTag
      ("/>" / ">" RegularElementRtContent (EndTag / &RegularElementClosedByRt / RegularElementMismatchedEnd))
  / &("<" "optgroup" ElementNameEnd) "<" $tag:ElementName StartTag
      ("/>" / ">" RegularElementOptgroupContent (EndTag / &RegularElementClosedByOptgroup / RegularElementMismatchedEnd))
  / &("<" "option" ElementNameEnd) "<" $tag:ElementName StartTag
      ("/>" / ">" RegularElementOptionContent (EndTag / &RegularElementClosedByOption / RegularElementMismatchedEnd))
  / &("<" ("thead" / "tbody") ElementNameEnd) "<" $tag:ElementName StartTag
      ("/>" / ">" RegularElementTbodyContent (EndTag / &RegularElementClosedByTbody / RegularElementMismatchedEnd))
  / &("<" "tfoot" ElementNameEnd) "<" $tag:ElementName StartTag
      ("/>" / ">" RegularElementTfootContent (EndTag / &RegularElementClosedByTfoot / RegularElementMismatchedEnd))
  / &("<" "tr" ElementNameEnd) "<" $tag:ElementName StartTag
      ("/>" / ">" RegularElementTrContent (EndTag / &RegularElementClosedByTr / RegularElementMismatchedEnd))
  / &("<" ("td" / "th") ElementNameEnd) "<" $tag:ElementName StartTag
      ("/>" / ">" RegularElementTdContent (EndTag / &RegularElementClosedByTd / RegularElementMismatchedEnd))
  / "<" !RegularElementExcludedName $tag:ElementName StartTag
      ("/>" / ">" Fragment (EndTag / RegularElementMismatchedEnd))
RegularElementVoidName ::= ("area" / "base" / "br" / "col" / "command" / "embed" / "hr" / "img"
  / "input" / "keygen" / "link" / "meta" / "param" / "source" / "track" / "wbr" / i"!doctype") ElementNameEnd
RegularElementRawTextName ::= ("script" / "style") ElementNameEnd
RegularElementExcludedName ::= "!--" / "svelte:" / RegularElementComponentName
  / RegularElementVoidName / RegularElementRawTextName
  / ("textarea" / "li" / "dt" / "dd" / "p" / "rt" / "rp" / "optgroup" / "option" / "thead"
     / "tbody" / "tfoot" / "tr" / "td" / "th") ElementNameEnd
RegularElementComponentName ::=
    @UnicodeUppercaseLetter (RegularElementComponentNamePart / ".")* ElementNameEnd
  / @UnicodeIDStart RegularElementComponentNamePart* ("." RegularElementComponentNamePart+)+ ElementNameEnd
RegularElementComponentNamePart ::= @UnicodeIDContinue / "$" / "\u{200C}" / "\u{200D}"
RegularElementMismatchedEnd ::= &("</" !($=tag ElementNameEnd))
RegularElementTextareaContent ::= (AttributeValueExpression / !RegularElementTextareaEnd [^{])*
RegularElementTextareaEnd ::= "</" i"textarea" (__ [^>]*)? ">"
```

```grammar
RegularElementClosedByLi ::= "<" "li" ElementNameEnd
RegularElementClosedByDt ::= "<" ("dt" / "dd") ElementNameEnd
RegularElementClosedByP ::= "<" ("address" / "article" / "aside" / "blockquote" / "div" / "dl"
  / "fieldset" / "footer" / "form" / "h1" / "h2" / "h3" / "h4" / "h5" / "h6" / "header"
  / "hgroup" / "hr" / "main" / "menu" / "nav" / "ol" / "pre" / "p" / "section" / "table"
  / "ul") ElementNameEnd
RegularElementClosedByRt ::= "<" ("rt" / "rp") ElementNameEnd
RegularElementClosedByOptgroup ::= "<" "optgroup" ElementNameEnd
RegularElementClosedByOption ::= "<" ("option" / "optgroup") ElementNameEnd
RegularElementClosedByTbody ::= "<" ("tbody" / "tfoot") ElementNameEnd
RegularElementClosedByTfoot ::= "<" "tbody" ElementNameEnd
RegularElementClosedByTr ::= "<" ("tr" / "tbody") ElementNameEnd
RegularElementClosedByTd ::= "<" ("td" / "th" / "tr") ElementNameEnd
RegularElementOmittedEnd ::=
    &("<" "li" ElementNameEnd) "<" $tag:ElementName StartTag ">" RegularElementLiContent &RegularElementClosedByLi
  / &("<" ("dt" / "dd") ElementNameEnd) "<" $tag:ElementName StartTag ">" RegularElementDtContent &RegularElementClosedByDt
  / &("<" "p" ElementNameEnd) "<" $tag:ElementName StartTag ">" RegularElementPContent &RegularElementClosedByP
  / &("<" ("rt" / "rp") ElementNameEnd) "<" $tag:ElementName StartTag ">" RegularElementRtContent &RegularElementClosedByRt
  / &("<" "optgroup" ElementNameEnd) "<" $tag:ElementName StartTag ">" RegularElementOptgroupContent &RegularElementClosedByOptgroup
  / &("<" "option" ElementNameEnd) "<" $tag:ElementName StartTag ">" RegularElementOptionContent &RegularElementClosedByOption
  / &("<" ("thead" / "tbody") ElementNameEnd) "<" $tag:ElementName StartTag ">" RegularElementTbodyContent &RegularElementClosedByTbody
  / &("<" "tfoot" ElementNameEnd) "<" $tag:ElementName StartTag ">" RegularElementTfootContent &RegularElementClosedByTfoot
  / &("<" "tr" ElementNameEnd) "<" $tag:ElementName StartTag ">" RegularElementTrContent &RegularElementClosedByTr
  / &("<" ("td" / "th") ElementNameEnd) "<" $tag:ElementName StartTag ">" RegularElementTdContent &RegularElementClosedByTd
RegularElementLiContent ::= (!RegularElementClosedByLi RegularElementOmittedEnd* Node)*
RegularElementDtContent ::= (!RegularElementClosedByDt RegularElementOmittedEnd* Node)*
RegularElementPContent ::= (!RegularElementClosedByP RegularElementOmittedEnd* Node)*
RegularElementRtContent ::= (!RegularElementClosedByRt RegularElementOmittedEnd* Node)*
RegularElementOptgroupContent ::= (!RegularElementClosedByOptgroup RegularElementOmittedEnd* Node)*
RegularElementOptionContent ::= (!RegularElementClosedByOption RegularElementOmittedEnd* Node)*
RegularElementTbodyContent ::= (!RegularElementClosedByTbody RegularElementOmittedEnd* Node)*
RegularElementTfootContent ::= (!RegularElementClosedByTfoot RegularElementOmittedEnd* Node)*
RegularElementTrContent ::= (!RegularElementClosedByTr RegularElementOmittedEnd* Node)*
RegularElementTdContent ::= (!RegularElementClosedByTd RegularElementOmittedEnd* Node)*
```

The alternatives of `RegularElement` are tried in order. A start tag whose name is a void element name ([[ref:sec-void-elements]]) has no content and no end tag. A nested `script` or `style` element ([[ref:sec-raw-text-elements]]) contains raw text up to its end tag. A `textarea` element contains text and expression tags up to its end tag. The elements with an optional end tag ([[ref:sec-implicitly-closed-elements]]) end in front of a start tag that closes them implicitly (`RegularElementClosedBy...`). Only the innermost open element is closed this way: in the content of such an element, a start tag that closes it is checked only where it does not immediately follow a child element that was itself closed implicitly (`RegularElementOmittedEnd`, which matches exactly the closable elements that end in front of a closing start tag). After such a child, the start tag that closed it is the next node of the content, whatever its name; for example, in `<tr><td>a<tr>`, the second `tr` closes the `td` and is a child of the first `tr`. Every other non-void regular element contains a `Fragment`. Except for raw text elements and `textarea`, a regular element whose content is followed by an end tag that does not name it ends without consuming that end tag (`RegularElementMismatchedEnd`); see [[ref:sec-implicitly-closed-elements]].

The production `RegularElement` never matches a start tag whose name starts with `svelte:` or is a component name ([[ref:sec-element-classification]]); those start tags begin a special element or a component.

- [[req:markup.element.syntax]] A regular element MUST consist of a start tag (`<`, the tag name, attributes, then `>` or `/>`), its content, and an end tag `</` tag name `>`, except as specified for void, self-closing, raw text and implicitly closed elements.
- [[req:markup.element.end-tag-whitespace]] An end tag MAY contain white space between the tag name and `>`; it MUST NOT contain attributes or a `/` before `>`. The end tags of nested raw text elements and of `textarea` elements are defined in [[ref:sec-raw-text-elements]].
- [[req:markup.element.end-tag-case]] The tag name of an end tag MUST match the tag name of the start tag exactly, including case: `<p>a</P>` does not close the `p` element.

## Element classification {#sec-element-classification}

### ClassifyElement ( name, ancestors ) {#sec-classifyelement}

The kind of an element is determined from its tag name alone (and, for two names, from its ancestors):

```algorithm
ClassifyElement(name, ancestors)
1. If name starts with `svelte:`, then
   a. If name is one of `svelte:head`, `svelte:options`, `svelte:window`, `svelte:document`, `svelte:body`, `svelte:element`, `svelte:component`, `svelte:self`, `svelte:fragment`, `svelte:boundary`, return special element.
   b. Throw a compile error with code `svelte_meta_invalid_tag`.
2. If IsComponentName(name) is true, return component.
3. If name is `title` and the nearest ancestor that is a regular element, a component or `svelte:head` is `svelte:head`, return title element ([[ref:sec-special-elements]]).
4. If name is `slot` and no ancestor is a regular element with an attribute named `shadowrootmode`, return slot element ([[ref:sec-annex-b-legacy]]).
5. Return regular element.
```

### IsComponentName ( name ) {#sec-iscomponentname}

IsComponentName(name) is true if and only if name matches, in its entirety, either

- a code point with the Unicode General_Category `Lu` followed by zero or more code points that are `$`, U+200C, U+200D, `.` or have the property `ID_Continue`; or
- a code point with the property `ID_Start` followed by zero or more code points that are `$`, U+200C, U+200D or `ID_Continue`, followed by one or more groups each consisting of `.` and one or more such code points.

- [[req:markup.classify.component-capitalized]] An element whose tag name starts with an uppercase letter (General_Category `Lu`) and otherwise consists of identifier code points and `.` MUST be a component ([[ref:sec-component-elements]]), not a regular element.
- [[req:markup.classify.component-dotted]] An element whose tag name is a dotted identifier path that starts with a code point with the property `ID_Start` (for example `ui.button`, but not `_ui.button` or `$ui.button`, which are invalid tag names) MUST be a component, even if it starts with a lowercase letter.
- [[req:markup.classify.custom-element]] An element whose tag name starts with an uppercase letter but contains a code point that is not an identifier code point or `.` (for example `A-b`) MUST NOT be a component; it is a regular element.
- [[req:markup.classify.special]] An element whose tag name starts with `svelte:` MUST be one of the special elements of [[ref:sec-special-elements]]; any other `svelte:` name is the compile error `svelte_meta_invalid_tag`.
- [[req:markup.classify.slot-shadowroot]] An element named `slot` that has an ancestor regular element with an attribute named `shadowrootmode` (a declarative shadow root) MUST be a regular element, creating a DOM `slot` element; it is not a legacy slot element ([[ref:sec-annex-b-legacy]]) and is not reported as one.
- [[req:markup.classify.regular]] Every other element, except the title and slot elements of [[ref:sec-classifyelement]], MUST be a regular element. In particular, a lowercase tag name that is not a known HTML, SVG or MathML element name is a regular element, never a reference to a component in scope.

## Static semantics: element names {#sec-element-names}

### IsValidElementName ( name ) {#sec-isvalidelementname}

IsValidElementName(name) is true if and only if name matches, in its entirety, one of the following regular expressions (ECMAScript syntax, flag `u`):

- `^![a-zA-Z]+$` (a document type declaration such as `!DOCTYPE`);
- `^[a-zA-Z][a-zA-Z0-9]*:[a-zA-Z][a-zA-Z0-9-]*[a-zA-Z0-9]$` (a name with a namespace prefix, such as `svelte:head` or `xlink:foo`);
- `^[a-zA-Z][a-zA-Z0-9]*(-[a-zA-Z0-9.\-_\u00B7\u00C0-\u00D6\u00D8-\u00F6\u00F8-\u037D\u037F-\u1FFF\u200C-\u200D\u203F-\u2040\u2070-\u218F\u2C00-\u2FEF\u3001-\uD7FF\uF900-\uFDCF\uFDF0-\uFFFD\u{10000}-\u{EFFFF}]*)?$` (an HTML, SVG or MathML element name, or a custom element name).

- [[req:markup.name.invalid]] It is a compile error with code `tag_invalid_name` if the tag name of a start tag is neither a valid element name (IsValidElementName) nor a component name (IsComponentName). This includes an empty name (`<` followed by white space or `>`; `</` begins an end tag).
- [[req:markup.name.valid-forms]] Names of the forms above MUST be accepted: ASCII names, names with one namespace prefix, custom element names (which may contain non-ASCII code points after the first `-`), and `!`-prefixed names.

## Static semantics: warnings {#sec-elements-warnings}

- [[req:markup.warning.component-name-lowercase]] The compiler MUST emit the warning `component_name_lowercase` for a regular element whose tag name is the name of an import binding in scope (of the instance script or of the module script) that is never referenced elsewhere.

> NOTE: Such an element is a regular element (for example a custom element), not the imported component; the warning points out the likely mistake.

## Void elements {#sec-void-elements}

The **void element names** are `area`, `base`, `br`, `col`, `command`, `embed`, `hr`, `img`, `input`, `keygen`, `link`, `meta`, `param`, `source`, `track` and `wbr`, compared case-sensitively, and any name that is an ASCII case-insensitive match for `!doctype`.

- [[req:markup.void.no-content]] A regular element with a void element name MUST have no content and no end tag; its start tag MAY end with `/>` or `>`.
- [[req:markup.void.end-tag]] It is a compile error with code `void_element_invalid_content` if an end tag names a void element name.
- [[req:markup.void.case-sensitive]] Void element names MUST be compared case-sensitively: `<bR>` is not a void element.

> NOTE: The client code of the reference implementation loses the content of an element such as `<bR>a</bR>` in the HTML namespace, because it tests the lowercased name. This is a defect (Annex F).

- [[req:markup.void.command]] `command` is a void element name of the component syntax (it is not a void element of the current HTML standard, whose parser makes the nodes that follow a `command` start tag its children). Where the nodes that follow a `command` element in the same parent are placed in the DOM (as its siblings or as its children), on the client, in the DOM parsed from server output and after hydration, is implementation-defined (Annex E). Server rendering outputs the `command` element without an end tag, as for every void element ([[ref:markup.element.server]]). The implementation MUST still render those nodes in order, and MUST update them when the state they depend on changes, as for nodes that follow any other void element.

> NOTE: The reference instantiates the content of an element through an HTML template, which the host HTML parser restructures, and then walks the result as if the nodes were siblings of the `command` element. Mounting and hydrating such a fragment with dynamic content fails with a `TypeError`. The test `02-markup/void-command` is an expected failure in client and hydrate modes for this reason ([[ref:sec-annex-f-void-command]]). The list of void element names of the reference also contains `keygen`, which the HTML parser still treats as void.

## Self-closing tags {#sec-self-closing-tags}

A start tag that ends with `/>` is **self-closing**. The `/` must be immediately followed by `>`.

- [[req:markup.self-closing.empty]] A self-closing regular element MUST have empty content and no end tag, whatever its name.
- [[req:markup.self-closing.space]] A start tag ending in `/` followed by white space and `>` is a syntax error (compile error `expected_token`).
- [[req:markup.warning.self-closing]] The compiler MUST emit the warning `element_invalid_self_closing_tag` for a self-closing regular element unless its tag name, with every prefix matching `[a-zA-Z-]*:` removed, is a void element name, an SVG element name ([[ref:sec-namespaces]]) or a MathML element name. It is not emitted in a component with a custom renderer ([[ref:renderer.static.no-self-closing-warning]]).

> NOTE: The reference decides whether an element is self-closing by testing whether the code point two positions before the end of the element in the source text is `/` (sveltejs/svelte#11114, commit 42ce8d74e). For an element closed implicitly ([[ref:sec-implicitly-closed-elements]]), the end of the element is the start of the following tag, so an implicitly closed element whose content ends with `/` followed by one code point (for example the `p` in `<div><p>x/y</div>`) also gets the warning. This is a defect of the reference: such an element has no self-closing tag, which is what the warning and its documentation are about.

> NOTE: The HTML parser ignores the `/` of a self-closing tag of an HTML element, so `<div/>` followed by text would be parsed by a browser as a `div` containing that text. Svelte gives the self-closing form its XML meaning, which is why the warning exists.

## Raw text and escapable raw text elements {#sec-raw-text-elements}

A regular element named exactly `script` or `style` that is not a top-level `script` or `style` element of the component ([[ref:sec-source-text]]) is a **nested raw text element**.

- [[req:markup.raw-text.content]] The content of a nested raw text element that is not self-closing MUST be the source text up to the first occurrence of `</script>` (respectively `</style>`), exactly (no white space, case-sensitive). It is a single text node whose value is the raw text, without character reference decoding, and without expression tags.
- [[req:markup.raw-text.unterminated]] If there is no such occurrence, it is a syntax error (compile error `expected_token`).

When the content contains an end tag that an HTML parser recognizes for the element and the rule above does not, such as `</STYLE>` or `</style >` in a `style` element, no HTML text can express the element. The compiler accepts the content; what the client inserts into the DOM and what server rendering outputs for it is implementation-defined (Annex E).

A regular element named exactly `textarea` has **escapable raw text** content.

- [[req:markup.textarea.content]] The content of a `textarea` element that is not self-closing MUST be the longest sequence of text and expression tags (`{` expression `}`) that ends before the first match of the regular expression `</textarea(\s[^>]*)?>` with flag `i` that does not begin inside an expression tag; that match is the end tag. Element syntax is not recognized in the content.
- [[req:markup.textarea.decoding]] When the content of a `textarea` contains an expression tag, its text chunks MUST be decoded with DecodeCharacterReferences(raw, true) (as attribute values are). The decoding of content that is a single text node follows the host HTML parser on the client and is otherwise implementation-defined (Annex E).
- [[req:markup.textarea.block]] It is a compile error with code `block_invalid_placement` if an expression tag in `textarea` content starts with `{#`, and with code `tag_invalid_placement` if it starts with `{@`.
- [[req:markup.textarea.eof]] If the content is not followed by an end tag, it is a syntax error (compile error `unexpected_eof`).
- [[req:markup.textarea.value-conflict]] It is a compile error with code `textarea_invalid_content` if a `textarea` element has both non-empty content and an attribute named `value`, except in a component with a custom renderer ([[ref:renderer.static.textarea]]).

The runtime semantics of `textarea` content are in [[ref:sec-textarea-value]].

## Runtime semantics: client {#sec-elements-runtime}

### InstantiateRegularElement ( element, parent, anchor, namespace ) {#sec-instantiateregularelement}

```algorithm
InstantiateRegularElement(element, parent, anchor, namespace)
1. Let ns be ElementNamespace(element, namespace) ([[ref:sec-namespaces]]).
2. Let name be the tag name of element. If ns is the HTML namespace, set name to name converted to ASCII lowercase.
3. Let el be the result of creating an element with local name name in namespace ns (as by `document.createElementNS`). If ns is the HTML namespace and element has an attribute named `is` whose value is text-only, pass the decoded text of that value as the `is` option (as by `document.createElementNS(ns, name, { is })`), so that el is a customized built-in element if one is defined for that name ([HTML, customized built-in element](https://html.spec.whatwg.org/multipage/custom-elements.html#customized-built-in-element)). That attribute is also set as a content attribute in step 5.
4. If name is `noscript`, insert el into parent before anchor and return el (no attributes, directives or content are applied).
5. Perform ApplyAttributes(element, el) ([[ref:sec-attribute-runtime]]), together with the directives of element ([[ref:sec-directives]]) other than its `use:` directives, attach tags, `bind:this` directive and transition directives.
6. If element is not a void element and its content is not handled specially ([[ref:sec-element-special-cases]]), perform InstantiateFragment(the content of element, el, null).
7. Apply the `use:` directives, attach tags and `bind:this` directive of element in source order (BindThis, [[ref:sec-bindthis]], for `bind:this`), in the order of [[ref:sec-element-directive-application-order]] (after the content, so that those of the elements inside el are applied first).
8. Apply the transition directives of element ([[ref:sec-createtransitionmanager]]).
9. Insert el into parent before anchor.
10. Return el.
```

Steps 7 and 8 apply `bind:this` after the content and before the transition directives, so that the element is bound when its first intro evaluates the transition function ([[ref:transition.params.bind-this]]) and the elements inside it are bound when its actions and attachments run. The reference implementation creates the transition managers of the elements of a fragment after all the elements of that fragment, those of inner elements first; the resulting order of the calls of transition functions relative to the other effects of the flush is implementation-defined ([[ref:sec-annex-e-transitions]]).

- [[req:markup.element.create]] A regular element MUST produce one DOM element with the element's tag name (ASCII-lowercased in the HTML namespace) in the namespace given by [[ref:sec-namespaces]], containing the DOM nodes of its content.
- [[req:markup.element.lowercase]] In the HTML namespace, the local name of the DOM element MUST be the ASCII lowercase form of the tag name (`<dIV>` creates a `div` element). In the SVG namespace, a tag name that is written as in the HTML standard's table for adjusting SVG tag names ([HTML, adjust SVG tag names](https://html.spec.whatwg.org/multipage/parsing.html#parsing-main-inforeign)) MUST keep that case (`<clipPath>`, `<foreignObject>`, `<linearGradient>`), and a tag name without upper-case letters MUST be kept as written. The local name of an SVG or MathML element whose tag name has upper-case letters and is not written as in that table (for example `<fooBar>` or `<mI>`) is implementation-defined (Annex E).
- [[req:markup.element.destroy]] When the fragment containing a regular element is destroyed, the DOM element MUST be removed from the document.
- [[req:markup.element.noscript]] On the client, a `noscript` element MUST be created empty and without attributes: neither its content nor its attributes (static or dynamic) nor its directives are applied. Server rendering outputs its attributes and content ([[ref:markup.element.server]]).
- [[req:markup.element.noscript-hydrate]] During hydration, the server-rendered `noscript` element MUST be adopted with its attributes and content left as they are (its content is not hydrated, and its attributes and directives are not applied), and hydration MUST continue with the nodes that follow it without a mismatch.
- [[req:markup.element.is-static]] On the client, a regular element in the HTML namespace with an attribute named `is` whose value is text-only MUST be created with that value as its `is` value, so that it becomes the customized built-in element defined for that name (and is upgraded and connected as such), also when the element has spread attributes. During hydration the element is the one created by the HTML parser from the server output, which uses the `is` attribute in the same way.
- [[req:markup.element.script]] A nested `script` element MUST be created with its raw text as content.

> NOTE: For an `is` attribute whose value is an expression, and for an `is` property of a spread attribute, the value is only set as a content attribute after the element has been created ([[ref:sec-attribute-runtime]]); by the HTML standard such an element does not become a customized built-in element when it is created on the client. Whether an implementation creates it as one is implementation-defined (Annex E). The reference treats an expression whose value it can determine at compile time to be a String (for example `is={'x-a'}`) like a text-only value.

> NOTE: Whether, and when, a nested `script` element created on the client (including one inside `svelte:head` or created by `svelte:element`) is executed, and whether a server-rendered `script` element is executed again during hydration, is implementation-defined (Annex E). Elements created through an HTML template are inert; the reference replaces each nested `script` element by a freshly created copy after insertion so that the browser executes it once, and does not do so during hydration, where the browser has already executed the server-rendered script. The conformance environment (jsdom without script execution) does not execute scripts, so this cannot be tested.

## Runtime semantics: server {#sec-elements-server}

- [[req:markup.element.server]] Server rendering MUST output a regular element as its start tag (the tag name, ASCII-lowercased in the HTML namespace, followed by the serialized attributes, [[ref:sec-attribute-runtime-server]]), its content and its end tag. A void element has no end tag. The content of `noscript` MUST be rendered. How an element that has content and whose name is a void element name only after conversion to lower case (`<bR>x</bR>`, [[ref:markup.void.case-sensitive]]) is output is implementation-defined (Annex E), because HTML cannot express it.
- [[req:markup.element.server-raw]] The content of a nested raw text element in the HTML namespace MUST be output verbatim (not escaped). In the SVG and MathML namespaces, in which the HTML parser does not treat `script` and `style` as raw text, the content MUST be output so that the element that the HTML parser creates has the raw text as its text ([[ref:markup.raw-text.content]]), for example with `&` and `<` escaped.

> NOTE: How a `!doctype` element inside a component is rendered is implementation-defined (Annex E). Browsers ignore a document type declaration that is not at the start of a document.
