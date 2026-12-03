/-
  Annex D.7 (SvelteSSR): the DOM and the HTML vocabulary of the server rendering model
  (sec-annex-d-ssr-dom).

  Strings of the model are lists of code points (`Str`), so that the proofs about escaping and
  parsing work character by character. The DOM model is a tree of text, comment and element
  nodes; an element has a namespace (HTML, SVG or MathML, the `Ns` of SvelteRender,
  sec-namespaces, sec-namespaces-server), a local name, attributes, the event listeners that the
  client attaches (sec-event-attributes-client), which the server never produces
  (event.server.omitted), and children. The server output also contains the markup of HTML tags
  (`raw`), which it writes verbatim (html-tag.server).
-/
import SvelteRender.Basic

namespace SvelteSSR

open SvelteRender (Ns)

/-- A string of the model: a list of code points (sec-annex-d-ssr-dom). -/
abbrev Str := List Char

/-- A DOM node of the model (sec-annex-d-ssr-dom): a `Text` node with its data, a `Comment` node
    with its data, an element with its namespace (sec-namespaces), its local name, its attributes
    in order (name, value), the listeners attached to it (type `L`) and its children
    (sec-instantiateregularelement, markup.element.create), or, in the server output only, the
    markup of an HTML tag, which the server writes verbatim (html-tag.server). -/
inductive DNode (L : Type) where
  | text (data : Str)
  | comment (data : Str)
  | element (ns : Ns) (name : Str) (attrs : List (Str × Str)) (listeners : List L)
      (children : List (DNode L))
  | raw (html : Str)

namespace DNode

/-- Is the node a text node (sec-annex-d-ssr-dom). -/
def isText {L : Type} : DNode L → Bool
  | text _ => true
  | _ => false

/-- Is the node a comment node (sec-annex-d-ssr-dom). -/
def isComment {L : Type} : DNode L → Bool
  | comment _ => true
  | _ => false

end DNode

/-! ## Character classes -/

/-- ASCII white space of the HTML tokenizer after input preprocessing: TAB, LF, FF and SPACE
    ([HTML, tokenization](https://html.spec.whatwg.org/multipage/parsing.html#tokenization)) (sec-annex-d-ssr-dom). -/
def isWS (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\x0C'

/-- ASCII lowercase letter (sec-annex-d-ssr-dom). -/
def isLowerAlpha (c : Char) : Bool := 'a' ≤ c && c ≤ 'z'

/-- ASCII uppercase letter (sec-annex-d-ssr-dom). -/
def isUpperAlpha (c : Char) : Bool := 'A' ≤ c && c ≤ 'Z'

/-- ASCII digit (sec-annex-d-ssr-dom). -/
def isDigitC (c : Char) : Bool := '0' ≤ c && c ≤ '9'

/-- ASCII lowercase of a code point (the tokenizer lowercases tag and attribute names) (sec-annex-d-ssr-dom). -/
def lowerC (c : Char) : Char := c.toLower

/-- ASCII lowercase of a string (markup.element.lowercase, attr.server.serialize). -/
def lowerS (s : Str) : Str := s.map lowerC

/-- A code point that may occur in an element name of the HTML namespace in the model: an ASCII
    lowercase letter, a digit or `-` (sec-isvalidelementname, restricted to names that the HTML
    tokenizer keeps unchanged). -/
def isNameChar (c : Char) : Bool := isLowerAlpha c || isDigitC c || c == '-'

/-- A code point that may occur in an element name of the SVG or MathML namespace in the model:
    `isNameChar` or an ASCII uppercase letter, which the tokenizer lowercases and the tree
    construction restores for the SVG names of its adjustment table (ns.server-case,
    sec-annex-d-ssr-parse). -/
def isNameCharU (c : Char) : Bool := isNameChar c || isUpperAlpha c

/-- A code point that may occur in an attribute name of the model: an ASCII lowercase letter, a
    digit, `-`, `_`, `:` or `.` (sec-attributes-syntax, restricted to names that the HTML
    tokenizer keeps unchanged and that SerializeAttribute writes as they are,
    sec-serializeattribute). -/
def isAttrChar (c : Char) : Bool :=
  isLowerAlpha c || isDigitC c || c == '-' || c == '_' || c == ':' || c == '.'

/-- An element name of the HTML namespace in the model: non-empty, starting with an ASCII
    lowercase letter, made of `isNameChar` code points (sec-isvalidelementname,
    sec-annex-d-ssr-dom). -/
def nameOK (n : Str) : Bool :=
  match n with
  | [] => false
  | c :: _ => isLowerAlpha c && n.all isNameChar

/-- An element name of the SVG or MathML namespace in the model: non-empty, starting with an
    ASCII letter, made of `isNameCharU` code points (sec-annex-d-ssr-dom). -/
def nameOKU (n : Str) : Bool :=
  match n with
  | [] => false
  | c :: _ => (isLowerAlpha c || isUpperAlpha c) && n.all isNameCharU

/-- An attribute name of the model: non-empty, starting with an ASCII lowercase letter, made of
    `isAttrChar` code points (sec-attributes-syntax, sec-annex-d-ssr-dom). -/
def attrNameOK (n : Str) : Bool :=
  match n with
  | [] => false
  | c :: _ => isLowerAlpha c && n.all isAttrChar

/-! ## Element names -/

/-- The void element names (sec-void-elements); a void element has no content and no end tag
    (markup.void.no-content, markup.element.server). -/
def voidNames : List Str :=
  ["area", "base", "br", "col", "command", "embed", "hr", "img", "input", "keygen", "link",
   "meta", "param", "source", "track", "wbr"].map String.toList

/-- Is `n` a void element name (sec-void-elements). The comparison is case-sensitive
    (markup.void.case-sensitive); the model applies it to names that are already lowercase. -/
def isVoid (n : Str) : Bool := voidNames.contains n

/-- The name `command`: a void element name of the specification (sec-void-elements) that the
    HTML parser no longer treats as void: its start tag is an ordinary start tag of the "in body"
    insertion mode
    ([HTML, in body](https://html.spec.whatwg.org/multipage/parsing.html#parsing-main-inbody)). -/
def commandName : Str := ['c', 'o', 'm', 'm', 'a', 'n', 'd']

/-- Whether the tree construction of the parsing model inserts an element of the HTML namespace
    named `n` without pushing it (sec-annex-d-ssr-parse): the void element names
    (sec-void-elements) other than `command`. This coincides with the "in body" insertion mode for
    the names that the model admits (`safeNames`); `col`, which "in body" ignores, is outside
    them. -/
def isParserVoid (n : Str) : Bool := isVoid n && n != commandName

/-- The names of the nested raw text elements, `script` and `style` (sec-raw-text-elements),
    whose content server rendering outputs verbatim (markup.element.server-raw) and which the
    HTML parser reads as raw text. -/
def rawNames : List Str := [['s', 'c', 'r', 'i', 'p', 't'], ['s', 't', 'y', 'l', 'e']]

/-- Is `n` the name of a raw text element (sec-raw-text-elements). -/
def isRaw (n : Str) : Bool := rawNames.contains n

/-- The name `pre`, whose leading line feed the HTML parser drops (markup.whitespace.pre-newline,
    sec-pre-element). -/
def preName : Str := ['p', 'r', 'e']

/-- The name `svg`, whose start tag in HTML content starts an SVG element (ns.element,
    [HTML, in body](https://html.spec.whatwg.org/multipage/parsing.html#parsing-main-inbody)). -/
def svgName : Str := ['s', 'v', 'g']

/-- The name `math`, whose start tag in HTML content starts a MathML element (ns.element). -/
def mathName : Str := ['m', 'a', 't', 'h']

/-- The name `foreignObject`, an HTML integration point of SVG: its content is HTML
    (ns.foreign-object,
    [HTML, HTML integration point](https://html.spec.whatwg.org/multipage/parsing.html#html-integration-point)). -/
def foreignObjectName : Str := "foreignObject".toList

/-- The names of the elements of the HTML namespace whose start and end tags the tree
    construction of the HTML parser handles by inserting and popping the element, without closing
    or reopening other elements, when the input is well nested (the "any other start tag" and the
    plain container cases of the "in body" insertion mode,
    [HTML, in body](https://html.spec.whatwg.org/multipage/parsing.html#parsing-main-inbody)),
    and that the model admits (sec-annex-d-ssr-parse). Excluded are, among others, `p`, `li`,
    `dd`, `dt`, the heading elements, `a`, `nobr`, `button`, `form`, the table elements, `select`,
    `option`, `textarea`, `title` and the raw text elements other than `script` and `style`. -/
def safeNames : List Str :=
  ["div", "span", "section", "article", "aside", "header", "footer", "nav", "main", "ul", "ol",
   "em", "strong", "b", "i", "u", "s", "small", "code", "mark", "abbr", "cite", "kbd", "samp",
   "var", "sub", "sup", "time", "data", "q", "bdi", "bdo", "label", "output", "blockquote",
   "figure", "figcaption", "details", "summary", "fieldset", "pre", "br", "hr", "img", "input",
   "wbr", "script", "style"].map String.toList

/-- A custom element name of the model: an element name that contains `-`
    ([HTML, valid custom element name](https://html.spec.whatwg.org/multipage/custom-elements.html#valid-custom-element-name)) (sec-custom-element-data, sec-annex-d-ssr-dom). -/
def isCustomName (n : Str) : Bool := nameOK n && n.contains '-'

/-- An element name of the HTML namespace that the model admits (sec-annex-d-ssr-parse):
    `safeNames` or a custom element name (sec-custom-elements). -/
def safeName (n : Str) : Bool := nameOK n && (safeNames.contains n || isCustomName n)

/-- The SVG element names whose case the tree construction of the HTML parser restores, with
    their ASCII-lowercased form
    ([HTML, adjust SVG tag names](https://html.spec.whatwg.org/multipage/parsing.html#parsing-main-inforeign))
    (ns.server-case, sec-annex-d-ssr-parse). -/
def svgTagTable : List (Str × Str) :=
  ([("altglyph", "altGlyph"), ("altglyphdef", "altGlyphDef"), ("altglyphitem", "altGlyphItem"),
    ("animatecolor", "animateColor"), ("animatemotion", "animateMotion"),
    ("animatetransform", "animateTransform"), ("clippath", "clipPath"), ("feblend", "feBlend"),
    ("fecolormatrix", "feColorMatrix"), ("fecomponenttransfer", "feComponentTransfer"),
    ("fecomposite", "feComposite"), ("feconvolvematrix", "feConvolveMatrix"),
    ("fediffuselighting", "feDiffuseLighting"), ("fedisplacementmap", "feDisplacementMap"),
    ("fedistantlight", "feDistantLight"), ("fedropshadow", "feDropShadow"),
    ("feflood", "feFlood"), ("fefunca", "feFuncA"), ("fefuncb", "feFuncB"),
    ("fefuncg", "feFuncG"), ("fefuncr", "feFuncR"), ("fegaussianblur", "feGaussianBlur"),
    ("feimage", "feImage"), ("femerge", "feMerge"), ("femergenode", "feMergeNode"),
    ("femorphology", "feMorphology"), ("feoffset", "feOffset"),
    ("fepointlight", "fePointLight"), ("fespecularlighting", "feSpecularLighting"),
    ("fespotlight", "feSpotLight"), ("fetile", "feTile"), ("feturbulence", "feTurbulence"),
    ("foreignobject", "foreignObject"), ("glyphref", "glyphRef"),
    ("lineargradient", "linearGradient"), ("radialgradient", "radialGradient"),
    ("textpath", "textPath")] : List (String × String)).map (fun p => (p.1.toList, p.2.toList))

/-- The local name of an SVG element whose start tag has the (lowercased) name `n`: the adjusted
    name of `svgTagTable`, or `n` (sec-annex-d-ssr-parse). -/
def adjustSvgTag (n : Str) : Str := (svgTagTable.lookup n).getD n

/-- The start tag names that end foreign content: the parser closes the SVG and MathML elements
    and processes the tag as HTML content
    ([HTML, parsing tokens in foreign content](https://html.spec.whatwg.org/multipage/parsing.html#parsing-main-inforeign))
    (sec-annex-d-ssr-parse). The model leaves out the condition on the attributes of `font`, which
    it always treats as breaking out. -/
def breakoutNames : List Str :=
  ["b", "big", "blockquote", "body", "br", "center", "code", "dd", "div", "dl", "dt", "em",
   "embed", "h1", "h2", "h3", "h4", "h5", "h6", "head", "hr", "i", "img", "li", "listing", "menu",
   "meta", "nobr", "ol", "p", "pre", "ruby", "s", "small", "span", "strong", "strike", "sub",
   "sup", "table", "tt", "u", "ul", "var", "font"].map String.toList

/-- The SVG element names that the model admits (sec-annex-d-ssr-parse): names in their
    adjusted case that do not end foreign content, are not HTML integration points other than
    `foreignObject`, and are not raw text elements in HTML (`style` and `script` of SVG are read
    as ordinary content by the HTML parser, unlike the model's tokenizer). -/
def svgNames : List Str :=
  ["svg", "g", "circle", "rect", "path", "line", "polyline", "polygon", "ellipse", "text", "tspan",
   "defs", "use", "symbol", "marker", "pattern", "mask", "stop", "foreignObject",
   "linearGradient", "radialGradient", "clipPath", "textPath"].map String.toList

/-- The MathML text integration points, whose content the HTML parser reads as HTML content
    ([HTML, MathML text integration point](https://html.spec.whatwg.org/multipage/parsing.html#mathml-text-integration-point)). -/
def mathTextNames : List Str := ["mi", "mo", "mn", "ms", "mtext"].map String.toList

/-- The MathML element names that the model admits (sec-annex-d-ssr-parse). -/
def mathNames : List Str :=
  ["math", "mi", "mo", "mn", "ms", "mtext", "mrow", "msup", "msub", "msubsup", "mfrac", "msqrt",
   "mroot", "mstyle", "mtable", "mtr", "mtd", "munder", "mover", "munderover"].map String.toList

/-- The attribute names that the model admits on SVG and MathML elements, besides `data-*` and
    `aria-*` (sec-annex-d-ssr-parse): lowercase names that the tree construction does not adjust
    ([HTML, adjust SVG attributes](https://html.spec.whatwg.org/multipage/parsing.html#adjust-svg-attributes),
    adjust foreign attributes) and that are not namespaced. -/
def foreignAttrNames : List Str :=
  ["id", "x", "y", "cx", "cy", "r", "rx", "ry", "width", "height", "fill", "stroke", "d",
   "points", "transform", "opacity", "x1", "y1", "x2", "y2", "offset", "dx", "dy",
   "stroke-width", "fill-opacity", "font-size", "text-anchor", "mathvariant", "display",
   "title", "lang"].map String.toList

/-- Whether an attribute name is admitted on an element of the namespace `ns`
    (sec-annex-d-ssr-parse): any valid name in HTML, `foreignAttrNames`, `data-*` and `aria-*`
    in SVG and MathML. -/
def nsAttrOK (ns : Ns) (k : Str) : Bool :=
  match ns with
  | .html => true
  | _ => foreignAttrNames.contains k || "data-".toList.isPrefixOf k || "aria-".toList.isPrefixOf k

/-! ## Contexts of the tree construction -/

/-- The kind of content of an element, for the tree construction (sec-annex-d-ssr-parse):
    `html` for HTML content ("in body", also the content of `foreignObject`), `svg` and `mathml`
    for foreign content, `textOnly` for the content of a MathML text integration point, where the
    model admits only text. -/
inductive Ctx where
  | html
  | svg
  | mathml
  | textOnly
deriving Repr, BEq, DecidableEq, Inhabited

/-- The kind of content of an element of namespace `ns` named `n` (sec-annex-d-ssr-parse,
    sec-childnamespace). -/
def childCtx (ns : Ns) (n : Str) : Ctx :=
  match ns with
  | .html => .html
  | .svg => if n == foreignObjectName then .html else .svg
  | .mathml => if mathTextNames.contains n then .textOnly else .mathml

/-- Whether the HTML parser processes start tags and characters in an element of namespace `ns`
    named `n` with the rules of HTML content: an HTML element, an HTML integration point
    (`foreignObject`) or a MathML text integration point
    ([HTML, tree construction dispatcher](https://html.spec.whatwg.org/multipage/parsing.html#tree-construction-dispatcher))
    (sec-annex-d-ssr-parse). -/
def htmlMode (ns : Ns) (n : Str) : Bool :=
  match ns with
  | .html => true
  | .svg => n == foreignObjectName
  | .mathml => mathTextNames.contains n

/-! ## Normalization -/

mutual
/-- The node without comments, without empty text nodes and without listeners: what remains of
    a DOM when hydration markers are removed (ssr.output.markers) and what the HTML serialization
    of a node can express (an empty `Text` node has no serialization). -/
def normNode {L L' : Type} : DNode L → List (DNode L')
  | .text d => if d.isEmpty then [] else [.text d]
  | .comment _ => []
  | .element ns n as _ cs => [.element ns n as [] (normList cs)]
  | .raw h => [.raw h]

/-- `normNode` of each node of a list (ssr.output.markers). -/
def normList {L L' : Type} : List (DNode L) → List (DNode L')
  | [] => []
  | t :: ts => normNode t ++ normList ts
end

mutual
/-- The node without comments, keeping everything else (listeners included): the DOM of a
    hydrated instance with its hydration markers removed (sec-hydration-markers). -/
def stripNode {L : Type} : DNode L → List (DNode L)
  | .text d => [.text d]
  | .comment _ => []
  | .element ns n as ls cs => [.element ns n as ls (stripList cs)]
  | .raw h => [.raw h]

/-- `stripNode` of each node of a list (sec-hydration-markers). -/
def stripList {L : Type} : List (DNode L) → List (DNode L)
  | [] => []
  | t :: ts => stripNode t ++ stripList ts
end

end SvelteSSR
