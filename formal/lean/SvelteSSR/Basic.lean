/-
  Annex D.7 (SvelteSSR): the DOM and the HTML vocabulary of the server rendering model
  (sec-annex-d-ssr-dom).

  Strings of the model are lists of code points (`Str`), so that the proofs about escaping and
  parsing work character by character. The DOM model is a tree of text, comment and element
  nodes in the HTML namespace (sec-elements-server, sec-namespaces-server); element nodes carry
  the event listeners that the client attaches (sec-event-attributes-client), which the server
  never produces (event.server.omitted).
-/
import SvelteCore

namespace SvelteSSR

/-- A string of the model: a list of code points (sec-annex-d-ssr-dom). -/
abbrev Str := List Char

/-- An event listener attached by the client (sec-event-attributes-client): the event type and
    phase given by EventAttributeTarget (sec-eventattributetarget) and the handler value. -/
structure Listener (V : Type) where
  type : String
  capture : Bool
  handler : V

/-- A DOM node of the model (sec-annex-d-ssr-dom): a `Text` node with its data, a `Comment` node
    with its data, or an element of the HTML namespace with its local name, its attributes in
    order (name, value), the listeners attached to it (type `L`) and its children
    (sec-instantiateregularelement, markup.element.create). -/
inductive DNode (L : Type) where
  | text (data : Str)
  | comment (data : Str)
  | element (name : Str) (attrs : List (Str × Str)) (listeners : List L) (children : List (DNode L))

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

/-- ASCII digit (sec-annex-d-ssr-dom). -/
def isDigitC (c : Char) : Bool := '0' ≤ c && c ≤ '9'

/-- ASCII lowercase of a code point (the tokenizer lowercases tag and attribute names) (sec-annex-d-ssr-dom). -/
def lowerC (c : Char) : Char := c.toLower

/-- ASCII lowercase of a string (markup.element.lowercase, attr.server.serialize). -/
def lowerS (s : Str) : Str := s.map lowerC

/-- A code point that may occur in an element name of the model: an ASCII lowercase letter, a
    digit or `-` (sec-isvalidelementname, restricted to names that the HTML tokenizer keeps
    unchanged). -/
def isNameChar (c : Char) : Bool := isLowerAlpha c || isDigitC c || c == '-'

/-- A code point that may occur in an attribute name of the model: an ASCII lowercase letter, a
    digit, `-`, `_`, `:` or `.` (sec-attributes-syntax, restricted to names that the HTML
    tokenizer keeps unchanged and that SerializeAttribute writes as they are,
    sec-serializeattribute). -/
def isAttrChar (c : Char) : Bool :=
  isLowerAlpha c || isDigitC c || c == '-' || c == '_' || c == ':' || c == '.'

/-- An element name of the model: non-empty, starting with an ASCII lowercase letter, made of
    `isNameChar` code points (sec-isvalidelementname, sec-annex-d-ssr-dom). -/
def nameOK (n : Str) : Bool :=
  match n with
  | [] => false
  | c :: _ => isLowerAlpha c && n.all isNameChar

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

/-- Whether the tree construction of the parsing model inserts an element named `n` without
    pushing it (sec-annex-d-ssr-parse): the void element names (sec-void-elements) other than
    `command`. This coincides with the "in body" insertion mode for the names that the model
    admits (`safeNames`); `col`, which "in body" ignores, is outside them. -/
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

/-- The names of the elements whose start and end tags the tree construction of the HTML
    parser handles by inserting and popping the element, without closing or reopening other
    elements, when the input is well nested (the "any other start tag" and the plain container
    cases of the "in body" insertion mode,
    [HTML, in body](https://html.spec.whatwg.org/multipage/parsing.html#parsing-main-inbody)),
    and that the model admits (sec-annex-d-ssr-parse). Excluded are, among others, `p`, `li`,
    `dd`, `dt`, the heading elements, `a`, `nobr`, `button`, `form`, the table elements, `select`,
    `option`, `textarea`, `title`, the elements of other namespaces and the raw text elements
    other than `script` and `style`. -/
def safeNames : List Str :=
  ["div", "span", "section", "article", "aside", "header", "footer", "nav", "main", "ul", "ol",
   "em", "strong", "b", "i", "u", "s", "small", "code", "mark", "abbr", "cite", "kbd", "samp",
   "var", "sub", "sup", "time", "data", "q", "bdi", "bdo", "label", "output", "blockquote",
   "figure", "figcaption", "details", "summary", "fieldset", "pre", "br", "hr", "img", "input",
   "wbr", "script", "style"].map String.toList

/-- A custom element name of the model: an element name that contains `-`
    ([HTML, valid custom element name](https://html.spec.whatwg.org/multipage/custom-elements.html#valid-custom-element-name)) (sec-custom-element-data, sec-annex-d-ssr-dom). -/
def isCustomName (n : Str) : Bool := nameOK n && n.contains '-'

/-- An element name that the model admits (sec-annex-d-ssr-parse): `safeNames` or a custom
    element name. -/
def safeName (n : Str) : Bool := nameOK n && (safeNames.contains n || isCustomName n)

/-- The boolean attribute names (sec-attribute-value-evaluation). -/
def booleanAttrNames : List Str :=
  ["allowfullscreen", "async", "autofocus", "autoplay", "checked", "controls", "default", "defer",
   "disabled", "disablepictureinpicture", "disableremoteplayback", "formnovalidate",
   "indeterminate", "inert", "ismap", "loop", "multiple", "muted", "nomodule", "novalidate",
   "open", "playsinline", "readonly", "required", "reversed", "seamless", "selected",
   "webkitdirectory"].map String.toList

/-- Is `n` a boolean attribute name (sec-attribute-value-evaluation, attr.runtime.boolean). -/
def isBooleanAttr (n : Str) : Bool := booleanAttrNames.contains n

/-- The plain attribute names other than `data-*`, `aria-*` and the boolean attribute names
    (see `plainAttrName`, sec-annex-d-ssr-render). -/
def plainNames : List Str :=
  ["id", "title", "lang", "dir", "role", "name", "alt", "for", "type", "placeholder",
   "tabindex"].map String.toList

/-- The boolean attribute names (sec-attribute-value-evaluation) that ApplyAttribute handles
    before the property attribute names: `checked` and `selected` (sec-applyattribute steps
    7-8), `autofocus` and `muted` (steps 4-5). -/
def specialBooleanNames : List Str := ["checked", "selected", "autofocus", "muted"].map String.toList

/-- The (lowercased) attribute names of the subset (sec-annex-d-ssr-render): the names for which
    ApplyAttribute on the client (sec-applyattribute: only its steps 10, 12, 13 and 14 apply)
    and SerializeAttribute on the server (sec-serializeattribute: its steps 1 and 4 do not
    apply) give the attribute values of `attrValue` (attr.runtime.boolean,
    attr.runtime.nullish-removed, attr.runtime.stringified, attr.server.boolean,
    attr.server.nullish). They are `id`, `title`, `lang`, `dir`, `role`, `name`, `alt`, `for`,
    `type`, `placeholder`, `tabindex`, `data-*`, `aria-*`, and the boolean attribute names other
    than `specialBooleanNames`. Left out are, among others, `class` and `style`
    (sec-class-and-style-attributes), `value`, `checked`, `selected`, `autofocus` and `muted`
    (sec-applyattribute steps 4-8), `hidden` (attr.server.hidden), `translate`
    (attr.server.translate), `src`, `srcset` and `href` (attr.runtime.hydration-src), and the
    names that start with `xlink` (attr.runtime.xlink) or `on` (attr.runtime.event-uppercase). -/
def plainAttrName (n : Str) : Bool :=
  plainNames.contains n || "data-".toList.isPrefixOf n || "aria-".toList.isPrefixOf n ||
    (isBooleanAttr n && !specialBooleanNames.contains n)

/-! ## Normalization -/

mutual
/-- The node without comments, without empty text nodes and without listeners: what remains of
    a DOM when hydration markers are removed (ssr.output.markers) and what the HTML serialization
    of a node can express (an empty `Text` node has no serialization). -/
def normNode {L L' : Type} : DNode L → List (DNode L')
  | .text d => if d.isEmpty then [] else [.text d]
  | .comment _ => []
  | .element n as _ cs => [.element n as [] (normList cs)]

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
  | .element n as ls cs => [.element n as ls (stripList cs)]

/-- `stripNode` of each node of a list (sec-hydration-markers). -/
def stripList {L : Type} : List (DNode L) → List (DNode L)
  | [] => []
  | t :: ts => stripNode t ++ stripList ts
end

end SvelteSSR
