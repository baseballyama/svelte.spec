/-
  Annex D.7 (SvelteSSR): HTML serialization of the server output (sec-annex-d-ssr-serialize).

  The escaping of text (text.server.escape, markup.expression-tag.server) and attribute values
  (attr.server.escape, sec-serializeattribute), void elements and raw text elements
  (markup.element.server, markup.element.server-raw), comments, and the leading line feed of
  `pre` (markup.whitespace.pre-newline).
-/
import SvelteSSR.Basic

namespace SvelteSSR

open SvelteRender (Ns)

/-- `&amp;` (text.server.escape, attr.server.escape) -/
def ampRef : Str := ['&', 'a', 'm', 'p', ';']
/-- `&lt;` (text.server.escape, attr.server.escape) -/
def ltRef : Str := ['&', 'l', 't', ';']
/-- `&quot;` (attr.server.escape, sec-serializeattribute) -/
def quotRef : Str := ['&', 'q', 'u', 'o', 't', ';']
/-- `&#13;`, the character reference of U+000D CARRIAGE RETURN (sec-annex-d-ssr-serialize). -/
def crRef : Str := ['&', '#', '1', '3', ';']

/-- Escaping of one code point of a text node (text.server.escape): `&` and `<` are escaped as
    the specification requires, and U+000D as `&#13;`, because the input preprocessing of the
    HTML parser turns a literal U+000D into U+000A
    ([HTML, preprocessing the input stream](https://html.spec.whatwg.org/multipage/parsing.html#preprocessing-the-input-stream)). -/
def escTextC (c : Char) : Str :=
  if c = '&' then ampRef else if c = '<' then ltRef else if c = '\r' then crRef else [c]

/-- The escaped form of a text (text.server.escape, markup.expression-tag.server). -/
def escText (s : Str) : Str := s.flatMap escTextC

/-- Escaping of one code point of an attribute value: EscapeAttribute of SerializeAttribute
    (sec-serializeattribute: `&`, `"` and `<`), and U+000D as for text. -/
def escAttrC (c : Char) : Str :=
  if c = '&' then ampRef else if c = '"' then quotRef else if c = '<' then ltRef
  else if c = '\r' then crRef else [c]

/-- The escaped form of an attribute value (attr.server.escape). -/
def escAttr (s : Str) : Str := s.flatMap escAttrC

/-- One serialized attribute: ` name="value"` (step 6 of SerializeAttribute,
    sec-serializeattribute; a present boolean attribute has the empty value, step 5). -/
def serAttr (a : Str × Str) : Str := ' ' :: a.1 ++ '=' :: '"' :: escAttr a.2 ++ ['"']

/-- The serialized attributes of a start tag, in order (attr.server.serialize). -/
def serAttrs (as : List (Str × Str)) : Str := as.flatMap serAttr

/-- The content of a raw text element: the data of its text children, verbatim
    (markup.element.server-raw). -/
def rawText {L : Type} : List (DNode L) → Str
  | [] => []
  | .text d :: cs => d ++ rawText cs
  | _ :: cs => rawText cs

/-- Whether a list of nodes starts with a text node whose data starts with U+000A (markup.whitespace.pre-newline). -/
def startsWithLF {L : Type} : List (DNode L) → Bool
  | .text ('\n' :: _) :: _ => true
  | _ => false

/-- The extra line feed written after the start tag of a `pre` element whose content starts with
    a line feed, because the tree construction of the HTML parser drops a line feed that follows
    a `pre` start tag ([HTML, the "in body" insertion mode](https://html.spec.whatwg.org/multipage/parsing.html#parsing-main-inbody),
    markup.whitespace.pre-newline), so that the content is preserved (markup.whitespace.pre). -/
def preLF {L : Type} (ns : Ns) (n : Str) (cs : List (DNode L)) : Str :=
  if ns = .html ∧ n = preName ∧ startsWithLF cs = true then ['\n'] else []

/-- Whether an element of namespace `ns` named `n` is a void element of HTML: no content and no
    end tag (markup.element.server, sec-void-elements). -/
def voidIn (ns : Ns) (n : Str) : Bool :=
  match ns with
  | .html => isVoid n
  | _ => false

/-- Whether an element of namespace `ns` named `n` is a raw text element of HTML, whose content is
    written verbatim (markup.element.server-raw, sec-raw-text-elements). -/
def rawIn (ns : Ns) (n : Str) : Bool :=
  match ns with
  | .html => isRaw n
  | _ => false

mutual
/-- The HTML serialization of a node (sec-annex-d-ssr-serialize): escaped text, a comment, or an
    element as its start tag, its content and its end tag; a void element has no content and no
    end tag (markup.element.server); the content of a raw text element is written verbatim
    (markup.element.server-raw); the name keeps its case (ns.server-case); the markup of an HTML
    tag is written verbatim (html-tag.server). -/
def serNode {L : Type} : DNode L → Str
  | .text d => escText d
  | .comment d => ['<', '!', '-', '-'] ++ d ++ ['-', '-', '>']
  | .element ns n as _ cs =>
    '<' :: n ++ serAttrs as ++ ['>'] ++
      (if voidIn ns n then []
       else (if rawIn ns n then rawText cs else preLF ns n cs ++ serList cs) ++
         '<' :: '/' :: n ++ ['>'])
  | .raw h => h

/-- The HTML serialization of a list of nodes, in order (markup.element.server, sec-annex-d-ssr-serialize). -/
def serList {L : Type} : List (DNode L) → Str
  | [] => []
  | t :: ts => serNode t ++ serList ts
end

end SvelteSSR
