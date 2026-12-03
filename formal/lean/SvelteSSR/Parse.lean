/-
  Annex D.7 (SvelteSSR): the HTML parsing model (sec-annex-d-ssr-parse).

  A simplified model of the HTML parser of the HTML standard
  ([HTML, parsing](https://html.spec.whatwg.org/multipage/parsing.html)), used to state what
  "parsing the server output as HTML" yields (text.server.escape, attr.server.escape,
  ssr.output.markers):

  1. input preprocessing: U+000D U+000A and U+000D become U+000A (`normNL`);
  2. a tokenizer that reads one code point at a time (`step`, `run`), with the states of the
     HTML tokenizer for data, tags, attributes (double-quoted, single-quoted and unquoted
     values), comments, bogus comments, character references, and the RAWTEXT content of
     `script` and `style`;
  3. a tree construction (`feed1`, `parseHtml`) with a stack of open elements: a start tag of a
     void element inserts an element, any other start tag pushes one, an end tag pops up to the
     element of that name if one is open, character tokens are appended to the last text node,
     U+0000 is ignored, and a line feed right after a `pre` start tag is ignored.

  The limits of the model, listed in sec-annex-d-ssr-simplifications: only the character
  references `&amp;`, `&lt;`, `&gt;`, `&quot;` and `&#13;` are decoded (an `&` that does not start
  one of them is a literal `&`); the comment less-than-sign states, the script data escape
  states, DOCTYPE and CDATA are not modelled; the RAWTEXT end tag is recognized only when
  followed directly by `>`; and the tree construction is the generic "in body" behavior, which
  coincides with the HTML standard only for well-nested input made of the elements of
  `safeNames` and custom elements (sec-annex-d-ssr-parse).
-/
import SvelteSSR.Serialize

namespace SvelteSSR

open SvelteRender (Ns)

/-- A token of the tokenizer: a start tag (name, attributes, self-closing flag), an end tag, a
    comment, or a character (sec-annex-d-ssr-parse). -/
inductive Token where
  | startTag (name : Str) (attrs : List (Str × Str)) (selfClosing : Bool)
  | endTag (name : Str)
  | comment (data : Str)
  | char (c : Char)
deriving Repr, BEq, DecidableEq, Inhabited

/-- A tag token being built: whether it is an end tag, its name, its attributes, and the
    attribute being read, if any (sec-annex-d-ssr-parse). -/
structure TagB where
  isEnd : Bool
  name : Str
  attrs : List (Str × Str)
  cur : Option (Str × Str)
deriving Repr, BEq, DecidableEq, Inhabited

/-- Adds an attribute unless the tag already has one of that name (the tokenizer drops a
    duplicate attribute, [HTML, attribute name state](https://html.spec.whatwg.org/multipage/parsing.html#attribute-name-state)) (sec-annex-d-ssr-parse). -/
def addAttr (as : List (Str × Str)) (a : Str × Str) : List (Str × Str) :=
  if as.any (fun b => b.1 == a.1) then as else as ++ [a]

namespace TagB

/-- Finishes the current attribute (sec-annex-d-ssr-parse). -/
def commit (t : TagB) : TagB :=
  match t.cur with
  | none => t
  | some a => { t with attrs := addAttr t.attrs a, cur := none }

/-- Starts a new attribute whose name begins with `c` (sec-annex-d-ssr-parse). -/
def start (t : TagB) (c : Char) : TagB := { t.commit with cur := some ([lowerC c], []) }

/-- Appends to the name of the current attribute (sec-annex-d-ssr-parse). -/
def appName (t : TagB) (c : Char) : TagB :=
  match t.cur with
  | none => t
  | some (n, v) => { t with cur := some (n ++ [c], v) }

/-- Appends to the value of the current attribute (sec-annex-d-ssr-parse). -/
def appValue (t : TagB) (s : Str) : TagB :=
  match t.cur with
  | none => t
  | some (n, v) => { t with cur := some (n, v ++ s) }

end TagB

/-- How an attribute value is quoted (sec-annex-d-ssr-parse). -/
inductive Q where
  | dq
  | sq
  | unq
deriving Repr, BEq, DecidableEq, Inhabited

/-- The state to which a character reference returns: data, or an attribute value (sec-annex-d-ssr-parse). -/
inductive Ret where
  | data
  | attr (q : Q) (t : TagB)
deriving Repr, BEq, DecidableEq, Inhabited

/-- The states of the tokenizer (sec-annex-d-ssr-parse). -/
inductive St where
  | data
  | tagOpen
  | endTagOpen
  | tagName (t : TagB)
  | beforeAttrName (t : TagB)
  | attrName (t : TagB)
  | afterAttrName (t : TagB)
  | beforeAttrValue (t : TagB)
  | attrValue (q : Q) (t : TagB)
  | afterAttrValueQuoted (t : TagB)
  | selfClosing (t : TagB)
  | markup (buf : Str)
  | bogus (d : Str)
  | commentStart (d : Str)
  | commentStartDash (d : Str)
  | comment (d : Str)
  | commentEndDash (d : Str)
  | commentEnd (d : Str)
  | charRef (buf : Str) (ret : Ret)
  | raw (n : Str)
  | rawLt (n : Str)
  | rawEnd (n : Str) (buf : Str)
deriving Repr, BEq, DecidableEq, Inhabited

/-- U+FFFD, which replaces U+0000 in tag names, attributes and comments (sec-annex-d-ssr-parse). -/
def replacementChar : Char := '�'

/-- The token of a finished tag and the state that follows it: RAWTEXT after the start tag of a
    raw text element (sec-raw-text-elements), data otherwise. -/
def emit (t : TagB) (sc : Bool) : St × List Token :=
  let t := t.commit
  if t.isEnd then (.data, [.endTag t.name])
  else ((if isRaw t.name then .raw t.name else .data), [.startTag t.name t.attrs sc])

/-- The data state (sec-annex-d-ssr-parse). -/
def stepData (c : Char) : St × List Token :=
  if c = '&' then (.charRef [] .data, [])
  else if c = '<' then (.tagOpen, [])
  else (.data, [.char c])

/-- The before attribute name state (sec-annex-d-ssr-parse). -/
def stepBeforeAttrName (t : TagB) (c : Char) : St × List Token :=
  if isWS c then (.beforeAttrName t, [])
  else if c = '/' then (.selfClosing t, [])
  else if c = '>' then emit t false
  else (.attrName (t.start c), [])

/-- The attribute name state (with the transitions of the after attribute name state that
    follow `/` and `>` directly) (sec-annex-d-ssr-parse). -/
def stepAttrName (t : TagB) (c : Char) : St × List Token :=
  if isWS c then (.afterAttrName t, [])
  else if c = '/' then (.selfClosing t, [])
  else if c = '>' then emit t false
  else if c = '=' then (.beforeAttrValue t, [])
  else if c = '\x00' then (.attrName (t.appName replacementChar), [])
  else (.attrName (t.appName (lowerC c)), [])

/-- The after attribute name state (sec-annex-d-ssr-parse). -/
def stepAfterAttrName (t : TagB) (c : Char) : St × List Token :=
  if isWS c then (.afterAttrName t, [])
  else if c = '/' then (.selfClosing t, [])
  else if c = '=' then (.beforeAttrValue t, [])
  else if c = '>' then emit t false
  else (.attrName (t.start c), [])

/-- The attribute value (unquoted) state (sec-annex-d-ssr-parse). -/
def stepUnq (t : TagB) (c : Char) : St × List Token :=
  if isWS c then (.beforeAttrName t, [])
  else if c = '&' then (.charRef [] (.attr .unq t), [])
  else if c = '>' then emit t false
  else if c = '\x00' then (.attrValue .unq (t.appValue [replacementChar]), [])
  else (.attrValue .unq (t.appValue [c]), [])

/-- The before attribute value state (sec-annex-d-ssr-parse). -/
def stepBeforeAttrValue (t : TagB) (c : Char) : St × List Token :=
  if isWS c then (.beforeAttrValue t, [])
  else if c = '"' then (.attrValue .dq t, [])
  else if c = '\'' then (.attrValue .sq t, [])
  else if c = '>' then emit t false
  else stepUnq t c

/-- The attribute value (double-quoted or single-quoted) state, with quote `qc` (sec-annex-d-ssr-parse). -/
def stepQuoted (q : Q) (qc : Char) (t : TagB) (c : Char) : St × List Token :=
  if c = qc then (.afterAttrValueQuoted t, [])
  else if c = '&' then (.charRef [] (.attr q t), [])
  else if c = '\x00' then (.attrValue q (t.appValue [replacementChar]), [])
  else (.attrValue q (t.appValue [c]), [])

/-- The attribute value states (sec-annex-d-ssr-parse). -/
def stepAttrValue (q : Q) (t : TagB) (c : Char) : St × List Token :=
  match q with
  | .dq => stepQuoted .dq '"' t c
  | .sq => stepQuoted .sq '\'' t c
  | .unq => stepUnq t c

/-- The after attribute value (quoted) state (sec-annex-d-ssr-parse). -/
def stepAfterQuoted (t : TagB) (c : Char) : St × List Token :=
  if isWS c then (.beforeAttrName t, [])
  else if c = '/' then (.selfClosing t, [])
  else if c = '>' then emit t false
  else stepBeforeAttrName t c

/-- The self-closing start tag state (sec-annex-d-ssr-parse). -/
def stepSelfClosing (t : TagB) (c : Char) : St × List Token :=
  if c = '>' then emit t true else stepBeforeAttrName t c

/-- The tag name state (sec-annex-d-ssr-parse). -/
def stepTagName (t : TagB) (c : Char) : St × List Token :=
  if isWS c then (.beforeAttrName t, [])
  else if c = '/' then (.selfClosing t, [])
  else if c = '>' then emit t false
  else if c = '\x00' then (.tagName { t with name := t.name ++ [replacementChar] }, [])
  else (.tagName { t with name := t.name ++ [lowerC c] }, [])

/-- The bogus comment state (sec-annex-d-ssr-parse). -/
def stepBogus (d : Str) (c : Char) : St × List Token :=
  if c = '>' then (.data, [.comment d]) else (.bogus (d ++ [c]), [])

/-- The tag open state (sec-annex-d-ssr-parse). -/
def stepTagOpen (c : Char) : St × List Token :=
  if c = '!' then (.markup [], [])
  else if c = '/' then (.endTagOpen, [])
  else if c.isAlpha then (.tagName ⟨false, [lowerC c], [], none⟩, [])
  else if c = '?' then (.bogus [c], [])
  else let (s, o) := stepData c; (s, .char '<' :: o)

/-- The end tag open state (sec-annex-d-ssr-parse). -/
def stepEndTagOpen (c : Char) : St × List Token :=
  if c.isAlpha then (.tagName ⟨true, [lowerC c], [], none⟩, [])
  else if c = '>' then (.data, [])
  else (.bogus [c], [])

/-- The markup declaration open state (only `<!--` is recognized) (sec-annex-d-ssr-parse). -/
def stepMarkup (buf : Str) (c : Char) : St × List Token :=
  if buf = [] ∧ c = '-' then (.markup ['-'], [])
  else if buf = ['-'] ∧ c = '-' then (.commentStart [], [])
  else stepBogus buf c

/-- The comment state (sec-annex-d-ssr-parse). -/
def stepComment (d : Str) (c : Char) : St × List Token :=
  if c = '-' then (.commentEndDash d, [])
  else if c = '\x00' then (.comment (d ++ [replacementChar]), [])
  else (.comment (d ++ [c]), [])

/-- The comment start state (sec-annex-d-ssr-parse). -/
def stepCommentStart (d : Str) (c : Char) : St × List Token :=
  if c = '-' then (.commentStartDash d, [])
  else if c = '>' then (.data, [.comment d])
  else stepComment d c

/-- The comment start dash state (sec-annex-d-ssr-parse). -/
def stepCommentStartDash (d : Str) (c : Char) : St × List Token :=
  if c = '-' then (.commentEnd d, [])
  else if c = '>' then (.data, [.comment d])
  else stepComment (d ++ ['-']) c

/-- The comment end dash state (sec-annex-d-ssr-parse). -/
def stepCommentEndDash (d : Str) (c : Char) : St × List Token :=
  if c = '-' then (.commentEnd d, []) else stepComment (d ++ ['-']) c

/-- The comment end state (sec-annex-d-ssr-parse). -/
def stepCommentEnd (d : Str) (c : Char) : St × List Token :=
  if c = '>' then (.data, [.comment d])
  else if c = '-' then (.commentEnd (d ++ ['-']), [])
  else stepComment (d ++ ['-', '-']) c

/-- The RAWTEXT state of the content of the raw text element `n` (sec-annex-d-ssr-parse). -/
def stepRaw (n : Str) (c : Char) : St × List Token :=
  if c = '<' then (.rawLt n, [])
  else if c = '\x00' then (.raw n, [.char replacementChar])
  else (.raw n, [.char c])

/-- The RAWTEXT less-than sign state (sec-annex-d-ssr-parse). -/
def stepRawLt (n : Str) (c : Char) : St × List Token :=
  if c = '/' then (.rawEnd n [], [])
  else let (s, o) := stepRaw n c; (s, .char '<' :: o)

/-- The RAWTEXT end tag open and end tag name states: the end tag of `n` ends the content (sec-annex-d-ssr-parse). -/
def stepRawEnd (n : Str) (buf : Str) (c : Char) : St × List Token :=
  if c.isAlpha then (.rawEnd n (buf ++ [c]), [])
  else if c = '>' ∧ lowerS buf = n then (.data, [.endTag n])
  else let (s, o) := stepRaw n c; (s, [.char '<', .char '/'] ++ buf.map .char ++ o)

/-- The character references that the model decodes, with their code points: those that the
    escaping of the model writes (text.server.escape, attr.server.escape, sec-serializeattribute)
    and `&gt;` ([HTML, named character references](https://html.spec.whatwg.org/multipage/named-characters.html)). -/
def refs : List (Str × Char) :=
  [(['a', 'm', 'p', ';'], '&'), (['l', 't', ';'], '<'), (['g', 't', ';'], '>'),
   (['q', 'u', 'o', 't', ';'], '"'), (['#', '1', '3', ';'], '\r')]

namespace Ret

/-- The state of a return state (sec-annex-d-ssr-parse). -/
def toSt : Ret → St
  | data => .data
  | attr q t => .attrValue q t

/-- Flushes code points to a return state: character tokens in data, the attribute value
    otherwise (sec-annex-d-ssr-parse). -/
def flush : Ret → Str → Ret × List Token
  | data, s => (data, s.map .char)
  | attr q t, s => (attr q (t.appValue s), [])

/-- One step of a return state (sec-annex-d-ssr-parse). -/
def step : Ret → Char → St × List Token
  | data, c => stepData c
  | attr q t, c => stepAttrValue q t c

end Ret

/-- The character reference state: `buf` holds the code points read after `&`
    ([HTML, character reference state](https://html.spec.whatwg.org/multipage/parsing.html#character-reference-state)),
    restricted to the references of `refs` (sec-annex-d-ssr-parse). -/
def stepCharRef (buf : Str) (r : Ret) (c : Char) : St × List Token :=
  let b := buf ++ [c]
  match refs.lookup b with
  | some ch => let (r', o) := r.flush [ch]; (r'.toSt, o)
  | none =>
    if refs.any (fun p => b.isPrefixOf p.1) then (.charRef b r, [])
    else
      let (r', o) := r.flush ('&' :: buf)
      let (s, o2) := r'.step c
      (s, o ++ o2)

/-- One step of the tokenizer: the next state and the tokens emitted for one code point (sec-annex-d-ssr-parse). -/
def step : St → Char → St × List Token
  | .data, c => stepData c
  | .tagOpen, c => stepTagOpen c
  | .endTagOpen, c => stepEndTagOpen c
  | .tagName t, c => stepTagName t c
  | .beforeAttrName t, c => stepBeforeAttrName t c
  | .attrName t, c => stepAttrName t c
  | .afterAttrName t, c => stepAfterAttrName t c
  | .beforeAttrValue t, c => stepBeforeAttrValue t c
  | .attrValue q t, c => stepAttrValue q t c
  | .afterAttrValueQuoted t, c => stepAfterQuoted t c
  | .selfClosing t, c => stepSelfClosing t c
  | .markup buf, c => stepMarkup buf c
  | .bogus d, c => stepBogus d c
  | .commentStart d, c => stepCommentStart d c
  | .commentStartDash d, c => stepCommentStartDash d c
  | .comment d, c => stepComment d c
  | .commentEndDash d, c => stepCommentEndDash d c
  | .commentEnd d, c => stepCommentEnd d c
  | .charRef buf r, c => stepCharRef buf r c
  | .raw n, c => stepRaw n c
  | .rawLt n, c => stepRawLt n c
  | .rawEnd n buf, c => stepRawEnd n buf c

/-- The tokens emitted at the end of the input: a pending tag is dropped, a pending comment is
    emitted, pending code points are emitted as characters (sec-annex-d-ssr-parse). -/
def eof : St → List Token
  | .tagOpen => [.char '<']
  | .endTagOpen => [.char '<', .char '/']
  | .markup d => [.comment d]
  | .bogus d => [.comment d]
  | .commentStart d => [.comment d]
  | .commentStartDash d => [.comment d]
  | .comment d => [.comment d]
  | .commentEndDash d => [.comment d]
  | .commentEnd d => [.comment d]
  | .charRef buf r => (r.flush ('&' :: buf)).2
  | .rawLt _ => [.char '<']
  | .rawEnd _ buf => [.char '<', .char '/'] ++ buf.map .char
  | _ => []

/-- The state and the tokens after reading a string (sec-annex-d-ssr-parse). -/
def steps : St → Str → St × List Token
  | s, [] => (s, [])
  | s, c :: cs =>
    let r := step s c
    let r2 := steps r.1 cs
    (r2.1, r.2 ++ r2.2)

/-- The tokens of a whole input, read from state `s` (sec-annex-d-ssr-parse). -/
def run (s : St) (input : Str) : List Token :=
  let r := steps s input
  r.2 ++ eof r.1

/-- The string without its first code point if that is U+000A (sec-annex-d-ssr-parse). -/
def dropLF : Str → Str
  | '\n' :: s => s
  | s => s

theorem dropLF_length (s : Str) : (dropLF s).length ≤ s.length := by
  unfold dropLF; split <;> simp

/-- Input preprocessing: U+000D U+000A and lone U+000D become U+000A
    ([HTML, preprocessing the input stream](https://html.spec.whatwg.org/multipage/parsing.html#preprocessing-the-input-stream)) (sec-annex-d-ssr-parse). -/
def normNL : Str → Str
  | [] => []
  | c :: s => if c = '\r' then '\n' :: normNL (dropLF s) else c :: normNL s
termination_by s => s.length
decreasing_by
  all_goals simp only [List.length_cons]
  · have := dropLF_length s; omega
  · omega

/-! ## Tree construction -/

/-- An open element of the tree construction: its namespace, name, attributes and children (in
    reverse order). The bottom of the stack is the context of the fragment, an HTML element with
    the empty name (sec-annex-d-ssr-parse). -/
structure Frame (L : Type) where
  ns : Ns
  name : Str
  attrs : List (Str × Str)
  kids : List (DNode L)

/-- The state of the tree construction: the stack of open elements (top first) and whether a line
    feed is to be ignored (after a `pre` start tag) (sec-annex-d-ssr-parse). -/
structure BSt (L : Type) where
  stack : List (Frame L)
  skip : Bool

/-- The element of a closed frame (sec-annex-d-ssr-parse). -/
def Frame.close {L : Type} (fr : Frame L) : DNode L :=
  .element fr.ns fr.name fr.attrs [] fr.kids.reverse

/-- Appends a node to the current node (sec-annex-d-ssr-parse). -/
def addKid {L : Type} (n : DNode L) : List (Frame L) → List (Frame L)
  | [] => []
  | fr :: rest => { fr with kids := n :: fr.kids } :: rest

/-- Appends a character to the current node: to its last child if that is a text node, to a new
    text node otherwise (sec-annex-d-ssr-parse). -/
def addChar {L : Type} (c : Char) : List (Frame L) → List (Frame L)
  | [] => []
  | fr :: rest =>
    match fr.kids with
    | .text t :: ks => { fr with kids := .text (t ++ [c]) :: ks } :: rest
    | ks => { fr with kids := .text [c] :: ks } :: rest

/-- Pops elements up to and including the topmost element named `n` (an end tag whose element
    is open, the "any other end tag" steps of
    [HTML, in body](https://html.spec.whatwg.org/multipage/parsing.html#parsing-main-inbody),
    sec-annex-d-ssr-parse). -/
def closeUntil {L : Type} (n : Str) : List (Frame L) → List (Frame L)
  | fr :: p :: rest =>
    let p' := { p with kids := fr.close :: p.kids }
    if fr.name = n then p' :: rest else closeUntil n (p' :: rest)
  | s => s
termination_by s => s.length

/-- Closes the current node (sec-annex-d-ssr-parse). -/
def closeTop {L : Type} : List (Frame L) → List (Frame L)
  | fr :: p :: rest => { p with kids := fr.close :: p.kids } :: rest
  | s => s

/-- Closes the elements of foreign content up to an element whose content is HTML content, for a
    start tag that ends foreign content
    ([HTML, parsing tokens in foreign content](https://html.spec.whatwg.org/multipage/parsing.html#parsing-main-inforeign))
    (sec-annex-d-ssr-parse). -/
def popForeign {L : Type} : List (Frame L) → List (Frame L)
  | fr :: p :: rest =>
    if htmlMode fr.ns fr.name then fr :: p :: rest
    else popForeign ({ p with kids := fr.close :: p.kids } :: rest)
  | s => s
termination_by s => s.length

/-- A start tag processed with the rules of HTML content (sec-annex-d-ssr-parse, after
    [HTML, in body](https://html.spec.whatwg.org/multipage/parsing.html#parsing-main-inbody)):
    `svg` and `math` start an SVG or MathML element (ns.element), a void element of the parser
    (`isParserVoid`) is inserted, another start tag pushes an HTML element, and a `pre` start tag
    makes the parser ignore a following line feed (markup.whitespace.pre-newline). -/
def startHtml {L : Type} (stk : List (Frame L)) (n : Str) (as : List (Str × Str)) : BSt L :=
  if n = svgName then { stack := ⟨.svg, n, as, []⟩ :: stk, skip := false }
  else if n = mathName then { stack := ⟨.mathml, n, as, []⟩ :: stk, skip := false }
  else if isParserVoid n then { stack := addKid (.element .html n as [] []) stk, skip := false }
  else { stack := ⟨.html, n, as, []⟩ :: stk, skip := n == preName }

/-- One token of the tree construction (sec-annex-d-ssr-parse, after
    [HTML, in body](https://html.spec.whatwg.org/multipage/parsing.html#parsing-main-inbody) and
    [HTML, parsing tokens in foreign content](https://html.spec.whatwg.org/multipage/parsing.html#parsing-main-inforeign)).
    The current node decides which rules apply (`htmlMode`): in HTML content a character is
    appended, except U+0000 and a line feed right after a `pre` start tag, and a start tag is
    processed by `startHtml`; in foreign content U+0000 becomes U+FFFD, a start tag of
    `breakoutNames` closes the foreign elements and is processed as HTML content, and any other
    start tag pushes an element of the namespace of the current node, with the SVG name case of
    `adjustSvgTag`. A comment is inserted. An end tag pops the current node when it is an element
    of SVG or MathML whose lowercased name is the tag name; otherwise it pops up to the open element
    of that name, or is ignored. -/
def feed1 {L : Type} (st : BSt L) : Token → BSt L
  | .char c =>
    match st.stack with
    | fr :: _ =>
      if htmlMode fr.ns fr.name then
        if st.skip && c == '\n' then { st with skip := false }
        else if c = '\x00' then { st with skip := false }
        else { stack := addChar c st.stack, skip := false }
      else { stack := addChar (if c = '\x00' then replacementChar else c) st.stack, skip := false }
    | [] => { st with skip := false }
  | .comment d => { stack := addKid (.comment d) st.stack, skip := false }
  | .startTag n as _ =>
    match st.stack with
    | fr :: _ =>
      if htmlMode fr.ns fr.name then startHtml st.stack n as
      else if breakoutNames.contains n then startHtml (popForeign st.stack) n as
      else
        { stack := ⟨fr.ns, (if fr.ns = .svg then adjustSvgTag n else n), as, []⟩ :: st.stack,
          skip := false }
    | [] => { st with skip := false }
  | .endTag n =>
    match st.stack with
    | fr :: _ :: _ =>
      if fr.ns ≠ .html ∧ lowerS fr.name = n then { stack := closeTop st.stack, skip := false }
      else
        { stack := if st.stack.dropLast.any (fun fr => fr.name == n) then closeUntil n st.stack
                   else st.stack,
          skip := false }
    | _ => { st with skip := false }

/-- The tree construction of a list of tokens (sec-annex-d-ssr-parse). -/
def feed {L : Type} (st : BSt L) (ts : List Token) : BSt L := ts.foldl feed1 st

/-- Closes every open element and returns the children of the context (sec-annex-d-ssr-parse). -/
def closeAll {L : Type} : List (Frame L) → List (DNode L)
  | [] => []
  | [fr] => fr.kids.reverse
  | fr :: p :: rest => closeAll ({ p with kids := fr.close :: p.kids } :: rest)
termination_by s => s.length

/-- The parsing model (sec-annex-d-ssr-parse): the nodes that parsing `s` as the content of an
    element of the HTML namespace yields. Listeners are never produced. -/
def parseHtml {L : Type} (s : Str) : List (DNode L) :=
  closeAll (feed ⟨[⟨.html, [], [], []⟩], false⟩ (run .data (normNL s))).stack

end SvelteSSR
