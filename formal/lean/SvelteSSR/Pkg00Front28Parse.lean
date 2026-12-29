/-
  Annex D.7 (SvelteSSR), work package 00-front-28: the HTML parser for the server output of whole components
  (conformance.profile.hydration, conformance.runtime.client).

  `parseHtml` of this library has no implied end tags. `parseIn` is the parser of the HTML standard for fragments
  ([HTML, parsing](https://html.spec.whatwg.org/multipage/parsing.html)): the tokenizer of `parseHtml` with the RCDATA states, and
  the tree construction with

  * implied end tags and the scopes (`p`, `li`, `dd`, `dt`, headings, `button`, `option`, ruby elements);
  * the list of active formatting elements with its markers, its reconstruction and the adoption agency algorithm;
  * the insertion modes of tables, rows, cells, captions, column groups and `select`, with foster parenting;
  * the form element pointer, and foreign content with the integration points of SVG and MathML.

  The tokenizer and the tree construction run together, since a start tag switches the tokenizer only when the tree construction
  inserts an HTML element for it: `<title>` and `<style>` in an SVG element have ordinary content.

  All of the tokenizer of the standard is here: the steps of `step` where they are those of the standard, and `unusual` where they are not
  (`leaves`): all named and numeric character references, DOCTYPE, CDATA sections, `plaintext`, the script data escape states, `--!>`,
  end tags with white space or attributes in raw text. `template` elements have their insertion modes; their content is given as children.
  An element that the rules take from the middle of the open elements (a `form` whose end tag comes too early, an `a` around an
  integration point) is closed with the element in it (`Fr.wr`, `removeFr`).

  What is left out: `noscript` is parsed as without scripting; `frameset` and `frame` are ignored, as in every fragment whose context is
  another element. In `select` the rules are those of before the change of the standard for customizable `select` elements, which jsdom has.
  The insertion mode is a function of the stack of open elements and of the mode of the innermost `template` (`modeT`): it is always the one
  that resetting it would give.
-/
import SvelteSSR.Pkg00Front31Refs

namespace SvelteSSR.Pkg00Front28

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front31Refs

set_option autoImplicit false

/-! ## Names -/

/-- An element as the rules see it: its namespace and its name. -/
abbrev Key := Ns × Str

/-- Names as lists of code points. -/
def names (ns : List String) : List Str := ns.map String.toList

/-- The name is one of the list. -/
def isIn (n : Str) (ns : List String) : Bool := (names ns).contains n

/-- An HTML element with the name. -/
def isH (n : String) (k : Key) : Bool := decide (k.1 = .html) && decide (k.2 = n.toList)

/-- An HTML element with one of the names. -/
def oneOf (ns : List String) (k : Key) : Bool := decide (k.1 = .html) && isIn k.2 ns

/-- The names of the heading elements. -/
def headings : List String := ["h1", "h2", "h3", "h4", "h5", "h6"]

/-- What a start tag does in the insertion mode "in body", by its name. -/
inductive Cls where
  /-- closes a `p` element, then an ordinary element -/
  | block
  /-- `block`, and it closes a heading that is the current node -/
  | heading
  /-- `block`, and a line feed after the start tag is ignored: `pre`, `listing` -/
  | pre
  | form | li | dd | button | a | nobr | table | select | textarea
  /-- the other formatting elements -/
  | fmt
  /-- `applet`, `marquee`, `object`: they put a marker into the list of active formatting elements -/
  | obj
  /-- a void element -/
  | void
  /-- a void element before which the formatting elements are not reconstructed: `param`, `source`, `track` and the metadata -/
  | voidN
  | hr
  /-- raw text elements: `style`, `script`, `noframes` -/
  | raw
  /-- `iframe`, `noembed` -/
  | iframe
  | xmp
  | title
  | option
  /-- `rb`, `rtc` -/
  | rb
  /-- `rt`, `rp` -/
  | rt
  | svg | math
  /-- `plaintext`: all that follows is text -/
  | plain
  | tmpl
  /-- ignored in the body: `td`, `body` and others -/
  | none
  /-- an ordinary element -/
  | other
deriving DecidableEq, Repr, Inhabited

/-- The names of each class; the others are `other`. -/
def clsTable : List (List String × Cls) :=
  [(["address", "article", "aside", "blockquote", "center", "details", "dialog", "dir", "div", "dl", "fieldset", "figcaption", "figure",
     "footer", "header", "hgroup", "main", "menu", "nav", "ol", "p", "search", "section", "summary", "ul"], .block),
   (headings, .heading), (["pre", "listing"], .pre), (["form"], .form), (["li"], .li), (["dd", "dt"], .dd), (["button"], .button),
   (["a"], .a), (["nobr"], .nobr), (["table"], .table), (["select"], .select), (["textarea"], .textarea),
   (["b", "big", "code", "em", "font", "i", "s", "small", "strike", "strong", "tt", "u"], .fmt), (["applet", "marquee", "object"], .obj),
   (["area", "br", "embed", "img", "keygen", "wbr", "input"], .void),
   (["param", "source", "track", "base", "basefont", "bgsound", "link", "meta"], .voidN), (["hr"], .hr),
   (["style", "script", "noframes"], .raw), (["iframe", "noembed"], .iframe), (["xmp"], .xmp), (["title"], .title),
   (["plaintext"], .plain), (["template"], .tmpl),
   (["optgroup", "option"], .option), (["rb", "rtc"], .rb), (["rt", "rp"], .rt), (["svg"], .svg), (["math"], .math),
   (["html", "head", "body", "frame", "frameset", "caption", "col", "colgroup", "tbody", "td", "tfoot", "th", "thead", "tr"], .none)]

/-- The class of a start tag. -/
def clsOf (n : Str) : Cls := ((clsTable.find? fun e => isIn n e.1).map (·.2)).getD .other

/-- The special elements ([HTML, special](https://html.spec.whatwg.org/multipage/parsing.html#special)). -/
def isSpecial (k : Key) : Bool :=
  oneOf ["address", "applet", "area", "article", "aside", "base", "basefont", "bgsound", "blockquote", "body", "br", "button", "caption",
    "center", "col", "colgroup", "dd", "details", "dir", "div", "dl", "dt", "embed", "fieldset", "figcaption", "figure", "footer", "form",
    "frame", "frameset", "h1", "h2", "h3", "h4", "h5", "h6", "head", "header", "hgroup", "hr", "html", "iframe", "img", "input",
    "keygen", "li", "link", "listing", "main", "marquee", "menu", "meta", "nav", "noembed", "noframes", "noscript", "object", "ol", "p",
    "param", "plaintext", "pre", "script", "search", "section", "select", "source", "style", "summary", "table", "tbody", "td", "template",
    "textarea", "tfoot", "th", "thead", "title", "tr", "track", "ul", "wbr", "xmp"] k ||
  (decide (k.1 = .svg) && isIn k.2 ["foreignObject", "desc", "title"]) ||
  (decide (k.1 = .mathml) && isIn k.2 ["mi", "mo", "mn", "ms", "mtext", "annotation-xml"])

/-! ## Scopes -/

/-- The first of the elements for which one of the conditions holds has the first one. -/
def scan (target stop : Key → Bool) : List Key → Bool
  | [] => false
  | k :: ks => if target k then true else if stop k then false else scan target stop ks

/-- Where the scope of an element ends (https://html.spec.whatwg.org/multipage/parsing.html#has-an-element-in-scope). -/
def ends (k : Key) : Bool :=
  oneOf ["applet", "caption", "html", "table", "td", "th", "marquee", "object", "select", "template"] k ||
  (decide (k.1 = .svg) && isIn k.2 ["foreignObject", "desc", "title"]) ||
  (decide (k.1 = .mathml) && isIn k.2 ["mi", "mo", "mn", "ms", "mtext", "annotation-xml"])

/-- Button scope and list item scope. -/
def endsB (k : Key) : Bool := ends k || isH "button" k
def endsL (k : Key) : Bool := ends k || oneOf ["ol", "ul"] k
/-- Table scope. -/
def endsT (k : Key) : Bool := oneOf ["html", "table", "template"] k
/-- Select scope: all but `optgroup` and `option`. -/
def endsS (k : Key) : Bool := !oneOf ["optgroup", "option"] k
/-- Where the search of a `li`, `dd` or `dt` start tag for an element to close ends. -/
def endsLi (k : Key) : Bool := isSpecial k && !oneOf ["address", "div", "p"] k

/-! ## Insertion modes -/

/-- The insertion modes. -/
inductive Mode where
  | body | table | caption | colgroup | tbody | row | cell | select | selectT
  /-- "in template" -/
  | tmpl
deriving DecidableEq, Repr, Inhabited

/-- The insertion mode for the open elements, the innermost first; the last one is the context element of the fragment
    (https://html.spec.whatwg.org/multipage/parsing.html#reset-the-insertion-mode-appropriately); `t` is that of the innermost `template` element. -/
def modeT (t : Mode) : List Key → Mode
  | [] => .body
  | [k] =>
    if oneOf ["template"] k then t else if oneOf ["tr"] k then .row else if oneOf ["tbody", "thead", "tfoot"] k then .tbody else if oneOf ["caption"] k then .caption
    else if oneOf ["colgroup"] k then .colgroup else if oneOf ["table"] k then .table else if oneOf ["select"] k then .select else .body
  | k :: ks =>
    if oneOf ["select"] k then (match modeT t ks with | .table | .caption | .tbody | .row | .cell => .selectT | _ => .select)
    else if oneOf ["td", "th"] k then .cell else if oneOf ["tr"] k then .row else if oneOf ["tbody", "thead", "tfoot"] k then .tbody
    else if oneOf ["caption"] k then .caption else if oneOf ["colgroup"] k then .colgroup else if oneOf ["table"] k then .table
    else if oneOf ["template"] k then t else modeT t ks

/-- The insertion mode without a `template` element. -/
def modeOf (ks : List Key) : Mode := modeT .body ks

/-- Whether a start tag with the name `n`, and with `n = none` a character, in the current node `k` with the attributes `as` is processed as
    HTML content (https://html.spec.whatwg.org/multipage/parsing.html#tree-construction-dispatcher). -/
def asHtml (k : Key) (as : List (Str × Str)) (n : Option Str) : Bool :=
  match k.1 with
  | .html => true
  | .svg => isIn k.2 ["foreignObject", "desc", "title"]
  | .mathml =>
    (isIn k.2 ["mi", "mo", "mn", "ms", "mtext"] && n != some "mglyph".toList && n != some "malignmark".toList) ||
    (decide (k.2 = "annotation-xml".toList) && (n == some "svg".toList ||
      as.any fun a => a.1 = "encoding".toList && isIn (lowerS a.2) ["text/html", "application/xhtml+xml"]))

/-! ## The state -/

/-- An open element: `id` is its number, `fo` that it was inserted before the table around it (foster parenting), `kids` its children, the
    last one first. `wr` are elements around it that are not open any more, although it is: they end with it, the inner one first. `aft`
    are nodes after it in the node around it, the last one first: what a table without a `table` element, in a `template` or in a fragment whose
    context is a part of a table, does not take. -/
structure Fr where
  id : Nat
  ns : Ns
  name : Str
  attrs : List (Str × Str)
  kids : List (DNode Unit)
  fo : Bool := false
  wr : List (Ns × Str × List (Str × Str) × List (DNode Unit)) := []
  aft : List (DNode Unit) := []

/-- The element of a frame as the rules see it. -/
def Fr.key (f : Fr) : Key := (f.ns, f.name)

/-- An entry of the list of active formatting elements: a marker, or an element with its number and its token. -/
inductive Ent where
  | mark
  | fmt (id : Nat) (name : Str) (attrs : List (Str × Str))
deriving DecidableEq, Repr

/-- The state of the tree construction: the open elements and the list of active formatting elements, the last one first, the number
    of the next element, the form element pointer, the characters of a table that wait, and the modes of the `template` elements, the
    innermost first. -/
structure TB where
  stk : List Fr
  afl : List Ent := []
  next : Nat := 0
  form : Option Nat := none
  pend : Str := []
  tms : List Mode := []

/-- The open elements as the rules see them. -/
def TB.keys (b : TB) : List Key := b.stk.map Fr.key

/-- The open elements without the context. -/
def TB.opens (b : TB) : List Key := b.keys.dropLast

/-- The insertion mode. -/
def TB.mode (b : TB) : Mode := modeT (b.tms.head?.getD .body) b.keys

/-- A `template` element is open. -/
def TB.inTmpl (b : TB) : Bool := b.opens.any (isH "template")

/-- The current node. -/
def TB.cur (b : TB) : Key := b.keys.head?.getD (.html, [])

/-- A node in elements that end with it. -/
def wrapped (n : DNode Unit) (wr : List (Ns × Str × List (Str × Str) × List (DNode Unit))) : DNode Unit :=
  wr.foldl (fun x w => .element w.1 w.2.1 w.2.2.1 [] (x :: w.2.2.2).reverse) n

/-- The element of a frame whose content is complete, with those that end with it. -/
def Fr.node (f : Fr) : DNode Unit := wrapped (.element f.ns f.name f.attrs [] f.kids.reverse) f.wr

/-- Adds a node to the current node. -/
def addTo (n : DNode Unit) : List Fr → List Fr
  | [] => []
  | f :: fs => { f with kids := n :: f.kids } :: fs

/-- Adds a character to the current node, to its last child if that is a text. -/
def addCh (c : Char) : List Fr → List Fr
  | [] => []
  | f :: fs => match f.kids with
    | .text t :: ks => { f with kids := .text (t ++ [c]) :: ks } :: fs
    | ks => { f with kids := .text [c] :: ks } :: fs

/-- Does `g` at the element that gets what a table does not take (foster parenting): the one around the last table, before the table; or,
    without a table, the innermost `template` element or the context, at its end. -/
def foster (g : List Fr → List Fr) : List Fr → List Fr
  | [] => []
  | [f] => g [f]
  | f :: p :: fs =>
    let on := fun (l : List (DNode Unit)) => ((g [{ f with kids := l }]).head?.map Fr.kids).getD []
    if isH "table" f.key then match f.wr with
      | [] => f :: g (p :: fs)
      | w :: ws => { f with wr := (w.1, w.2.1, w.2.2.1, on w.2.2.2) :: ws } :: p :: fs
    else if fs.isEmpty || isH "template" p.key then { f with aft := on f.aft } :: p :: fs
    else f :: foster g (p :: fs)

/-- Adds nodes, the last one first, to the current node. -/
def addAft (l : List (DNode Unit)) : List Fr → List Fr
  | [] => []
  | f :: fs => { f with kids := l ++ f.kids } :: fs

/-- Closes the current node. The context stays. -/
def pop : List Fr → List Fr
  | f :: p :: fs => addAft f.aft (if f.fo then foster (addTo f.node) (p :: fs) else addTo f.node (p :: fs))
  | s => s

/-- Closes `n` elements. -/
def popN : Nat → List Fr → List Fr
  | 0, s => s
  | n + 1, s => popN n (pop s)

/-- Takes the element with the number `i` from the open elements. If it is not the current node, it ends with the element in it. -/
def removeFr (i : Nat) : List Fr → List Fr
  | g :: f :: fs =>
    if g.id = i then Pkg00Front28.pop (g :: f :: fs)
    else if f.id = i && !fs.isEmpty then { g with wr := g.wr ++ (f.ns, f.name, f.attrs, f.kids) :: f.wr, fo := f.fo, aft := f.aft } :: fs
    else g :: removeFr i (f :: fs)
  | s => s

/-- Closes the elements up to and including the first one with the property, if there is one. -/
def TB.popTo (q : Key → Bool) (b : TB) : TB :=
  match b.opens.findIdx? q with
  | some i => { b with stk := popN (i + 1) b.stk }
  | none => b

/-- Closes the elements before the first one with the property (or before the context). -/
def TB.popUp (q : Key → Bool) (b : TB) : TB := { b with stk := popN (b.opens.takeWhile (!q ·)).length b.stk }

/-- Closes the current node. -/
def TB.pop (b : TB) : TB := { b with stk := Pkg00Front28.pop b.stk }

/-- Generates implied end tags, except for the name `ex`. -/
def TB.implied (ex : Str) (b : TB) : TB :=
  b.popUp fun k => !oneOf ["dd", "dt", "li", "optgroup", "option", "p", "rb", "rp", "rt", "rtc"] k || k.2 = ex

/-- Closes an element that the rules name, with implied end tags before. -/
def TB.shut (n : Str) (b : TB) : TB := (b.implied n).popTo fun k => k.1 = .html && k.2 = n

/-- An element of a table that takes no text. -/
def tabular (k : Key) : Bool := oneOf ["table", "tbody", "tfoot", "thead", "tr"] k

/-- Inserts an element (https://html.spec.whatwg.org/multipage/parsing.html#insert-a-foreign-element); with `fo` foster parenting is
    enabled. -/
def TB.push (fo : Bool) (ns : Ns) (n : Str) (as : List (Str × Str)) (b : TB) : TB :=
  { b with stk := ⟨b.next, ns, n, as, [], fo && tabular b.cur, [], []⟩ :: b.stk, next := b.next + 1 }

/-- Inserts a node without content. -/
def TB.leaf (fo : Bool) (n : DNode Unit) (b : TB) : TB :=
  { b with stk := if fo && tabular b.cur then foster (addTo n) b.stk else addTo n b.stk }

/-! ## The list of active formatting elements -/

/-- The entries after the last marker. -/
def recent (l : List Ent) : List Ent := l.takeWhile (· != .mark)

/-- Clears the list up to the last marker. -/
def clearMark (l : List Ent) : List Ent := (l.dropWhile (· != .mark)).tail

/-- The entry is for an element with this name. -/
def Ent.named (n : Str) : Ent → Bool
  | .mark => false
  | .fmt _ m _ => m = n

/-- The entry is for the element with this number. -/
def Ent.isId (i : Nat) : Ent → Bool
  | .mark => false
  | .fmt j _ _ => j = i

/-- Adds the current node to the list; of four elements with the same name and attributes the first one goes. -/
def TB.active (b : TB) : TB :=
  match b.stk with
  | [] => b
  | f :: _ =>
    let same : Ent → Bool := fun e => match e with
      | .mark => false
      | .fmt _ n as => decide (n = f.name) && decide (as = f.attrs)
    let old := (recent b.afl).filter same
    let afl := if old.length < 3 then b.afl else match old.getLast? with
      | some e => b.afl.erase e
      | none => b.afl
    { b with afl := .fmt f.id f.name f.attrs :: afl }

/-- The entry needs no reconstruction: it is a marker, or its element is open. -/
def TB.held (b : TB) : Ent → Bool
  | .mark => true
  | .fmt i _ _ => b.stk.any (·.id = i)

/-- Creates the elements of the entries again, the oldest one first. -/
def TB.again (fo : Bool) : List Ent → TB → List Ent × TB
  | [], b => ([], b)
  | .mark :: es, b => let r := TB.again fo es b; (.mark :: r.1, r.2)
  | .fmt _ n as :: es, b =>
    let r := TB.again fo es b
    (.fmt r.2.next n as :: r.1, r.2.push fo .html n as)

/-- Reconstructs the active formatting elements. -/
def TB.recon (fo : Bool) (b : TB) : TB :=
  let new := b.afl.takeWhile (!b.held ·)
  let r := TB.again fo new b
  { r.2 with afl := r.1 ++ b.afl.drop new.length }

/-! ## The adoption agency algorithm -/

/-- The steps of an end tag without rules of its own (https://html.spec.whatwg.org/multipage/parsing.html#parsing-main-inbody). -/
def TB.anyEnd (n : Str) (b : TB) : TB :=
  if scan (fun k => k.1 = .html && k.2 = n) isSpecial b.opens then b.shut n else b

/-- The inner loop: the elements between the furthest block and the formatting element, the inner one first. The result are the
    elements that replace them, the entries and the next number. -/
def inner : Nat → List Fr → List Ent → Nat → List Fr × List Ent × Nat
  | _, [], l, n => ([], l, n)
  | c, f :: fs, l, n =>
    if l.any (·.isId f.id) && decide (c ≤ 3) then
      let r := inner (c + 1) fs (l.map fun e => if e.isId f.id then .fmt n f.name f.attrs else e) (n + 1)
      ({ f with id := n, kids := [], fo := false, wr := [] } :: r.1, r.2)
    else inner (c + 1) fs (l.filter (!·.isId f.id)) n

/-- Closes the elements of a list, each in the next one. -/
def closeIn : Option (DNode Unit) → List Fr → Option (DNode Unit)
  | n, [] => n
  | n, f :: fs => closeIn (some (match n with | some n => Fr.node { f with kids := n :: f.kids } | none => f.node)) fs

/-- The adoption agency algorithm for the end tag `n`; the first argument bounds the outer loop. -/
def adoption (n : Str) : Nat → TB → TB
  | 0, b => b
  | k + 1, b =>
    match (recent b.afl).find? (·.named n) with
    | none => b.anyEnd n
    | some (.mark) => b
    | some (.fmt i m as) =>
      match b.stk.dropLast.findIdx? (·.id = i) with
      | none => { b with afl := b.afl.filter (!·.isId i) }
      | some j =>
        let ups := b.stk.take j
        if (ups.map Fr.key).any ends then b
        else match ups.reverse.findIdx? (isSpecial ·.key) with
          | none => { b with stk := popN (j + 1) b.stk, afl := b.afl.filter (!·.isId i) }
          | some h =>
            -- the frames above the furthest block, the block, those between it and the formatting element, that element, the others
            let tops := ups.take (j - 1 - h)
            let rest := b.stk.drop (j + 1)
            match ups.drop (j - 1 - h), b.stk[j]? with
            | f :: mids, some fe =>
              let r := inner 1 mids b.afl b.next
              let clone : Fr := ⟨r.2.2, .html, m, as, f.kids, false, [], []⟩
              -- what ended with the block stays where the block was
              let left := match f.wr with
                | [] => none
                | w :: ws => some (wrapped (.element w.1 w.2.1 w.2.2.1 [] w.2.2.2.reverse) ws)
              let e : Ent := .fmt r.2.2 m as
              let l := match r.1 with
                | g :: _ => r.2.1.flatMap fun x => if x.isId g.id then [e, x] else if x.isId i then [] else [x]
                | [] => r.2.1.map fun x => if x.isId i then e else x
              let foP := match rest with | p :: _ => tabular p.key | [] => false
              let chain := match (({ f with kids := [], fo := false, wr := [] } : Fr) :: r.1).reverse with
                | g :: gs => ({ g with fo := foP } :: gs).reverse
                | [] => []
              let below := match closeIn left (mids ++ [{ fe with fo := false }]) with
                | some x => if fe.fo then foster (addTo x) rest else addTo x rest
                | none => rest
              adoption n k { b with stk := tops ++ clone :: chain ++ below, afl := l, next := r.2.2 + 1 }
            | _, _ => b

/-- The adoption agency algorithm (https://html.spec.whatwg.org/multipage/parsing.html#adoption-agency-algorithm). -/
def TB.adopt (n : Str) (b : TB) : TB :=
  match b.stk with
  | f :: _ :: _ => if f.ns = .html && f.name = n && !b.afl.any (·.isId f.id) then b.pop else adoption n 8 b
  | _ => adoption n 8 b

/-! ## Start tags -/

/-- Closes a `p` element in button scope. -/
def TB.shutP (b : TB) : TB := if scan (isH "p") endsB b.opens then b.shut "p".toList else b

/-- The name as an element of SVG (https://html.spec.whatwg.org/multipage/parsing.html#parsing-main-inforeign). -/
def adjTag (ns : Ns) (n : Str) : Str := if ns = .svg then adjustSvgTag n else n

/-- The names of the SVG attributes whose case the parser restores (https://html.spec.whatwg.org/multipage/parsing.html#adjust-svg-attributes). -/
def svgAttrs : List String :=
  ["attributeName", "attributeType", "baseFrequency", "baseProfile", "calcMode", "clipPathUnits", "diffuseConstant", "edgeMode",
   "filterUnits", "glyphRef", "gradientTransform", "gradientUnits", "kernelMatrix", "kernelUnitLength", "keyPoints", "keySplines",
   "keyTimes", "lengthAdjust", "limitingConeAngle", "markerHeight", "markerUnits", "markerWidth", "maskContentUnits", "maskUnits",
   "numOctaves", "pathLength", "patternContentUnits", "patternTransform", "patternUnits", "pointsAtX", "pointsAtY", "pointsAtZ",
   "preserveAlpha", "preserveAspectRatio", "primitiveUnits", "refX", "refY", "repeatCount", "repeatDur", "requiredExtensions",
   "requiredFeatures", "specularConstant", "specularExponent", "spreadMethod", "startOffset", "stdDeviation", "stitchTiles",
   "surfaceScale", "systemLanguage", "tableValues", "targetX", "targetY", "textLength", "viewBox", "viewTarget", "xChannelSelector",
   "yChannelSelector", "zoomAndPan"]

/-- The name of an attribute in a namespace. -/
def adjAttr (ns : Ns) (k : Str) : Str :=
  match ns with
  | .html => k
  | .svg => ((names svgAttrs).find? fun m => lowerS m = k).getD k
  | .mathml => if k = "definitionurl".toList then "definitionURL".toList else k

/-- The attributes of a tag in a namespace. -/
def adjAttrs (ns : Ns) (as : List (Str × Str)) : List (Str × Str) := as.map fun a => (adjAttr ns a.1, a.2)

/-- An SVG or MathML element. -/
def TB.foreign (fo : Bool) (ns : Ns) (n : Str) (as : List (Str × Str)) (sc : Bool) (b : TB) : TB :=
  let b := b.push fo ns (adjTag ns n) (adjAttrs ns as)
  if sc then b.pop else b

/-- An element without content. -/
def voidEl (n : Str) (as : List (Str × Str)) : DNode Unit := .element .html n as [] []

/-- A start tag in the insertion mode "in body". -/
def bodyStart (fo : Bool) (n : Str) (as : List (Str × Str)) (sc : Bool) (b : TB) : TB :=
  match clsOf n with
  | .block | .pre | .plain => b.shutP.push fo .html n as
  | .tmpl => { b.push fo .html n as with afl := .mark :: b.afl, tms := .tmpl :: b.tms }
  | .heading =>
    let b := b.shutP
    (if oneOf headings b.cur then b.pop else b).push fo .html n as
  | .form =>
    if b.form.isSome && !b.inTmpl then b
    else let b := b.shutP; { b.push fo .html n as with form := if b.inTmpl then b.form else some b.next }
  | .li => (if scan (isH "li") endsLi b.opens then b.shut n else b).shutP.push fo .html n as
  | .dd =>
    let b := if scan (oneOf ["dd", "dt"]) endsLi b.opens then
      (match b.opens.find? (oneOf ["dd", "dt"]) with | some k => b.shut k.2 | none => b) else b
    b.shutP.push fo .html n as
  | .button => ((if scan (isH "button") ends b.opens then b.shut n else b).recon fo).push fo .html n as
  | .a =>
    let b := match (recent b.afl).find? (·.named n) with
      | some (.fmt i _ _) =>
        let b := b.adopt n
        { b with afl := b.afl.filter (!·.isId i), stk := removeFr i b.stk }
      | _ => b
    ((b.recon fo).push fo .html n as).active
  | .nobr =>
    let b := b.recon fo
    let b := if scan (isH "nobr") ends b.opens then (b.adopt n).recon fo else b
    (b.push fo .html n as).active
  | .fmt => ((b.recon fo).push fo .html n as).active
  | .obj => let b := (b.recon fo).push fo .html n as; { b with afl := .mark :: b.afl }
  | .table => b.shutP.push fo .html n as
  | .void => (b.recon fo).leaf fo (voidEl n as)
  | .voidN => b.leaf fo (voidEl n as)
  | .hr => b.shutP.leaf fo (voidEl n as)
  | .raw | .title | .textarea => b.push fo .html n as
  | .iframe => b.push fo .html n as
  | .xmp => (b.shutP.recon fo).push fo .html n as
  | .select => (b.recon fo).push fo .html n as
  | .option => ((if isH "option" b.cur then b.pop else b).recon fo).push fo .html n as
  | .rb => (if scan (isH "ruby") ends b.opens then b.implied [] else b).push fo .html n as
  | .rt => (if scan (isH "ruby") ends b.opens then b.implied "rtc".toList else b).push fo .html n as
  | .svg => (b.recon fo).foreign fo .svg n as sc
  | .math => (b.recon fo).foreign fo .mathml n as sc
  | .none => b
  | .other => (b.recon fo).push fo .html n as

/-- What a rule does: it ends the processing of the token, or the token is processed again in the new state. -/
inductive Res where
  | done (b : TB)
  | again (b : TB)

/-- Puts a marker and inserts an element. -/
def TB.marked (n : Str) (as : List (Str × Str)) (b : TB) : TB :=
  { b.push false .html n as with afl := .mark :: b.afl }

/-- A start tag in the insertion mode "in table"; `b0` is the state for the rules of the body. -/
def tableStart (n : Str) (as : List (Str × Str)) (sc : Bool) (b : TB) : Res :=
  let up := b.popUp endsT
  if isIn n ["caption"] then .done (up.marked n as)
  else if isIn n ["colgroup", "tbody", "tfoot", "thead"] then .done (up.push false .html n as)
  else if isIn n ["col"] then .again (up.push false .html "colgroup".toList [])
  else if isIn n ["td", "th", "tr"] then .again (up.push false .html "tbody".toList [])
  else if isIn n ["table"] then
    if scan (isH "table") endsT b.opens then .again (b.popTo (isH "table")) else .done b
  else if isIn n ["style", "script", "template"] then .done (bodyStart false n as sc b)
  else if isIn n ["input"] && as.any (fun a => a.1 = "type".toList && lowerS a.2 = "hidden".toList) then .done (b.leaf false (voidEl n as))
  else if isIn n ["form"] then
    if b.form.isSome || b.inTmpl then .done b
    else let c := b.push false .html n as; .done { c.pop with form := some b.next }
  else .done (bodyStart true n as sc b)

/-- The start tags that end a cell or a caption. -/
def tableNames : List String := ["caption", "col", "colgroup", "tbody", "td", "tfoot", "th", "thead", "tr"]

/-- Closes a cell or a caption. -/
def TB.shutCell (q : Key → Bool) (b : TB) : TB :=
  let b := (b.implied []).popTo q
  { b with afl := clearMark b.afl }

/-- A start tag that is processed as HTML content. -/
def htmlStart (n : Str) (as : List (Str × Str)) (sc : Bool) (b : TB) : Res :=
  match b.mode with
  | .body => .done (bodyStart false n as sc b)
  | .table => tableStart n as sc b
  | .caption =>
    if isIn n tableNames then
      if scan (isH "caption") endsT b.opens then .again (b.shutCell (isH "caption")) else .done b
    else .done (bodyStart false n as sc b)
  | .cell =>
    if isIn n tableNames then
      if scan (oneOf ["td", "th"]) endsT b.opens then .again (b.shutCell (oneOf ["td", "th"])) else .done b
    else .done (bodyStart false n as sc b)
  | .colgroup =>
    if isIn n ["col"] then .done (b.leaf false (voidEl n as))
    else if isIn n ["template"] then .done (bodyStart false n as sc b)
    else if isH "colgroup" b.cur && !b.opens.isEmpty then .again b.pop else .done b
  | .tbody =>
    let up := b.popUp (oneOf ["tbody", "tfoot", "thead", "template"])
    if isIn n ["tr"] then .done (up.push false .html n as)
    else if isIn n ["td", "th"] then .again (up.push false .html "tr".toList [])
    else if isIn n ["caption", "col", "colgroup", "tbody", "tfoot", "thead"] then
      if scan (oneOf ["tbody", "tfoot", "thead"]) endsT b.opens then .again up.pop else .done b
    else tableStart n as sc b
  | .row =>
    let up := b.popUp (oneOf ["tr", "template"])
    if isIn n ["td", "th"] then .done (up.marked n as)
    else if isIn n ["caption", "col", "colgroup", "tbody", "tfoot", "thead", "tr"] then
      if scan (isH "tr") endsT b.opens then .again up.pop else .done b
    else tableStart n as sc b
  | .tmpl =>
    let set := fun (m : Mode) => Res.again { b with tms := m :: b.tms.tail }
    if isIn n ["base", "basefont", "bgsound", "link", "meta", "noframes", "script", "style", "template", "title"] then .done (bodyStart false n as sc b)
    else if isIn n ["caption", "colgroup", "tbody", "tfoot", "thead"] then set .table
    else if isIn n ["col"] then set .colgroup
    else if isIn n ["tr"] then set .tbody
    else if isIn n ["td", "th"] then set .row
    else set .body
  | .select | .selectT =>
    if b.mode = .selectT && isIn n ["caption", "table", "tbody", "tfoot", "thead", "tr", "td", "th"] then .again (b.popTo (isH "select"))
    else if isIn n ["option"] then .done ((if isH "option" b.cur then b.pop else b).push false .html n as)
    else if isIn n ["optgroup"] then
      let b := if isH "option" b.cur then b.pop else b
      .done ((if isH "optgroup" b.cur then b.pop else b).push false .html n as)
    else if isIn n ["hr"] then
      let b := if isH "option" b.cur then b.pop else b
      .done ((if isH "optgroup" b.cur then b.pop else b).leaf false (voidEl n as))
    else if isIn n ["select"] then .done (if scan (isH "select") endsS b.opens then b.popTo (isH "select") else b)
    else if isIn n ["input", "keygen", "textarea"] then
      if scan (isH "select") endsS b.opens then .again (b.popTo (isH "select")) else .done b
    else if isIn n ["script", "template"] then .done (bodyStart false n as sc b)
    else .done b

/-- Whether a start tag ends foreign content. -/
def breaksOut (n : Str) (as : List (Str × Str)) : Bool :=
  breakoutNames.contains n && (n != "font".toList || as.any fun a => isIn a.1 ["color", "face", "size"])

/-- A node in whose content HTML goes on. -/
def isPoint (k : Key) (as : List (Str × Str)) : Bool := asHtml k as none

/-- Closes the elements of foreign content up to HTML content. -/
def TB.toHtml (b : TB) : TB :=
  { b with stk := popN (b.stk.dropLast.takeWhile fun f => !isPoint f.key f.attrs).length b.stk }

/-- The attributes of the current node. -/
def TB.curAttrs (b : TB) : List (Str × Str) := (b.stk.head?.map Fr.attrs).getD []

/-- A start tag. The first argument bounds how often it is processed. -/
def start (n : Str) (as : List (Str × Str)) (sc : Bool) : Nat → TB → TB
  | 0, b => b
  | f + 1, b =>
    let r := if asHtml b.cur b.curAttrs (some n) then htmlStart n as sc b
      else if breaksOut n as then htmlStart n as sc b.toHtml
      else .done (b.foreign false b.cur.1 n as sc)
    match r with
    | .done b => b
    | .again b => start n as sc f b

/-! ## End tags -/

/-- The HTML elements whose content the tokenizer gives as text only. -/
def isTextOnly (k : Key) : Bool :=
  decide (k.1 = .html) && (match clsOf k.2 with | .raw | .iframe | .xmp | .title | .textarea => true | _ => false)

/-- The end tag of a `template` element. -/
def TB.endTmpl (b : TB) : TB :=
  if b.inTmpl then
    let b := b.popUp fun k => !oneOf ["caption", "colgroup", "dd", "dt", "li", "optgroup", "option", "p", "rb", "rp", "rt", "rtc", "tbody", "td",
      "tfoot", "th", "thead", "tr"] k
    let b := b.popTo (isH "template")
    { b with afl := clearMark b.afl, tms := b.tms.tail }
  else b

/-- The element with the number `i` is in scope. -/
def idScope (i : Nat) : List Fr → Bool
  | [] => false
  | f :: fs => f.id = i || (!ends f.key && idScope i fs)

/-- An end tag in the insertion mode "in body"; `fo` as in `TB.push`. -/
def bodyEnd (fo : Bool) (n : Str) (b : TB) : TB :=
  match clsOf n with
  | .block | .pre | .button =>
    if n = "p".toList then
      if scan (isH "p") endsB b.opens then b.shut n else b.leaf fo (voidEl n [])
    else if scan (fun k => k.1 = .html && k.2 = n) ends b.opens then b.shut n else b
  | .form =>
    if b.inTmpl then (if scan (isH "form") ends b.opens then b.shut n else b)
    else match b.form with
      | none => b
      | some i =>
        let b' := { b with form := none }
        if idScope i b.stk.dropLast then let c := b'.implied []; { c with stk := removeFr i c.stk } else b'
  | .tmpl => b.endTmpl
  | .li => if scan (isH "li") endsL b.opens then b.shut n else b
  | .dd => if scan (fun k => k.1 = .html && k.2 = n) ends b.opens then b.shut n else b
  | .heading => if scan (oneOf headings) ends b.opens then (b.implied []).popTo (oneOf headings) else b
  | .a | .nobr | .fmt => b.adopt n
  | .obj =>
    if scan (fun k => k.1 = .html && k.2 = n) ends b.opens then let b := b.shut n; { b with afl := clearMark b.afl } else b
  | .none => b
  | .void => if n = "br".toList then (b.recon fo).leaf fo (voidEl n []) else b.anyEnd n
  | _ => b.anyEnd n

/-- An end tag in the insertion mode "in table". -/
def tableEnd (n : Str) (b : TB) : TB :=
  if isIn n ["table"] then (if scan (isH "table") endsT b.opens then b.popTo (isH "table") else b)
  else if isIn n ["body", "caption", "col", "colgroup", "html", "tbody", "td", "tfoot", "th", "thead", "tr"] then b
  else bodyEnd true n b

/-- An end tag that is processed as HTML content. -/
def htmlEnd (n : Str) (b : TB) : Res :=
  match b.mode with
  | .body => .done (bodyEnd false n b)
  | .table => .done (tableEnd n b)
  | .caption =>
    if isIn n ["caption", "table"] then
      if scan (isH "caption") endsT b.opens then
        let c := b.shutCell (isH "caption")
        if isIn n ["table"] then .again c else .done c
      else .done b
    else if isIn n ["body", "col", "colgroup", "html", "tbody", "td", "tfoot", "th", "thead", "tr"] then .done b
    else .done (bodyEnd false n b)
  | .cell =>
    if isIn n ["td", "th"] then
      if scan (fun k => k.1 = .html && k.2 = n) endsT b.opens then .done (b.shutCell fun k => k.1 = .html && k.2 = n) else .done b
    else if isIn n ["body", "caption", "col", "colgroup", "html"] then .done b
    else if isIn n ["table", "tbody", "tfoot", "thead", "tr"] then
      if scan (fun k => k.1 = .html && k.2 = n) endsT b.opens then .again (b.shutCell (oneOf ["td", "th"])) else .done b
    else .done (bodyEnd false n b)
  | .colgroup =>
    if isIn n ["colgroup"] then .done (if isH "colgroup" b.cur then b.pop else b)
    else if isIn n ["col"] then .done b
    else if isIn n ["template"] then .done b.endTmpl
    else if isH "colgroup" b.cur && !b.opens.isEmpty then .again b.pop else .done b
  | .tbody =>
    let up := b.popUp (oneOf ["tbody", "tfoot", "thead", "template"])
    if isIn n ["tbody", "tfoot", "thead"] then
      .done (if scan (fun k => k.1 = .html && k.2 = n) endsT b.opens then up.pop else b)
    else if isIn n ["table"] then
      if scan (oneOf ["tbody", "tfoot", "thead"]) endsT b.opens then .again up.pop else .done b
    else .done (tableEnd n b)
  | .row =>
    let up := b.popUp (oneOf ["tr", "template"])
    if isIn n ["tr"] then .done (if scan (isH "tr") endsT b.opens then up.pop else b)
    else if isIn n ["table"] then
      if scan (isH "tr") endsT b.opens then .again up.pop else .done b
    else if isIn n ["tbody", "tfoot", "thead"] then
      if scan (fun k => k.1 = .html && k.2 = n) endsT b.opens && scan (isH "tr") endsT b.opens then .again up.pop else .done b
    else .done (tableEnd n b)
  | .tmpl => .done (if isIn n ["template"] then b.endTmpl else b)
  | .select | .selectT =>
    if b.mode = .selectT && isIn n ["caption", "table", "tbody", "tfoot", "thead", "tr", "td", "th"] then
      if scan (fun k => k.1 = .html && k.2 = n) endsT b.opens then .again (b.popTo (isH "select")) else .done b
    else if isIn n ["option"] then .done (if isH "option" b.cur then b.pop else b)
    else if isIn n ["optgroup"] then
      let b := if isH "option" b.cur && (b.opens.tail.head?.map (isH "optgroup")).getD false then b.pop else b
      .done (if isH "optgroup" b.cur then b.pop else b)
    else if isIn n ["select"] then .done (if scan (isH "select") endsS b.opens then b.popTo (isH "select") else b)
    else if isIn n ["template"] then .done b.endTmpl
    else .done b

/-- How many elements of foreign content an end tag closes, or none if HTML rules apply. -/
def foreignEnd (n : Str) : Nat → List Fr → Option Nat
  | _, [] => none
  | i, f :: fs => if f.ns = .html then none else if lowerS f.name = n then some (i + 1) else foreignEnd n (i + 1) fs

/-- An end tag. The first argument bounds how often it is processed. -/
def finish (n : Str) : Nat → TB → TB
  | 0, b => b
  | f + 1, b =>
    let r := if isTextOnly b.cur then .done b.pop
      else if b.cur.1 = .html then htmlEnd n b
      else if isIn n ["p", "br"] then htmlEnd n b.toHtml
      else match foreignEnd n 0 b.stk.dropLast with
        | some i => .done { b with stk := popN i b.stk }
        | none => if b.stk.dropLast.all (·.ns ≠ .html) then .done b else htmlEnd n b
    match r with
    | .done b => b
    | .again b => finish n f b

/-! ## Characters and comments -/

/-- A character in the mode `m`, with the rules of "in body". -/
def textIn (m : Mode) (c : Char) (b : TB) : TB :=
  let fo := m = .table || m = .tbody || m = .row
  let b := b.recon fo
  { b with stk := if fo && tabular b.cur then foster (addCh c) b.stk else addCh c b.stk }

/-- A character that is no text of a table. -/
def putChar (c : Char) (b : TB) : TB :=
  if isTextOnly b.cur then { b with stk := addCh c b.stk }
  else if !asHtml b.cur b.curAttrs none then { b with stk := addCh (if c = '\x00' then replacementChar else c) b.stk }
  else if c = '\x00' then b
  else match b.mode with
    | .select | .selectT => { b with stk := addCh c b.stk }
    | .colgroup =>
      if isWS c then { b with stk := addCh c b.stk }
      else if isH "colgroup" b.cur && !b.opens.isEmpty then
        let b := b.pop
        if tabular b.cur && !b.opens.isEmpty then { b with pend := b.pend ++ [c] } else textIn b.mode c b
      else b
    | m => textIn m c b

/-- The characters that waited: white space stays in the table, other text goes before it with the white space
    (https://html.spec.whatwg.org/multipage/parsing.html#parsing-main-intabletext). -/
def TB.flush (b : TB) : TB :=
  match b.pend with
  | [] => b
  | s => if s.all isWS then { b with stk := s.foldl (fun k c => addCh c k) b.stk, pend := [] }
    else s.foldl (fun b c => putChar c b) { b with pend := [] }

/-- A character. In a table it waits for the next token. -/
def char (c : Char) (b : TB) : TB :=
  if tabular b.cur && !b.opens.isEmpty && !(b.mode = .select) && !(b.mode = .selectT) then (if c = '\x00' then b else { b with pend := b.pend ++ [c] })
  else putChar c b

/-- One token. A token is processed at most once for each open element, and twice more. -/
def feedT (b : TB) : Token → TB
  | .char c => char c b
  | .comment d => let b := b.flush; { b with stk := addTo (.comment d) b.stk }
  | .startTag n as sc => let b := b.flush; let n := if n = "image".toList && asHtml b.cur b.curAttrs (some n) then "img".toList else n; start n as sc (b.stk.length + 3) b
  | .endTag n => let b := b.flush; finish n (b.stk.length + 3) b

/-! ## The tokenizer -/

/-- The states of the content of a `script` element after `<!--`
    (https://html.spec.whatwg.org/multipage/parsing.html#script-data-escape-start-state). -/
inductive Scr where
  /-- escape start (0) and escape start dash (1) -/
  | start (k : Nat)
  /-- escaped, after 0, 1 or 2 hyphens -/
  | esc (k : Nat)
  /-- escaped, after `<`; `two`: double escaped -/
  | lt (two : Bool)
  /-- the end tag of the element in escaped content -/
  | close (buf : Str)
  /-- double escape start (`two = false`) or end, with the name so far -/
  | name (two : Bool) (buf : Str)
  /-- double escaped, after 0, 1 or 2 hyphens -/
  | two (k : Nat)
deriving DecidableEq

/-- Where the text of a character reference goes: to a state of `St`, or to the RCDATA element `n`. -/
inductive Back where
  | ret (r : Ret)
  | rc (n : Str)
deriving DecidableEq

/-- The states of the tokenizer: those of `St`; `lf`: data, but a line feed at once is ignored; those of RCDATA, the content of
    `textarea` (whose first line feed is ignored) and `title`; and those of the standard that `St` does not have. -/
inductive Lx where
  | st (s : St)
  | lf
  | rcLf (n : Str)
  | rc (n : Str)
  | rcLt (n : Str)
  | rcEnd (n buf : Str)
  | rcRef (n buf : Str)
  /-- a character reference that is not one of `refs` -/
  | ref (b : Back) (buf : Str)
  /-- after `<!`, a part of `doctype` -/
  | decl (buf : Str)
  /-- after `<!`, a part of `[CDATA[` -/
  | decl2 (buf : Str)
  /-- a DOCTYPE, which is ignored in a fragment -/
  | doctype
  /-- a CDATA section, after 0, 1 or 2 closing brackets -/
  | cdata (k : Nat)
  /-- a comment after `--!` -/
  | comBang (d : Str)
  | plain
  | scr (s : Scr)
deriving DecidableEq

/-- Characters as tokens. -/
def chars (s : Str) : List Token := s.map .char

/-- U+0000 as the standard replaces it. -/
def noZero (c : Char) : Char := if c = '\x00' then replacementChar else c

/-- The RCDATA state (https://html.spec.whatwg.org/multipage/parsing.html#rcdata-state). -/
def rcStep (n : Str) (c : Char) : Lx × List Token :=
  if c = '&' then (.rcRef n [], []) else if c = '<' then (.rcLt n, [])
  else if c = '\x00' then (.rc n, [.char replacementChar]) else (.rc n, [.char c])

/-- A step of `St` as one of the tokenizer. -/
def ofSt (r : St × List Token) : Lx × List Token := (.st r.1, r.2)

/-- More text before a step. -/
def withText (s : Str) (r : Lx × List Token) : Lx × List Token := (r.1, chars s ++ r.2)

/-- A character reference: another character of it, or its end. -/
def refStep (b : Back) (buf : Str) (c : Char) : Lx × List Token :=
  if goesOn buf c then (.ref b (buf ++ [c]), [])
  else match b with
    | .ret r =>
      let attr := match r with | .data => false | .attr .. => true
      if c = ';' && !buf.isEmpty then let x := r.flush (refOut attr (buf ++ [c]) none); (.st x.1.toSt, x.2)
      else let x := r.flush (refOut attr buf (some c)); let y := x.1.step c; (.st y.1, x.2 ++ y.2)
    | .rc n =>
      if c = ';' && !buf.isEmpty then (.rc n, chars (refOut false (buf ++ [c]) none))
      else withText (refOut false buf (some c)) (rcStep n c)

/-- `buf` is a part of the start of `s`. -/
def partOf (buf : Str) (s : String) : Bool := buf.isPrefixOf s.toList

/-- A character after `<!` that starts no comment. `fo`: the current node is not an HTML element. -/
def declStep (fo : Bool) (buf : Str) (c : Char) : Lx × List Token :=
  let b := buf ++ [c]
  if lowerS b = "doctype".toList then (.doctype, [])
  else if partOf (lowerS b) "doctype" then (.decl b, [])
  else if b = "[CDATA[".toList && fo then (.cdata 0, [])
  else if partOf b "[CDATA[" && b.length < 7 then (.decl2 b, [])
  else if c = '>' then (.st .data, [.comment buf]) else (.st (.bogus (buf ++ [noZero c])), [])

/-- The end tag of the raw text element `n` whose name has just been read, before `c`, if `c` ends the name. -/
def rawClose (n : Str) (c : Char) : Option (Lx × List Token) :=
  if isWS c then some (.st (.beforeAttrName ⟨true, n, [], none⟩), [])
  else if c = '/' then some (.st (.selfClosing ⟨true, n, [], none⟩), [])
  else if c = '>' then some (.st .data, [.endTag n]) else none

/-- The name of `script` elements. -/
def scriptS : Str := "script".toList

/-- The script data escaped states. -/
def escStep (k : Nat) (c : Char) : Lx × List Token :=
  if c = '-' then (.scr (.esc (min 2 (k + 1))), [.char c])
  else if c = '<' then (.scr (.lt false), [])
  else if c = '>' && k = 2 then (.st (.raw scriptS), [.char c])
  else (.scr (.esc 0), [.char (noZero c)])

/-- The script data double escaped states. -/
def twoStep (k : Nat) (c : Char) : Lx × List Token :=
  if c = '-' then (.scr (.two (min 2 (k + 1))), [.char c])
  else if c = '<' then (.scr (.lt true), [.char c])
  else if c = '>' && k = 2 then (.st (.raw scriptS), [.char c])
  else (.scr (.two 0), [.char (noZero c)])

/-- The states of `Scr`. -/
def scrStep (s : Scr) (c : Char) : Lx × List Token :=
  match s with
  | .start k =>
    if c = '-' then (if k = 0 then .scr (.start 1) else .scr (.esc 2), [.char c]) else ofSt (stepRaw scriptS c)
  | .esc k => escStep k c
  | .lt false =>
    if c = '/' then (.scr (.close []), [])
    else if c.isAlpha then (.scr (.name false [lowerC c]), chars ['<', c])
    else withText ['<'] (escStep 0 c)
  | .close buf =>
    if c.isAlpha then (.scr (.close (buf ++ [c])), [])
    else match if lowerS buf = scriptS then rawClose scriptS c else none with
      | some r => r
      | none => withText ('<' :: '/' :: buf) (escStep 0 c)
  | .name two buf =>
    if isWS c || c = '/' || c = '>' then
      (.scr (if (buf = scriptS) = (two = false) then .two 0 else .esc 0), [.char c])
    else if c.isAlpha then (.scr (.name two (buf ++ [lowerC c])), [.char c])
    else if two then twoStep 0 c else escStep 0 c
  | .two k => twoStep k c
  | .lt true => if c = '/' then (.scr (.name true []), [.char c]) else twoStep 0 c

/-- The states of `St` in which the standard does something else than `step`. -/
def leaves : St → Char → Bool
  | .charRef buf _, c =>
    (!buf.isEmpty || goesOn [] c) && (refs.lookup (buf ++ [c])).isNone && !refs.any (fun p => (buf ++ [c]).isPrefixOf p.1)
  | .markup buf, c => c = '\x00' || (buf.isEmpty && (c = 'd' || c = 'D' || c = '['))
  | .bogus _, c | .endTagOpen, c | .beforeAttrName _, c | .afterAttrName _, c | .afterAttrValueQuoted _, c | .selfClosing _, c => c = '\x00'
  | .commentEnd _, c => c = '!'
  | .rawLt n, c => c = '!' && n = scriptS
  | .rawEnd n buf, c => (isWS c || c = '/') && decide (lowerS buf = n)
  | _, _ => false

/-- What the standard does there. -/
def unusual (fo : Bool) (s : St) (c : Char) : Lx × List Token :=
  match s with
  | .charRef buf r => refStep (.ret r) buf c
  | .markup buf => if buf.isEmpty then declStep fo [] c else ofSt (step s (noZero c))
  | .commentEnd d => (.comBang d, [])
  | .rawLt _ => (.scr (.start 0), chars ['<', '!'])
  | .rawEnd n _ => (rawClose n c).getD (ofSt (step s c))
  | s => ofSt (step s (noZero c))

/-- **One step of the tokenizer**; `fo`: the current node is not an HTML element, so that a CDATA section can start. -/
def lex (fo : Bool) : Lx → Char → Lx × List Token
  | .st s, c => if leaves s c then unusual fo s c else let r := step s c; (.st r.1, r.2)
  | .lf, c => if c = '\n' then (.st .data, []) else let r := step .data c; (.st r.1, r.2)
  | .rcLf n, c => if c = '\n' then (.rc n, []) else rcStep n c
  | .rc n, c => rcStep n c
  | .rcLt n, c => if c = '/' then (.rcEnd n [], []) else let r := rcStep n c; (r.1, .char '<' :: r.2)
  | .rcEnd n buf, c =>
    if c.isAlpha then (.rcEnd n (buf ++ [c]), [])
    else if c = '>' ∧ lowerS buf = n then (.st .data, [.endTag n])
    else match if lowerS buf = n then rawClose n c else none with
      | some r => r
      | none => let r := rcStep n c; (r.1, chars ('<' :: '/' :: buf) ++ r.2)
  | .rcRef n buf, c =>
    match refs.lookup (buf ++ [c]) with
    | some ch => (.rc n, [.char ch])
    | none =>
      if refs.any (fun p => (buf ++ [c]).isPrefixOf p.1) then (.rcRef n (buf ++ [c]), []) else refStep (.rc n) buf c
  | .ref b buf, c => refStep b buf c
  | .decl buf, c | .decl2 buf, c => declStep fo buf c
  | .doctype, c => if c = '>' then (.st .data, []) else (.doctype, [])
  | .cdata k, c =>
    if c = ']' then (if k = 2 then (.cdata 2, [.char c]) else (.cdata (k + 1), []))
    else if c = '>' && k = 2 then (.st .data, []) else (.cdata 0, chars (List.replicate k ']' ++ [c]))
  | .comBang d, c =>
    if c = '>' then (.st .data, [.comment d])
    else if c = '-' then (.st (.commentEndDash (d ++ ['-', '-', '!'])), [])
    else ofSt (stepComment (d ++ ['-', '-', '!']) c)
  | .plain, c => (.plain, [.char (noZero c)])
  | .scr s, c => scrStep s c

/-- What the end of the input gives. -/
def lexEnd : Lx → List Token
  | .rcLt _ => [.char '<']
  | .rcEnd _ buf => chars ('<' :: '/' :: buf)
  | .rcRef _ buf | .ref (.rc _) buf => chars (refOut false buf none)
  | .st (.charRef buf .data) | .ref (.ret .data) buf => chars (refOut false buf none)
  | .decl d | .decl2 d => [.comment d]
  | .comBang d => [.comment d]
  | .cdata k => chars (List.replicate k ']')
  | .scr (.lt _) => [.char '<']
  | .scr (.close buf) => chars ('<' :: '/' :: buf)
  | .st s => eof s
  | _ => []

/-- How the tokenizer goes on after a start tag, by the element that is the current node then. -/
def lexAfter (n : Str) (k : Key) : Lx :=
  if k = (.html, n) then
    match clsOf n with
    | .pre => .lf
    | .textarea => .rcLf n
    | .title => .rc n
    | .raw | .iframe | .xmp => .st (.raw n)
    | .plain => .plain
    | _ => .st .data
  else .st .data

/-- The state of the parser. -/
structure PS where
  lx : Lx
  tb : TB

/-- The tokenizer state after the tokens `ts`. -/
def PS.after (l : Lx) (ts : List Token) (b : TB) : Lx :=
  match ts.getLast? with
  | some (.startTag n _ _) => lexAfter n b.cur
  | _ => l

/-- One code point. -/
def pstep (p : PS) (c : Char) : PS :=
  let r := lex (decide (p.tb.cur.1 ≠ .html)) p.lx c
  let b := r.2.foldl feedT p.tb
  ⟨PS.after r.1 r.2 b, b⟩

/-- The code points of a String. -/
def go (p : PS) (s : Str) : PS := s.foldl pstep p

/-- Closes all elements: the children of the context. -/
def closeStk (s : List Fr) : List (DNode Unit) :=
  match popN s.length s with
  | [f] => f.kids.reverse
  | _ => []

/-- The end of the input. -/
def PS.close (p : PS) : List (DNode Unit) := closeStk ((lexEnd p.lx).foldl feedT p.tb).flush.stk

/-- The state before the content of the context element `k`. -/
def init (k : Key) : TB := { stk := [⟨0, k.1, k.2, [], [], false, [], []⟩], next := 1, tms := if isH "template" k then [.tmpl] else [] }

/-- **The HTML parser for a fragment** in the context element `k` (https://html.spec.whatwg.org/multipage/parsing.html#parsing-html-fragments). -/
def parseIn (k : Key) (s : Str) : List (DNode Unit) := (go ⟨.st .data, init k⟩ (normNL s)).close

/-- The content of an element like `div` or `main`: the target of `hydrate`. -/
def parseBody (s : Str) : List (DNode Unit) := parseIn (.html, "main".toList) s

/-- The content of `document.head`. -/
def parseHead (s : Str) : List (DNode Unit) := parseIn (.html, "head".toList) s

end SvelteSSR.Pkg00Front28
