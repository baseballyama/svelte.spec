/-
  Annex D.7 (SvelteSSR), package 16-special-elements-10: `<svelte:element>` in server rendering
  (sec-svelte-element-server).

  `Server.lean` renders the core language without what the server does for a computed tag name. `dList` is the
  same rendering, for the same templates (`RNode`), programs, oracles (`SCtx`) and markers, with

  * the check of the tag name against the third form of IsValidElementName, whose failure is an exception that
    the boundaries of the template can catch (svelte-element.server.invalid-tag);
  * a tag that is written as it is, and compared with the void element names as it is: the content of a void
    element is not rendered (svelte-element.void, svelte-element.server);
  * the nesting check of development mode: the rendering has the stack of the open elements, through blocks,
    snippets and components, and reports each element that its parent or an ancestor does not admit
    (html.placement.ssr-dev, svelte-element.server.placement-dev).

  `serX` is the serialization; it differs from `serNode` (`Serialize.lean`) for a void element name outside
  HTML and for `title` and `textarea`, whose content is written as escapable raw text
  (svelte-element.server.rcdata).

  `parseX` is the HTML parser of `Parse.lean` with escapable raw text: after the start tag of a `title` or a
  `textarea` in HTML content, the tokenizer reads characters and character references up to the end tag of that
  name ([HTML, RCDATA state](https://html.spec.whatwg.org/multipage/parsing.html#rcdata-state)), and a line feed
  directly after the start tag of a `textarea` is dropped. As in the HTML standard, the tree construction switches
  the tokenizer, so the tokens are processed one by one.
-/
import SvelteSSR.Theorems
import SvelteStatic.CodesBase
import SvelteStatic.UnifiedNames
import SvelteSSR.Pkg19CustomElements08Names

namespace SvelteSSR.Pkg16SpecialElements10

open SvelteCore SvelteRender SvelteSSR
open SvelteStatic (isValidChild isValidDescendant)
open SvelteStatic.Unified (dashedName)

set_option autoImplicit false

variable {V : Type} {L : Type}

/-! ## The nesting check of development mode -/

/-- A reported placement (html.placement.ssr-dev): the element, the parent (`direct`) or the ancestor further
    outwards that does not admit it. -/
structure Rep where
  child : String
  other : String
  direct : Bool
deriving Repr, DecidableEq, Inhabited

/-- The check against the ancestors beyond the parent: `inner` are the ancestors up to the last one checked,
    from the parent outwards, and `outer` the others. -/
def farChecks (n : String) (inner : List String) : List String → List Rep
  | [] => []
  | a :: outer =>
    (if isValidDescendant n (inner ++ [a]) then [] else [⟨n, a, false⟩]) ++ farChecks n (inner ++ [a]) outer

/-- The reports for an element `n` that is rendered inside the open elements `op`, the parent first
    (html.placement.ssr-dev): IsValidChild for the parent, IsValidDescendant for each ancestor beyond it. -/
def checks (n : String) : List String → List Rep
  | [] => []
  | p :: outer => (if isValidChild n p then [] else [⟨n, p, true⟩]) ++ farChecks n [p] outer

/-- The open elements inside an element `n`; the special elements of the template (`svelte:head`, ...) are no
    elements of the document. -/
def enter (n : String) (op : List String) : List String := if isSpecialTag n then op else n :: op

/-- The reports when an element is opened: none in production mode. -/
def opened (dev : Bool) (n : String) (op : List String) : List Rep :=
  if dev && !isSpecialTag n then checks n op else []

/-! ## Rendering -/

/-- The operations of server rendering, with the runtime error of a code (sec-runtime-errors). -/
structure DCtx (V : Type) extends SCtx V where
  codeErr : String → V

/-- `dynamic_element_invalid_tag` -/
def badTag : String := "dynamic_element_invalid_tag"

/-- The tag name of a truthy value: a String is the name. For another value, development mode throws
    `svelte_element_invalid_this_value` (svelte-element.invalid-this-value); in production mode the value is
    converted with ToString. -/
def tagOf (D : DCtx V) (dev : Bool) (v : V) : R V String :=
  match D.srv.string? v with
  | some t => pure t
  | none => if dev then throw (.js (D.codeErr "svelte_element_invalid_this_value")) else D.srv.text v

/-- What a rendering gives: the nodes and the reports of the nesting check. -/
abbrev Out (L : Type) := List (DNode L) × List Rep

section server
variable (P : Prog) (D : DCtx V) (M : Markers) (dev : Bool) {L : Type}
  (call : List String → Scope V → List RNode → R V (Out L))

mutual
/-- The server output of the nodes of a fragment inside the open elements `op` (sec-ssr-construct-output). -/
def dList (op : List String) (sc : Scope V) : List RNode → R V (Out L)
  | [] => pure ([], [])
  | n :: ns => do
    let a ← dNode op sc n
    let b ← dList op sc ns
    pure (a.1 ++ b.1, a.2 ++ b.2)

/-- The server output of one node: `sNode` with the additions of the file header. -/
def dNode (op : List String) (sc : Scope V) : RNode → R V (Out L)
  | .text parts => do
    let s ← textRun D.srv sc parts
    pure (if s = "" then [] else [.text s.toList], [])
  | .html e => do
    let v ← D.srv.eval sc e
    let s ← D.srv.text v
    pure (blk1 M .html (if s = "" then [] else [.raw s.toList]), [])
  | .element ns tag as cs => do
    let d ← srvData D.toSCtx ns tag false sc as
    let s ← fragScope D.srv sc cs
    let k ← dList (enter tag op) s cs
    pure ([.element ns tag.toList (dAttrs d) [] k.1], opened dev tag op ++ k.2)
  | .dynamic ns te as cs => do
    -- svelte-element.server, svelte-element.server.invalid-tag, svelte-element.void
    let v ← D.srv.eval sc te
    if D.srv.truthy v then do
      let t ← tagOf D dev v
      if dashedName t.toList then do
        let d ← srvData D.toSCtx (creationNs ns t) t true sc as
        let k ← if isVoid t.toList then pure ([], []) else do
          let s ← fragScope D.srv sc cs
          dList (enter t op) s cs
        pure (blk1 M .dynSome [.element (creationNs ns t) t.toList (dAttrs d) [] k.1], opened dev t op ++ k.2)
      else throw (.js (D.codeErr badTag))
    else pure (blk1 M .dynNone [], [])
  | .ifb t c a => do
    let v ← D.srv.eval sc t
    if D.srv.truthy v then do
      let s ← fragScope D.srv sc c
      let k ← dList op s c
      pure (blk1 M .ifT k.1, k.2)
    else do
      let s ← fragScope D.srv sc a
      let k ← dList op s a
      pure (blk1 M .ifF k.1, k.2)
  | .each coll ctx idx _ body fb => do
    let v ← D.srv.eval sc coll
    let xs ← D.srv.list v
    let scs ← (indexed xs 0).mapM (fun (x, i) => itemScope D.srv sc ctx idx x i)
    if xs.isEmpty then do
      let s ← fragScope D.srv sc fb
      let f ← dList op s fb
      pure (blk1 M .eachElse f.1, f.2)
    else do
      let parts ← mapR (fun s0 => do
        let s ← fragScope D.srv s0 body
        dList op s body) scs
      pure (rootOut M .each (itemsOut M (parts.map (·.1))), (parts.map (·.2)).flatten)
  | .key _ body => do
    let s ← fragScope D.srv sc body
    let c ← dList op s body
    pure (blk1 M .key c.1, c.2)
  | .await e pend tp tb cp cb hasCatch => do
    let v ← D.srv.eval sc e
    let st ← D.srv.awaitState v
    match st with
    | .pending => do
      let s ← fragScope D.srv sc pend
      let c ← dList op s pend
      pure (blk1 M .await0 c.1, c.2)
    | .value w => do
      let bs ← match tp with
        | none => pure []
        | some p => D.srv.bind sc p w
      let s ← fragScope D.srv (valBinds bs ++ sc) tb
      let c ← dList op s tb
      pure (blk1 M .await1 c.1, c.2)
    | .rejected w =>
      if hasCatch then do
        let bs ← match cp with
          | none => pure []
          | some p => D.srv.bind sc p w
        let s ← fragScope D.srv (valBinds bs ++ sc) cb
        let c ← dList op s cb
        pure (blk1 M .await2 c.1, c.2)
      else throw (.js w)
  | .snippet _ _ => pure ([], [])
  | .constTag _ _ => pure ([], [])
  | .render f args opt =>
    match sc.lookup f with
    | some (.snip sid clo) => do
      let vs ← args.mapM (D.srv.eval sc)
      match P.snip sid with
      | some d => do
        let s ← snippetScope D.srv clo d vs
        let c ← call op s d.body
        pure (blk1 M .call c.1, c.2)
      | none => throw (.model "unknown snippet")
    | some (.val v) =>
      if opt && D.srv.nullish v then pure ([], []) else throw (.model "render tag: not a snippet")
    | none => if opt then pure ([], []) else throw (.model "render tag: unknown snippet")
  | .comp name props snips => do
    let vals ← props.mapM (fun (n, a) => do
      let v ← attrValue D.srv sc a
      pure (n, v))
    match P.comp name with
    | some d => do
      let s ← propScope D.srv sc d vals snips
      let c ← call op s d.body
      pure (blk1 M .comp c.1, c.2)
    | none => throw (.model "unknown component")
  | .boundary failed cs =>
    match (do let s ← fragScope D.srv sc cs; dList op s cs) with
    | .ok f => pure (blk1 M .boundary f.1, f.2)
    | .error (.js e) =>
      -- the output of the content is discarded with its reports
      match failed, D.transformError with
      | some sid, some tf => match P.snip sid with
        | some d => do
          let e' ← tf e
          let s ← snippetScope D.srv sc d [e', D.noop]
          let c ← call op s d.body
          pure (blk1 M .boundaryFailed c.1, c.2)
        | none => throw (.model "unknown snippet")
      | _, _ => throw (.js e)
    | .error err => throw err
end

end server

/-- The server output of the fragment `ns` in the scope `sc` inside the open elements `op`; components and
    snippets are expanded at most `n` levels deep, as by `sRender`. -/
def dRender (P : Prog) (D : DCtx V) (M : Markers) (dev : Bool) {L : Type} :
    Nat → List String → Scope V → List RNode → R V (Out L)
  | 0, _, _, _ => throw (.model "recursion bound exhausted")
  | n + 1, op, sc, ns => do
    let s ← fragScope D.srv sc ns
    dList P D M dev (dRender P D M dev n) op s ns

/-! ## Escapable raw text elements -/

/-- `title` -/
def titleName : Str := ['t', 'i', 't', 'l', 'e']
/-- `textarea` -/
def textareaName : Str := ['t', 'e', 'x', 't', 'a', 'r', 'e', 'a']

/-- Whether the HTML parser reads the content of an HTML element with the (lowercased) name `n` as escapable raw
    text ([HTML, elements](https://html.spec.whatwg.org/multipage/syntax.html#escapable-raw-text-elements)). -/
def isRc (n : Str) : Bool := n == titleName || n == textareaName

/-! ## The parser -/

/-- The states of the tokenizer: those of `St`, and in the content of an escapable raw text element `n` the
    RCDATA state, a character reference in it, `<`, and an end tag being read. -/
inductive XSt where
  | base (s : St)
  | rc (n : Str)
  | rcRef (n buf : Str)
  | rcLt (n : Str)
  | rcEnd (n buf : Str)
deriving Repr, BEq, DecidableEq, Inhabited

/-- The RCDATA state. -/
def stepRc (n : Str) (c : Char) : XSt × List Token :=
  if c = '&' then (.rcRef n [], [])
  else if c = '<' then (.rcLt n, [])
  else if c = '\x00' then (.rc n, [.char replacementChar])
  else (.rc n, [.char c])

/-- One step of the tokenizer in the content of an escapable raw text element. The end tag of `n` ends the
    content; any other `</` is text. -/
def stepX : XSt → Char → XSt × List Token
  | .base s, c => (.base (step s c).1, (step s c).2)
  | .rc n, c => stepRc n c
  | .rcRef n buf, c =>
    match refs.lookup (buf ++ [c]) with
    | some ch => (.rc n, [.char ch])
    | none =>
      if refs.any (fun p => (buf ++ [c]).isPrefixOf p.1) then (.rcRef n (buf ++ [c]), [])
      else ((stepRc n c).1, ('&' :: buf).map .char ++ (stepRc n c).2)
  | .rcLt n, c => if c = '/' then (.rcEnd n [], []) else ((stepRc n c).1, .char '<' :: (stepRc n c).2)
  | .rcEnd n buf, c =>
    if c.isAlpha then (.rcEnd n (buf ++ [c]), [])
    else if lowerS buf = n ∧ c = '>' then (.base .data, [.endTag n])
    else if lowerS buf = n ∧ c = '/' then (.base (.selfClosing ⟨true, n, [], none⟩), [])
    else if lowerS buf = n ∧ isWS c = true then (.base (.beforeAttrName ⟨true, n, [], none⟩), [])
    else ((stepRc n c).1, ('<' :: '/' :: buf).map .char ++ (stepRc n c).2)

/-- The tokens at the end of the input. -/
def eofX : XSt → List Token
  | .base s => eof s
  | .rc _ => []
  | .rcRef _ buf => ('&' :: buf).map .char
  | .rcLt _ => [.char '<']
  | .rcEnd _ buf => ('<' :: '/' :: buf).map .char

/-- The state of the parser: the tokenizer and the tree construction. -/
structure PSt (L : Type) where
  tok : XSt
  tree : BSt L

/-- Whether the current node is processed with the rules of HTML content (`htmlMode`). -/
def htmlTop : BSt L → Bool
  | ⟨fr :: _, _⟩ => htmlMode fr.ns fr.name
  | _ => false

/-- The name of the escapable raw text element that a token starts in the tree `b`. -/
def rcStart (b : BSt L) : List Token → Option Str
  | [.startTag n _ _] => if isRc n && htmlTop b then some n else none
  | _ => none

/-- Reads one code point: the tokenizer makes a step, the tree construction processes its tokens, and switches
    the tokenizer after the start tag of an escapable raw text element. -/
def pstep (p : PSt L) (c : Char) : PSt L :=
  let r := stepX p.tok c
  match rcStart p.tree r.2 with
  | some n => ⟨.rc n, { feed p.tree r.2 with skip := n == textareaName }⟩
  | none => ⟨r.1, feed p.tree r.2⟩

/-- Reads a string. -/
def psteps (p : PSt L) (s : Str) : PSt L := s.foldl pstep p

/-- The nodes that parsing `s` as the content of an HTML element yields: `parseHtml` with escapable raw text. -/
def parseX (s : Str) : List (DNode L) :=
  let p : PSt L := psteps ⟨.base .data, ⟨[⟨.html, [], [], []⟩], false⟩⟩ (normNL s)
  closeAll (feed p.tree (eofX p.tok)).stack

/-! ## Serialization -/

mutual
/-- The text content (DOM) of a node without markup of an HTML tag. -/
def plain1 {L : Type} : DNode L → Str
  | .text d => d
  | .element _ _ _ _ cs => plainL' cs
  | _ => []
/-- `plain1` of each node of a list, in order. -/
def plainL' {L : Type} : List (DNode L) → Str
  | [] => []
  | x :: xs => plain1 x ++ plainL' xs
end

/-- The text content of the nodes that the client creates for the markup `h` of an HTML tag: `h` parsed as the
    content of an HTML element. -/
def markupText (h : Str) : Str := plainL' (parseX h : List (DNode Unit))

mutual
/-- The text of a node: the data of its text nodes, in order, and the text of the nodes that the markup of an HTML
    tag stands for. -/
def text1 {L : Type} : DNode L → Str
  | .text d => d
  | .comment _ => []
  | .element _ _ _ _ cs => textL cs
  | .raw h => markupText h
/-- The text of a list of nodes: the text content (DOM) of an element with these children. -/
def textL {L : Type} : List (DNode L) → Str
  | [] => []
  | x :: xs => text1 x ++ textL xs
end

/-- The line feed that protects a leading line feed of a `textarea`, which the parser drops after the start tag
    ([HTML, in body](https://html.spec.whatwg.org/multipage/parsing.html#parsing-main-inbody)). -/
def guardLF (n s : Str) : Str := if n = textareaName ∧ s.head? = some '\n' then ['\n'] else []

/-- Whether the element is one of `isRc` in HTML. -/
def rcIn (ns : Ns) (n : Str) : Bool := isHtml ns && isRc (lowerS n)

mutual
/-- The HTML text of a node (svelte-element.server, svelte-element.void, svelte-element.server.rcdata): `serNode`,
    except that a void element name has neither content nor end tag in any namespace, and that the content of
    `title` and `textarea` is its escaped text, without markers. -/
def serX {L : Type} : DNode L → Str
  | .text d => escText d
  | .comment d => ['<', '!', '-', '-'] ++ d ++ ['-', '-', '>']
  | .element ns n as _ cs =>
    '<' :: n ++ serAttrs as ++ ['>'] ++
      (if isVoid n then []
       else (if rcIn ns n then guardLF (lowerS n) (textL cs) ++ escText (textL cs)
             else if rawIn ns n then rawText cs else preLF ns n cs ++ serXL cs) ++
         '<' :: '/' :: n ++ ['>'])
  | .raw h => h
/-- The HTML text of a list of nodes. -/
def serXL {L : Type} : List (DNode L) → Str
  | [] => []
  | t :: ts => serX t ++ serXL ts
end

/-- What `render` gives (sec-rendercomponent): the HTML of the `body` and of the `head`, and the elements that
    the `head` output reports (html.placement.ssr-dev). -/
def ssrX (P : Prog) (D : DCtx V) (M : Markers) (dev : Bool) (fuel : Nat) (sc : Scope V) (ns : List RNode) :
    R V (Str × Str × List Rep) := do
  let out ← dRender (L := Unit) P D M dev fuel [] sc ns
  pure (serXL (rootOut M .root (dStripL out.1)), serXL (dHeadL M out.1), out.2)

end SvelteSSR.Pkg16SpecialElements10
