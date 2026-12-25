/-
  Annex D.4 (SvelteSyntax): the codes of syntax errors (sec-grammar-notation-syntax-errors,
  sec-fragments-syntax-errors).

  A syntax error is the rejection of a source text that the grammar does not match. Its code "is
  determined by the construct being read where the source text stops being matchable". The model
  makes this precise as the **farthest failure** of Match: the largest position at which a
  terminal or an external nonterminal was tried and failed outside a lookahead, with the stack of
  the nonterminal invocations that were being matched at that point (`trace`). The code is then
  chosen by the rules of sec-grammar-notation-syntax-errors and of the syntax error sub-clauses
  of chapter 02 that the model covers (`classify`), and finally by notation.syntax-error.ts-retry
  (`syntaxError`). The failure codes of the external nonterminals that their clauses give without
  the result of the ECMAScript parser (sec-externalpattern, sec-externalsnippetparameters,
  sec-bracket-matching) are computed from the source text (`extCode`); the others are
  `js_parse_error`, the default of notation.syntax-error.js-parse-error, since the answers of the
  JavaScript oracle do not say where or why the parser failed.

  This is an interpretation of an informal rule, not a transcription: the specification does not
  define "where the source text stops being matchable" (sec-annex-d-syntax-simplifications).
  See spec/93-annex-d-formal/04-syntax.md (sec-annex-d-syntax-errors).
-/
import SvelteSyntax.Interp
import SvelteSyntax.GrammarFacts
import SvelteSyntax.Text

namespace SvelteSyntax.Errors

open SvelteCore SvelteSyntax SvelteSyntax.Generated Lean

/-- What a failed attempt expected: a literal, a character class (or `.`), an external
    nonterminal tried at `start`, or a back-reference (sec-match steps 1, 2, 4, 5). -/
inductive Expected where
  | lit (cps : List Nat) (matched : Nat)
  | cls
  | ext (x : External) (start : Nat)
  | backref
  | notMatched
deriving Repr, BEq, Inhabited

/-- A failed attempt: what was expected, and the nonterminal invocations being matched, innermost
    first, each with its start position (sec-grammar-notation-syntax-errors). -/
structure Failure where
  expected : Expected
  stack : List (Nat × Nat)
deriving Repr, Inhabited

/-- The farthest failure so far: its position and the failures there (sec-grammar-notation-syntax-errors). -/
structure Farthest where
  pos : Nat := 0
  fails : List Failure := []
  /-- The failures inside lookaheads at the end of the source text (`cssEof`). -/
  eofLook : List Failure := []
deriving Repr, Inhabited

/-- Record a failure inside a lookahead: kept only at the end of the source text (sec-grammar-notation-syntax-errors). -/
def Farthest.addLook (f : Farthest) (atEnd : Bool) (x : Failure) : Farthest :=
  if atEnd then { f with eofLook := f.eofLook ++ [x] } else f

/-- Record a failure at `p` (only the failures at the largest position are kept) (sec-grammar-notation-syntax-errors). -/
def Farthest.add (f : Farthest) (p : Nat) (x : Failure) : Farthest :=
  if p > f.pos || f.fails.isEmpty then { f with pos := p, fails := [x] }
  else if p == f.pos then { f with fails := f.fails ++ [x] }
  else f

/-- Step 10 of Match (`e*`, sec-match) as a loop with the farthest failure (`starLoop`): `step`
    matches `e`, `b` bounds the number of repetitions. -/
def traceStarLoop (step : Nat → Env → Farthest → Option (Option (Nat × Env)) × Farthest) :
    Nat → Nat → Env → Farthest → Option (Option (Nat × Env)) × Farthest
  | 0, _, _, f => (none, f)
  | b + 1, i, Γ, f =>
    match step i Γ f with
    | (some none, f) => (some (some (i, Γ)), f)
    | (some (some (j, Γ₁)), f) => traceStarLoop step b j Γ₁ f
    | (none, f) => (none, f)

/-- The external nonterminals that the ECMAScript parser answers
    (sec-external-nonterminals-ecmascript-parser); a failure of the others (the Unicode property
    tests and the style sheet) is not `js_parse_error`. -/
def parserExternal : External → Bool
  | .expression | .eachBlockExpression | .pattern | .snippetParameters | .lexicalDeclaration
  | .program => true
  | _ => false

/-- The position at which a failure of a parser external tried at `i` is recorded: after the
    white space at `i` (sec-white-space), where the ECMAScript parser reads its first token
    (sec-external-nonterminals-ecmascript-parser, ECMA-262 12.2). -/
def extFailPos (S : Array Nat) (i : Nat) : Nat :=
  i + ((S.extract i S.size).toList.takeWhile isWs).length

section
variable (g : Grammar) (S : Array Nat) (X : Ext)

/-- The interpreter of `SvelteSyntax/Interp.lean` (`interp`) with the farthest failure: the
    same steps of Match (sec-match), recording each terminal, external nonterminal or
    back-reference that fails outside a lookahead, with the stack of nonterminal invocations
    `stk` (innermost first, with their start positions). `look` is whether the expression is
    inside a lookahead, whose failures are not recorded. A literal fails at its first code point
    that differs from the input (sec-match step 1). -/
def trace : Nat → Expr → Nat → Env → List (Nat × Nat) → Bool → Farthest →
    Option (Option (Nat × Env)) × Farthest
  | 0, _, _, _, _, _, f => (none, f)
  | n + 1, e, i, Γ, stk, look, f =>
    let fail (x : Expected) : Option (Option (Nat × Env)) × Farthest :=
      (some none, if look then f.addLook (i ≥ S.size) { expected := x, stack := stk }
        else f.add i { expected := x, stack := stk })
    match e with
    | .lit cps ci =>
      match litStep S cps ci i with
      | some j => (some (some (j, Γ)), f)
      | none =>
        let k := (List.range cps.length).find? (fun k => !(litAt S ci (cps.take (k + 1)) i))
        let p := i + k.getD 0
        (some none, if look then f.addLook (p ≥ S.size) { expected := .lit cps (k.getD 0), stack := stk }
          else f.add p { expected := .lit cps (k.getD 0), stack := stk })
    | .cls neg rs =>
      match clsStep S neg rs i with
      | some j => (some (some (j, Γ)), f)
      | none => fail .cls
    | .any =>
      match anyStep S i with
      | some j => (some (some (j, Γ)), f)
      | none => fail .cls
    | .ext x =>
      match X x i with
      | some j => (some (some (j, Γ)), f)
      | none =>
        -- the ECMAScript parser reads its first token after the white space at `i` (ECMA-262
        -- 12.2), so a failure of a parser external is at that token or later (`extFailPos`)
        let p := if parserExternal x then extFailPos S i else i
        (some none, if look then f.addLook (p ≥ S.size) { expected := .ext x i, stack := stk }
          else f.add p { expected := .ext x i, stack := stk })
    | .backref x =>
      match backrefStep S Γ x i with
      | some j => (some (some (j, Γ)), f)
      | none => fail .backref
    | .ref k =>
      match g.rules[k]? with
      | none => (none, f)
      | some b =>
        let (r, f) := trace n b i Γ ((k, i) :: stk) look f
        (r.map (Option.map fun p => (p.1, Γ)), f)
    | .capture x e =>
      let (r, f) := trace n e i Γ stk look f
      (r.map (Option.map fun p => (p.1, (x, slice S i p.1) :: p.2)), f)
    | .seq e₁ e₂ =>
      match trace n e₁ i Γ stk look f with
      | (some (some (j, Γ₁)), f) => trace n e₂ j Γ₁ stk look f
      | r => r
    | .choice e₁ e₂ =>
      match trace n e₁ i Γ stk look f with
      | (some none, f) => trace n e₂ i Γ stk look f
      | r => r
    | .opt e =>
      match trace n e i Γ stk look f with
      | (some none, f) => (some (some (i, Γ)), f)
      | r => r
    | .star e => traceStarLoop (fun j Δ f => trace n e j Δ stk look f) n i Γ f
    | .plus e => trace n (.seq e (.star e)) i Γ stk look f
    | .and e =>
      let (r, f) := trace n e i Γ stk true f
      (r.map (Option.map fun _ => (i, Γ)), f)
    | .not e =>
      let (r, f) := trace n e i Γ stk true f
      let f := if !look && (r.map Option.isSome) == some true then f.add i { expected := .notMatched, stack := stk } else f
      (r.map fun r => if r.isSome then none else some (i, Γ), f)

end

/-! ## The code of a syntax error -/

/-- A syntax error: its code (sec-diagnostic-codes), the position where the source text stops
    being matchable (the farthest failure), and, for inspection, what was expected there and the
    nonterminals being matched (innermost first). -/
structure SyntaxError where
  code : String
  pos : Nat
  expected : List String
  stack : List String
deriving Repr, ToJson

/-- The farthest failure of Match(`Component`, 0, ∅) on `S` (sec-grammar-notation-goal), with the
    fuel of `Generated.fuel`. When `Component` matches only a prefix, the failures that stopped it
    are among the recorded ones (notation.grammar.whole-input). -/
def farthest (S : Array Nat) (X : Ext) : Farthest :=
  (trace grammar S X (fuel S.size) (.ref goal) 0 [] [] false {}).2

/-- The name of a nonterminal (sec-grammar-notation-productions). -/
def ntName (n : Nat) : String := grammar.names[n]?.getD s!"#{n}"

/-- The nonterminals whose invocation is a start tag or a part of one
    (markup.error.unexpected-eof: "inside a start tag, inside an attribute value"). -/
def startTagParts : List Nat :=
  [NT.StartTag, NT.StartTagItem, NT.Attribute, NT.AttributeShorthand, NT.AttributeName,
   NT.AttributeValue, NT.AttributeValueExpression, NT.SpreadAttribute, NT.AttachTag, NT.Directive,
   NT.BindDirective, NT.OnDirective, NT.LetDirective, NT.ClassDirective, NT.StyleDirective,
   NT.UseDirective, NT.TransitionDirective, NT.AnimateDirective, NT.StartTagComment,
   NT.ComponentStaticAttribute, NT.ComponentStaticAttributeValue, NT.ComponentStaticAttributeName,
   NT.ElementName]

/-- Regular elements (sec-elements-syntax), including the elements closed by a start tag. -/
def regularElements : List Nat :=
  [NT.RegularElement, NT.RegularElementOmittedEnd]

/-- Elements that are not regular: components and special elements (sec-component-elements-syntax, sec-special-elements-syntax-grammar). -/
def otherElements : List Nat :=
  [NT.ComponentElement, NT.SpecialElement, NT.SpecialElementTag, NT.SvelteOptionsElement]

/-- Blocks (sec-blocks-syntax). -/
def blocks : List Nat :=
  [NT.IfBlock, NT.EachBlock, NT.AwaitBlock, NT.KeyBlock, NT.SnippetBlock]

/-- The nonterminals that match the content of an element or block: when one of them is being
    matched, the construct around it is open (its opening tag has ended,
    sec-blocks-syntax-errors "innermost open construct"). -/
def contents : List Nat :=
  [NT.Fragment, NT.RegularElementLiContent, NT.RegularElementDtContent, NT.RegularElementPContent,
   NT.RegularElementRtContent, NT.RegularElementOptgroupContent, NT.RegularElementOptionContent,
   NT.RegularElementTbodyContent, NT.RegularElementTfootContent, NT.RegularElementTrContent,
   NT.RegularElementTdContent]

/-- The tags whose reading is a construct of its own: while one of them is being matched and no
    content is being matched inside it, the source text is inside that tag
    (block.eof-in-tag). -/
def tags : List Nat :=
  blocks ++ [NT.ExpressionTag, NT.SpecialTag, NT.HtmlTag, NT.RenderTag, NT.ConstTag, NT.DebugTag,
    NT.DeclarationTag, NT.IfBlockElseIf, NT.IfBlockElse, NT.IfBlockClose, NT.EachBlockElse,
    NT.EachBlockClose, NT.KeyBlockClose, NT.AwaitBlockThen, NT.AwaitBlockCatch,
    NT.AwaitBlockClose, NT.SnippetBlockClose, NT.EndTag, NT.RegularElementTextareaEnd]

section
variable (S : Array Nat)

/-- The code point at `i`, or 0x110000 (not a code point) at the end of the source text (sec-grammar-notation-semantics). -/
def cpAt (i : Nat) : Nat := S[i]?.getD 0x110000
/-- Whether a code point is an ASCII letter: the letters of a block or tag keyword (sec-blocks-syntax-errors). -/
def isAsciiLetter (c : Nat) : Bool := (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122)
/-- Whether the text at `i` starts with `s` (sec-grammar-notation-semantics). -/
def hasAt (i : Nat) (s : String) : Bool :=
  (s.toList.map Char.toNat).zipIdx.all fun (c, k) => cpAt S (i + k) == c

/-- The first position at or after `i` that is not white space (`_`, sec-white-space). -/
def skipWsFrom : Nat → Nat → Nat
  | 0, i => i
  | n + 1, i => if isWs (cpAt S i) then skipWsFrom n (i + 1) else i

/-- The first position of the run of code points satisfying `p` that ends at `i` (sec-grammar-notation-semantics). -/
def backWhile (p : Nat → Bool) : Nat → Nat → Nat
  | 0, i => i
  | n + 1, i => if i > 0 && p (cpAt S (i - 1)) then backWhile p n (i - 1) else i

/-- The ASCII letters at `i` (the name of a tag after its marker) (sec-blocks-syntax-errors). -/
def lettersFrom : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, i => if isAsciiLetter (cpAt S i) then cpAt S i :: lettersFrom n (i + 1) else []

/-- The ASCII letters at `i`, as a string (sec-blocks-syntax-errors). -/
def lettersAt (i : Nat) : String := cpsToString (lettersFrom S S.size i)

/-- Whether the code point at `q` is an *IdentifierPart* (ECMA-262 12.7: a code point with
    ID_Continue, `$`, U+200C or U+200D; sec-identifier-syntax, decl.invalid-type): an ASCII code
    point by its value, another by the answer of `@UnicodeIDContinue` at `q`
    (sec-external-unicode), which the JavaScript oracle gives. The end of the source text is not
    an *IdentifierPart*. -/
def isIdentifierPartAt (X : Ext) (q : Nat) : Bool :=
  let c := cpAt S q
  if c < 128 then isAsciiLetter c || (48 ≤ c && c ≤ 57) || c == 36 || c == 95
  else c != 0x110000 && (c == 0x200C || c == 0x200D || X .unicodeIDContinue q == some (q + 1))

/-- The tag being read at the failure position `p` (sec-blocks-syntax-errors,
    render.special.unknown-tag): `{`, optional white space, a marker `#`, `:`, `/` (not followed by
    `/` or `*`) or `@`, and the letters after it, with `p` at the marker or within those letters
    (or just after them). The result is the position `t` of `{` and the position `u` of the
    marker. -/
def tagAt (p : Nat) : Option (Nat × Nat) :=
  let marker (c : Nat) : Bool := c == 35 || c == 58 || c == 47 || c == 64
  let u? : Option Nat :=
    -- a marker directly after `#` and letters, as in `{##` and `{#i:`, is not the marker of the tag
    let b := backWhile S isWs S.size p
    if marker (cpAt S p) && b ≥ 1 && cpAt S (b - 1) == 123 then some p
    else
      let k := backWhile S isAsciiLetter S.size p
      if k ≥ 1 && marker (cpAt S (k - 1)) then some (k - 1) else none
  u?.bind fun u =>
    let t := backWhile S isWs S.size u
    if t ≥ 1 && cpAt S (t - 1) == 123 &&
        !(cpAt S u == 47 && (cpAt S (u + 1) == 47 || cpAt S (u + 1) == 42)) then
      some (t - 1, u)
    else none

/-- The void element names (sec-void-elements). -/
def isVoidName (n : String) : Bool :=
  ["area", "base", "br", "col", "command", "embed", "hr", "img", "input", "keygen", "link", "meta",
    "param", "source", "track", "wbr"].contains n || n.toLower == "!doctype"

/-- The tag name of an end tag `</`...: the code points up to white space, `/` or `>` (sec-elements-syntax, html.autoclose.end-tag-error). -/
def endTagName (t : Nat) : String :=
  let rec go : Nat → Nat → List Nat
    | 0, _ => []
    | n + 1, i =>
      let c := cpAt S i
      if c == 0x110000 || isWs c || c == 47 || c == 62 then [] else c :: go n (i + 1)
  cpsToString (go S.size (t + 2))

end

/-- The codes of sec-blocks-syntax-errors and render.special.unknown-tag for a failure `x` at `p`
    inside a tag that begins with `{` and a marker (`tagAt`). -/
def tagCode (S : Array Nat) (p : Nat) (x : Failure) : Option String :=
  match tagAt S p with
  | none => none
  | some (t, u) =>
    let outer := x.stack.filter (·.2 < t)
    let inValue := x.stack.any fun (k, s) => s ≤ t &&
      (k == NT.AttributeValue || k == NT.RegularElementTextareaContent)
    let marker := cpAt S u
    if inValue then
      -- block.invalid-placement, attr.value.block, markup.textarea.block
      if u == t + 1 && marker == 35 then some "block_invalid_placement"
      else if u == t + 1 && marker == 64 then some "tag_invalid_placement"
      else none
    else if outer.any (fun (k, _) => startTagParts.contains k) then none
    else
      let word := lettersAt S (u + 1)
      -- the innermost open construct at t (sec-blocks-syntax-errors); none: the component root
      let inner := (outer.find? fun (k, _) => regularElements.contains k || otherElements.contains k
        || blocks.contains k).map (·.1)
      if marker == 35 then
        -- block.unknown-type
        if ["if", "each", "await", "key", "snippet"].any (hasAt S (u + 1)) then none
        else some "expected_block_type"
      else if marker == 64 then
        -- render.special.unknown-tag, attach.fragment
        if ["html", "render", "const", "debug"].any (hasAt S (u + 1)) then none
        else some "expected_tag"
      else if marker == 58 then
        -- the frames between the tag and the innermost open construct: `IfBlockElse` there means
        -- that the tag follows the else clause of that construct (if.else-duplicate)
        let afterElse := (outer.takeWhile fun (k, _) => !(regularElements.contains k
          || otherElements.contains k || blocks.contains k)).any (·.1 == NT.IfBlockElse)
        match inner with
        | some k =>
          if k == NT.IfBlock then
            -- if.continuation-invalid (`:` not followed by `else`), if.elseif-spelling,
            -- if.else-duplicate, then if.continuation-invalid (`else` followed by something
            -- other than white space or `}`, as in `{:elsewhere}`)
            if !hasAt S (u + 1) "else" then some "expected_token"
            else if hasAt S (u + 1) "elseif" then some "block_invalid_elseif"
            else if afterElse || word == "else" then some "block_duplicate_clause"
            else if !(isWs (cpAt S (u + 5)) || cpAt S (u + 5) == 125) then some "expected_token"
            else none
          else if k == NT.EachBlock then
            -- each.else-duplicate
            if word == "else" then some "block_duplicate_clause" else none
          else if k == NT.AwaitBlock then
            -- await.clause-duplicate, await.continuation-precedence: `:` followed by `then` (or
            -- `catch`), whatever follows the word, where the grammar allows no such clause. Where
            -- it allows one, the clause that begins at the tag is among the frames.
            let opens (k : Nat) : Bool := x.stack.any fun (k', s) => k' == k && s == t
            if hasAt S (u + 1) "then" then
              if opens NT.AwaitBlockThen then none else some "block_duplicate_clause"
            else if hasAt S (u + 1) "catch" then
              if opens NT.AwaitBlockCatch then none else some "block_duplicate_clause"
            else none
          else some "block_invalid_continuation_placement"   -- block.continuation-placement
        | none => some "block_invalid_continuation_placement"
      else
        -- block.close-unexpected (block.close-mismatch is the default expected_token)
        match inner with
        | some k => if blocks.contains k then none else some "block_unexpected_close"
        | none => some "block_unexpected_close"

/-- The codes that the clauses of the constructs specify for a failure `x` at `p`
    (sec-grammar-notation-syntax-errors: "as the clause defining that construct specifies"), or
    `none` when no such rule applies. -/
def specificCode (S : Array Nat) (X : Ext) (p : Nat) (x : Failure) : Option String :=
  let names := x.stack.map (·.1)
  let atEnd := p ≥ S.size
  let frameAt (k : Nat) : Option Nat := (x.stack.find? (·.1 == k)).map (·.2)
  -- the innermost construct whose content is being matched, walking out of the tags being read
  let rec openWalk : List (Nat × Nat) → Option (Option Nat)
    | [] => none                                      -- nothing decided
    | (k, _) :: rest =>
      if contents.contains k then
        some ((rest.find? fun (k', _) => regularElements.contains k' || otherElements.contains k'
          || blocks.contains k').map (·.1))
      else if tags.contains k || startTagParts.contains k || k == NT.Comment
        || k == NT.RegularElementTextareaContent || k == NT.Css then none
      else openWalk rest
  if atEnd then
    -- markup.error.unexpected-eof, source.script.eof, source.style.eof, options.element.eof
    -- markup.error.expected-token: `-->` of a comment, the end tag of a nested raw text element
    if (x.stack.head?.any fun (k, s) => k == NT.Comment && p != s + 4) then some "expected_token"
    else if names.head? == some NT.RegularElement
        && (match x.expected with | .lit (60 :: 47 :: _) _ | .cls => true | _ => false) then some "expected_token"
    else if names.head? == some NT.Comment || (p ≥ 1 && cpAt S (p - 1) == 60) then some "unexpected_eof"
    else if (x.stack.find? fun (k, _) => startTagParts.contains k || k == NT.RegularElementTextareaContent
        || contents.contains k || tags.contains k).any (fun (k, _) => startTagParts.contains k
          || k == NT.RegularElementTextareaContent) then some "unexpected_eof"
    else if (names.head? == some NT.ScriptElement || names.head? == some NT.StyleElement)
        && !(match x.expected with | .lit (60 :: 47 :: _) _ => true | _ => false) then
      some "unexpected_eof"
    else
      -- markup.error.element-unclosed, block.unclosed; inside a tag: block.eof-in-tag
      match openWalk x.stack with
      | some (some k) => if regularElements.contains k then some "element_unclosed" else some "block_unclosed"
      | _ => tagCode S p x
  else
    -- source.script.unclosed: no `</script` after the start tag
    if (match x.expected with | .ext .program _ => true | _ => false) && names.head? == some NT.ScriptElement
        && !((List.range (S.size - p)).any fun k => hasAt S (p + k) "</script") then some "element_unclosed"
    -- decl.invalid-type (first case), sec-external-lexical-declaration step 1
    else if (match x.expected with | .ext .lexicalDeclaration _ => true | _ => false) &&
        ["var", "interface", "enum"].any (fun w => hasAt S p w &&
          !isIdentifierPartAt S X (p + w.length)) then some "declaration_tag_invalid_type"
    -- notation.identifier.error-reserved
    else
    if x.expected == .notMatched && names.head? == some NT.Identifier then some "unexpected_reserved_word"
    -- css.syntax.expected-identifier: `CssNth` fails after a digit, so the text is not an An+B
    -- expression and is read as the start of a compound selector (`2n!of .x`, `2n+`)
    else if (frameAt NT.CssNth).any (fun s =>
        let d := if cpAt S s == 43 || cpAt S s == 45 then cpAt S (s + 1) else cpAt S s
        48 ≤ d && d ≤ 57) then some "css_expected_identifier"
    -- css.syntax.trailing-combinator
    -- (the combinator is in the selector: not the `>` of the start tag, of `-->` or of a `>` before
    -- the selector list; `|` alone is the separator of a namespace; arguments end at `)`, a selector list at `{`)
    else if (cpAt S p == 44 || cpAt S p == (if (frameAt NT.CssPseudoArguments).isSome then 41 else 123)) &&
        ((frameAt NT.CssComplexSelector).orElse fun _ => frameAt NT.CssPseudoComplexSelector).any (fun s =>
          let e := backWhile S isWs S.size p
          e > s && ([62, 43, 126].contains (cpAt S (e - 1)) || (e ≥ s + 2 && hasAt S (e - 2) "||"))) then
      some "css_selector_invalid"
    -- css.syntax.expected-identifier: `CssPercentage` fails after a digit, so the text is not a
    -- percentage and is read as an identifier (`1st {}`)
    else if (frameAt NT.CssPercentage).isSome then some "css_expected_identifier"
    -- css.syntax.expected-identifier: after a comment in a selector list, only `,` or the end of the
    -- list can follow; anything else is read as the start of a compound selector
    else if ((frameAt NT.CssSelectorList).orElse fun _ => frameAt NT.CssPseudoArguments).any (fun s =>
        let e := backWhile S isWs S.size p; e ≥ s + 4 && hasAt S (e - 2) "*/") then
      some "css_expected_identifier"
    -- css.syntax.empty-declaration: the first item of the value (not one of the `CssValue` after it)
    -- fails; at `{` when the property contains the `;` or `}` that ends the value read from the
    -- start of the item, as in `p{a;b {}}`
    else if frameAt NT.CssValueItem == some p && [59, 123, 125].contains (cpAt S p) &&
        !((x.stack.takeWhile (·.1 != NT.CssDeclaration)).any (·.1 == NT.CssValue)) &&
        (frameAt NT.CssDeclaration).any (fun s => !hasAt S s "--") then some "css_empty_declaration"
    -- css.syntax.expected-identifier
    else if frameAt NT.CssIdentifier == some p then some "css_expected_identifier"
    else
    -- markup.name.invalid (an empty name)
    if p ≥ 1 && cpAt S (p - 1) == 60 && (isWs (cpAt S p) || cpAt S p == 62) then some "tag_invalid_name"
    else
    -- html.autoclose.end-tag-error, markup.void.end-tag: an end tag that closes nothing
    let endTag? : Option Nat :=
      if p ≥ 1 && cpAt S (p - 1) == 60 && cpAt S p == 47 then some (p - 1)
      else if p ≥ 2 && cpAt S (p - 2) == 60 && cpAt S (p - 1) == 47 && frameAt NT.EndTag == some (p - 2)
      then some (p - 2) else none
    match endTag? with
    | some t =>
      if isVoidName (endTagName S t) then some "void_element_invalid_content"
      else some "element_invalid_closing_tag"
    | none =>
    -- attr.syntax.shorthand-invalid
    let shorthand : Option String := do
      let s ← frameAt NT.StartTagItem
      guard (cpAt S s == 123)
      let v := skipWsFrom S S.size (s + 1)
      guard (p == v)
      let c := cpAt S v
      guard (!(hasAt S v "...") && !(hasAt S v "@attach") && c < 128 && !isAsciiLetter c && c != 36 && c != 95)
      return "attribute_empty_shorthand"
    if shorthand.isSome then shorthand else
    -- attr.value.empty-unquoted, source.static-attribute.missing-value
    let e := backWhile S isWs S.size p
    if ((frameAt NT.Attribute).isSome || (frameAt NT.ComponentStaticAttribute).isSome)
        && e ≥ 1 && cpAt S (e - 1) == 61 && (cpAt S p == 62 || hasAt S p "/>") then
      some "expected_attribute_value"
    else
    -- the content of a style element has no tags (`.a{:}` is css.syntax.empty-declaration)
    if (frameAt NT.Css).isSome then none else tagCode S p x

/-- The code when the end of the source text is reached in the content of a top-level `style`
    element (css.syntax.expected-token-eof, css.syntax.unexpected-eof): `expected_token` inside a
    comment, or where the `]` of an attribute selector or the `}` of a block is expected;
    `unexpected_eof` inside a selector, a selector list, an at-rule prelude, a declaration, a
    string or URL, an attribute selector value, or after `\`. A construct is being read at the end
    if one of the failures there is inside a match of it that began before the end. The end is
    reached when the farthest failure is there, or when a lookahead of the style sheet grammar
    (for example `&CssValue` of `CssBlockItem`) reached it. -/
def cssEof (S : Array Nat) (f : Farthest) : Option String :=
  let p := f.pos
  -- the lookaheads begun at or after the farthest failure that reached the end
  let lookHere := f.eofLook.filter (·.stack.any (·.2 ≥ p))
  let reached := p ≥ S.size || !lookHere.isEmpty
  if !reached || !(f.fails.any (·.stack.any (·.1 == NT.Css))) then none else
  let frames := (f.fails.flatMap (·.stack)).filter (·.2 < p) ++
    (lookHere.flatMap (·.stack)).filter (·.2 < S.size)
  let inside (k : Nat) : Bool := frames.any (·.1 == k)
  if inside NT.CssComment then some "expected_token"
  else if inside NT.CssAttributeSelector && !inside NT.CssAttributeSelectorValue then some "expected_token"
  else if [NT.CssSelectorList, NT.CssComplexSelector, NT.CssCompoundSelector, NT.CssPseudoArguments,
      NT.CssAtRule, NT.CssDeclaration, NT.CssValue, NT.CssValueExcursion,
      NT.CssAttributeSelectorValue, NT.CssValueEscape, NT.CssIdentifierEscape].any inside then
    some "unexpected_eof"
  else some "expected_token"

/-- Whether the code point at `q` is an *IdentifierStart* (sec-identifier-syntax: a code point
    with ID_Start, `$` or `_`): an ASCII code point by its value, another by the answer of
    `@UnicodeIDStart` at `q` (sec-external-unicode). -/
def isIdentifierStartAt (S : Array Nat) (X : Ext) (q : Nat) : Bool :=
  let c := cpAt S q
  if c < 128 then isAsciiLetter c || c == 36 || c == 95
  else c != 0x110000 && X .unicodeIDStart q == some (q + 1)

/-- The end of the match of `IdentifierStart IdentifierPart*` at `i` (sec-identifier-syntax), if
    `IdentifierStart` matches there. -/
def identifierEnd (S : Array Nat) (X : Ext) (i : Nat) : Option Nat :=
  let rec go : Nat → Nat → Nat
    | 0, q => q
    | n + 1, q => if isIdentifierPartAt S X q then go n (q + 1) else q
  if isIdentifierStartAt S X i then some (go S.size (i + 1)) else none

/-- The code of the failure of the external nonterminal `x` of the ECMAScript parser tried at `i`
    (sec-external-nonterminals), where its clause gives one without the result of the parser:
    - `@Pattern` (sec-externalpattern): `unexpected_reserved_word` for a template reserved word
      (step 1.b), `expected_pattern` when the text is neither an identifier nor `{` or `[`
      (step 2); for a pattern that the parser rejects, the code of bracket matching when it fails
      (step 3.a, sec-bracket-matching), else `js_parse_error` (step 3.b), also when the parser
      rejected the type annotation;
    - `@SnippetParameters` (sec-externalsnippetparameters): the code of bracket matching of the type
      parameters when [TS] is true (step 2), `expected_token` when no `(` follows (step 3) or, for
      a parameter list that the parser rejects, when counting its parentheses does not find the
      end of the list (steps 5 and 6); otherwise `js_parse_error` (step 6);
    - otherwise `js_parse_error` (notation.syntax-error.js-parse-error). The parser's own codes,
      such as `unexpected_eof` of sec-externallexicaldeclaration step 3, which depends on where the
      parser fails, are not modelled (sec-annex-d-syntax-simplifications). -/
def extCode (S : Array Nat) (X : Ext) (ts : Bool) (x : External) (i : Nat) : String :=
  match x with
  | .pattern =>
    match identifierEnd S X i with
    | some e =>
      -- a template reserved word: `IdentifierReservedWord` matches exactly the name
      match interp grammar S X (fuel S.size) (.ref NT.IdentifierReservedWord) i [] with
      | some (some (j, _, _)) => if j == e then "unexpected_reserved_word" else "js_parse_error"
      | _ => "js_parse_error"
    | none =>
      let c := cpAt S i
      if c != 123 && c != 91 then "expected_pattern"
      else
        match bracketScan S (S.size + 1) (i + 1) [.bracket c] with
        | .fail code => code
        | .close _ => "js_parse_error"
  | .snippetParameters =>
    let afterTp : BracketResult :=
      if ts && cpAt S i == 60 then
        match bracketScan S (S.size + 1) (i + 1) [.angle] with
        | .close k => .close (k + 1)
        | r => r
      else .close i
    match afterTp with
    | .fail code => code
    | .close k =>
      let k := skipWsFrom S S.size k
      if cpAt S k != 40 then "expected_token"
      else
        -- step 5: the parser rejected the list (step 4); the parentheses are counted without
        -- recognizing literals and comments, only to choose the code
        let rec close : Nat → Nat → Nat → Bool
          | 0, _, _ => false
          | n + 1, q, depth =>
            let c := cpAt S q
            if c == 0x110000 then false
            else if c == 41 && depth == 1 then true
            else close n (q + 1) (if c == 40 then depth + 1 else if c == 41 then depth - 1 else depth)
        if close S.size (k + 1) 1 then "js_parse_error" else "expected_token"
  | _ => "js_parse_error"

/-- The default codes of sec-grammar-notation-syntax-errors for a failure `x` at `p`. `strong`
    selects the failures that show that a construct was being read at `p`: every failure except
    a literal that fails at its first code point (an alternative that was not begun). The defaults
    are first applied to those failures, so that, for example, in `{x @}` the expression tag is
    the construct being read (the external nonterminal fails, `js_parse_error`), not the block
    whose `#if` was tried at the same position. -/
def defaultCode (S : Array Nat) (X : Ext) (ts : Bool) (p : Nat) (strong : Bool) (x : Failure) :
    Option String :=
  let frameAt (k : Nat) : Option Nat := (x.stack.find? (·.1 == k)).map (·.2)
  -- notation.identifier.error-expected: no `IdentifierStart` matches where `Identifier` is required
  if frameAt NT.IdentifierStart == some p && frameAt NT.Identifier == some p then
    some "expected_identifier" else
  match x.stack.head?, x.expected with
  -- notation.syntax-error.js-parse-error, and the codes of the external nonterminals
  | _, .ext e i => if parserExternal e then some (extCode S X ts e i) else none
  | some (k, s), .cls =>
    -- `__`, notation.syntax-error.expected-whitespace
    if k == NT.RequiredWhiteSpace then (if s == p then some "expected_whitespace" else none)
    -- notation.identifier.error-expected
    else if (x.stack.find? (·.1 == NT.Identifier)).any (·.2 == p) then some "expected_identifier" else none
  | none, .cls => none
  | _, .lit _ k =>                                              -- notation.syntax-error.expected-token
    if p ≥ S.size || (strong && k == 0) then none else some "expected_token"
  | _, _ => none

/-- The code of the farthest failure: the first failure, in the order in which Match tried them,
    for which the clause of the construct specifies a code (`specificCode`); else the first that
    the defaults decide among the failures of constructs begun at that position, then among all
    (`defaultCode`); `expected_token` when none is decided (sec-grammar-notation-syntax-errors). -/
def classify (S : Array Nat) (X : Ext) (ts : Bool) (f : Farthest) : String :=
  match cssEof S f with
  | some c => c
  | none =>
  match f.fails.findSome? (specificCode S X f.pos) with
  | some c => c
  | none =>
    match f.fails.findSome? (defaultCode S X ts f.pos true) with
    | some c => c
    | none => (f.fails.findSome? (defaultCode S X ts f.pos false)).getD "expected_token"

/-- The description of an expected item, for inspection (sec-grammar-notation-syntax-errors). -/
def Expected.describe : Expected → String
  | .lit cps _ => "\"" ++ cpsToString cps ++ "\""
  | .cls => "class"
  | .ext x _ => "@" ++ (toString (repr x))
  | .backref => "backref"
  | .notMatched => "not"

/-- The leaves of the external nonterminals of a parse tree (`PNode.ext`, sec-match step 4): the
    external nonterminal and the range it matched. -/
def extLeaves : PNode → List (External × Nat × Nat)
  | .ext x a b => [(x, a, b)]
  | .node _ _ _ cs => cs.attach.flatMap fun ⟨c, _⟩ => extLeaves c
termination_by t => sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem ‹c ∈ cs›
  simp only [PNode.node.sizeOf_spec]
  omega

/-- Whether the text that an external nonterminal matched with [TS] true, `S[a, b)`, contains
    TypeScript syntax other than the type parameters of a snippet block
    (notation.syntax-error.ts-retry). The model reads it as: the answer with [TS] false (`X`) at
    the same position is not the same match; for `@SnippetParameters` that begins with `<`, the
    answer with [TS] false at the parameter list, after the type parameters (bracket matching
    with the pair `<>`, sec-externalsnippetparameters step 2, and white space), is not the rest
    of the match. This is an approximation (sec-annex-d-syntax-simplifications): a text that
    parses with [TS] false to the same end is taken to contain no TypeScript syntax. -/
def containsTs (S : Array Nat) (X : Ext) : External × Nat × Nat → Bool
  | (x, a, b) =>
    if x == .snippetParameters && S[a]? == some 60 then
      let close := angleClose S a
      let k := skipWsFrom S S.size (close + 1)
      X .snippetParameters k != some b
    else X x a != some b

/-- The syntax error of a source text that the grammar does not match
    (sec-grammar-notation-syntax-errors), with the retry of notation.syntax-error.ts-retry when
    [TS] is false (`XTs`: the answers of the external nonterminals for [TS] true): when the code
    is `expected_token` or `js_parse_error`, the source text is matched with [TS] true, and the
    text matched by some external nonterminal of that match contains TypeScript syntax other than
    the type parameters of a snippet block (`containsTs`), the code is `js_parse_error`. -/
def syntaxError (S : Array Nat) (X : Ext) (XTs : Option Ext) : SyntaxError :=
  let f := farthest S X
  -- [TS] is true exactly when there is no retry (`XTs = none`, sec-external-nonterminals-ts)
  let code := classify S X XTs.isNone f
  let code := match XTs with
    | some XT =>
      if (code == "expected_token" || code == "js_parse_error") then
        match interp grammar S XT (fuel S.size) (.ref goal) 0 [] with
        | some (some (j, _, ts)) =>
          if j == S.size && (ts.flatMap extLeaves).any (containsTs S X) then "js_parse_error" else code
        | _ => code
      else code
    | none => code
  { code, pos := f.pos, expected := f.fails.map (·.expected.describe),
    stack := (f.fails.head?.map (·.stack.map (ntName ·.1))).getD [] }

end SvelteSyntax.Errors
