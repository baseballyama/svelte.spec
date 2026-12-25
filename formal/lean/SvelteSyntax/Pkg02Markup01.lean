/-
  Annex D.4 (SvelteSyntax), work package 02-markup-01: the codes of the syntax errors of chapter
  02 (sec-fragments-syntax-errors, sec-comments-syntax, sec-expression-tag-syntax,
  sec-elements-syntax, sec-closed-by-end-tag, sec-attributes-syntax, sec-attribute-values).

  The code of a syntax error "is determined by the construct being read where the source text stops
  being matchable" (sec-grammar-notation-syntax-errors). `markupCode` reads that construct from the
  failures that the run of the source text records at the farthest position (`Full.runL`), with one
  rule for each construct of the chapter; a rule asks whether **some** failure there is in the
  construct, whatever the order in which Match tried the alternatives. Where no rule applies, the
  code is that of `Int.classifyInt` (sec-annex-d-syntax-errors-int). `syntaxCode` is the
  classifier that the command `syntax-code` runs.

  What the rules mean for the source text is proved in `Pkg02Markup01Paths.lean` (the failures are
  exactly the failures of the paths of Match at the position where it stops) and
  `Pkg02Markup01Codes.lean` (the requirements).
-/
import SvelteSyntax.RowsFailures

namespace SvelteSyntax.Pkg02Markup01

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full

/-- Whether the invocation `(k, i)` is among the invocations around a failure
    (sec-grammar-notation-syntax-errors). -/
def inside (k i : Nat) (x : Failure) : Bool := x.stack.contains (k, i)

/-- The position after the white space at `i` (`_`, sec-white-space). -/
def afterWs (S : Array Nat) (i : Nat) : Nat := skipWsFrom S S.size i

/-! ## The rules

Each rule looks at one failure `y` at the position `p` where the source text stops being matchable,
and gives the code of the construct that is being read there, or `none` if the failure is not in
that construct. -/

/-- The start of the comment in whose content or closing `-->` the failure is
    (markup.comment.unterminated, sec-comments-syntax): the innermost invocation is `Comment` at a
    position with the text `<!--`. -/
def commentAt (S : Array Nat) (x : Failure) : Option Nat :=
  match x.stack with
  | (k, s) :: _ => if k == NT.Comment && hasAt S s "<!--" then some s else none
  | [] => none

/-- markup.comment.unterminated, markup.error.expected-token: the end of the source text in a
    comment that has content after `<!--`. -/
def commentRule (S : Array Nat) (p : Nat) (y : FailureL) : Option String :=
  if S.size ≤ p && (commentAt S y.fail).any (fun s => s + 4 != p) then some "expected_token" else none

/-- markup.comment.unterminated, markup.error.unexpected-eof: the end of the source text
    immediately after `<!--`. -/
def commentStartRule (S : Array Nat) (p : Nat) (y : FailureL) : Option String :=
  if S.size ≤ p && (commentAt S y.fail).any (fun s => s + 4 == p) then some "unexpected_eof" else none

/-- attr.value.block, markup.textarea.block: the tag `{#` (`block_invalid_placement`) or `{@`
    (`tag_invalid_placement`) where a value or the content of a `textarea` has an expression. -/
def placementRule (S : Array Nat) (p : Nat) (y : FailureL) : Option String :=
  if 1 ≤ p && cpAt S (p - 1) == 123 && inside NT.AttributeValueExpression (p - 1) y.fail then
    if cpAt S p == 35 then some "block_invalid_placement"
    else if cpAt S p == 64 then some "tag_invalid_placement"
    else none
  else none

/-- The tags of an expression in the markup and in a start tag (sec-expression-tag-syntax,
    sec-attributes-syntax, sec-attribute-values): the nonterminals `"{" _ ... @Expression _ "}"`. -/
def expressionTags : List Nat :=
  [NT.ExpressionTag, NT.AttributeValueExpression, NT.SpreadAttribute, NT.AttachTag]

/-- markup.error.expected-token: the `}` after the expression of an expression tag, or after the
    identifier of an attribute shorthand (attr.syntax.shorthand-invalid), is missing. -/
def braceRule (y : FailureL) : Option String :=
  match y.fail.stack, y.fail.expected with
  | (k, _) :: _, .lit [125] _ =>
    if expressionTags.contains k || k == NT.AttributeShorthand then some "expected_token" else none
  | _, _ => none

/-- markup.expression-tag.empty, markup.error.expression-runs-on: the text at the expression of an
    expression tag has no prefix that parses as an expression. -/
def expressionRule (y : FailureL) : Option String :=
  match y.fail.stack, y.fail.expected with
  | (k, _) :: _, .ext .expression _ => if expressionTags.contains k then some "js_parse_error" else none
  | _, _ => none

/-- markup.expression-tag.reserved-start: the source text stops after `{/` where the next code point
    begins a JavaScript comment: the tag is an expression tag without an expression, although the
    close tag of a block (`y`) was read one code point further. -/
def commentTagRule (S : Array Nat) (p : Nat) (y : FailureL) : Option String :=
  match y.fail.stack, y.fail.expected with
  | (k, _) :: _, .lit (47 :: _) _ =>
    if 1 ≤ p && cpAt S (p - 1) == 47 && (cpAt S p == 47 || cpAt S p == 42) && tags.contains k then
      some "js_parse_error" else none
  | _, _ => none

/-- attr.syntax.shorthand-invalid: a reserved word where a shorthand requires an identifier
    (sec-identifier-syntax). -/
def reservedRule (y : FailureL) : Option String :=
  match y.fail.stack, y.fail.expected with
  | (k, _) :: (k', _) :: _, .notMatched =>
    if k == NT.Identifier && k' == NT.AttributeShorthand then some "unexpected_reserved_word" else none
  | _, _ => none

/-- Whether the item of a start tag at `s` begins with `{` that is not followed, after white space,
    by `...`, `@attach` or an identifier (attr.syntax.shorthand-invalid). -/
def emptyShorthandAt (S : Array Nat) (X : Ext) (s : Nat) : Bool :=
  let v := afterWs S (s + 1)
  cpAt S s == 123 && !hasAt S v "..." && !hasAt S v "@attach" && !isIdentifierStartAt S X v

/-- attr.syntax.shorthand-invalid: `emptyShorthandAt` holds for the item being read. -/
def shorthandRule (S : Array Nat) (X : Ext) (y : FailureL) : Option String :=
  if y.fail.stack.any fun (k, s) => k == NT.StartTagItem && emptyShorthandAt S X s then
    some "attribute_empty_shorthand" else none

/-- markup.self-closing.space, markup.error.expected-token: the source text stops after a `/` in a
    start tag that begins neither a comment nor `/>`. -/
def slashRule (p : Nat) (y : FailureL) : Option String :=
  match y.fail.stack, y.fail.expected with
  | (k, s) :: _, .lit (47 :: _) _ =>
    if k == NT.StartTagComment && s + 1 == p then some "expected_token" else none
  | _, _ => none

/-- attr.value.empty-unquoted: an attribute value is required at `p` and none begins there. -/
def valueRule (S : Array Nat) (p : Nat) (y : FailureL) : Option String :=
  if p < S.size && inside NT.AttributeValue p y.fail then some "expected_attribute_value" else none

/-- attr.syntax.quote-without-equals: a quote after an attribute name without `=`, where the
    lookahead `!["']` of `Attribute` fails. -/
def quoteRule (S : Array Nat) (p : Nat) (y : FailureL) : Option String :=
  match y.fail.stack, y.fail.expected with
  | (k, _) :: _, .notMatched =>
    if k == NT.Attribute && (cpAt S p == 34 || cpAt S p == 39) then some "expected_token" else none
  | _, _ => none

/-- The element productions of the markup, which require `/>` or `>` after `StartTag`
    (sec-elements-syntax, sec-component-elements-syntax, sec-special-elements-syntax-grammar). -/
def elementProductions : List Nat :=
  [NT.RegularElement, NT.RegularElementOmittedEnd, NT.ComponentElement, NT.SpecialElementTag]

/-- markup.error.expected-token: the `>` or `/>` that ends a start tag is missing, before the end of
    the source text. -/
def startTagEndRule (S : Array Nat) (p : Nat) (y : FailureL) : Option String :=
  match y.fail.stack, y.fail.expected with
  | (k, _) :: _, .lit cps _ =>
    if p < S.size && (cps == [62] || cps == [47, 62]) && elementProductions.contains k then
      some "expected_token" else none
  | _, _ => none

/-- markup.name.invalid, the empty name: a node that begins with `<` followed by white space or
    `>`. -/
def nameRule (S : Array Nat) (p : Nat) (y : FailureL) : Option String :=
  if 1 ≤ p && cpAt S (p - 1) == 60 && (isWs (cpAt S p) || cpAt S p == 62) &&
      inside NT.Node (p - 1) y.fail then some "tag_invalid_name" else none

/-- The start of the end tag at which the source text stops (markup.void.end-tag,
    html.autoclose.end-tag-error): the failure is in an `EndTag`, or just after the `<` of a node
    that begins with `</`. -/
def endTagOf (S : Array Nat) (p : Nat) (x : Failure) : Option Nat :=
  (x.stack.find? fun (k, t) =>
    (k == NT.EndTag || (k == NT.Node && t + 1 == p)) && cpAt S t == 60 && cpAt S (t + 1) == 47).map (·.2)

/-- The position after the name that begins at `i`, and after the white space that follows it
    (HandleEndTag, sec-closed-by-end-tag). -/
def nameEnd (S : Array Nat) : Nat → Nat → Nat
  | 0, i => i
  | n + 1, i =>
    let c := cpAt S i
    if c == 0x110000 || isWs c || c == 47 || c == 62 then i else nameEnd S n (i + 1)

/-- Whether the end tag at `t` ends with `>` after its name and optional white space
    (markup.error.expected-token, HandleEndTag). -/
def endTagClosed (S : Array Nat) (t : Nat) : Bool :=
  cpAt S (afterWs S (nameEnd S S.size (t + 2))) == 62

/-- The code of the end tag at `t` that closes nothing (HandleEndTag, sec-closed-by-end-tag): the
    `>` is required first (`expected_token`, markup.error.expected-token; `unexpected_eof` if the
    source text ends before the name of the end tag, markup.error.unexpected-eof), then a void element name
    is rejected (markup.void.end-tag), and otherwise the end tag reached a node that is not a
    regular element: `element_invalid_closing_tag_autoclosed` if lastAutoClosed (`last`) names it,
    and otherwise `element_invalid_closing_tag`. -/
def endTagCode (S : Array Nat) (t : Nat) (last : Option AutoClosed) : String :=
  if !endTagClosed S t then
    if S.size ≤ afterWs S (t + 2) then "unexpected_eof" else "expected_token"
  else if isVoidName (endTagName S t) then "void_element_invalid_content"
  else if last.any fun a => a.tag == endTagName S t then "element_invalid_closing_tag_autoclosed"
  else "element_invalid_closing_tag"

/-- markup.void.end-tag, html.autoclose.end-tag-error, html.autoclose.end-tag-error-autoclosed. -/
def endTagRule (S : Array Nat) (p : Nat) (y : FailureL) : Option String :=
  (endTagOf S p y.fail).map fun t => endTagCode S t y.last

/-- The innermost open construct (sec-blocks-syntax-errors) around the position `t`: the first
    element or block among the invocations `s` that began before `t`. -/
def openAt (t : Nat) (s : List (Nat × Nat)) : Option Nat :=
  (s.find? fun (k, i) => decide (i < t) &&
    (regularElements.contains k || otherElements.contains k || blocks.contains k)).map (·.1)

/-- markup.error.block-close-in-element: the source text stops at a block close tag
    (`block_unexpected_close`) or a block continuation (`block_invalid_continuation_placement`)
    that begins a node whose innermost open construct is a regular element. -/
def blockTagRule (S : Array Nat) (p : Nat) (y : FailureL) : Option String :=
  match tagAt S p with
  | none => none
  | some (t, u) =>
    if inside NT.Node t y.fail && (openAt t y.fail.stack).any regularElements.contains then
      if cpAt S u == 47 then some "block_unexpected_close"
      else if cpAt S u == 58 then some "block_invalid_continuation_placement"
      else none
    else none

/-- attach.whitespace, notation.syntax-error.expected-whitespace: the source text ends immediately
    after `{@attach` in a start tag, where white space is required. This is more specific than
    markup.error.unexpected-eof. -/
def attachSpaceRule (S : Array Nat) (p : Nat) (y : FailureL) : Option String :=
  match y.fail.stack with
  | (k, s) :: (k', _) :: _ =>
    if S.size ≤ p && k == NT.RequiredWhiteSpace && s == p && k' == NT.AttachTag then
      some "expected_whitespace" else none
  | _ => none

/-- markup.error.unexpected-eof: the end of the source text immediately after the `<` of a node, or
    inside a start tag (one of the nonterminals of `Errors.startTagParts` is being matched, which
    includes attribute values, attr.value.eof). -/
def startTagEofRule (S : Array Nat) (p : Nat) (y : FailureL) : Option String :=
  if S.size ≤ p && ((1 ≤ p && cpAt S (p - 1) == 60 && inside NT.Node (p - 1) y.fail) ||
      y.fail.stack.any fun (k, _) => startTagParts.contains k) then some "unexpected_eof" else none

/-- markup.textarea.eof, markup.error.unexpected-eof: the end of the source text in the content of a
    `textarea` element. -/
def textareaRule (S : Array Nat) (p : Nat) (y : FailureL) : Option String :=
  if S.size ≤ p && y.fail.stack.any fun (k, _) => k == NT.RegularElementTextareaContent then
    some "unexpected_eof" else none

/-- markup.raw-text.unterminated, markup.error.expected-token: the end of the source text in the
    content of a nested `script` or `style` element. The terminals `.` and `</` that
    `RegularElement` itself contains occur only there. -/
def rawTextRule (S : Array Nat) (p : Nat) (y : FailureL) : Option String :=
  match y.fail.stack, y.fail.expected with
  | (k, _) :: _, .cls | (k, _) :: _, .lit [60, 47] _ =>
    if S.size ≤ p && k == NT.RegularElement then some "expected_token" else none
  | _, _ => none

/-- markup.error.element-unclosed, html.autoclose.unclosed: a node is read at the end of the source
    text, and the innermost open construct is a regular element. -/
def elementOpenRule (S : Array Nat) (p : Nat) (y : FailureL) : Option String :=
  if S.size ≤ p && inside NT.Node p y.fail && (openAt p y.fail.stack).any regularElements.contains then
    some "element_unclosed" else none

/-- markup.error.element-unclosed: as `elementOpenRule`, where the innermost open construct is a
    component, a special element or a block. -/
def blockOpenRule (S : Array Nat) (p : Nat) (y : FailureL) : Option String :=
  if S.size ≤ p && inside NT.Node p y.fail && (openAt p y.fail.stack).isSome then
    some "block_unclosed" else none

/-- **The rules of chapter 02**, in the order in which the reading strategy of sec-source-text meets
    the errors. -/
def rules (S : Array Nat) (X : Ext) (p : Nat) : List (FailureL → Option String) :=
  [commentRule S p, commentStartRule S p, placementRule S p, braceRule, expressionRule,
   commentTagRule S p, reservedRule, shorthandRule S X, slashRule p, valueRule S p, quoteRule S p,
   startTagEndRule S p, nameRule S p, endTagRule S p, blockTagRule S p, attachSpaceRule S p,
   startTagEofRule S p, textareaRule S p, rawTextRule S p, elementOpenRule S p, blockOpenRule S p]

/-- The code of chapter 02 for the failures `fs` at the position `p` where the source text stops
    being matchable: that of the first rule that applies to some failure. -/
def markupCode (S : Array Nat) (X : Ext) (p : Nat) (fs : List FailureL) : Option String :=
  (rules S X p).findSome? fun r => fs.findSome? r

/-! ## The classifier -/

/-- The code of a syntax error from the farthest failure (sec-grammar-notation-syntax-errors): the
    code of a failure of `@LexicalDeclaration` (decl.invalid-type, sec-externallexicaldeclaration),
    then the rules of chapter 02 (`markupCode`), then the classifier of the other chapters. -/
def classifyMarkup (S : Array Nat) (X : Ext) (ts : Bool) (D : DeclOracle) (fl : FarthestL) : String :=
  match Int.declCodeInt S X D fl.decls with
  | some c => c
  | none =>
    match markupCode S X fl.pos fl.fails with
    | some c => c
    | none => Int.classifyInt S X ts D fl

/-- Whether a comment that is being read reaches the end of the source text without `-->`
    (markup.comment.unterminated). The grammar rejects such a text too; this test does not depend
    on what its other productions read at the `<!--`. -/
def commentOpen (S : Array Nat) (fl : FarthestL) : Bool :=
  S.size ≤ fl.pos && fl.fails.any fun y => (commentAt S y.fail).isSome

/-- The code of the syntax error of a source text with the fuel `n`
    (sec-grammar-notation-syntax-errors): `none` when the grammar matches the whole source text and
    no comment is unterminated; otherwise the code of `classifyMarkup` with the retry of
    notation.syntax-error.ts-retry. -/
def syntaxCodeWith (n : Nat) (S : Array Nat) (X : Ext) (XTs : Option Ext) (D : DeclOracle) :
    Option String :=
  let (r, fl) := runL S X n
  if acceptedL S.size r && !commentOpen S fl then none
  else some (tsRetry S X XTs n (classifyMarkup S X XTs.isNone D fl))

/-- **The code of the syntax error of a source text** (sec-grammar-notation-syntax-errors), with the
    fuel `Generated.fuel |S|`, or `none` if there is no syntax error. -/
def syntaxCode (S : Array Nat) (X : Ext) (XTs : Option Ext) (D : DeclOracle) : Option String :=
  syntaxCodeWith (fuel S.size) S X XTs D

end SvelteSyntax.Pkg02Markup01
