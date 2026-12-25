/-
  Annex D.4 (SvelteSyntax), work package 09-control-flow-01: the codes of the syntax errors at
  block tags (sec-blocks-syntax-errors, sec-each-block-syntax, sec-await-block-syntax,
  key.no-continuation), read from the frames of a failure.

  The classifier `Int.classifyInt` finds the tag of a failure by scanning the source text
  backwards from the farthest position (`Errors.tagAt`), and so misses the tag when the code point
  at the farthest position is itself a marker (`{##`, `{#:`, `{#i#`), where it gives
  `expected_token` instead of `expected_block_type` (block.unknown-type). The rules of this file
  use the nonterminal invocations of the failure instead: the tag being read is the innermost
  block tag nonterminal on the stack, with no content around the failure inside it, and its
  position is the position of that invocation. Each rule reads one failure, so the code does not
  depend on the order in which Match tries the alternatives at the farthest position:

  - `unknownType` (block.unknown-type), `invalidPlacement` (block.invalid-placement),
    `unclosed` (block.unclosed), `misplaced` (block.continuation-placement, key.no-continuation,
    block.close-unexpected);
  - `tagStrong` and `tagWeak`: the defaults of sec-grammar-notation-syntax-errors and the codes
    of the external nonterminals inside a block tag (block.close-mismatch, block.expression,
    block.eof-in-tag, each.pattern, each.index-identifier, await.pattern).

  Where no rule applies, the classifier is `Int.classifyInt` (`classifyBlk_eq_int`). The theorems
  about source texts are in `Pkg09ControlFlow01Theorems.lean`.
-/
import SvelteSyntax.SyntaxIntErrors

namespace SvelteSyntax.Pkg09ControlFlow01

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.Int

/-- The position of the marker of a tag whose `{` is at `t`: the first position after `t` that is
    not white space (sec-blocks-syntax). -/
def markerOf (S : Array Nat) (t : Nat) : Nat := skipWsFrom S S.size (t + 1)

/-- The names of the blocks (block.unknown-type). -/
def blockNames : List String := ["if", "each", "await", "key", "snippet"]

/-- The elements of any kind (sec-elements) as nonterminals. -/
def elementNTs : List Nat := regularElements ++ otherElements

/-- Whether a nonterminal is an element or a block: the constructs of "innermost open construct"
    (sec-blocks-syntax-errors). -/
def isConstruct (k : Nat) : Bool := elementNTs.contains k || blocks.contains k

/-- The innermost element or block on the stack of a failure, if any
    (sec-blocks-syntax-errors). -/
def innermost (stk : List (Nat × Nat)) : Option (Nat × Nat) := stk.find? fun f => isConstruct f.1

/-- The nonterminals of the block tags that have no code of their own for a clause that the block
    does not allow (sec-blocks-syntax). -/
def closers : List Nat :=
  [NT.IfBlockClose, NT.EachBlockClose, NT.KeyBlockClose, NT.AwaitBlockClose, NT.SnippetBlockClose]

/-- The nonterminals that begin with a block tag (sec-blocks-syntax). -/
def blockTags : List Nat :=
  blocks ++ closers ++ [NT.IfBlockElseIf, NT.IfBlockElse, NT.EachBlockElse, NT.AwaitBlockThen,
    NT.AwaitBlockCatch]

/-- The innermost block tag or content on the stack of a failure: when it is a block tag, the
    failure is inside that tag, and otherwise it is outside every block tag
    (block.eof-in-tag). -/
def readTag (stk : List (Nat × Nat)) : Option (Nat × Nat) :=
  stk.find? fun f => blockTags.contains f.1 || contents.contains f.1

/-- block.unknown-type: a block was tried at `{`, optional white space and `#`, and no block name
    follows `#`. -/
def unknownType (S : Array Nat) (x : Failure) : Option String :=
  match readTag x.stack with
  | some (k, t) =>
    if blocks.contains k && cpAt S t == 123 && cpAt S (markerOf S t) == 35 &&
        !(blockNames.any (hasAt S (markerOf S t + 1))) then some "expected_block_type"
    else none
  | none => none

/-- block.invalid-placement: the expression in an attribute value or in the content of a
    `textarea` was tried at `{` immediately followed by `#`. -/
def invalidPlacement (S : Array Nat) (x : Failure) : Option String :=
  match x.stack.find? (fun f => f.1 == NT.AttributeValueExpression) with
  | some (_, t) =>
    if cpAt S t == 123 && cpAt S (t + 1) == 35 then some "block_invalid_placement" else none
  | none => none

/-- A comment that is begun before the end `p` of the source text, with a text after `<!--`, and is
    not closed there (sec-comments-syntax): its code is not that of an open construct around it. -/
def inComment (p : Nat) (x : Failure) : Bool :=
  x.stack.head?.any fun f => f.1 == NT.Comment && f.2 + 4 < p

/-- A comment that is not closed at the end of the source text: `expected_token`, the code of a literal
    that is missing (sec-grammar-notation-syntax-errors). Otherwise block.unclosed: a node was tried at the end of the source text, and the innermost open
    construct is a block or a regular element (the invocations begun at the end itself, such as that of `IfBlock` for
    the node that is tried there, are not open). -/
def unclosed (S : Array Nat) (p : Nat) (x : Failure) : Option String :=
  if p ≥ S.size && inComment p x then some "expected_token"
  else if p ≥ S.size && x.stack.contains (NT.Node, p) then
    match innermost (x.stack.filter (·.2 < p)) with
    | some (k, _) => if blocks.contains k then some "block_unclosed"
      else if regularElements.contains k then some "element_unclosed" else none
    | none => none
  else none

/-- block.continuation-placement (with key.no-continuation) and block.close-unexpected: an
    expression tag was tried where a node is read, and its `!ExpressionTagReservedStart` failed
    at `:` or `/`: a continuation or closing tag that the innermost open construct does not
    read. -/
def misplaced (S : Array Nat) (p : Nat) (x : Failure) : Option String :=
  if x.expected == .notMatched && (x.stack.head?.map (·.1)) == some NT.ExpressionTag then
    let inner := (innermost x.stack).map (·.1)
    if cpAt S p == 58 then
      if inner == some NT.IfBlock || inner == some NT.EachBlock || inner == some NT.AwaitBlock then none
      else some "block_invalid_continuation_placement"
    else if cpAt S p == 47 then
      if inner.any blocks.contains then none else some "block_unexpected_close"
    else none
  else none

/-- The start of the expression of `{:else if` with the marker at `u`, when the text there is
    `:else`, white space, `if` and white space or the end of the source text
    (sec-if-block-syntax). -/
def elseIfStart (S : Array Nat) (u : Nat) : Option Nat :=
  let w := skipWsFrom S S.size (u + 5)
  if hasAt S u ":else" && w != u + 5 && hasAt S w "if" && (isWs (cpAt S (w + 2)) || w + 2 ≥ S.size) then
    some (skipWsFrom S S.size (w + 2))
  else none

/-- Whether the `/` at `u` begins a comment of an expression, not a closing tag
    (sec-blocks-syntax-errors, block.close-unexpected: `/` not followed by `/` or `*`). -/
def commentAt (S : Array Nat) (u : Nat) : Bool := cpAt S (u + 1) == 47 || cpAt S (u + 1) == 42

/-- Whether the failure at `p` is inside a block tag, after its marker, and no rule for the
    continuation tags of a block (if.continuation-precedence, each.continuation-precedence,
    await.continuation-precedence) can apply: in an opening or closing tag after the marker, in
    `{:then` or `{:catch` after the keyword where the block allows that clause, and in `{:else if`
    from its expression on (block.expression, block.eof-in-tag, block.close-mismatch). -/
def inTag (S : Array Nat) (p : Nat) (x : Failure) : Bool :=
  match readTag x.stack with
  | some (k, t) =>
    let u := markerOf S t
    if blocks.contains k || closers.contains k then u < p && !(closers.contains k && commentAt S u)
    else if k == NT.AwaitBlockThen then u + 5 ≤ p
    else if k == NT.AwaitBlockCatch then u + 6 ≤ p
    else if k == NT.IfBlockElseIf then (elseIfStart S u).any (· ≤ p)
    else false
  | none => false

/-- The code of a failure inside a block tag that shows what was being read: the code of an
    external nonterminal (`Errors.extCode`), `unexpected_reserved_word` and `expected_identifier`
    of `Identifier`, `expected_whitespace` where `__` begins, and `expected_token` for a literal
    that was begun (sec-grammar-notation-syntax-errors, sec-external-nonterminals). -/
def strongCode (S : Array Nat) (X : Ext) (ts : Bool) (p : Nat) (x : Failure) : Option String :=
  let at_ (k : Nat) : Bool := x.stack.contains (k, p)
  match x.expected with
  | .ext e i =>
    if parserExternal e then some (extCode S X ts e i)
    else if at_ NT.IdentifierStart && at_ NT.Identifier then some "expected_identifier" else none
  | .notMatched =>
    if (x.stack.head?.map (·.1)) == some NT.Identifier then some "unexpected_reserved_word" else none
  | .cls => if x.stack.head? == some (NT.RequiredWhiteSpace, p) then some "expected_whitespace" else none
  | .lit _ k =>
    if at_ NT.IdentifierStart && at_ NT.Identifier then some "expected_identifier"
    else if k == 0 then none else some "expected_token"
  | .backref => none

/-- `strongCode` inside a block tag (block.expression, block.eof-in-tag). -/
def tagStrong (S : Array Nat) (X : Ext) (ts : Bool) (p : Nat) (x : Failure) : Option String :=
  if inTag S p x then strongCode S X ts p x else none

/-- Whether the end of the source text is reached inside a continuation tag that the block allows,
    after its marker (block.eof-in-tag). -/
def eofInClause (S : Array Nat) (p : Nat) (x : Failure) : Bool :=
  p ≥ S.size && match readTag x.stack with
  | some (k, t) => [NT.IfBlockElseIf, NT.IfBlockElse, NT.EachBlockElse, NT.AwaitBlockThen,
      NT.AwaitBlockCatch].contains k && markerOf S t < p
  | none => false

/-- A literal that a block tag expects at the farthest position: `expected_token`
    (block.expression, block.close-mismatch, block.eof-in-tag). -/
def tagWeak (S : Array Nat) (p : Nat) (x : Failure) : Option String :=
  if inTag S p x || eofInClause S p x then
    match x.expected with
    | .lit _ _ => some "expected_token"
    | _ => none
  else none

/-- Whether the failure at `p` is that of a closing tag at the second code point of `{//` or `{/*`: an
    expression that begins with a comment is there, not a closing tag (sec-blocks-syntax), and no
    failure of the expression is after it. -/
def inCommentTag (S : Array Nat) (p : Nat) (x : Failure) : Bool :=
  match readTag x.stack with
  | some (k, t) => closers.contains k && commentAt S (markerOf S t) && p == markerOf S t + 1
  | none => false

/-- The code that the rules of sec-blocks-syntax-errors give for one failure: the first of the
    rules above, except `tagWeak`, that applies. -/
def blockCode (S : Array Nat) (X : Ext) (ts : Bool) (p : Nat) (x : Failure) : Option String :=
  (unknownType S x).or ((invalidPlacement S x).or ((unclosed S p x).or
    ((misplaced S p x).or (tagStrong S X ts p x))))

/-- The code of a syntax error from the farthest failure (sec-grammar-notation-syntax-errors): the
    code of a failure of `@LexicalDeclaration` (`Int.declCodeInt`); then the rules of
    sec-blocks-syntax-errors on the failures (`blockCode`, then `tagWeak`); `js_parse_error` for an
    expression that begins with a comment and is not read (`inCommentTag`); otherwise
    `Int.classifyInt`. -/
def classifyBlk (S : Array Nat) (X : Ext) (ts : Bool) (D : DeclOracle) (fl : FarthestL) : String :=
  match declCodeInt S X D fl.decls with
  | some c => c
  | none =>
    match fl.fails.findSome? (fun x => blockCode S X ts fl.pos x.fail) with
    | some c => c
    | none =>
      match fl.fails.findSome? (fun x => tagWeak S fl.pos x.fail) with
      | some c => c
      | none => if fl.fails.any (fun x => inCommentTag S fl.pos x.fail) then "js_parse_error"
        else classifyInt S X ts D fl

/-- The syntax error of a source text with the fuel `n` (sec-grammar-notation-syntax-errors), as
    `Int.syntaxErrorIntWith` with `classifyBlk`. -/
def syntaxErrorBlkWith (n : Nat) (S : Array Nat) (X : Ext) (XTs : Option Ext) (D : DeclOracle) :
    Option SyntaxError :=
  let (r, fl) := runL S X n
  if acceptedL S.size r then none
  else
    let code := tsRetry S X XTs n (classifyBlk S X XTs.isNone D fl)
    some { code, pos := fl.pos, expected := fl.fails.map (·.fail.expected.describe),
           stack := (fl.fails.head?.map (·.fail.stack.map (ntName ·.1))).getD [] }

/-- The syntax error of a source text with the fuel `Generated.fuel |S|`
    (sec-grammar-notation-syntax-errors). The command `ast-blocks` runs it. -/
def syntaxErrorBlk (S : Array Nat) (X : Ext) (XTs : Option Ext) (D : DeclOracle) :
    Option SyntaxError :=
  syntaxErrorBlkWith (fuel S.size) S X XTs D

/-- Where no rule of this file applies to a failure, the classifier is `Int.classifyInt`
    (sec-grammar-notation-syntax-errors). -/
theorem classifyBlk_eq_int (S : Array Nat) (X : Ext) (ts : Bool) (D : DeclOracle) (fl : FarthestL)
    (h : ∀ x ∈ fl.fails, blockCode S X ts fl.pos x.fail = none ∧ tagWeak S fl.pos x.fail = none ∧
      inCommentTag S fl.pos x.fail = false) :
    classifyBlk S X ts D fl = classifyInt S X ts D fl := by
  have h1 : fl.fails.findSome? (fun x => blockCode S X ts fl.pos x.fail) = none :=
    List.findSome?_eq_none_iff.mpr fun x hx => (h x hx).1
  have h2 : fl.fails.findSome? (fun x => tagWeak S fl.pos x.fail) = none :=
    List.findSome?_eq_none_iff.mpr fun x hx => (h x hx).2.1
  have h3 : fl.fails.any (fun x => inCommentTag S fl.pos x.fail) = false :=
    List.any_eq_false.mpr fun x hx => by rw [(h x hx).2.2]; simp
  unfold classifyBlk
  cases hd : declCodeInt S X D fl.decls with
  | some c => unfold classifyInt; rw [hd]
  | none => simp only [h1, h2, h3, Bool.false_eq_true, ite_false]

/-- **A code exactly for the rejected source texts** (sec-grammar-notation-syntax-errors,
    notation.grammar.whole-input), as `Int.syntaxErrorInt_none_iff`. -/
theorem syntaxErrorBlk_none_iff (S : Array Nat) (X : Ext) (XTs : Option Ext) (D : DeclOracle)
    (hX : ExtSound External.mayBeEmpty S X) :
    syntaxErrorBlk S X XTs D = none ↔ ∃ Γ, Match grammar S X (.ref goal) 0 [] (some (S.size, Γ)) := by
  rw [← syntaxErrorInt_none_iff S X XTs D hX]
  unfold syntaxErrorBlk syntaxErrorBlkWith syntaxErrorInt syntaxErrorIntWith
  rcases runL S X (fuel S.size) with ⟨r, fl⟩
  simp only
  split <;> simp

end SvelteSyntax.Pkg09ControlFlow01
