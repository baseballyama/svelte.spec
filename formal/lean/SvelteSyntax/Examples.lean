/-
  Annex D.4 (SvelteSyntax): build-time checks of the interpreter on the generated grammar
  (sec-grammar-notation-goal) and of the `parse` and `ast` commands, on small components.
-/
import SvelteSyntax.Parse
import SvelteSyntax.Ast

namespace SvelteSyntax.Examples

open SvelteSyntax SvelteCore Lean

/-- Parse `src` from `Component` with the given answers of the external nonterminals
    (`(external, start, end)`), and return whether it matched and the full parse tree as JSON
    (sec-grammar-notation-goal), or the error of the command. -/
def runFull (src : String) (exts : List (External × Nat × Nat)) : Except String (Bool × Json) :=
  let inp : ParseInput :=
    { source := some src, units := none, externals := some (exts.map fun (x, a, b) => ⟨x, a, some b⟩),
      start := none, «prefix» := none, full := some true }
  match runParse inp with
  | .ok j => .ok ((j.getObjValAs? Bool "ok").toOption.getD false, j.getObjValD "tree")
  | .error e => .error e

/-- Whether `src` is matched by the grammar with the given answers (sec-grammar-notation-goal). -/
def run (src : String) (exts : List (External × Nat × Nat)) : Option Bool :=
  match runFull src exts with
  | .ok (ok, _) => some ok
  | .error _ => none

/-- The name, start and end of the root of a parse tree (sec-grammar-notation-goal). -/
def root (t : Json) : Option (String × Nat × Nat) := do
  let n ← (t.getArrVal? 0).toOption
  return (← (n.getObjValAs? String "name").toOption, ← (n.getObjValAs? Nat "start").toOption,
    ← (n.getObjValAs? Nat "end").toOption)

-- Text and an element with a matching end tag (sec-grammar-notation-captures): the whole input is
-- matched, and the root of the tree is the invocation of the goal symbol `Component` on S[0, 8).
#guard (match runFull "<p>a</p>" [] with
  | .ok (ok, t) => ok && root t == some ("Component", 0, 8)
  | .error _ => false)

-- An expression tag: `@Expression` answered by the table (sec-external-nonterminals).
#guard run "{x}" [(.expression, 1, 2)] == some true

-- Without an answer, the external fails, and so does the component.
#guard run "{x}" [] == some false

-- The end tag must repeat the name of the start tag (`$=tag`): `</b>` does not close `<a>`.
#guard run "<a></b>" [] == some false
#guard run "<a><b></b></a>" [] == some true

-- An omitted end tag: a `p` is closed by a following `div` start tag (sec-elements).
#guard run "<div><p>a<div></div></div>" [] == some true

-- An if block (sec-if-block).
#guard run "{#if x}a{:else}b{/if}" [(.expression, 5, 6)] == some true

-- An answer that the specification does not allow is rejected, not run
-- (sec-external-nonterminals-conventions, sec-external-unicode): an empty match of
-- `@UnicodeIDContinue`, an end before the start, an end beyond the input.
#guard run "<Ab/>" [(.unicodeIDContinue, 2, 2)] == none
#guard run "{x}" [(.expression, 2, 1)] == none
#guard run "{x}" [(.expression, 1, 9)] == none
-- An empty `@StyleSheet` or `@Program` is allowed (sec-externalstylesheet, sec-externalprogram).
#guard (run "<style></style>" [(.styleSheet, 7, 7)]).isSome

/-- A grammar for the hidden nonterminals: `A ::= _H`, `_H ::= B`, `B ::= "b"`
    (sec-grammar-notation-productions). -/
def hiddenGrammar : Grammar :=
  { names := #["A", "_H", "B"], rules := #[.ref 1, .ref 2, .lit [98] false], captures := #[] }

-- A hidden nonterminal does not appear in the parse tree; the invocations made while matching it
-- do (sec-grammar-notation-productions, sec-grammar-notation-goal).
#guard (match interp hiddenGrammar #[98] (fun _ _ => none) 10 (.ref 0) 0 [] with
  | some (some (1, _, [.node 0 0 1 [.node 2 0 1 []]])) => true
  | _ => false)

/-! ## The `ast` command: preprocessing, abstract syntax, syntax error codes -/

/-- An item of `ast` with the given answers of the external nonterminals (sec-annex-d-syntax-ast). -/
def astItem (src : String) (exts : List (External × Nat × Nat)) : AstItem :=
  { source := some src, units := none, externals := some (exts.map fun (x, a, b) => ⟨x, a, some b⟩),
    externalsTs := none, ts := none, fragments := none }

/-- The value at a path of object keys and array indices (written as numerals) (sec-annex-d-syntax-ast). -/
def path (j : Json) : List String → Option Json
  | [] => some j
  | k :: ks =>
    match k.toNat?, j with
    | some n, .arr a => a[n]? >>= (path · ks)
    | _, _ => (j.getObjVal? k).toOption >>= (path · ks)

/-- The value at `ks` of the output of `ast` for one item, with the named character references
    `refs` (sec-decodecharacterreferences). -/
def astAt (refs : List (String × Nat)) (it : AstItem) (ks : List String) : Option Json :=
  match runAst (refsOf (some refs) (some [("NotEqualTilde;", 0x2242, 0x338)])) it with
  | .ok j => path j ks
  | .error _ => none

/-- The string at a path of the JSON output of `ast`, for the checks below (sec-annex-d-syntax-ast). -/
def strAt (refs : List (String × Nat)) (it : AstItem) (ks : List String) : Option String :=
  (astAt refs it ks) >>= fun j => j.getStr?.toOption

-- PreprocessComponentSource (source.bom.leading, source.trailing-whitespace): a leading U+FEFF and
-- the trailing white space (here U+00A0 and a line feed) are not part of [[Source]].
#guard astAt [] (astItem "\uFEFF<p>a</p>\u00A0\n" []) ["length"] == some (toJson 8)
#guard strAt [] (astItem "\uFEFF<p>a</p>\u00A0\n" []) ["component", "source"] == some "<p>a</p>"
-- A U+FEFF that is not the first code point is kept (source.bom.not-elsewhere).
#guard strAt [] (astItem "<p>\uFEFF</p>" [])
  ["component", "fragment", "0", "element", "e", "children", "0", "text", "t", "data"] == some "\uFEFF"

-- Character references are decoded in text (sec-decodecharacterreferences).
#guard strAt [("amp;", 38)] (astItem "<p>a &amp; b</p>" [])
  ["component", "fragment", "0", "element", "e", "children", "0", "text", "t", "data"] == some "a & b"
-- A named reference with two code points, and a numeric reference in plane 3 (text.charref.named,
-- text.charref.hex).
#guard strAt [] (astItem "<p>&NotEqualTilde;&#x30EDD;</p>" [])
  ["component", "fragment", "0", "element", "e", "children", "0", "text", "t", "data"] ==
    some (cpsToString [0x2242, 0x338, 0x30EDD])

-- A lone surrogate is a code point of the source text (sec-source-text-encoding); in the strings
-- of the abstract syntax it is U+FFFD (sec-annex-d-syntax-simplifications).
#guard strAt [] { astItem "" [] with source := none, units := some [0x3C, 0x70, 0x3E, 0xD800, 0x3C, 0x2F, 0x70, 0x3E] }
  ["component", "fragment", "0", "element", "e", "children", "0", "text", "t", "data"] == some "\uFFFD"
#guard astAt [] { astItem "" [] with source := none, units := some [0x3C, 0x70, 0x3E, 0xD83D, 0xDE00, 0x3C, 0x2F, 0x70, 0x3E] }
  ["length"] == some (toJson 8)

-- An attribute value with text and expression chunks (sec-attributes-syntax).
#guard strAt [] (astItem "<div a=\"x{y}z\"></div>" [(.expression, 10, 11)])
  ["component", "fragment", "0", "element", "e", "attributes", "0", "attribute", "a", "value", "chunks", "quote"] == some "double"
#guard strAt [] (astItem "<div a=\"x{y}z\"></div>" [(.expression, 10, 11)])
  ["component", "fragment", "0", "element", "e", "attributes", "0", "attribute", "a", "value", "chunks", "chunks", "1", "expression", "expr", "text"] == some "y"

-- An if block with an else branch (sec-if-block-syntax).
#guard strAt [] (astItem "{#if x}a{:else}b{/if}" [(.expression, 5, 6)])
  ["component", "fragment", "0", "ifBlock", "b", "branches", "0", "test", "text"] == some "x"

-- The codes of syntax errors (sec-grammar-notation-syntax-errors).
/-- The code of the syntax error of a source text, with the given answers of the external nonterminals (sec-grammar-notation-syntax-errors). -/
def code (src : String) (exts : List (External × Nat × Nat)) : Option String :=
  strAt [] (astItem src exts) ["error", "code"]

#guard code "<div>" [] == some "element_unclosed"                     -- markup.error.element-unclosed
#guard code "{#if x}" [(.expression, 5, 6)] == some "block_unclosed"  -- block.unclosed
#guard code "<div" [] == some "unexpected_eof"                        -- markup.error.unexpected-eof
#guard code "<!--" [] == some "unexpected_eof"
#guard code "<!-- x" [] == some "expected_token"                      -- markup.error.expected-token
#guard code "{#unless x}{/unless}" [] == some "expected_block_type"   -- block.unknown-type
-- await.clause-duplicate, await.continuation-precedence: only a clause that the block already has
#guard code "{#await x}a{:then!y}b{/await}" [(.expression, 8, 9)] == some "expected_whitespace"
#guard code "{#await x}a{:catch!y}b{/await}" [(.expression, 8, 9)] == some "expected_whitespace"
#guard code "{#await x}a{:then}b{:then!y}c{/await}" [(.expression, 8, 9)] == some "block_duplicate_clause"
#guard code "{#await x}a{:then}b{:thenx}c{/await}" [(.expression, 8, 9)] == some "block_duplicate_clause"
-- css.syntax.expected-identifier: a text that only begins like an An+B expression
#guard code "<style>p:nth-child(2n!of .x){}</style>" [] == some "css_expected_identifier"
#guard code "<style>p:nth-child(2n+){}</style>" [] == some "css_expected_identifier"
#guard code "{#" [] == some "expected_block_type"                     -- block.eof-in-tag
#guard code "{:else}" [] == some "block_invalid_continuation_placement"  -- block.continuation-placement
#guard code "<div>{/if}</div>" [] == some "block_unexpected_close"    -- block.close-unexpected
#guard code "{#if x}a{:else}b{:else}c{/if}" [(.expression, 5, 6)] == some "block_duplicate_clause"  -- if.else-duplicate
#guard code "{@foo x}" [] == some "expected_tag"                      -- render.special.unknown-tag
#guard code "<div {1}></div>" [] == some "attribute_empty_shorthand"  -- attr.syntax.shorthand-invalid
#guard code "<div a=></div>" [] == some "expected_attribute_value"    -- attr.value.empty-unquoted
#guard code "<p>a</P>" [] == some "element_invalid_closing_tag"       -- html.autoclose.end-tag-error
#guard code "<input></input>" [] == some "void_element_invalid_content"  -- markup.void.end-tag
#guard code "{#if(x)}{/if}" [] == some "expected_whitespace"          -- notation.syntax-error.expected-whitespace
#guard code "{#each x as y, if}{/each}" [(.eachBlockExpression, 7, 9), (.pattern, 12, 13)]
  == some "unexpected_reserved_word"                                  -- notation.identifier.error-reserved
#guard code "<style>p { col" [] == some "unexpected_eof"              -- css.syntax.unexpected-eof
#guard code "<style>p {" [] == some "expected_token"                  -- css.syntax.expected-token-eof
-- if.continuation-invalid and if.elseif-spelling
#guard code "{#if a}x{:elsewhere}y{/if}" [(.expression, 5, 6)] == some "expected_token"
#guard code "{#if a}x{:elseif b}y{/if}" [(.expression, 5, 6)] == some "block_invalid_elseif"
#guard code "{#if a}x{:then}y{/if}" [(.expression, 5, 6)] == some "expected_token"
-- decl.invalid-type: U+00A0 is not an IdentifierPart (no answer of `@UnicodeIDContinue`)
#guard code "{var\u00A0x = 1}" [] == some "declaration_tag_invalid_type"
-- `varé` is an identifier: `é` is an IdentifierPart (`@UnicodeIDContinue` answers at 4)
#guard (astAt [] (astItem "{varé}" [(.unicodeIDContinue, 4, 5), (.expression, 1, 5)]) ["ok"]) == some (toJson true)
-- the codes of `@Pattern` (sec-externalpattern): bracket matching and expected_pattern
#guard code "{#each xs as [a}{/each}" [(.eachBlockExpression, 7, 10)] == some "expected_token"
#guard code "{#each xs as [a" [(.eachBlockExpression, 7, 10)] == some "unexpected_eof"
#guard code "{#each xs as 1}{/each}" [(.eachBlockExpression, 7, 10)] == some "expected_pattern"
-- the codes of `@SnippetParameters` (sec-externalsnippetparameters): no `(` with [TS] false
#guard code "{#snippet f<T>(a)}{/snippet}" [(.unicodeIDStart, 10, 11)] == some "expected_token"

-- The expression of a debug tag is the match of `@Expression` without its leading white space
-- (sec-debug-tag-syntax).
#guard strAt [] (astItem "{@debug a}" [(.expression, 7, 9)])
  ["component", "fragment", "0", "debugTag", "t", "expr", "text"] == some "a"
-- The type parameters of a snippet end at the `>` that bracket matching finds; a `>` inside a
-- string literal is skipped (sec-bracket-matching step 1, sec-externalsnippetparameters).
#guard strAt [] { astItem "<script lang=\"ts\"></script>{#snippet f<T extends \">\">(a: T)}{/snippet}"
    [(.program, 18, 18), (.unicodeIDStart, 37, 38), (.snippetParameters, 38, 59)] with ts := some true }
  ["component", "fragment", "0", "snippetBlock", "b", "typeParameters"] == some "T extends \">\""

end SvelteSyntax.Examples
