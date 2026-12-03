/-
  Annex D.4 (SvelteSyntax): build-time checks of the complete classifier of syntax errors
  (`syntaxErrorFull`, sec-grammar-notation-syntax-errors) and of the construction of style sheets
  (`constructFull`, sec-style-sheet-abstract-syntax) on small components.
-/
import SvelteSyntax.SyntaxFullCommand

namespace SvelteSyntax.Full.Examples

open SvelteSyntax SvelteSyntax.Full SvelteCore

/-- The code of the syntax error of `src` with the given answers of the external nonterminals
    (`(external, start, end)`) and of the declaration oracle, with [TS] true (no retry), or
    `none` if the source text is accepted (sec-grammar-notation-syntax-errors). -/
def codeOf (src : String) (exts : List (External × Nat × Option Nat)) (D : List DeclEntry := []) :
    Option String :=
  let S := (stringToCps src).toArray
  let X := tableExt S (exts.map fun (x, a, b) => ⟨x, a, b⟩)
  (syntaxErrorFull S X none (declOracleOf D)).map (·.code)

-- html.autoclose.end-tag-error-autoclosed: `div` closes `p`, so `</p>` has nothing to close.
#guard codeOf "<p><div></div></p>" [] == some "element_invalid_closing_tag_autoclosed"
-- the record is kept while the parent of `p` is open, also after another sibling
#guard codeOf "<p><div></div><span></span></p>" [] == some "element_invalid_closing_tag_autoclosed"
-- HandleEndTag step 5: closing the parent `div` of `p` sets lastAutoClosed to empty
#guard codeOf "<div><p><div></div></div></p>" [] == some "element_invalid_closing_tag"
-- an end tag that names another element
#guard codeOf "<p><div></div></span>" [] == some "element_invalid_closing_tag"
-- a block close does not set lastAutoClosed to empty (HandleEndTag is not run for `{/if}`)
#guard codeOf "{#if a}<p><div></div>{/if}</p>" [(.expression, 5, some 6)] ==
  some "element_invalid_closing_tag_autoclosed"
-- an accepted component has no syntax error
#guard codeOf "<div><p>a<div></div></div>" [] == none

-- decl.invalid-type, second case: `type: 1` is a labeled statement
#guard codeOf "{type: 1}" [(.lexicalDeclaration, 1, none), (.expression, 1, some 5)]
  [{ start := 1, kind := "otherStatement", pos := none }] == some "declaration_tag_invalid_type"
-- sec-externallexicaldeclaration step 3: the parser fails at the end of the source text
#guard codeOf "{let x =" [(.lexicalDeclaration, 1, none), (.expression, 1, none)]
  [{ start := 1, kind := "parser", pos := some 8 }] == some "unexpected_eof"
-- ... and before it
#guard codeOf "{let x = )}" [(.lexicalDeclaration, 1, none), (.expression, 1, none)]
  [{ start := 1, kind := "parser", pos := some 9 }] == some "js_parse_error"
-- an expression statement: an expression tag, no code from the declaration
#guard codeOf "{type = 1}" [(.lexicalDeclaration, 1, none), (.expression, 1, some 9)]
  [{ start := 1, kind := "expressionStatement", pos := none }] == none
-- sec-externallexicaldeclaration step 2: `typeA` is not the word `type`, so the answer of the
-- declaration oracle there is not used
#guard codeOf "{typeA: 1}" [(.lexicalDeclaration, 1, none), (.expression, 1, some 6)]
  [{ start := 1, kind := "otherStatement", pos := none }] == some "expected_token"
-- step 1: `\b` matches before `$`, so `var$` is the word `var`
#guard codeOf "{var$ = 1" [(.lexicalDeclaration, 1, none), (.expression, 1, none)] ==
  some "declaration_tag_invalid_type"

-- if.elseif-spelling takes precedence over if.else-duplicate (if.continuation-precedence)
#guard codeOf "{#if a}x{:else}y{:elseif b}z{/if}" [(.expression, 5, some 6)] ==
  some "block_invalid_elseif"
#guard codeOf "{#if a}x{:else}y{:elsewhere}z{/if}" [(.expression, 5, some 6)] ==
  some "block_duplicate_clause"
-- if.else-duplicate applies only after the else clause: `{:else` at the end of the source text
#guard codeOf "{#if a}x{:else" [(.expression, 5, some 6)] == some "expected_token"
#guard codeOf "{#if a}x{:else}y{:else" [(.expression, 5, some 6)] == some "block_duplicate_clause"

/-- The style sheet of the first top-level `style` element of `src`, as JSON
    (sec-style-sheet-abstract-syntax). -/
def sheetOfSrc (src : String) : Option StyleSheet :=
  let S := (stringToCps src).toArray
  let C : Build.Ctx := { S, ts := false, refs := [], topLevel := fun _ => [] }
  (constructFull C (tableExt S [])).bind fun c => c.styles.head?.map (·.sheet)

-- a rule with a selector list of two complex selectors; the value of `.a\41 b` is `aAb`
#guard (sheetOfSrc "<style>p, .a\\41 b { color: /* c */ red /* d */; }</style>").map
  (fun sh => match sh.children with
    | [.rule r] =>
      (r.prelude.selectors.length,
       r.prelude.selectors.map fun c => c.relatives.map fun rel => rel.selectors.map fun
         | .type n _ _ => n | .class_ n _ => "." ++ n | _ => "?",
       r.block.map fun | .declaration d => (d.property, d.value) | _ => ("?", "?"))
    | _ => (0, [], [])) ==
  some (2, [[["p"]], [[".aAb"]]], [("color", "red")])

-- combinators: the first relative selector has none, the others the last explicit one
#guard (sheetOfSrc "<style>a > + b c {}</style>").map
  (fun sh => match sh.children with
    | [.rule r] => r.prelude.selectors.map fun c => c.relatives.map (·.combinator)
    | _ => []) ==
  some [[none, some .nextSibling, some .descendant]]

-- an at-rule with its name, its prelude without comments and its block
#guard (sheetOfSrc "<style>@media /* x */ screen { p { color: red } }</style>").map
  (fun sh => match sh.children with
    | [.atRule a] => (a.name, a.prelude, a.block.map List.length)
    | _ => ("", "", none)) ==
  some ("media", "screen", some 1)

-- attribute selectors and namespaces
#guard (sheetOfSrc "<style>svg|a[title=\"a b\" i] {}</style>").map
  (fun sh => match sh.children with
    | [.rule r] => r.prelude.selectors.map fun c => c.relatives.map fun rel => rel.selectors.map fun
        | .type n ns _ => s!"type {n} {ns}"
        | .attribute n m v f _ => s!"attr {n} {(m.map fun _ => "=").getD ""} {v.getD ""} {f}"
        | _ => "?"
    | _ => []) ==
  some [[["type a (some svg)", "attr title = a b i"]]]

end SvelteSyntax.Full.Examples
