/-
  Annex D.4 (SvelteSyntax), work package 17-styling-02: the conditions of the theorems of
  `Pkg17Styling02Codes.lean` hold for real style sheets, at each kind of position that the requirements
  of sec-style-sheet-syntax-errors name.
-/
import SvelteSyntax.Pkg17Styling02Codes
import SvelteSyntax.Pkg17Styling01Examples

namespace SvelteSyntax.Pkg17Styling02.Examples

open SvelteSyntax SvelteCore Generated Pkg00Front01 Pkg17Styling01
open SvelteSyntax.Pkg17Styling01.Examples (run_ev)

/-- The code points of a content (sec-source-text). -/
abbrev arr (s : String) : Array Nat := (stringToCps s).toArray

/-- css.syntax.expected-identifier: after `@`, `#`, `.`, `:` and `::`, as the name of an attribute selector, after
    a namespace prefix, and at the start of a compound selector, also after a comment. -/
theorem identifier_codes : ∀ s ∈ ["@{}", "a#{}", ".1a{}", "a:-1{}", "a::{}", "a[]{}", "a[", "a|{}", "*|{}", "{}",
    "a,{}", "a:is(){}", "a){}", "a:is(b{}", "1{}", "a/**/b{}", "a/**/",
    "@", "a.", "a#", "a:", "a::", "a|", "*|"],
    cssCode (arr s) 0 = some "css_expected_identifier" := by decide +kernel

/-- css.syntax.trailing-combinator: before `,`, `{` and `)`, for each combinator, and after a leading one. -/
theorem trailing_codes : ∀ s ∈ ["a>{}", "a + ,b{}", "a:is(b~){}", ".a||,b{}", ">{}", "a:is(> ){}", "a > + {}"],
    cssCode (arr s) 0 = some "css_selector_invalid" := by decide +kernel

/-- css.syntax.empty-declaration: a value of white space, of comments, or of nothing, before `;`, `}` and `{`. -/
theorem empty_codes : ∀ s ∈ ["p{a: ;}", "p{a:}", "p{a:/**/ /**/}", "p{:}", "p{a; {}}"],
    cssCode (arr s) 0 = some "css_empty_declaration" := by decide +kernel

/-- css.syntax.expected-token-eof: in a comment, in a block, and at the `]` of an attribute selector. -/
theorem token_eof_codes : ∀ s ∈ ["p{}/* x", "p/* x", "p,/* x", "p{a:/* x", "p{", "p{a:b;", "p{a:b}q{r{}", "p[x",
    "p[x=\"y\"", "p[x=y i"], cssCode (arr s) 0 = some "expected_token" := by decide +kernel

/-- css.syntax.unexpected-eof: in a selector, a list, arguments, a prelude, a declaration, a string, a URL, an
    attribute value, and after `\`. -/
theorem unexpected_eof_codes : ∀ s ∈ ["p", "p >", "p,", ">", "p:is(", "p:is(a", "@x y", "p{a", "p{a:b", "p{a:\"}/*",
    "p{a:url(;}/*", "p[x=", "p[x=y", "p[x='y]", "p\\", "p.\\", "@x\\", "p[x\\", "p{a:\\", "p[x=y\\"],
    cssCode (arr s) 0 = some "unexpected_eof" := by decide +kernel

/-- css.syntax.expected-token: the `;` or block of an at-rule, the `]` of an attribute selector, and the `;` of a
    declaration. -/
theorem token_codes : ∀ s ∈ ["@x }", "p{@x y}", "p[x=\"y\" !]{}", "p[x y z]{}", "p{a;b c{}}"],
    cssCode (arr s) 0 = some "expected_token" := by decide +kernel

/-- css.syntax.accept: no code for style sheets that can be read, up to `</style` or to the end. -/
theorem accepted_codes : ∀ s ∈ ["", "p{a:b}", "p{--x:;}</style>", "@media x{p>a,q:is(b,c){d:e}}"],
    cssCode (arr s) 0 = none := by decide +kernel

/-- The condition of `identifier_digit`: an identifier is required at a digit (css.syntax.expected-identifier). -/
theorem at_digit : At (arr ".1a{}") 0 .identifier 1 ∧ (arr ".1a{}")[1]? = some 49 := by
  refine ⟨?_, by decide +kernel⟩
  have h : cssStop (arr ".1a{}") 0 = some (.identifier, 1) := by decide +kernel
  cases (cssStop_stops _ _).mp h; assumption

/-- The conditions of `empty_selector`: a complex selector is required where `{` follows, after a `,`
    (css.syntax.expected-identifier). -/
theorem at_empty : At (arr "a,{}") 0 (.complex false) 2 ∧ ListEnd (arr "a,{}") false 2 := by
  refine ⟨?_, .inr (by decide +kernel)⟩
  have h : cssStop (arr "a,{}") 0 = some (.identifier, 2) := by decide +kernel
  have h0 : At (arr "a,{}") 0 .item 0 :=
    .step .start (.item (run_ev (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by unfold EndTag; decide +kernel))
  have h1 : At (arr "a,{}") 0 (.simple false) 0 := .step (.step (.step h0 (.topRule (by decide +kernel))) .selectorList)
    (.compound (fun h => absurd h.1 (by decide +kernel)) (run_ev (by decide +kernel) (by decide +kernel)) (by decide +kernel))
  have h2 : At (arr "a,{}") 0 (.after false) 1 :=
    .step h1 (.afterSimple (run_ev (by decide +kernel) (by decide +kernel)) (fun h => absurd h.2 (by decide +kernel)))
  exact .step h2 (.nextComplex (q := 1) (m := 1)
    ⟨run_ev (by decide +kernel) (by decide +kernel), .inr ⟨run_ev (by decide +kernel) (by decide +kernel), rfl⟩,
      run_ev (by decide +kernel) (by decide +kernel)⟩
    (run_ev (by decide +kernel) (by decide +kernel)) (by decide +kernel) (run_ev (by decide +kernel) (by decide +kernel)))

/-- The conditions of `component_rejected`: a `style` element at the start of a component whose content has a
    code (css.syntax.accept). -/
theorem component_conditions : ItemsTo (arr "<style>p{a:;}</style>") noExt 0 0 ∧
    run (arr "<style>p{a:;}</style>") styleStart 0 = some 7 ∧
    cssCode (arr "<style>p{a:;}</style>") 7 = some "css_empty_declaration" := by
  exact ⟨.refl, run_ev (by decide +kernel) (by decide +kernel), by decide +kernel⟩

/-- The string of `p{a:"b}` has no end (`stringOpen_iff`, css.syntax.unexpected-eof), and that of `"b"` has. -/
theorem string_conditions : run (arr "\"b}") (.ref NT.CssValueUrlOpen) 0 = none ∧ StringOpen (arr "\"b}") 0 := by
  have hu : run (arr "\"b}") (.ref NT.CssValueUrlOpen) 0 = none := by
    rw [← runB_eq _ (by decide)]; decide +kernel
  refine ⟨hu, ?_, ?_⟩
  · rw [← runB_eq _ (by decide)]; decide +kernel
  · rw [← runB_eq _ (by decide)]; decide +kernel

end SvelteSyntax.Pkg17Styling02.Examples
