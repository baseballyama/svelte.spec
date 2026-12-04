/-
  Annex D.4: the library SvelteSyntax of the Lean models of the language: the grammar notation
  and its semantics Match (sec-grammar-notation), the grammar of the specification generated from
  its grammar blocks, the well-formedness of the grammar, an executable interpreter, the
  preprocessing of the source text, the construction of the abstract syntax, the codes of syntax
  errors, and the `parse` and `ast` commands of `svelte-model`. See spec/93-annex-d-formal/04-syntax.md.
-/
import SvelteSyntax.Peg
import SvelteSyntax.Determinism
import SvelteSyntax.Interp
import SvelteSyntax.WellFormed
import SvelteSyntax.Check
import SvelteSyntax.Grammar
import SvelteSyntax.GrammarFacts
import SvelteSyntax.Parse
import SvelteSyntax.Shape
import SvelteSyntax.Text
import SvelteSyntax.Preprocess
import SvelteSyntax.Build
import SvelteSyntax.BuildFacts
import SvelteSyntax.Errors
import SvelteSyntax.Ast
import SvelteSyntax.Examples
import SvelteSyntax.Axioms
import SvelteSyntax.SyntaxFullTrace
import SvelteSyntax.SyntaxFullErrors
import SvelteSyntax.SyntaxFullSheet
import SvelteSyntax.SyntaxFullCommand
import SvelteSyntax.SyntaxFullExamples
import SvelteSyntax.AxiomsSyntaxFull
import SvelteSyntax.SyntaxIntCommand
import SvelteSyntax.AxiomsSyntaxInt
import SvelteSyntax.RowsFailures
import SvelteSyntax.RowsAst
import SvelteSyntax.AxiomsRowsFailures

namespace SvelteSyntax

/-- The subcommands of `svelte-model` that this library provides
    (sec-annex-d-core-executable): `parse` (sec-grammar-notation-goal) and `ast`
    (sec-preprocesscomponentsource, sec-grammar-notation-abstract-syntax,
    sec-grammar-notation-syntax-errors), and `ast-full` (the same with the style sheets,
    sec-style-sheet-abstract-syntax, and the complete classifier of syntax errors). `ast` gives the
    code of `Int.syntaxErrorInt` (`RowsAst.astCommand`, sec-annex-d-syntax-rows-failures). -/
def commands : List SvelteCore.Command := [parseCommand, RowsAst.astCommand, Full.astFullCommand,
  Int.astIntCommand]

end SvelteSyntax
