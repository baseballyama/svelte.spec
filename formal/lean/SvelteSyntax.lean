/-
  Annex D.4: the library SvelteSyntax of the Lean models of the language: the grammar notation
  and its semantics Match (sec-grammar-notation), the grammar of the specification generated from
  its grammar blocks, the well-formedness of the grammar, an executable interpreter, and the
  `parse` command of `svelte-model`. See spec/93-annex-d-formal/04-syntax.md.
-/
import SvelteSyntax.Peg
import SvelteSyntax.Determinism
import SvelteSyntax.Interp
import SvelteSyntax.WellFormed
import SvelteSyntax.Check
import SvelteSyntax.Grammar
import SvelteSyntax.GrammarFacts
import SvelteSyntax.Parse
import SvelteSyntax.Examples
import SvelteSyntax.Axioms

namespace SvelteSyntax

/-- The subcommands of `svelte-model` that this library provides
    (sec-annex-d-core-executable): `parse` (sec-grammar-notation-goal). -/
def commands : List SvelteCore.Command := [parseCommand]

end SvelteSyntax
