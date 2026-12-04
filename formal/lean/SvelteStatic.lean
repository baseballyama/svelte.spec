/-
  Annex D.3: the library SvelteStatic of the Lean models of the language, for the static
  semantics: scoping (chapter 03), mode determination (sec-mode-determination), the placement and
  arguments of runes (chapters 04-06), and the early errors and warnings of the template chapters
  (09-17), Annex B and Annex C that the model decides, and the early phase from the source text
  (with the parser of SvelteSyntax, `SvelteStatic.early`). It provides the subcommand `check` of
  `svelte-model`. See spec/93-annex-d-formal/05-static.md.
-/
import SvelteCore
import SvelteStatic.Syntax
import SvelteStatic.Diagnostic
import SvelteStatic.Scope
import SvelteStatic.Analysis
import SvelteStatic.Checks
import SvelteStatic.Command
import SvelteStatic.Graph
import SvelteStatic.Theorems
import SvelteStatic.RuleTheorems
import SvelteStatic.FromSource
import SvelteStatic.Axioms
import SvelteStatic.A11yTables
import SvelteStatic.A11y
import SvelteStatic.A11yCommand
import SvelteStatic.A11yTheorems
import SvelteStatic.AxiomsA11y
import SvelteStatic.CodesCommand
import SvelteStatic.CodesTheorems
import SvelteStatic.AxiomsCodes
import SvelteStatic.EsCommand
import SvelteStatic.EsCodesCommand
import SvelteStatic.EsTheorems
import SvelteStatic.EsCodesTheorems
import SvelteStatic.AxiomsEs
import SvelteStatic.ModRunesCommand
import SvelteStatic.AxiomsModRunes
import SvelteStatic.ModRunesWalk
import SvelteStatic.ModRunesParent
import SvelteStatic.RowsCommand
import SvelteStatic.AxiomsRows
import SvelteStatic.UnifiedCommand
import SvelteStatic.AxiomsUnified
import SvelteStatic.RowsEarly
import SvelteStatic.AxiomsRowsEarly

namespace SvelteStatic

/-- The subcommands of `svelte-model` that this library provides (sec-annex-d-core-executable). -/
def commands : List SvelteCore.Command := [checkCommand, A11y.a11yCommand, checkCodesCommand,
  Es.checkEsCommand, Es.checkExtCommand, Es.checkModuleCommand,
  Es.checkModuleRunesCommand] ++ [Rows.checkRowsCommand] ++
  [Unified.checkUnifiedCommand, Unified.checkModuleUnifiedCommand]

end SvelteStatic
