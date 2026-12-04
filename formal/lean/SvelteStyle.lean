/-
  Annex D.8: the library SvelteStyle of the Lean models of the language, for styling (chapter 17,
  sec-styling): the selectors of a style sheet and their matching on an abstract DOM, the template
  as the selector analysis sees it and its possible renders, the selector analysis and
  PruneStyleSheet (sec-css-selector-analysis), effective selectors (sec-effective-selector), the
  effective style sheet (sec-effective-style-sheet), the theorems about them (scoping preserves
  matching, `:global` escapes the scope and the analysis, pruning is sound), and the subcommand
  `css` of `svelte-model`. See spec/93-annex-d-formal/08-style.md.
-/
import SvelteCore
import SvelteStyle.Selector
import SvelteStyle.Dom
import SvelteStyle.Template
import SvelteStyle.Analysis
import SvelteStyle.Scope
import SvelteStyle.Sheet
import SvelteStyle.Command
import SvelteStyle.Semantics
import SvelteStyle.Lemmas
import SvelteStyle.ScopeProofs
import SvelteStyle.PruneProofs
import SvelteStyle.Examples
import SvelteStyle.Axioms
import SvelteStyle.FullFix
import SvelteStyle.FullAnalysis
import SvelteStyle.FullErrors
import SvelteStyle.FullSheet
import SvelteStyle.FullRuntime
import SvelteStyle.FullPrune
import SvelteStyle.FullCommand
import SvelteStyle.FullExamples
import SvelteStyle.AxiomsFull
import SvelteStyle.FullSiblings
import SvelteStyle.FullLiterals
import SvelteStyle.ExtSiblings
import SvelteStyle.ExtCounter
import SvelteStyle.ExtZeroAnalysis
import SvelteStyle.ExtZeroSiblings
import SvelteStyle.AxiomsExt
import SvelteStyle.IntegAnalysis
import SvelteStyle.IntegRender
import SvelteStyle.IntegSiblings
import SvelteStyle.IntegPrune
import SvelteStyle.IntegTwice
import SvelteStyle.IntegExamples
import SvelteStyle.IntegCommand
import SvelteStyle.AxiomsInteg
import SvelteStyle.IntegNamed
import SvelteStyle.IntegExec
import SvelteStyle.R17Named
import SvelteStyle.R17NamedPrune
import SvelteStyle.R17NamedExamples
import SvelteStyle.R17NamedCommand
import SvelteStyle.R17Global
import SvelteStyle.R17GlobalExamples
import SvelteStyle.R17NamedExec
import SvelteStyle.AxiomsR17
import SvelteStyle.R17Slots
import SvelteStyle.R17SlotsOrder
import SvelteStyle.R17SlotsCommand
import SvelteStyle.R17SlotsExamples
import SvelteStyle.AxiomsR17Slots
import SvelteStyle.R17Root
import SvelteStyle.AxiomsR17Root
import SvelteStyle.R17RootExamples
import SvelteStyle.R17RootLead
import SvelteStyle.R17RootLeadExamples
import SvelteStyle.AxiomsR17RootLead
import SvelteStyle.R17Nest
import SvelteStyle.R17NestExamples
import SvelteStyle.AxiomsR17Nest
import SvelteStyle.R17Sheet
import SvelteStyle.R17NestLead
import SvelteStyle.R17LeadExamples
import SvelteStyle.AxiomsR17Lead

namespace SvelteStyle

/-- The subcommands of `svelte-model` that this library provides (sec-annex-d-core-executable):
    `css` (sec-css-selector-analysis, sec-scoped-styles), `css-full` (sec-style-early-errors-list,
    sec-prunestylesheet), `css-int` (sec-possibleelementsiblings, sec-prunestylesheet) and `css-named`
    (sec-possibleelementsiblings, legacy.slot.named). -/
def commands : List SvelteCore.Command := [cssCommand, cssFullCommand, Integ.cssIntCommand,
  Integ.cssNamedCommand] ++ [Integ.cssSlotsCommand] -- `css-slots`: sec-possibleelementsiblings, legacy.slot.named

end SvelteStyle
