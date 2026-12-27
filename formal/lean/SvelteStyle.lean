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
import SvelteStyle.FullEscapes
import SvelteStyle.HtmlSiblings
import SvelteStyle.Boundary
import SvelteStyle.AxiomsCorrected
import SvelteStyle.Pkg17Styling08
import SvelteStyle.Pkg17Styling08Scope
import SvelteStyle.Pkg17Styling08Where
import SvelteStyle.Pkg17Styling08Sheet
import SvelteStyle.Pkg17Styling08Syntax
import SvelteStyle.Pkg17Styling08Marks
import SvelteStyle.Pkg17Styling08Command
import SvelteStyle.Pkg17Styling08Examples
import SvelteStyle.Pkg17Styling08Axioms
import SvelteStyle.Pkg17Styling01
import SvelteStyle.Pkg17Styling01Command
import SvelteStyle.Pkg17Styling01Axioms
import SvelteStyle.Pkg17Styling03
import SvelteStyle.Pkg17Styling03Iff
import SvelteStyle.Pkg17Styling03Static
import SvelteStyle.Pkg17Styling03Source
import SvelteStyle.Pkg17Styling03Command
import SvelteStyle.Pkg17Styling03Examples
import SvelteStyle.Pkg17Styling03Axioms
import SvelteStyle.Pkg17Styling04Words
import SvelteStyle.Pkg17Styling04
import SvelteStyle.Pkg17Styling04Gather
import SvelteStyle.Pkg17Styling04Prune
import SvelteStyle.Pkg17Styling04Command
import SvelteStyle.Pkg17Styling04Examples
import SvelteStyle.Pkg17Styling04Axioms
import SvelteStyle.Pkg17Styling05Steps
import SvelteStyle.Pkg17Styling05Cost
import SvelteStyle.Pkg17Styling05Match
import SvelteStyle.Pkg17Styling05Pseudo
import SvelteStyle.Pkg17Styling05Unused
import SvelteStyle.Pkg17Styling05Reach
import SvelteStyle.Pkg17Styling05Sound
import SvelteStyle.Pkg17Styling05Entry
import SvelteStyle.Pkg17Styling05
import SvelteStyle.Pkg17Styling05Ignore
import SvelteStyle.Pkg17Styling05Command
import SvelteStyle.Pkg17Styling05Examples
import SvelteStyle.Pkg17Styling05Axioms
import SvelteStyle.Pkg17Styling06Template
import SvelteStyle.Pkg17Styling06Search
import SvelteStyle.Pkg17Styling06Siblings
import SvelteStyle.Pkg17Styling06Analysis
import SvelteStyle.Pkg17Styling06Marks
import SvelteStyle.Pkg17Styling06Render
import SvelteStyle.Pkg17Styling06Sound
import SvelteStyle.Pkg17Styling06Page
import SvelteStyle.Pkg17Styling06
import SvelteStyle.Pkg17Styling06Scope
import SvelteStyle.Pkg17Styling06Unfit
import SvelteStyle.Pkg17Styling06Any
import SvelteStyle.Pkg17Styling06Command
import SvelteStyle.Pkg17Styling06Examples
import SvelteStyle.Pkg17Styling06Axioms
import SvelteStyle.Pkg17Styling07
import SvelteStyle.Pkg17Styling07Match
import SvelteStyle.Pkg17Styling07Req
import SvelteStyle.Pkg17Styling07Global
import SvelteStyle.Pkg17Styling07Marks
import SvelteStyle.Pkg17Styling07Root
import SvelteStyle.Pkg17Styling07Sheet
import SvelteStyle.Pkg17Styling07Has
import SvelteStyle.Pkg17Styling07Rules
import SvelteStyle.Pkg17Styling07Command
import SvelteStyle.Pkg17Styling07Examples
import SvelteStyle.Pkg17Styling07Axioms
import SvelteStyle.Pkg17Styling09
import SvelteStyle.Pkg17Styling09Keyframes
import SvelteStyle.Pkg17Styling09Unused
import SvelteStyle.Pkg17Styling09Command
import SvelteStyle.Pkg17Styling09Examples
import SvelteStyle.Pkg17Styling09Axioms
import SvelteStyle.Pkg17Styling10
import SvelteStyle.Pkg17Styling10Dom
import SvelteStyle.Pkg17Styling10Root
import SvelteStyle.Pkg17Styling10Inject
import SvelteStyle.Pkg17Styling10History
import SvelteStyle.Pkg17Styling10Command
import SvelteStyle.Pkg17Styling10Examples
import SvelteStyle.Pkg17Styling10Axioms
import SvelteStyle.Pkg14ElementDirectives11
import SvelteStyle.Pkg14ElementDirectives11Examples
import SvelteStyle.Pkg14ElementDirectives11Axioms
import SvelteStyle.Pkg17Styling12Axioms
import SvelteStyle.Pkg17Styling12Command
import SvelteStyle.Pkg00Front16
import SvelteStyle.Pkg00Front16Axioms

namespace SvelteStyle

/-- The subcommands of `svelte-model` that this library provides (sec-annex-d-core-executable):
    `css` (sec-css-selector-analysis, sec-scoped-styles), `css-full` (sec-style-early-errors-list,
    sec-prunestylesheet), `css-int` (sec-possibleelementsiblings, sec-prunestylesheet) and `css-named`
    (sec-possibleelementsiblings, legacy.slot.named). -/
def commands : List SvelteCore.Command := [cssCommand, cssFullCommand, Integ.cssIntCommand,
  Integ.cssNamedCommand] ++ [Integ.cssSlotsCommand] -- `css-slots`: sec-possibleelementsiblings, legacy.slot.named
  ++ [Pkg17Styling08.spcCommand] -- `css-specificity`: css.scope.specificity
  ++ [Pkg17Styling01.sourceCommand] -- `css-source`: css.syntax.accept, css.analysis.escapes
  ++ [Pkg17Styling03.errorsCommand] -- `css-errors`: sec-style-early-errors-list
  ++ [Pkg17Styling04.simpleCommand] -- `css-simple`: sec-relativeselectormightapply, sec-attributemightmatch
  ++ [Pkg17Styling05.unusedCommand] -- `css-unused`: sec-css-unused-selector, css.scope.mark
  ++ [Pkg17Styling06.structCommand] -- `css-structure`: sec-css-analysis-template, sec-scoped-styles
  ++ [Pkg17Styling07.matchCommand] -- `css-match`: css.scope.descendant, sec-scoped-styles-global, sec-scoped-styles-nesting
  ++ [Pkg17Styling09.sheetCommand] -- `css-sheet`: sec-effective-style-sheet, sec-css-keyframes-effective
  ++ [Pkg17Styling10.injectCommand] -- `css-inject`: sec-css-output, css.scope.per-component, css.keyframes.per-component
  ++ [Pkg17Styling12.nestedCommand] -- `nested-style`: sec-nested-style-elements

end SvelteStyle
