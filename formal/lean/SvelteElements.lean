/-
  Annex D.12: the library SvelteElements of the Lean models of the language, for custom
  renderers (chapter 22, sec-custom-renderers) and custom elements (chapter 19,
  sec-custom-elements), with the subcommand `elements` of `svelte-model`.
  See spec/93-annex-d-formal/12-elements.md (sec-annex-d-elements).

  Files: `Store` (the node store: the reference model of the renderer contract), `Renderer`
  (renderers, the contract `Lawful`, programs, `exec`, `execRef`, the DOM renderer),
  `Independence` (renderer independence), `Crossing` (placement and crossings), `Host` (custom
  element hosts), `HostProofs` (their theorems), `Concrete` (the concrete oracle and the template
  language of the executable), `Command` (the subcommand), `Examples` (build-time checks),
  `Axioms` (axiom audit). JavaScript enters only as oracle structures
  (sec-annex-d-core-javascript): `V` in the renderer model, `CE.Oracle V` for hosts.
-/
import SvelteCore
import SvelteElements.Store
import SvelteElements.Renderer
import SvelteElements.Independence
import SvelteElements.Crossing
import SvelteElements.Host
import SvelteElements.HostProofs
import SvelteElements.Concrete
import SvelteElements.Command
import SvelteElements.Examples
import SvelteElements.Axioms
import SvelteElements.Full.Command
import SvelteElements.Full.Snippets
import SvelteElements.Full.Server
import SvelteElements.AxiomsFull
import SvelteElements.AxiomsRendererExt
import SvelteElements.ExtCommand
import SvelteElements.AxiomsExt
import SvelteElements.CEIntCommand
import SvelteElements.CEIntExtend
import SvelteElements.AxiomsCEInt
import SvelteElements.AxiomsRendererInt
import SvelteElements.R19Once
import SvelteElements.R19Command
import SvelteElements.AxiomsR19
import SvelteElements.AxiomsRendererMount
import SvelteElements.AxiomsRendererBlocks
import SvelteElements.R1920BTrace
import SvelteElements.AxiomsR1920B
import SvelteElements.AxiomsRendererBlocksKeep
import SvelteElements.R1920BOptsCommand
import SvelteElements.AxiomsR1920BOpts
import SvelteElements.Pkg18SsrHydration06DocEvents
import SvelteElements.Pkg18SsrHydration06DocCommand
import SvelteElements.Pkg18SsrHydration06DocAxioms
import SvelteElements.Pkg19CustomElements03Command
import SvelteElements.Pkg19CustomElements03Axioms
import SvelteElements.Pkg19CustomElements01Command
import SvelteElements.Pkg19CustomElements01Axioms
import SvelteElements.Pkg22CustomRenderers01Command
import SvelteElements.Pkg22CustomRenderers01Axioms
import SvelteElements.Pkg19CustomElements02Command
import SvelteElements.Pkg19CustomElements02Axioms
import SvelteElements.Pkg22CustomRenderers02Command
import SvelteElements.Pkg22CustomRenderers02Examples
import SvelteElements.Pkg22CustomRenderers02Axioms
import SvelteElements.Pkg10TemplateTags03Html
import SvelteElements.Pkg10TemplateTags03Axioms
import SvelteElements.Pkg19CustomElements04Command
import SvelteElements.Pkg19CustomElements04Axioms
import SvelteElements.Pkg22CustomRenderers03Command
import SvelteElements.Pkg22CustomRenderers03Examples
import SvelteElements.Pkg22CustomRenderers03Axioms
import SvelteElements.Pkg19CustomElements05Command
import SvelteElements.Pkg19CustomElements05Axioms
import SvelteElements.Pkg19CustomElements06Command
import SvelteElements.Pkg19CustomElements06Axioms
import SvelteElements.Pkg22CustomRenderers04Command
import SvelteElements.Pkg22CustomRenderers04Upd
import SvelteElements.Pkg22CustomRenderers04Examples
import SvelteElements.Pkg22CustomRenderers04Axioms
import SvelteElements.Pkg22CustomRenderers05Command
import SvelteElements.Pkg22CustomRenderers05Examples
import SvelteElements.Pkg22CustomRenderers05Axioms
import SvelteElements.Pkg00Front07Profiles
import SvelteElements.Pkg00Front07Command
import SvelteElements.Pkg00Front07Examples
import SvelteElements.Pkg00Front07Axioms
import SvelteElements.Pkg01SourceText06Style
import SvelteElements.Pkg19CustomElements07Command
import SvelteElements.Pkg19CustomElements07Reqs
import SvelteElements.Pkg19CustomElements07Land
import SvelteElements.Pkg19CustomElements07Axioms
import SvelteElements.Pkg22CustomRenderers06Command
import SvelteElements.Pkg22CustomRenderers06Examples
import SvelteElements.Pkg22CustomRenderers06Axioms
import SvelteElements.Pkg22CustomRenderers07Command
import SvelteElements.Pkg22CustomRenderers07Examples
import SvelteElements.Pkg22CustomRenderers07Axioms
import SvelteElements.Pkg02Markup08Destroy
import SvelteElements.Pkg02Markup08Examples
import SvelteElements.Pkg02Markup08Axioms
import SvelteElements.Pkg22CustomRenderers08Command
import SvelteElements.Pkg22CustomRenderers08Examples
import SvelteElements.Pkg22CustomRenderers08Axioms
import SvelteElements.Pkg01SourceText09
import SvelteElements.Pkg01SourceText09Command
import SvelteElements.Pkg01SourceText09Examples
import SvelteElements.Pkg01SourceText09Axioms
import SvelteElements.Pkg22CustomRenderers09Command
import SvelteElements.Pkg22CustomRenderers09Axioms
import SvelteElements.Pkg01SourceText10
import SvelteElements.Pkg01SourceText10Reqs
import SvelteElements.Pkg01SourceText10Examples
import SvelteElements.Pkg01SourceText10Axioms
import SvelteElements.Pkg17Styling11
import SvelteElements.Pkg17Styling11Tree
import SvelteElements.Pkg17Styling11Upd
import SvelteElements.Pkg17Styling11Reqs
import SvelteElements.Pkg17Styling11Command
import SvelteElements.Pkg17Styling11Examples
import SvelteElements.Pkg17Styling11Axioms
import SvelteElements.Pkg22CustomRenderers10Command
import SvelteElements.Pkg22CustomRenderers10Axioms
import SvelteElements.Pkg01SourceText11
import SvelteElements.Pkg01SourceText11Lemmas
import SvelteElements.Pkg01SourceText11Reqs
import SvelteElements.Pkg01SourceText11Combine
import SvelteElements.Pkg01SourceText11Source
import SvelteElements.Pkg01SourceText11Command
import SvelteElements.Pkg01SourceText11Examples
import SvelteElements.Pkg01SourceText11Axioms
import SvelteElements.Pkg06Props11Command
import SvelteElements.Pkg06Props11Reqs
import SvelteElements.Pkg06Props11Examples
import SvelteElements.Pkg06Props11Axioms
import SvelteElements.Pkg01SourceText12Command
import SvelteElements.Pkg01SourceText12Reqs
import SvelteElements.Pkg01SourceText12Options
import SvelteElements.Pkg01SourceText12Server
import SvelteElements.Pkg01SourceText12Parts
import SvelteElements.Pkg01SourceText12DevCover
import SvelteElements.Pkg01SourceText12Examples
import SvelteElements.Pkg01SourceText12Axioms
import SvelteElements.Pkg00Front12Ext
import SvelteElements.Pkg00Front12Module
import SvelteElements.Pkg00Front12Verdict
import SvelteElements.Pkg00Front12Compile
import SvelteElements.Pkg00Front12Command
import SvelteElements.Pkg00Front12Examples
import SvelteElements.Pkg00Front12Axioms
import SvelteElements.Pkg00Front20
import SvelteElements.Pkg00Front20Accept
import SvelteElements.Pkg00Front20Flush
import SvelteElements.Pkg00Front20Run
import SvelteElements.Pkg00Front20Command
import SvelteElements.Pkg00Front20Examples
import SvelteElements.Pkg00Front20Axioms

namespace SvelteElements

/-- The subcommands of `svelte-model` that this library provides (sec-annex-d-core-executable):
    `elements` (sec-annex-d-elements-executable), `elements-full`
    (sec-annex-d-elements-full-executable), `elements-ext` (sec-annex-d-elements-ext) and
    `elements-ce-int` (sec-annex-d-elements-ce-int). -/
def commands : List SvelteCore.Command := [Cmd.elements, Full.Cmd.elementsFull] ++ [Ext.Cmd.elementsExt] ++ [CEInt.Cmd.elementsCeInt] ++ [R19.Cmd.elementsR19] ++ [R1920BOpts.Cmd.elementsOpts] ++ [Pkg19CustomElements03.command] ++
  [Pkg19CustomElements01.command, Pkg22CustomRenderers01.Cmd.command,
    Pkg19CustomElements02.command, Pkg22CustomRenderers02.Cmd.command,
    Pkg19CustomElements04.command, Pkg22CustomRenderers03.Cmd.command,
    Pkg19CustomElements05.command, Pkg19CustomElements06.command, Pkg22CustomRenderers04.Cmd.command,
    Pkg22CustomRenderers05.Cmd.command, Pkg22CustomRenderers06.Cmd.command,
    Pkg19CustomElements07.command, Pkg00Front07.command, Pkg22CustomRenderers07.Cmd.command,
    Pkg22CustomRenderers08.Cmd.command, Pkg22CustomRenderers09.Cmd.command, Pkg01SourceText09.command,
    Pkg22CustomRenderers10.Cmd.command, Pkg17Styling11.Cmd.command, Pkg01SourceText11.command,
    Pkg01SourceText12.Cmd.command, Pkg06Props11.command, Pkg00Front20.command] ++ Pkg00Front12.commands

end SvelteElements
