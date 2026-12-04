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

namespace SvelteElements

/-- The subcommands of `svelte-model` that this library provides (sec-annex-d-core-executable):
    `elements` (sec-annex-d-elements-executable), `elements-full`
    (sec-annex-d-elements-full-executable), `elements-ext` (sec-annex-d-elements-ext) and
    `elements-ce-int` (sec-annex-d-elements-ce-int). -/
def commands : List SvelteCore.Command := [Cmd.elements, Full.Cmd.elementsFull] ++ [Ext.Cmd.elementsExt] ++ [CEInt.Cmd.elementsCeInt] ++ [R19.Cmd.elementsR19] ++ [R1920BOpts.Cmd.elementsOpts]

end SvelteElements
