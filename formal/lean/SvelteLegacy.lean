import SvelteLegacy.Graph
import SvelteLegacy.Reactive
import SvelteLegacy.OrderProofs
import SvelteLegacy.Flush
import SvelteLegacy.FlushProofs
import SvelteLegacy.PropagateProofs
import SvelteLegacy.State
import SvelteLegacy.Props
import SvelteLegacy.Events
import SvelteLegacy.Slots
import SvelteLegacy.Command
import SvelteLegacy.CommandProofs
import SvelteLegacy.Examples
import SvelteLegacy.Axioms
import SvelteLegacy.LegacyFullCommand
import SvelteLegacy.AxiomsLegacyFull
import SvelteLegacy.ExtDepth
import SvelteLegacy.ExtCommand
import SvelteLegacy.AxiomsExt
import SvelteLegacy.ELIntServer
import SvelteLegacy.ELIntCommand
import SvelteLegacy.AxiomsELInt
import SvelteLegacy.RBThis
import SvelteLegacy.RBCommand
import SvelteLegacy.AxiomsRB
import SvelteLegacy.R1920BCommand
import SvelteLegacy.AxiomsR1920B
import SvelteLegacy.Pkg91AnnexBLegacy05Command
import SvelteLegacy.Pkg91AnnexBLegacy05Axioms
import SvelteLegacy.Pkg91AnnexBLegacy04Command
import SvelteLegacy.Pkg91AnnexBLegacy04Axioms
import SvelteLegacy.Pkg91AnnexBLegacy06Command
import SvelteLegacy.Pkg91AnnexBLegacy06Axioms
import SvelteLegacy.Pkg91AnnexBLegacy07Command
import SvelteLegacy.Pkg91AnnexBLegacy07Axioms
import SvelteLegacy.Pkg91AnnexBLegacy08Command
import SvelteLegacy.Pkg91AnnexBLegacy08Axioms
import SvelteLegacy.Pkg91AnnexBLegacy09Command
import SvelteLegacy.Pkg91AnnexBLegacy09Axioms
import SvelteLegacy.Pkg91AnnexBLegacy10Command
import SvelteLegacy.Pkg91AnnexBLegacy10Axioms
import SvelteLegacy.Pkg91AnnexBLegacy13Command
import SvelteLegacy.Pkg91AnnexBLegacy13Axioms
import SvelteLegacy.Pkg91AnnexBLegacy14Command
import SvelteLegacy.Pkg91AnnexBLegacy14Axioms
import SvelteLegacy.Pkg91AnnexBLegacy16Command
import SvelteLegacy.Pkg91AnnexBLegacy16Axioms


/-!
  Annex D: the library SvelteLegacy of the Lean models of the language, for legacy mode
  (Annex B, sec-annex-b-legacy): reactive statements (sec-legacy-reactive-declarations) with
  OrderReactiveStatements (sec-orderreactivestatements) and their run-time semantics
  (sec-legacy-reactive-client), the equality functions of legacy state (sec-legacy-state-runtime),
  legacy props and `$$props`/`$$restProps` (sec-legacy-props), `on:` directives and component
  events (sec-on-directive), slots (sec-legacy-slots) and the `$on` of the Svelte 4 component API
  (sec-legacy-component-api). See spec/93-annex-d-formal/11-legacy.md.

  JavaScript enters only as parameters (the dependencies and assignments of a statement, the
  writes of a statement body, the runtime oracle `SvelteCore.JsOracle`), never as axioms
  (sec-annex-d-core-javascript).
-/

namespace SvelteLegacy

/-- The subcommands of `svelte-model` that this library provides (sec-annex-d-core-executable,
    sec-annex-d-legacy-executable): `legacy-reactive` and `legacy-on`, and those of
    sec-annex-d-legacy-full-executable, and `legacy-ext` (sec-annex-d-legacy-ext), and `legacy-el-int` (sec-annex-d-legacy-el-int). -/
def commands : List SvelteCore.Command := commandList ++ LegacyFull.commandList ++ [ExtCmd.legacyExt] ++ [ELIntCmd.legacyElInt] ++ [RBCmd.legacyRb] ++ [R1920BCmd.legacyR1920b] ++ [Pkg91AnnexBLegacy05.legacyEachItem] ++ [Pkg91AnnexBLegacy04.legacyState] ++
  [Pkg91AnnexBLegacy06.legacyReactiveBody, Pkg91AnnexBLegacy07.legacyPropValues,
    Pkg91AnnexBLegacy08.legacyPropForms, Pkg91AnnexBLegacy09.legacyOnListeners,
    Pkg91AnnexBLegacy09.legacyOnComponents, Pkg91AnnexBLegacy10.legacyComponentEvents,
    Pkg91AnnexBLegacy13.legacyUpdateCallbacks, Pkg91AnnexBLegacy13.legacyDynamicElements,
    Pkg91AnnexBLegacy14.legacyComponentApi, Pkg91AnnexBLegacy14.Run.legacyRun, Pkg91AnnexBLegacy14.Reads.legacyRunReads,
    Pkg91AnnexBLegacy16.legacyUpdateSignals]

end SvelteLegacy
