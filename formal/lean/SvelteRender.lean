/-
  Annex D.6: the library SvelteRender of the Lean models of the language: the client runtime
  semantics of the template (chapters 02 and 09-16), as a denotational semantics `render`, an
  operational semantics `mount`/`update`, and the theorems that relate them; and the subcommand
  `render` of `svelte-model`. See spec/93-annex-d-formal/06-render.md.
-/
import SvelteCore
import SvelteRender.Basic
import SvelteRender.Attrs
import SvelteRender.Semantics
import SvelteRender.Theorems
import SvelteRender.Restrict
import SvelteRender.WF
import SvelteRender.UpdateProofs
import SvelteRender.Identity
import SvelteRender.WFProofs
import SvelteRender.Fresh
import SvelteRender.Blocks
import SvelteRender.Events
import SvelteRender.Transitions
import SvelteRender.Reactive
import SvelteRender.Oracle
import SvelteRender.Tiny
import SvelteRender.Lower
import SvelteRender.Command
import SvelteRender.Examples
import SvelteRender.ReactiveExamples
import SvelteRender.Axioms
import SvelteRender.MotionRun
import SvelteRender.MotionMachine
import SvelteRender.MotionCommand
import SvelteRender.MotionProofs
import SvelteRender.MotionLib
import SvelteRender.MotionExamples
import SvelteRender.AxiomsMotion
import SvelteRender.MotionInvariants
import SvelteRender.ComponentsCommand
import SvelteRender.AxiomsComponents
import SvelteRender.BindEventsCommand
import SvelteRender.AxiomsBindEvents
import SvelteRender.MotionUnitsCommand
import SvelteRender.MotionUnitsInv
import SvelteRender.AxiomsMotionUnits
import SvelteRender.BindEventsExtCommand
import SvelteRender.AxiomsBindEventsExt
import SvelteRender.IntegCommand
import SvelteRender.IntegTree
import SvelteRender.IntegRender
import SvelteRender.AxiomsInteg
import SvelteRender.UnifyCommand
import SvelteRender.UnifyExamples
import SvelteRender.AxiomsUnify
import SvelteRender.BindEventsIntMedia
import SvelteRender.BindEventsIntReplay
import SvelteRender.BindEventsIntDispatch
import SvelteRender.BindEventsIntScroll
import SvelteRender.BindEventsIntMachine
import SvelteRender.BindEventsIntCommand
import SvelteRender.AxiomsBindEventsInt
import SvelteRender.BindEventsIntFocus
import SvelteRender.MotionIntBal
import SvelteRender.MotionIntReach
import SvelteRender.MotionIntTree
import SvelteRender.AxiomsMotionInt
import SvelteRender.RowsOptions
import SvelteRender.AxiomsRowsOptions
import SvelteRender.RowsOptionsLower
import SvelteRender.RowsOptionsExamples
import SvelteRender.MotionLive
import SvelteRender.MotionLiveInv
import SvelteRender.MotionLiveTree
import SvelteRender.MotionLiveReach
import SvelteRender.AxiomsMotionLive
import SvelteRender.LinkMachine
import SvelteRender.LinkMachineRun
import SvelteRender.LinkMachineFlush
import SvelteRender.LinkMachineMount
import SvelteRender.LinkMachineMain
import SvelteRender.LinkRender
import SvelteRender.LinkHead
import SvelteRender.LinkStyle
import SvelteRender.AxiomsLink
import SvelteRender.LinkCommand
import SvelteRender.Rows1112Frame
import SvelteRender.Rows1112Bind
import SvelteRender.Rows1112ReadOnly
import SvelteRender.Rows1112Roots
import SvelteRender.Rows1112Imm
import SvelteRender.Rows1112Comp
import SvelteRender.Rows1112CompScope
import SvelteRender.AxiomsRows1112
import SvelteRender.LinkDestroy
import SvelteRender.Rows1016Machine
import SvelteRender.Rows1016Store
import SvelteRender.Rows1016Sim
import SvelteRender.Rows1016Main
import SvelteRender.Rows1016Context
import SvelteRender.Rows1016Command
import SvelteRender.AxiomsRows1016
import SvelteRender.Rows1112AllBind
import SvelteRender.Rows1112AllLog
import SvelteRender.Rows1112AllForward
import SvelteRender.AxiomsRows1112All
import SvelteRender.Rows091321Live
import SvelteRender.Rows091321Timing
import SvelteRender.Rows091321TimingReach
import SvelteRender.AxiomsRows091321
import SvelteRender.Rows091321Frame
import SvelteRender.Rows091321Command

namespace SvelteRender

/-- The subcommands of `svelte-model` that this library provides
    (sec-annex-d-core-executable): `render` (sec-instantiatefragment, sec-term-mount). -/
def commands : List SvelteCore.Command := [Cmd.renderCommand] ++ [Motion.Cmd.motionCommand] ++
  [Comp.Cmd.componentsCommand] ++
  [BindEvents.Cmd.bindEventsCommand] ++
  [MotionU.Cmd.unitsCommand] ++
  [BindEventsExt.Cmd.bindEventsExtCommand] ++
  [Integ.Cmd.integrationCommand] ++
  [Unify.Cmd.unifyCommand] ++
  [BindEventsInt.Cmd.bindEventsIntCommand] ++
  [Link.Cmd.linkCommand] ++
  [Upd.Cmd.updateCommand] ++
  [MotionU.Rows091321.Cmd.framesCommand]

end SvelteRender
