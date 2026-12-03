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
  [BindEventsInt.Cmd.bindEventsIntCommand]

end SvelteRender
