/-
  Annex D.7 (SvelteSSR), work package 09-control-flow-09: a component that satisfies the hypotheses
  of `hydrate_pending` and `hydrate_continues`, from the examples of the machine.
-/
import SvelteSSR.Pkg09ControlFlow09Hydrate
import SvelteSSR.Exe
import SvelteRender.Pkg09ControlFlow09Examples

namespace SvelteSSR.Pkg09ControlFlow09.Examples

open SvelteCore SvelteRender SvelteSSR SvelteSSR.Cmd
open SvelteRender.Pkg09ControlFlow09 SvelteRender.Pkg09ControlFlow09.Examples

set_option autoImplicit false

/-- The operations of the server, on Strings; no value is nullish. -/
def Sv : SCtx String :=
  { SvelteRender.Pkg09ControlFlow09.Examples.C with
    nullish := fun _ => false
    isThenable := fun v => v == "t0"
    boolOf? := fun _ => none
    transformError := none
    noop := "noop" }

theorem lawful : Sv.Lawful :=
  { text_string := fun _ _ h => by cases h; rfl
    string_ofString := fun _ => rfl
    nullish_ofString := fun _ => rfl }

/-- The component of the examples of the machine, evaluated with the operations of the server. -/
def Sh : Sys String := { S true with C := Sv.srv }

/-- Every hypothesis of `hydrate_pending` holds for it, with any nodes after the block. -/
example (rest : List (DNode (Lis String))) :
    ∃ c out nodes log, (start Sh true [] (sc "t0")).slot = some ⟨0, .pending, c⟩ ∧
      sNode Sh.P Sv modelMarkers (sRender Sh.P Sv modelMarkers 2) (sc "t0") Sh.B.node = .ok out ∧
      claimNode modelMarkers (.await 0 c) (dStripL out ++ rest) = .ok (nodes, rest, log) ∧
      log.all HAction.adopting = true := by
  obtain ⟨h1, _, out, h3, _, nodes, log, h5, h6, _⟩ :=
    hydrate_pending Sh Sv rfl lawful
      (progAdmB_sound _ rfl)
      modelMarkers modelMarkers_ok [] (sc "t0") (sc "t0") (v := "t0") rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rest
  exact ⟨_, out, nodes, log, h1, h3, h5, h6⟩

/-- The hydration ends without an exception (`hydrate_continues`). -/
example : Clean (start Sh true [] (sc "t0")) := cleanB_sound (by decide +kernel)

end SvelteSSR.Pkg09ControlFlow09.Examples
