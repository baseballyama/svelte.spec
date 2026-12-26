/-
  Annex D.7 (SvelteSSR): the hypotheses of the theorems of the package 92-annex-c-diagnostics-05
  about a11y.warning-only are satisfiable, and `outcome` distinguishes programs: small components,
  decided by the kernel.
-/
import SvelteSSR.Pkg92AnnexCDiagnostics05
import SvelteStatic.Pkg92AnnexCDiagnostics05Examples

namespace SvelteSSR.Pkg92AnnexCDiagnostics05

open SvelteCore SvelteStatic.A11y SvelteStatic.Unified
open SvelteStatic.Pkg92AnnexCDiagnostics05 (exInput exImg)

/-- A program of one component with a template, in runes mode, without a filter. -/
def exSource (f : Fragment) : Source :=
  { name := "Main", input := exInput true [], component := exComponent f }

/-! The hypotheses of `compiles` and the content of `warning_only`: the component has an accessibility
warning, no error, and with `silent` no diagnostic. -/

#guard (diagnostics (exSource [exImg])).map (·.code.name) == ["a11y_missing_attribute"]
#guard (errors (exSource [exImg])).isEmpty
#guard (diagnostics (silent (exSource [exImg]))).isEmpty
#guard (diagnostics (exSource [exIgnore "a11y_missing_attribute", exImg])).isEmpty

/-- `SameButSilence` for a component with an ordinary comment and the one with a `svelte-ignore`
    comment in its place; it does not hold for components with other elements. -/
example :
    SameButSilence (exSource [.comment ⟨"c", sp0⟩, exImg])
      (exSource [exIgnore "a11y_missing_attribute", exImg]) ∧
    ¬ SameButSilence (exSource [exImg]) (exSource [exNode "p" []]) := by
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, fun h => ?_⟩
  have h := congrArg Component.fragment h.component
  simp [exSource, exComponent, exImg, exNode, SvelteStatic.Pkg02Markup05.mute,
    SvelteStatic.Pkg02Markup05.muteNodes, SvelteStatic.Pkg02Markup05.muteNode,
    SvelteStatic.Pkg02Markup05.muteElement] at h

end SvelteSSR.Pkg92AnnexCDiagnostics05
