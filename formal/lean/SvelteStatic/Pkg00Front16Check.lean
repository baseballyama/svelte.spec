/-
  Annex D.5 (SvelteStatic), work package 00-front-16: **the unified check of a component does not depend
  on positions** (notation.tests.whitespace-insignificant).

  The checks read the source text at two places: `spaceAfterBrace` (the white space after the `{` of a tag,
  sec-blocks-syntax) and `checkAutoClosed` (the end tag that closes an element implicitly,
  sec-closed-by-end-tag). `W.c sab ac` is the definition `c` with `sab` in place of the first and `ac` in
  place of the second; `unifiedLate_eq` says that the function that the subcommand `check-unified` runs is
  `W.SvelteStatic.unifiedLate` with the two answers that the source text gives. `R` of it says that for a
  component and an input with moved positions it gives the same diagnostics, in the same order, at the
  moved positions.
-/
import SvelteStatic.Pkg00Front16Component

set_option maxHeartbeats 0

open Lean Meta Elab in
/-- `lift_source c d ...`: the definitions `W.c`, `W.d`, ... with the two answers of the source text as
    parameters, in the order of their use. -/
elab "lift_source " cs:ident+ : command => Command.liftTermElabM do
  let sabT ← mkArrow (mkConst ``SvelteCore.Span) (mkConst ``Bool)
  let acT ← mkAppM ``List #[mkConst ``SvelteStatic.XDiagnostic]
  let names ← cs.mapM fun c => realizeGlobalConstNoOverloadWithInfo c
  let pre := `SvelteStatic.Pkg00Front16.W
  for n in names do
    let ci ← getConstInfo n
    withLocalDeclD `sab sabT fun sab => withLocalDeclD `ac acT fun ac => do
      let v := ci.value!.replace fun
        | .const c _ =>
          if c == ``SvelteStatic.Ctx.spaceAfterBrace then some (.lam `x (mkConst ``SvelteStatic.Ctx) sab .default)
          else if c == ``SvelteStatic.XCtx.checkAutoClosed then some (.lam `y (mkConst ``SvelteStatic.XCtx) ac .default)
          else if names.contains c then some (mkApp2 (mkConst (pre ++ c)) sab ac)
          else none
        | _ => none
      let v ← mkLambdaFVars #[sab, ac] (← Core.betaReduce v)
      addAndCompile <| .defnDecl { name := pre ++ n, levelParams := [], type := ← inferType v, value := v,
                                   hints := .abbrev, safety := .safe }

namespace SvelteStatic.Pkg00Front16

open SvelteCore

lift_source SvelteStatic.Ctx.fragmentDiags SvelteStatic.Ctx.checkTemplate SvelteStatic.Ctx.base
  SvelteStatic.Ctx.checkClassNames SvelteStatic.check SvelteStatic.Pkg03Scoping04.checkCtx
  SvelteStatic.lateDiags SvelteStatic.XCtx.rules SvelteStatic.checkAll SvelteStatic.Unified.checkUnified
  SvelteStatic.Unified.checkUnifiedFull SvelteStatic.unifiedLate

/-- Whether white space follows the first character of a span of the source text (sec-blocks-syntax). -/
def spaceAfter (src : String) (sp : Span) : Bool := (charAt src (sp.start + 1)).any isJsWhitespace

/-- The diagnostics of the elements that are closed implicitly (sec-closed-by-end-tag). -/
def closedDiags (src : String) (ns : List Node) : List XDiagnostic :=
  (XCtx.autoClosed src 1 none ns).1.map (xdiag .element_implicitly_closed)

/-- **The function that `check-unified` runs** reads the source text for these two answers only. -/
theorem unifiedLate_eq (u : Unified.UInput) (c : Component) :
    _root_.SvelteStatic.unifiedLate u c =
      W.SvelteStatic.unifiedLate (spaceAfter c.source) (closedDiags c.source c.fragment) u c := rfl

param SvelteStatic.Pkg00Front16.W.SvelteStatic.unifiedLate

end SvelteStatic.Pkg00Front16
