/-
  Annex D.5 (SvelteStatic): the input and the output of the subcommand `check-codes` of `svelte-model`
  (sec-annex-d-core-executable, sec-annex-d-static-executable): `check` with the rules of the
  compile codes that `check` does not decide (`checkAll`, sec-annex-d-static-codes).

  Input: one object, or an array of objects, with the fields of the input of `check`
  (`component`, `syntax`, `static`, `options`) and `codes` (a `CodesTable`), `compileOptions` (an
  `OptValue`, the compile options object; when absent, the object that `options` describes) and
  `filtered` (the warning codes for which the `warningFilter` option returns a falsy value).
  Output: `{"mode", "diagnostics": [{"code", "severity", "span"}]}` for each input.
-/
import SvelteStatic.CodesRules
import SvelteStatic.Command

namespace SvelteStatic

open SvelteCore

/-- The compile options object that the options of `check` describe (sec-compile-options). -/
def CheckOptions.toCompile (o : CheckOptions) : OptValue :=
  .object ((match o.runes with | some b => [⟨"runes", .bool b⟩] | none => []) ++
    (if o.customElement then [⟨"customElement", .bool true⟩] else []) ++
    (if o.experimentalAsync then [⟨"experimental", .object [⟨"async", .bool true⟩]⟩] else []))

/-- The output of `check-codes` for one input (sec-annex-d-static-executable), with the diagnostics
    of `diags` (`checkAllScoped`, ScopedCommand.lean, or `checkAll`). -/
def runCodesOne (diags : JsSyntax → JsStatic → JsCodes → OptValue → List String → Component →
    List XDiagnostic) (j : Lean.Json) : Except String Lean.Json := do
  let i : CheckInput ← Lean.fromJson? j
  let codes : CodesTable ← match j.getObjVal? "codes" with
    | .ok Lean.Json.null | .error _ => pure {}
    | .ok v => Lean.fromJson? v
  let co : OptValue ← match j.getObjVal? "compileOptions" with
    | .ok Lean.Json.null | .error _ => pure i.options.toCompile
    | .ok v => Lean.fromJson? v
  let filtered : List String ← match j.getObjVal? "filtered" with
    | .ok Lean.Json.null | .error _ => pure []
    | .ok v => Lean.fromJson? v
  let syn := i.«syntax».toJsSyntax
  let st := i.«static».toJsStatic
  let ds := diags syn st codes.toJsCodes co filtered i.component ++
    (localConstDiags (i.localConst.getD [])).map XDiagnostic.ofBase
  return Lean.Json.mkObj
    [("mode", Lean.toJson (determineMode syn st (CheckOptions.ofCompile co) i.component)),
     ("diagnostics", Lean.Json.arr (ds.map XDiagnostic.toJson).toArray)]

end SvelteStatic
