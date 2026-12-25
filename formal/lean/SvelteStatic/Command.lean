/-
  Annex D.3 (SvelteStatic): the input and the output of the subcommand `check` of `svelte-model`
  (sec-annex-d-core-executable, sec-annex-d-static-executable).

  Input: one object `{"component": Component, "syntax": SyntaxTable, "static": StaticTable,
  "options": CheckOptions, "localConst": [Span]}` (`localConst`, which can be left out: the
  assignments to constants of nested scopes, `LocalConst.lean`) in the JSON form of the derived `FromJson` instances, or an array of
  such objects. Output: `{"mode": "runes" | "legacy", "diagnostics": [{"code", "severity",
  "span"}]}` for each input (an array for an array input).
-/
import SvelteStatic.LocalConst

namespace SvelteStatic

open SvelteCore

/-- One input of `check` (sec-annex-d-static-executable). -/
structure CheckInput where
  component : Component
  «syntax» : SyntaxTable
  «static» : StaticTable
  options : CheckOptions := {}
  localConst : Option (List Span) := none
deriving Lean.FromJson, Lean.ToJson

/-- The output of `check` for one input: the mode (sec-determinecomponentmode) and the
    diagnostics of `diags` (`checkScoped`, ScopedCommand.lean, or `check`). -/
def runOne (diags : JsSyntax → JsStatic → CheckOptions → Component → List Diagnostic)
    (j : Lean.Json) : Except String Lean.Json := do
  let i : CheckInput ← Lean.fromJson? j
  let syn := i.«syntax».toJsSyntax
  let st := i.«static».toJsStatic
  let ds := diags syn st i.options i.component ++ localConstDiags (i.localConst.getD [])
  return Lean.Json.mkObj
    [("mode", Lean.toJson (determineMode syn st i.options i.component)),
     ("diagnostics", Lean.Json.arr (ds.map Diagnostic.toJson).toArray)]

end SvelteStatic
