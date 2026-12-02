/-
  Annex D.3 (SvelteStatic): the subcommand `check` of `svelte-model`
  (sec-annex-d-core-executable, sec-annex-d-static-executable).

  Input: one object `{"component": Component, "syntax": SyntaxTable, "static": StaticTable,
  "options": CheckOptions}` in the JSON form of the derived `FromJson` instances, or an array of
  such objects. Output: `{"mode": "runes" | "legacy", "diagnostics": [{"code", "severity",
  "span"}]}` for each input (an array for an array input).
-/
import SvelteStatic.Checks

namespace SvelteStatic

open SvelteCore

/-- One input of `check` (sec-annex-d-static-executable). -/
structure CheckInput where
  component : Component
  «syntax» : SyntaxTable
  «static» : StaticTable
  options : CheckOptions := {}
deriving Lean.FromJson, Lean.ToJson

/-- The output of `check` for one input: the mode (sec-determinecomponentmode) and the
    diagnostics (`check`). -/
def runOne (j : Lean.Json) : Except String Lean.Json := do
  let i : CheckInput ← Lean.fromJson? j
  let syn := i.«syntax».toJsSyntax
  let st := i.«static».toJsStatic
  let ds := check syn st i.options i.component
  return Lean.Json.mkObj
    [("mode", Lean.toJson (determineMode syn st i.options i.component)),
     ("diagnostics", Lean.Json.arr (ds.map Diagnostic.toJson).toArray)]

/-- The subcommand `check` (sec-annex-d-core-executable). -/
def checkCommand : Command where
  name := "check"
  summary := "static semantics: the mode and the early errors and warnings of a component " ++
    "(input: {component, syntax, static, options} or an array of them)"
  run j := match j with
    | .arr xs => do
      let outs ← xs.toList.mapM (fun x => match runOne x with
        | .ok o => pure o
        | .error e => pure (Lean.Json.mkObj [("error", Lean.Json.str e)]))
      return Lean.Json.arr outs.toArray
    | _ => runOne j

end SvelteStatic
