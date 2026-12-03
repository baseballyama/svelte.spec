/-
  Annex D.5 (SvelteStatic): the subcommand `check-rows` of `svelte-model`
  (sec-annex-d-core-executable, sec-annex-d-static-rows): the diagnostics of `check` followed by
  the codes that `check` and `checkAll` did not decide and that this part of the model decides on
  the same input: `const_tag_invalid_reference` (snippet.props.const-reference-async,
  SvelteStatic/RowsConstRef.lean).

  Input: the input of `check` (`{component, syntax, static, options}`), or an array of them.
  Output: `{"mode", "diagnostics"}`, each diagnostic `{code, severity, span}`.
-/
import SvelteStatic.RowsConstRef

namespace SvelteStatic.Rows

open SvelteCore

/-- The JSON form of a diagnostic of a code that `Code` does not list
    (sec-annex-d-static-executable). -/
def extraJson (code : String) (sev : Severity) (sp : Span) : Lean.Json :=
  Lean.Json.mkObj [("code", Lean.Json.str code), ("severity", Lean.toJson sev),
    ("span", Lean.toJson sp)]

/-- The output of `check-rows` for one input (sec-annex-d-static-rows). -/
def runRowsOne (j : Lean.Json) : Except String Lean.Json := do
  let i : CheckInput ← Lean.fromJson? j
  let syn := i.«syntax».toJsSyntax
  let st := i.«static».toJsStatic
  let ds := check syn st i.options i.component
  let extra := (constRefSpans syn st i.options i.component).map
    (extraJson "const_tag_invalid_reference" .error)
  return Lean.Json.mkObj
    [("mode", Lean.toJson (determineMode syn st i.options i.component)),
     ("diagnostics", Lean.Json.arr ((ds.map Diagnostic.toJson) ++ extra).toArray)]

/-- The subcommand `check-rows` (sec-annex-d-core-executable, sec-annex-d-static-rows). -/
def checkRowsCommand : Command where
  name := "check-rows"
  summary := "static semantics: `check` and const_tag_invalid_reference " ++
    "(input: {component, syntax, static, options} or an array of them)"
  run j := match j with
    | .arr xs => do
      let outs ← xs.toList.mapM (fun x => match runRowsOne x with
        | .ok o => pure o
        | .error e => pure (Lean.Json.mkObj [("error", Lean.Json.str e)]))
      return Lean.Json.arr outs.toArray
    | _ => runRowsOne j

end SvelteStatic.Rows
