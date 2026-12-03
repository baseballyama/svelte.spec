/-
  Annex D.5 (SvelteStatic): the subcommand `check-codes` of `svelte-model`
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

/-- The output of `check-codes` for one input (sec-annex-d-static-executable). -/
def runCodesOne (j : Lean.Json) : Except String Lean.Json := do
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
  let ds := checkAll syn st codes.toJsCodes co filtered i.component
  return Lean.Json.mkObj
    [("mode", Lean.toJson (determineMode syn st (CheckOptions.ofCompile co) i.component)),
     ("diagnostics", Lean.Json.arr (ds.map XDiagnostic.toJson).toArray)]

/-- The subcommand `check-codes` (sec-annex-d-core-executable). -/
def checkCodesCommand : Command where
  name := "check-codes"
  summary := "static semantics with every decided compile code: check and the rules of the " ++
    "compile options, svelte:options, HTML structure, bindings, template tags, TypeScript and " ++
    "style sheets (input: {component, syntax, static, options, codes, compileOptions, filtered} " ++
    "or an array of them)"
  run j := match j with
    | .arr xs => do
      let outs ← xs.toList.mapM (fun x => match runCodesOne x with
        | .ok o => pure o
        | .error e => pure (Lean.Json.mkObj [("error", Lean.Json.str e)]))
      return Lean.Json.arr outs.toArray
    | _ => runCodesOne j

end SvelteStatic
