/-
  Annex D.3 (SvelteStatic): the subcommand `a11y` of `svelte-model` (sec-annex-d-core-executable,
  sec-annex-d-static-a11y).

  Input: one object `{"component": Component, "syntax": SyntaxTable, "static": StaticTable,
  "options": CheckOptions, "renderer": RendererOption, "text": TextTable, "filtered": [code]}`
  (the fields of the input of `check`, the option `experimental.customRenderer`, the answers of
  the oracle `JsText`, and the codes that the `warningFilter` option rejects; the last three may
  be left out), or an array of such objects. Output: `{"mode": "runes" | "legacy", "warnings":
  [{"code", "span", "rule"}]}` for each input, where `warnings` is `a11yReported` of
  `a11yCheck` and `rule` the requirement of the rule that produced the warning.
-/
import SvelteStatic.A11y
import SvelteStatic.Command

namespace SvelteStatic.A11y

open SvelteCore

/-- One input of `a11y` (sec-annex-d-static-a11y). -/
structure A11yInput where
  component : Component
  «syntax» : SyntaxTable
  «static» : StaticTable
  options : CheckOptions := {}
  renderer : RendererOption := .unset
  text : TextTable := {}
  /-- The codes for which the `warningFilter` compile option returns false (a11y.warning-filter). -/
  filtered : List A11yCode := []
deriving Lean.FromJson

/-- The output of `a11y` for one input: the mode (sec-determinecomponentmode) and the warnings
    (`a11yCheck`), each with the requirement of its rule. -/
def runA11y (j : Lean.Json) : Except String Lean.Json := do
  let i : A11yInput ← Lean.fromJson? j
  let syn := i.«syntax».toJsSyntax
  let st := i.«static».toJsStatic
  let orc := i.text.toJsText
  let c := i.component
  let mode := determineMode syn st i.options c
  let ren := rendererModule syn i.renderer c
  let keep (d : A11yDiag) : Bool := !i.filtered.contains d.code
  let ws := a11yReported keep (a11yCheck syn st i.options orc i.renderer c)
  -- the rules of the warnings, in the same order (the filter of `a11yWarnings`)
  let rules : List RawWarning := match ren with
    | .module _ => []
    | _ => (a11yRaw orc c).filter (fun (w : RawWarning) =>
        !ignored (mode == .runes) w.ignores w.rule.code && !i.filtered.contains w.rule.code)
  return Lean.Json.mkObj
    [("mode", Lean.toJson mode),
     ("warnings", Lean.Json.arr ((ws.zip (rules.map (fun (w : RawWarning) => w.rule.req) ++ List.replicate ws.length "")).map
        (fun (d, r) => Lean.Json.mkObj [("code", Lean.Json.str d.code.name),
          ("span", Lean.toJson d.span), ("rule", Lean.Json.str r)])).toArray)]

/-- The subcommand `a11y` (sec-annex-d-core-executable). -/
def a11yCommand : Command where
  name := "a11y"
  summary := "accessibility warnings of a component (input: the input of check, with " ++
    "renderer and text; or an array of them)"
  run j := match j with
    | .arr xs => do
      let outs ← xs.toList.mapM (fun x => match runA11y x with
        | .ok o => pure o
        | .error e => pure (Lean.Json.mkObj [("error", Lean.Json.str e)]))
      return Lean.Json.arr outs.toArray
    | _ => runA11y j

end SvelteStatic.A11y
