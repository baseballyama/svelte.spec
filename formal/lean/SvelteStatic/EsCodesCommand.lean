/-
  Annex D.5 (SvelteStatic): the input and the output of the subcommand `check-ext` of `svelte-model`
  (sec-annex-d-core-executable, sec-annex-d-static-es).

  `check-ext`: the input of `check-es` whose groups also have a `place` (`moduleScript`,
  `instanceScript` or `template`); the output is that of `check-es`, with the diagnostics of
  `SvelteStatic/EsCodes.lean` (`state_referenced_locally`, the performance warnings and the class
  rules) appended, without the warnings that `svelte-ignore` comments of the scripts suppress.
-/
import SvelteStatic.EsCodes
import SvelteStatic.EsCommand

namespace SvelteStatic

open SvelteCore

namespace Es

/-- `check` on the derived oracle with the diagnostics of `EsCodes` (sec-annex-d-static-es):
    the diagnostics of both, as JSON objects, and the mode. -/
def checkExt (diags : JsSyntax → JsStatic → CheckOptions → Component → List Diagnostic)
    (gs : List PlacedGroup) (t : SyntaxTable) (s : StaticTable) (o : CheckOptions)
    (c : Component) : SvelteStatic.Mode × List Diagnostic × List EDiag :=
  let an := gs.map (fun g => (Group.mk g.roots g.span, analyze g.roots))
  let syn := (deriveSyntax an t).toJsSyntax
  let st := (deriveStatic an t s).toJsStatic
  let x := mkCtx syn st o c
  let ext := (componentDiags x gs).filter (fun d =>
    !(d.code.severity == .warning && (x.scriptIgnoreCodes d.sp).contains d.code.name))
  (x.mode, diags syn st o c, ext)

/-- The output of `check-ext` for one input. (sec-annex-d-static-es) -/
def runExtOne (diags : JsSyntax → JsStatic → CheckOptions → Component → List Diagnostic)
    (j : Lean.Json) : Except String Lean.Json := do
  let i : CheckInput ← Lean.fromJson? j
  let gs : List PlacedGroup ← match j.getObjVal? "es" with
    | .ok Lean.Json.null | .error _ => pure []
    | .ok v => Lean.fromJson? v
  let (mode, ds, ext) := checkExt diags gs i.«syntax» i.«static» i.options i.component
  return Lean.Json.mkObj
    [("mode", Lean.toJson mode),
     ("diagnostics", Lean.Json.arr (((ds ++ localConstDiags (gs.flatMap fun g =>
        localConstSpans (analyze g.roots))).map Diagnostic.toJson) ++ (ext.map EDiag.toJson)).toArray)]

/-- Runs a command on one input or on each element of an array. (sec-annex-d-core-executable) -/
def runEach (f : Lean.Json → Except String Lean.Json) : Lean.Json → Except String Lean.Json
  | .arr xs => do
    let outs ← xs.toList.mapM (fun x => match f x with
      | .ok o => pure o
      | .error e => pure (Lean.Json.mkObj [("error", Lean.Json.str e)]))
    return Lean.Json.arr outs.toArray
  | j => f j

end Es

end SvelteStatic
