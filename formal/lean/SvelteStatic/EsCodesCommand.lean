/-
  Annex D.5 (SvelteStatic): the subcommands `check-ext` and `check-module` of `svelte-model`
  (sec-annex-d-core-executable, sec-annex-d-static-es).

  `check-ext`: the input of `check-es` whose groups also have a `place` (`moduleScript`,
  `instanceScript` or `template`); the output is that of `check-es`, with the diagnostics of
  `SvelteStatic/EsCodes.lean` (`state_referenced_locally`, the performance warnings and the class
  rules) appended, without the warnings that `svelte-ignore` comments of the scripts suppress.

  `check-module`: a Svelte module (sec-svelte-modules-early-errors) as `{"roots": [Es], "span": Span,
  "exports": [Ident]}`, or an array of them; the output is `{"diagnostics": [...]}`.
-/
import SvelteStatic.EsCodes
import SvelteStatic.EsCommand

namespace SvelteStatic

open SvelteCore

namespace Es

/-- `check` on the derived oracle with the diagnostics of `EsCodes` (sec-annex-d-static-es):
    the diagnostics of both, as JSON objects, and the mode. -/
def checkExt (gs : List PlacedGroup) (t : SyntaxTable) (s : StaticTable) (o : CheckOptions)
    (c : Component) : SvelteStatic.Mode × List Diagnostic × List EDiag :=
  let an := gs.map (fun g => (Group.mk g.roots g.span, analyze g.roots))
  let syn := (deriveSyntax an t).toJsSyntax
  let st := (deriveStatic an t s).toJsStatic
  let x := mkCtx syn st o c
  let ext := (componentDiags x gs).filter (fun d =>
    !(d.code.severity == .warning && (x.scriptIgnoreCodes d.sp).contains d.code.name))
  (x.mode, check syn st o c, ext)

/-- The output of `check-ext` for one input. (sec-annex-d-static-es) -/
def runExtOne (j : Lean.Json) : Except String Lean.Json := do
  let i : CheckInput ← Lean.fromJson? j
  let gs : List PlacedGroup ← match j.getObjVal? "es" with
    | .ok Lean.Json.null | .error _ => pure []
    | .ok v => Lean.fromJson? v
  let (mode, ds, ext) := checkExt gs i.«syntax» i.«static» i.options i.component
  return Lean.Json.mkObj
    [("mode", Lean.toJson mode),
     ("diagnostics", Lean.Json.arr ((ds.map Diagnostic.toJson) ++ (ext.map EDiag.toJson)).toArray)]

/-- The output of `check-module` for one input. (sec-svelte-modules-early-errors) -/
def runModuleOne (j : Lean.Json) : Except String Lean.Json := do
  let m : ModuleInput ← Lean.fromJson? j
  return Lean.Json.mkObj
    [("diagnostics", Lean.Json.arr ((moduleDiags m).map EDiag.toJson).toArray)]

/-- Runs a command on one input or on each element of an array. (sec-annex-d-core-executable) -/
def runEach (f : Lean.Json → Except String Lean.Json) : Lean.Json → Except String Lean.Json
  | .arr xs => do
    let outs ← xs.toList.mapM (fun x => match f x with
      | .ok o => pure o
      | .error e => pure (Lean.Json.mkObj [("error", Lean.Json.str e)]))
    return Lean.Json.arr outs.toArray
  | j => f j

/-- The subcommand `check-ext` (sec-annex-d-static-es). -/
def checkExtCommand : Command where
  name := "check-ext"
  summary := "check-es with the codes decided over ECMAScript syntax trees: " ++
    "state_referenced_locally, perf_avoid_*, class fields (input: the input of check-es " ++
    "whose groups have a place)"
  run := runEach runExtOne

/-- The subcommand `check-module` (sec-annex-d-static-es, sec-svelte-modules-early-errors). -/
def checkModuleCommand : Command where
  name := "check-module"
  summary := "the early errors and warnings of a Svelte module from its ECMAScript syntax tree " ++
    "(input: {roots, span, exports} or an array of them)"
  run := runEach runModuleOne

end Es

end SvelteStatic
