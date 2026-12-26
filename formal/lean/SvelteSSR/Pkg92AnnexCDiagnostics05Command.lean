/-
  Annex D.7 (SvelteSSR), work package 92-annex-c-diagnostics-05: the subcommand `compile-run` of
  `svelte-model` (sec-annex-d-core-executable), which runs `outcome` and `diagnostics`, the functions
  of the theorems about a11y.warning-only.

  Input: { "main": <name>, "components": [{ "name", "props": [{ "name", "default" }], "check": <an input
  of check-ignores> }], "steps": [<root scope: a list of names and expression texts>], "fuel" }, or an
  array of such objects.
  Output: { "diagnostics": [<the diagnostics of each component>], "accepted": <Boolean>,
            "errors": [...] (rejected),
            "client": [<the canonical DOM after the mount and after each update>],
            "server": [{ "body", "head", "html": <the canonical DOM of the parsed body> }],
            "hydration": [{ "outcome", "html" }] (accepted) }
-/
import SvelteSSR.Pkg92AnnexCDiagnostics05
import SvelteStatic.Pkg02Markup05Command

namespace SvelteSSR.Pkg92AnnexCDiagnostics05

open SvelteCore SvelteRender SvelteRender.Tiny SvelteRender.Cmd SvelteSSR.Cmd Lean
open SvelteStatic SvelteStatic.A11y SvelteStatic.Unified SvelteStatic.Es
open SvelteStatic.Pkg02Markup05 (JsFacts)

/-- A component from an input of `check-ignores` (the reading is that of `check-ignores`). -/
def sourceOf (name : String) (props : List (String × Option Js)) (j : Json) : Except String Source := do
  let i : CheckInput ← fromJson? j
  let codes : CodesTable ← fieldD j "codes" {}
  let co : OptValue ← fieldD j "compileOptions" i.options.toCompile
  let filtered : List String ← fieldD j "filtered" []
  let gs : List PlacedGroup ← fieldD j "es" []
  let renderer : RendererOption ← fieldD j "renderer" .unset
  let text : TextTable ← match j.getObjVal? "text" with
    | .ok Json.null | .error _ => pure {}
    | .ok v => fromJson? v
  let side ← match j.getObjVal? "side" with
    | .ok Json.null | .error _ => pure {}
    | .ok v => SideTable.ofJson v
  let js : JsFacts ← fromJson? (← j.getObjVal? "js")
  pure { name, props, facts := js, component := i.component,
         input := ⟨gs, i.«syntax», i.«static», codes.toJsCodes, co, filtered, renderer, text, side⟩ }

/-- The JSON form of the result of a step (sec-annex-d-ssr-executable). -/
def resultJson {A : Type} (f : A → Json) : R TV A → Json
  | .ok a => f a
  | .error e => errJson e

/-- The JSON form of a hydration. -/
def hydrationJson : Outcome TV → Json
  | .hydrated _ body _ _ =>
    Json.mkObj [("outcome", "hydrated"), ("html", Json.str (canonD (dStripL body)))]
  | .recovered _ body _ _ =>
    Json.mkObj [("outcome", "recovered"), ("html", Json.str (canonD body))]
  | .failed _ _ => Json.mkObj [("outcome", "failed")]

/-- The JSON form of the behavior of a program. -/
def behaviorJson (b : Behavior TV) : List (String × Json) :=
  [("client", Json.arr (b.client.map (resultJson fun is =>
      Json.str (canon (Tree.stripL (Inst.viewL is))))).toArray),
   ("server", Json.arr (b.server.map (resultJson fun out =>
      let parsed : List (DNode Unit) := parseHtml (serList out.1)
      Json.mkObj [("body", Json.str (String.ofList (serList out.1))),
        ("head", Json.str (String.ofList (serList out.2))),
        ("html", Json.str (canonD (dStripL parsed)))])).toArray),
   ("hydration", Json.arr (b.hydration.map (resultJson hydrationJson)).toArray)]

/-- `compile-run` on one input (sec-annex-d-core-executable). -/
def runOne (j : Json) : Except String Json := do
  let main ← j.getObjValAs? String "main"
  let comps ← j.getObjValAs? (List Json) "components"
  let steps ← j.getObjValAs? (List (List (String × String))) "steps"
  let fuel : Nat ← fieldD j "fuel" 64
  let ss ← comps.mapM fun c => do
    let name ← c.getObjValAs? String "name"
    let props : List PropIn ← fieldD c "props" []
    sourceOf name (props.map fun p => (p.name, p.default.map mkJs)) (← c.getObjVal? "check")
  let scopes ← steps.mapM stepScope
  let ds := ("diagnostics", Json.arr (ss.map fun s =>
    Json.arr ((diagnostics s).map UDiag.toJson).toArray).toArray)
  match outcome tinyS modelMarkers Tiny.renderCall main fuel scopes ss with
  | .error es => pure (Json.mkObj [ds, ("accepted", false),
      ("errors", Json.arr (es.map UDiag.toJson).toArray)])
  | .ok (.error e) => throw e
  | .ok (.ok b) => pure (Json.mkObj (ds :: ("accepted", true) :: behaviorJson b))

/-- The subcommand `compile-run` (sec-annex-d-core-executable). -/
def compileRunCommand : SvelteCore.Command where
  name := "compile-run"
  summary := "the diagnostics of the components of a program and, if none is an error, its client " ++
    "rendering and updates, server output and hydration (input: main, components with an input of " ++
    "check-ignores each, steps; or an array of them)"
  run := batch runOne

end SvelteSSR.Pkg92AnnexCDiagnostics05
