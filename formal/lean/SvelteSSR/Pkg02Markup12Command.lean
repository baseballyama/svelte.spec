/-
  Annex D.7 (SvelteSSR), package 02-markup-12: the command `whitespace` of `svelte-model`.

  The input is that of `render`, with `compileOptions` (`namespace`, `preserveWhitespace`) as for `render-options`. The
  command lowers all components with `SvelteRender.Pkg02Markup12.progCo`, the program of the theorems of the package,
  and gives for each step: `html`, the canonical DOM after `mount` or `update`; `body`, the HTML of the server output
  without hydration markers; `parsed`, the canonical DOM of this HTML as the HTML parser reads it, before hydration; and
  for the first step `hydrated`, the hydration of the server output. See spec/93-annex-d-formal/07-ssr.md.
-/
import SvelteSSR.Pkg02Markup12
import SvelteSSR.Exe
import SvelteRender.RowsOptionsCommand

namespace SvelteSSR.Pkg02Markup12.Cmd

open Lean SvelteCore SvelteRender SvelteRender.Tiny SvelteRender.Cmd SvelteSSR SvelteSSR.Cmd

/-- The steps of the client (sec-annex-d-render-executable): `mount` in the first scope, then `update`. -/
def client (P : Prog) (body : List RNode) (fuel : Nat) : Nat → Option (List (Inst TV)) → List (Scope TV) → List Json
  | _, _, [] => []
  | g, cur, sc :: rest =>
    let r := match cur with
      | none => mount P Tiny.ctx g fuel [] sc body
      | some is => update P Tiny.ctx g fuel [] sc body is
    match r with
    | .ok is => Json.str (canon (Tree.stripL (Inst.viewL is))) :: client P body fuel (g + 1) (some is) rest
    | .error e => [errJson e]

/-- `whitespace` on one input (sec-annex-d-ssr-executable). -/
def runWhitespace (j : Json) : Except String Json := do
  let co ← Rows.Cmd.compileOf j
  let inp ← (fromJson? j : Except String RenderIn)
  let comps := inp.components.map fun c => (c.name, c.props.map (fun p => (p.name, p.default.map mkJs)), c.fragment)
  let P ← SvelteRender.Pkg02Markup12.progCo co Tiny.renderCall comps
  let d ← match P.comp inp.main with
    | some d => pure d
    | none => throw s!"unknown main component {inp.main}"
  let fuel := inp.fuel.getD 64
  let scopes ← inp.steps.mapM stepScope
  let lw : Lowered := { prog := P, body := d.body, fuel := fuel, scopes := scopes }
  let htmls := client P d.body fuel 0 none scopes
  let steps := (scopes.zip htmls).map fun (sc, html) =>
    match serverOf lw sc with
    | .ok out =>
      let parsed : List (DNode (Lis TV)) := parseHtml (serList out.1)
      Json.mkObj [("html", html), ("body", Json.str (String.ofList (serList (stripList out.1)))),
        ("parsed", Json.str (canonD (stripList parsed)))]
    | .error e => Json.mkObj [("html", html), ("server", errJson e)]
  let hyd ← match scopes with
    | sc :: _ => match serverOf lw sc with
      | .ok out => pure (hydrateJson lw out sc)
      | .error e => pure (errJson e)
    | [] => throw "no step"
  pure (Json.mkObj [("steps", Json.arr steps.toArray), ("hydrated", hyd)])

/-- The command of the package (sec-annex-d-core-executable). -/
def commands : List SvelteCore.Command :=
  [{ name := "whitespace"
     summary := "white space processing (CleanFragmentNodes) with preserveWhitespace: the DOM after mount and updates, the server output and its hydration, from one program (Annex D.7)"
     run := batch runWhitespace }]

end SvelteSSR.Pkg02Markup12.Cmd
