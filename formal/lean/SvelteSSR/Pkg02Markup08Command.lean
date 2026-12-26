/-
  Annex D.7 (SvelteSSR), package 02-markup-08: the command `ssr-markup` of `svelte-model`. The input is that of
  `render-markup`; the output is, for each step, the HTML of the body that `ssrTree` gives for the program of
  the server (`progOf` with `server := true`), without the hydration markers, which `server_comments` proves to
  be its only comments. See spec/93-annex-d-formal/07-ssr.md.
-/
import SvelteSSR.Pkg02Markup08
import SvelteRender.Pkg02Markup08Command

namespace SvelteSSR.Pkg02Markup08.Cmd

open Lean SvelteCore SvelteRender SvelteRender.Tiny SvelteRender.Cmd SvelteSSR SvelteSSR.Cmd
open SvelteRender.Pkg02Markup08.Cmd (MarkupIn progIn)

/-- `ssr-markup` on one input (sec-annex-d-ssr-executable). -/
def runServer (j : Json) : Except String Json := do
  let inp ← (fromJson? j : Except String MarkupIn)
  let (P, d) ← progIn inp true
  let scopes ← inp.steps.mapM stepScope
  let steps := scopes.map fun sc =>
    match ssrTree (L := Unit) P tinyS modelMarkers (inp.fuel.getD 64) sc d.body with
    | .ok (body, _) => Json.mkObj [("body", Json.str (String.ofList (serList (stripList body))))]
    | .error e => errJson e
  pure (Json.mkObj [("steps", Json.arr steps.toArray)])

/-- The command of the package (sec-annex-d-core-executable). -/
def commands : List SvelteCore.Command :=
  [{ name := "ssr-markup"
     summary := "server rendering of texts, comments and regular elements: the HTML of the body without hydration markers, per step (Annex D.7)"
     run := SvelteRender.Pkg02Markup08.Cmd.batch runServer }]

end SvelteSSR.Pkg02Markup08.Cmd
