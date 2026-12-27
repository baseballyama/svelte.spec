/-
  Annex D.6 (SvelteRender), package 02-markup-13: the command `namespaces` of `svelte-model`.

  The input is that of `render`, with `compileOptions` (`namespace`) as for `render-options`. The command makes the program
  with `Pkg02Markup13.compile`, the program of the theorems of the package, and gives for each step: `html`, the canonical DOM
  after `mount` or `update`, whose tags have the prefixes `svg:` and `math:`; `parser`, the canonical DOM that the HTML
  parser makes of it (`parseL`); and `order`, the lowercase names of its elements and its texts in document order (`orderL`).
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg02Markup13Fragment
import SvelteRender.RowsOptionsCommand
import SvelteRender.Pkg02Markup08Command

namespace SvelteRender.Pkg02Markup13.Cmd

open Lean SvelteCore SvelteRender SvelteRender.Tiny SvelteRender.Cmd SvelteRender.Pkg02Markup13

/-- The entries of a listing (ns.foreign-breakout.render): `<name>` for an element, and the texts between two elements as
    one. -/
def entries : List (Item TV) → List String
  | [] => []
  | .elem n _ :: rest => s!"<{n}>" :: entries rest
  | .text s :: rest | .raw s :: rest => match entries rest with
    | t :: more => if s == "" then t :: more else if t.startsWith "<" then s :: t :: more else (s ++ t) :: more
    | [] => if s == "" then [] else [s]

/-- The steps of the client (sec-annex-d-render-executable): `mount` in the first scope, then `update`. -/
def client (P : Prog) (body : List RNode) (fuel : Nat) : Nat → Option (List (Inst TV)) → List (Scope TV) → List Json
  | _, _, [] => []
  | g, cur, sc :: rest =>
    let r := match cur with
      | none => mount P Tiny.ctx g fuel [] sc body
      | some is => update P Tiny.ctx g fuel [] sc body is
    match r with
    | .ok is =>
      let ds := Tree.stripL (Inst.viewL is)
      Json.mkObj [("html", Json.str (canon ds)), ("parser", Json.str (canon (flat (parseL .html ds)))),
        ("order", toJson (entries (orderL ds)))] :: client P body fuel (g + 1) (some is) rest
    | .error e => [errJson e]

/-- `namespaces` on one input (sec-annex-d-render-executable). -/
def runNamespaces (j : Json) : Except String Json := do
  let co ← Rows.Cmd.compileOf j
  let inp ← (fromJson? j : Except String RenderIn)
  let P ← compile co Tiny.renderCall
    (inp.components.map fun c => (c.name, c.props.map (fun p => (p.name, p.default.map mkJs)), c.fragment))
  let d ← match P.comp inp.main with
    | some d => pure d
    | none => throw s!"unknown main component {inp.main}"
  let scopes ← inp.steps.mapM stepScope
  pure (Json.mkObj [("steps", Json.arr (client P d.body (inp.fuel.getD 64) 0 none scopes).toArray)])

/-- The command of the package (sec-annex-d-core-executable). -/
def commands : List SvelteCore.Command :=
  [{ name := "namespaces"
     summary := "namespaces of regular elements (InferFragmentNamespace, ElementNamespace) and elements outside foreign content: the DOM after mount and updates, its layout by the HTML parser and its document order (Annex D.6)"
     run := Pkg02Markup08.Cmd.batch runNamespaces }]

end SvelteRender.Pkg02Markup13.Cmd
