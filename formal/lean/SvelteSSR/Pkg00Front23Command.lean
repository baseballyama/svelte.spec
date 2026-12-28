/-
  Annex D.7 (SvelteSSR), work package 00-front-23: the command `whole-page` of `svelte-model`
  (conformance.runtime.client, conformance.profile.hydration).

  Input: { "app": app, "ops": [op, ...] } as for `whole-template`; the namespaces and the places of the special elements are those
  of the source text, and the command applies `page`. A step of a trace has the side effects ("log"), the children of the target
  ("html") and the contents of the `<svelte:head>` elements ("head") as HTML without comments: `shown`. "server" and "serverHead"
  are the two strings of `render` without comments.

  An error is reported if the machine does not cover the component (`App.ok`), if the order in which special elements are created
  could matter (`inOrder`), if the HTML parser does not read the output of `render` back (`ReadBack`), or if a recursive snippet
  needs more fuel in a batch (`Enough`, the hypothesis of `client_fuel`).
-/
import SvelteSSR.Pkg00Front19Command
import SvelteSSR.Pkg00Front23Fuel

namespace SvelteSSR.Pkg00Front23.Cmd

open Lean SvelteSSR SvelteSSR.Pkg00Front11 SvelteSSR.Pkg00Front11.Cmd SvelteSSR.Pkg00Front19 SvelteSSR.Pkg00Front19.Cmd

/-- Nodes as HTML without comments. -/
def html (ns : List (DNode Unit)) : Json := .str (String.ofList (serList (stripList ns)))

mutual
/-- The first letters of the namespaces of the elements in a node, in document order. -/
def nsN : DNode Unit → List Char
  | .element ns _ _ _ cs => (match ns with | .html => 'h' | .svg => 's' | .mathml => 'm') :: nsL cs
  | _ => []

/-- `nsN` of each node. -/
def nsL : List (DNode Unit) → List Char
  | [] => []
  | n :: ns => nsN n ++ nsL ns
end

/-- The steps that the user sees. -/
def steps (tr : List Shown) : Json :=
  .arr (tr.map fun s => Json.mkObj [("log", .arr (s.evs.map ev).toArray), ("html", html s.body), ("ns", .str (String.ofList (nsL s.body))), ("head", html s.head.flatten)]).toArray

/-- Run a component. -/
def run (j : Json) : Except String Json := do
  let p := page (← (← j.getObjVal? "app") |> fromJson? (α := AppX))
  let ops ← (← j.getObjVal? "ops") |> fromJson? (α := List Op)
  let q := p.lower
  unless q.ok do throw "not covered: the machine leaves out what this component does (App.ok)"
  unless inOrder p do throw "not covered: the order in which special elements are created could matter"
  let M := SvelteSSR.Cmd.modelMarkers
  unless decide (ReadBack M p) do throw "not covered: the HTML parser changes the server output"
  let start := (mountApp q).1
  unless decide (Enough p ops) do throw "not covered: a snippet renders itself more often than the fuel"
  let c := runClient q ops
  match hydrateOn M p (Pkg00Front11.render M q) (renderHead M q) ops with
  | none => throw "hydration does not match the server output"
  | some h =>
    pure <| Json.mkObj
      [("server", html (parseHtml (Pkg00Front11.render M q))), ("serverHead", html (parseHtml (renderHead M q))),
       ("client", steps (shown (plain c.2))), ("hydrate", steps (shown (plain h.2))),
       ("quiet", .bool q.tm.quiet), ("ended", .bool (ended ops start))]

/-- The command. -/
def command : SvelteCore.Command :=
  ⟨"whole-page", "a whole component with html tags, class, style and spread attributes, namespaces, special elements, any events and recursive snippets, on one trace", run⟩

end SvelteSSR.Pkg00Front23.Cmd
