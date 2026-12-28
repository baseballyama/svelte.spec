/-
  Annex D.7 (SvelteSSR), work package 00-front-22: the command `whole-machine` of `svelte-model`
  (conformance.runtime.client, conformance.profile.hydration).

  Input and output are those of the command `whole-template`, on the machine with rounds, versions, identities and eager
  blocks. With `"page": true` in the input they are those of the command `whole-page` (package 00-front-23), so that the
  constructs of that package run on this machine too. No component is refused by `App.ok`. "ended" is false if a flush reached
  its bound, and then the traces end there.
-/
import SvelteSSR.Pkg00Front19Command
import SvelteSSR.Pkg00Front22Hydrate
import SvelteSSR.Pkg00Front23Command

namespace SvelteSSR.Pkg00Front22.Cmd

open Lean SvelteSSR SvelteSSR.Pkg00Front11 SvelteSSR.Pkg00Front11.Cmd SvelteSSR.Pkg00Front19 SvelteSSR.Pkg00Front19.Cmd SvelteSSR.Pkg00Front23

/-- Run a component. -/
def run (j : Json) : Except String Json := do
  let isPage := (j.getObjValAs? Bool "page").toOption.getD false
  let p0 ← (← j.getObjVal? "app") |> fromJson? (α := AppX)
  let p := if isPage then page p0 else p0
  let ops ← (← j.getObjVal? "ops") |> fromJson? (α := List Op)
  if isPage && !inOrder p then throw "not covered: the order in which special elements are created could matter"
  let q := p.lower
  let M := SvelteSSR.Cmd.modelMarkers
  unless decide (Pkg00Front22.ReadBack M p) do throw "not covered: the HTML parser changes the server output"
  let body := Pkg00Front22.render M q
  let head := Pkg00Front22.renderHead M q
  let c := Pkg00Front22.runClient q ops
  match Pkg00Front22.hydrateOn M p body head ops with
  | none => throw "hydration does not match the server output"
  | some h =>
    if isPage then
      pure <| Json.mkObj
        [("server", Pkg00Front23.Cmd.html (parseHtml body)), ("serverHead", Pkg00Front23.Cmd.html (parseHtml head)),
         ("client", Pkg00Front23.Cmd.steps (shown (plain c.1.2))), ("hydrate", Pkg00Front23.Cmd.steps (shown (plain h.1.2))),
         ("ended", .bool c.2)]
    else
      pure <| Json.mkObj
        [("server", .str (String.ofList (serList (stripList (parseHtml (L := Unit) body))))),
         ("client", trace c.1.2), ("hydrate", trace h.1.2), ("ended", .bool c.2)]

/-- The command. -/
def command : SvelteCore.Command :=
  ⟨"whole-machine", "a whole component on the machine with rounds, versions of deriveds, identities of arrays and eager blocks", run⟩

end SvelteSSR.Pkg00Front22.Cmd
