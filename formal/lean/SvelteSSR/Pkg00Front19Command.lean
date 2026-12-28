/-
  Annex D.7 (SvelteSSR), work package 00-front-19: the command `whole-template` of `svelte-model`
  (conformance.runtime.client, conformance.profile.hydration).

  Input: { "app": app, "ops": [op, ...] }, in the JSON form that Lean derives from `AppX` and `Op`. The output is that
  of the command `whole-component` for the machine of the component (`AppX.lower`), with "quiet": whether no effect
  writes, so that `client_runs` applies. An error is reported if the machine does not cover the component
  (`App.ok`), or if the HTML parser does not read the server output back (the hypothesis of `hydrate_html`).
-/
import SvelteSSR.Pkg00Front11Command
import SvelteSSR.Pkg00Front19

namespace SvelteSSR.Pkg00Front19.Cmd

open Lean SvelteSSR SvelteSSR.Pkg00Front11 SvelteSSR.Pkg00Front11.Cmd SvelteSSR.Pkg00Front23
open SvelteRender (Ns)

deriving instance FromJson for Hook
deriving instance FromJson for CItem
deriving instance FromJson for Obj
deriving instance FromJson for AttrX

/-- A pair is an attribute with its expression. -/
instance (priority := high) : FromJson AttrX where
  fromJson? j := match j with
    | .arr #[.str n, e] => do pure (.attr n (← fromJson? e))
    | _ => fromJson? j

deriving instance FromJson for Sx

/-- The field `fuel` can be left out. -/
instance : FromJson AppX where
  fromJson? j := do pure ⟨← j.getObjValAs? _ "props", ← j.getObjValAs? _ "script", ← j.getObjValAs? _ "body",
    (j.getObjValAs? Nat "fuel").toOption.getD 0⟩

/-- Run a component. -/
def run (j : Json) : Except String Json := do
  let p ← (← j.getObjVal? "app") |> fromJson? (α := AppX)
  let ops ← (← j.getObjVal? "ops") |> fromJson? (α := List Op)
  let q := p.lower
  unless q.ok do throw "not covered: the machine leaves out what this component does (App.ok)"
  let M := SvelteSSR.Cmd.modelMarkers
  unless wfList .html (bodyNodes M q) do throw "not covered: the HTML parser changes the server output"
  let body := Pkg00Front11.render M q
  let c := runClient q ops
  match runHydrate M q (parseHtml body) ops with
  | none => throw "hydration does not match the server output"
  | some h =>
    pure <| Json.mkObj
      [("server", .str (String.ofList (serList (stripList (parseHtml (L := Unit) body))))),
       ("client", trace c.2), ("hydrate", trace h.2), ("quiet", .bool q.tm.quiet),
       ("ended", .bool (ended ops (mountApp q).1))]

/-- The command. -/
def command : SvelteCore.Command :=
  ⟨"whole-template", "a whole component with key blocks, svelte:element, snippets, const tags, attachments and actions, on one trace", run⟩

end SvelteSSR.Pkg00Front19.Cmd
