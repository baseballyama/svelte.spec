/-
  Annex D.7 (SvelteSSR), work package 00-front-25: the command `whole-dom` of `svelte-model`
  (conformance.runtime.client, conformance.profile.hydration).

  Input: { "app": app, "ops": [op, ...] }, in the JSON form that Lean derives from `AppY` and `OpY`. A step of a trace has the side
  effects ("log"), the children of the target ("html"), the namespaces of its elements ("ns"), the watched properties of each
  element ("props", without the elements that have none), `document.head` without its title ("head"), `document.title` ("title") and
  the number of the element with the focus ("focus"). "server" and "serverHead" are the two strings of `render` without comments.

  "readBack" is false if the HTML parser does not read the output of `render` back (`ReadBackY`, the hypothesis of
  `hydrate_html_y`); then "hydrate" is missing.
-/
import SvelteSSR.Pkg00Front22Command
import SvelteSSR.Pkg00Front25Hydrate

namespace SvelteSSR.Pkg00Front25.Cmd

open Lean SvelteSSR SvelteSSR.Pkg00Front11 SvelteSSR.Pkg00Front11.Cmd SvelteSSR.Pkg00Front19 SvelteSSR.Pkg00Front19.Cmd SvelteSSR.Pkg00Front23

deriving instance FromJson for Fld

/-- `{ "fld": field }` is a field of the event in an expression. -/
partial def expJ (j : Json) : Except String Exp :=
  match j.getObjVal? "fld" with
  | .ok f => do pure (Fld.exp (← fromJson? f))
  | .error _ => do
    let two := fun (k : String) (f : Exp → Exp → Exp) => do
      let o ← j.getObjVal? k
      pure (f (← expJ (← o.getObjVal? "a")) (← expJ (← o.getObjVal? "b")))
    if (j.getObjVal? "add").isOk then two "add" .add
    else if (j.getObjVal? "cat").isOk then two "cat" .cat
    else if (j.getObjVal? "eq").isOk then two "eq" .eq
    else if let .ok o := j.getObjVal? "cond" then
      pure (.cond (← expJ (← o.getObjVal? "c")) (← expJ (← o.getObjVal? "a")) (← expJ (← o.getObjVal? "b")))
    else fromJson? j

/-- An expression of a handler, with fields of the event. -/
instance (priority := high) handlerExp : FromJson Exp := ⟨expJ⟩

deriving instance FromJson for HA
deriving instance FromJson for PropA
deriving instance FromJson for Conv
deriving instance FromJson for Bind
deriving instance FromJson for Part
deriving instance FromJson for Yx
deriving instance FromJson for AppY
deriving instance FromJson for OpY

/-- The properties of an element. -/
def props (ps : List (String × Option String)) : Json :=
  .mkObj (ps.map fun p => (p.1, match p.2 with | some v => .str v | none => .null))

/-- The steps that the user sees. -/
def steps (tr : List Step') : Json :=
  .arr (tr.map fun s => Json.mkObj <|
    [("log", .arr (s.evs.map ev).toArray), ("html", Pkg00Front23.Cmd.html s.body), ("ns", .str (String.ofList (Pkg00Front23.Cmd.nsL (stripList s.body)))),
     ("props", .arr ((s.props.filter (!·.isEmpty)).map props).toArray), ("head", Pkg00Front23.Cmd.html s.head)] ++
    (match s.title with | some t => [("title", .str t)] | none => []) ++
    (match s.focus with | some i => [("focus", .num i)] | none => [])).toArray

/-- Run a component. -/
def run (j : Json) : Except String Json := do
  let p ← (← j.getObjVal? "app") |> fromJson? (α := AppY)
  let ops ← (← j.getObjVal? "ops") |> fromJson? (α := List OpY)
  let q := p.lower.lower
  let M := SvelteSSR.Cmd.modelMarkers
  let body := renderY M q
  let head := renderHeadY M q
  let c := runY q ops
  let out := [("server", Pkg00Front23.Cmd.html (parseHtml body)), ("serverHead", Pkg00Front23.Cmd.html (parseHtml head)),
    ("client", steps c.1.2), ("ended", .bool c.2)]
  if decide (ReadBackY M q) then
    match runHydrateY M q body head ops with
    | none => throw "hydration does not match the server output"
    | some h => pure <| Json.mkObj (out ++ [("readBack", .bool true), ("hydrate", steps h.1.2)])
  else pure <| Json.mkObj (out ++ [("readBack", .bool false)])

/-- The command. -/
def command : SvelteCore.Command :=
  ⟨"whole-dom", "a whole component with element properties, bindings, inputs of the user, event objects, titles and changing attachments, on one trace", run⟩

end SvelteSSR.Pkg00Front25.Cmd
