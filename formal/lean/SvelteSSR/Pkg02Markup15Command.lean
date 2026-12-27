/-
  Annex D.7 (SvelteSSR), work package 02-markup-15: the subcommands `markup-server-hydrate`, `ignore-flags` and
  `placement-ssr-dev` of
  `svelte-model`.

  `markup-server-hydrate` renders a template with the values of the server (`sL`), and hydrates what the parser makes of
  it with the values of the client (`hydrate`). Input:

    { "nodes": [node, ...], "server": {name: val}, "client": {name: val} (no hydration if missing),
      "dev": bool, "runes": bool, "urls": {String: href or null} }

    node = ["text", part, ...] | ["comment", data] | ["html", pos, e] | ["if", e, [node, ...], [node, ...]]
         | ["el", pos, "html" | "svg" | "mathml", tag, [item, ...], [node, ...]]
    item = ["dir", text] | ["attr", name] | ["attr", name, part] | ["attr", name, [part, ...]] (several chunks) | ["spread", e]
    part, val: as in `ssr-bindings` (`Pkg11Bindings04Command.lean`); e: an expression of the tiny language

  "urls" gives the href of each String that is compared as a URL. Output:

    { "html": the server output without markers, "elements": [element, ...], "warnings": [[code, pos], ...] }
    element = { "id": its place among the elements of the server output, "name", "attrs": [[name, value], ...],
                "value", "checked", "text" (the child text of a textarea) }

  With "elements" goes "directives": [[element, text], ...], the directives that hydration applies.

  or { "throws": text }, { "model": text }, { "mismatch": true } in place of the result, or of "elements" and
  "warnings" when only hydration fails.

  `ignore-flags` computes `flag` (`Pkg02Markup15Ignore.lean`). Input: { "runes": bool, "code": a runtime warning code,
  "sites": [[data, ...], ...] }, the data of the comments that apply to each node or to a node around it. Output: [bool, ...].

  `placement-ssr-dev` runs `Dev.render`. Input: that of `ssr` (`Exe.lean`), with "dev": bool. Output:
  { "steps": [{ "head": text, "log": [text, ...] } | { "error": null }, ...] }.
-/
import SvelteSSR.Pkg02Markup15Ignore
import SvelteSSR.Pkg02Markup15Dev
import SvelteSSR.Pkg19CustomElements08Command
import SvelteSSR.Pkg16SpecialElements10Command

namespace SvelteSSR.Pkg02Markup15.Cmd

open Lean SvelteCore SvelteRender SvelteRender.Tiny SvelteSSR
open SvelteSSR.Pkg11Bindings04.Cmd (arr js valOf partOf fields)

/-- Whether an input type has the value sanitization that strips newlines. -/
def lineTypes : List String := ["text", "search", "tel", "password"]

/-- The context of the subcommand: `Pkg19CustomElements08.Cmd.host`, with the URLs of the input. -/
def ctx (urls : List (String × Option String)) : MCtx TV :=
  { Pkg19CustomElements08.Cmd.host with
    resolve := fun s => (urls.lookup s).join
    san := fun t s => if lineTypes.contains t then String.ofList (s.toList.filter fun c => !(c == '\n' || c == '\r')) else s }

/-- An attribute value: a part, or several. -/
def aval (j : Json) : Except String AVal :=
  match j with
  | .arr ps => .concat <$> ps.toList.mapM partOf
  | j => Pkg19CustomElements08.Cmd.avalOf j

/-- An item of a start tag. -/
def item (j : Json) : Except String It := do
  match ← arr j with
  | [.str "spread", .str e] => pure (.spread (js e))
  | [.str "dir", .str d] => pure (.dir d)
  | [.str "attr", .str n] => pure (.attr n .bool)
  | [.str "attr", .str n, p] => do pure (.attr n (← aval p))
  | _ => throw s!"unknown item {j.compress}"

/-- A namespace. -/
def nsOf : String → Except String Ns
  | "html" => pure .html
  | "svg" => pure .svg
  | "mathml" => pure .mathml
  | s => throw s!"unknown namespace {s}"

mutual
/-- A node. -/
partial def node (j : Json) : Except String Nd := do
  match ← arr j with
  | .str "text" :: ps => .text <$> ps.mapM partOf
  | [.str "comment", .str d] => pure (.comment d)
  | [.str "html", p, .str e] => do pure (.html (← p.getNat?) (js e))
  | [.str "if", .str e, a, b] => do pure (.ifb (js e) (← nodes a) (← nodes b))
  | [.str "el", p, .str ns, .str t, is, cs] => do
    pure (.el (← p.getNat?) (← nsOf ns) t (← (← arr is).mapM item) (← nodes cs))
  | _ => throw s!"unknown node {j.compress}"
/-- Nodes. -/
partial def nodes (j : Json) : Except String (List Nd) := do (← arr j).mapM node
end

mutual
/-- A node without the comments in it. -/
def bare1 : DNode Unit → List (DNode Unit)
  | .comment _ => []
  | .element ns n as ls cs => [.element ns n as ls (bare cs)]
  | x => [x]
/-- Nodes without comments. -/
def bare : List (DNode Unit) → List (DNode Unit)
  | [] => []
  | x :: xs => bare1 x ++ bare xs
end

mutual
/-- The elements of a DOM node, in document order. -/
def els1 : DT → List (Nat × Str × Form)
  | .el i _ n st ks => (i, n, st) :: els ks
  | _ => []
/-- The elements of DOM nodes, in document order. -/
def els : List DT → List (Nat × Str × Form)
  | [] => []
  | x :: xs => els1 x ++ els xs
end

/-- An element of the output; `old` are the identities of the elements of the server output. -/
def elJson (S : MCtx TV) (old : List Nat) (x : Nat × Str × Form) : Json :=
  let st := x.2.2
  Json.mkObj ([("id", toJson (old.idxOf x.1)), ("name", .str (String.ofList x.2.1)),
    ("attrs", .arr (st.attrs.map fun a => Json.arr #[.str a.1, .str a.2]).toArray)] ++
    (if st.type = "" then [] else [("value", .str (st.val S.host)), ("checked", .bool st.checkedness)]) ++
    (if st.type = "textarea" then [("text", .str (Pkg11Bindings05.textContents st.content.nodes))] else []))

/-- An error. -/
def errJson : Err TV → List (String × Json)
  | .js v => [("throws", .str (Tiny.toStr v))]
  | .model m => [("model", .str m)]

/-- `markup-server-hydrate` on one input. -/
def runMarkup (j : Json) : Except String Json := do
  let ns ← nodes (← j.getObjVal? "nodes")
  unless apartL false ns do throw "adjacent texts"
  let vals ← (fields j "server").mapM fun (k, v) => do pure (k, ← valOf v)
  let client ← (fields j "client").mapM fun (k, v) => do pure (k, ← valOf v)
  let sc : Scope TV := vals.map fun p => (p.1, .val p.2)
  let csc : Scope TV := client.map fun p => (p.1, .val p.2)
  let S := ctx ((fields j "urls").map fun (k, v) => (k, v.getStr?.toOption))
  let flagOf := fun k => (j.getObjValAs? Bool k).toOption.getD false
  let M := SvelteSSR.Cmd.modelMarkers
  match sL S M sc ns with
  | .error e => pure (Json.mkObj (errJson e))
  | .ok ds =>
    let D := (loadL 0 ds).1
    let old := (els D).map (·.1)
    let html := ("html", Json.str (String.ofList (out (bare ds))))
    if (j.getObjVal? "client").toOption.isNone then return Json.mkObj [html]
    match hydrate S M (flagOf "runes") csc ns D with
    | .error (.err e) => pure (Json.mkObj (html :: errJson e))
    | .error .mismatch => pure (Json.mkObj [html, ("mismatch", .bool true)])
    | .ok (D', recs) => pure (Json.mkObj [html, ("elements", .arr ((els D').map (elJson S old)).toArray),
        ("warnings", .arr ((warnings S (flagOf "dev") recs).map fun w => Json.arr #[.str w.code, toJson w.pos]).toArray),
        ("directives", .arr (recs.flatMap fun
          | .el _ _ i _ _ ds => ds.map fun d => Json.arr #[toJson (old.idxOf i), .str d]
          | .html .. => []).toArray)])

/-- The wording of the messages in the subcommand. -/
def wording (r : Pkg16SpecialElements10.Rep) : String :=
  s!"`<{r.child}>` cannot be a {if r.direct then "child" else "descendant"} of `<{r.other}>`"

/-- `placement-ssr-dev` on one input. -/
def runPlacement (j : Json) : Except String Json := do
  let lw ← SvelteSSR.Cmd.lowerInput j
  let dev := (j.getObjValAs? Bool "dev").toOption.getD false
  let out := lw.scopes.map fun sc =>
    match Dev.render lw.prog (Pkg16SpecialElements10.Cmd.tinyD false) SvelteSSR.Cmd.modelMarkers dev wording lw.fuel sc lw.body with
    | .error _ => Json.mkObj [("error", .null)]
    | .ok (_, h, log) => Json.mkObj [("head", .str (String.ofList h)), ("log", toJson log)]
  pure (Json.mkObj [("steps", .arr out.toArray)])

/-- `ignore-flags` on one input. -/
def runFlags (j : Json) : Except String Json := do
  let runes ← j.getObjValAs? Bool "runes"
  let code ← j.getObjValAs? String "code"
  let sites ← j.getObjValAs? (List (List String)) "sites"
  unless runtimeCodes.contains code do throw s!"not a runtime warning code: {code}"
  pure (toJson (sites.map fun cs => flag runes cs code))

/-- The subcommand `ignore-flags` (sec-annex-d-core-executable). -/
def flags : SvelteCore.Command where
  name := "ignore-flags"
  summary := "whether the comments that apply to a node or to a node around it ignore a runtime warning code (markup.ignore.runtime)"
  run := SvelteSSR.Cmd.batch runFlags

/-- The subcommand `markup-server-hydrate` (sec-annex-d-core-executable). -/
def markup : SvelteCore.Command where
  name := "markup-server-hydrate"
  summary := "server output of elements, attributes (spread, defaults) and text runs, its hydration with form state, and the runtime warnings with svelte-ignore"
  run := SvelteSSR.Cmd.batch runMarkup

/-- The subcommand `placement-ssr-dev` (sec-annex-d-core-executable). -/
def placement : SvelteCore.Command where
  name := "placement-ssr-dev"
  summary := "server rendering in development mode: the scripts in the head output that report invalid placements (html.placement.ssr-dev)"
  run := SvelteSSR.Cmd.batch runPlacement

end SvelteSSR.Pkg02Markup15.Cmd
