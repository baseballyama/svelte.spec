/-
  Annex D.7 (SvelteSSR), package "19-custom-elements-08": the subcommand
  `ssr-pkg-19-custom-elements-08` of `svelte-model`, which renders, mounts, hydrates or hosts an instance of
  a component of a program whose components are compiled with or without the custom element option.

  Input: { "comps": {name: comp}, "ce": [name, ...], "injected": bool, "root": name, "props": {name: val},
           "server": {name: val}, "defined": {key: [setter, ...]} }

    comp  = { "props": [name, ...], "rest": name, "css": text, "body": [node, ...] } (all but "body" optional)
    node  = ["text", part, ...] | ["el", tag, [item, ...], [node, ...]] | ["svg", tag, [item, ...], [node, ...]]
          | ["if", e, [node, ...], [node, ...]] | ["ifslot", name, [node, ...], [node, ...]]
          | ["each", e, name, [node, ...]] | ["slot", name, [prop, ...], [node, ...]]
          | ["comp", name, [prop, ...], [group, ...], [snippet, ...]]
    group = [name or null, [[property, variable], ...], [node, ...]]
    snippet = [name, parameter or null, [node, ...]]
    prop  = [name, part]
    part, item, val: as in `ssr-bindings` (`Pkg11Bindings04Command.lean`), without bindings
    e     = an expression of the tiny language (`SvelteRender/Tiny.lean`)

  Output: { "render": { "body", "styles" } for "props",
            "mount", "hydrate", "host", "hostLight": pages }: `mountApp` with "props"; `hydrateApp` with
  "props" over the parsed output of the server for "server" (or "props"); and `mountApp` for a host with and
  without a shadow root. A page is { "html", "trace": [[key, [[name, action, value], ...]], ...], "styles", "adopted" }.
  The markers are left out of the HTML. An exception gives { "throws": text } in place of a result, and
  a construct outside the model { "model": text }.
-/
import SvelteSSR.Pkg19CustomElements08Slots
import SvelteSSR.Pkg19CustomElements08Data
import SvelteSSR.Pkg11Bindings04Command

namespace SvelteSSR.Pkg19CustomElements08.Cmd

open Lean SvelteCore SvelteRender SvelteRender.Tiny SvelteSSR SvelteSSR.Pkg19CustomElements08
open SvelteElements.CE.Full (JKind DOracle DataAct)
open SvelteSSR.Pkg11Bindings04.Cmd (arr js valOf partOf fields)

/-- `typeof`, with null apart. -/
def kindOf : TV → JKind
  | .undef => .undef
  | .null => .null
  | .bool _ | .num _ | .str _ | .intr _ => .prim
  | .arr _ | .obj _ => .object
  | .host _ => .function

/-- The JavaScript of the command: the tiny language; `.host n` is the function `() => n`. -/
def host : XCtx TV :=
  { SvelteSSR.Cmd.tinyS with
    text := fun v => match v with
      | .host n => pure s!"() => {n}"
      | v => SvelteSSR.Cmd.tinyS.text v
    props := fun v => match v with
      | .obj kvs => pure kvs
      | _ => pure []
    isFn := fun v => match v with
      | .host _ => true
      | _ => false
    mkObj := .obj
    hostV := .intr "host"
    data := { kind := kindOf
              toStr := fun v => match v with
                | .host n => s!"() => {n}"
                | v => Tiny.toStr v } }

/-- A name or null. -/
def nameOf : Json → Except String (Option String)
  | .null => pure none
  | j => some <$> j.getStr?

/-- An attribute value. -/
def avalOf (j : Json) : Except String AVal := do
  match ← partOf j with
  | .text s => pure (.text s)
  | .expr e => pure (.expr e)

/-- An item of a start tag. -/
def itemOf (j : Json) : Except String Item := do
  match ← arr j with
  | [.str "spread", .str e] => pure (.spread (js e))
  | [.str "attr", .str n] => pure (.plain (.attr n .bool))
  | [.str "attr", .str "class", p] => do pure (.plain (.classAttr (← avalOf p) true))
  | [.str "attr", .str n, p] => do pure (.plain (.attr n (← avalOf p)))
  | _ => throw s!"unknown item {j.compress}"

/-- The props of a component element or of a slot element. -/
def propsOf (j : Json) : Except String (List (String × AVal)) := do
  (← arr j).mapM fun p => do
    match ← arr p with
    | [.str n, v] => do pure (n, ← avalOf v)
    | _ => throw "a prop is expected"

mutual
/-- A node. -/
partial def nodeOf (j : Json) : Except String Node := do
  match ← arr j with
  | .str "text" :: ps => .text <$> ps.mapM partOf
  | [.str "el", .str t, is, cs] => do pure (.el .html t (← (← arr is).mapM itemOf) (← nodesOf cs))
  | [.str "svg", .str t, is, cs] => do pure (.el .svg t (← (← arr is).mapM itemOf) (← nodesOf cs))
  | [.str "if", .str e, a, b] => do pure (.ifb (js e) (← nodesOf a) (← nodesOf b))
  | [.str "ifslot", .str n, a, b] => do pure (.ifSlot n (← nodesOf a) (← nodesOf b))
  | [.str "each", .str e, .str x, a] => do pure (.each (js e) x (← nodesOf a))
  | [.str "slot", .str n, ps, fb] => do pure (.slot n (← propsOf ps) (← nodesOf fb))
  | [.str "comp", .str n, ps, gs, ss] => do
    let gs ← (← arr gs).mapM fun g => do
      match ← arr g with
      | [s, ls, cs] => do
        let ls ← (← arr ls).mapM fun l => do
          match ← arr l with
          | [.str a, .str b] => pure (a, b)
          | _ => throw "a let directive is expected"
        pure (← nameOf s, ls, ← nodesOf cs)
      | _ => throw "a group is expected"
    let ss ← (← arr ss).mapM fun s => do
      match ← arr s with
      | [.str n, p, cs] => do pure (n, ← nameOf p, ← nodesOf cs)
      | _ => throw "a snippet is expected"
    pure (.comp n (← propsOf ps) gs ss)
  | _ => throw s!"unknown node {j.compress}"

/-- Nodes. -/
partial def nodesOf (j : Json) : Except String (List Node) := do (← arr j).mapM nodeOf
end

/-- A component. -/
def compOf (j : Json) : Except String Comp := do
  let ps ← match j.getObjVal? "props" with
    | .ok ps => (← arr ps).mapM (·.getStr?)
    | .error _ => pure []
  pure { props := ps.map (·, none)
         rest := (j.getObjValAs? String "rest").toOption
         css := (j.getObjValAs? String "css").toOption
         body := ← nodesOf (← j.getObjVal? "body") }

/-- A value in the output: its type and ToString. -/
def valJson : TV → Json
  | .undef => .str "undefined"
  | .null => .str "null"
  | .bool b => .str s!"boolean {b}"
  | .num n => .str s!"number {n}"
  | .str s => .str s!"string {s}"
  | .host n => .str s!"function () => {n}"
  | v => .str s!"object {Tiny.toStr v}"

/-- What a call does. -/
def actJson (n : String) : DataAct TV → Json
  | .prop v => .arr #[.str n, .str "prop", valJson v]
  | .removeAttr => .arr #[.str n, .str "remove"]
  | .setAttr s => .arr #[.str n, .str "set", .str s]
  | .nothing => .arr #[.str n, .str "nothing"]

/-- Names or texts. -/
def strs (l : List String) : Json := .arr (l.map Json.str).toArray

/-- A page. -/
def pageJson (p : Page TV) : Json :=
  Json.mkObj [("html", .str (String.ofList (serList (stripList p.nodes)))),
    ("trace", .arr (p.trace.map fun q =>
      Json.arr #[.str q.key, .arr (q.acts.map fun a => actJson a.1 a.2).toArray]).toArray),
    ("styles", strs p.styles), ("adopted", .bool p.adopted)]

/-- A result, or what it throws. -/
def resJson {α : Type} (f : α → Json) : R TV α → Except String Json
  | .ok a => pure (f a)
  | .error (.js v) => pure (Json.mkObj [("throws", .str (Tiny.toStr v))])
  | .error (.model m) => pure (Json.mkObj [("model", .str m)])

/-- The subcommand's function. -/
def run (j : Json) : Except String Json := do
  let A : App ← (fields j "comps").mapM fun (k, c) => do pure (k, ← compOf c)
  let ce ← match j.getObjVal? "ce" with
    | .ok l => (← arr l).mapM (·.getStr?)
    | .error _ => pure []
  let injected := (j.getObjValAs? Bool "injected").toOption.getD false
  let root ← j.getObjValAs? String "root"
  let vals ← (fields j "props").mapM fun (k, v) => do pure (k, ← valOf v)
  let server ← match j.getObjVal? "server" with
    | .ok _ => (fields j "server").mapM fun (k, v) => do pure (k, ← valOf v)
    | .error _ => pure vals
  let defs ← (fields j "defined").mapM fun (k, l) => do pure (k, ← (← arr l).mapM (·.getStr?))
  let G : Reg := ⟨fun k => (defs.lookup k).isSome, fun k => (defs.lookup k).getD []⟩
  let M := SvelteSSR.Cmd.modelMarkers
  let o : Opts := ce.contains
  let ren := renderApp host M A injected o 16 root
  let target := match ren server with
    | .ok r => parseHtml r.body
    | .error _ => []
  let mount := fun h => mountApp host G M A injected o 16 [] root vals h
  pure (Json.mkObj [
    ("render", ← resJson (fun r : Rendered => Json.mkObj
      [("body", .str (String.ofList (serList (stripList (parseHtml (L := Unit) r.body))))),
        ("raw", .str (String.ofList r.body)), ("styles", strs r.styles)]) (ren vals)),
    ("mount", ← resJson pageJson (mount none)),
    ("hydrate", ← resJson pageJson (hydrateApp host G M A injected o 16 [] root vals target)),
    ("host", ← resJson pageJson (mount (some ⟨true⟩))),
    ("hostLight", ← resJson pageJson (mount (some ⟨false⟩)))])

/-- The subcommand `ssr-pkg-19-custom-elements-08` (sec-annex-d-core-executable). -/
def instances : SvelteCore.Command where
  name := "ssr-pkg-19-custom-elements-08"
  summary := "ordinary and hosted instances of components with slots, compiled with and without the custom element option; attributes of custom elements"
  run := run

end SvelteSSR.Pkg19CustomElements08.Cmd
