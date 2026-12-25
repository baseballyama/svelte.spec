/-
  Annex D.7 (SvelteSSR), package 18-ssr-hydration-01: the subcommand `render-api` of `svelte-model`.
  It calls `render` of `Pkg18SsrHydration01.lean` with the host `tinyHost` and reads and awaits its
  result (`steps`).

  Input: { "async": bool, "runs": number,
           "app": { "props": [[key, js | null, name], ...], "rest": name | null,
                    "script": [stm, ...], "body": [node, ...],
                    "components": [{ "name": name, "props": [[name, js | null], ...], "body": [node, ...] }, ...] },
           "options": { "props": null | [[name, js], ...], "idPrefix": null | js,
                        "csp": null | { "nonce": js, "hash": js } },
           "ops": ["head" | "body" | "html" | "await" | "then", ...] }

    stm  = { "const": name, "value": js } | { "hydratable": name, "key": text, "value": js }
    node = { "text": [part, ...] } | { "el": tag, "attrs": [[name, js], ...], "kids": [node, ...] }
         | { "if": js, "then": [node, ...], "else": [node, ...] }
         | { "each": js, "as": js, "body": [node, ...] } | { "raw": js }
         | { "comp": name, "props": [[name, js], ...] }
    part = text | { "js": js }

  `js` is an expression of the tiny language or, where the runtime evaluates it when it renders, `await`
  followed by one; `svelte:head` is an element. `runs` is the number of instances created before.

  Output: { "threw": error } when the call of `render` throws, and otherwise
  { "outs": [out, ...], "runs": number }, where `out` is { "error": error }, { "value": text } for a
  property, or for an await { "head": text, "body": text, "html": { "error": error } | { "value": text },
  "hashes": [text, ...], "first": null | { "attrs": [[name, value], ...], "text": text } }: `first` is
  the first node of the parsed head when it is a `script` element, and `head` what follows it.
  "then" calls the method with two functions; its output is that of an await with the member
  "via": "fulfilled" | "rejected" | "threw", what the call did.
  error = { "code": code } | { "user": text }.
-/
import Lean.Data.Json
import SvelteCore.Command
import SvelteSSR.Pkg18SsrHydration01Tiny

namespace SvelteSSR.Pkg18SsrHydration01.Cmd

open Lean SvelteCore SvelteRender SvelteRender.Tiny SvelteSSR

/-- The member `k`, when it is there and not null. -/
def member (j : Json) (k : String) : Option Json := (j.getObjVal? k).toOption.filter (!·.isNull)

/-- The member `k` as a value of a type, when it is there and not null. -/
def opt {α : Type} [FromJson α] (j : Json) (k : String) : Option α :=
  (member j k).bind fun v => (fromJson? v : Except String α).toOption

/-- An expression. -/
def js (t : String) : Js := SvelteRender.Cmd.mkJs t

/-- Declared props with their fallback expressions. -/
def propsIn (j : Json) : Except String (List (String × Option Js)) := do
  let ps : List (String × Option String) ← j.getObjValAs? _ "props"
  pure (ps.map fun p => (p.1, p.2.map js))

/-- The declared props of the root. -/
def declsIn (j : Json) : Except String (List PropDecl) := do
  (← j.getObjValAs? (List (Array Json)) "props").mapM fun
    | #[key, dflt, name] => do
      pure ⟨← fromJson? key, ← fromJson? name, (← fromJson? (α := Option String) dflt).map js⟩
    | _ => .error "unknown prop"

/-- A part of a text run. -/
def part (j : Json) : Except String TPart :=
  match j with
  | .str s => pure (.text s)
  | _ => do pure (.expr (js (← j.getObjValAs? String "js")))

/-- A node of a template. -/
partial def node (j : Json) : Except String RNode := do
  let nodes (k : String) : Except String (List RNode) := ((opt (α := List Json) j k).getD []).mapM node
  let attrs (k : String) : List (String × AVal) :=
    ((opt (α := List (String × String)) j k).getD []).map fun a => (a.1, .expr (js a.2))
  match opt (α := List Json) j "text", opt (α := String) j "el", opt (α := String) j "if",
    opt (α := String) j "each", opt (α := String) j "raw", opt (α := String) j "comp" with
  | some ps, _, _, _, _, _ => pure (.text (← ps.mapM part))
  | _, some tag, _, _, _, _ => do
    pure (.element .html tag ((attrs "attrs").map fun a => .attr a.1 a.2) (← nodes "kids"))
  | _, _, some e, _, _, _ => do pure (.ifb (js e) (← nodes "then") (← nodes "else"))
  | _, _, _, some e, _, _ => do
    pure (.each (js e) ((opt (α := String) j "as").map js) none none (← nodes "body") [])
  | _, _, _, _, some e, _ => pure (.html (js e))
  | _, _, _, _, _, some n => pure (.comp n (attrs "props") [])
  | _, _, _, _, _, _ => .error "unknown node"

/-- A statement of a script. -/
def stm (j : Json) : Except String Stm := do
  let e := js (← j.getObjValAs? String "value")
  match opt (α := String) j "const", opt (α := String) j "hydratable" with
  | some n, _ => pure (.const n e)
  | _, some n => pure (.hydratable n (← j.getObjValAs? String "key") e)
  | _, _ => .error "unknown statement"

/-- The root component. -/
def appIn (j : Json) : Except String App := do
  let nodes (j : Json) : Except String (List RNode) :=
    ((opt (α := List Json) j "body").getD []).mapM node
  let comps ← ((opt (α := List Json) j "components").getD []).mapM fun c => do
    pure ((← c.getObjValAs? String "name"), (⟨← propsIn c, ← nodes c⟩ : CompDef))
  pure { prog := ⟨[], comps⟩, props := ← declsIn j, rest := opt j "rest",
         script := ← ((opt (α := List Json) j "script").getD []).mapM stm, body := ← nodes j }

/-- The value of an expression of the caller. -/
def value (t : String) : Except String TV :=
  match SvelteSSR.Cmd.tinyS.eval [] (js t) with
  | .ok v => pure v
  | .error _ => .error s!"cannot evaluate {t}"

/-- The options. -/
def optsIn (j : Json) : Except String (Opts TV) := do
  let val (j : Json) (k : String) : Except String (Option TV) :=
    match opt (α := String) j k with
    | some t => some <$> value t
    | none => pure none
  let props ← match opt (α := List (String × String)) j "props" with
    | some ps => some <$> ps.mapM fun p => do pure (p.1, ← value p.2)
    | none => pure none
  let csp ← match member j "csp" with
    | some c => do pure (some (⟨← val c "nonce", ← val c "hash"⟩ : Csp TV))
    | none => pure none
  pure { props := props, idPrefix := ← val j "idPrefix", csp := csp }

/-- An operation. -/
def opIn : String → Except String Op
  | "head" => pure (.read .head)
  | "body" => pure (.read .body)
  | "html" => pure (.read .html)
  | "await" => pure .await
  | s => .error s!"unknown operation {s}"

/-- An exception. -/
def errJ : Api.Exc TV → Json
  | .user v => Json.mkObj [("user", .str (Tiny.toStr v))]
  | .svelte c => Json.mkObj [("code", .str c)]

/-- The String of a property, or its exception. -/
def strJ : Except (Api.Exc TV) String → Json
  | .ok s => Json.mkObj [("value", .str s)]
  | .error e => Json.mkObj [("error", errJ e)]

/-- The `script` element at the start of a parsed head, and the nodes after it. -/
def firstJ (head : String) : Json × String :=
  match (parseHtml head.toList : List (DNode Unit)) with
  | .element _ ['s', 'c', 'r', 'i', 'p', 't'] as _ [.text t] :: more =>
    (Json.mkObj [("attrs", toJson (as.map fun a => (String.ofList a.1, String.ofList a.2))),
      ("text", .str (String.ofList t))], String.ofList (serList more))
  | _ => (.null, head)

/-- What an operation gives. -/
def outJ : Out TV → Json
  | .str r => strJ r
  | .obj (.error e) => Json.mkObj [("error", errJ e)]
  | .obj (.ok x) =>
    let (f, rest) := firstJ x.head
    Json.mkObj [("head", .str rest), ("body", .str x.body), ("html", strJ x.html),
      ("hashes", toJson x.hashes), ("first", f)]

/-- An operation and its output: one of `step`, or a call of `then` (`thenCall`). -/
def opJ (H : Host TV TV) (op : String) (s : Session TV) : Except String (Json × Session TV) := do
  if op != "then" then
    let (o, s) := step H (← opIn op) s
    return (outJ o, s)
  let (r, s) := thenCall H (fun x => ("fulfilled", Out.obj (.ok x))) (fun e => ("rejected", .obj (.error e))) s
  let (via, o) := match r with
    | .ok p => p
    | .error e => ("threw", .obj (.error e))
  return ((outJ o).setObjVal! "via" (.str via), s)

/-- The operations one after the other, as `steps`. -/
def opsJ (H : Host TV TV) : List String → Session TV → Except String (List Json × Session TV)
  | [], s => pure ([], s)
  | op :: ops, s => do
    let (o, s) ← opJ H op s
    let (os, s) ← opsJ H ops s
    pure (o :: os, s)

/-- The subcommand's function. -/
def run (j : Json) : Except String Json := do
  let H := tinyHost ((opt j "async").getD false)
  let a ← appIn (← j.getObjVal? "app")
  let o ← optsIn (← j.getObjVal? "options")
  let ops ← j.getObjValAs? (List String) "ops"
  match render H a o ((opt j "runs").getD 0) with
  | .error e => pure (Json.mkObj [("threw", errJ e)])
  | .ok s =>
    let (outs, s) ← opsJ H ops s
    pure (Json.mkObj [("outs", Json.arr outs.toArray), ("runs", toJson s.runs)])

/-- `render-api` (sec-render, sec-render-result, sec-hydratable-csp). -/
def renderApi : SvelteCore.Command :=
  { name := "render-api",
    summary := "render with its options, and reads and awaits of the render result (sec-render, sec-render-result)",
    run := run }

end SvelteSSR.Pkg18SsrHydration01.Cmd
