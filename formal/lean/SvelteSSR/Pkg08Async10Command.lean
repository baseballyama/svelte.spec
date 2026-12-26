/-
  Annex D.7 (SvelteSSR), package 08-async-10: the subcommand `pkg-08-async-10` of `svelte-model`
  (async.hydrate.resolved, async.hydrate.pending). It runs `srvL`, `hydrate` and `World.step` of `Pkg08Async10.lean`.

  Input: { "nodes": [node, ...], "server": {name: value, ...}, "client": {name: value, ...} (default: "server"),
           "settle": [name, ...], "before": [node, ...], "after": [node, ...] }

    value = null | bool | integer | text | { "obj": text } | { "undefined": true }
    expr  = { "a": name } | { "v": value }
    part  = text | expr
    node  = { "text": [part, ...] } | { "el": tag, "attrs": [[name, [part, ...]], ...], "kids": [node, ...] }
          | { "block": expr, "cases": [[value, [node, ...]], ...], "else": [node, ...] }
          | { "pending": [node, ...], "content": [node, ...] }

  The browser's nodes for the output with the values "server" are put between the nodes "before" and "after". The page is hydrated, and
  after a first microtask the async expressions settle one after another with the values "client", each followed by a microtask.

  Output: { "server": html, "states": [state, ...] }: when `hydrate` returns, after the first microtask, and after each settlement.

    state = { "html": html, "old": [n | null, ...], "ok": bool, "pending": [name, ...], "quiet": bool }

  The HTML has no comments. "old" gives for each element and each Text node with data, in tree order, its number among those that were there
  before hydration, or null for a new one. "quiet" says that the operations so far only added empty Text nodes.
-/
import Lean.Data.Json
import SvelteCore.Command
import SvelteSSR.Pkg08Async10

namespace SvelteSSR.Pkg08Async10.Cmd

open Lean SvelteSSR.Pkg08Async10
open SvelteRender.Pkg16SpecialElements06 (Val)
open Pkg16SpecialElements07 (DN Op D erL pruneL numF)

/-- A value. -/
def val : Json → Except String Val
  | .null => .ok .null
  | .bool b => .ok (.bool b)
  | .str s => .ok (.str s)
  | .num n => if n.exponent = 0 then .ok (.num n.mantissa) else .error "not an integer"
  | j => match (j.getObjValAs? String "obj").toOption with
    | some s => .ok (.obj s)
    | none => .ok .undef

/-- The list under a key; an absent key is an empty list. -/
def arr (j : Json) (k : String) : Except String (List Json) :=
  match (j.getObjVal? k).toOption with
  | none => pure []
  | some l => Array.toList <$> l.getArr?

/-- The values of async expressions; an absent one is undefined. -/
def out (j : Json) : Except String Out := do
  let l ← (← j.getObj?).toList.mapM fun p => do pure (p.1, ← val p.2)
  pure fun a => (l.lookup a).getD .undef

/-- An expression. -/
def expr (j : Json) : Except String Ex :=
  match (j.getObjValAs? String "a").toOption with
  | some a => pure (.wait a)
  | none => do pure (.known (← val (← j.getObjVal? "v")))

/-- A part of a text. -/
def part : Json → Except String Part
  | .str s => pure (.txt s.toList)
  | j => .tag <$> expr j

/-- A node of a template. -/
partial def node (j : Json) : Except String Node := do
  if (j.getObjVal? "text").isOk then return .text (← (← arr j "text").mapM part)
  if let some e := (j.getObjVal? "block").toOption then
    let e ← expr e
    let cs ← (← arr j "cases").mapM fun c => do
      pure (← val (← c.getArrVal? 0), ← (← (← c.getArrVal? 1).getArr?).toList.mapM node)
    let other ← (← arr j "else").mapM node
    return .block e fun v => (cs.lookup v).getD other
  if (j.getObjVal? "pending").isOk then return .boundary (← (← arr j "pending").mapM node) (← (← arr j "content").mapM node)
  let ats ← (← arr j "attrs").mapM fun a => do
    pure ((← (← a.getArrVal? 0).getStr?).toList, ← (← (← a.getArrVal? 1).getArr?).toList.mapM part)
  pure (.el (← j.getObjValAs? String "el").toList ats (← (← arr j "kids").mapM node))

mutual
/-- The identities of an element or a Text node with data and of those in it, in tree order. -/
def nodesT : DN → List Nat
  | .text i s => if s = [] then [] else [i]
  | .com _ _ => []
  | .el i _ _ cs => i :: nodesL cs
/-- `nodesT` for a list. -/
def nodesL : List DN → List Nat
  | [] => []
  | x :: xs => nodesT x ++ nodesL xs
end

mutual
/-- A node without comments. -/
def bareT : D → List D
  | .comment _ => []
  | .element ns t as ls cs => [.element ns t as ls (bareL cs)]
  | x => [x]
/-- `bareT` for a list. -/
def bareL : List D → List D
  | [] => []
  | x :: xs => bareT x ++ bareL xs
end

/-- The HTML of nodes, without comments. -/
def html (l : List D) : Json := .str (String.ofList (serList (bareL l)))

/-- Whether an operation only adds an empty Text node (`Quiet`). -/
def quiet : Op → Bool
  | .after _ [.text _ []] => true
  | _ => false

/-- The state of a page; `old` are the nodes that were there. -/
def state (old : List Nat) (W : World) : Json :=
  Json.mkObj [("html", html (erL W.doc)),
    ("old", .arr ((nodesL W.doc).map fun i => match old.idxOf? i with | some n => toJson n | none => .null).toArray),
    ("ok", .bool W.ok), ("pending", toJson (allL W.is).eraseDups), ("quiet", .bool (W.log.all quiet))]

/-- The pages after each prefix of a list of steps. -/
def scan (W : World) : List (List Ev) → List World
  | [] => [W]
  | es :: l => W :: scan (W.run es) l

/-- Runs the command. -/
def run (j : Json) : Except String Json := do
  let ns ← (← arr j "nodes").mapM node
  let before ← (← arr j "before").mapM node
  let after ← (← arr j "after").mapM node
  let E ← out (← j.getObjVal? "server")
  let C ← match (j.getObjVal? "client").toOption with
    | some c => out c
    | none => pure E
  let names ← (← arr j "settle").mapM Json.getStr?
  let own (l : List Node) := bareL (pruneL (srvL E l))
  let page := own before ++ outOf E ns ++ own after
  let (D, n) := numF 0 (doms (parseHtml (serList page)))
  let W := hydrate ns D n
  let steps := [Ev.micro] :: names.map fun a => [.settle a (C a), .micro]
  pure (Json.mkObj [("server", html (outOf E ns)), ("states", .arr ((scan W steps).map (state (nodesL D))).toArray)])

/-- `pkg-08-async-10` (sec-async-hydration). -/
def command : SvelteCore.Command :=
  { name := "pkg-08-async-10",
    summary := "hydrate a template with async expressions and boundaries over its server output, and settle its async work: the document and the nodes that are kept (sec-async-hydration)",
    run := run }

end SvelteSSR.Pkg08Async10.Cmd
