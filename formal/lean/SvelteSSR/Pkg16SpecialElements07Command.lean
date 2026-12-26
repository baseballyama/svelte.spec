/-
  Annex D.7 (SvelteSSR), package 16-special-elements-07: the subcommand `head-hydrate` of `svelte-model`
  (svelte-head.title.server, svelte-head.hydrate, svelte-head.hydrate.missing, svelte-window.no-output,
  svelte-window.server, svelte-document.server, svelte-body.server). It runs `render`, `hydrate`, `World.update` and
  `World.unmount` of `Pkg16SpecialElements07.lean`.

  Input: { "name": text, "body": [node, ...], "envs": [env, ...], "head": env | null (default: the first of envs),
           "before": [tree, ...], "after": [tree, ...] }

    env  = { "val": {name: value}, "sel": {name: [key, ...]}, "html": {name: [tree, ...]} }
    value = null | bool | integer | text | { "undefined": true }
    tree = text | { "el": tag, "attrs": [[name, text], ...], "kids": [tree, ...] }
    part = { "s": text } | { "e": name }
    node = { "text": [part, ...] } | { "el": tag, "attrs": [[name, part], ...], "kids": [node, ...] } | { "html": name }
         | { "title": [part, ...] } | { "block": name, "bodies": [[key, [node, ...]], ...] } | { "comp": hash, "body": [node, ...] }
         | { "head": [node, ...] } | { "glob": "window" | "document" | "body", "its": [[name, name], ...] }

  The component is rendered with the first environment. Its body is put into an empty target; the head that `render`
  gives for the environment "head" (nothing for null) is put into `document.head` between "before" and "after". Then the component is hydrated with
  the first environment, updated to each of the others, and unmounted.

  Output: { "log": [name, ...], "body": html, "head": html, "title": text | null, "warned": bool, "steps": [state, ...], "end": state, "mounted": html }

    state = { "head": html, "headOld": [n | null, ...], "body": html, "bodyOld": [n | null, ...], "title": [text, bool] | null }

  "mounted" is the body after a mount with the first environment into an empty document. "log" are the expressions that the server evaluated, in order. The HTML has no comments. "headOld" gives for each element in `document.head`, in tree
  order, its number among those that were there before hydration, or null for a new one; "title" says whether the
  `title` element was there.
-/
import Lean.Data.Json
import SvelteCore.Command
import SvelteSSR.Pkg16SpecialElements07

namespace SvelteSSR.Pkg16SpecialElements07.Cmd

open Lean SvelteSSR.Pkg16SpecialElements07
open SvelteRender.Pkg16SpecialElements06 (Val)

/-- A value. -/
def val : Json → Except String Val
  | .null => .ok .null
  | .bool b => .ok (.bool b)
  | .str s => .ok (.str s)
  | .num n => if n.exponent = 0 then .ok (.num n.mantissa) else .error "not an integer"
  | _ => .ok .undef

/-- The list under a key; an absent key is an empty list. -/
def arr (j : Json) (k : String) : Except String (List Json) := do
  match (j.getObjVal? k).toOption with
  | none => pure []
  | some l => pure (← l.getArr?).toList

/-- The entries of the object under a key; an absent key is an empty object. -/
def obj (j : Json) (k : String) : Except String (List (String × Json)) := do
  match (j.getObjVal? k).toOption with
  | none => pure []
  | some l => pure (← l.getObj?).toList

/-- A pair. -/
def pair {α β : Type} (f : Json → Except String α) (g : Json → Except String β) (j : Json) : Except String (α × β) := do
  pure (← f (← j.getArrVal? 0), ← g (← j.getArrVal? 1))

/-- A text. -/
def str (j : Json) : Except String Str := String.toList <$> j.getStr?

/-- A server-rendered node; all identities are 0. -/
partial def tree (j : Json) : Except String DN := do
  if let .str s := j then return .text 0 s.toList
  pure (.el 0 (← str (← j.getObjVal? "el")) (← (← arr j "attrs").mapM (pair str str)) (← (← arr j "kids").mapM tree))

/-- An environment; a name that is not given is `undefined`, no key, or no node. -/
def env (j : Json) : Except String Env := do
  let vs ← (← obj j "val").mapM fun p => do pure (p.1, ← val p.2)
  let ss ← (← obj j "sel").mapM fun p => do pure (p.1, ← (← p.2.getArr?).toList.mapM Json.getNat?)
  let hs ← (← obj j "html").mapM fun p => do pure (p.1, ← (← p.2.getArr?).toList.mapM tree)
  pure ⟨fun n => (vs.lookup n).getD .undef, fun n => (ss.lookup n).getD [], fun n => (hs.lookup n).getD []⟩

/-- A part of a text. -/
def part (j : Json) : Except String Part :=
  match (j.getObjValAs? String "s").toOption with
  | some s => pure (.txt s.toList)
  | none => .tag <$> j.getObjValAs? String "e"

/-- The value of an attribute. -/
def arg (j : Json) : Except String Arg := do
  match ← part j with
  | .txt s => pure (.lit s)
  | .tag e => pure (.ex e)

/-- A node of a template. -/
partial def node (j : Json) : Except String Node := do
  if let some ps := (j.getObjVal? "text").toOption then return .text (← (← ps.getArr?).toList.mapM part)
  if let some ps := (j.getObjVal? "title").toOption then return .title (← (← ps.getArr?).toList.mapM part)
  if let some e := (j.getObjValAs? String "html").toOption then return .html e
  if let some e := (j.getObjValAs? String "block").toOption then
    let bs ← (← arr j "bodies").mapM (pair Json.getNat? fun l => do (← l.getArr?).toList.mapM node)
    return .block e fun k => (bs.lookup k).getD []
  if let some h := (j.getObjValAs? String "comp").toOption then return .comp h.toList (← (← arr j "body").mapM node)
  if let some l := (j.getObjVal? "head").toOption then return .head (← (← l.getArr?).toList.mapM node)
  if let some g := (j.getObjValAs? String "glob").toOption then
    let g ← match g with
      | "window" => pure Glob.window
      | "document" => pure Glob.document
      | "body" => pure Glob.body
      | _ => throw "unknown element"
    return .glob g (← (← arr j "its").mapM (pair str Json.getStr?))
  pure (.el (← str (← j.getObjVal? "el")) (← (← arr j "attrs").mapM (pair str arg)) (← (← arr j "kids").mapM node))

/-- The oracle that answers with the values of an environment and logs each evaluation. -/
def logging (E : Env) : Orc (List String) :=
  ⟨fun e s => (.ok (E.val e), s ++ [e]), fun e s => (.ok (E.sel e), s ++ [e]), fun e s => (.ok (E.html e), s ++ [e])⟩

mutual
/-- A server-rendered node as a node of the document, with the identity 0. -/
partial def dom : D → List DN
  | .text s => [.text 0 s]
  | .comment s => [.com 0 s]
  | .element _ t as _ cs => [.el 0 t as (doms cs)]
  | .raw _ => []
/-- `dom` for a list. -/
partial def doms (l : List D) : List DN := l.flatMap dom
end

/-- The elements of a node list, in tree order. -/
partial def elements : List DN → List Nat
  | [] => []
  | .el i _ _ cs :: r => i :: elements cs ++ elements r
  | _ :: r => elements r

/-- The nodes without comments. -/
partial def plain : List D → List D
  | [] => []
  | .comment _ :: r => plain r
  | .element ns t as ls cs :: r => .element ns t as ls (plain cs) :: plain r
  | x :: r => x :: plain r

/-- The HTML of nodes, without comments. -/
def html (l : List D) : Json := .str (String.ofList (serList (plain l)))

/-- The state of a page; `hs` and `bs` are the elements that were there. -/
def state (hs bs : List Nat) (t : Option Nat) (W : World) : Json :=
  let old (l : List Nat) (F : List DN) := Json.arr ((elements F).map fun i => match l.idxOf? i with | some n => toJson n | none => .null).toArray
  Json.mkObj [("head", html (erL W.doc.head)), ("headOld", old hs W.doc.head), ("body", html (erL W.doc.target)), ("bodyOld", old bs W.doc.target),
    ("title", match W.doc.title with | some (i, s) => .arr #[.str (String.ofList s), .bool (t = some i)] | none => .null)]

/-- Runs the command. -/
def run (j : Json) : Except String Json := do
  let h := (← j.getObjValAs? String "name").toList
  let body ← (← arr j "body").mapM node
  let envs ← (← arr j "envs").mapM env
  let E ← match envs with | E :: _ => pure E | [] => throw "no environment"
  let before ← (← arr j "before").mapM tree
  let after ← (← arr j "after").mapM tree
  let (.ok r, s) := render (logging E) h body [] | throw "the render throws"
  let (heads, title) ← match (j.getObjVal? "head").toOption with
    | none => pure (r.out.heads, r.title)
    | some .null => pure ([], none)
    | some e => match render (← env e).orc h body () with
      | (.ok q, _) => pure (q.out.heads, q.title)
      | _ => throw "the render throws"
  let (hd, n) := numF 0 (before ++ doms (heads.flatMap headBlock) ++ after)
  let (tg, n) := numF n (doms r.out.here)
  let P : Doc := ⟨hd, tg, title.map fun t => (n, t)⟩
  let st := state (elements hd) (elements tg) (title.map fun _ => n)
  let W := hydrate E h body P (n + 1)
  let Ws := (envs.drop 1).foldl (fun a E => a ++ [((a.getLast?.getD W).update E)]) [W]
  pure (Json.mkObj [("log", toJson s.o), ("body", html r.out.here), ("head", html (r.out.heads.flatMap headBlock)),
    ("title", match r.title with | some t => .str (String.ofList t) | none => .null), ("warned", .bool W.warned),
    ("steps", .arr (Ws.map st).toArray), ("end", st (Ws.getLast?.getD W).unmount),
    ("mounted", html (erL (mount E h body ⟨[], [], none⟩ 0).doc.target))])

/-- `head-hydrate` (sec-svelte-head-hydration). -/
def headHydrate : SvelteCore.Command :=
  { name := "head-hydrate",
    summary := "render a component with svelte:head, title, svelte:window, svelte:document and svelte:body, hydrate it over the output, update and unmount it: the document and the nodes that are kept (sec-svelte-head-hydration)",
    run := run }

end SvelteSSR.Pkg16SpecialElements07.Cmd
