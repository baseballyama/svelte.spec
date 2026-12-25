/-
  Annex D.7 (SvelteSSR), package 18-ssr-hydration-02: the subcommand `ssr-run` of `svelte-model`. It
  runs a sequence of calls of `render` with `readKey` or `awaitResult` of `Pkg18SsrHydration02.lean`
  in one world (api.render.independent, api.render.context-copy, sec-rendercomponent).

  Input: { "mods": [val, ...], "asyncMode": bool, "transform": null | "value" | "throw",
           "context": null | [[key, val], ...], "comps": [comp, ...],
           "runs": [{ "comp": n, "props": {name: val}, "op": "head" | "body" | "html" | "await",
                      "listen": bool }, ...] }

    val  = null (undefined) | bool | text | [text, ...] | {"obj": [[name, text], ...]} | {"promise": true}
    e    = ["lit", val] | ["var", i] | ["mod", i] | ["log", text, e] | ["set", i, e] | ["setMod", i, e]
         | ["push", i, e] | ["cat", e, e] | ["fail", e] | ["seq", e, e] | ["ctx", key] | ["has", key]
         | ["keys"] | ["aborted"]
    comp = { "params": [[name, e | null, bindable], ...], "script": [stmt, ...], "body": [node, ...],
             "css": null | [id, text] }
    stmt = ["let", e] | ["do", e] | ["setContext", key, e] | ["onDestroy", e] | ["hydratable", key, e]
    node = ["text", e] | ["lit", text] | ["html", e] | ["el", tag, [attr, ...], [node, ...]]
         | ["dyn", e, [attr, ...], [node, ...]] | ["if", [[e, [node, ...]], ...], [node, ...]]
         | ["each", e, [node, ...], [node, ...]] | ["key", e, [node, ...]]
         | ["await", e, [node, ...], [node, ...]] | ["render", [e, ...], [node, ...]]
         | ["comp", [arg, ...], comp] | ["boundary", [node, ...]] | ["boundaryF", [node, ...], [node, ...]]
         | ["head", [node, ...]] | ["title", e] | ["const", e]
    attr = ["attr", name, e] | ["spread", e] | ["class", name, e] | ["style", name, e]
    arg  = ["prop", name, e] | ["spread", e] | ["bind", name, i]

  Output: { "runs": [{ "error": val | {"code": code} } or { "value": text } or { "head": text,
    "body": text }, with "log": [text, ...] (what user code logs, the abort of the signal of a render
    that did not fail when "listen" is true) and "tags" (the elements at the top of the head, read by
    the parser of `Parse.lean`), ...], "context": [[key, val], ...], "mods": [val, ...] }. The
  `script` element of hydratable values is in "tags" but not in the text of the head.
-/
import Lean.Data.Json
import SvelteCore.Command
import SvelteSSR.Pkg18SsrHydration02

namespace SvelteSSR.Pkg18SsrHydration02.Cmd

open Lean SvelteSSR.Pkg18SsrHydration02

/-- The elements of an array. -/
def arr (j : Json) : Except String (List Json) := do pure (← j.getArr?).toList

/-- A value. -/
def valOf (j : Json) : Except String Val :=
  match j with
  | .null => pure .undef
  | .bool b => pure (.bool b)
  | .str s => pure (.str s)
  | .arr xs => do pure (.list (← xs.toList.mapM (·.getStr?)))
  | _ => match j.getObjValAs? (List (String × String)) "obj" with
    | .ok fs => pure (.obj fs)
    | .error _ => pure .thenable

/-- An expression. -/
partial def exprOf (j : Json) : Except String Expr := do
  match ← arr j with
  | [.str "lit", v] => .lit <$> valOf v
  | [.str "var", i] => .var <$> i.getNat?
  | [.str "mod", i] => .mod <$> i.getNat?
  | [.str "log", .str l, e] => .log l <$> exprOf e
  | [.str "set", i, e] => do pure (.set (← i.getNat?) (← exprOf e))
  | [.str "setMod", i, e] => do pure (.setMod (← i.getNat?) (← exprOf e))
  | [.str "push", i, e] => do pure (.push (← i.getNat?) (← exprOf e))
  | [.str "cat", a, b] => do pure (.cat (← exprOf a) (← exprOf b))
  | [.str "fail", e] => .fail <$> exprOf e
  | [.str "seq", a, b] => do pure (.seq (← exprOf a) (← exprOf b))
  | [.str "ctx", .str k] => pure (.ctx k)
  | [.str "has", .str k] => pure (.hasCtx k)
  | [.str "keys"] => pure .ctxKeys
  | [.str "aborted"] => pure .aborted
  | _ => throw s!"unknown expression {j.compress}"

/-- An attribute of an element. -/
def attrOf (j : Json) : Except String Attr := do
  match ← arr j with
  | [.str "attr", .str n, e] => .attr n <$> exprOf e
  | [.str "spread", e] => .spread <$> exprOf e
  | [.str "class", .str n, e] => .cls n <$> exprOf e
  | [.str "style", .str n, e] => .sty n <$> exprOf e
  | _ => throw s!"unknown attribute {j.compress}"

/-- An attribute of a component element. -/
def argOf (j : Json) : Except String Arg := do
  match ← arr j with
  | [.str "prop", .str n, e] => .prop n <$> exprOf e
  | [.str "spread", e] => .spread <$> exprOf e
  | [.str "bind", .str n, i] => .bind n <$> i.getNat?
  | _ => throw s!"unknown attribute {j.compress}"

/-- A statement. -/
def stmtOf (j : Json) : Except String Stmt := do
  match ← arr j with
  | [.str "let", e] => .letv <$> exprOf e
  | [.str "do", e] => .expr <$> exprOf e
  | [.str "setContext", .str k, e] => .setCtx k <$> exprOf e
  | [.str "onDestroy", e] => .onDestroy <$> exprOf e
  | [.str "hydratable", .str k, e] => .hydr k <$> exprOf e
  | _ => throw s!"unknown statement {j.compress}"

/-- A declared prop. -/
def paramOf (j : Json) : Except String Param := do
  match ← arr j with
  | [.str n, .null, .bool b] => pure ⟨n, none, b⟩
  | [.str n, e, .bool b] => do pure ⟨n, some (← exprOf e), b⟩
  | _ => throw s!"unknown prop {j.compress}"

mutual
/-- A node. -/
partial def nodeOf (j : Json) : Except String Node := do
  match ← arr j with
  | [.str "text", e] => .text <$> exprOf e
  | [.str "lit", .str s] => pure (.lit s)
  | [.str "html", e] => .html <$> exprOf e
  | [.str "el", .str t, as, f] => do pure (.el t (← (← arr as).mapM attrOf) (← fragOf f))
  | [.str "dyn", e, as, f] => do pure (.dyn (← exprOf e) (← (← arr as).mapM attrOf) (← fragOf f))
  | [.str "if", bs, f] => do pure (.ifc (← brsOf (← arr bs) f))
  | [.str "each", e, b, f] => do pure (.each (← exprOf e) (← fragOf b) (← fragOf f))
  | [.str "key", e, b] => do pure (.key (← exprOf e) (← fragOf b))
  | [.str "await", e, a, b] => do pure (.aw (← exprOf e) (← fragOf a) (← fragOf b))
  | [.str "render", es, b] => do pure (.render (← (← arr es).mapM exprOf) (← fragOf b))
  | [.str "comp", as, c] => do pure (.comp (← (← arr as).mapM argOf) (← compOf c))
  | [.str "boundary", b] => .boundary <$> fragOf b
  | [.str "boundaryF", b, f] => do pure (.boundaryF (← fragOf b) (← fragOf f))
  | [.str "head", f] => .head <$> fragOf f
  | [.str "title", e] => .title <$> exprOf e
  | _ => throw s!"unknown node {j.compress}"

/-- A fragment. -/
partial def fragOf (j : Json) : Except String Frag := do nodesOf (← arr j)

/-- The nodes of a fragment. -/
partial def nodesOf : List Json → Except String Frag
  | [] => pure .nil
  | j :: js => do
    match ← arr j with
    | [.str "const", e] => do pure (.const (← exprOf e) (← nodesOf js))
    | _ => do pure (.cons (← nodeOf j) (← nodesOf js))

/-- The branches of an if block. -/
partial def brsOf : List Json → Json → Except String Brs
  | [], f => .els <$> fragOf f
  | b :: bs, f => do
    match ← arr b with
    | [e, x] => do pure (.br (← exprOf e) (← fragOf x) (← brsOf bs f))
    | _ => throw "unknown branch"

/-- A component. -/
partial def compOf (j : Json) : Except String Comp := do
  let ps ← (← arr (← j.getObjVal? "params")).mapM paramOf
  let ss ← (← arr (← j.getObjVal? "script")).mapM stmtOf
  let css := (j.getObjValAs? (Nat × String) "css").toOption
  pure (.mk ps ss (← fragOf (← j.getObjVal? "body")) css)
end

/-- A value as JSON. -/
def valJ : Val → Json
  | .undef => .null
  | .bool b => .bool b
  | .str s => .str s
  | .list xs => toJson xs
  | .obj fs => Json.mkObj [("obj", toJson fs)]
  | .thenable => Json.mkObj [("promise", .bool true)]
  | .err c => Json.mkObj [("code", .str c)]

/-- The serialization of hydratable values that the command uses: the text of the script, which no
    test compares, lists the entries (sec-hydratable-serialize). -/
def ser : Hydratable.Ser Val String where
  ser v := some v.text
  deser s := .str s
  enc es := "h=".toList ++ (es.flatMap fun e => (e.1 ++ ":" ++ e.2 ++ ";").toList).filter fun c => c != '\x00' && c != '\r'
  run _ := []
  promises _ := []

/-- `transformError` of the tests. -/
def tfOf : String → Option (Val → Except Val Val)
  | "value" => some fun v => .ok (.str ("T:" ++ v.text))
  | "throw" => some fun v => .error (.str ("X:" ++ v.text))
  | _ => none

/-- The exception as JSON. -/
def excJ : Api.Exc Val → Json
  | .user v => valJ v
  | .svelte c => valJ (.err c)

/-- What user code logs. -/
def logOf (listen : Bool) (tr : List Ev) : List String :=
  tr.filterMap fun
    | .log s => some s
    | .abort => if listen then some "abort" else none
    | _ => none

/-- The names of the elements at the top of the head, as the parser model reads them. -/
def tagsOf (head : String) : List String :=
  (parseHtml (L := Unit) head.toList).filterMap fun
    | .element _ n _ _ _ => some (String.ofList n)
    | _ => none

/-- The text of the head without the `script` element of hydratable values. -/
def headText (C : Cfg) (o : Opts) (c : Comp) (w : World) : String :=
  match content C o c w with
  | (.ok out, s) => String.ofList (serList (headNodes none out s.styles))
  | _ => ""

/-- One run: what it gives, and the world after it. -/
def run1 (C : Cfg) (o : Opts) (c : Comp) (w : World) (op : String) (listen : Bool) : Json × World :=
  let key (k : Key) : Json × World :=
    match readKey C o c w k with
    | (.ok v, s) =>
      let v' := if k = .head then headText { C with mode := .sync } o c w else v
      (Json.mkObj ([("value", .str v'), ("log", toJson (logOf listen s.trace))] ++
        if k = .head then [("tags", toJson (tagsOf v))] else []), s.world)
    | (.error e, s) => (Json.mkObj [("error", excJ e), ("log", toJson (logOf false s.trace))], s.world)
  match op with
  | "head" => key .head
  | "body" => key .body
  | "html" => key .html
  | _ =>
    match awaitResult { C with abortFirst := C.asyncMode } o c w with
    | (.fulfilled (h, b), s) =>
      (Json.mkObj [("head", .str (headText { C with mode := if C.asyncMode then .async else .sync } o c w)),
        ("body", .str b), ("tags", toJson (tagsOf h)), ("log", toJson (logOf listen s.trace))], s.world)
    | (.rejected e, s) => (Json.mkObj [("error", excJ e), ("log", toJson (logOf false s.trace))], s.world)

/-- The pairs of an object. -/
def pairsOf (j : Json) : Except String (List (String × Val)) := do
  (← arr j).mapM fun p => do
    match ← arr p with
    | [.str k, v] => do pure (k, ← valOf v)
    | _ => throw "a pair is expected"

/-- The subcommand's function. -/
def run (j : Json) : Except String Json := do
  let mods ← (← arr (← j.getObjVal? "mods")).mapM valOf
  let comps ← (← arr (← j.getObjVal? "comps")).mapM compOf
  let ctx := (j.getObjVal? "context").toOption.filter (!·.isNull)
  let entries ← match ctx with
    | some c => pairsOf c
    | none => pure []
  let C : Cfg := { Z := ser, tf := tfOf (((j.getObjVal? "transform").toOption.bind (·.getStr?.toOption)).getD ""),
                   asyncMode := (j.getObjValAs? Bool "asyncMode").toOption.getD false }
  let mut w : World := { mods := mods, context := entries }
  let mut out : List Json := []
  for r in ← arr (← j.getObjVal? "runs") do
    let some c := comps[(← r.getObjValAs? Nat "comp")]? | throw "unknown component"
    let props ← match r.getObjVal? "props" with
      | .ok p => pairsOf p
      | .error _ => pure []
    let (x, w') := run1 C { props := props, context := ctx.isSome } c w (← r.getObjValAs? String "op")
      ((r.getObjValAs? Bool "listen").toOption.getD false)
    w := w'
    out := out ++ [x]
  pure (Json.mkObj [("runs", Json.arr out.toArray),
    ("context", Json.arr (w.context.map fun p => Json.arr #[.str p.1, valJ p.2]).toArray),
    ("mods", Json.arr (w.mods.map valJ).toArray)])

/-- The subcommand `ssr-run` (sec-annex-d-core-executable). -/
def ssrRun : SvelteCore.Command where
  name := "ssr-run"
  summary := "run a sequence of server renders with effects: contexts, onDestroy, exceptions, evaluations, bindings, head parts"
  run := run

end SvelteSSR.Pkg18SsrHydration02.Cmd
