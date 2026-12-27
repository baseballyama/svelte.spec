/-
  Annex D.7 (SvelteSSR), package 91-annex-b-legacy-15: the subcommand `legacy-render` of `svelte-model`. It runs a
  program on the server of `Pkg91AnnexBLegacy15.lean` (`step`), and calls of the functions of the server build of
  `svelte/legacy` (`callLegacy`).

  Input: { "async": bool, "mods": [val, ...], "comps": [app, ...], "ops": [op, ...], "calls": [call, ...] }

    app  = { "params": [[name, e | null, bindable], ...], "script": [stmt | ["await", p], ...], "body": [node, ...],
             "css": null | [id, text], "api4": bool }
    op   = ["render", "server" | "v4" | "asClass", n, null | [[name, val], ...], null | opts]
         | ["read", i, "html" | "head" | "css"] | ["then", i] | ["await", i] | ["settle", p, "ok" | "error", val]
    opts = { "context": [[key, val], ...], "csp": { "nonce": val, "hash": val }, "transform": "value" | "throw" }, each
           member optional
    call = [name, [["val", val] | ["fn", e], ...], inside]

  `val`, `e`, `stmt` and `node` are those of `ssr-run` (`Pkg18SsrHydration02Command.lean`); `n` is the number of a
  component, `i` that of an object, `p` that of a promise; `inside` says that there is a current component context.

  Output: { "ops": [[event, ...], ...], "calls": [{ "value": val, "log": [text, ...] } | { "error": val, ... }, ...] },
  with the events of each operation:

    event = { "created": i } | { "threw": val } | { "read": html | css } | { "readThrew": val }
          | { "fulfilled": k, "html": html, "head": html, "css": css, "body": html, "hashes": n } | { "rejected": k, "reason": val }
          | { "thenThrew": k, "reason": val } | { "called": k }

  where `k` is the number of the call of `then` (`called` is the call itself). `css` is { "code": text }; a property that
  the object does not have is not in the event. `html` is { "text": text, "nonce": null | [] | [text] }: the HTML
  without the `script` element of hydratable values, which `nonce` stands for: null when there is none, and otherwise the
  value of its `nonce` attribute, if any.
-/
import Lean.Data.Json
import SvelteCore.Command
import SvelteSSR.Pkg18SsrHydration02Command
import SvelteSSR.Pkg91AnnexBLegacy15

namespace SvelteSSR.Pkg91AnnexBLegacy15.Cmd

open Lean
open Pkg18SsrHydration02.Cmd
open Pkg18SsrHydration02 (Val)

/-- The host of the executable: outside async mode, its `then` throws the exception of a failed render, as svelte 5.59.2
    does. -/
def host (async : Bool) : Host where
  Z := ser
  digest := Pkg18SsrHydration01.sha256
  asyncMode := async
  fuel := 20
  thenThrows := true

/-- The member `k`, when it is there and not null. -/
def member (j : Json) (k : String) : Option Json := (j.getObjVal? k).toOption.filter (!·.isNull)

/-- A statement of the script of a root. -/
def astmtOf (j : Json) : Except String AStmt := do
  match ← arr j with
  | [.str "await", p] => .await <$> p.getNat?
  | _ => .sync <$> stmtOf j

/-- A root component. -/
def appOf (j : Json) : Except String App := do
  pure { params := ← (← arr (← j.getObjVal? "params")).mapM paramOf
         script := ← (← arr (← j.getObjVal? "script")).mapM astmtOf
         body := ← fragOf (← j.getObjVal? "body")
         css := (j.getObjValAs? (Nat × String) "css").toOption
         api4 := (j.getObjValAs? Bool "api4").toOption.getD false }

/-- A member of the `csp` option: null is undefined. -/
def valueOf (j : Json) (k : String) : Except String (Option Val) :=
  match j.getObjVal? k with
  | .ok v => some <$> valOf v
  | .error _ => pure none

/-- The second argument of a static method. -/
def optsOf (j : Json) : Except String LOpts := do
  let context ← match member j "context" with
    | some c => some <$> pairsOf c
    | none => pure none
  let csp ← match member j "csp" with
    | some c => do pure (some ({ nonce := ← valueOf c "nonce", hash := ← valueOf c "hash" } : Csp))
    | none => pure none
  pure { context, csp, transformError := tfOf (((member j "transform").bind (·.getStr?.toOption)).getD "") }

/-- A value or null. -/
def nullable {α : Type} (f : Json → Except String α) : Json → Except String (Option α)
  | .null => pure none
  | j => some <$> f j

/-- A function that renders. -/
def kindOf : String → Except String Kind
  | "server" => pure .server
  | "v4" => pure .v4
  | "asClass" => pure .asClass
  | s => .error s!"unknown function {s}"

/-- A property. -/
def keyOf : String → Except String Key
  | "html" => pure .html
  | "head" => pure .head
  | "css" => pure .css
  | s => .error s!"unknown property {s}"

/-- An operation. -/
def opOf (comps : List App) (j : Json) : Except String Op := do
  match ← arr j with
  | [.str "render", .str k, n, props, opts] => do
    let some a := comps[← n.getNat?]? | throw "unknown component"
    pure (.render (← kindOf k) a (← nullable pairsOf props) (← nullable optsOf opts))
  | [.str "read", i, .str k] => do pure (.read (← i.getNat?) (← keyOf k))
  | [.str "then", i] => .then <$> i.getNat?
  | [.str "await", i] => .await <$> i.getNat?
  | [.str "settle", p, .str "ok", v] => do pure (.settle (← p.getNat?) (.ok (← valOf v)))
  | [.str "settle", p, .str "error", v] => do pure (.settle (← p.getNat?) (.error (← valOf v)))
  | _ => throw s!"unknown operation {j.compress}"

/-- HTML, and the `script` element at its start. -/
def htmlJ (s : String) : Json :=
  match (parseHtml s.toList : List (DNode Unit)) with
  | .element _ ['s', 'c', 'r', 'i', 'p', 't'] as _ _ :: more =>
    Json.mkObj [("text", .str (String.ofList (serList more))),
      ("nonce", toJson ((as.filter (·.1 = "nonce".toList)).map fun a => String.ofList a.2))]
  | _ => Json.mkObj [("text", .str s), ("nonce", .null)]

/-- The value of `css`. -/
def cssJ (c : Css) : Json := Json.mkObj [("code", .str c.code)]

/-- An event. -/
def evJ : Ev → Option Json
  | .created i => some (Json.mkObj [("created", toJson i)])
  | .threw e => some (Json.mkObj [("threw", excJ e)])
  | .read _ _ (.ok (.str s)) => some (Json.mkObj [("read", htmlJ s)])
  | .read _ _ (.ok (.css c)) => some (Json.mkObj [("read", cssJ c)])
  | .read _ _ (.ok .undef) => some (Json.mkObj [("read", .null)])
  | .read _ _ (.error e) => some (Json.mkObj [("readThrew", excJ e)])
  | .thenned _ k => some (Json.mkObj [("called", toJson k)])
  | .rendered .. => none
  | .called _ k (.ok g) => some (Json.mkObj ([("fulfilled", toJson k), ("head", htmlJ g.head)] ++
      (g.html.map fun h => ("html", htmlJ h)).toList ++
      (g.body.map fun h => ("body", htmlJ h)).toList ++ (g.css.map fun c => ("css", cssJ c)).toList ++
      (g.hashes.map fun h => ("hashes", toJson h.length)).toList))
  | .called _ k (.error e) => some (Json.mkObj [("rejected", toJson k), ("reason", excJ e)])
  | .thenThrew _ k e => some (Json.mkObj [("thenThrew", toJson k), ("reason", excJ e)])

/-- A call of a function of `svelte/legacy`. -/
def callJ (j : Json) : Except String Json := do
  let [.str name, args, .bool inside] ← arr j | throw "unknown call"
  let args ← (← arr args).mapM fun x => do
    match ← arr x with
    | [.str "val", v] => .val <$> valOf v
    | [.str "fn", e] => do
      let e ← exprOf e
      pure (.fn (Pkg18SsrHydration02.ev {} e))
    | _ => throw "unknown argument"
  let (r, s) := callLegacy name args { cur := if inside then [none] else [] }
  let r := match r with
    | .ok v => ("value", valJ v)
    | .error (.user v) => ("error", valJ v)
    | .error .fuel => ("error", .str "fuel")
  pure (Json.mkObj [r, ("log", toJson (logOf false s.trace))])

/-- The subcommand's function. -/
def run (j : Json) : Except String Json := do
  let list (k : String) : Except String (List Json) := match member j k with
    | some x => arr x
    | none => pure []
  let H := host ((j.getObjValAs? Bool "async").toOption.getD false)
  let comps ← (← list "comps").mapM appOf
  let mut S : Srv := .init { mods := ← (← list "mods").mapM valOf }
  let mut out : List Json := []
  for x in ← list "ops" do
    let S' := step H S (← opOf comps x)
    out := out ++ [Json.arr ((S'.log.drop S.log.length).filterMap evJ).toArray]
    S := S'
  pure (Json.mkObj [("ops", Json.arr out.toArray), ("calls", Json.arr (← (← list "calls").mapM callJ).toArray)])

/-- The subcommand `legacy-render` (sec-annex-d-core-executable). -/
def command : SvelteCore.Command where
  name := "legacy-render"
  summary := "the static render methods of the Svelte 4 component API and the server build of svelte/legacy"
  run := run

end SvelteSSR.Pkg91AnnexBLegacy15.Cmd
