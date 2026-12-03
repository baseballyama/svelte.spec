/-
  Annex D.6 (SvelteRender), render integration: the subcommand `render-integration` of
  `svelte-model` (sec-annex-d-core-executable, sec-annex-d-render-integration), used by
  `tools/gen-lean-render-integration-tests.js` through `tools/lean-render-integration-run.lean`.

  One JSON object in, one JSON object out, selected by the field `family`:

  * `intro`: a template `T` of `SvelteRender/IntegDirectives.lean`
      T    ::= {"el": [I, ...], "dyn": bool, "cs": [T, ...]}
             | {"comp": {"pre": [l, ...], "cs": [T, ...], "effs": [l, ...]}}
      I    ::= ["attr"] | ["event", type, l] | ["this", l] | ["trans", l, intro] | ["use", l, param]
             | ["attach", l]
    Output: `sync` (the synchronous events, `["pre", l]` or `["listen", type, l]`), `spec` and
    `ref` (the runs of the user effects of `mountEffs` in tree order, `[kind, l]`, for the two
    placements) and `tds` (the teardowns of DestroyEffect of the mounted effects, `ref`).
  * `context`: `{"opt": [[k, int], ...] | null, "wrap": [[k, int], ...], "script": [S, ...]}` with
      S    ::= ["now" | "eff" | "handler", C]
      C    ::= ["get", k] | ["has", k] | ["all"] | ["set", k, int]
    Output: `log`, the result of each call (an integer or `"undefined"` for `getContext`, `"true"`
    or `"false"`, `"keys:k1,k2"`, `"ret v"` for `setContext`, or `"error"`) during `mountW`, then
    `flushEffs`, then `dispatchAll`.
  * `snippet`: `{"opt": [[k, int], ...] | null, "tree": X}` with
      X    ::= {"comp": {"script": [S', ...], "snips": [[X, ...], ...], "body": [X, ...]}}
             | {"render": i}
    (`S'` a statement of the `components` command). Output: `events`, the events of `xmount`.
  * `dynamic`: `{"outro": bool, "v": int, "k0": k | null, "steps": [D, ...]}` with
      D    ::= ["key", k | null] | ["props", int] | ["finish", id] | ["finishAll"]
    (`finishAll`: the outros of all outroing branches end, in the order of the branches)
    Output: `states`, for the mount and each step, `{"log": [E, ...], "bound": id | null,
    "brs": [[id, key, outroing], ...]}`, the events of that step only, with
      E    ::= ["create", id, key, v] | ["pause", id] | ["resume", id] | ["removed", id]
             | ["teardown", id] | ["assign", id | null].
  * `attach`: `{"objs": [O, ...]}`, the successive merged objects of a spread, with
      O    ::= [[{"att": n} | {"sym": n} | {"str": s}, v | null], ...]
    (`null` is a falsy value, an integer `v` a function returning a cleanup; IsStrictlyEqual is
    equality). Output: `steps`, for each object, the events of ApplySpreadAttachments
    `[["call" | "cleanup", key, v], ...]`.
  * `style`: `{"base": s | null, "dirs": [[name, value | null, important], ...]}`. Output:
    `decls`, StyleDeclarations with the tokenizer `CssTok.tok`, `[[name, value, important], ...]`.

  See spec/93-annex-d-formal/06-render.md (sec-annex-d-render-integration).
-/
import Lean.Data.Json
import SvelteCore.Command
import SvelteRender.IntegDirectives
import SvelteRender.IntegLife
import SvelteRender.IntegAttach
import SvelteRender.IntegStyle
import SvelteRender.IntegTree
import SvelteRender.ComponentsCommand

namespace SvelteRender.Integ.Cmd

open Lean
open SvelteRender.Comp (cget)

/-- The `i`-th element of a JSON array, or null. (sec-annex-d-render-integration-executable) (sec-annex-d-core-executable) -/
def at! (a : Array Json) (i : Nat) : Json := a[i]?.getD Json.null

/-! ## intro (sec-instantiateregularelement, sec-element-directive-application-order) -/

/-- An item from JSON (sec-instantiateregularelement, sec-annex-d-render-integration-executable). -/
def parseItem (j : Json) : Except String Item := do
  let a ← j.getArr?
  match ← (at! a 0).getStr? with
  | "attr" => return .attr
  | "event" => return .event (← (at! a 1).getStr?) (← (at! a 2).getStr?)
  | "this" => return .bindThis (← (at! a 1).getStr?)
  | "trans" => return .trans (← (at! a 1).getStr?) (← (at! a 2).getBool?)
  | "use" => return .use (← (at! a 1).getStr?) (← (at! a 2).getBool?)
  | "attach" => return .attach (← (at! a 1).getStr?)
  | s => throw s!"unknown item {s}"

/-- A template from JSON, with a depth bound (sec-instantiatefragment, sec-annex-d-render-integration-executable). -/
def parseT : Nat → Json → Except String T
  | 0, _ => throw "template too deep"
  | n + 1, j =>
    match j.getObjVal? "comp" with
    | .ok c => do
      let pre ← (← c.getObjVal? "pre").getArr?
      let cs ← (← c.getObjVal? "cs").getArr?
      let effs ← (← c.getObjVal? "effs").getArr?
      return .comp (← pre.toList.mapM Json.getStr?) (← cs.toList.mapM (parseT n))
        (← effs.toList.mapM Json.getStr?)
    | .error _ => do
      let items ← (← j.getObjVal? "el").getArr?
      let dyn ← (j.getObjValAs? Bool "dyn").toOption.getD false |> pure
      let cs ← (← j.getObjVal? "cs").getArr?
      return .el (← items.toList.mapM parseItem) dyn (← cs.toList.mapM (parseT n))

/-- A run as JSON. (sec-annex-d-render-integration-executable) (sec-runusereffects) -/
def runJson : Run → Json
  | .action l => Json.arr #["action", l]
  | .attach l => Json.arr #["attach", l]
  | .bindThis l => Json.arr #["this", l]
  | .intro l => Json.arr #["intro", l]
  | .effect l => Json.arr #["effect", l]

/-- A synchronous event as JSON. (sec-annex-d-render-integration-executable) (sec-event-attributes, sec-createpreeffect) -/
def syncJson : Sync → Json
  | .listen ty l => Json.arr #["listen", ty, l]
  | .pre l => Json.arr #["pre", l]

/-- The family `intro`: InstantiateRegularElement, CreateDynamicElement and InstantiateComponent
    for both placements, the flush (sec-runusereffects) and DestroyEffect. -/
def runIntro (j : Json) : Except String Json := do
  let ts ← (← j.getObjVal? "tree").getArr?
  let ts ← ts.toList.mapM (parseT 64)
  let arr (l : List Run) := Json.arr (l.toArray.map runJson)
  return Json.mkObj [
    ("sync", Json.arr ((instL .spec ts).sync.toArray.map syncJson)),
    ("spec", arr (EN.runsL (mountEffs .spec ts))),
    ("ref", arr (EN.runsL (mountEffs .ref ts))),
    ("tds", arr (EN.tdsL (mountEffs .ref ts)))]

/-! ## context (sec-getcontextmap, sec-currentcomponentcontext) -/

/-- A call of a context function from JSON. (sec-context-functions, sec-annex-d-render-integration-executable) -/
def parseCall (j : Json) : Except String (CCall String Int) := do
  let a ← j.getArr?
  match ← (at! a 0).getStr? with
  | "get" => return .get (← (at! a 1).getStr?)
  | "has" => return .has (← (at! a 1).getStr?)
  | "all" => return .all
  | "set" => return .set (← (at! a 1).getStr?) (← (at! a 2).getInt?)
  | s => throw s!"unknown call {s}"

/-- A statement from JSON. (sec-component-structure-runtime, sec-annex-d-render-integration-executable) -/
def parseL (j : Json) : Except String (LStmt String Int) := do
  let a ← j.getArr?
  let c ← parseCall (at! a 1)
  match ← (at! a 0).getStr? with
  | "now" => return .now c
  | "eff" => return .eff c
  | "handler" => return .handler c
  | s => throw s!"unknown statement {s}"

/-- Context entries from JSON. (sec-mount, sec-annex-d-render-integration-executable) -/
def parseEntries (j : Json) : Except String (List (String × Int)) := do
  (← j.getArr?).toList.mapM fun e => do
    let a ← e.getArr?
    pure ((← (at! a 0).getStr?), (← (at! a 1).getInt?))

/-- A logged result as the generated tests print it. (sec-context-functions, sec-annex-d-render-integration-executable) -/
def resStr : Option (CRes String Int) → String
  | none => "error"
  | some (.val none) => "undefined"
  | some (.val (some v)) => toString v
  | some (.bool b) => toString b
  | some (.keys ks) => "keys:" ++ ",".intercalate ks
  | some (.ret v) => "ret " ++ toString v

/-- The family `context`: `mountW` from an event handler, the flush, then the dispatch of the
    handlers. (sec-mount, sec-annex-d-render-integration-executable) -/
def runContext (j : Json) : Except String Json := do
  let wrap ← parseEntries (← j.getObjVal? "wrap")
  let opt ← match j.getObjVal? "opt" with
    | .ok .null | .error _ => pure none
    | .ok o => some <$> parseEntries o
  let script ← (← (← j.getObjVal? "script").getArr?).toList.mapM parseL
  let s := dispatchAll (flushEffs (mountW (CS.empty : CS String Int) opt wrap script))
  return Json.mkObj [("log", Json.arr (s.log.toArray.map fun r => Json.str (resStr r)))]

/-! ## snippet (sec-renderrendertag, context.parent.render-tree) -/

/-- A template with snippets passed as values from JSON, with a depth bound.
    (sec-componentsnippetprops, sec-annex-d-render-integration-executable) -/
def parseX : Nat → Json → Except String (X String Int)
  | 0, _ => throw "template too deep"
  | n + 1, j =>
    match j.getObjVal? "render" with
    | .ok i => do return .render (← i.getNat?)
    | .error _ => do
      let c ← j.getObjVal? "comp"
      let script ← (← (← c.getObjVal? "script").getArr?).toList.mapM SvelteRender.Comp.Cmd.parseStmt
      let snips ← (← (← c.getObjVal? "snips").getArr?).toList.mapM fun sn => do
        (← sn.getArr?).toList.mapM (parseX n)
      let body ← (← (← c.getObjVal? "body").getArr?).toList.mapM (parseX n)
      return .comp script snips body

/-- The family `snippet`: `xmount` (render tags of snippets passed as props, no branch slots).
    (sec-mount, sec-annex-d-render-integration-executable) -/
def runSnippet (j : Json) : Except String Json := do
  let t ← parseX 64 (← j.getObjVal? "tree")
  let opt ← match j.getObjVal? "opt" with
    | .ok .null | .error _ => pure none
    | .ok o => some <$> parseEntries o
  return Json.mkObj [("events", SvelteRender.Comp.Cmd.evsJson (xmount 32 (fun _ => none) [] opt t))]

/-! ## dynamic (sec-updatebranchslot, sec-bindthis) -/

/-- A step from JSON; `none` is `finishAll`. (sec-annex-d-render-integration-executable) (sec-updatebranchslot) -/
def parseD (j : Json) : Except String (Option DStep) := do
  let a ← j.getArr?
  match ← (at! a 0).getStr? with
  | "key" => match at! a 1 with
    | .null => return some (.key none)
    | k => return some (.key (some (← k.getNat?)))
  | "props" => return some (.props (← (at! a 1).getInt?))
  | "finish" => return some (.finish (← (at! a 1).getNat?))
  | "finishAll" => return none
  | s => throw s!"unknown step {s}"

/-- An event as JSON. (sec-annex-d-render-integration-executable) (sec-updatebranchslot, sec-bindthis) -/
def devJson : DEv → Json
  | .create id k v => Json.arr #["create", toJson id, toJson k, toJson v]
  | .pause id => Json.arr #["pause", toJson id]
  | .resume id => Json.arr #["resume", toJson id]
  | .removed id => Json.arr #["removed", toJson id]
  | .teardown id => Json.arr #["teardown", toJson id]
  | .assign v => Json.arr #["assign", match v with | some i => toJson i | none => Json.null]

/-- The observable part of a state, with the events from position `from` of the log. (sec-annex-d-render-integration-executable) (sec-updatebranchslot) -/
def dsJson (s : DS) (start : Nat) : Json :=
  Json.mkObj [("log", Json.arr ((s.log.drop start).toArray.map devJson)),
    ("bound", match s.bound with | some i => toJson i | none => Json.null),
    ("brs", Json.arr (s.brs.toArray.map fun b =>
      Json.arr #[toJson b.id, toJson b.key, Json.bool b.outroing]))]

/-- The family `dynamic`: `drun`, step by step. (sec-annex-d-render-integration-executable) (sec-updatebranchslot, sec-flush) -/
def runDynamic (j : Json) : Except String Json := do
  let outro ← j.getObjValAs? Bool "outro"
  let v ← j.getObjValAs? Int "v"
  let k0 ← match j.getObjVal? "k0" with
    | .ok .null | .error _ => pure none
    | .ok k => some <$> k.getNat?
  let steps ← (← (← j.getObjVal? "steps").getArr?).toList.mapM parseD
  let s0 := dstep outro (DS.init v) (.key k0)
  let r := steps.foldl (fun (acc : DS × List Json) st =>
    let s' := match st with
      | some st => dstep outro acc.1 st
      | none => (acc.1.brs.filter (·.outroing)).foldl (fun s b => dstep outro s (.finish b.id)) acc.1
    (s', acc.2 ++ [dsJson s' acc.1.log.length])) (s0, [dsJson s0 0])
  return Json.mkObj [("states", Json.arr r.2.toArray)]

/-! ## attach (sec-applyspreadattachments, sec-attach-component) -/

/-- The oracle of the executable: `none` is a falsy value, `some v` a function that returns a
    cleanup; IsStrictlyEqual is equality. (sec-annex-d-render-integration-executable) (sec-applyspreadattachments) -/
def oracle : AttOracle (Option Nat) :=
  { truthy := Option.isSome, strictEq := fun a b => a == b, returnsFn := Option.isSome }

/-- A property of a merged object from JSON. (sec-annex-d-render-integration-executable) (sec-attachment-keys) -/
def parseProp (j : Json) : Except String (PKey × Option Nat) := do
  let a ← j.getArr?
  let kj := at! a 0
  let k ← match kj.getObjVal? "att", kj.getObjVal? "sym", kj.getObjVal? "str" with
    | .ok n, _, _ => PKey.att <$> n.getNat?
    | _, .ok n, _ => PKey.sym <$> n.getNat?
    | _, _, .ok s => PKey.str <$> s.getStr?
    | _, _, _ => throw "bad key"
  let v ← match at! a 1 with
    | .null => pure none
    | x => some <$> x.getNat?
  return (k, v)

/-- An event as JSON. (sec-annex-d-render-integration-executable) (sec-applyattachment) -/
def attJson : AttEv (Option Nat) → Json
  | .call k v => Json.arr #["call", toJson k, match v with | some i => toJson i | none => Json.null]
  | .cleanup k v => Json.arr #["cleanup", toJson k, match v with | some i => toJson i | none => Json.null]

/-- The family `attach`: ApplySpreadAttachments for each merged object in turn (`spreadRun`). (sec-annex-d-render-integration-executable) (sec-applyspreadattachments) -/
def runAttach (j : Json) : Except String Json := do
  let objs ← (← (← j.getObjVal? "objs").getArr?).toList.mapM fun o => do
    (← o.getArr?).toList.mapM parseProp
  let r := objs.foldl (fun (acc : Option (List (PKey × Option Nat)) × Effs (Option Nat) × List Json) o =>
    let x := spreadAtt oracle o acc.1 acc.2.1
    (some o, x.2, acc.2.2 ++ [Json.arr (x.1.toArray.map attJson)])) (none, [], [])
  return Json.mkObj [("steps", Json.arr r.2.2.toArray)]

/-! ## style (sec-styledeclarations) -/

/-- The family `style`: StyleDeclarations with the tokenizer `CssTok.tok`. (sec-annex-d-render-integration-executable) (sec-styledeclarations) -/
def runStyle (j : Json) : Except String Json := do
  let base ← match j.getObjVal? "base" with
    | .ok .null | .error _ => pure none
    | .ok s => some <$> s.getStr?
  let dirs ← (← (← j.getObjVal? "dirs").getArr?).toList.mapM fun d => do
    let a ← d.getArr?
    let v ← match at! a 1 with
      | .null => pure none
      | s => some <$> s.getStr?
    pure ((← (at! a 0).getStr?), v, (← (at! a 2).getBool?))
  let ds := styleDecls CssTok.tok base dirs
  return Json.mkObj [("decls", Json.arr (ds.toArray.map fun (n, v, i) =>
    Json.arr #[Json.str n, Json.str v, Json.bool i]))]

/-- The command (sec-annex-d-core-executable, sec-annex-d-render-integration-executable). (sec-mount) -/
def run (j : Json) : Except String Json := do
  match ← j.getObjValAs? String "family" with
  | "intro" => runIntro j
  | "context" => runContext j
  | "snippet" => runSnippet j
  | "dynamic" => runDynamic j
  | "attach" => runAttach j
  | "style" => runStyle j
  | f => throw s!"unknown family {f}"

/-- The subcommand `render-integration` (sec-annex-d-core-executable). (sec-annex-d-render-integration-executable) -/
def integrationCommand : SvelteCore.Command :=
  { name := "render-integration"
    summary := "render integration: directive effects, context, dynamic components, spread attachments, inline styles"
    run := run }

end SvelteRender.Integ.Cmd
