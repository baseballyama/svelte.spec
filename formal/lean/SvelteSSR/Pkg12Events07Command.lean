/-
  Annex D.7 (SvelteSSR), work package 12-events-07: the subcommand `events-server` of `svelte-model`.

  Input: an array of requests; output: the array of the results.

  * { "render": { "vars": {name: val}, "comps": {name: comp}, "snippets": [comp, ...], "body": [node, ...] } }
    renders a component on the server (`esrv`). The values, nodes and expressions are those of `ssr-bindings`
    (`Pkg11Bindings04Command.lean`), with the items

      item = ["attr", name] | ["attr", name, part] | ["class", part] | ["style", part] | ["classDir", name, e]
           | ["spread", e] | ["bind", name, e] | ["use", name, e] | ["attach", e]

    where an event attribute is an `attr`. Result: { "body", "head": the output without recording,
    "recBody", "recHead": the output with recording attributes whose text is `r` } or { "throws": text }.
  * { "hydrate": { "tag", "items": [hitem, ...], "vals": {name: val}, "objs": {name: [[key, val], ...]},
    "server": {name: val} } }
    hydrates one element (`hydEl`) over the server output with recording attributes (`serverEl`).

      hitem = ["stat", name, text] | ["dyn", name, variable] | ["spread", object] | ["on", name] | ["use"]
            | ["attach"]
      val   = null | bool | integer | text | {"undef": true}

    "server" (optional) has the values with which the server rendered, if they are not `vals`.
    Result: the attributes [[name, value], ...] "server", "hydrated" and "client".
  * { "replay": { "tag", "items": [hitem, ...], "listeners": [[type, label], ...], "steps": [step, ...] } }
    runs the replay (`rRun`) for the replayed types of the start tag.

      step = ["fire", id, type] | ["hydrate"] | ["micro"] | ["disconnect"] | ["connect"]

    Result: "replayed": [type, ...], "replays": [[id, type], ...], "calls": [[id, label], ...].
-/
import SvelteSSR.Pkg12Events07Hydrate
import SvelteSSR.Pkg12Events07Replay
import SvelteSSR.Pkg11Bindings04Command

namespace SvelteSSR.Pkg12Events07.Cmd

open Lean SvelteCore SvelteRender SvelteSSR SvelteSSR.Pkg11Bindings04 SvelteSSR.Pkg12Events07
open SvelteSSR.Pkg11Bindings04.Cmd (js valOf partOf arr fields host)
open SvelteSSR.Pkg18SsrHydration05 (Attr Env Val)

/-- What an expression or a text gives as the value of an attribute. -/
def avalOf (j : Json) : Except String AVal := do
  match ← partOf j with
  | .text s => pure (.text s)
  | .expr e => pure (.expr e)

/-- An item of a start tag. -/
def itemOf (j : Json) : Except String EItem := do
  match ← arr j with
  | [.str "attr", .str n] => pure (.attr n .bool)
  | [.str "attr", .str n, p] => .attr n <$> avalOf p
  | [.str "class", p] => do pure (.classAttr (← avalOf p) false)
  | [.str "style", p] => .styleAttr <$> avalOf p
  | [.str "classDir", .str n, .str e] => pure (.classDir n (js e))
  | [.str "spread", .str e] => pure (.spread (js e))
  | [.str "bind", .str n, .str e] => pure (.bind n (.place (js e)))
  | [.str "use", .str n, .str e] => pure (.use n (some (js e)))
  | [.str "attach", .str e] => pure (.attach (js e))
  | _ => throw s!"unknown item {j.compress}"

mutual
/-- A node. -/
partial def nodeOf (j : Json) : Except String ENode := do
  match ← arr j with
  | .str "text" :: ps => .text <$> ps.mapM partOf
  | [.str "html", .str e] => pure (.html (js e))
  | [.str "el", .str t, is, cs] => do pure (.element .html t (← (← arr is).mapM itemOf) (← nodesOf cs))
  | [.str "dyn", .str e, is, cs] => do pure (.dynamic .html (js e) (← (← arr is).mapM itemOf) (← nodesOf cs))
  | [.str "if", .str e, a, b] => do pure (.ifb (js e) (← nodesOf a) (← nodesOf b))
  | [.str "each", .str e, .str x, a, b] => do pure (.each (js e) (some (js x)) none (← nodesOf a) (← nodesOf b))
  | [.str "key", a] => .key <$> nodesOf a
  | [.str "snippet", .str n, i] => do pure (.snippet n (← i.getNat?))
  | [.str "render", .str n, es] => do
    pure (.render n (← (← arr es).mapM fun e => do pure (js (← e.getStr?))) false)
  | [.str "comp", .str n, ps] => do
    pure (.comp n (← (← arr ps).mapM fun p => do
      match ← arr p with
      | [.str k, .str e] => pure (k, .expr (js e))
      | _ => throw "a prop is expected") [] none)
  | [.str "boundary", a] => .boundary none <$> nodesOf a
  | _ => throw s!"unknown node {j.compress}"

/-- Nodes. -/
partial def nodesOf (j : Json) : Except String (List ENode) := do (← arr j).mapM nodeOf
end

/-- The recorder of the command. -/
def markRec : Recorder := fun _ _ _ => some "r"

/-- The request `render`. -/
def runRender (j : Json) : Except String Json := do
  let vars ← (fields j "vars").mapM fun (k, v) => do pure (k, Bind.val (← valOf v))
  let comps ← (fields j "comps").mapM fun (k, c) => do
    let ps ← (← arr (← c.getObjVal? "props")).mapM (·.getStr?)
    pure (k, (⟨ps.map (·, none), ← nodesOf (← c.getObjVal? "body")⟩ : EComp))
  let snips ← match j.getObjVal? "snippets" with
    | .ok fs => (← arr fs).mapM fun c => do
      let ps ← (← arr (← c.getObjVal? "props")).mapM (·.getStr?)
      pure (⟨if ps.isEmpty then none else some (js (", ".intercalate ps)), ← nodesOf (← c.getObjVal? "body"), []⟩ : ESnip)
    | .error _ => pure []
  let body ← nodesOf (← j.getObjVal? "body")
  let go (Rc : Recorder) := (esrv Rc ⟨(List.range snips.length).zip snips, comps⟩ (host []) SvelteSSR.Cmd.modelMarkers 16 vars body []).1
  match go noRec, go markRec with
  | .ok (b, h), .ok (rb, rh) => pure (Json.mkObj [("body", .str (String.ofList b)), ("head", .str (String.ofList h)),
      ("recBody", .str (String.ofList rb)), ("recHead", .str (String.ofList rh))])
  | .error (.js v), .error _ => pure (Json.mkObj [("throws", .str (Tiny.toStr v))])
  | .error (.model m), _ => throw m
  | _, _ => throw "recording changes whether rendering throws"

/-- An attribute value of the hydration model. -/
def hvalOf (j : Json) : Except String Val :=
  match j with
  | .null => pure .null
  | .bool b => pure (.bool b)
  | .str s => pure (.str s.toList)
  | .num _ => do pure (.num (← j.getInt?))
  | _ => pure .undef

/-- An item of the hydration model. -/
def hitemOf (j : Json) : Except String HItem := do
  match ← arr j with
  | [.str "stat", .str k, .str s] => pure (.attr (.stat k.toList s.toList))
  | [.str "dyn", .str k, .str v] => pure (.attr (.dyn k.toList (.var v.toList)))
  | [.str "spread", .str o] => pure (.attr (.spread o.toList))
  | [.str "on", .str n] => pure (.event n)
  | [.str "use"] => pure .use
  | [.str "attach"] => pure .attach
  | _ => throw s!"unknown item {j.compress}"

/-- The tag and the items of a request. -/
def tagOf (j : Json) : Except String (String × List HItem) := do
  pure (← j.getObjValAs? String "tag", ← (← arr (← j.getObjVal? "items")).mapM hitemOf)

/-- The attributes of an element. -/
def attrsJson (l : List (Str × Str)) : Json :=
  .arr (l.map fun a => Json.arr #[.str (String.ofList a.1), .str (String.ofList a.2)]).toArray

/-- The request `hydrate`. -/
def runHydrate (j : Json) : Except String Json := do
  let (tag, is) ← tagOf j
  let vals ← (fields j "vals").mapM fun (k, v) => do pure (k.toList, ← hvalOf v)
  let objs ← (fields j "objs").mapM fun (k, o) => do
    pure (k.toList, ← (← arr o).mapM fun p => do
      match ← arr p with
      | [.str a, v] => pure (a.toList, ← hvalOf v)
      | _ => throw "a property is expected")
  let env (vals : List (Str × Val)) : Env := ⟨fun n => (vals.lookup n).getD .undef, fun n => (objs.lookup n).getD []⟩
  let ρ := env vals
  let σ ← match j.getObjVal? "server" with
    | .ok _ => do pure (env (← (fields j "server").mapM fun (k, v) => do pure (k.toList, ← hvalOf v)))
    | .error _ => pure ρ
  let st := serverEl (fun _ => some "r".toList) σ tag is
  pure (Json.mkObj [("server", attrsJson st.attrs), ("hydrated", attrsJson (hydEl true ρ tag is st).1.attrs),
    ("client", attrsJson (clientEl true ρ tag is).attrs)])

open SvelteRender.BindEvents SvelteRender.BindEventsInt in
/-- The request `replay`. -/
def runReplay (j : Json) : Except String Json := do
  let (tag, is) ← tagOf j
  let ls ← (← arr (← j.getObjVal? "listeners")).mapM fun l => do
    match ← arr l with
    | [.str t, .str h] => pure (Lis.managed t false h)
    | _ => throw "a listener is [type, label]"
  let steps ← (← arr (← j.getObjVal? "steps")).mapM fun s => do
    match ← arr s with
    | [.str "fire", i, .str t] => pure (RStep.fire (← i.getNat?) t)
    | [.str "hydrate"] => pure RStep.hydrate
    | [.str "micro"] => pure RStep.micro
    | [.str "disconnect"] => pure RStep.disconnect
    | [.str "connect"] => pure RStep.connect
    | _ => throw s!"unknown step {s.compress}"
  let R : RElem String := ⟨⟨ls, [], false, false⟩, replayed tag (is.map HItem.mark)⟩
  let st := rRun R (fun _ => false) steps
  let pair (i : Nat) (s : String) := Json.arr #[toJson i, .str s]
  pure (Json.mkObj [("replayed", toJson R.replayed), ("replays", .arr (st.replays.map fun e => pair e.1 e.2).toArray),
    ("calls", .arr (st.calls.map fun e => pair e.1 e.2).toArray)])

/-- One request. -/
def request (j : Json) : Except String Json :=
  match j.getObjVal? "render", j.getObjVal? "hydrate", j.getObjVal? "replay" with
  | .ok r, _, _ => runRender r
  | _, .ok r, _ => runHydrate r
  | _, _, .ok r => runReplay r
  | _, _, _ => throw "render, hydrate or replay is expected"

/-- The subcommand `events-server` (sec-annex-d-core-executable). -/
def eventsServer : SvelteCore.Command where
  name := "events-server"
  summary := "event attributes and spread event handlers on the server, and the recording and replay of load and error events"
  run := fun j => do pure (.arr (← (← arr j).mapM request).toArray)

end SvelteSSR.Pkg12Events07.Cmd
