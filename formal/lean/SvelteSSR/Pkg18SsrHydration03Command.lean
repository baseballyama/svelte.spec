/-
  Annex D.7 (SvelteSSR), package 18-ssr-hydration-03: the subcommand `hydratable` of `svelte-model`
  (sec-hydratable). It runs the machines of `Pkg18SsrHydration03.lean` (`runN`, the schedule of
  timers) and of `Pkg18SsrHydration03Client.lean` (`crun`) with the values `TV` and the
  serialization `tser`. The heap is the list of the labels of the functions called so far.

  Input: { "dev": bool, "server": [stm, ...], "client": null | [cstm, ...], "clientDev"?: bool }

    stm  = { "call": key, "fn": fn, "caught": bool } | { "await": d } | { "comp": [stm, ...] }
         | { "fork": [stm, ...] } | { "react": d, "do": [stm, ...] } | { "render": [stm, ...] }
         | { "join": r } | { "sync": [stm, ...] } | { "define": g, "do": [stm, ...] }
         | { "invoke": g } | { "throw": text }
    cstm = { "call": key, "fn": fn, "caught": bool } | { "child": [cstm, ...] } | { "mount": [cstm, ...] }
         | { "hydrate": [cstm, ...], "found": bool, "recover": bool, "mismatch": bool }
         | { "attempt": [cstm, ...] } | { "define": g, "do": [cstm, ...] } | { "invoke": g }
         | { "throw": text }
    fn   = { "label": text, "value": val } | { "label": text, "throws": text }
    val  = text | { "num": text } | { "big": text } | { "bool": bool } | null | "undefined" as { "undefined": true }
         | { "count": true } (the number of functions called before) | { "bad": true } (a function)
         | { "arr": [val, ...] } | { "obj": [[key, val], ...] } | { "map": [[val, val], ...] }
         | { "set": [val, ...] } | { "promise": d, "value": val } | { "promise": d, "rejects": true }

  `d` is a time after the call of `fn`. A call whose label is empty adds no "fn" line.

  Output: { "log": [line, ...], "renders": [{ "at": time, "contentAt": time, "late": n,
    "warnings": [code, ...], "error"?: err, "transferred"?: [[key, val], ...] } | null, ...], "finished": bool,
    "client"?: { "log": [line, ...], "warnings": [code, ...], "finished": bool } }

    line = ["fn", label] | ["value", key, val] | ["threw", key, err]
    err  = { "code": code } | { "user": text } | { "other": true }

  `late` is the number of the calls of `hydratable` of a render after its content was produced.
  A promise in a logged value is { "promise": true } on the server and has its value on the client.
  The client gets the entries that running the script text of the render 0 makes available.
-/
import Lean.Data.Json
import SvelteCore.Command
import SvelteSSR.Pkg18SsrHydration03Values
import SvelteSSR.Pkg18SsrHydration03Client

namespace SvelteSSR.Pkg18SsrHydration03.Cmd

open Lean SvelteSSR.Pkg18SsrHydration03 SvelteSSR.HSer SvelteSSR.Pkg18SsrHydration03.Client

/-- The values of the command. -/
abbrev Val := TV Str Str
/-- The heap of the command. -/
abbrev Lbl := List String

/-- The member `k`, when it is there. -/
def opt {α : Type} [FromJson α] (j : Json) (k : String) : Option α := (j.getObjValAs? α k).toOption

/-- The member `k` as JSON, when it is there. -/
def member (j : Json) (k : String) : Option Json := (j.getObjVal? k).toOption

/-- A value, from the time of the call and the number of functions called before. -/
partial def val (j : Json) : Except String (Nat → Nat → Val) := do
  let vals (l : List Json) : Except String (Nat → Nat → List Val) := do
    let vs ← l.mapM val
    pure fun t n => vs.map (· t n)
  match j with
  | .null => pure fun _ _ => .leaf .null
  | .str s => pure fun _ _ => .leaf (.str s.toList)
  | _ =>
    if let some s := opt (α := String) j "num" then pure fun _ _ => .leaf (.num s.toList)
    else if let some s := opt (α := String) j "big" then pure fun _ _ => .leaf (.big s.toList)
    else if let some b := opt (α := Bool) j "bool" then pure fun _ _ => .leaf (.bool b)
    else if (member j "undefined").isSome then pure fun _ _ => .leaf .undef
    else if (member j "bad").isSome then pure fun _ _ => .leaf .fn
    else if (member j "count").isSome then pure fun _ n => .leaf (.num (toString n).toList)
    else if let some l := opt (α := List Json) j "arr" then do
      let vs ← vals l; pure fun t n => .arr (vs t n)
    else if let some l := opt (α := List Json) j "set" then do
      let vs ← vals l; pure fun t n => .set (vs t n)
    else if let some l := opt (α := List (String × Json)) j "obj" then do
      let vs ← vals (l.map (·.2)); pure fun t n => .obj ((l.map (·.1.toList)).zip (vs t n))
    else if let some l := opt (α := List (Json × Json)) j "map" then do
      let ks ← vals (l.map (·.1)); let vs ← vals (l.map (·.2)); pure fun t n => .map ((ks t n).zip (vs t n))
    else if let some d := opt (α := Nat) j "promise" then
      match member j "value" with
      | some v => do let v ← val v; pure fun t n => .promise (t + d) (some (v t n))
      | none => pure fun t _ => .promise (t + d) none
    else .error s!"unknown value {j.compress}"

/-- A function given to `hydratable`. -/
def fn (j : Json) : Except String (Fn Lbl Val String) := do
  let label ← j.getObjValAs? String "label"
  match opt (α := String) j "throws" with
  | some e => pure fun _ w => (.error e, w ++ [label])
  | none => do
    let v ← val (← j.getObjVal? "value")
    pure fun t w => (.ok (v t w.length), w ++ [label])

/-- A statement of a server program. -/
partial def stm (j : Json) : Except String (Stm Lbl Val String) := do
  let body (k : String) : Except String (List (Stm Lbl Val String)) := do
    (← j.getObjValAs? (List Json) k).mapM stm
  if let some k := opt (α := String) j "call" then
    pure (.call k (← fn (← j.getObjVal? "fn")) ((opt j "caught").getD false))
  else if let some d := opt (α := Nat) j "await" then pure (.await d)
  else if (member j "comp").isSome then pure (.comp (← body "comp"))
  else if (member j "fork").isSome then pure (.fork (← body "fork"))
  else if let some d := opt (α := Nat) j "react" then pure (.react d (← body "do"))
  else if (member j "render").isSome then pure (.render (← body "render"))
  else if let some r := opt (α := Nat) j "join" then pure (.join r)
  else if (member j "sync").isSome then pure (.syncRender (← body "sync"))
  else if let some g := opt (α := String) j "define" then pure (.define g (← body "do"))
  else if let some g := opt (α := String) j "invoke" then pure (.invoke g)
  else if let some e := opt (α := String) j "throw" then pure (.throw e)
  else .error s!"unknown statement {j.compress}"

/-- A statement of a client program. -/
partial def cstm (j : Json) : Except String (CStm Lbl Val String) := do
  let body (k : String) : Except String (List (CStm Lbl Val String)) := do
    (← j.getObjValAs? (List Json) k).mapM cstm
  if let some k := opt (α := String) j "call" then
    pure (.call k (← fn (← j.getObjVal? "fn")) ((opt j "caught").getD false))
  else if (member j "child").isSome then pure (.child (← body "child"))
  else if (member j "mount").isSome then pure (.mount (← body "mount"))
  else if (member j "hydrate").isSome then
    pure (.hydrate ((opt j "found").getD true) ((opt j "recover").getD true) ((opt j "mismatch").getD false)
      (← body "hydrate"))
  else if (member j "attempt").isSome then pure (.attempt (← body "attempt"))
  else if let some g := opt (α := String) j "define" then pure (.define g (← body "do"))
  else if let some g := opt (α := String) j "invoke" then pure (.invoke g)
  else if let some e := opt (α := String) j "throw" then pure (.throw e)
  else .error s!"unknown statement {j.compress}"

/-- A value; a promise has its value when `deep`. -/
partial def jvJ (deep : Bool) : JV Str Str → Json
  | .undef => Json.mkObj [("undefined", .bool true)]
  | .null => .null
  | .bool b => Json.mkObj [("bool", .bool b)]
  | .num n => Json.mkObj [("num", .str (String.ofList n))]
  | .big n => Json.mkObj [("big", .str (String.ofList n))]
  | .str s => .str (String.ofList s)
  | .arr xs => Json.mkObj [("arr", Json.arr (xs.map (jvJ deep)).toArray)]
  | .set xs => Json.mkObj [("set", Json.arr (xs.map (jvJ deep)).toArray)]
  | .obj ps => Json.mkObj [("obj", Json.arr (ps.map fun p => Json.arr #[.str (String.ofList p.1), jvJ deep p.2]).toArray)]
  | .map es => Json.mkObj [("map", Json.arr (es.map fun p => Json.arr #[jvJ deep p.1, jvJ deep p.2]).toArray)]
  | .promise _ out => Json.mkObj [("promise", match deep, out with
      | true, some v => jvJ deep v
      | _, _ => .bool true)]
  | _ => Json.mkObj [("other", .bool true)]

/-- An exception. -/
def errJ : Err String → Json
  | .svelte c => Json.mkObj [("code", .str c)]
  | .user (some e) => Json.mkObj [("user", .str e)]
  | .user none => Json.mkObj [("other", .bool true)]

/-- The lines of a call: the functions that it called, and its outcome. -/
def lines (deep : Bool) (key : String) (before after : Heap Lbl) (out : Except (Err String) Val) : List Json :=
  ((after.1.drop before.1.length).filter (· ≠ "")).map (fun l => Json.arr #["fn", .str l]) ++
    [match out with
      | .ok v => Json.arr #["value", .str key, jvJ deep (toJV v)]
      | .error e => Json.arr #["threw", .str key, errJ e]]

/-- The parameter of the machines. -/
def Z : TSer Val (SV Str Str) := tser strNum strBig

/-- The entries that running the script of a table makes available to the client. -/
def entries (y : Result Val (SV Str Str) String) : List (String × SV Str Str) :=
  Z.run (SvelteSSR.Hydratable.scriptText (Z.at y.contentAt) y.data.table)

/-- The result of the render `r`, with the number of its calls after its content was produced. -/
def resultJ (log : List (Event Lbl Val String)) (r : RId) (y : Result Val (SV Str Str) String) : Json :=
  Json.mkObj ([("at", toJson y.at_), ("contentAt", toJson y.contentAt), ("warnings", toJson y.warnings),
      ("late", toJson (callsOf r (log.drop y.contentCalls)).length)] ++
    match y.out with
    | .error e => [("error", errJ e)]
    | .ok _ => [("transferred", Json.arr ((entries y).map fun e =>
        Json.arr #[.str e.1, jvJ true (toJV (Z.deser e.2))]).toArray)])

/-- The subcommand's function. -/
def run (j : Json) : Except String Json := do
  let dev := (opt j "dev").getD false
  let prog ← (← j.getObjValAs? (List Json) "server").mapM stm
  let s := runN Z dev 5000 (init prog [])
  let client ← match opt (α := List Json) j "client" with
    | none => pure []
    | some cs => do
      let cprog ← cs.mapM cstm
      let tr := match (s.renders[0]?.bind (·.result)) with
        | some y => match y.out with
          | .ok _ => entries y
          | .error _ => []
        | none => []
      let c := crun Z dev 5000 (cinit cprog [] tr)
      pure [("client", Json.mkObj [
        ("log", Json.arr (c.log.flatMap fun e => lines true e.key e.before e.after e.out).toArray),
        ("warnings", toJson c.warnings), ("finished", .bool c.stack.isEmpty)])]
  pure (Json.mkObj ([
    ("log", Json.arr (s.log.flatMap fun e => lines false e.key e.before e.after e.out).toArray),
    ("renders", Json.arr (s.renders.zipIdx.map fun r => (r.1.result.map (resultJ s.log r.2)).getD .null).toArray),
    ("finished", .bool (s.stack.isEmpty && s.tasks.isEmpty))] ++ client))

/-- `hydratable` (sec-hydratable). -/
def hydratable : SvelteCore.Command :=
  { name := "hydratable",
    summary := "run programs with hydratable calls, concurrent renders, mount and hydrate (sec-hydratable)",
    run := run }

end SvelteSSR.Pkg18SsrHydration03.Cmd
