/-
  Annex D.1, package 00-front-35: the subcommand `js-schedule` of `svelte-model` (sec-annex-d-core-executable).

  It runs a component with the values of ECMAScript through `runNet`, the function of `js_shows`: a script, blocks, texts and user effects in tree order, and event handlers, each followed by a flush. The log shows in which order
  blocks run again after the writes of a user effect (sec-runeagerblocks), and which effects run in which batch.

  Input (JSON): that of `js-values` (`Pkg00Front30Command.lean`), where a kind in `watch` is "text", "if", "key" or "effect".
  Output: {"server": [...], "steps": [{"log": [...], "out": [...]}...]}, for the first flush and after each handler, or {"error": ...}. `out` has the text, whether an `{#if}` shows its content, and null for a `{#key}` block.
-/
import SvelteReactivity.Pkg00Front35Js
import SvelteReactivity.Pkg00Front30Command

namespace SvelteReactivity.Pkg00Front35.Cmd

open Lean SvelteReactivity.StateExt SvelteReactivity.Pkg00Front30 SvelteReactivity.Pkg00Front30.Cmd

/-- The kind of an entry of `watch`. -/
def kindOf (s : String) : Kind := if s = "effect" then .user else if s = "text" then .tpl else .blk

/-- What a part shows. -/
def shown (kind : String) : Option (Except (Option XV) Out) → Json
  | some (.ok (.text s)) => .str s
  | some (.ok (.val v)) => if kind = "if" then .bool (truthyV v) else .null
  | _ => .null

/-- An evaluation that did not give a value. -/
def failed (N : Net (SV Prim) (Except (Option XV) Out) Nat) : Option String :=
  if N.S.stuck then some "a derived reads itself" else match alarm N.fx with
    | some (_, some _) => some "an exception"
    | some (_, none) => some "ban"
    | none => if N.fx.any fun f => match f.val with | some (.error _) => true | _ => false then some "an exception" else none

/-- The subcommand (sec-annex-d-core-executable). -/
def runJson (j : Json) : Except String Json := do
  let C := progOf j
  let hH := host_ok j
  let K := jsVals C hH
  let kinds := (arrOf (field j "watch")).map strOf
  let r := script C hH deep (exOf (field j "script"))
  let v ← got r.2.1
  let fs := match v with
    | .ho a => match (memOf r.1).objs[a]? with | some (.ord _ ps _) => ps.map (·.2) | _ => []
    | _ => []
  let ps : List (Kind × Ex × Scope) := (kinds.zip fs).map fun q => (kindOf q.1, callEx q.2)
  let hs := fs.drop kinds.length
  let acts ← (arrOf (field j "acts")).mapM fun a => match hs[natOf a]? with
    | some f => pure (callEx f)
    | none => throw "no such handler"
  let outs := fun (N : Net (SV Prim) (Except (Option XV) Out) Nat) => Json.arr (((kinds.zip N.fx).filter (·.1 != "effect")).map fun q => shown q.1 q.2.val).toArray
  let N0 := mount K deep (partsOf C ps) r.1
  if let some e := failed N0 then throw e
  let (steps, _, _) ← (List.range (acts.length + 1)).foldlM (init := (([] : List Json), 0, r.1)) fun acc i => do
    -- the handler of this step gives a value
    if i > 0 then
      if let some q := acts[i - 1]? then
        let _ ← got (run K deep (handP C q) acc.2.2).2.1
    let x := runNet K deep 100 (partsOf C ps) ((acts.take i).map (handP C)) r.1
    if let some e := failed x.1 then throw e
    if !x.2 then throw "effect_update_depth_exceeded"
    let log := (memOf x.1.S).log
    pure (acc.1 ++ [Json.mkObj [("log", .arr ((log.drop acc.2.1).map .str).toArray), ("out", outs x.1)]], log.length, x.1.S)
  pure (Json.mkObj [("server", outs N0), ("steps", .arr steps.toArray)])

/-- The commands of the package (sec-annex-d-core-executable). -/
def commands : List SvelteCore.Command :=
  [{ name := "js-schedule",
     summary := "run blocks, texts and user effects with ECMAScript values in batches, with the [[Reactions]] of the signals and eager blocks (Annex D.1, package 00-front-35)",
     run := runJson }]

end SvelteReactivity.Pkg00Front35.Cmd
