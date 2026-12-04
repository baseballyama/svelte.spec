/-
  Annex D (SvelteLegacy, area "r1920b"): the subcommand `legacy-r1920b` of `svelte-model`
  (sec-annex-d-core-executable, sec-annex-d-legacy-r1920b). The input is an object whose `kind`
  selects the model:

  - `ring`: { n, x0: [..n values], cap: c | null, limit } → { error } or { error: null, values,
    rounds }: the first flush after `mount` of `n` legacy instances whose `afterUpdate` callbacks
    write the next instance's store (SvelteLegacy/R1920BRing.lean, `ringBody`), with the round
    limit `limit` (`flushD`).
  - `run`: { init: [values of the sources], entries: [{ kind: "script" | "pre" | "render" | "user",
    reads: [s..], run: bool, writes: [{ to, from: [k..], add, mod }] }], handlers: [[write..]],
    clicks: [h..], fuel } → { mount, clicks: [...] }: the machine with `run` entries
    (SvelteLegacy/R1920BRun.lean, `creationX`, `flushX`, `external`). A write of an entry sets
    source `to` to (the sum of the values that the entry read at the positions `from` of its reads,
    plus `add`) modulo `mod`; a write of a handler uses the sources `from` themselves, with the
    values the earlier writes of the handler gave them. Each observation has the runs since the
    previous one (`runs`: [entry, [values read]]), the entries whose run emitted
    `legacy_recursive_reactive_block` (`warns`), the values of the sources and whether the flush
    stopped with dirty entries (`pending`).
-/
import Lean.Data.Json
import SvelteCore.Command
import SvelteLegacy.R1920BRing
import SvelteLegacy.R1920BRun

namespace SvelteLegacy.R1920BCmd

open Lean SvelteLegacy.LegacyFull SvelteLegacy.LegacyFull.R1920B

def natList (j : Json) (k : String) : Except String (List Nat) := j.getObjValAs? (List Nat) k

/-- The number of batches of a flush that ran without reaching the limit. -/
def rounds (n : Nat) (body : Nat → (Nat → Option Nat) → List (Nat × Nat)) :
    Nat → LState Nat Nat → Nat → Nat
  | 0, _, k => k
  | f + 1, st, k => if pending (ring n) st then rounds n body f (batch (ring n) body st) (k + 1) else k

def ringCmd (j : Json) : Except String Json := do
  let n ← j.getObjValAs? Nat "n"
  let x0 ← natList j "x0"
  let limit ← j.getObjValAs? Nat "limit"
  let cap : Option Nat := match j.getObjValAs? Nat "cap" with | .ok c => some c | .error _ => none
  let env : Nat → Option Nat := fun s => if s < n then some (x0.getD s 0) else none
  let body := ringBody n cap
  let st := creation (ring n) body (start env)
  match Ext.flushD (ring n) body limit st with
  | .error e => return Json.mkObj [("error", Json.str e)]
  | .ok st' =>
    return Json.mkObj [("error", Json.null),
      ("values", toJson ((List.range n).map fun s => (st'.env s).getD 0)),
      ("rounds", toJson (rounds n body limit st 0))]

/-- A write of the tiny language of the command. -/
structure W where
  to : Nat
  frm : List Nat
  add : Nat
  md : Nat

def wOf (j : Json) : Except String W := do
  return { to := ← j.getObjValAs? Nat "to", frm := ← natList j "from",
           add := ← j.getObjValAs? Nat "add", md := ← j.getObjValAs? Nat "mod" }

def kindOf : String → Except String EKind
  | "script" => pure .script
  | "pre" => pure .pre
  | "render" => pure .render
  | "user" => pure .user
  | k => throw s!"unknown entry kind {k}"

structure Ent where
  eff : Eff Nat
  run : Bool
  writes : List W

def entOf (j : Json) : Except String Ent := do
  let kind ← kindOf (← j.getObjValAs? String "kind")
  let reads ← natList j "reads"
  let run := (j.getObjValAs? Bool "run").toOption.getD false
  let writes ← ((j.getObjValAs? (List Json) "writes").toOption.getD []).mapM wOf
  return { eff := ⟨kind, reads⟩, run, writes }

/-- The value of an entry's write from the values it read. -/
def wVal (reads : List Nat) (env : Nat → Option Nat) (w : W) : Nat :=
  ((w.frm.map fun k => (env (reads.getD k 0)).getD 0).foldl (· + ·) 0 + w.add) % (max w.md 1)

/-- The writes of a handler, each from the values that the earlier ones gave. -/
def hWrites : List W → (Nat → Option Nat) → List (Nat × Nat)
  | [], _ => []
  | w :: ws, env =>
    let v := ((w.frm.map fun s => (env s).getD 0).foldl (· + ·) 0 + w.add) % (max w.md 1)
    (w.to, v) :: hWrites ws (fun s => if s = w.to then some v else env s)

def obs (k : Nat) (p0 p : LState Nat Nat × List Nat) : Json :=
  let runs := (p.1.trace.drop p0.1.trace.length).zip (p.1.seen.drop p0.1.seen.length)
  Json.mkObj [
    ("runs", Json.arr (runs.map fun (i, vs) =>
      Json.arr #[toJson i, toJson (vs.map fun v => v.getD 0)]).toArray),
    ("warns", toJson (p.2.drop p0.2.length)),
    ("values", toJson ((List.range k).map fun s => (p.1.env s).getD 0))]

def runCmd (j : Json) : Except String Json := do
  let init ← natList j "init"
  let ents ← (← j.getObjValAs? (List Json) "entries").mapM entOf
  let handlers ← (← j.getObjValAs? (List (List Json)) "handlers").mapM (·.mapM wOf)
  let clicks ← natList j "clicks"
  let fuel := (j.getObjValAs? Nat "fuel").toOption.getD 100
  let k := init.length
  let effs := ents.map (·.eff)
  let body : Nat → (Nat → Option Nat) → List (Nat × Nat) := fun i env =>
    match ents[i]? with
    | some e => e.writes.map fun w => (w.to, wVal e.eff.reads env w)
    | none => []
  let isRun : Nat → Bool := fun i => (ents[i]?.map (·.run)).getD false
  let env : Nat → Option Nat := fun s => if s < k then some (init.getD s 0) else none
  let p0 : LState Nat Nat × List Nat := (start env, [])
  let pc := creationX effs body isRun p0
  let pm := flushX effs body isRun fuel pc
  let mount := obs k p0 pm
  let mount := mount.setObjVal! "pending" (toJson (pending effs pm.1))
  let (_, steps) := clicks.foldl (fun (acc : (LState Nat Nat × List Nat) × List Json) h =>
    let (p, out) := acc
    let ws := hWrites (handlers.getD h []) p.1.env
    let p1 : LState Nat Nat × List Nat := (external effs ws p.1, p.2)
    let p2 := flushX effs body isRun fuel p1
    (p2, out ++ [(obs k p p2).setObjVal! "pending" (toJson (pending effs p2.1))])) (pm, [])
  return Json.mkObj [("mount", mount), ("clicks", Json.arr steps.toArray)]

def cmd (j : Json) : Except String Json := do
  match ← j.getObjValAs? String "kind" with
  | "ring" => ringCmd j
  | "run" => runCmd j
  | k => throw s!"unknown kind {k}"

/-- The subcommand `legacy-r1920b` (sec-annex-d-legacy-r1920b). -/
def legacyR1920b : SvelteCore.Command :=
  { name := "legacy-r1920b",
    summary := "the models of SvelteLegacy/R1920B*.lean: cycles of afterUpdate callbacks and run of svelte/legacy",
    run := cmd }

end SvelteLegacy.R1920BCmd
