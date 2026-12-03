/-
  Annex D (SvelteLegacy, area "ext"): the subcommand `legacy-ext` of `svelte-model`
  (sec-annex-d-core-executable, sec-annex-d-legacy-ext). The input is an object whose `kind`
  selects the model:

  - `depth`: { x0, y0, cap: n | null, limit } → { error, x, y, rounds }: the first flush after
    `mount` of two legacy instances A and B whose `afterUpdate` callbacks write each other's store
    (SvelteLegacy/ExtDepth.lean, `capBody`), with the round limit `limit` (`flushD`): whether it
    throws `effect_update_depth_exceeded`, and otherwise the values of the two sources and the
    number of batches it ran.
-/
import SvelteCore.Command
import SvelteLegacy.ExtDepth

namespace SvelteLegacy.ExtCmd

open Lean SvelteLegacy.LegacyFull

/-- The number of batches of a flush that ran without reaching the limit. -/
def rounds (body : Nat → (Bool → Option Nat) → List (Bool × Nat)) :
    Nat → LState Bool Nat → Nat → Nat
  | 0, _, n => n
  | f + 1, st, n => if pending Ext.cyc st then rounds body f (batch Ext.cyc body st) (n + 1) else n

def depth (j : Json) : Except String Json := do
  let x0 ← j.getObjValAs? Nat "x0"
  let y0 ← j.getObjValAs? Nat "y0"
  let limit ← j.getObjValAs? Nat "limit"
  let cap : Option Nat := match j.getObjValAs? Nat "cap" with | .ok n => some n | .error _ => none
  let env : Bool → Option Nat := fun s => if s then some y0 else some x0
  let body := Ext.capBody cap
  let st := creation Ext.cyc body (start env)
  match Ext.flushD Ext.cyc body limit st with
  | .error e => return Json.mkObj [("error", Json.str e)]
  | .ok st' =>
    return Json.mkObj [("error", Json.null), ("x", toJson (st'.env false)), ("y", toJson (st'.env true)),
      ("rounds", toJson (rounds body limit st 0))]

def extCmd (j : Json) : Except String Json := do
  match ← j.getObjValAs? String "kind" with
  | "depth" => depth j
  | k => throw s!"unknown kind {k}"

/-- The subcommand `legacy-ext` (sec-annex-d-legacy-ext). -/
def legacyExt : SvelteCore.Command :=
  { name := "legacy-ext",
    summary := "the models of SvelteLegacy/Ext*.lean: flushes whose afterUpdate callbacks keep invalidating each other",
    run := extCmd }

end SvelteLegacy.ExtCmd
