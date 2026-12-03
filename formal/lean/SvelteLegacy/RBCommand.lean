/-
  Annex D (SvelteLegacy, area "rb"): the subcommand `legacy-rb` of `svelte-model`
  (sec-annex-d-core-executable, sec-annex-d-legacy-rb). It runs `RBThis.run` with the this values
  of the specification after initialization (`specEx`).

  Input: { "dirs": [[[type, ent], ...], ...], "ops": [op, ...] } where `dirs[k]` are the `on:`
  directives of the element of instance `k + 1` in the template of instance `k` (ent: "fwd" or a
  function number), and op is { "on": [type, f] } (`I.$on`), { "off": [type, f] } (its remover),
  { "mountOn": [type, f] } or { "fire": [d, type] } (a dispatch from instance `d` after its
  initialization). Output: { "calls": [[f, this], ...] } with this "inst" or the number of the
  instance whose exports object it is.
-/
import Lean.Data.Json
import SvelteCore.Command
import SvelteLegacy.RBThis

namespace SvelteLegacy.RBCmd

open Lean SvelteLegacy.RBThis

def entOf (j : Json) : Except String Ent :=
  match j with
  | .str "fwd" => pure .fwd
  | _ => do return .fn (← j.getNat?)

def dirOf (j : Json) : Except String (String × Ent) := do
  match j with
  | .arr #[t, e] => return ((← t.getStr?), (← entOf e))
  | _ => throw "bad directive"

def opOf (j : Json) : Except String Op := do
  let pair (k : String) : Except String (String × Nat) := do
    match ← j.getObjVal? k with
    | .arr #[t, f] => return ((← t.getStr?), (← f.getNat?))
    | _ => throw "bad op"
  match j.getObjVal? "on", j.getObjVal? "off", j.getObjVal? "mountOn", j.getObjVal? "fire" with
  | .ok _, _, _, _ => do let (t, f) ← pair "on"; return .on t f
  | _, .ok _, _, _ => do let (t, f) ← pair "off"; return .off t f
  | _, _, .ok _, _ => do let (t, f) ← pair "mountOn"; return .mountOn t f
  | _, _, _, .ok (.arr #[d, t]) => return .fire (← d.getNat?) false (← t.getStr?)
  | _, _, _, _ => throw "unknown op"

def tvJ : TV → Json
  | .inst => Json.str "inst"
  | .exports k => Json.num (k : JsonNumber)
  | .null => Json.null
  | .undef => Json.str "undefined"

def run (j : Json) : Except String Json := do
  let dirsJ ← j.getObjValAs? (List Json) "dirs"
  let dirs ← dirsJ.mapM fun d => match d with
    | .arr a => a.toList.mapM dirOf
    | _ => throw "bad directives"
  let ch : Chain := { dirs := fun k => match k with
    | 0 => []
    | k + 1 => dirs.getD k [] }
  let ops ← (← j.getObjValAs? (List Json) "ops").mapM opOf
  let r := RBThis.run ch specEx [] ops
  return Json.mkObj [("calls", Json.arr (r.2.map fun c => Json.arr #[Json.num (c.1 : JsonNumber), tvJ c.2]).toArray)]

/-- The subcommand `legacy-rb` (sec-annex-d-legacy-rb). -/
def legacyRb : SvelteCore.Command :=
  { name := "legacy-rb",
    summary := "the this value of component event listeners along on: directives and I.$on (SvelteLegacy/RBThis.lean)",
    run := run }

end SvelteLegacy.RBCmd
