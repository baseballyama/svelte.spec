/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-10: the subcommand `tween-interpolate` of `svelte-model`
  (sec-annex-d-core-executable). It runs `construct`, `set` and `runFrame` with `callback`, and through it `getInterpolator` and
  `call`, the functions that the theorems are about.

  A value v is {"n": t} for a Number t (as in `easing-double`), {"undef": true}, null, true, false, a string, {"big": digits}, {"sym": i}, {"fn": i}, or
    {"obj": [[key, v], ...], "rest": [[key, v], ...], "id": i, "len": n | "date": t}, an object with the identity i, the own enumerable
    properties "obj" and the other properties "rest" that Get finds; a key is an array index or a string. In an output, "made" instead
    of "id" is the number of an object that an interpolator made.
  Input: { "value": v, "ops": [op, ...] } with the op ["set", now, v, delay, duration, easing] or ["frame", now]
    Output: { "log": [{"current": v, "target": v}, ...] } after each operation; the entry is "throws", and the last one, for a frame in which a
    callback throws.
  A list of inputs gives the list of outputs.
-/
import SvelteStdlib.Pkg21StdlibMotion07Command
import SvelteStdlib.Pkg21StdlibMotion10

namespace SvelteStdlib
namespace Pkg21StdlibMotion10

open Lean Motion Pkg21StdlibMotion01
open Pkg21StdlibMotion09 (runFrame)

/-- A property key of the input (sec-annex-d-core-executable). -/
def parseKey (j : Json) : Except String Key :=
  match j with
  | .str s => .ok (.name s)
  | j => do return .idx (← j.getNat?)

/-- A value of the input (sec-annex-d-core-executable). -/
partial def parseV (j : Json) : Except String V :=
  match j with
  | .null => .ok .null
  | .bool b => .ok (.bool b)
  | .str s => .ok (.str s)
  | j =>
    let props (k : String) : Except String (List (Key × V)) := do
      match j.getObjVal? k with
      | .error _ => return []
      | .ok ps => (← ps.getArr?).toList.mapM fun p => do return (← parseKey (← p.getArrVal? 0), ← parseV (← p.getArrVal? 1))
    if let .ok n := j.getObjVal? "n" then return .num (← parseD n)
    else if let .ok s := j.getObjValAs? String "big" then
      match s.toInt? with | some n => .ok (.big n) | none => .error s!"no BigInt: {s}"
    else if let .ok i := j.getObjValAs? Nat "sym" then .ok (.sym i)
    else if let .ok i := j.getObjValAs? Nat "fn" then .ok (.fn i)
    else if let .ok _ := j.getObjVal? "undef" then .ok .undef
    else if let .ok id := j.getObjValAs? Nat "id" then do
      let own ← props "obj"
      let rest ← props "rest"
      let kind : Kind ← match j.getObjVal? "len", j.getObjVal? "date" with
        | .ok n, _ => pure (.arr (← n.getNat?))
        | _, .ok t => pure (.date (← parseD t))
        | _, _ => pure .plain
      return .obj (.user id) kind own rest
    else .error s!"no value: {j.compress}"

/-- A value of the input, with distinct keys in every object, as `interpolate_throws` assumes. (sec-annex-d-core-executable) -/
def parseDistinct (j : Json) : Except String V := do
  let v ← parseV j
  if v.distinct then return v else throw s!"a key occurs twice: {j.compress}"

/-- The JSON form of a key (sec-annex-d-core-executable). -/
def Key.json : Key → Json
  | .idx i => i
  | .name s => s

/-- The JSON form of a value (sec-annex-d-core-executable). -/
partial def V.json : V → Json
  | .undef => Json.mkObj [("undef", true)]
  | .null => .null
  | .bool b => .bool b
  | .num x => Json.mkObj [("n", x.json)]
  | .str s => .str s
  | .big n => Json.mkObj [("big", toString n)]
  | .sym i => Json.mkObj [("sym", i)]
  | .fn i => Json.mkObj [("fn", i)]
  | .obj id k own _ =>
    Json.mkObj <| [("obj", .arr (own.map fun p => .arr #[p.1.json, p.2.json]).toArray),
      match id with | .user i => ("id", (i : Json)) | .made i => ("made", (i : Json))] ++
      match k with | .plain => [] | .arr n => [("len", (n : Json))] | .date t => [("date", t.json)]

/-- The easing functions of the tests, by name; the generator has their source text (sec-tween-options). -/
def easing : String → Except String (Dbl → Dbl)
  | "linear" => .ok id
  | "twice" => .ok fun t => (litD 2 0).mul t
  | "invert" => .ok fun t => (litD 1 0).sub t
  | s => .error s!"no easing: {s}"

/-- The entries of the log of a program (sec-annex-d-core-executable). -/
def entries (w : St) : List Json → Except String (List Json)
  | [] => .ok []
  | j :: js => do
    let w' ← match (← j.getArr?).toList with
      | [.str "set", t, v, d, dur, .str e] =>
        pure (some (set w (← parseD t) (← parseDistinct v) ⟨← parseD d, ← parseD dur, ← easing e⟩))
      | [.str "frame", t] => pure (runFrame callback (← parseD t) (List.range w.tasks.length) w)
      | _ => throw s!"no operation: {j.compress}"
    match w' with
    | none => return ["throws"]
    | some w' => return Json.mkObj [("current", w'.obj.cur.json), ("target", w'.obj.tgt.json)] :: (← entries w' js)

/-- One program of the subcommand `tween-interpolate` (sec-annex-d-core-executable). -/
def program (j : Json) : Except String Json := do
  let w := construct (← parseDistinct (← j.getObjVal? "value"))
  return Json.mkObj [("log", .arr (← entries w (← j.getObjValAs? (List Json) "ops")).toArray)]

/-- The subcommands of `svelte-model` of this work package (sec-annex-d-core-executable). -/
def commands : List SvelteCore.Command :=
  [{ name := "tween-interpolate", summary := "programs over one Tween that uses GetInterpolator, on values with identity in IEEE 754 double arithmetic",
     run := fun j => match j with
       | .arr js => return .arr (← js.mapM program)
       | j => program j }]

end Pkg21StdlibMotion10
end SvelteStdlib
