/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-08: the subcommand `spring-objects` of `svelte-model`
  (sec-annex-d-core-executable). It runs `construct` and `stepW`, the functions that the theorems are about.

  Input: a list of programs { "value": v, "options": o, "ops": [op, ...] }, as for `spring-class`, except for the values
    v   {"n": t} for a Number t, {"undef": true}, null, true, false, a string, {"other": ["function" | "symbol" | "bigint", text]},
        {"date": t, "id": n}, {"arr": [v, ...], "id": n}, {"obj": [[key, v], ...], "id": n}: an object that the program creates, with a number n
  Output for each program: "TypeError" if the constructor throws, or a list of [out, current, target, moves, proms] for the state after each
    operation. The values are as in the input; the "id" of an object is "u" and its number, or for one that a frame has created "m", the
    number of the frame, and its path.
-/
import SvelteStdlib.Pkg21StdlibMotion07Command
import SvelteStdlib.Pkg21StdlibMotion08

namespace SvelteStdlib
namespace Pkg21StdlibMotion08

open Lean
open Pkg21StdlibMotion01 (Dbl parseD Dbl.json)
open Pkg21StdlibMotion07 (Slot)

/-- A type of values that cannot be animated (sec-annex-d-core-executable). -/
def parseKind : String → Except String Kind
  | "function" => .ok .function
  | "symbol" => .ok .symbol
  | "bigint" => .ok .bigint
  | s => .error s!"no type: {s}"

/-- The JSON form of a type (sec-annex-d-core-executable). -/
def Kind.json : Kind → Json
  | .function => "function"
  | .symbol => "symbol"
  | .bigint => "bigint"

/-- A value of the input; the keys of an object have to be distinct (sec-annex-d-core-executable). -/
partial def parseRef (j : Json) : Except String Ref :=
  match j with
  | .null => .ok .null
  | .bool b => .ok (.bool b)
  | .str s => .ok (.str s)
  | j => do
    if let .ok n := j.getObjVal? "n" then return .num (← parseD n)
    if let .ok _ := j.getObjVal? "undef" then return .undef
    if let .ok o := j.getObjVal? "other" then return .other (← parseKind (← (← o.getArrVal? 0).getStr?)) (← (← o.getArrVal? 1).getStr?)
    let id := Id.user (← j.getObjValAs? Nat "id")
    if let .ok t := j.getObjVal? "date" then return .date id (← parseD t)
    if let .ok (.arr xs) := j.getObjVal? "arr" then return .arr id (← xs.toList.mapM parseRef)
    if let .ok (.arr kvs) := j.getObjVal? "obj" then
      let kvs ← kvs.toList.mapM fun p => do return (← (← p.getArrVal? 0).getStr?, ← parseRef (← p.getArrVal? 1))
      if (kvs.map (·.1)).eraseDups.length ≠ kvs.length then throw "a key occurs twice"
      return .obj id kvs
    throw s!"no value: {j.compress}"

/-- A key of a path (sec-annex-d-core-executable). -/
def Key.text : Key → String
  | .idx i => toString i
  | .key k => k

/-- An identity (sec-annex-d-core-executable). -/
def Id.json : Id → Json
  | .user n => s!"u{n}"
  | .made f p => "/".intercalate (s!"m{f}" :: p.map Key.text)

/-- The JSON form of a value (sec-annex-d-core-executable). -/
partial def Ref.json : Ref → Json
  | .undef => Json.mkObj [("undef", true)]
  | .null => .null
  | .bool b => .bool b
  | .num x => Json.mkObj [("n", x.json)]
  | .str s => .str s
  | .other k s => Json.mkObj [("other", .arr #[k.json, .str s])]
  | .date i t => Json.mkObj [("date", t.json), ("id", i.json)]
  | .arr i xs => Json.mkObj [("arr", .arr (xs.map Ref.json).toArray), ("id", i.json)]
  | .obj i kvs => Json.mkObj [("obj", .arr (kvs.map fun p => .arr #[.str p.1, p.2.json]).toArray), ("id", i.json)]

/-- An operation of the input (sec-annex-d-core-executable). -/
def parseOp (j : Json) : Except String Op := do
  match (← j.getArr?).toList with
  | .str "set" :: t :: v :: o => return .set (← parseD t) (← parseRef v) (← Pkg21StdlibMotion07.parseArg o.head?)
  | [.str "assign", .str a, t, v] => return .assign (← Pkg21StdlibMotion07.parseSlot a) (← parseD t) (← parseRef v)
  | [.str "frame", t] => return .frame (← parseD t)
  | [.str "micro"] => return .micro
  | _ => .error s!"no operation: {j.compress}"

/-- The result of an operation (sec-annex-d-core-executable). -/
def Out.json : Out → Json
  | .ref v => v.json
  | .plain o => o.json

/-- The entries of the log (sec-annex-d-core-executable). -/
def logOf (w : W) : List Op → List Json
  | [] => []
  | op :: ops =>
    let r := stepW Pkg21StdlibMotion07.tableJs w op
    .arr #[r.2.json, r.1.cur.json, r.1.tgt.json, r.1.moving, .arr (r.1.proms.map Pkg21StdlibMotion07.PState.json).toArray] :: logOf r.1 ops

/-- One program of the subcommand `spring-objects` (sec-annex-d-core-executable). -/
def springObjects (j : Json) : Except String Json := do
  let v ← parseRef (← j.getObjVal? "value")
  let o ← Pkg21StdlibMotion07.parseArg (j.getObjVal? "options").toOption
  let ops ← (← j.getObjValAs? (List Json) "ops").mapM parseOp
  match construct v o with
  | none => return "TypeError"
  | some w => return .arr (logOf w ops).toArray

/-- The subcommands of `svelte-model` of this work package (sec-annex-d-core-executable). -/
def commands : List SvelteCore.Command :=
  [{ name := "spring-objects", summary := "programs over one Spring with Dates, Arrays, objects and values that cannot be animated, with the identity of the objects",
     run := fun j => do return .arr (← (← j.getArr?).mapM springObjects) }]

end Pkg21StdlibMotion08
end SvelteStdlib
