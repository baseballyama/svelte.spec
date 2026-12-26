/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-09: the subcommand `tween-class` of `svelte-model`
  (sec-annex-d-core-executable). It runs `construct` and `step`, the functions that the theorems are about.

  Input: { "value": v, "options": o, "ops": [op, ...], "reverse": b } with
    v   {"n": t} for a Number t (as in `easing-double`), {"undef": true}, null, true, false, a string, {"fn": name},
        {"date": t, "id": i}, {"arr": [v, ...], "id": i}, {"obj": [[key, v], ...], "id": i}, with the identity i of the object
    o   a list [[key, w], ...] of properties, w being {"n": t}, {"undef": true}, null or {"fn": name}, a function of `userFn`
    op  ["set", now, v, o], ["assign", property, now, v], ["read", property], ["defaults", o], ["frame", now]
    reverse   whether the callbacks of a frame run in the reverse of the creation order
  Output: { "log": [entry, ...] } with the entry
    { "out": null | {"promise": d} | {"value": v} | "TypeError", "current": v, "target": v, "active": [i, ...], "proms": [state, ...],
      "calls": [[role, name, task, argument, ...], ...] } for the state after each operation, "calls" being the functions of the options that the
    operation called; or "throws" as the last entry, for a frame in which a callback throws.
  The input "accessors" gives the table `accessor`: [[property, whether it has a setter], ...].
-/
import SvelteStdlib.Pkg21StdlibMotion07Command
import SvelteStdlib.Pkg21StdlibMotion09Options

namespace SvelteStdlib
namespace Pkg21StdlibMotion09

open Lean Motion Pkg21StdlibMotion01
open Pkg21StdlibMotion07 (PState)

/-- A value of the input (sec-annex-d-core-executable). -/
partial def parseVal (j : Json) : Except String Val :=
  let id := (j.getObjValAs? Nat "id").toOption.getD 0
  match j with
  | .null => .ok .null
  | .bool b => .ok (.bool b)
  | .str s => .ok (.str s)
  | j =>
    if let .ok n := j.getObjVal? "n" then return .num (← parseD n)
    else if let .ok n := j.getObjVal? "date" then return .date id (← parseD n)
    else if let .ok (.str s) := j.getObjVal? "fn" then return .fn s
    else if let .ok (.arr xs) := j.getObjVal? "arr" then return .arr id (← xs.toList.mapM parseVal)
    else if let .ok (.arr kvs) := j.getObjVal? "obj" then
      return .obj id (← kvs.toList.mapM fun p => do return (← (← p.getArrVal? 0).getStr?, ← parseVal (← p.getArrVal? 1)))
    else if let .ok _ := j.getObjVal? "undef" then .ok .undef
    else .error s!"no value: {j.compress}"

/-- The JSON form of a value (sec-annex-d-core-executable). -/
partial def Val.json : Val → Json
  | .undef => Json.mkObj [("undef", true)]
  | .null => .null
  | .bool b => .bool b
  | .num x => Json.mkObj [("n", x.json)]
  | .str s => .str s
  | .fn s => Json.mkObj [("fn", s)]
  | .date i t => Json.mkObj [("date", t.json), ("id", i)]
  | .arr i xs => Json.mkObj [("arr", .arr (xs.map Val.json).toArray), ("id", i)]
  | .obj i kvs => Json.mkObj [("obj", .arr (kvs.map fun p => .arr #[.str p.1, p.2.json]).toArray), ("id", i)]

/-- ToNumber of a value of the tests, which use Numbers only where it matters. (sec-annex-d-stdlib-javascript) -/
def Val.toD : Val → Dbl
  | .num x => x
  | _ => .nan

/-- The functions that the generated tests use as options, by name; the generator has their source text. (sec-tween-options) -/
def userFn (name : String) : Option Fn :=
  let f : Fn := ⟨name, fun _ _ => none, fun _ => none, fun _ _ => none⟩
  match name with
  -- durations: (a, b) => Math.abs(b - a), () => 50, () => 0
  | "distance" => some { f with dur := fun a b => some (b.toD.sub a.toD).abs }
  | "fifty" => some { f with dur := fun _ _ => some (litD 50 0) }
  | "zero" => some { f with dur := fun _ _ => some (litD 0 0) }
  -- easings: (t) => t * t, (t) => 1 - t, (t) => 2 * t
  | "square" => some { f with ease := fun t => some (t.mul t) }
  | "invert" => some { f with ease := fun t => some ((litD 1 0).sub t) }
  | "twice" => some { f with ease := fun t => some ((litD 2 0).mul t) }
  -- interpolate functions: (a, b) => (t) => [a, b, t], (a, b) => (t) => (t < 0.5 ? a : b)
  | "triple" => some { f with ip := fun a b => some fun t => some (.arr 0 [a, b, .num t]) }
  | "half" => some { f with ip := fun a b => some fun t => some (if t.lt (litD 5 1) then a else b) }
  | _ => none

/-- The value of an option (sec-annex-d-core-executable). -/
def parseOVal (j : Json) : Except String OVal :=
  match j with
  | .null => .ok .null
  | j =>
    if let .ok n := j.getObjVal? "n" then return .num (← parseD n)
    else if let .ok (.str s) := j.getObjVal? "fn" then
      match userFn s with
      | some f => .ok (.fn f)
      | none => .error s!"no function: {s}"
    else if let .ok _ := j.getObjVal? "undef" then .ok .undef
    else .error s!"no option: {j.compress}"

/-- An options object (sec-annex-d-core-executable). -/
def parseProps (j : Json) : Except String Props := do
  (← j.getArr?).toList.mapM fun p => do return (← (← p.getArrVal? 0).getStr?, ← parseOVal (← p.getArrVal? 1))

/-- A property (sec-tween-accessors). -/
def parseSlot : String → Except String Slot
  | "current" => .ok .current
  | "target" => .ok .target
  | s => .error s!"no property: {s}"

/-- An operation of the input, for a state with `n` frame tasks (sec-annex-d-core-executable). -/
def parseOp (reverse : Bool) (n : Nat) (j : Json) : Except String Op := do
  match (← j.getArr?).toList with
  | [.str "set", t, v, o] => return .set (← parseD t) (← parseVal v) (← parseProps o)
  | [.str "assign", .str a, t, v] => return .assign (← parseSlot a) (← parseD t) (← parseVal v)
  | [.str "read", .str a] => return .read (← parseSlot a)
  | [.str "defaults", o] => return .defaults (← parseProps o)
  | [.str "frame", t] => return .frame (← parseD t) (if reverse then (List.range n).reverse else List.range n)
  | _ => .error s!"no operation: {j.compress}"

/-- The result of an operation (sec-annex-d-core-executable). -/
def Out.json : Out → Json
  | .none => .null
  | .promise d => Json.mkObj [("promise", d)]
  | .value v => Json.mkObj [("value", v.json)]
  | .typeError => "TypeError"

/-- A call of a function of the options (sec-annex-d-core-executable). -/
def Call.json : Call → Json
  | .interpolate i f a b => .arr #["interpolate", f, i, a.json, b.json]
  | .duration i f a b => .arr #["duration", f, i, a.json, b.json]
  | .easing i f t => .arr #["easing", f, i, t.json]
  | .interpolator i f t => .arr #["interpolator", f, i, t.json]

/-- The entries of the log (sec-annex-d-core-executable). -/
def entries (reverse : Bool) (w : St) : List Json → Except String (List Json)
  | [] => .ok []
  | j :: js => do
    let op ← parseOp reverse w.tasks.length j
    match step w op with
    | none => return ["throws"]
    | some (w', x) =>
      return Json.mkObj [("out", x.json), ("current", (read w' .current).json), ("target", (read w' .target).json), ("active", toJson w'.obj.mine),
        ("proms", .arr ((List.range w'.obj.proms.length).map fun d =>
          match promise w' d with | some s => s.json | none => Json.null).toArray),
        ("calls", .arr ((w'.obj.log.drop w.obj.log.length).map Call.json).toArray)] :: (← entries reverse w' js)

/-- The subcommand `tween-class` for one program (sec-annex-d-core-executable). -/
def tweenClass (j : Json) : Except String Json := do
  let v ← parseVal (← j.getObjVal? "value")
  let o ← parseProps (← j.getObjVal? "options")
  let reverse := (j.getObjValAs? Bool "reverse").toOption.getD false
  return Json.mkObj [("log", .arr (← entries reverse (construct v o) (← j.getObjValAs? (List Json) "ops")).toArray)]

/-- The table of sec-tween-accessors: the properties, and whether they have a setter. -/
def accessorTable : Json :=
  .arr <| #[("current", Slot.current), ("target", .target)].map fun p => .arr #[.str p.1, .bool (accessor p.2).set.isSome]

/-- A list of programs, or the table of the accessors (sec-annex-d-core-executable). -/
def tweenClasses (j : Json) : Except String Json :=
  match j with
  | .arr js => return .arr (← js.mapM tweenClass)
  | .str "accessors" => return accessorTable
  | j => tweenClass j

/-- The subcommands of `svelte-model` of this work package (sec-annex-d-core-executable). -/
def commands : List SvelteCore.Command :=
  [{ name := "tween-class", summary := "programs over one Tween in IEEE 754 double arithmetic: options objects, accessors, set, animation frames, promises and calls",
     run := tweenClasses }]

end Pkg21StdlibMotion09
end SvelteStdlib
