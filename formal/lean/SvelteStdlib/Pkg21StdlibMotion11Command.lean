/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-11: the subcommands `spring-store` and `tweened-store` of `svelte-model`
  (sec-annex-d-core-executable). They run `construct` and `step` of the two models, the functions that the theorems are about.

  Input of `spring-store`: { "value": v, "options": o, "ops": [op, ...] }, or a list of these, with the values v of `spring-class` and
    o   a list [[key, v], ...] of properties
    op  ["set", now, v, o], ["update", now, fn, o], ["read", property], ["assign", property, v], ["subscribe"], ["unsubscribe", h],
        ["frame", now], ["micro"], where fn is the name of a function of `updates`
  Output: { "log": [entry, ...] } with the entry
    { "out": null | {"promise": d} | {"value": v} | {"subscriber": h} | "threw", "store": v, "moving": b, "stopping": b, "proms": [state, ...],
      "got": [[v, ...], ...], "asked": [[v, v], ...] } for the state after each operation: "store" is the value of the store, "got" has for
    every subscriber the values that it got in the operation, and "asked" the calls of the function given to `update`; or "throws" as the
    last entry, for a frame that throws.
  `tweened-store` has the values and options of `tween-class`, with its "reverse", and the operations ["set", now, v, o], ["update", now, fn, o],
    ["defaults", o], ["subscribe"], ["unsubscribe", h], ["frame", now]. Its entries have "active" and "calls" as in `tween-class`, not
    "moving" and "stopping".
-/
import SvelteStdlib.Pkg21StdlibMotion09Command
import SvelteStdlib.Pkg21StdlibMotion11Frames
import SvelteStdlib.Pkg21StdlibMotion11TweenedReqs

namespace SvelteStdlib
namespace Pkg21StdlibMotion11

open Lean Motion Pkg21StdlibMotion01
open Pkg21StdlibMotion07 (Val)

/-- The functions that the generated tests give to `update`, on Numbers, by name: `(t, v) => t + v`, `(t, v) => 2 * t - v`, and one that throws.
    (sec-legacy-spring) -/
def updates (name : String) (t v : Dbl) : Except String (Option Dbl) :=
  match name with
  | "sum" => .ok (some (t.add v))
  | "past" => .ok (some (((litD 2 0).mul t).sub v))
  | "throw" => .ok none
  | s => .error s!"no function: {s}"

/-- What the subscribers got after the log `o`, by subscriber. (sec-annex-d-core-executable) -/
def gotSince {V : Type} (json : V → Json) (o o' : Out V) : Json :=
  .arr ((List.range o'.count).map fun h => .arr (((o'.got h).drop (o.got h).length).map json).toArray).toArray

namespace Command

/-- An options object (sec-annex-d-core-executable). -/
def parseProps (j : Json) : Except String Props := do
  let v ← Pkg21StdlibMotion07.parseVal (Json.mkObj [("obj", j)])
  return fun k => (Pkg21StdlibMotion07.key? v k).getD .undef

/-- A property (sec-legacy-spring). -/
def parseSlot : String → Except String Slot
  | "stiffness" => .ok .stiffness
  | "damping" => .ok .damping
  | "precision" => .ok .precision
  | s => .error s!"no property: {s}"

/-- ToNumber of a value of the tests, which use Numbers where it matters. (sec-annex-d-stdlib-javascript) -/
def toD : Val → Dbl
  | .num x => x
  | _ => .nan

/-- An operation of the input of `spring-store` (sec-annex-d-core-executable). -/
def parseOp (j : Json) : Except String Op := do
  match (← j.getArr?).toList with
  | [.str "set", t, v, o] => return .set (← parseD t) (← Pkg21StdlibMotion07.parseVal v) (← parseProps o)
  | [.str "update", t, .str f, o] =>
    let _ ← updates f .nan .nan
    return .update (← parseD t) (fun a b => ((updates f (toD a) (toD b)).toOption.join).map .num) (← parseProps o)
  | [.str "read", .str a] => return .read (← parseSlot a)
  | [.str "assign", .str a, v] => return .assign (← parseSlot a) (← Pkg21StdlibMotion07.parseVal v)
  | [.str "subscribe"] => return .subscribe
  | [.str "unsubscribe", h] => return .unsubscribe (← h.getNat?)
  | [.str "frame", t] => return .frame (← parseD t)
  | [.str "micro"] => return .micro
  | _ => .error s!"no operation: {j.compress}"

/-- The result of an operation (sec-annex-d-core-executable). -/
def resJson : Res → Json
  | .none => .null
  | .promise d => Json.mkObj [("promise", d)]
  | .value v => Json.mkObj [("value", v.json)]
  | .subscriber h => Json.mkObj [("subscriber", h)]
  | .threw => "threw"

/-- The entries of the log of `spring-store` (sec-annex-d-core-executable). -/
def entries (w : St) : List Op → List Json
  | [] => []
  | op :: ops =>
    match step Pkg21StdlibMotion07.tableJs w op with
    | none => ["throws"]
    | some (w', x) =>
      Json.mkObj [("out", resJson x), ("store", w'.out.value.json), ("moving", w'.moving), ("stopping", w'.stopping),
        ("proms", .arr (w'.proms.map Pkg21StdlibMotion07.PState.json).toArray), ("got", gotSince Val.json w.out w'.out),
        ("asked", .arr ((w'.asked.drop w.asked.length).map fun p => .arr #[p.1.json, p.2.json]).toArray)] :: entries w' ops

/-- The subcommand `spring-store` for one program (sec-annex-d-core-executable). -/
def springStore (j : Json) : Except String Json := do
  let v ← Pkg21StdlibMotion07.parseVal (← j.getObjVal? "value")
  let o ← parseProps (← j.getObjVal? "options")
  let ops ← (← j.getObjValAs? (List Json) "ops").mapM parseOp
  return Json.mkObj [("log", .arr (entries (construct v o) ops).toArray)]

/-- One program or a list of them (sec-annex-d-core-executable). -/
def each (f : Json → Except String Json) : Json → Except String Json
  | .arr js => return .arr (← js.mapM f)
  | j => f j

end Command
end Pkg21StdlibMotion11

namespace Pkg21StdlibMotion11Tweened
namespace Command

open Lean Motion Pkg21StdlibMotion01
open Pkg21StdlibMotion11 (updates gotSince)
open Pkg21StdlibMotion09 (parseVal parseProps)

/-- An operation of the input of `tweened-store`, for a state with `n` frame tasks (sec-annex-d-core-executable). -/
def parseOp (reverse : Bool) (n : Nat) (j : Json) : Except String Op := do
  match (← j.getArr?).toList with
  | [.str "set", t, v, o] => return .set (← parseD t) (← parseVal v) (← parseProps o)
  | [.str "update", t, .str f, o] =>
    let _ ← updates f .nan .nan
    return .update (← parseD t) (fun a b => ((updates f a.toD b.toD).toOption.join).map .num) (← parseProps o)
  | [.str "defaults", o] => return .defaults (← parseProps o)
  | [.str "subscribe"] => return .subscribe
  | [.str "unsubscribe", h] => return .unsubscribe (← h.getNat?)
  | [.str "frame", t] => return .frame (← parseD t) (if reverse then (List.range n).reverse else List.range n)
  | _ => .error s!"no operation: {j.compress}"

/-- The result of an operation (sec-annex-d-core-executable). -/
def resJson : Res → Json
  | .none => .null
  | .promise d => Json.mkObj [("promise", d)]
  | .subscriber h => Json.mkObj [("subscriber", h)]
  | .threw => "threw"

/-- The entries of the log of `tweened-store` (sec-annex-d-core-executable). -/
def entries (reverse : Bool) (w : St) : List Json → Except String (List Json)
  | [] => .ok []
  | j :: js => do
    match step w (← parseOp reverse w.tasks.length j) with
    | none => return ["throws"]
    | some (w', x) =>
      return Json.mkObj [("out", resJson x), ("store", w'.obj.out.value.json), ("active", toJson w'.obj.mine),
        ("proms", .arr ((List.range w'.obj.proms.length).map fun d =>
          match promise w' d with | some s => s.json | none => Json.null).toArray),
        ("got", gotSince Pkg21StdlibMotion09.Val.json w.obj.out w'.obj.out),
        ("asked", .arr ((w'.obj.asked.drop w.obj.asked.length).map fun p => .arr #[p.1.json, p.2.json]).toArray),
        ("calls", .arr ((w'.obj.log.drop w.obj.log.length).map Pkg21StdlibMotion09.Call.json).toArray)] :: (← entries reverse w' js)

/-- The subcommand `tweened-store` for one program (sec-annex-d-core-executable). -/
def tweenedStore (j : Json) : Except String Json := do
  let v ← parseVal (← j.getObjVal? "value")
  let o ← parseProps (← j.getObjVal? "options")
  let reverse := (j.getObjValAs? Bool "reverse").toOption.getD false
  return Json.mkObj [("log", .arr (← entries reverse (construct v o) (← j.getObjValAs? (List Json) "ops")).toArray)]

end Command
end Pkg21StdlibMotion11Tweened

namespace Pkg21StdlibMotion11

/-- The subcommands of `svelte-model` of this work package (sec-annex-d-core-executable). -/
def commands : List SvelteCore.Command :=
  [{ name := "spring-store", summary := "programs over one store of `spring` in IEEE 754 double arithmetic: set and update with options, subscribers, animation frames and promises",
     run := Command.each Command.springStore },
   { name := "tweened-store", summary := "programs over one store of `tweened`: set and update with options, subscribers, animation frames and promises",
     run := Command.each Pkg21StdlibMotion11Tweened.Command.tweenedStore }]

end Pkg21StdlibMotion11
end SvelteStdlib
