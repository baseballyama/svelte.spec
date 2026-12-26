/-
  Annex D.6 (SvelteRender), work package 11-bindings-09: the subcommand `bindings-named`.

  Input: `name`, the binding; `init`, the bound value; `acc`, the accessors: `"assign"` (an assignment binding, or two functions that
  read and assign the place), `"ignore"` (the setter does nothing) or `{"store": value}` (the setter stores this value); `el`, the element:
  `raw` and `ranges` by property name, `time`, `rate`, `paused`, and `insertRate`, the rate that the insertion gives it; and `steps`:
  `{"assign": value}`, `{"host": el}` (the parts that change), `{"event": type}`, `"frame"`, `{"report": [box, entry]}`, `"resolve"`,
  `{"reject": reason}`, `"flush"`, `"destroy"`. A value is a JSON value, or `{"undef": true}`; an array of ranges is `[[start, end], ...]`.

  Output: `states`, for the setup and after each step: the new actions (without `run`, the reads of the binding effect), the bound value,
  the box options observed, and whether a frame is requested. The states are those of `run`, which the theorems are about.
-/
import Lean.Data.Json
import SvelteCore.Command
import SvelteRender.Pkg11Bindings09Media

namespace SvelteRender.Pkg11Bindings09.Cmd

open Lean

/-- The values of the executable. `ranges` is an array of ranges with its identity. -/
inductive Val where
  | undef
  | null
  | bool (b : Bool)
  | num (n : JsonNumber)
  | str (s : String)
  | ranges (id : Nat) (l : List (Range JsonNumber))
  deriving DecidableEq

/-- ToNumber of a String that is a decimal literal, or empty; NaN otherwise. -/
def strNum (s : String) : Option JsonNumber :=
  if s = "" then some 0 else match Json.parse s with
    | .ok (.num n) => some n
    | _ => none

/-- The operations of JavaScript on these values. -/
def js : Js Val JsonNumber where
  toBool
    | .undef | .null => false
    | .bool b => b
    | .num n => decide (n ≠ 0)
    | .str s => decide (s ≠ "")
    | .ranges _ _ => true
  toNum
    | .undef | .ranges _ _ => none
    | .null => some 0
    | .bool b => some (if b then 1 else 0)
    | .num n => some n
    | .str s => strNum s
  asBool
    | .bool b => some b
    | _ => none
  nullish
    | .undef | .null => true
    | _ => false
  of
    | .raw v => v
    | .num n => .num n
    | .bool b => .bool b
    | .ranges i l => .ranges i l

/-- An element whose setters store the value (`open` and `indeterminate` as a Boolean), whose insertion sets the rate to `rate`, and
    whose `play()` and `pause()` take effect at once. -/
def host (rate : JsonNumber) : Host Val JsonNumber where
  insert el := { el with rate }
  put p v el := { el with raw := fun q => if q = p then .bool (js.toBool v) else el.raw q }
  setTime n el := { el with time := n }
  setRate n el := { el with rate := n }
  play el := { el with paused := false }
  pause el := { el with paused := true }

/-- The accessors of a place that holds the program state. `store`: what the setter stores for a value, given the current one. -/
def sys (rate : JsonNumber) (store : Val → Val → Val) : Sys Val Val JsonNumber where
  js
  host := host rate
  acc := ⟨id, store⟩
  dep s s' := decide (s ≠ s')

/-- The executable satisfies `Tracks`. -/
theorem sys_tracks (rate : JsonNumber) (store : Val → Val → Val) : (sys rate store).Tracks := by
  intro s s' h
  simp only [sys, ne_eq, decide_not, Bool.not_eq_false', decide_eq_true_eq] at h
  exact h ▸ rfl

/-- With the setter of an assignment binding it satisfies `Lawful`. -/
theorem sys_lawful (rate : JsonNumber) : Lawful (sys rate (fun v _ => v)) := ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- Ranges from `[[start, end], ...]`. -/
def rangesOf (l : List (List JsonNumber)) : TimeRanges JsonNumber :=
  ⟨l.length, fun i => (l.getD i []).getD 0 0, fun i => (l.getD i []).getD 1 0⟩

/-- A value. -/
def valOf : Json → Except String Val
  | .null => pure .null
  | .bool b => pure (.bool b)
  | .num n => pure (.num n)
  | .str s => pure (.str s)
  | j => match j.getObjVal? "undef" with
    | .ok _ => pure .undef
    | .error _ => throw s!"not a value: {j.compress}"

/-- The JSON form of ranges. -/
def rangesJ (l : List (Range JsonNumber)) : Json := .arr (l.map (fun r => Json.arr #[.num r.start, .num r.stop])).toArray

/-- The JSON form of a value. -/
def valJ : Val → Json
  | .undef => .mkObj [("undef", .bool true)]
  | .null => .null
  | .bool b => .bool b
  | .num n => .num n
  | .str s => .str s
  | .ranges _ l => .mkObj [("ranges", rangesJ l)]

/-- The members of an object. -/
def members (j : Json) (k : String) : Except String (List (String × Json)) :=
  match j.getObjVal? k with
  | .ok (.obj m) => pure m.toList
  | .ok _ => throw s!"{k} is not an object"
  | .error _ => pure []

/-- The change of an element that the given parts make. -/
def elOf (j : Json) : Except String (El Val JsonNumber → El Val JsonNumber) := do
  let raw ← (← members j "raw").mapM (fun (k, v) => do return (k, ← valOf v))
  let ranges ← (← members j "ranges").mapM (fun (k, v) => do return (k, rangesOf (← fromJson? v)))
  let opt (α : Type) [FromJson α] (k : String) : Except String (Option α) :=
    match j.getObjVal? k with
    | .ok v => some <$> fromJson? v
    | .error _ => pure none
  let time ← opt JsonNumber "time"
  let rate ← opt JsonNumber "rate"
  let paused ← opt Bool "paused"
  return fun el => {
    raw := fun p => (raw.lookup p).getD (el.raw p)
    ranges := fun p => (ranges.lookup p).getD (el.ranges p)
    time := time.getD el.time
    rate := rate.getD el.rate
    paused := paused.getD el.paused }

/-- The element before the parts that the input gives. -/
def blank : El Val JsonNumber := ⟨fun _ => .undef, fun _ => rangesOf [], 0, 1, true⟩

/-- A step. -/
def stepOf (j : Json) : Except String (Step Val Val JsonNumber) := do
  if let .str s := j then
    match s with
    | "frame" => return .frame
    | "resolve" => return .resolve
    | "flush" => return .flush
    | "destroy" => return .destroy
    | _ => throw s!"not a step: {s}"
  if let .ok v := j.getObjVal? "assign" then let v ← valOf v; return .prog (fun _ => v)
  if let .ok e := j.getObjVal? "host" then return .host (← elOf e)
  if let .ok t := j.getObjValAs? String "event" then return .event t
  if let .ok r := j.getObjVal? "reject" then return .reject (← valOf r)
  let .ok [b, e] := j.getObjValAs? (List Json) "report" | throw s!"not a step: {j.compress}"
  let vals ← (← members (.mkObj [("e", e)]) "e").mapM (fun (k, v) => do return (k, ← valOf v))
  return .report (← fromJson? b) (fun p => (vals.lookup p).getD .undef)

/-- The JSON form of an action; none for the reads of the binding effect. -/
def actJ : Act Val JsonNumber → Option Json
  | .run _ => none
  | .set o => some (.arr #["set", valJ (js.of o)])
  | .put p v => some (.arr #["put", p, valJ v])
  | .putTime n => some (.arr #["put", "currentTime", .num n])
  | .putRate n => some (.arr #["put", "playbackRate", .num n])
  | .play => some (.arr #["play"])
  | .pause => some (.arr #["pause"])
  | .raise r => some (.arr #["raise", valJ r])
  | .insert => some (.arr #["insert"])

/-- The JSON form of a state, with the actions after the first `n`. -/
def stateJ (n : Nat) (st : St Val Val JsonNumber) : Json :=
  .mkObj [("log", .arr ((st.log.drop n).filterMap actJ).toArray), ("value", valJ st.s), ("obs", toJson st.obs), ("raf", .bool st.raf)]

/-- The run of an input. -/
def runNamed (j : Json) : Except String Json := do
  let name ← j.getObjValAs? String "name"
  if kindOf name = .other then throw s!"not a binding of this model: {name}"
  let s ← valOf (← j.getObjVal? "init")
  let store ← match j.getObjVal? "acc" with
    | .ok (.str "ignore") => pure (fun (_ s : Val) => s)
    | .ok (.str "assign") | .error _ => pure (fun (v _ : Val) => v)
    | .ok a => do
      let v ← valOf (← a.getObjVal? "store")
      pure (fun (_ _ : Val) => v)
  let e ← j.getObjVal? "el"
  let el := (← elOf e) blank
  let rate := (e.getObjValAs? JsonNumber "insertRate").toOption.getD el.rate
  let Y := sys rate store
  let steps ← (← j.getObjValAs? (List Json) "steps").mapM stepOf
  let states := (List.range (steps.length + 1)).map (fun i => run Y name s el (steps.take i))
  let logs := 0 :: states.map (·.log.length)
  return .mkObj [("states", .arr ((logs.zip states).map (fun p => stateJ p.1 p.2)).toArray)]

/-- The subcommand `bindings-named` (sec-annex-d-render-pkg-11-09). -/
def command : SvelteCore.Command where
  name := "bindings-named"
  summary := "run a binding of a named property (open, indeterminate, media, image, dimensions) with events, frames and reports"
  run := runNamed

end SvelteRender.Pkg11Bindings09.Cmd
