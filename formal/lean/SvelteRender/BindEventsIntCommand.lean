/-
  Annex D.6 (SvelteRender), bindings and events, integrated: the executable of the models of
  `SvelteRender/BindEventsIntMedia.lean` and `SvelteRender/BindEventsIntReplay.lean`, and of the
  event tables of `SvelteRender/BindEventsExtBindings.lean` for the bindings that the family `ro` of
  `bind-events-ext` does not run, the subcommand `bind-events-int` of `svelte-model`, used by
  `tools/gen-lean-render-bindings-events-int-tests.js`.

  One JSON object in, one JSON object out, selected by the field `family`:

  * `num`: `bind:volume` (`rate = false`) or `bind:playbackRate` (`rate = true`), from the setup
    (`volSetup`, `rateSetup'`) with the bound value `init` and the property `prop`, then the steps
    `{"assign": v}` and `{"user": n}` (`nStep`), each followed by the dispatch of the queued change
    events (`NStep.dispatch` until none is queued). Numbers are hundredths (an integer `n` is the
    Number n / 100); a value is a number, `{"str": s}`, `null` or `{"undefined": true}`. Output: the
    bound value and the property after the setup and after each step.
  * `replay`: the replay of `load` and `error` (`rRun`) for an element `tag` with the flags
    `onload`, `onerror`, `spread`, `use`, its listeners `[[type, label]]` after hydration, the events
    `[[id, type]]` fired before hydration (`pre`), whether the element is removed right after
    hydration (`disconnect`), and the events fired after the microtasks (`post`). Output: the calls
    `[id, label]`, the recording attributes left, and the events dispatched again.
  * `ranges`: `bind:buffered` (`bufStep`), `bind:seekable` or `bind:played` (`roRun`, `roByName`)
    with time range arrays `[[start, end]]` as values, an initial value and steps
    `{"host": ranges, "ev": type}` (`ev` optional). Output: the values assigned.
  * `focused`: `bind:focused` (`roRun`, `roByName "focused"`) with Booleans. Output: the values
    assigned. Kept for compatibility; the generator uses `focus`.
  * `focus`: `bind:focused` of the elements `0` to `n - 1` of a document (`fStep`,
    `SvelteRender/BindEventsIntFocus.lean`) with the steps `{"focus": i}`, `{"blur": true}` and
    `{"dispatch": i, "type": t}`. Output: the values assigned by the binding of each element, its
    bound value, and the active element.
  * `dim`: a dimension binding (`dimSets`) with its box, whether it assigns the entry, the initial
    property and steps `{"resize": n}`, `{"report": [box, n]}`, `"destroy"`. Output: the values
    assigned.

  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-bindings-events-int.
-/
import Lean.Data.Json
import SvelteCore
import SvelteRender.BindEventsIntMedia
import SvelteRender.BindEventsIntReplay
import SvelteRender.BindEventsIntFocus

namespace SvelteRender.BindEventsInt.Cmd

open Lean SvelteRender.BindEvents SvelteRender.BindEventsExt

/-- The values bound to `bind:volume` and `bind:playbackRate` in the generated tests
    (bind.media.volume, bind.media.playback-rate): Numbers in hundredths, Strings, null and
    undefined. -/
inductive MV where
  | num (n : Int)
  | str (s : String)
  | null
  | undef
  deriving Repr, Inhabited, DecidableEq

/-- Whether a String is a non-empty sequence of decimal digits. -/
def digits (s : String) : Bool := !s.isEmpty && s.all Char.isDigit

/-- ToNumber (ECMA-262 StringToNumber) of the Strings of the generated tests, in hundredths: an
    integer, or an integer, a point and one or two digits; `none` (NaN) for a String of letters.
    The generator uses no other String (`supported`). -/
def parseHund (s : String) : Option Int :=
  match s.splitOn "." with
  | [a] => if digits a then some (a.toNat! * 100) else none
  | [a, b] =>
    if digits a && digits b && b.length ≤ 2 then
      some (a.toNat! * 100 + (if b.length = 1 then b.toNat! * 10 else b.toNat!))
    else none
  | _ => none

/-- The Strings for which `parseHund` is ToNumber: those it parses, and Strings of letters only
    (NaN). -/
def supported (s : String) : Bool := (parseHund s).isSome || (!s.isEmpty && s.all Char.isAlpha)

/-- ToNumber on `MV` (ECMA-262 ToNumber): `none` is NaN; ToNumber(null) is 0. -/
def MV.toNum : MV → Option Int
  | .num n => some n
  | .str s => parseHund s
  | .null => some 0
  | .undef => none

/-- IsStrictlyEqual on `MV` (ECMA-262 IsStrictlyEqual; no NaN among the values). -/
def MV.strictEq (a b : MV) : Bool := decide (a = b)

/-- ToString of a value of `MV` (used only by the fields of `BOracle` that the media bindings do
    not use). -/
def MV.toStr : MV → String
  | .num n => toString n
  | .str s => s
  | .null => "null"
  | .undef => "undefined"

/-- The oracle of `BOracle` on `MV` (bind.media.volume, bind.media.playback-rate); the fields that
    the media bindings do not use have simple values. -/
def moracle : BOracle MV where
  strictEq := MV.strictEq
  same := MV.strictEq
  sameValueZero := MV.strictEq
  nullish := fun v => match v with | .null | .undef => true | _ => false
  toBool := fun v => match v with | .num n => n != 0 | .str s => s != "" | _ => false
  str := .str
  bool := fun b => .num (if b then 100 else 0)
  null := .null
  domString := MV.toStr
  toBoundNumber := fun s => match parseHund s with | some n => .num n | none => .null
  arr := fun _ => .null
  includes := fun _ _ => false

/-- The numeric oracle on `MV` (ECMA-262 ToNumber and IsStrictlyEqual of Numbers). -/
def noracle : NOracle MV Int where
  toNum := MV.toNum
  ofNum := .num
  eqN := fun a b => a == b

/-- **The executable's values satisfy the laws of the numeric oracle**
    (sec-annex-d-render-bindings-events-int): the theorems proved under `NLaws` hold for the values
    of the generated tests. -/
theorem noracle_laws : NLaws moracle noracle where
  toNum_ofNum _ := rfl
  eqN_refl n := by simp [noracle]
  eqN_symm a b := by simp only [noracle]; exact Bool.beq_comm
  eqN_trans a b c h1 h2 := by simp_all [noracle]
  strictEq_toNum a b h := by
    simp only [moracle, MV.strictEq, decide_eq_true_eq] at h
    rw [h]

/-- A value from its JSON form. -/
def MV.ofJson (j : Json) : Except String MV :=
  match j with
  | .null => pure .null
  | .num n => match n.toString.toInt? with
    | some i => pure (.num i)
    | none => throw s!"not an integer: {n.toString}"
  | j => match j.getObjValAs? String "str", j.getObjVal? "undefined" with
    | .ok s, _ => if supported s then pure (.str s) else throw s!"unsupported String {s}"
    | _, .ok _ => pure .undef
    | _, _ => throw s!"not a value: {j.compress}"

/-- The JSON form of a value. -/
def MV.toJson : MV → Json
  | .num n => Json.num (JsonNumber.fromInt n)
  | .str s => Json.mkObj [("str", Json.str s)]
  | .null => Json.null
  | .undef => Json.mkObj [("undefined", Json.bool true)]

/-- The dispatch of the queued change events, one per task (bind.media.volume,
    bind.media.playback-rate). -/
def settle : Nat → NSt MV Int → NSt MV Int
  | 0, st => st
  | k + 1, st => if st.queued = 0 then st else settle k (nStep moracle noracle st .dispatch)

/-- The bound value and the property as JSON. -/
def numJson (st : NSt MV Int) : Json :=
  Json.mkObj [("bound", st.bound.toJson), ("prop", Json.num (JsonNumber.fromInt st.prop)),
    ("queued", Json.num (JsonNumber.fromNat st.queued))]

/-- The family `num` (sec-bind-media-two-way). -/
def runNum (j : Json) : Except String Json := do
  let rate ← j.getObjValAs? Bool "rate"
  let init ← MV.ofJson (← j.getObjVal? "init")
  let prop ← j.getObjValAs? Int "prop"
  let steps ← (← j.getObjValAs? (Array Json) "steps").toList.mapM fun s =>
    match s.getObjVal? "assign", s.getObjValAs? Int "user" with
    | .ok v, _ => do pure (NStep.assign (← MV.ofJson v))
    | _, .ok n => pure (NStep.user n)
    | _, _ => throw s!"not a step: {s.compress}"
  let st0 := settle 32 (if rate then rateSetup' moracle noracle init prop else volSetup moracle noracle init prop)
  let mut st := st0
  let mut out : Array Json := #[numJson st0]
  for s in steps do
    st := settle 32 (nStep moracle noracle st s)
    out := out.push (numJson st)
  return Json.arr out

/-- The family `replay` (sec-event-replay). -/
def runReplay (j : Json) : Except String Json := do
  let tag ← j.getObjValAs? String "tag"
  let fl := fun (k : String) => (j.getObjValAs? Bool k).toOption.getD false
  let ls ← (← j.getObjValAs? (Array (Array String)) "listeners").toList.mapM fun l =>
    match l.toList with
    | [t, h] => pure (Lis.managed t false h)
    | _ => throw "a listener is [type, label]"
  let evs := fun (k : String) => do
    (← j.getObjValAs? (Array Json) k).toList.mapM fun e => do
      let a ← e.getArr?
      match a.toList with
      | [i, t] => pure (RStep.fire (← i.getNat?) (← t.getStr?))
      | _ => throw "an event is [id, type]"
  let pre ← evs "pre"
  let post ← evs "post"
  let R : RElem String := ⟨⟨ls, [], false, false⟩, replayedTypes tag (fl "onload") (fl "onerror") (fl "spread") (fl "use")⟩
  let steps := pre ++ [RStep.hydrate] ++ (if fl "disconnect" then [RStep.disconnect] else []) ++
    [RStep.micro] ++ post
  let st := rRun R (fun _ => false) steps
  return Json.mkObj [
    ("calls", Json.arr (st.calls.map (fun (i, h) => Json.arr #[Json.num (JsonNumber.fromNat i), Json.str h])).toArray),
    ("attrs", Json.arr (st.attrs.map Json.str).toArray),
    ("replays", Json.arr (st.replays.map (fun (i, t) => Json.arr #[Json.num (JsonNumber.fromNat i), Json.str t])).toArray),
    ("replayed", Json.arr (R.replayed.map Json.str).toArray)]

/-- Time ranges `[[start, end]]` from their JSON form (integers). -/
def rangesOfJson (j : Json) : Except String (List (List Int)) := do
  (← j.getArr?).toList.mapM fun r => do (← r.getArr?).toList.mapM fun x => x.getInt?

/-- Time ranges as JSON. -/
def rangesJson (r : List (List Int)) : Json :=
  Json.arr (r.map (fun x => Json.arr (x.map (fun n => Json.num (JsonNumber.fromInt n))).toArray)).toArray

/-- The steps `{"host": p, "ev": type}` of a read-only binding. -/
def hostSteps {P : Type} (dec : Json → Except String P) (j : Json) : Except String (List (P × Option HEv)) := do
  (← j.getObjValAs? (Array Json) "steps").toList.mapM fun s => do
    let p ← dec (← s.getObjVal? "host")
    let ev := (s.getObjValAs? String "ev").toOption
    pure (p, ev.map (fun t => ⟨t, false⟩))

/-- The family `ranges` (sec-bind-media-read-only, bind.media.time-ranges). -/
def runRanges (j : Json) : Except String Json := do
  let name ← j.getObjValAs? String "name"
  let r0 ← rangesOfJson (← j.getObjVal? "initial")
  let steps ← hostSteps rangesOfJson j
  if name == "buffered" then
    let st := (steps.map (fun (p, e) => (p, match e with | some e => roEvents "buffered" e | none => false))).foldl bufStep (r0, r0, [r0])
    return Json.mkObj [("sets", Json.arr (st.2.2.map rangesJson).toArray)]
  else
    let st := roRun (roByName name) r0 [] (steps.map (fun (p, e) => ROStep.host p e))
    return Json.mkObj [("sets", Json.arr (st.sets.map rangesJson).toArray)]

/-- The family `focused` (sec-bind-focused). -/
def runFocused (j : Json) : Except String Json := do
  let p0 ← j.getObjValAs? Bool "initial"
  let steps ← hostSteps (fun x => x.getBool?) j
  let st := roRun (roByName "focused") p0 false (steps.map (fun (p, e) => ROStep.host p e))
  return Json.mkObj [("sets", Json.arr (st.sets.map Json.bool).toArray)]

/-- The family `focus` (sec-bind-focused): the document of `SvelteRender/BindEventsIntFocus.lean`
    with `n` elements. -/
def runFocus (j : Json) : Except String Json := do
  let n ← j.getObjValAs? Nat "n"
  let steps ← (← j.getObjValAs? (Array Json) "steps").toList.mapM fun s =>
    match s.getObjValAs? Nat "focus", s.getObjValAs? Nat "dispatch", s.getObjValAs? Bool "blur" with
    | .ok i, _, _ => pure (FStep.focus i)
    | _, .ok i, _ => do pure (FStep.synth i (← s.getObjValAs? String "type"))
    | _, _, .ok _ => pure FStep.blur
    | _, _, _ => throw s!"not a step: {s.compress}"
  let st := steps.foldl fStep fInit
  return Json.mkObj [
    ("sets", Json.arr ((List.range n).map (fun k => Json.arr ((st.ins k).sets.map Json.bool).toArray)).toArray),
    ("bound", Json.arr ((List.range n).map (fun k => Json.bool (st.ins k).bound)).toArray),
    ("active", match st.active with | some i => Json.num (JsonNumber.fromNat i) | none => Json.null)]

/-- The family `dim` (sec-bind-dimensions). -/
def runDim (j : Json) : Except String Json := do
  let box ← j.getObjValAs? String "box"
  let fromEntry ← j.getObjValAs? Bool "fromEntry"
  let p0 ← j.getObjValAs? Int "p0"
  let steps ← (← j.getObjValAs? (Array Json) "steps").toList.mapM fun s =>
    match s.getObjValAs? Int "resize", s.getObjValAs? (Array Json) "report" with
    | .ok n, _ => pure (DimStep.resize n)
    | _, .ok a => match a.toList with
      | [b, e] => do pure (DimStep.report (← b.getStr?) (← e.getInt?))
      | _ => throw "a report is [box, n]"
    | _, _ => if s == Json.str "destroy" then pure DimStep.destroy else throw s!"not a step: {s.compress}"
  return Json.mkObj [("sets", Json.arr ((dimSets fromEntry box p0 steps).map (fun n => Json.num (JsonNumber.fromInt n))).toArray)]

/-- The families of `bind-events-int`. -/
def run (j : Json) : Except String Json := do
  match ← j.getObjValAs? String "family" with
  | "num" => runNum j
  | "replay" => runReplay j
  | "ranges" => runRanges j
  | "focused" => runFocused j
  | "focus" => runFocus j
  | "dim" => runDim j
  | f => throw s!"unknown family {f}"

/-- The subcommand `bind-events-int` of `svelte-model` (sec-annex-d-core-executable): one input,
    or an array of inputs. -/
def bindEventsIntCommand : SvelteCore.Command where
  name := "bind-events-int"
  summary := "integrated bindings and events: volume and playbackRate after setup, replay of load and error, time ranges, focused and dimension bindings (Annex D.6)"
  run := fun j => match j with
    | .arr xs => (xs.toList.mapM run).map (fun l => Json.arr l.toArray)
    | j => run j

/-! ## Checks of the executable -/

/-- `bind:volume` bound to null takes the volume; an assignment of the Number 0.5 sets it, whose
    `volumechange` assigns the same Number. -/
example : (settle 8 (nStep moracle noracle (settle 8 (volSetup moracle noracle .null 100)) (.assign (.num 50)))).prop = 50 := by
  decide

/-- `bind:playbackRate` bound to undefined is replaced by the rate of the element. -/
example : (settle 8 (rateSetup' moracle noracle .undef 100)).bound = .num 100 := by decide

-- ToNumber of the Strings of the generated tests.
#guard parseHund "0.5" == some 50 && parseHund "0.25" == some 25 && parseHund "1" == some 100 &&
  parseHund "abc" == none && supported "abc" && !supported "1e2"

end SvelteRender.BindEventsInt.Cmd
