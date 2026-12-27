/-
  Annex D.6 (SvelteRender), package 13-transitions-10: the subcommand `animate-items` of `svelte-model`
  (sec-annex-d-core-executable). It runs `mount` and the operations of the input with the functions of
  `Pkg13Transitions10.lean`, for a host whose layout the generated tests install in the document, and
  returns, for each operation, the calls of the animation function, the transition events, and for each item
  the inline styles, the progress with which the styles of its animation apply, and that of the last
  `tick` since the last call of the animation function.
-/
import SvelteCore.Command
import SvelteRender.Pkg13Transitions10

namespace SvelteRender.Pkg13Transitions10

open Lean (Json toJson)
open Motion (Config Rect)

namespace Cmd

/-- An optional member of an object. -/
def opt {α : Type} (j : Json) (key : String) (dflt : α) (f : Json → Except String α) : Except String α :=
  match j.getObjVal? key with
  | .ok v => f v
  | .error _ => .ok dflt

/-- A list. -/
def list {α : Type} (f : Json → Except String α) (j : Json) : Except String (List α) := do
  (← j.getArr?).toList.mapM f

/-- A natural number as a rational. -/
def num (j : Json) : Except String Rat := do return ((← j.getNat?) : Rat)

/-- A transition directive `{in, out, delay, dur}` (sec-transition-directive-static-semantics). -/
def dirOf (j : Json) : Except String (Dir Rat) := do
  return { isIn := ← opt j "in" false (·.getBool?), isOut := ← opt j "out" false (·.getBool?),
           cfg := ⟨← opt j "delay" 0 num, ← opt j "dur" 0 num, fun t => t, false, false⟩ }

/-- An animation function `{delay, dur, css, tick, square}` (sec-animation-functions): the duration doubles
    for an odd parameter and is multiplied by 4 when the item moves up, so that the configuration depends on
    all arguments. -/
def animOf (j : Json) : Except String (Rect Rat → Rect Rat → Option Nat → Config Rat) := do
  let delay ← opt j "delay" 0 num
  let dur ← opt j "dur" 0 num
  let css ← opt j "css" false (·.getBool?)
  let tick ← opt j "tick" false (·.getBool?)
  let square ← opt j "square" false (·.getBool?)
  return fun a b p =>
    ⟨delay, dur * (if (p.getD 0) % 2 = 1 then 2 else 1) * (if b.top < a.top then 4 else 1),
      if square then fun t => t * t else fun t => t, css, tick⟩

/-- Inline styles `[position, width, height, transform]`. -/
def inlineOf (j : Json) : Except String Inline := do
  match ← list (·.getStr?) j with
  | [p, w, h, t] => return ⟨p, w, h, t⟩
  | _ => .error "expected [position, width, height, transform]"

/-- An association list with numbers as keys `[[key, value], …]`. -/
def assoc {α : Type} (f : Json → Except String α) (j : Json) : Except String (List (Nat × α)) :=
  list (fun j => do return (← (← j.getArrVal? 0).getNat?, ← f (← j.getArrVal? 1))) j

/-- The layout of the generated tests: the shown items are rows of height 10 in the order of the
    collection, without the positioned ones, 100 wide. With `share`, the size of 120 / their number is the
    width ("right", "left") or the height ("bottom", "top") of each of them, and only the named side of the
    first row depends on it. An item that is being removed is below them, and its place depends on the number
    of the shown items; when it is taken out of the flow, it moves by its `drop`, to the right and down. An
    animation with a `css` function moves its element by 100. -/
structure Layout where
  share : String
  drop : List (Nat × Nat × Nat)

/-- The host of the generated tests for the keys of the elements. -/
def host (L : Layout) (keys : List Nat) : Host Rat :=
  let position := fun (D : Dom Rat) (e : Nat) =>
    if (D.inline e).position = "" then "static" else (D.inline e).position
  let flow := fun (D : Dom Rat) (e : Nat) => !positioned (position D e)
  let count := fun (D : Dom Rat) => (D.shown.filter (flow D)).length
  { rect := fun D e =>
      let shift : Rat := if D.effects.any (fun x => x.el == e && x.dir.isNone && x.css) then 100 else 0
      if D.shown.contains e then
        let y : Rat := 10 * (((D.shown.takeWhile (· != e)).filter (flow D)).length : Nat)
        let size : Rat := (120 : Rat) / ((max 1 (count D)) : Nat)
        match L.share with
        | "right" => ⟨shift, y, size, 10⟩
        | "left" => ⟨shift + (120 - size), y, size, 10⟩
        | "bottom" => ⟨shift, y, 100, size⟩
        | "top" => ⟨shift, y + (120 - size), 100, size⟩
        | _ => ⟨shift, y, 100, 10⟩
      else
        let d := if (D.inline e).position = "absolute" then (L.drop.lookup (keys.getD e 0)).getD (0, 0) else (0, 0)
        ⟨shift + (d.1 : Nat), 300 + (count D : Nat) + (d.2 : Nat), 100, 10⟩
    computed := fun D e =>
      ⟨position D e,
        if (D.inline e).width = "" then s!"{30 + keys.getD e 0 + 100 * count D}px" else (D.inline e).width,
        if (D.inline e).height = "" then s!"{10 + keys.getD e 0}px" else (D.inline e).height⟩
    num := fun x => toString x.num }

/-- An operation. -/
def opOf (j : Json) : Except String (Op Rat) := do
  let env := fun (j : Json) => do
    return ((← (← j.getArrVal? 0).getNat?, ← (← j.getArrVal? 1).getNat?) : Env)
  if let .ok ks := j.getObjVal? "keys" then
    let e ← env (← j.getObjVal? "env")
    return .flush (← list (·.getNat?) ks) e (← opt j "late" e env)
  if let .ok T := j.getObjVal? "frame" then return .frame (← num T)
  if let .ok k := j.getObjVal? "user" then
    return .user (← k.getNat?) (← (← j.getObjVal? "on").getBool?)
  return .style (← (← j.getObjVal? "style").getNat?) (← inlineOf (← j.getObjVal? "inline"))

/-- The text of a rectangle: left, right, top, bottom. -/
def rectText (r : Rect Rat) : String :=
  ",".intercalate ([r.left, r.right, r.top, r.bottom].map (fun x => toString x))

/-- What an operation did, given the length of the log before it. -/
def report (keys : List Nat) (old : Nat) (S : St Rat) : Json :=
  let key := fun (el : Nat) => keys.getD el 0
  let new := (S.log.drop old).map (·.2)
  let texts := fun (f : Log Rat → Option String) => toJson ((new.filterMap f).mergeSort (fun a b => !(b < a)))
  let isAnim := fun (r : Nat) => (S.runs[r]?.map (fun x => x.dir.isNone)).getD false
  -- the progress of the last `tick` since the last call of the animation function
  let last := fun (el : Nat) => S.log.foldl (fun (acc : Int) e => match e.2 with
    | .anim _ el' .. => if el' == el then -1 else acc
    | .tick r el' t => if el' == el && isAnim r then (t * 65536).num else acc
    | _ => acc) (-1)
  -- the progress with which the styles of the animation of an element apply
  let styles := fun (el : Nat) =>
    match (dom S).effects.find? (fun x => x.el == el && x.dir.isNone && x.css) with
    | some x => (x.t * 65536).num
    | none => (-1 : Int)
  let item := fun (i : Item) =>
    let s := S.inline i.el
    (i.key, Json.arr #[toJson i.key, toJson s.position, toJson s.width, toJson s.height, toJson s.transform,
      toJson (styles i.el), toJson (last i.el)])
  Json.mkObj [
    ("calls", texts (fun e => match e with
      | .anim _ el f p a b => some
          s!"{key el}: f{f} {(p.map toString).getD "undefined"} {rectText a} -> {rectText b} in {S.order}"
      | _ => none)),
    ("events", texts (fun e => match e with
      | .event _ el name => some s!"{key el} {name}"
      | _ => none)),
    ("items", Json.arr ((S.items.map item).mergeSort (fun a b => a.1 ≤ b.1) |>.map (·.2)).toArray)]

/-- Runs the operations; returns the reports and the keys of the elements in the order of their creation. -/
def runWith (P : Prog Rat) (L : Layout) (keys ks : List Nat) (env : Env) (ops : List (Op Rat)) :
    List Json × List Nat :=
  let S := mount P ks env
  let r := ops.foldl (fun (acc : St Rat × List Json × List Nat) o =>
    let (S, out, created) := acc
    let created := match o with
      | .flush ks _ _ => created ++ news S ks
      | _ => created
    let S' := step P (host L keys) S o
    (S', out ++ [report keys S.log.length S'], created)) (S, [report keys 0 S], ks)
  (r.2.1, r.2.2)

/-- The mount and the operations of one input. -/
def runOne (j : Json) : Except String Json := do
  let anims ← list animOf (← j.getObjVal? "anims")
  let init ← opt j "init" [] (assoc inlineOf)
  let P : Prog Rat := {
    dirs := ← opt j "dirs" [] (list dirOf)
    fn := fun e => e.1
    par := if ← opt j "par" false (·.getBool?) then some (fun e k => 10 * e.2 + k) else none
    anim := fun f a b p => (anims.getD f (fun _ _ _ => Config.none)) a b p
    init := fun k => (init.lookup k).getD ⟨"", "", "", ""⟩ }
  let L : Layout := {
    share := ← opt j "share" "" (·.getStr?)
    drop := ← opt j "drop" [] (assoc (fun d => do
      return (← (← d.getArrVal? 0).getNat?, ← (← d.getArrVal? 1).getNat?))) }
  let ks ← list (·.getNat?) (← j.getObjVal? "keys")
  let ops ← list opOf (← j.getObjVal? "ops")
  -- the elements that the operations create do not depend on the layout
  let keys := (runWith P L [] ks (0, 0) ops).2
  return Json.mkObj [("ops", Json.arr (runWith P L keys ks (0, 0) ops).1.toArray)]

end Cmd

/-- The subcommand `animate-items` (sec-annex-d-core-executable). -/
def itemsCommand : SvelteCore.Command where
  name := "animate-items"
  summary := "the animations of the items of a keyed each block and the inline styles of its removed " ++
    "items (input: {dirs, anims, par, init, share, drop, keys, ops} or an array)"
  run j := match j with
    | .arr xs => do
      let outs ← xs.toList.mapM (fun x => match Cmd.runOne x with
        | .ok o => pure o
        | .error e => pure (Json.mkObj [("error", Json.str e)]))
      return Json.arr outs.toArray
    | _ => Cmd.runOne j

end SvelteRender.Pkg13Transitions10
