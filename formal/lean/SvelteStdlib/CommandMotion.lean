/-
  Annex D (SvelteStdlib): the subcommands `easing` and `spring` of `svelte-model`
  (sec-annex-d-core-executable, sec-annex-d-stdlib-executable), over the rationals.

  `easing` input: { "fn": name, "ts": [[num, den], ...] } where name is one of the easing
    functions without `Math` (linear, the quad, cubic, quart, quint, back and bounce families).
  `easing` output: { "values": [decimal, ...] } (exact values, as decimal strings rounded to 25
    places).
  `spring` input: { "from": [n, d], "to": [n, d], "stiffness": [n, d], "damping": [n, d],
    "precision": [n, d], "frame": [n, d], "frames": max }: a `Spring` created with value
    `from`, whose `set(to)` is called at time 0, and whose animation frames run every `frame`
    milliseconds (sec-springupdate, sec-springframe; inverse mass 1).
  `spring` output: { "values": [decimal, ...], "settled": frame index or null, "margin": decimal }
    with the value of `current` after each frame, the frame at which the spring settled, and the
    smallest distance between |d| or |delta| and the precision over all frames (a small margin
    means that rounding could change the frame at which the spring settles).
  `tween` input: { "from": [n, d], "to": [n, d], "duration": [n, d], "delay": [n, d], "easing": name,
    "at": time of `set`, "times": [time, ...] }: a `Tween` created with value `from`, whose
    `set(to)` is called at time `at` with these options (sec-tween-set), and whose animation
    frames run at the given increasing times.
  `tween` output: { "values": [decimal, ...] }: the value of `current` after each frame.
-/
import SvelteCore.Command
import SvelteStdlib.Motion

namespace SvelteStdlib.Cmd

open Lean Motion

/-- A rational number as a decimal string with 25 places. -/
def ratStr (q : Rat) : String :=
  let neg := q < 0
  let a := if neg then -q else q
  let scaled : Nat := (a.num.toNat * 10 ^ 25 + a.den / 2) / a.den
  let ip := scaled / 10 ^ 25
  let fp := toString (scaled % 10 ^ 25)
  let fp := String.ofList (List.replicate (25 - fp.length) '0') ++ fp
  (if neg && scaled != 0 then "-" else "") ++ toString ip ++ "." ++ fp

/-- A rational number written [num, den] (or an integer). -/
def getRat (j : Json) : Except String Rat := do
  match j with
  | .arr #[n, d] =>
    let n ← n.getInt?
    let d ← d.getInt?
    if d = 0 then throw "zero denominator" else return (n : Rat) / (d : Rat)
  | _ => return ((← j.getInt?) : Rat)

/-- The easing functions of the executable. -/
def easingFn : String → Option (Rat → Rat)
  | "linear" => some linear
  | "quadIn" => some quadIn | "quadOut" => some quadOut | "quadInOut" => some quadInOut
  | "cubicIn" => some cubicIn | "cubicOut" => some cubicOut | "cubicInOut" => some cubicInOut
  | "quartIn" => some quartIn | "quartOut" => some quartOut | "quartInOut" => some quartInOut
  | "quintIn" => some quintIn | "quintOut" => some quintOut | "quintInOut" => some quintInOut
  | "backIn" => some backIn | "backOut" => some backOut | "backInOut" => some backInOut
  | "bounceIn" => some bounceIn | "bounceOut" => some bounceOut | "bounceInOut" => some bounceInOut
  | _ => none

def easingCmd (j : Json) : Except String Json := do
  let name ← j.getObjValAs? String "fn"
  let some f := easingFn name | throw s!"unknown easing {name}"
  let ts ← (← j.getObjValAs? (Array Json) "ts").toList.mapM getRat
  return Json.mkObj [("values", Json.arr (ts.map (fun t => Json.str (ratStr (f t)))).toArray)]

/-- The frames of a spring: values, settle frame, margin. -/
def springRun (ctx : SCtx Rat) (tgt : Rat) : Nat → Rat → Rat → Nat → List Rat → Rat →
    List Rat × Option Nat × Rat
  | 0, _, _, _, acc, m => (acc.reverse, none, m)
  | f + 1, last, cur, i, acc, m =>
    let d := springD ctx last cur tgt
    let m := min m (min (fabs (fabs d - ctx.p)) (fabs (fabs (tgt - cur) - ctx.p)))
    let r := springStep ctx last cur tgt
    if r.2 then ((r.1 :: acc).reverse, some i, m)
    else springRun ctx tgt f cur r.1 (i + 1) (r.1 :: acc) m

def springCmd (j : Json) : Except String Json := do
  let x0 ← getRat (← j.getObjVal? "from")
  let tgt ← getRat (← j.getObjVal? "to")
  let k ← getRat (← j.getObjVal? "stiffness")
  let c ← getRat (← j.getObjVal? "damping")
  let p ← getRat (← j.getObjVal? "precision")
  let frame ← getRat (← j.getObjVal? "frame")
  let n := (j.getObjValAs? Nat "frames").toOption.getD 400
  -- SpringFrame step 2–3: elapsed = min(frame, 1000/30), dt = elapsed * 60 / 1000
  let el := min frame (1000 / 30)
  let ctx : SCtx Rat := ⟨1, k, c, p, el * 60 / 1000⟩
  let (vs, s, m) := springRun ctx tgt n x0 x0 0 [] (1000000 : Rat)
  return Json.mkObj [("values", Json.arr (vs.map (fun v => Json.str (ratStr v))).toArray),
    ("settled", match s with | some i => Json.num (i : Int) | none => Json.null),
    ("margin", Json.str (ratStr m))]

/-- The value of `current` of a single movement after a frame at time `now` (steps 8.a–8.e of
    Tween.prototype.set, sec-tween-set): unchanged before the start time, then the frame of
    `tweenFrame` (Motion.lean). -/
def tweenAt (ease : Rat → Rat) (a b duration start now : Rat) : Rat :=
  if now < start then a else tweenFrame ease a b duration (now - start)

def tweenCmd (j : Json) : Except String Json := do
  let a ← getRat (← j.getObjVal? "from")
  let b ← getRat (← j.getObjVal? "to")
  let d ← getRat (← j.getObjVal? "duration")
  let delay ← getRat (← j.getObjVal? "delay")
  let at_ ← getRat (← j.getObjVal? "at")
  let name ← j.getObjValAs? String "easing"
  let some f := easingFn name | throw s!"unknown easing {name}"
  if d ≤ 0 then throw "the duration must be positive"
  let ts ← (← j.getObjValAs? (Array Json) "times").toList.mapM getRat
  return Json.mkObj [("values", Json.arr (ts.map (fun t => Json.str (ratStr (tweenAt f a b d (at_ + delay) t)))).toArray)]

end SvelteStdlib.Cmd
