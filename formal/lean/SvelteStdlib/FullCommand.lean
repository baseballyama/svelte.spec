/-
  Annex D (SvelteStdlib, area "full"): the subcommand `stdlib-full` of `svelte-model`
  (sec-annex-d-core-executable, sec-annex-d-stdlib-executable), over the rationals. The input
  is an object whose `kind` selects the model; rational numbers are written [num, den] (or as
  integers) and printed as decimal strings rounded to 25 places.

  - `tween`: { from, events: [{ set: { now, value, delay, duration, easing } } | { frame: t }] }
    → { spec: [...], ref: [...] }: `current` after each frame for the machine of this document
    and for that of the reference implementation (SvelteStdlib/FullTween.lean). `easing` is one
    of the rational easing functions.
  - `easing`: { fn, ts } → { values }: any of the 31 easing functions of svelte/easing, those that
    use `Math` with the executable oracle `ratMath` (SvelteStdlib/FullEasing.lean).
  - `interpolate`: { a, b, ts } → { values } or { error: true }: GetInterpolator(a, b) at each t
    (SvelteStdlib/FullInterp.lean). Values are ["undefined"], ["null"], ["nan"], ["num", r],
    ["date", r], ["str", s], ["bool", b], ["arr", [...]], ["obj", [[key, value], ...]].
  - `spring`: { value, stiffness, damping, precision, events: [{ set: { now, value, instant,
    momentum } } | { frame: t } | { params: { stiffness, damping, precision } }] } → { values,
    running, margin }: `current` after each frame, whether the frame task is still active, and the
    smallest distance between |d| or |delta| and the precision over all frames
    (SvelteStdlib/FullSpring.lean).
  - `spring-value`: as `spring` with values of any type (written as for `interpolate`), → { values,
    running, margin } or { error: true } when a frame throws or is not described by the model
    (SvelteStdlib/FullShape.lean).
  - `tween-value`: { from, sets: [{ now, value, delay, duration, custom }], frames: [t, ...] } →
    { afterSet, values }: a `Tween` with linear easing whose `set` calls all precede the frames;
    with `custom`, the option `interpolate` is `(a, b) => (t) => (t < 1 ? 'moving' : b)`.
    `current` after each `set` and after each frame (null when the frame throws; the next frames
    are then not run) (SvelteStdlib/FullShape.lean).
  - `invalidate`: { value, subs: [[act, ...], ...], set } with act "sub" or { unsub: id } → { log }:
    a writable store with the value, one subscriber per element of `subs` (whose invalidate
    callback does the actions), then `set` (SvelteStdlib/FullStore.lean).
  - `derived`: { a0, init, every, add, mod, cleanup, ops: ["sub" | "unsub" | { set: x }] } →
    { log }: `derived(a, fn, init)` with `a = writable(a0)` and a callback that calls
    `set((x + add) % mod)` when x is a multiple of `every` (never when `every` is 0).
  - `tostore`: { g0, ops: ["sub" | "unsub" | { write: v } | "flush"] } → { spec, ref }: the logs of
    `toStore(get)` for both variants of step 3.a.
  - `on`: { path: [{ del: null | stops, ons: n }] } → { log }: the handlers called by a bubbling
    event along the path (SvelteStdlib/FullEvents.lean).
  - `from-action`: { update, destroy, ops: ["change" | "cleanup"] } → { log }: an attachment made by
    `fromAction`, applied, then the operations.
  - `window`: { value, events, ops: [{ host: v } | { event: τ } | "flush" | "stop"] } → { seen,
    listening }: an event-driven export of svelte/reactivity/window in a browser with the given
    event types (SvelteStdlib/FullWindow.lean), read by one effect: the effect reads `current`
    (a tracking read), and at each flush where the version it read has changed it re-runs (its
    render effect is destroyed and it reads `current` again, Subscriber.rerun_keeps); "stop"
    destroys the effect. `seen` lists the values the effect read; `listening` says whether the
    listener is held at the end.
-/
import SvelteCore.Command
import SvelteStdlib.CommandMotion
import SvelteStdlib.FullTween
import SvelteStdlib.FullEasing
import SvelteStdlib.FullInterp
import SvelteStdlib.FullSpring
import SvelteStdlib.FullShape
import SvelteStdlib.FullStore
import SvelteStdlib.FullEvents
import SvelteStdlib.FullWindow

namespace SvelteStdlib.FullCmd

open Lean Motion SvelteStdlib.Cmd

def rnum (j : Json) (k : String) : Except String Rat := do getRat (← j.getObjVal? k)

def nat (j : Json) : Except String Nat := do
  match j.getNat? with
  | .ok n => pure n
  | .error _ => throw s!"expected a natural number, got {j.compress}"

def nfield (j : Json) (k : String) : Except String Nat := do nat (← j.getObjVal? k)

def bfield (j : Json) (k : String) : Except String Bool := j.getObjValAs? Bool k

def arr (j : Json) (k : String) : Except String (List Json) := do
  return (← j.getObjValAs? (Array Json) k).toList

def rats (l : List Rat) : Json := Json.arr (l.map (fun q => Json.str (ratStr q))).toArray

/-! ### tween -/

def tweenEv (e : Json) : Except String (FullTween.Ev Rat) := do
  if let .ok s := e.getObjVal? "set" then
    let name ← s.getObjValAs? String "easing"
    let some f := easingFn name | throw s!"unknown easing {name}"
    return .set (← rnum s "now") (← rnum s "value") (← rnum s "delay") (← rnum s "duration") f
  else return .frame (← rnum e "frame")

def tweenFrames (pol : FullTween.Pol) (σ : FullTween.St Rat) : List (FullTween.Ev Rat) → List Rat
  | [] => []
  | e :: es =>
    let σ' := FullTween.step pol σ e
    match e with
    | .frame _ => σ'.cur :: tweenFrames pol σ' es
    | _ => tweenFrames pol σ' es

def tween (j : Json) : Except String Json := do
  let v ← rnum j "from"
  let es ← (← arr j "events").mapM tweenEv
  return Json.mkObj [("spec", rats (tweenFrames .spec (FullTween.init v) es)),
    ("ref", rats (tweenFrames .ref (FullTween.init v) es))]

/-! ### easing -/

def easingFull (name : String) : Option (Rat → Rat) :=
  match easingFn name with
  | some f => some f
  | none =>
    let M := FullEasing.ratMath
    match name with
    | "sineIn" => some (sineIn M) | "sineOut" => some (sineOut M) | "sineInOut" => some (sineInOut M)
    | "expoIn" => some (expoIn M) | "expoOut" => some (expoOut M) | "expoInOut" => some (expoInOut M)
    | "circIn" => some (circIn M) | "circOut" => some (circOut M) | "circInOut" => some (circInOut M)
    | "elasticIn" => some (elasticIn M) | "elasticOut" => some (elasticOut M)
    | "elasticInOut" => some (elasticInOut M)
    | _ => none

def easing (j : Json) : Except String Json := do
  let name ← j.getObjValAs? String "fn"
  let some f := easingFull name | throw s!"unknown easing {name}"
  let ts ← (← arr j "ts").mapM getRat
  return Json.mkObj [("values", rats (ts.map f))]

/-! ### interpolate -/

open FullInterp in
/-- A value from its JSON form; `fuel` bounds the depth. -/
def decJV : Nat → Json → Except String (JV Rat)
  | 0, _ => throw "value too deep"
  | fuel + 1, j => do
    let l ← match j with | .arr a => pure a.toList | _ => throw s!"bad value {j.compress}"
    match l with
    | [.str "undefined"] => return .undef
    | [.str "null"] => return .null
    | [.str "nan"] => return .nan
    | [.str "num", x] => return .num (← getRat x)
    | [.str "date", x] => return .date (← getRat x)
    | [.str "str", .str s] => return .str s
    | [.str "bool", .bool b] => return .bool b
    | [.str "arr", .arr xs] => return .arr (← xs.toList.mapM (decJV fuel))
    | [.str "obj", .arr kvs] =>
      return .obj (← kvs.toList.mapM (fun kv => match kv with
        | .arr #[.str k, v] => do return (k, ← decJV fuel v)
        | _ => throw "bad entry"))
    | _ => throw s!"bad value {j.compress}"

open FullInterp in
mutual
def encJV : JV Rat → Json
  | .undef => Json.arr #["undefined"]
  | .null => Json.arr #["null"]
  | .nan => Json.arr #["nan"]
  | .num x => Json.arr #["num", Json.str (ratStr x)]
  | .date x => Json.arr #["date", Json.str (ratStr x)]
  | .str s => Json.arr #["str", Json.str s]
  | .bool b => Json.arr #["bool", Json.bool b]
  | .arr xs => Json.arr #["arr", Json.arr (encJVs xs).toArray]
  | .obj kvs => Json.arr #["obj", Json.arr (encKVs kvs).toArray]
def encJVs : List (JV Rat) → List Json
  | [] => []
  | x :: xs => encJV x :: encJVs xs
def encKVs : List (String × JV Rat) → List Json
  | [] => []
  | (k, v) :: kvs => Json.arr #[Json.str k, encJV v] :: encKVs kvs
end

def interpolate (j : Json) : Except String Json := do
  let a ← decJV 64 (← j.getObjVal? "a")
  let b ← decJV 64 (← j.getObjVal? "b")
  let ts ← (← arr j "ts").mapM getRat
  match FullInterp.interp a b with
  | none => return Json.mkObj [("error", Json.bool true)]
  | some f => return Json.mkObj [("values", Json.arr (ts.map (fun t => encJV (f t))).toArray)]

/-! ### spring -/

def springEv (e : Json) : Except String (FullSpring.Ev Rat) := do
  if let .ok s := e.getObjVal? "set" then
    let m ← match s.getObjVal? "momentum" with
      | .ok .null | .error _ => pure none
      | .ok x => some <$> getRat x
    return .set (← rnum s "now") (← rnum s "value") (← bfield s "instant") m
  else if let .ok p := e.getObjVal? "params" then
    return .params (← rnum p "stiffness") (← rnum p "damping") (← rnum p "precision")
  else return .frame (← rnum e "frame")

/-- The distance between |d| or |delta| and the precision in the frame at time `now`, as in
    `FullSpring.frame`. -/
def springMargin (σ : FullSpring.St Rat) (now : Rat) : Option Rat :=
  if !σ.task then none
  else
    let im := FullSpring.recover σ.im σ.mom
    let el := if 1000 / 30 < now - σ.lastTime then 1000 / 30 else now - σ.lastTime
    let ctx : SCtx Rat := ⟨im, σ.k, σ.c, σ.p, el * 60 / 1000⟩
    let d := springD ctx (σ.last.getD σ.cur) σ.cur σ.tgt
    some (min (fabs (fabs d - σ.p)) (fabs (fabs (σ.tgt - σ.cur) - σ.p)))

def springFrames (σ : FullSpring.St Rat) (m : Rat) : List (FullSpring.Ev Rat) → List Rat × List Bool × Rat
  | [] => ([], [], m)
  | e :: es =>
    let σ' := FullSpring.step σ e
    match e with
    | .frame now =>
      let m := match springMargin σ now with | some x => min m x | none => m
      let r := springFrames σ' m es
      (σ'.cur :: r.1, σ'.task :: r.2.1, r.2.2)
    | _ => springFrames σ' m es

def spring (j : Json) : Except String Json := do
  let σ := FullSpring.init (← rnum j "value") (← rnum j "stiffness") (← rnum j "damping") (← rnum j "precision")
  let es ← (← arr j "events").mapM springEv
  let (vs, rs, m) := springFrames σ 1000000 es
  return Json.mkObj [("values", rats vs), ("running", Json.arr (rs.map Json.bool).toArray),
    ("margin", Json.str (ratStr m))]

/-! ### spring and tween with values of any type -/

/-- A `set` or another event of a spring whose values are written as for `interpolate`. -/
def springValueStep (σ : FullShape.VSt Rat) (e : Json) : Except String (Except FullShape.Fail (FullShape.VSt Rat) × Bool) := do
  if let .ok s := e.getObjVal? "set" then
    let m ← match s.getObjVal? "momentum" with
      | .ok .null | .error _ => pure none
      | .ok x => some <$> getRat x
    return (.ok (FullShape.vset σ (← rnum s "now") (← decJV 64 (← s.getObjVal? "value")) (← bfield s "instant") m), false)
  else if let .ok p := e.getObjVal? "params" then
    return (.ok { σ with k := ← rnum p "stiffness", c := ← rnum p "damping", p := ← rnum p "precision" }, false)
  else return (FullShape.vframe σ (← rnum e "frame"), true)

mutual
/-- The smallest distance between |d| or |delta| and the precision over the components of a step,
    as in `springMargin`. -/
def marginV (ctx : SCtx Rat) (last cur : FullInterp.JV Rat) : FullInterp.JV Rat → Rat
  | .arr bs => marginArr ctx last cur 0 bs
  | .obj kvs => marginObj ctx last cur kvs
  | t => match FullShape.numOf last, FullShape.numOf cur, FullShape.numOf t with
    | some l, some c, some x =>
      min (fabs (fabs (springD ctx l c x) - ctx.p)) (fabs (fabs (x - c) - ctx.p))
    | _, _, _ => 1000000
termination_by structural t => t
def marginArr (ctx : SCtx Rat) (last cur : FullInterp.JV Rat) (i : Nat) : List (FullInterp.JV Rat) → Rat
  | [] => 1000000
  | b :: bs =>
    let m := marginArr ctx last cur (i + 1) bs
    match FullShape.idx? cur i with
    | none => m
    | some c => min m (marginV ctx ((FullShape.idx? last i).getD c) c b)
termination_by structural bs => bs
def marginObj (ctx : SCtx Rat) (last cur : FullInterp.JV Rat) : List (String × FullInterp.JV Rat) → Rat
  | [] => 1000000
  | (k, b) :: kvs =>
    let m := marginObj ctx last cur kvs
    match FullShape.key? cur k with
    | none => m
    | some c => min m (marginV ctx ((FullShape.key? last k).getD c) c b)
termination_by structural kvs => kvs
end

def springValueRun (σ : FullShape.VSt Rat) (m : Rat) (vs : List Json) (rs : List Json) : List Json → Except String Json
  | [] => return Json.mkObj [("values", Json.arr vs.reverse.toArray), ("running", Json.arr rs.reverse.toArray),
      ("margin", Json.str (ratStr m))]
  | e :: es => do
    match ← springValueStep σ e with
    | (.error _, _) => return Json.mkObj [("error", Json.bool true)]
    | (.ok σ', false) => springValueRun σ' m vs rs es
    | (.ok σ', true) =>
      let now ← rnum e "frame"
      let m := if σ.task then min m (marginV (FullShape.vctx σ now) (σ.last.getD σ.cur) σ.cur σ.tgt) else m
      springValueRun σ' m (encJV σ'.cur :: vs) (Json.bool σ'.task :: rs) es

def springValue (j : Json) : Except String Json := do
  let σ := FullShape.vinit (← decJV 64 (← j.getObjVal? "value")) (← rnum j "stiffness") (← rnum j "damping") (← rnum j "precision")
  springValueRun σ 1000000 [] [] (← arr j "events")

/-- The `interpolate` option of the tests: `(a, b) => (t) => (t < 1 ? 'moving' : b)`. -/
def movingInterp : FullShape.Interp Rat := fun _ b => some (fun t => if t < 1 then .str "moving" else b)

def tweenValueFrames (σ : FullShape.TV Rat) : List Rat → List Json
  | [] => []
  | t :: ts =>
    match FullShape.tframe σ t with
    | none => [Json.null]
    | some σ' => encJV σ'.cur :: tweenValueFrames σ' ts

def tweenValue (j : Json) : Except String Json := do
  let σ := FullShape.tinit (← decJV 64 (← j.getObjVal? "from"))
  let (σ, vs) ← (← arr j "sets").foldlM (fun (σ, vs) s => do
    let σ' := FullShape.tset σ (← rnum s "now") (← decJV 64 (← s.getObjVal? "value")) (← rnum s "delay")
      (← rnum s "duration") linear (if ← bfield s "custom" then some movingInterp else none)
    return (σ', vs ++ [encJV σ'.cur])) (σ, ([] : List Json))
  let ts ← (← arr j "frames").mapM getRat
  return Json.mkObj [("afterSet", Json.arr vs.toArray), ("values", Json.arr (tweenValueFrames σ ts).toArray)]

/-! ### invalidate -/

def iact (j : Json) : Except String FullStore.IAct := do
  match j with
  | .str "sub" => return .sub
  | _ => return .unsub (← nfield j "unsub")

def invalidate (j : Json) : Except String Json := do
  let v ← nfield j "value"
  let subs ← (← arr j "subs").mapM (fun s => do
    match s with
    | .arr a => a.toList.mapM iact
    | _ => throw "bad subscriber")
  let σ0 : FullStore.WS Nat := ⟨v, [], 0, []⟩
  let σ := subs.foldl FullStore.subscribe σ0
  let σ := FullStore.storeSet σ (← nfield j "set")
  return Json.mkObj [("log", Json.arr (σ.log.map (fun e => match e with
    | .inv i => Json.mkObj [("inv", i)]
    | .run i x => Json.mkObj [("run", Json.arr #[i, x])])).toArray)]

/-! ### derived -/

def derived (j : Json) : Except String Json := do
  let every ← nfield j "every"
  let add ← nfield j "add"
  let md ← nfield j "mod"
  let c : FullStore.DCfg Nat :=
    ⟨fun x => if every ≠ 0 ∧ x % every = 0 then some ((x + add) % md) else none, ← bfield j "cleanup"⟩
  let ops ← (← arr j "ops").mapM (fun o => match o with
    | .str "sub" => pure FullStore.DOp.sub
    | .str "unsub" => pure .unsub
    | _ => do return .set (← nfield o "set"))
  let σ := FullStore.drun c (FullStore.dinit (← nfield j "a0") (← nfield j "init")) ops
  return Json.mkObj [("log", Json.arr (σ.log.map (fun e => match e with
    | .fn x => Json.mkObj [("fn", x)]
    | .cleanup => Json.str "cleanup"
    | .run x => Json.mkObj [("run", x)])).toArray)]

/-! ### toStore -/

def tlog (l : List (FullStore.TEv Nat)) : Json :=
  Json.arr (l.map (fun e => match e with
    | .get => Json.str "get"
    | .run x => Json.mkObj [("run", x)])).toArray

def tostore (j : Json) : Except String Json := do
  let ops ← (← arr j "ops").mapM (fun o => match o with
    | .str "sub" => pure FullStore.TOp.sub
    | .str "unsub" => pure .unsub
    | .str "flush" => pure .flush
    | _ => do return .write (← nfield o "write"))
  let σ := FullStore.tinit (← nfield j "g0")
  return Json.mkObj [("spec", tlog (FullStore.trun .spec σ ops).log),
    ("ref", tlog (FullStore.trun .ref σ ops).log)]

/-! ### on -/

def on (j : Json) : Except String Json := do
  let path ← (← arr j "path").mapM (fun n => do
    let del ← match n.getObjVal? "del" with
      | .ok .null | .error _ => pure none
      | .ok (.bool b) => pure (some b)
      | .ok x => throw s!"bad del {x.compress}"
    return (⟨del, ← nfield n "ons"⟩ : FullEvents.Node))
  return Json.mkObj [("log", Json.arr ((FullEvents.dispatch path).map (fun e => match e with
    | .del i => Json.mkObj [("del", i)]
    | .on i m => Json.mkObj [("on", Json.arr #[i, m])])).toArray)]

/-! ### fromAction -/

def fromAction (j : Json) : Except String Json := do
  let ops ← (← arr j "ops").mapM (fun o => match o with
    | .str "change" => pure FullEvents.AOp.change
    | .str "cleanup" => pure .cleanup
    | _ => throw s!"bad operation {o.compress}")
  let σ := FullEvents.aRun (FullEvents.aInit (← bfield j "update") (← bfield j "destroy")) (.apply :: ops)
  return Json.mkObj [("log", Json.arr (σ.log.map (fun e => match e with
    | .fn => Json.str "fn"
    | .action => Json.str "action"
    | .update => Json.str "update"
    | .destroy => Json.str "destroy")).toArray)]

/-! ### svelte/reactivity/window -/

/-- The effect of the `window` kind: the export, whether the effect is alive, the version it last
    read, and the values it read. -/
def windowOp (st : FullWindow.EV Nat × Bool × Nat × List Nat) (o : Json) :
    Except String (FullWindow.EV Nat × Bool × Nat × List Nat) := do
  let (σ, alive, ver, seen) := st
  match o with
  | .str "flush" =>
    if alive && σ.cs.ver != ver then
      let σ := FullWindow.wrun σ [.teardown, .read true, .flush]
      return (σ, alive, σ.cs.ver, seen ++ [σ.value])
    else return (FullWindow.wstep σ .flush, alive, ver, seen)
  | .str "stop" =>
    if alive then return (FullWindow.wrun σ [.teardown, .flush], false, ver, seen)
    else return st
  | _ =>
    match o.getObjVal? "event" with
    | .ok (.str τ) => return (FullWindow.wstep σ (.event τ), alive, ver, seen)
    | _ => return (FullWindow.wstep σ (.host (← nfield o "host")), alive, ver, seen)

def window (j : Json) : Except String Json := do
  let evs ← (← arr j "events").mapM (fun e => match e with
    | .str s => pure s
    | _ => throw "bad event type")
  let v ← nfield j "value"
  let σ := FullWindow.wstep (FullWindow.winit v true evs) (.read true)
  let (σ, _, _, seen) ← (← arr j "ops").foldlM windowOp (σ, true, σ.cs.ver, [v])
  return Json.mkObj [("seen", Json.arr (seen.map toJson).toArray),
    ("listening", Json.bool (decide (FullWindow.listening σ.cs)))]

def fullCmd (j : Json) : Except String Json := do
  match ← j.getObjValAs? String "kind" with
  | "tween" => tween j
  | "easing" => easing j
  | "interpolate" => interpolate j
  | "spring" => spring j
  | "spring-value" => springValue j
  | "tween-value" => tweenValue j
  | "invalidate" => invalidate j
  | "derived" => derived j
  | "tostore" => tostore j
  | "on" => on j
  | "from-action" => fromAction j
  | "window" => window j
  | k => throw s!"unknown kind {k}"

end SvelteStdlib.FullCmd
