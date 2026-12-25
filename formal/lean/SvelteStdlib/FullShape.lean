/-
  Annex D (SvelteStdlib, area "full"): `Spring` and `Tween` with values of any type, over the
  JavaScript values `JV` of SvelteStdlib/FullInterp.lean.

  - SpringStep (sec-springstep) for Date objects, arrays and plain objects, whose shape is that of
    the target (lib.motion.spring.shape), and the class with such values (`VSt`, sec-springupdate,
    sec-springframe).
  - `Tween.prototype.set` (sec-tween-set) with the `interpolate` option, and its case for a
    current value that is `undefined` or `null` (lib.motion.tween.nullish-current).

  Results that the model does not describe are kept apart from exceptions (`Fail`): a component
  whose types do not match (a number moving towards a string, an array towards a number), where
  SpringStep converts with ToNumber or enumerates keys, a target that is NaN, and a current value `null`
  (implementation-defined, Annex E).
-/
import SvelteStdlib.FullInterp
import SvelteStdlib.FullSpring

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace FullShape

open Lean.Grind Motion FullInterp FullInterp.JV

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F] [OrderedRing F]
  [DecidableEq F] [DecidableLT F]

/-- Why a frame has no result: it throws an Error (step 4 of SpringStep, step 2 of
    GetInterpolator), or the model does not describe the values. (sec-springstep) -/
inductive Fail where
  | throws
  | unmodelled
  deriving DecidableEq, Repr

/-- The number or the time value of a number or Date object. (sec-springstep, step 1.a) -/
def numOf : JV F → Option F
  | num x | date x => some x
  | _ => none

/-- The property `k` of a value, `none` when it has no such property. (sec-springstep step 3.b) -/
def key? (a : JV F) (k : String) : Option (JV F) :=
  match a with
  | obj kvs => (kvs.find? (fun p => p.1 == k)).map (·.2)
  | _ => none

/-- The element `i` of a value, `none` when it has no such element. (sec-springstep step 2) -/
def idx? (a : JV F) (i : Nat) : Option (JV F) :=
  match a with
  | arr xs => xs[i]?
  | _ => none

/-- SpringStep (sec-springstep) for a current value that is not an array or object (steps 1 and
    4), or whose target is not a value of the same kind (not described). -/
def leaf (ctx : SCtx F) (last cur tgt : JV F) : Except Fail (JV F × Bool) :=
  match cur with
  | JV.undef | JV.str _ | JV.bool _ => .error .throws
  | JV.num x =>
    match numOf last, numOf tgt with
    | some l, some t =>
      .ok (if (springStep ctx l x t).2 then tgt else JV.num (springStep ctx l x t).1, (springStep ctx l x t).2)
    | _, _ => .error .unmodelled
  | JV.date x =>
    match numOf last, numOf tgt with
    | some l, some t =>
      .ok (if (springStep ctx l x t).2 then tgt else JV.date (springStep ctx l x t).1, (springStep ctx l x t).2)
    | _, _ => .error .unmodelled
  | _ => .error .unmodelled

mutual
/-- SpringStep(ctx, last, current, target) (sec-springstep): the next value and whether every
    component settled (ctx.[[Settled]]). -/
def stepV (ctx : SCtx F) (last cur : JV F) : JV F → Except Fail (JV F × Bool)
  | JV.arr bs =>
    match cur with
    | JV.arr cs => (stepArr ctx last (JV.arr cs) 0 bs).map (fun r => (JV.arr r.1, r.2))
    | c => leaf ctx last c (JV.arr bs)
  | JV.obj kvs =>
    match cur with
    | JV.obj cs => (stepObj ctx last (JV.obj cs) kvs).map (fun r => (JV.obj r.1, r.2))
    | c => leaf ctx last c (JV.obj kvs)
  | t => leaf ctx last cur t
termination_by structural tgt => tgt

/-- Step 2 of SpringStep, from index `i` of the target: an element that `cur` does not have is the
    element of the target. (sec-springstep) -/
def stepArr (ctx : SCtx F) (last cur : JV F) (i : Nat) : List (JV F) → Except Fail (List (JV F) × Bool)
  | [] => .ok ([], true)
  | b :: bs =>
    match idx? cur i with
    | none => (stepArr ctx last cur (i + 1) bs).map (fun r => (b :: r.1, r.2))
    | some c =>
      match stepV ctx ((idx? last i).getD c) c b with
      | .error e => .error e
      | .ok v => (stepArr ctx last cur (i + 1) bs).map (fun r => (v.1 :: r.1, v.2 && r.2))
termination_by structural bs => bs

/-- Step 3 of SpringStep, for the keys of the target in order: a property that `cur` does not have
    is the property of the target. (sec-springstep) -/
def stepObj (ctx : SCtx F) (last cur : JV F) : List (String × JV F) → Except Fail (List (String × JV F) × Bool)
  | [] => .ok ([], true)
  | (k, b) :: kvs =>
    match key? cur k with
    | none => (stepObj ctx last cur kvs).map (fun r => ((k, b) :: r.1, r.2))
    | some c =>
      match stepV ctx ((key? last k).getD c) c b with
      | .error e => .error e
      | .ok v => (stepObj ctx last cur kvs).map (fun r => ((k, v.1) :: r.1, v.2 && r.2))
termination_by structural kvs => kvs
end

/-! ### The class -/

/-- A `Spring` whose values are of any type (sec-spring), as `FullSpring.St` for numbers. -/
structure VSt (F : Type) where
  cur : JV F
  tgt : JV F
  k : F
  c : F
  p : F
  last : Option (JV F)
  lastTime : F
  im : F
  mom : F
  task : Bool

/-- `new Spring(value, options)` (sec-spring-constructor), with the options already clamped. -/
def vinit (v : JV F) (k c p : F) : VSt F := ⟨v, v, k, c, p, none, 0, 1, 0, false⟩

/-- `set(value, { instant, preserveMomentum })` at time `now` (sec-spring-set, sec-springupdate);
    step 3 also when `current` is `undefined`. Promises are not modelled. -/
def vset (σ : VSt F) (now : F) (value : JV F) (instant : Bool) (mom : Option F) : VSt F :=
  if instant || (match σ.cur with | undef => true | _ => false) then
    { σ with task := false, tgt := value, cur := value, last := some value }
  else
    let σ := match mom with
      | some m => { σ with im := 0, mom := m }
      | none => σ
    let σ := { σ with tgt := value }
    if σ.task then σ else { σ with lastTime := now, task := true }

/-- The record ctx of SpringFrame (sec-springframe, steps 1 to 3) at time `now`. -/
def vctx (σ : VSt F) (now : F) : SCtx F :=
  ⟨FullSpring.recover σ.im σ.mom, σ.k, σ.c, σ.p,
    (if 1000 / 30 < now - σ.lastTime then 1000 / 30 else now - σ.lastTime) * 60 / 1000⟩

/-- SpringFrame(S, now) (sec-springframe). -/
def vframe (σ : VSt F) (now : F) : Except Fail (VSt F) :=
  if !σ.task then .ok σ
  else (stepV (vctx σ now) (σ.last.getD σ.cur) σ.cur σ.tgt).map (fun r =>
    { σ with im := FullSpring.recover σ.im σ.mom, last := some σ.cur, lastTime := now, cur := r.1, task := !r.2 })

/-- A `Spring` with a number as a `Spring` with a value (sec-spring). -/
def embed (σ : FullSpring.St F) : VSt F :=
  ⟨num σ.cur, num σ.tgt, σ.k, σ.c, σ.p, σ.last.map num, σ.lastTime, σ.im, σ.mom, σ.task⟩

/-! ### Tween -/

/-- An interpolate function: `none` when it throws. (sec-tween-options) -/
abbrev Interp (F : Type) := JV F → JV F → Option (F → JV F)

/-- The frame task of one movement (step 8 of Tween.prototype.set, sec-tween-set): start time,
    duration, easing, interpolate function, target, and the interpolator once it has started. -/
structure VTask (F : Type) where
  start : F
  dur : F
  ease : F → F
  ip : Interp F
  value : JV F
  go : Option (F → JV F)

/-- A `Tween` (sec-tween): [[Current]], [[Target]] and [[Tasks]] in creation order. -/
structure TV (F : Type) where
  cur : JV F
  tgt : JV F
  tasks : List (VTask F)

/-- `new Tween(value)` (sec-tween-constructor). -/
def tinit (v : JV F) : TV F := ⟨v, v, []⟩

/-- `set(value, options)` at time `now` with options already merged (sec-tween-set, steps 2 to 9);
    `ip` is `none` when no `interpolate` option is in effect (GetInterpolator). -/
def tset (σ : TV F) (now : F) (value : JV F) (delay dur : F) (ease : F → F) (ip : Option (Interp F)) : TV F :=
  if dur = 0 ∨ (isNullish σ.cur = true ∧ ip.isNone = true) then ⟨value, value, []⟩
  else { σ with tgt := value, tasks := σ.tasks ++ [⟨now + delay, dur, ease, ip.getD interp, value, none⟩] }

/-- The callback of one frame task (step 8 of Tween.prototype.set, sec-tween-set), as
    `FullTween.runTask .spec`; `none` when the interpolate function throws. -/
def trunTask (now : F) (cur : JV F) (kept : List (VTask F)) (t : VTask F) :
    Option (JV F × List (VTask F)) :=
  if now < t.start then some (cur, kept ++ [t])
  else
    let r : Option ((F → JV F) × List (VTask F)) := match t.go with
      | some g => some (g, kept)
      | none => (t.ip cur t.value).map (fun g => (g, []))
    r.map (fun (g, kept) =>
      if t.dur < now - t.start then (t.value, kept)
      else (g (t.ease ((now - t.start) / t.dur)), kept ++ [{ t with go := some g }]))

/-- RunFrameTasks (sec-runframetasks) for the tasks of the tween. (sec-tween-set) -/
def trunTasks (now : F) (cur : JV F) (kept : List (VTask F)) : List (VTask F) → Option (JV F × List (VTask F))
  | [] => some (cur, kept)
  | t :: rest => (trunTask now cur kept t).bind (fun r => trunTasks now r.1 r.2 rest)

/-- An animation frame at time `now`; `none` when it throws. (sec-tween-set) -/
def tframe (σ : TV F) (now : F) : Option (TV F) :=
  (trunTasks now σ.cur [] σ.tasks).map (fun r => { σ with cur := r.1, tasks := r.2 })

/-- Frames at the given times. (sec-tween-set) -/
def tframes (σ : TV F) : List F → Option (TV F)
  | [] => some σ
  | t :: ts => (tframe σ t).bind (fun σ => tframes σ ts)

end FullShape
end SvelteStdlib
