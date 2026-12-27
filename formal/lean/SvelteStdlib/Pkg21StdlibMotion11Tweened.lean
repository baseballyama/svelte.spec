/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-11: the store of `tweened` (sec-legacy-tweened).

  The values, the options objects with MergeTweenOptions, GetInterpolator and the frame tasks are those of Pkg21StdlibMotion09.lean, the class
  `Tween`; the store is that of Pkg21StdlibMotion11Store.lean. `callback` and `set` follow the steps of sec-legacy-tweened; that they do the same as
  those of a `Tween` is a theorem of Pkg21StdlibMotion11TweenedInv.lean. The command `tweened-store` runs `construct` and `step`.
  See spec/93-annex-d-formal/10-stdlib.md.
-/
import SvelteStdlib.Pkg21StdlibMotion09Delay
import SvelteStdlib.Pkg21StdlibMotion11Store

namespace SvelteStdlib
namespace Pkg21StdlibMotion11Tweened

open Motion Pkg21StdlibMotion01
open Pkg21StdlibMotion07 (PState)
open Pkg21StdlibMotion09 (Val Props Call Go Move Prom Host Callback Ret OVal merge moveOf callIp callDur callEase startLog ipName create abort runTask
  runFrame)
open Pkg21StdlibMotion11 (Out)

/-- Whether a value is an object or a function. (sec-safeequals) -/
def isObject : Val → Bool
  | .fn _ | .date _ _ | .arr _ _ | .obj _ _ => true
  | _ => false

/-- SafeNotEqual(a, b) (sec-safenotequal): after NaN, everything but NaN; after an object or a function, everything; else `a !== b`. -/
def safeNotEqual (a b : Val) : Bool := if a.isNaN then !b.isNaN else isObject a || !a.seq b

/-- The variables of `tweened` (sec-legacy-tweened): the value, the target value, the defaults, and the frame tasks, as indices; the calls of the
    functions of the options, the promises that `set` has returned, the store, and the arguments of the calls of the functions given to `update`. -/
structure Slots where
  val : Val
  tgt : Val
  defaults : Props
  mine : List Nat
  log : List Call
  proms : List Prom
  out : Out Val
  asked : List (Val × Val)

/-- The object that `tweened` returns, with its frame tasks. (sec-legacy-tweened) -/
abbrev St := Host Slots Move

/-- `tweened(value, defaults)` (sec-legacy-tweened). -/
def construct (value : Val) (defaults : Props) : St :=
  ⟨⟨value, value, defaults, [], [], [], Out.new safeNotEqual value, []⟩, [], []⟩

/-- "Set the value to v, perform the store's set with it". (sec-legacy-tweened steps 2, 5.b, 7.e and 7.f) -/
def Slots.write (s : Slots) (v : Val) : Slots := { s with val := v, out := s.out.write v }

/-- Step 7.b: the interpolator and the duration, from the first call at or after the start time on; `none` when a call throws. (sec-legacy-tweened) -/
def begin (i : Nat) (s : Slots) (m : Move) : Option (Slots × Go) :=
  match m.go with
  | some g => some (s, g)
  | none => (callIp m.ip s.val m.value).bind fun f => (callDur m.dur s.val m.value).map fun d =>
      ({ s with log := s.log ++ startLog i m s.val }, ⟨s.val, f, d⟩)

/-- The callback of step 7 (sec-legacy-tweened). The frame tasks that precede task `i` are those created before it. -/
def callback : Callback Slots Move := fun i now s m =>
  if now.lt m.start then some ⟨s, m, [], true⟩
  else (begin i s m).bind fun (s, g) =>
    let ab := s.mine.filter fun j => decide (j < i)
    let s := { s with mine := s.mine.filter fun j => !decide (j < i) }
    let m := { m with go := some g }
    let elapsed := now.sub m.start
    if g.dur.lt elapsed then some ⟨{ s.write m.value with mine := s.mine.filter (· != i) }, m, ab, false⟩
    else
      let x := elapsed.div g.dur
      (callEase m.ease x).bind fun e => (g.f e).map fun v =>
        ⟨{ s.write v with log := s.log ++ [.easing i m.ease.name x, .interpolator i (ipName m.ip) e] }, m, ab, true⟩

/-- Steps 2 and 5.b after the stops: the value changes at once, and the promise is resolved already. (sec-legacy-tweened) -/
def snap (w : St) (v : Val) : St :=
  { w with obj := { w.obj.write v with tgt := v, proms := w.obj.proms ++ [.resolved] } }

/-- `store.set(newValue, opts)` at the time `now` (sec-legacy-tweened). The returned promise is the last one of `proms`. -/
def set (w : St) (now : Dbl) (v : Val) (opts : Props) : St :=
  if w.obj.val.nullish then snap w v
  else
    let o := merge w.obj.defaults opts
    if o.duration.isZero then
      let w := w.obj.mine.foldl abort w
      snap { w with obj := { w.obj with mine := [] } } v
    else
      create { w with obj := { w.obj with
        tgt := v, mine := w.obj.mine ++ [w.tasks.length], proms := w.obj.proms ++ [.task w.tasks.length] } } (moveOf o now v)

/-- `store.update(fn, opts)` (sec-legacy-tweened); the Boolean is false when `fn` throws. -/
def update (w : St) (now : Dbl) (fn : Val → Val → Option Val) (opts : Props) : St × Bool :=
  let w' : St := { w with obj := { w.obj with asked := w.obj.asked ++ [(w.obj.tgt, w.obj.val)] } }
  match fn w.obj.tgt w.obj.val with
  | some v => (set w' now v opts, true)
  | none => (w', false)

/-- The state of the promise that the call `d` of `set` returned. (sec-legacy-tweened) -/
def promise (w : St) (d : Nat) : Option PState :=
  match w.obj.proms[d]? with
  | some .resolved => some .fulfilled
  | some (.task i) => (w.tasks[i]?).map (·.promise)
  | none => none

/-- What user code and the host do. `defaults` changes the object that `tweened` got to have these properties; `frame` has the order in which
    the host calls the callbacks. (sec-legacy-tweened, sec-frame-tasks) -/
inductive Op where
  | set (now : Dbl) (value : Val) (opts : Props)
  | update (now : Dbl) (fn : Val → Val → Option Val) (opts : Props)
  | defaults (o : Props)
  | subscribe
  | unsubscribe (h : Nat)
  | frame (now : Dbl) (sched : List Nat)

/-- The result of an operation: nothing, the promise with an index, the number of a subscriber, or the exception of the function given to
    `update`. (sec-legacy-tweened) -/
inductive Res where
  | none
  | promise (d : Nat)
  | subscriber (h : Nat)
  | threw

/-- The state with another store. -/
def withOut (w : St) (o : Out Val) : St := { w with obj := { w.obj with out := o } }

/-- One operation; `none` when a callback throws, after which the behavior is implementation-defined. (sec-legacy-tweened, sec-runframetasks) -/
def step (w : St) : Op → Option (St × Res)
  | .set now v o => some (set w now v o, .promise w.obj.proms.length)
  | .update now fn o =>
    match update w now fn o with
    | (w', true) => some (w', .promise w.obj.proms.length)
    | (w', false) => some (w', .threw)
  | .defaults o => some ({ w with obj := { w.obj with defaults := o } }, .none)
  | .subscribe => some (withOut w w.obj.out.subscribe, .subscriber w.obj.out.count)
  | .unsubscribe h => some (withOut w (w.obj.out.unsubscribe h), .none)
  | .frame now sched => (runFrame callback now sched w).map fun w => (w, .none)

/-- The state after a program, `none` when a callback throws. (sec-legacy-tweened) -/
def run (w : St) : List Op → Option St
  | [] => some w
  | op :: ops => (step w op).bind fun r => run r.1 ops

/-- The states that programs reach. (sec-legacy-tweened) -/
def Reach (w : St) : Prop := ∃ v o ops, run (construct v o) ops = some w

end Pkg21StdlibMotion11Tweened
end SvelteStdlib
