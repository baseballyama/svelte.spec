/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-11: the store of `spring` (sec-legacy-spring): its properties, `set` with an
  options object, `update`, `subscribe`, its frame tasks, and the promises that `set` returns.

  SpringStep, the Number values and the frame tasks are those of Pkg21StdlibMotion07.lean, the class `Spring`; the store is that
  of Pkg21StdlibMotion11Store.lean. The state follows the private variables of sec-legacy-spring: the cancel flag, the current token,
  the inverse mass and its recovery rate. A program (`Op`) calls `set` and `update`, reads and assigns the properties, subscribes and
  unsubscribes, lets animation frames run, and lets the microtasks run, in any order.
  The command `spring-store` runs `construct` and `step`. The store of `tweened` is in Pkg21StdlibMotion11Tweened.lean.
  See spec/93-annex-d-formal/10-stdlib.md.
-/
import SvelteStdlib.Pkg21StdlibMotion07Frames
import SvelteStdlib.Pkg21StdlibMotion11Store

namespace SvelteStdlib
namespace Pkg21StdlibMotion11

open Motion Pkg21StdlibMotion01
open Pkg21StdlibMotion07 (Val Js PState Task Ctx stepV settleP recover timeStep elapsed)

/-! ### SafeNotEqual -/

/-- IsStrictlyEqual (ECMA-262 7.2.15) for primitive values and functions; false for two objects, for which SafeNotEqual does not need it.
    (sec-safeequals) -/
def strictEq : Val → Val → Bool
  | .undef, .undef => true
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .num x, .num y => x.seq y
  | .str a, .str b => a == b
  | .fn a, .fn b => a == b
  | _, _ => false

/-- Whether a value is an object or a function. (sec-safeequals) -/
def isObject : Val → Bool
  | .fn _ | .date _ | .arr _ | .obj _ => true
  | _ => false

/-- Whether a value is NaN. (sec-safeequals) -/
def isNaN : Val → Bool
  | .num .nan => true
  | _ => false

/-- SafeNotEqual(a, b) (sec-safenotequal): after NaN, everything but NaN; after an object or a function, everything; else `a !== b`. -/
def safeNotEqual (a b : Val) : Bool := if isNaN a then !isNaN b else isObject a || !strictEq a b

/-! ### The object -/

/-- The properties of an options object, as Get gives them: `undefined` for one that the object does not have. An omitted options argument
    is an empty object (sec-legacy-spring). -/
abbrev Props := String → Val

/-- The writable data properties `stiffness`, `damping` and `precision`. (sec-legacy-spring) -/
inductive Slot where
  | stiffness | damping | precision
deriving DecidableEq, Repr

/-- The object that `spring` returns, with its private state (sec-legacy-spring), its store, the frame tasks it has created and the promises that
    its calls of `set` have returned. `task` is the frame task as an index. The `d`-th call of `set` has the token `d`, and returns the
    promise `d`. `jobs` is the microtasks of step 6, for the token of the call. `asked` has the arguments of the calls of the functions given to
    `update`. -/
structure St where
  val : Val
  tgt : Val
  k : Val
  c : Val
  p : Val
  last : Val
  lastTime : Dbl
  task : Option Nat
  cancel : Bool
  token : Option Nat
  im : Dbl
  r : Dbl
  tasks : List Task
  proms : List PState
  jobs : List Nat
  out : Out Val
  asked : List (Val × Val)

/-- The value, or a default if it is `undefined`. (sec-legacy-spring) -/
def orElse (v : Val) (d : Dbl) : Val := if v.isUndef then .num d else v

/-- `spring(value, opts)` (sec-legacy-spring). The last time is not read before it is set. -/
def construct (value : Val) (opts : Props) : St :=
  { val := value, tgt := value, k := orElse (opts "stiffness") (litD 15 2), c := orElse (opts "damping") (litD 8 1),
    p := orElse (opts "precision") (litD 1 2), last := value, lastTime := .nan, task := none, cancel := false, token := none,
    im := litD 1 0, r := litD 0 0, tasks := [], proms := [], jobs := [], out := Out.new safeNotEqual value, asked := [] }

/-- `x >= 1` (ECMA-262 13.10): false for NaN. (sec-legacy-spring step 3) -/
def atLeastOne (x : Dbl) : Bool := (litD 1 0).lt x || (litD 1 0).seq x

/-- The condition of step 3. (sec-legacy-spring) -/
def immediate (J : Js) (w : St) (o : Props) : Bool :=
  w.val.nullish || (o "hard").truthy || (atLeastOne (J.num w.k) && atLeastOne (J.num w.c))

/-- Step 4.a: 0.5 for `true`, and else ToNumber of the option. (sec-legacy-spring) -/
def softRate (J : Js) : Val → Dbl
  | .bool true => litD 5 1
  | v => J.num v

/-- Step 4. (sec-legacy-spring) -/
def soften (J : Js) (w : St) (o : Props) : St :=
  if (o "soft").truthy then { w with r := (litD 1 0).div ((softRate J (o "soft")).mul (litD 60 0)), im := litD 0 0 } else w

/-- Step 5.a and CreateFrameTask in step 5.b, if the frame task is empty. (sec-legacy-spring) -/
def start (w : St) (now : Dbl) : St :=
  match w.task with
  | some _ => w
  | none => { w with lastTime := now, cancel := false, task := some w.tasks.length, tasks := w.tasks ++ [⟨true, []⟩] }

/-- Step 6: the reaction to the promise of the frame task, for the token `d`, and the new promise. (sec-legacy-spring) -/
def await (w : St) (d : Nat) : St :=
  { w with proms := w.proms ++ [.pending],
           tasks := match w.task with
             | some i => w.tasks.modify i fun t => { t with waits := t.waits ++ [d] }
             | none => w.tasks }

/-- `store.set(newValue, setOpts)` at the time `now` (sec-legacy-spring). The returned promise is the last one of `proms`. -/
def set (J : Js) (w : St) (now : Dbl) (v : Val) (o : Props) : St :=
  let d := w.proms.length
  let w := { w with tgt := v, token := some d }
  if immediate J w o then
    { w with cancel := true, lastTime := now, last := v, val := v, out := w.out.write v, proms := w.proms ++ [.fulfilled] }
  else await (start (soften J w o) now) d

/-- The callback of step 5.b (sec-legacy-spring): the state, and the Boolean that it returns; `none` when SpringStep throws or its result is
    implementation-defined. -/
def callback (J : Js) (now : Dbl) (w : St) : Option (St × Bool) :=
  if w.cancel then some ({ w with cancel := false, task := none }, false)
  else
    let im := recover w.r w.im
    let x : Ctx := ⟨im, J.num w.k, J.num w.c, w.p, timeStep (elapsed now w.lastTime)⟩
    match stepV J x w.last w.val w.tgt with
    | .error _ => none
    | .ok (next, settled) =>
      some ({ w with im := im, lastTime := now, last := w.val, val := next, out := w.out.write next,
                     task := if settled then none else w.task }, !settled)

/-- RunFrameTask(task, now) (sec-runframetasks) for the task `i`, if it is active. The fulfillment of its promise queues the microtasks of the
    calls of `set` that wait for it. -/
def runTask (J : Js) (now : Dbl) (w : St) (i : Nat) : Option St :=
  match w.tasks[i]? with
  | some t =>
    if t.active then
      (callback J now w).map fun r =>
        if r.2 then r.1
        else { r.1 with tasks := r.1.tasks.modify i (fun t => { t with active := false }), jobs := r.1.jobs ++ t.waits }
    else some w
  | none => some w

/-- The frame tasks of a list, in order. (sec-runframetasks) -/
def runTasks (J : Js) (now : Dbl) : List Nat → St → Option St
  | [], w => some w
  | i :: is, w => (runTask J now w i).bind (runTasks J now is)

/-- An animation frame: every active frame task that existed before it. (sec-runframetasks) -/
def frame (J : Js) (w : St) (now : Dbl) : Option St := runTasks J now (List.range w.tasks.length) w

/-- One microtask of step 6: the promise of the call with the token `d` is resolved if the current token is still `d`. (sec-legacy-spring) -/
def job (w : St) (d : Nat) : St := if w.token = some d then { w with proms := settleP w.proms d .fulfilled } else w

/-- The microtasks run. (sec-legacy-spring step 6) -/
def microtasks (w : St) : St := w.jobs.foldl job { w with jobs := [] }

/-- `store.update(fn, setOpts)` (sec-legacy-spring); `none` when `fn` throws. -/
def update (J : Js) (w : St) (now : Dbl) (fn : Val → Val → Option Val) (o : Props) : St × Bool :=
  let w' := { w with asked := w.asked ++ [(w.tgt, w.val)] }
  match fn w.tgt w.val with
  | some v => (set J w' now v o, true)
  | none => (w', false)

/-- The value of a property. (sec-legacy-spring) -/
def St.get (w : St) : Slot → Val
  | .stiffness => w.k
  | .damping => w.c
  | .precision => w.p

/-- An assignment of a property. (sec-legacy-spring) -/
def St.assign (w : St) (a : Slot) (v : Val) : St :=
  match a with
  | .stiffness => { w with k := v }
  | .damping => { w with c := v }
  | .precision => { w with p := v }

/-! ### Programs -/

/-- What user code and the host do. `set` and `update` are at the current time `now`. (sec-legacy-spring) -/
inductive Op where
  | set (now : Dbl) (value : Val) (o : Props)
  | update (now : Dbl) (fn : Val → Val → Option Val) (o : Props)
  | read (a : Slot)
  | assign (a : Slot) (v : Val)
  | subscribe
  | unsubscribe (h : Nat)
  | frame (now : Dbl)
  | micro

/-- The result of an operation: nothing, the promise with an index, a value, the number of a subscriber, or the exception of the function given
    to `update`. (sec-legacy-spring) -/
inductive Res where
  | none
  | promise (d : Nat)
  | value (v : Val)
  | subscriber (h : Nat)
  | threw

/-- One operation; `none` for a frame whose callback throws, after which the behavior is implementation-defined. (sec-legacy-spring, sec-runframetasks) -/
def step (J : Js) (w : St) : Op → Option (St × Res)
  | .set now v o => some (set J w now v o, .promise w.proms.length)
  | .update now fn o =>
    match update J w now fn o with
    | (w', true) => some (w', .promise w.proms.length)
    | (w', false) => some (w', .threw)
  | .read a => some (w, .value (w.get a))
  | .assign a v => some (w.assign a v, .none)
  | .subscribe => some ({ w with out := w.out.subscribe }, .subscriber w.out.count)
  | .unsubscribe h => some ({ w with out := w.out.unsubscribe h }, .none)
  | .frame now => (frame J w now).map fun w => (w, .none)
  | .micro => some (microtasks w, .none)

/-- The state after a program, `none` when a frame throws. (sec-legacy-spring) -/
def run (J : Js) (w : St) : List Op → Option St
  | [] => some w
  | op :: ops => (step J w op).bind fun r => run J r.1 ops

/-- Whether the store is moving: the frame task is not empty. (sec-legacy-spring) -/
def St.moving (w : St) : Bool := w.task.isSome

/-- An immediate `set` was called while the store was moving, and no frame has run since: a further `set` has an implementation-defined outcome.
    (sec-legacy-spring) -/
def St.stopping (w : St) : Bool := w.task.isSome && w.cancel

/-- The states that programs reach. (sec-legacy-spring) -/
def Reach (J : Js) (w : St) : Prop := ∃ v o ops, run J (construct v o) ops = some w

end Pkg21StdlibMotion11
end SvelteStdlib
