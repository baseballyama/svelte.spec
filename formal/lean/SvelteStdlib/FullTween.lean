/-
  Annex D (SvelteStdlib, area "full"): movements of a `Tween` that supersede each other
  (sec-tween-set, sec-frame-tasks), and the `tweened` store (sec-legacy-tweened), over an ordered
  field `F` (the executable uses `Rat`). Values are numbers; the interpolator is GetInterpolator
  of two numbers (`lerp`, SvelteStdlib/Motion.lean); the easing of each `set` is a function of the
  model.

  Two machines are defined: the one of this document (`Pol.spec`: a starting movement aborts every
  earlier movement, a `set` with duration 0 aborts every movement) and the one of the reference
  implementation 5.59.2 (`Pol.ref`: each movement aborts only the movement of the `set`
  immediately before it, and a `set` with duration 0 only the movement of the last `set`), whose
  divergence is described by the note of sec-tween-set and Annex F.
-/
import SvelteStdlib.Motion

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace FullTween

open Lean.Grind Motion

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F] [OrderedRing F]
  [DecidableEq F] [DecidableLT F]

/-- The frame task of one movement (step 8 of Tween.prototype.set, sec-createframetask): the index
    of its `set` (`id`), the index of the `set` before it whose task it aborts in the reference
    (`prev`), the start time (step 6), the duration, the easing, the target `value` of its `set`,
    whether it has started (step 7) and the value of `current` when it started (`from`). -/
structure Task (F : Type) where
  id : Nat
  prev : Option Nat
  start : F
  dur : F
  ease : F → F
  value : F
  started : Bool
  frm : F

/-- The machine of this document or of the reference implementation. (sec-tween-set) -/
inductive Pol where
  | spec
  | ref
  deriving DecidableEq, Repr

/-- A `Tween` (sec-tween): [[Current]] (`cur`), [[Target]] (`tgt`), [[Tasks]] (`tasks`, the
    active frame tasks in creation order), the number of `set` calls so far (`n`), and the task of
    the last `set` (`last`, used by the reference only). -/
structure St (F : Type) where
  cur : F
  tgt : F
  tasks : List (Task F)
  n : Nat
  last : Option Nat

/-- `new Tween(value)` (sec-tween-constructor). -/
def init (v : F) : St F := ⟨v, v, [], 0, none⟩

/-- `set(value, { delay, duration, easing })` at time `now` (sec-tween-set), with options already
    merged (MergeTweenOptions, sec-mergetweenoptions). Step 5 (a duration of 0): the spec aborts
    every task, the reference only the task of the last `set`. Otherwise steps 6 to 9 append a
    new task. -/
def set (pol : Pol) (σ : St F) (now value delay dur : F) (ease : F → F) : St F :=
  if dur = 0 then
    { σ with tgt := value, cur := value, n := σ.n + 1,
             tasks := match pol with
               | .spec => []
               | .ref => σ.tasks.filter (fun t => some t.id != σ.last) }
  else
    { σ with tgt := value, n := σ.n + 1, last := some σ.n,
             tasks := σ.tasks ++ [⟨σ.n, σ.last, now + delay, dur, ease, value, false, 0⟩] }

/-- The steps of the callback of one frame task at time `now` (step 8 of Tween.prototype.set):
    `cur` is [[Current]], `kept` the tasks before it that are still active. Returns the new
    [[Current]], the new `kept`, and whether the task stays active. -/
def runTask (pol : Pol) (now cur : F) (kept : List (Task F)) (t : Task F) :
    F × List (Task F) × Option (Task F) :=
  if now < t.start then (cur, kept, some t)
  else
    let (t, kept) :=
      if t.started then (t, kept)
      else ({ t with started := true, frm := cur },
            match pol with
            | .spec => []
            | .ref => kept.filter (fun k => some k.id != t.prev))
    let elapsed := now - t.start
    if t.dur < elapsed then (t.value, kept, none)
    else (lerp t.frm t.value (t.ease (elapsed / t.dur)), kept, some t)

/-- RunFrameTasks (sec-runframetasks): the frame tasks run in creation order with the same time;
    a task aborted by a later task in the same frame has already run. -/
def runTasks (pol : Pol) (now cur : F) (kept : List (Task F)) : List (Task F) → F × List (Task F)
  | [] => (cur, kept)
  | t :: rest =>
    let r := runTask pol now cur kept t
    runTasks pol now r.1 (match r.2.2 with | some t' => r.2.1 ++ [t'] | none => r.2.1) rest

/-- An animation frame at time `now`. (sec-tween-set, sec-createframetask) -/
def frame (pol : Pol) (σ : St F) (now : F) : St F :=
  let r := runTasks pol now σ.cur [] σ.tasks
  { σ with cur := r.1, tasks := r.2 }

/-- The events of a program: a `set` and an animation frame. (sec-tween-set) -/
inductive Ev (F : Type) where
  | set (now value delay dur : F) (ease : F → F)
  | frame (now : F)

/-- One operation (sec-tween-set). -/
def step (pol : Pol) (σ : St F) : Ev F → St F
  | .set now v d dur e => set pol σ now v d dur e
  | .frame now => frame pol σ now

/-- A sequence of operations (sec-tween-set). -/
def run (pol : Pol) (σ : St F) : List (Ev F) → St F
  | [] => σ
  | e :: es => run pol (step pol σ e) es

/-- The invariant of the machine of this document: only the first active task can have started
    (a task aborts every earlier task when it starts, and new tasks are appended); when no task
    is active, `current` is the target; otherwise the last active task moves to the target. (sec-tween-set) -/
structure Inv (σ : St F) : Prop where
  head : ∀ t ∈ σ.tasks.tail, t.started = false
  idle : σ.tasks = [] → σ.cur = σ.tgt
  lastv : ∀ t, σ.tasks.getLast? = some t → t.value = σ.tgt

/-- The `tweened` store (sec-legacy-tweened): the callback of a frame task differs from that of
    `Tween` only in step 7.c, which aborts the earlier tasks in every frame of the movement and not
    only in its first one. -/
def runTaskT (now cur : F) (kept : List (Task F)) (t : Task F) :
    F × List (Task F) × Option (Task F) :=
  if now < t.start then (cur, kept, some t)
  else
    let t := if t.started then t else { t with started := true, frm := cur }
    let elapsed := now - t.start
    if t.dur < elapsed then (t.value, [], none)
    else (lerp t.frm t.value (t.ease (elapsed / t.dur)), [], some t)

/-- RunFrameTasks for the frame tasks of a `tweened` store. (sec-legacy-tweened) -/
def runTasksT (now cur : F) (kept : List (Task F)) : List (Task F) → F × List (Task F)
  | [] => (cur, kept)
  | t :: rest =>
    let r := runTaskT now cur kept t
    runTasksT now r.1 (match r.2.2 with | some t' => r.2.1 ++ [t'] | none => r.2.1) rest

/-- An animation frame of a `tweened` store. (sec-legacy-tweened step 7.c) -/
def frameT (σ : St F) (now : F) : St F :=
  let r := runTasksT now σ.cur [] σ.tasks
  { σ with cur := r.1, tasks := r.2 }

/-- The `set` of a `tweened` store whose value is a number (sec-legacy-tweened, steps 4 to 9): as
    the `set` of a `Tween` of this document (step 5 aborts every task). -/
def stepT (σ : St F) : Ev F → St F
  | .set now v d dur e => set .spec σ now v d dur e
  | .frame now => frameT σ now

/-- A sequence of operations (sec-legacy-tweened). -/
def runT (σ : St F) : List (Ev F) → St F
  | [] => σ
  | e :: es => runT (stepT σ e) es

end FullTween
end SvelteStdlib
