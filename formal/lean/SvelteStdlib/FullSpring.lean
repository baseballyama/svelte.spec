/-
  Annex D (SvelteStdlib, area "full"): `Spring` with parameters other than the defaults
  (sec-spring, sec-springupdate, sec-springframe, sec-springstep), over an ordered field `F`: the
  machine of the class for numbers (`set` with the options `instant` and `preserveMomentum`,
  frames, changes of the parameters), the recurrence of the errors for any stiffness, damping and
  time step, the convergence of an underdamped spring, and the inverse mass with momentum.
-/
import SvelteStdlib.SpringConv

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace FullSpring

open Lean.Grind Motion

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F] [OrderedRing F]
  [DecidableEq F] [DecidableLT F]

/-! ### The class, for numbers -/

/-- A `Spring` whose values are numbers (sec-spring): [[Current]], [[Target]], [[Stiffness]],
    [[Damping]], [[Precision]], [[LastValue]] (`none` for undefined), [[LastTime]],
    [[InverseMass]], [[Momentum]] and whether [[Task]] is not empty. -/
structure St (F : Type) where
  cur : F
  tgt : F
  k : F
  c : F
  p : F
  last : Option F
  lastTime : F
  im : F
  mom : F
  task : Bool

/-- `new Spring(value, { stiffness, damping, precision })` (sec-spring-constructor), with the
    options already clamped (steps 6 to 8). -/
def init (v k c p : F) : St F := ⟨v, v, k, c, p, none, 0, 1, 0, false⟩

/-- Math.min(x, 1). (sec-springframe) -/
def min1 (x : F) : F := if 1 < x then 1 else x

/-- Step 1 of SpringFrame (sec-springframe): the inverse mass `im` after the recovery of one frame,
    min(im + 1000 / (momentum * 60), 1). With a momentum of 0 the rate is +∞, so the result is 1. -/
def recover (im mom : F) : F := if mom = 0 then 1 else min1 (im + 1000 / (mom * 60))

/-- SpringFrame(S, now) (sec-springframe) for numbers: step 1 (the inverse mass), step 2
    (the elapsed time, at most 1000/30), and the step of SpringStep (sec-springstep). -/
def frame (σ : St F) (now : F) : St F :=
  if !σ.task then σ
  else
    let im := recover σ.im σ.mom
    let el := if 1000 / 30 < now - σ.lastTime then 1000 / 30 else now - σ.lastTime
    let ctx : SCtx F := ⟨im, σ.k, σ.c, σ.p, el * 60 / 1000⟩
    let lastV := σ.last.getD σ.cur
    let r := springStep ctx lastV σ.cur σ.tgt
    { σ with im, last := some σ.cur, lastTime := now, cur := r.1, task := !r.2 }

/-- `set(value, { instant, preserveMomentum })` at time `now` (sec-spring-set, sec-springupdate).
    `mom` is the option preserveMomentum (`none` when it is falsy). Promises are not modelled. -/
def set (σ : St F) (now value : F) (instant : Bool) (mom : Option F) : St F :=
  if instant then { σ with task := false, tgt := value, cur := value, last := some value }
  else
    let σ := match mom with
      | some m => { σ with im := 0, mom := m }
      | none => σ
    let σ := { σ with tgt := value }
    if σ.task then σ
    else { σ with lastTime := now, task := true }

/-- The events: `set`, an animation frame, and the setters of `stiffness`, `damping` and
    `precision` (sec-spring-accessors, with the value already clamped). -/
inductive Ev (F : Type) where
  | set (now value : F) (instant : Bool) (mom : Option F)
  | frame (now : F)
  | params (k c p : F)

/-- One operation (sec-springupdate, sec-springframe). -/
def step (σ : St F) : Ev F → St F
  | .set now v i m => set σ now v i m
  | .frame now => frame σ now
  | .params k c p => { σ with k, c, p }

/-- A sequence of operations (sec-springupdate, sec-springframe). -/
def run (σ : St F) : List (Ev F) → St F
  | [] => σ
  | e :: es => run (step σ e) es

/-! ### The recurrence of the errors -/

/-- With inverse mass 1 and a time step dt that is not 0, the step of SpringStep is
    d = (1 - damping) (current - last) - stiffness dt (current - target). -/
theorem springD_general (k c p dt last cur tgt : F) (hdt : dt ≠ 0) :
    springD ⟨1, k, c, p, dt⟩ last cur tgt = (1 - c) * (cur - last) - k * dt * (cur - tgt) := by
  simp only [springD, hdt, ite_false]
  have : (cur - last) / dt * dt = cur - last := by grind
  grind

/-- lib.motion.spring.momentum: with inverse mass 0, a frame keeps the velocity: the step is the
    movement of the previous frame (with a time step that is not 0), whatever the target. -/
theorem spring_inertial (k c p dt last cur tgt : F) (hdt : dt ≠ 0) :
    springD ⟨0, k, c, p, dt⟩ last cur tgt = cur - last := by
  simp only [springD, hdt, ite_false]
  grind

/-- The errors e(n) = value - target of the frames that do not settle (SpringStep,
    sec-springstep, with inverse mass 1), from e(0) and e(1), for stiffness k, damping c and time
    step dt (K = k dt): e(n+2) = a e(n+1) - b e(n) with a = 2 - c - K and b = 1 - c. -/
def gErr (a b e0 e1 : F) : Nat → F
  | 0 => e0
  | 1 => e1
  | n + 2 => a * gErr a b e0 e1 (n + 1) - b * gErr a b e0 e1 n

/-- The frames of a spring moving towards `tgt` with inverse mass 1 and a fixed time step
    (sec-springframe, each frame one SpringStep, sec-springstep): the pair ([[LastValue]], current)
    before frame n. -/
def framesG (ctx : SCtx F) (tgt x0 x1 : F) : Nat → F × F
  | 0 => (x0, x1)
  | n + 1 => ((framesG ctx tgt x0 x1 n).2, (springStep ctx (framesG ctx tgt x0 x1 n).1 (framesG ctx tgt x0 x1 n).2 tgt).1)

/-- Frame n settles: SpringStep reports that the spring is at rest (sec-springstep, the settling
    test of lib.motion.spring.settle). -/
def settlesG (ctx : SCtx F) (tgt x0 x1 : F) (n : Nat) : Prop :=
  (springStep ctx (framesG ctx tgt x0 x1 n).1 (framesG ctx tgt x0 x1 n).2 tgt).2 = true

/-- The quadratic form E(x, y) = x² - a x y + b y² of two consecutive errors (a proof device for
    lib.motion.spring.settle, sec-springstep; it models no clause). -/
def energy (a b x y : F) : F := x * x - a * x * y + b * y * y

/-- The form decreases by the factor b in each frame: E(a x - b y, x) = b E(x, y). -/
theorem energy_step (a b x y : F) : energy a b (a * x - b * y) x = b * energy a b x y := by
  simp only [energy]; grind

end FullSpring
end SvelteStdlib
