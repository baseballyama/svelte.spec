/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-07: the class `Spring` (sec-spring) with
  its constructor, its accessors, `set` with an options object, its frame tasks and the promises
  that `set` returns.

  Numbers are the Number values of ECMAScript with IEEE 754 arithmetic (`Dbl` of
  Pkg21StdlibMotion01Tables.lean), so a division by 0 gives an infinity or NaN and step 1.b of
  SpringStep is observable. Values are of any springable type, and also of the types that a spring
  cannot animate. ToNumber of Strings, functions, Arrays and objects is a parameter (`Js`).

  A program (`Op`) calls `set`, reads and assigns the accessors, lets an animation frame run, and
  lets the microtasks run, in any order. Frame tasks are kept in a list with their [[Active]]
  field (sec-frame-tasks); a frame calls the callback of every active one. The fulfillment of the
  promise of a task queues a microtask, which performs step 8 of `set`. The command
  `spring-class` runs `construct` and `step`.
  See spec/93-annex-d-formal/10-stdlib.md.
-/
import SvelteStdlib.Pkg21StdlibMotion01Conform

namespace SvelteStdlib
namespace Pkg21StdlibMotion07

open Motion Pkg21StdlibMotion01

/-! ### Values -/

/-- An ECMAScript value, as far as `Spring` distinguishes them: a Date object is its time value, an
    Array its elements, an object its enumerable properties in for-in order. (sec-springstep) -/
inductive Val where
  | undef
  | null
  | bool (b : Bool)
  | num (x : Dbl)
  | str (s : String)
  | fn (name : String)
  | date (t : Dbl)
  | arr (xs : List Val)
  | obj (kvs : List (String × Val))
deriving Repr, Inhabited

/-- ToNumber of the values for which it depends on more than this model has: Strings, functions, Arrays
    and objects (sec-annex-d-stdlib-javascript). A conversion that throws is not modelled. -/
structure Js where
  other : Val → Dbl

/-- ToNumber (ECMA-262 7.1.4), with the time value for a Date object, as the operator `-` converts
    it. (sec-springstep step 1.a) -/
def Js.num (J : Js) : Val → Dbl
  | .undef => .nan
  | .null => .zero false
  | .bool b => if b then .num 1 else .zero false
  | .num x => x
  | .date t => t
  | v => J.other v

/-- ToBoolean of a Number (ECMA-262 7.1.2). (sec-springstep step 1.b) -/
def truthyD : Dbl → Bool
  | .nan => false
  | .zero _ => false
  | _ => true

/-- ToBoolean (ECMA-262 7.1.2). (sec-spring-set) -/
def Val.truthy : Val → Bool
  | .undef => false
  | .null => false
  | .bool b => b
  | .num x => truthyD x
  | .str s => s != ""
  | _ => true

/-- Whether a value is `undefined`. (sec-spring-set step 3) -/
def Val.isUndef : Val → Bool
  | .undef => true
  | _ => false

/-- Whether a value is `undefined` or `null`. (sec-springupdate step 2) -/
def Val.nullish : Val → Bool
  | .undef => true
  | .null => true
  | _ => false

/-- An `options` argument: `undefined` (or omitted), `null`, or a value whose properties are given by Get.
    (sec-spring-constructor, sec-spring-set) -/
inductive Arg where
  | undef
  | null
  | obj (get : String → Val)

/-- "options is neither undefined nor null, and Get(options, key)"; `undefined` otherwise.
    (sec-spring-set steps 3 and 4) -/
def Arg.get : Arg → String → Val
  | .obj g, k => g k
  | _, _ => .undef

/-! ### Number functions -/

/-- `Math.min(a, b)` (ECMA-262): NaN if one of them is, and `-0` is less than `+0`.
    (sec-springframe) -/
def dmin (a b : Dbl) : Dbl :=
  if a = .nan ∨ b = .nan then .nan
  else if a.lt b then a else if b.lt a then b else if a.isNeg then a else b

/-- `Math.max(a, b)` (ECMA-262). (sec-spring-clamp) -/
def dmax (a b : Dbl) : Dbl :=
  if a = .nan ∨ b = .nan then .nan
  else if a.lt b then b else if b.lt a then a else if a.isNeg then b else a

/-- Clamp(n, min, max) (sec-spring-clamp). -/
def clamp (n lo hi : Dbl) : Dbl := dmax lo (dmin hi n)

/-- The largest elapsed time of a frame, `1000 / 30`. (sec-springframe step 2) -/
def maxElapsed : Dbl := (litD 1000 0).div (litD 30 0)

/-- `Math.min(now - lastTime, 1000 / 30)`. (sec-springframe step 2) -/
def elapsed (now lastTime : Dbl) : Dbl := dmin (now.sub lastTime) maxElapsed

/-- `elapsed * 60 / 1000`. (sec-springframe step 3) -/
def timeStep (el : Dbl) : Dbl := (el.mul (litD 60 0)).div (litD 1000 0)

/-- `1000 / (m * 60)`. (sec-springframe step 1) -/
def rate (m : Dbl) : Dbl := (litD 1000 0).div (m.mul (litD 60 0))

/-- `Math.min(im + rate, 1)`. (sec-springframe step 1) -/
def recover (r im : Dbl) : Dbl := dmin (im.add r) (litD 1 0)

/-- The time value of `new Date(t)`: TimeClip (ECMA-262 21.4.1.31). (sec-springstep step 1.j) -/
def timeClip : Dbl → Dbl
  | .zero _ => .zero false
  | .num q =>
    if 8640000000000000 < fabs q then .nan
    else
      let n : Int := if q < 0 then -((-q).floor) else q.floor
      if n = 0 then .zero false else .num n
  | _ => .nan

/-! ### SpringStep -/

/-- The Record ctx of SpringFrame (sec-springframe step 3), without [[Settled]], which `stepV` returns. -/
structure Ctx where
  im : Dbl
  k : Dbl
  c : Dbl
  p : Val
  dt : Dbl

/-- Step 1.c: the velocity, with a time step of `1 / 60` instead of 0. (sec-springstep) -/
def velocity (dt last cur : Dbl) : Dbl :=
  (cur.sub last).div (if truthyD dt then dt else (litD 1 0).div (litD 60 0))

/-- Steps 1.a to 1.g: the step *d*. (sec-springstep) -/
def stepD (x : Ctx) (last cur tgt : Dbl) : Dbl :=
  let v := velocity x.dt last cur
  let acceleration := ((x.k.mul (tgt.sub cur)).sub (x.c.mul v)).mul x.im
  (v.add acceleration).mul x.dt

/-- Step 1.h: whether the number has settled. (sec-springstep) -/
def settles (J : Js) (x : Ctx) (last cur tgt : Dbl) : Bool :=
  (stepD x last cur tgt).abs.lt (J.num x.p) && (tgt.sub cur).abs.lt (J.num x.p)

/-- Why a frame has no next value: SpringStep throws an Error (step 4), or the target has not the kind of
    the current value (an Array and no Array, an object and no object), which Annex E leaves to the
    implementation. (sec-springstep) -/
inductive Fail where
  | throws
  | shape
deriving DecidableEq, Repr

/-- The element `i` of a value, if it has it. (sec-springstep step 2) -/
def idx? (a : Val) (i : Nat) : Option Val :=
  match a with
  | .arr xs => xs[i]?
  | _ => none

/-- The property `k` of a value, if it has it. (sec-springstep step 3) -/
def key? (a : Val) (k : String) : Option Val :=
  match a with
  | .obj kvs => (kvs.find? (fun p => p.1 == k)).map (·.2)
  | _ => none

/-- SpringStep for a current value that is a Number or a Date object (step 1), or that cannot be
    animated (step 4). The Boolean is false when ctx.[[Settled]] becomes false. (sec-springstep) -/
def leaf (J : Js) (x : Ctx) (last cur tgt : Val) : Except Fail (Val × Bool) :=
  match cur with
  | .num c =>
    if settles J x (J.num last) c (J.num tgt) then .ok (tgt, true)
    else .ok (.num (c.add (stepD x (J.num last) c (J.num tgt))), false)
  | .date c =>
    if settles J x (J.num last) c (J.num tgt) then .ok (tgt, true)
    else .ok (.date (timeClip (c.add (stepD x (J.num last) c (J.num tgt)))), false)
  | .undef => .error .throws
  | .bool _ => .error .throws
  | .str _ => .error .throws
  | .fn _ => .error .throws
  | _ => .error .shape

mutual
/-- SpringStep(ctx, last, current, target) (sec-springstep): the next value, and whether every
    component has settled. -/
def stepV (J : Js) (x : Ctx) (last cur : Val) : Val → Except Fail (Val × Bool)
  | .arr ts =>
    match cur with
    | .arr cs => (stepArr J x last (.arr cs) 0 ts).map (fun r => (.arr r.1, r.2))
    | c => leaf J x last c (.arr ts)
  | .obj kvs =>
    match cur with
    | .obj cs => (stepObj J x last (.obj cs) kvs).map (fun r => (.obj r.1, r.2))
    | .null => (stepObj J x last .null kvs).map (fun r => (.obj r.1, r.2))
    | c => leaf J x last c (.obj kvs)
  | t => leaf J x last cur t
termination_by structural t => t

/-- Step 2, from the index `i` of the target. (sec-springstep) -/
def stepArr (J : Js) (x : Ctx) (last cur : Val) (i : Nat) : List Val → Except Fail (List Val × Bool)
  | [] => .ok ([], true)
  | t :: ts =>
    match idx? cur i with
    | none => (stepArr J x last cur (i + 1) ts).map (fun r => (t :: r.1, r.2))
    | some c =>
      match stepV J x ((idx? last i).getD c) c t with
      | .error e => .error e
      | .ok v => (stepArr J x last cur (i + 1) ts).map (fun r => (v.1 :: r.1, v.2 && r.2))
termination_by structural ts => ts

/-- Step 3, for the enumerable properties of the target in order. (sec-springstep) -/
def stepObj (J : Js) (x : Ctx) (last cur : Val) : List (String × Val) → Except Fail (List (String × Val) × Bool)
  | [] => .ok ([], true)
  | (k, t) :: kvs =>
    match key? cur k with
    | none => (stepObj J x last cur kvs).map (fun r => ((k, t) :: r.1, r.2))
    | some c =>
      match stepV J x ((key? last k).getD c) c t with
      | .error e => .error e
      | .ok v => (stepObj J x last cur kvs).map (fun r => ((k, v.1) :: r.1, v.2 && r.2))
termination_by structural kvs => kvs
end

/-! ### The object, its frame tasks and its promises -/

/-- The state of a promise; `rejected` is a rejection with a new Error object, the only reason that the
    algorithms use. (sec-spring-set step 2) -/
inductive PState where
  | pending
  | fulfilled
  | rejected
deriving DecidableEq, Repr

/-- A frame task (sec-frame-tasks): [[Active]], and the promises d of the calls of `set` that wait for its
    [[Promise]] (sec-spring-set step 8). -/
structure Task where
  active : Bool
  waits : List Nat
deriving DecidableEq, Repr

/-- A `Spring` object (sec-spring) with the frame tasks it has created and the promises that its calls of
    `set` have returned, both in order. `task` is [[Task]] and `deferred` is [[Deferred]], as indices;
    `jobs` is the microtasks that perform step 8 of `set`, for the promise d. -/
structure St where
  cur : Val
  tgt : Val
  k : Dbl
  c : Dbl
  p : Val
  last : Val
  lastTime : Dbl
  im : Dbl
  mom : Val
  task : Option Nat
  deferred : Option Nat
  tasks : List Task
  proms : List PState
  jobs : List Nat

/-- Whether the spring is moving: [[Task]] is not empty. (sec-spring) -/
def St.moving (w : St) : Bool := w.task.isSome

/-- A Number, or the default of the parameter. (sec-spring-constructor steps 6 to 8) -/
def numberOr (v : Val) (dflt : Dbl) (f : Dbl → Dbl) : Dbl :=
  match v with
  | .num x => f x
  | _ => dflt

/-- `new Spring(value, options)` (sec-spring-constructor); `none` when it throws a TypeError, since Get of
    `null` does. -/
def construct (value : Val) (options : Arg) : Option St :=
  match options with
  | .null => none
  | o => some
    { cur := value, tgt := value
      k := numberOr (o.get "stiffness") (litD 15 2) (fun x => clamp x (litD 0 0) (litD 1 0))
      c := numberOr (o.get "damping") (litD 8 1) (fun x => clamp x (litD 0 0) (litD 1 0))
      p := .num (numberOr (o.get "precision") (litD 1 2) id)
      last := .undef, lastTime := litD 0 0, im := litD 1 0, mom := .num (litD 0 0)
      task := none, deferred := none, tasks := [], proms := [], jobs := [] }

/-- Resolve or reject a promise: nothing if it is settled already (ECMA-262 27.2.1.3). (sec-spring-set) -/
def settleP (ps : List PState) (d : Nat) (s : PState) : List PState :=
  ps.modify d (fun q => if q = .pending then s else q)

/-- Step 2 of `set`: the promise of the previous call is rejected. (sec-spring-set) -/
def rejectPrev (w : St) : List PState :=
  match w.deferred with
  | some d => settleP w.proms d .rejected
  | none => w.proms

/-- AbortFrameTask (sec-abortframetask) for [[Task]], if it is not empty. -/
def abortTask (w : St) : List Task :=
  match w.task with
  | some i => w.tasks.modify i (fun t => { t with active := false })
  | none => w.tasks

/-- Step 4 of `set`: the option `preserveMomentum`. (sec-spring-set) -/
def withMomentum (w : St) (m : Val) : St :=
  if m.truthy then { w with im := litD 0 0, mom := m } else w

/-- SpringUpdate(S, value) (sec-springupdate), and the registration of step 8 of `set` for the promise d. -/
def update (w : St) (now : Dbl) (value : Val) (d : Nat) : St :=
  let w := { w with tgt := value, last := if w.last.nullish then w.cur else w.last }
  match w.task with
  | some i => { w with tasks := w.tasks.modify i (fun t => { t with waits := t.waits ++ [d] }) }
  | none => { w with lastTime := now, task := some w.tasks.length, tasks := w.tasks ++ [⟨true, [d]⟩] }

/-- Whether a call of `set` takes the steps 3.a to 3.e. (sec-spring-set step 3) -/
def isInstant (w : St) (o : Arg) : Bool := (o.get "instant").truthy || w.cur.isUndef

/-- `Spring.prototype.set(value, options)` at the time `now` (sec-spring-set). The returned promise is the
    last one of `proms`. -/
def set (w : St) (now : Dbl) (value : Val) (o : Arg) : St :=
  let ps := rejectPrev w
  if isInstant w o then
    { w with tasks := abortTask w, task := none, tgt := value, cur := value, last := value, proms := ps ++ [.fulfilled] }
  else
    update { withMomentum w (o.get "preserveMomentum") with proms := ps ++ [.pending], deferred := some ps.length }
      now value ps.length

/-- The Record ctx of a frame at the time `now` when the last frame was at `t`. (sec-springframe steps 1 to 3) -/
def ctxAt (J : Js) (w : St) (t now : Dbl) : Ctx :=
  ⟨recover (rate (J.num w.mom)) w.im, w.k, w.c, w.p, timeStep (elapsed now t)⟩

/-- SpringFrame(S, now) (sec-springframe): the new state, and `ok continue` or the reason of the failure. -/
def springFrame (J : Js) (w : St) (now : Dbl) : St × Except Fail Bool :=
  let x := ctxAt J w w.lastTime now
  let w := { w with im := x.im }
  match stepV J x w.last w.cur w.tgt with
  | .error e => (w, .error e)
  | .ok (next, settled) =>
    ({ w with last := w.cur, lastTime := now, cur := next, task := if settled then none else w.task }, .ok (!settled))

/-- RunFrameTask(task, now) (sec-runframetasks) for the task `i`, if it is active. The fulfillment of its
    promise queues the microtasks of the calls of `set` that wait for it. -/
def runTask (J : Js) (now : Dbl) (w : St) (i : Nat) : St × Option Fail :=
  match w.tasks[i]? with
  | some t =>
    if t.active then
      match springFrame J w now with
      | (w', .error e) => (w', some e)
      | (w', .ok true) => (w', none)
      | (w', .ok false) =>
        ({ w' with tasks := w'.tasks.modify i (fun t => { t with active := false }), jobs := w'.jobs ++ t.waits }, none)
    else (w, none)
  | none => (w, none)

/-- The tasks of a frame, in order; the frame ends when a callback throws. (sec-runframetasks) -/
def runTasks (J : Js) (now : Dbl) : List Nat → St → St × Option Fail
  | [], w => (w, none)
  | i :: is, w =>
    match runTask J now w i with
    | (w', some e) => (w', some e)
    | (w', none) => runTasks J now is w'

/-- An animation frame: every active frame task that existed before it. (sec-runframetasks) -/
def frame (J : Js) (w : St) (now : Dbl) : St × Option Fail := runTasks J now (List.range w.tasks.length) w

/-- One microtask of step 8 of `set`, for the promise d. (sec-spring-set) -/
def job (w : St) (d : Nat) : St :=
  if w.deferred = some d then { w with proms := settleP w.proms d .fulfilled } else w

/-- The microtasks run. (sec-spring-set step 8) -/
def microtasks (w : St) : St := w.jobs.foldl job { w with jobs := [] }

/-! ### Accessors -/

/-- The accessor properties of `Spring.prototype`. (sec-spring-accessors) -/
inductive Slot where
  | current | target | stiffness | damping | precision
deriving DecidableEq, Repr

/-- An accessor property: [[Get]] and [[Set]], `none` for a [[Set]] that is undefined. A setter is called with
    the current time and the assigned value. (sec-spring-accessors) -/
structure Accessor where
  get : St → Val
  set : Option (Js → St → Dbl → Val → St)

/-- The table of sec-spring-accessors. -/
def accessor : Slot → Accessor
  | .current => ⟨fun w => w.cur, none⟩
  | .target => ⟨fun w => w.tgt, some fun _ w now v => set w now v .undef⟩
  | .stiffness => ⟨fun w => .num w.k, some fun J w _ v => { w with k := clamp (J.num v) (litD 0 0) (litD 1 0) }⟩
  | .damping => ⟨fun w => .num w.c, some fun J w _ v => { w with c := clamp (J.num v) (litD 0 0) (litD 1 0) }⟩
  | .precision => ⟨fun w => w.p, some fun _ w _ v => { w with p := v }⟩

/-! ### Programs -/

/-- What user code and the host do. `set` and `assign` are at the current time `now`; `assign` is an
    assignment in strict mode code. (sec-spring) -/
inductive Op where
  | set (now : Dbl) (value : Val) (options : Arg)
  | assign (a : Slot) (now : Dbl) (value : Val)
  | read (a : Slot)
  | frame (now : Dbl)
  | micro

/-- The result of an operation: nothing, the promise with an index, a value, a thrown TypeError, or a frame
    whose callback failed. (sec-spring) -/
inductive Out where
  | none
  | promise (d : Nat)
  | value (v : Val)
  | typeError
  | failed (e : Fail)

/-- One operation. An assignment to an accessor without a setter throws a TypeError (ECMA-262 6.2.5.6, step
    3.d of PutValue). (sec-spring-accessors, sec-spring-set, sec-runframetasks) -/
def step (J : Js) (w : St) : Op → St × Out
  | .set now v o => (set w now v o, .promise ((set w now v o).proms.length - 1))
  | .assign a now v =>
    match (accessor a).set with
    | some f => (f J w now v, .none)
    | none => (w, .typeError)
  | .read a => (w, .value ((accessor a).get w))
  | .frame now =>
    match frame J w now with
    | (w', some e) => (w', .failed e)
    | (w', none) => (w', .none)
  | .micro => (microtasks w, .none)

/-- The state after a program. (sec-spring) -/
def run (J : Js) (w : St) (ops : List Op) : St := ops.foldl (fun w o => (step J w o).1) w

/-- The results of a program. (sec-spring) -/
def outs (J : Js) : St → List Op → List Out
  | _, [] => []
  | w, o :: os => (step J w o).2 :: outs J (step J w o).1 os

/-- The value of an accessor property, as user code reads it. (sec-spring-accessors) -/
def St.read (w : St) (a : Slot) : Val := (accessor a).get w

end Pkg21StdlibMotion07
end SvelteStdlib
