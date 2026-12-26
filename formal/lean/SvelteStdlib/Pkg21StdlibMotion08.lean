/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-08: the class `Spring` (sec-spring) with the values that it can
  animate, Numbers, Date objects, Arrays and objects, and with the identity of the objects.

  Pkg21StdlibMotion07.lean has the machine of the class, in IEEE 754 double arithmetic, for values without identity. Here a
  Date object, an Array and an object carry an identity (`Id`): one that user code created, or one that SpringStep created,
  which is named by the number of the frame and the position in the value. The slots [[Current]], [[Target]] and [[LastValue]]
  hold such values (`Ref`); the other slots, the frame tasks and the promises are those of `St`. `W.st` forgets the
  identities, and Pkg21StdlibMotion08Erase.lean proves that every operation agrees with the machine of
  Pkg21StdlibMotion07.lean, so that its theorems hold here too. The command `spring-objects` runs `construct` and `stepW`.
  See spec/93-annex-d-formal/10-stdlib.md.
-/
import SvelteStdlib.Pkg21StdlibMotion07Frames

namespace SvelteStdlib
namespace Pkg21StdlibMotion08

open Motion
open Pkg21StdlibMotion01 (Dbl litD)
open Pkg21StdlibMotion07 (Val Js Arg Fail Ctx St Task Slot settles stepD timeClip)

/-! ### Values -/

/-- A property key of a component: an index of an Array, or a key of an object. (sec-springstep steps 2 and 3) -/
inductive Key where
  | idx (i : Nat)
  | key (k : String)
deriving DecidableEq, Repr

/-- The identity of an object: created by user code, or by the SpringStep of the frame `frame` for the component at `path`.
    (sec-springstep steps 1.j, 2 and 3.a) -/
inductive Id where
  | user (n : Nat)
  | made (frame : Nat) (path : List Key)
deriving DecidableEq, Repr

/-- The types of the values that are neither undefined, null, a Boolean, a Number, a String nor a non-callable object.
    (sec-springstep step 4) -/
inductive Kind where
  | function | symbol | bigint
deriving DecidableEq, Repr

/-- An ECMAScript value, as far as `Spring` distinguishes them: as `Val`, with the identity of Date objects, Arrays and objects,
    and with Symbols and BigInts. (sec-springstep) -/
inductive Ref where
  | undef
  | null
  | bool (b : Bool)
  | num (x : Dbl)
  | str (s : String)
  | other (k : Kind) (name : String)
  | date (id : Id) (t : Dbl)
  | arr (id : Id) (xs : List Ref)
  | obj (id : Id) (kvs : List (String × Ref))
deriving Repr, Inhabited

mutual
/-- The value without identities. A Symbol and a BigInt become an opaque value that cannot be animated, as a function. (sec-springstep) -/
def Ref.erase : Ref → Val
  | .undef => .undef
  | .null => .null
  | .bool b => .bool b
  | .num x => .num x
  | .str s => .str s
  | .other _ s => .fn s
  | .date _ t => .date t
  | .arr _ xs => .arr (eraseL xs)
  | .obj _ kvs => .obj (eraseO kvs)
/-- `Ref.erase` for the elements of an Array. (sec-springstep) -/
def eraseL : List Ref → List Val
  | [] => []
  | x :: xs => x.erase :: eraseL xs
/-- `Ref.erase` for the properties of an object. (sec-springstep) -/
def eraseO : List (String × Ref) → List (String × Val)
  | [] => []
  | (k, x) :: kvs => (k, x.erase) :: eraseO kvs
end

mutual
/-- The identities of the objects in a value, the value itself included. (lib.motion.spring.settle) -/
def Ref.ids : Ref → List Id
  | .date i _ => [i]
  | .arr i xs => i :: idsL xs
  | .obj i kvs => i :: idsO kvs
  | _ => []
/-- `Ref.ids` for the elements of an Array. -/
def idsL : List Ref → List Id
  | [] => []
  | x :: xs => x.ids ++ idsL xs
/-- `Ref.ids` for the properties of an object. -/
def idsO : List (String × Ref) → List Id
  | [] => []
  | (_, x) :: kvs => x.ids ++ idsO kvs
end

/-- The element `i` of a value, if it has it. (sec-springstep step 2) -/
def Ref.idx? (a : Ref) (i : Nat) : Option Ref :=
  match a with
  | .arr _ xs => xs[i]?
  | _ => none

/-- The property `k` of an object, if it has it. (sec-springstep step 3) -/
def Ref.key? (a : Ref) (k : String) : Option Ref :=
  match a with
  | .obj _ kvs => (kvs.find? (fun p => p.1 == k)).map (·.2)
  | _ => none

/-! ### SpringStep -/

/-- SpringStep for a current value that is a Number or a Date object (step 1), or that cannot be animated (step 4), at `path`
    in the frame `f`: when it settles, the result is the target, the same object; otherwise a Date object gives a new
    one. (sec-springstep) -/
def leafR (J : Js) (x : Ctx) (f : Nat) (path : List Key) (last cur tgt : Ref) : Except Fail (Ref × Bool) :=
  match cur with
  | .num c =>
    if settles J x (J.num last.erase) c (J.num tgt.erase) then .ok (tgt, true)
    else .ok (.num (c.add (stepD x (J.num last.erase) c (J.num tgt.erase))), false)
  | .date _ c =>
    if settles J x (J.num last.erase) c (J.num tgt.erase) then .ok (tgt, true)
    else .ok (.date (.made f path) (timeClip (c.add (stepD x (J.num last.erase) c (J.num tgt.erase)))), false)
  | .undef => .error .throws
  | .bool _ => .error .throws
  | .str _ => .error .throws
  | .other _ _ => .error .throws
  | _ => .error .shape

mutual
/-- SpringStep(ctx, last, current, target) (sec-springstep) for the component at `path` in the frame `f`: the next value, and
    whether every component has settled. -/
def stepR (J : Js) (x : Ctx) (f : Nat) (path : List Key) (last cur : Ref) : Ref → Except Fail (Ref × Bool)
  | .arr i ts =>
    match cur with
    | .arr j cs => (stepRA J x f path last (.arr j cs) 0 ts).map (fun r => (.arr (.made f path) r.1, r.2))
    | c => leafR J x f path last c (.arr i ts)
  | .obj i kvs =>
    match cur with
    | .obj j cs => (stepRO J x f path last (.obj j cs) kvs).map (fun r => (.obj (.made f path) r.1, r.2))
    | .null => (stepRO J x f path last .null kvs).map (fun r => (.obj (.made f path) r.1, r.2))
    | c => leafR J x f path last c (.obj i kvs)
  | t => leafR J x f path last cur t
termination_by structural t => t

/-- Step 2, from the index `i` of the target. (sec-springstep) -/
def stepRA (J : Js) (x : Ctx) (f : Nat) (path : List Key) (last cur : Ref) (i : Nat) : List Ref → Except Fail (List Ref × Bool)
  | [] => .ok ([], true)
  | t :: ts =>
    match cur.idx? i with
    | none => (stepRA J x f path last cur (i + 1) ts).map (fun r => (t :: r.1, r.2))
    | some c =>
      match stepR J x f (path ++ [.idx i]) ((last.idx? i).getD c) c t with
      | .error e => .error e
      | .ok v => (stepRA J x f path last cur (i + 1) ts).map (fun r => (v.1 :: r.1, v.2 && r.2))
termination_by structural ts => ts

/-- Step 3, for the enumerable properties of the target in order. (sec-springstep) -/
def stepRO (J : Js) (x : Ctx) (f : Nat) (path : List Key) (last cur : Ref) :
    List (String × Ref) → Except Fail (List (String × Ref) × Bool)
  | [] => .ok ([], true)
  | (k, t) :: kvs =>
    match cur.key? k with
    | none => (stepRO J x f path last cur kvs).map (fun r => ((k, t) :: r.1, r.2))
    | some c =>
      match stepR J x f (path ++ [.key k]) ((last.key? k).getD c) c t with
      | .error e => .error e
      | .ok v => (stepRO J x f path last cur kvs).map (fun r => ((k, v.1) :: r.1, v.2 && r.2))
termination_by structural kvs => kvs
end

/-! ### The object -/

/-- A `Spring` object (sec-spring), as `St`, whose values have identities; `frames` is the number of calls of SpringFrame so far. -/
structure W where
  cur : Ref
  tgt : Ref
  last : Ref
  k : Dbl
  c : Dbl
  p : Val
  lastTime : Dbl
  im : Dbl
  mom : Val
  task : Option Nat
  deferred : Option Nat
  tasks : List Task
  proms : List Pkg21StdlibMotion07.PState
  jobs : List Nat
  frames : Nat

/-- The state without identities. (sec-spring) -/
def W.st (w : W) : St :=
  { cur := w.cur.erase, tgt := w.tgt.erase, last := w.last.erase, k := w.k, c := w.c, p := w.p, lastTime := w.lastTime, im := w.im,
    mom := w.mom, task := w.task, deferred := w.deferred, tasks := w.tasks, proms := w.proms, jobs := w.jobs }

/-- The state with the values `cur`, `tgt` and `last`, and the other slots of `s`. (sec-spring) -/
def W.of (s : St) (cur tgt last : Ref) (frames : Nat) : W :=
  { cur, tgt, last, k := s.k, c := s.c, p := s.p, lastTime := s.lastTime, im := s.im, mom := s.mom, task := s.task,
    deferred := s.deferred, tasks := s.tasks, proms := s.proms, jobs := s.jobs, frames }

/-- Whether the spring is moving: [[Task]] is not empty. (sec-spring) -/
def W.moving (w : W) : Bool := w.task.isSome

/-- `new Spring(value, options)` (sec-spring-constructor); `none` when it throws a TypeError. -/
def construct (value : Ref) (options : Arg) : Option W :=
  (Pkg21StdlibMotion07.construct value.erase options).map fun s => W.of s value value .undef 0

/-- Whether a value is `undefined` or `null`. (sec-springupdate step 2) -/
def Ref.nullish : Ref → Bool
  | .undef => true
  | .null => true
  | _ => false

/-- Whether a value is `undefined`. (sec-spring-set step 3) -/
def Ref.isUndef : Ref → Bool
  | .undef => true
  | _ => false

/-- `Spring.prototype.set(value, options)` at the time `now` (sec-spring-set, sec-springupdate): an instant one sets the three
    values (steps 3.b to 3.d), the others the target, and the last value if there is none. -/
def set (w : W) (now : Dbl) (value : Ref) (o : Arg) : W :=
  let s := Pkg21StdlibMotion07.set w.st now value.erase o
  if (o.get "instant").truthy || w.cur.isUndef then W.of s value value value w.frames
  else W.of s w.cur value (if w.last.nullish then w.cur else w.last) w.frames

/-- SpringFrame(S, now) (sec-springframe): the new state, and `ok continue` or the reason of the failure. -/
def springFrame (J : Js) (w : W) (now : Dbl) : W × Except Fail Bool :=
  let x := Pkg21StdlibMotion07.ctxAt J w.st w.lastTime now
  match stepR J x w.frames [] w.last w.cur w.tgt with
  | .error e => ({ w with im := x.im, frames := w.frames + 1 }, .error e)
  | .ok (next, settled) =>
    ({ w with im := x.im, frames := w.frames + 1, last := w.cur, lastTime := now, cur := next, task := if settled then none else w.task },
      .ok (!settled))

/-- RunFrameTask(task, now) (sec-runframetasks) for the task `i`, if it is active. -/
def runTask (J : Js) (now : Dbl) (w : W) (i : Nat) : W × Option Fail :=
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
def runTasks (J : Js) (now : Dbl) : List Nat → W → W × Option Fail
  | [], w => (w, none)
  | i :: is, w =>
    match runTask J now w i with
    | (w', some e) => (w', some e)
    | (w', none) => runTasks J now is w'

/-- An animation frame: every active frame task that existed before it. (sec-runframetasks) -/
def frame (J : Js) (w : W) (now : Dbl) : W × Option Fail := runTasks J now (List.range w.tasks.length) w

/-! ### Programs -/

/-- What user code and the host do, as `Pkg21StdlibMotion07.Op`. (sec-spring) -/
inductive Op where
  | set (now : Dbl) (value : Ref) (options : Arg)
  | assign (a : Slot) (now : Dbl) (value : Ref)
  | read (a : Slot)
  | frame (now : Dbl)
  | micro

/-- The operation without identities. (sec-spring) -/
def Op.erase : Op → Pkg21StdlibMotion07.Op
  | .set now v o => .set now v.erase o
  | .assign a now v => .assign a now v.erase
  | .read a => .read a
  | .frame now => .frame now
  | .micro => .micro

/-- The result of an operation: a value of `current` or `target`, or a result as in Pkg21StdlibMotion07.lean. (sec-spring) -/
inductive Out where
  | ref (v : Ref)
  | plain (o : Pkg21StdlibMotion07.Out)

/-- The result without identities. (sec-spring) -/
def Out.erase : Out → Pkg21StdlibMotion07.Out
  | .ref v => .value v.erase
  | .plain o => o

/-- One operation. (sec-spring-accessors, sec-spring-set, sec-runframetasks) -/
def stepW (J : Js) (w : W) : Op → W × Out
  | .set now v o => (set w now v o, .plain (.promise ((set w now v o).proms.length - 1)))
  | .assign .target now v => (set w now v .undef, .plain .none)
  | .assign a now v =>
    let r := Pkg21StdlibMotion07.step J w.st (.assign a now v.erase)
    (W.of r.1 w.cur w.tgt w.last w.frames, .plain r.2)
  | .read .current => (w, .ref w.cur)
  | .read .target => (w, .ref w.tgt)
  | .read a => (w, .plain (.value (w.st.read a)))
  | .frame now =>
    match frame J w now with
    | (w', some e) => (w', .plain (.failed e))
    | (w', none) => (w', .plain .none)
  | .micro => (W.of (Pkg21StdlibMotion07.microtasks w.st) w.cur w.tgt w.last w.frames, .plain .none)

/-- The state after a program. (sec-spring) -/
def runW (J : Js) (w : W) (ops : List Op) : W := ops.foldl (fun w o => (stepW J w o).1) w

/-- The results of a program. (sec-spring) -/
def outsW (J : Js) : W → List Op → List Out
  | _, [] => []
  | w, o :: os => (stepW J w o).2 :: outsW J (stepW J w o).1 os

/-! ### Well-formed values -/

mutual
/-- The keys of every object in the value are distinct, as those of an ECMAScript object. (sec-springstep step 3.b) -/
def Ref.wf : Ref → Prop
  | .arr _ xs => wfL xs
  | .obj _ kvs => (kvs.map (·.1)).Nodup ∧ wfO kvs
  | _ => True
/-- `Ref.wf` for the elements of an Array. -/
def wfL : List Ref → Prop
  | [] => True
  | x :: xs => x.wf ∧ wfL xs
/-- `Ref.wf` for the properties of an object. -/
def wfO : List (String × Ref) → Prop
  | [] => True
  | (_, x) :: kvs => x.wf ∧ wfO kvs
end

/-! ### What exists -/

/-- An object with this identity exists before the frame `n`. (lib.motion.spring.settle, lib.motion.spring.date) -/
def Id.old (n : Nat) : Id → Prop
  | .user _ => True
  | .made f _ => f < n

/-- A value all of whose objects exist before the frame `n`. -/
def Ref.old (n : Nat) (v : Ref) : Prop := ∀ i ∈ v.ids, i.old n

/-- The value that an operation passes to the spring exists when it is called: user code created it, or an earlier frame did.
    (lib.motion.spring.settle) -/
def Op.ok (n : Nat) : Op → Prop
  | .set _ v _ => v.old n ∧ v.wf
  | .assign _ _ v => v.old n ∧ v.wf
  | _ => True

/-- The states that a program reaches: one that constructs a `Spring` and performs operations on it, with values that exist. (sec-spring) -/
inductive Reach (J : Js) : W → Prop where
  | new {v : Ref} {o : Arg} {w : W} (h : construct v o = some w) (hv : v.old 0 ∧ v.wf) : Reach J w
  | step {w : W} (op : Op) (h : Reach J w) (ho : op.ok w.frames) : Reach J (stepW J w op).1

/-! ### Components -/

/-- The component of a value with a key. (sec-springstep steps 2 and 3) -/
def Ref.sub? (a : Ref) : Key → Option Ref
  | .idx i => a.idx? i
  | .key k => a.key? k

/-- The component of a value at a path. (lib.motion.spring.compound) -/
def Ref.at? : Ref → List Key → Option Ref
  | a, [] => some a
  | a, k :: p => (a.sub? k).bind (fun b => b.at? p)

/-- The last value, the current value and the target of the component at a path, if SpringStep comes to it: at every key of the path, both
    the current value and the target have a component; the last value of a component that the last value does not have
    is its current value. (lib.motion.spring.compound, sec-springstep steps 2 and 3) -/
def walk (l c t : Ref) : List Key → Option (Ref × Ref × Ref)
  | [] => some (l, c, t)
  | k :: p =>
    match c.sub? k, t.sub? k with
    | some c', some t' => walk ((l.sub? k).getD c') c' t' p
    | _, _ => none

/-- The Number of a value that is animated as a Number: a Number, or the time value of a Date object. (sec-springstep step 1) -/
def Ref.number? : Ref → Option Dbl
  | .num a => some a
  | .date _ a => some a
  | _ => none

/-- A value that is not a Number, a Date object, an Array or an object (`null` counts as an object, as in step 3 of SpringStep).
    (lib.motion.spring.invalid-type) -/
def Ref.invalid : Ref → Prop
  | .undef | .bool _ | .str _ | .other _ _ => True
  | _ => False

/-- The target of an Array is no Array, or that of an object is no object, which Annex E leaves to the implementation. (sec-springstep) -/
def mismatch (c t : Ref) : Prop :=
  match c with
  | .arr _ _ => ∀ i ts, t ≠ .arr i ts
  | .obj _ _ | .null => ∀ i ts, t ≠ .obj i ts
  | _ => False

end Pkg21StdlibMotion08
end SvelteStdlib
