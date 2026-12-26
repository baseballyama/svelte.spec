/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-09: the class `Tween` (sec-tween) with its options objects, its accessors,
  the frame tasks of its movements, the promises that `set` returns, and the calls of the functions that the options give.

  Numbers are IEEE 754 doubles (`Dbl` of Pkg21StdlibMotion01Tables.lean). An object, Array or Date object that a program gives has an
  identity, so "the target value itself" is not the same as an equal one. The functions of the options are functions of the
  model that may throw; every call of them is logged. The constructor's options object can change during a program.

  Frame tasks are those of Pkg21StdlibMotion09Frames.lean. A program (`Op`) calls `set`, reads and assigns the accessors, changes the
  constructor's options object, and lets animation frames run, in any order and with any order of the callbacks in a frame. The
  command `tween-class` runs `construct` and `step`.
  See spec/93-annex-d-formal/10-stdlib.md.
-/
import SvelteStdlib.Pkg21StdlibMotion09Frames

namespace SvelteStdlib
namespace Pkg21StdlibMotion09

open Motion Pkg21StdlibMotion01
open Pkg21StdlibMotion07 (PState timeClip)

/-! ### Values -/

/-- An ECMAScript value, as far as `Tween` distinguishes them. A Date object, an Array and an object have an identity: a positive number
    for those that the program gives, 0 for the new ones that an interpolator makes. (sec-getinterpolator) -/
inductive Val where
  | undef
  | null
  | bool (b : Bool)
  | num (x : Dbl)
  | str (s : String)
  | fn (name : String)
  | date (id : Nat) (t : Dbl)
  | arr (id : Nat) (xs : List Val)
  | obj (id : Nat) (kvs : List (String × Val))
deriving Repr, Inhabited

/-- Whether a value is `undefined` or `null`. (sec-tween-set step 5) -/
def Val.nullish : Val → Bool
  | .undef => true
  | .null => true
  | _ => false

/-- Two objects are the same if they have the same identity, and one that an interpolator made is no object of the program.
    (sec-getinterpolator step 1) -/
def sameId (i j : Nat) : Bool := i == j && i != 0

/-- IsStrictlyEqual (ECMA-262 7.2.15). (sec-getinterpolator step 1) -/
def Val.seq : Val → Val → Bool
  | .undef, .undef => true
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .num x, .num y => x.seq y
  | .str a, .str b => a == b
  | .fn a, .fn b => a == b
  | .date i _, .date j _ => sameId i j
  | .arr i _, .arr j _ => sameId i j
  | .obj i _, .obj j _ => sameId i j
  | _, _ => false

/-- Whether a value is NaN. (sec-getinterpolator step 1) -/
def Val.isNaN : Val → Bool
  | .num .nan => true
  | _ => false

/-- `typeof` (ECMA-262 13.5.3). (sec-getinterpolator step 2) -/
def Val.typeOf : Val → String
  | .undef => "undefined"
  | .bool _ => "boolean"
  | .num _ => "number"
  | .str _ => "string"
  | .fn _ => "function"
  | _ => "object"

/-- IsArray. (sec-getinterpolator step 2) -/
def Val.isArr : Val → Bool
  | .arr _ _ => true
  | _ => false

/-- The property `k` of a value, `undefined` if it has none. (sec-getinterpolator step 4.d) -/
def Val.key (a : Val) (k : String) : Val :=
  match a with
  | .obj _ kvs => ((kvs.find? (fun p => p.1 == k)).map (·.2)).getD .undef
  | _ => .undef

/-- The element `i` of a value, `undefined` if it has none. (sec-getinterpolator step 3.a) -/
def Val.idx (a : Val) (i : Nat) : Val :=
  match a with
  | .arr _ xs => xs[i]?.getD .undef
  | _ => .undef

/-- An interpolator: a function of the eased time fraction, `none` when it throws. (sec-tween-options) -/
abbrev Interpolator := Dbl → Option Val

mutual
/-- GetInterpolator(a, b) (sec-getinterpolator); `none` when it throws an Error. -/
def getInterpolator (a : Val) : Val → Option (Dbl → Val)
  | .undef => leafInterpolator a .undef
  | .null => leafInterpolator a .null
  | .bool b => leafInterpolator a (.bool b)
  | .num y => leafInterpolator a (.num y)
  | .str s => leafInterpolator a (.str s)
  | .fn f => leafInterpolator a (.fn f)
  | .date j y => leafInterpolator a (.date j y)
  | .arr j bs =>
    if a.seq (.arr j bs) || a.isNaN then some fun _ => a
    else if a.nullish then some fun _ => .arr j bs
    else if !a.isArr then none
    else (getInterpolators a 0 bs).map fun fs t => .arr 0 (fs.map fun f => f t)
  | .obj j kvs =>
    if a.seq (.obj j kvs) || a.isNaN then some fun _ => a
    else if a.nullish then some fun _ => .obj j kvs
    else if a.typeOf != "object" || a.isArr then none
    else (getInterpolatorsKV a kvs).map fun fs t => .obj 0 (fs.map fun p => (p.1, p.2 t))
/-- Step 3.a, from the index `i` of b. (sec-getinterpolator) -/
def getInterpolators (a : Val) (i : Nat) : List Val → Option (List (Dbl → Val))
  | [] => some []
  | b :: bs => do
    let f ← getInterpolator (a.idx i) b
    let fs ← getInterpolators a (i + 1) bs
    return f :: fs
/-- Steps 4.c and 4.d. (sec-getinterpolator) -/
def getInterpolatorsKV (a : Val) : List (String × Val) → Option (List (String × (Dbl → Val)))
  | [] => some []
  | (k, b) :: kvs => do
    let f ← getInterpolator (a.key k) b
    let fs ← getInterpolatorsKV a kvs
    return (k, f) :: fs
/-- GetInterpolator(a, b) for a second value that is neither an Array nor an object with properties. (sec-getinterpolator) -/
def leafInterpolator (a b : Val) : Option (Dbl → Val) :=
  if a.seq b || a.isNaN then some fun _ => a
  else if a.nullish then some fun _ => b
  else if a.typeOf != b.typeOf || a.isArr != b.isArr then none
  else match a, b with
    | _, .null => none
    | .date _ x, .date _ y => some fun t => .date 0 (timeClip (x.add (t.mul (y.sub x))))
    | _, .date _ _ => some fun _ => .obj 0 []
    | .num x, .num y => some fun t => .num (x.add (t.mul (y.sub x)))
    | _, b => some fun _ => b
end

/-! ### Options -/

/-- A function of user code, as an option can use it: the name says which one it is in the log. `none` when the call throws. A duration
    function returns a Number, an `interpolate` function a function. (sec-tween-options) -/
structure Fn where
  name : String
  dur : Val → Val → Option Dbl
  ease : Dbl → Option Dbl
  ip : Val → Val → Option Interpolator

/-- The value of an option. (sec-tween-options) -/
inductive OVal where
  | undef
  | null
  | num (x : Dbl)
  | fn (f : Fn)

/-- The own enumerable properties of an options object, in order; `undefined` and `null` instead of an object have none.
    (sec-mergetweenoptions step 2) -/
abbrev Props := List (String × OVal)

/-- Whether an object has the own property `k`. (sec-mergetweenoptions step 2) -/
def Props.has (o : Props) (k : String) : Bool := o.any fun p => p.1 == k

/-- `merged[k] = v`, for a property that may exist. (sec-mergetweenoptions step 2) -/
def put (o : Props) (k : String) (v : OVal) : Props :=
  if o.has k then o.map fun p => if p.1 == k then (k, v) else p else o ++ [(k, v)]

/-- Copies the properties of an object, as the object spread does (CopyDataProperties). (sec-mergetweenoptions step 2) -/
def spread (merged o : Props) : Props := o.foldl (fun m p => put m p.1 p.2) merged

/-- Get(o, k); of two entries for a key, which an object does not have, the last one counts. (sec-mergetweenoptions steps 3 to 6) -/
def Props.get (o : Props) (k : String) : OVal := ((o.reverse.find? (fun p => p.1 == k)).map (·.2)).getD .undef

/-- The value, or a default if it is `undefined`. (sec-mergetweenoptions steps 3 to 6) -/
def OVal.or (v d : OVal) : OVal :=
  match v with
  | .undef => d
  | v => v

/-- `linear` of `svelte/easing`, which returns its first argument. (sec-easing-linear) -/
def linear : Fn := ⟨"linear", fun a _ => match a with | .num x => some x | _ => some .nan, some, fun _ _ => none⟩

/-- GetInterpolator as a function of user code. (sec-getinterpolator) -/
def defaultIp (a b : Val) : Option Interpolator := (getInterpolator a b).map fun f t => some (f t)

/-- The Record of MergeTweenOptions; [[Interpolate]] is `none` for GetInterpolator. (sec-mergetweenoptions step 7) -/
structure Opts where
  delay : OVal
  duration : OVal
  easing : OVal
  interpolate : Option OVal

/-- MergeTweenOptions(defaults, options) (sec-mergetweenoptions). -/
def merge (defaults options : Props) : Opts :=
  let merged := spread (spread [] defaults) options
  { delay := (merged.get "delay").or (.num (litD 0 0))
    duration := (merged.get "duration").or (.num (litD 400 0))
    easing := (merged.get "easing").or (.fn linear)
    interpolate := match merged.get "interpolate" with | .undef => none | v => some v }

/-- ToNumber of an option value, NaN for a function (ECMA-262 7.1.4). (sec-tween-set step 6) -/
def OVal.toNum : OVal → Dbl
  | .undef => .nan
  | .null => .zero false
  | .num x => x
  | .fn _ => .nan

/-- "duration is 0 (the Number 0, by IsStrictlyEqual)". (sec-tween-set step 5) -/
def OVal.isZero : OVal → Bool
  | .num (.zero _) => true
  | _ => false

/-- Call(opts.[[Interpolate]], undefined, « from, value »); a value that is not callable throws. (sec-tween-set step 8.b.iii) -/
def callIp : Option OVal → Val → Val → Option Interpolator
  | none, a, b => defaultIp a b
  | some (.fn f), a, b => f.ip a b
  | some _, _, _ => none

/-- The duration of the movement: the result of the call if it is a function. (sec-tween-set step 8.b.iv) -/
def callDur : OVal → Val → Val → Option Dbl
  | .fn f, a, b => f.dur a b
  | v, _, _ => some v.toNum

/-- Call(opts.[[Easing]], undefined, « t »). (sec-tween-set step 8.e) -/
def callEase : OVal → Dbl → Option Dbl
  | .fn f, t => f.ease t
  | _, _ => none

/-! ### The object -/

/-- A call of a function that the options give, for the frame task `i` that calls it. (sec-tween-set step 8) -/
inductive Call where
  | interpolate (i : Nat) (name : String) (frm value : Val)
  | duration (i : Nat) (name : String) (frm value : Val)
  | easing (i : Nat) (name : String) (t : Dbl)
  | interpolator (i : Nat) (name : String) (t : Dbl)

/-- The variables of a movement that has started: from, interpolator and duration. (sec-tween-set step 8.b) -/
structure Go where
  frm : Val
  f : Interpolator
  dur : Dbl

/-- The variables of the callback of the frame task that `set` creates: start, value, the options, and `none` for a movement that has not
    started. (sec-tween-set steps 6 to 8) -/
structure Move where
  start : Dbl
  value : Val
  dur : OVal
  ease : OVal
  ip : Option OVal
  go : Option Go

/-- The promise that a call of `set` returned: one that is resolved already, or that of a frame task. (sec-tween-set steps 5.d and 10) -/
inductive Prom where
  | resolved
  | task (i : Nat)

/-- The internal slots of a `Tween` (sec-tween), [[Tasks]] as indices, with the properties of the constructor's options object, the calls of the
    functions of the options, and the promises that `set` has returned. -/
structure Slots where
  cur : Val
  tgt : Val
  defaults : Props
  mine : List Nat
  log : List Call
  proms : List Prom

/-- A `Tween` with its frame tasks. (sec-tween) -/
abbrev St := Host Slots Move

/-- `new Tween(value, options)` (sec-tween-constructor). -/
def construct (value : Val) (options : Props) : St := ⟨⟨value, value, options, [], [], []⟩, [], []⟩

/-- The name of a function in the log. (sec-tween-options) -/
def OVal.name : OVal → String
  | .fn f => f.name
  | _ => ""

/-- The name of the `interpolate` function in the log. (sec-tween-options) -/
def ipName : Option OVal → String
  | none => "GetInterpolator"
  | some v => v.name

/-- The calls of steps 8.b.iii and 8.b.iv. (sec-tween-set) -/
def startLog (i : Nat) (m : Move) (frm : Val) : List Call :=
  .interpolate i (ipName m.ip) frm m.value :: (match m.dur with | .fn f => [.duration i f.name frm m.value] | _ => [])

/-- Steps 8.b.ii to 8.b.iv: the start of a movement, with the value of [[Current]]. (sec-tween-set) -/
def begin (m : Move) (cur : Val) : Option Go :=
  (callIp m.ip cur m.value).bind fun f => (callDur m.dur cur m.value).map fun d => ⟨cur, f, d⟩

/-- Steps 8.c to 8.f, for a movement that has started. `ab` is the tasks that step 8.b.v aborts. (sec-tween-set) -/
def advance (i : Nat) (now : Dbl) (s : Slots) (m : Move) (g : Go) (ab : List Nat) : Option (Ret Slots Move) :=
  let elapsed := now.sub m.start
  if g.dur.lt elapsed then
    some ⟨{ s with cur := m.value, mine := s.mine.filter (· != i) }, { m with go := some g }, ab, false⟩
  else
    let x := elapsed.div g.dur
    (callEase m.ease x).bind fun e => (g.f e).map fun v =>
      ⟨{ s with cur := v, log := s.log ++ [.easing i m.ease.name x, .interpolator i (ipName m.ip) e] }, { m with go := some g }, ab, true⟩

/-- The callback of step 8 of `Tween.prototype.set` (sec-tween-set). The tasks that precede task `i` in [[Tasks]] are those created before it. -/
def callback : Callback Slots Move := fun i now s m =>
  if now.lt m.start then some ⟨s, m, [], true⟩
  else
    match m.go with
    | some g => advance i now s m g []
    | none => (begin m s.cur).bind fun g =>
      advance i now { s with log := s.log ++ startLog i m s.cur, mine := s.mine.filter (fun j => !decide (j < i)) } m g
        (s.mine.filter fun j => decide (j < i))

/-- The condition of step 5. (sec-tween-set) -/
def immediate (o : Opts) (cur : Val) : Bool := o.duration.isZero || (cur.nullish && o.interpolate.isNone)

/-- The movement that steps 6 to 8 create. (sec-tween-set) -/
def moveOf (o : Opts) (now : Dbl) (value : Val) : Move :=
  ⟨now.add o.delay.toNum, value, o.duration, o.easing, o.interpolate, none⟩

/-- `Tween.prototype.set(value, options)` at the time `now` (sec-tween-set). The returned promise is the last one of `proms`. -/
def set (w : St) (now : Dbl) (value : Val) (options : Props) : St :=
  let o := merge w.obj.defaults options
  if immediate o w.obj.cur then
    let w' := w.obj.mine.foldl abort w
    { w' with obj := { w.obj with tgt := value, cur := value, mine := [], proms := w.obj.proms ++ [.resolved] } }
  else
    create { w with obj := { w.obj with
      tgt := value, mine := w.obj.mine ++ [w.tasks.length], proms := w.obj.proms ++ [.task w.tasks.length] } } (moveOf o now value)

/-- The state of the promise that the call `d` of `set` returned. (sec-tween-set) -/
def promise (w : St) (d : Nat) : Option PState :=
  match w.obj.proms[d]? with
  | some .resolved => some .fulfilled
  | some (.task i) => (w.tasks[i]?).map (·.promise)
  | none => none

/-! ### Accessors -/

/-- The accessor properties of `Tween.prototype`. (sec-tween-accessors) -/
inductive Slot where
  | current | target
deriving DecidableEq, Repr

/-- An accessor property: [[Get]], and [[Set]], `none` if it is undefined, for the current time and the assigned value. (sec-tween-accessors) -/
structure Accessor where
  get : St → Val
  set : Option (St → Dbl → Val → St)

/-- The table of sec-tween-accessors. -/
def accessor : Slot → Accessor
  | .current => ⟨fun w => w.obj.cur, none⟩
  | .target => ⟨fun w => w.obj.tgt, some fun w now v => set w now v []⟩

/-- The value of an accessor property, as user code reads it. (sec-tween-accessors) -/
def read (w : St) (a : Slot) : Val := (accessor a).get w

/-! ### Programs -/

/-- What user code and the host do. `defaults` changes the constructor's options object to have these properties; `frame` has the order in
    which the host calls the callbacks. (sec-tween, sec-frame-tasks) -/
inductive Op where
  | set (now : Dbl) (value : Val) (options : Props)
  | assign (a : Slot) (now : Dbl) (value : Val)
  | read (a : Slot)
  | defaults (o : Props)
  | frame (now : Dbl) (sched : List Nat)

/-- The result of an operation: nothing, the promise with an index, a value, or a thrown TypeError. (sec-tween) -/
inductive Out where
  | none
  | promise (d : Nat)
  | value (v : Val)
  | typeError

/-- One operation; `none` when a callback throws, after which the behavior is implementation-defined. An assignment to an accessor without
    a setter throws a TypeError in strict mode code (ECMA-262 6.2.5.6). (sec-tween-accessors, sec-tween-set, sec-runframetasks) -/
def step (w : St) : Op → Option (St × Out)
  | .set now v o => some (set w now v o, .promise w.obj.proms.length)
  | .assign a now v =>
    match (accessor a).set with
    | some f => some (f w now v, .none)
    | none => some (w, .typeError)
  | .read a => some (w, .value (Pkg21StdlibMotion09.read w a))
  | .defaults o => some ({ w with obj := { w.obj with defaults := o } }, .none)
  | .frame now sched => (runFrame callback now sched w).map fun w => (w, .none)

/-- The state after a program, `none` when a callback throws. (sec-tween) -/
def run (w : St) : List Op → Option St
  | [] => some w
  | op :: ops => (step w op).bind fun r => run r.1 ops

/-- The results of a program. (sec-tween) -/
def outs (w : St) : List Op → List Out
  | [] => []
  | op :: ops =>
    match step w op with
    | some r => r.2 :: outs r.1 ops
    | none => []

/-- The states that programs reach. (sec-tween) -/
def Reach (w : St) : Prop := ∃ v o ops, run (construct v o) ops = some w

end Pkg21StdlibMotion09
end SvelteStdlib
