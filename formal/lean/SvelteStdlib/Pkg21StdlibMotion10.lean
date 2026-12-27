/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-10: GetInterpolator (sec-getinterpolator) on the whole recursion, over
  ECMAScript values with object identity, and the movement of a `Tween` that uses it (sec-tween-set).

  Numbers are IEEE 754 doubles (`Dbl` of Pkg21StdlibMotion01Tables.lean), so NaN, the infinities and rounding are included. An object
  has an identity, a kind (ordinary object, Array, Date object), its own enumerable properties, and the other properties that Get
  finds (inherited or not enumerable). Arrays can be sparse. Symbols, BigInts and functions are values.

  An interpolator is a term `Interp`, what the closures of the algorithm capture. A call of it (`call`) gets the number of objects that
  interpolators have made so far and returns the value with the new number, so that "a new object for each t" is a statement.

  `Reached a b p x y` is the walk of the recursion: GetInterpolator(a, b) comes to the values x and y at the path p.
  The command `tween-interpolate` runs `set` and `runFrame` with `callback`, and through it `getInterpolator` and `call`.
  See spec/93-annex-d-formal/10-stdlib.md.
-/
import SvelteStdlib.Pkg21StdlibMotion09Frames

namespace SvelteStdlib
namespace Pkg21StdlibMotion10

open Motion Pkg21StdlibMotion01
open Pkg21StdlibMotion07 (PState timeClip)
open Pkg21StdlibMotion09 (Host Ret Callback Task create abort runTask runFrame)

/-! ### Values -/

/-- A property key that is a String: an array index, or another String. (sec-getinterpolator) -/
inductive Key where
  | idx (i : Nat)
  | name (s : String)
deriving DecidableEq, Repr, Inhabited

/-- The identity of an object: one of the program, or the `n`-th object that interpolators have made. (sec-getinterpolator) -/
inductive Id where
  | user (n : Nat)
  | made (n : Nat)
deriving DecidableEq, Repr, Inhabited

/-- What GetInterpolator distinguishes about an object: a Date object with its time value, an Array with its length, or neither.
    (sec-getinterpolator) -/
inductive Kind where
  | plain
  | arr (len : Nat)
  | date (t : Dbl)
deriving Repr, Inhabited

/-- An ECMAScript value. Symbols and functions are given by their identity. An object has its own enumerable properties with a String key, in
    the order of EnumerableOwnProperties (the elements, for an Array), and the other properties that Get finds. (sec-getinterpolator) -/
inductive V where
  | undef
  | null
  | bool (b : Bool)
  | num (x : Dbl)
  | str (s : String)
  | big (n : Int)
  | sym (n : Nat)
  | fn (n : Nat)
  | obj (id : Id) (kind : Kind) (own : List (Key × V)) (rest : List (Key × V))
deriving Repr, Inhabited

/-- The entry of a key in a list of properties. (sec-getinterpolator) -/
def find {α : Type} (k : Key) : List (Key × α) → Option α
  | [] => none
  | (j, v) :: l => if j = k then some v else find k l

/-- Get(a, k): an own property, or an inherited one, or `undefined`. (sec-getinterpolator steps 3.a and 4.d) -/
def V.get (a : V) (k : Key) : V :=
  match a with
  | .obj _ _ own rest => (find k own).getD ((find k rest).getD .undef)
  | _ => .undef

/-- IsStrictlyEqual (ECMA-262 7.2.15): objects, Symbols and functions by identity. (sec-getinterpolator step 1) -/
def V.same : V → V → Bool
  | .undef, .undef => true
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .num x, .num y => x.seq y
  | .str a, .str b => a == b
  | .big a, .big b => a == b
  | .sym a, .sym b => a == b
  | .fn a, .fn b => a == b
  | .obj i _ _ _, .obj j _ _ _ => i == j
  | _, _ => false

/-- Whether a value is NaN. (sec-getinterpolator step 1) -/
def V.isNaN : V → Bool
  | .num .nan => true
  | _ => false

/-- Whether a value is `undefined` or `null`. (sec-getinterpolator step 1) -/
def V.nullish : V → Bool
  | .undef => true
  | .null => true
  | _ => false

/-- `typeof` (ECMA-262 13.5.3). (sec-getinterpolator steps 2, 4 and 5) -/
def V.typeOf : V → String
  | .undef => "undefined"
  | .null => "object"
  | .bool _ => "boolean"
  | .num _ => "number"
  | .str _ => "string"
  | .big _ => "bigint"
  | .sym _ => "symbol"
  | .fn _ => "function"
  | .obj _ _ _ _ => "object"

/-- IsArray. (sec-getinterpolator steps 2 and 3) -/
def V.isArr : V → Bool
  | .obj _ (.arr _) _ _ => true
  | _ => false

/-- The time value of a Date object. (sec-getinterpolator step 4.b) -/
def V.time : V → Option Dbl
  | .obj _ (.date t) _ _ => some t
  | _ => none

/-! ### GetInterpolator -/

/-- An interpolator: one that returns a value (steps 1 and 6), `a + t * d` for a Number (step 5), a new Date object with the time value
    `an + t * d` (step 4.b), and a new Array or object with an interpolator for each element or property (steps 3 and 4.e).
    (sec-getinterpolator) -/
inductive Interp where
  | const (v : V)
  | num (a d : Dbl)
  | date (an d : Dbl)
  | obj (kind : Kind) (fns : List (Key × Interp))
deriving Repr, Inhabited

/-- What the steps of GetInterpolator other than the recursive ones decide: throw an Error, return an interpolator, or interpolate the
    elements or properties of b for a new object of a kind. (sec-getinterpolator) -/
inductive Head where
  | throws
  | done (f : Interp)
  | walk (kind : Kind)

/-- Steps 3 to 6 of GetInterpolator(a, b), without the recursion of steps 3.a and 4.d. (sec-getinterpolator) -/
def headKinds (a b : V) : Head :=
  match a, b with
  | .obj _ (.arr _) _ _, .obj _ k _ _ => .walk k                                     -- step 3
  | .obj _ _ _ _, .null => .throws                                                   -- step 4.a
  | .obj _ (.date x) _ _, .obj _ (.date y) _ _ => .done (.date x (y.sub x))          -- step 4.b
  | .obj _ _ _ _, .obj _ _ _ _ => .walk .plain                                       -- step 4.c
  | .num x, .num y => .done (.num x (y.sub x))                                       -- step 5
  | _, b => .done (.const b)                                                         -- step 6

/-- The steps of GetInterpolator(a, b), without the recursion of steps 3.a and 4.d. (sec-getinterpolator) -/
def head (a b : V) : Head :=
  if a.same b || a.isNaN then .done (.const a)                                        -- step 1
  else if a.nullish then .done (.const b)                                              -- step 1
  else if a.typeOf != b.typeOf || a.isArr != b.isArr then .throws                      -- step 2
  else headKinds a b

/-- Whether a property of b is interpolated: every own enumerable one for step 4.c, the elements for step 3.a.
    (sec-getinterpolator) -/
def Kind.takes : Kind → Key → Bool
  | .arr _, .name _ => false
  | _, _ => true

mutual
/-- GetInterpolator(a, b) (sec-getinterpolator); `none` when it throws an Error. -/
def getInterpolator (a : V) : V → Option Interp
  | .obj j k own rest =>
    match head a (.obj j k own rest) with
    | .throws => none
    | .done f => some f
    | .walk k' => (getInterpolators a k' own).map (.obj k')
  | b =>
    match head a b with
    | .done f => some f
    | _ => none
/-- Steps 3.a and 4.d: an interpolator for each element or property of b. (sec-getinterpolator) -/
def getInterpolators (a : V) (kind : Kind) : List (Key × V) → Option (List (Key × Interp))
  | [] => some []
  | (k, y) :: l =>
    if kind.takes k then
      match getInterpolator (a.get k) y with
      | none => none
      | some f => (getInterpolators a kind l).map ((k, f) :: ·)
    else getInterpolators a kind l
end

mutual
/-- Call(interpolator, undefined, « t »), when interpolators have made `n` objects so far: the value, and the number of objects afterwards.
    (sec-getinterpolator steps 1, 3.b, 4.b.ii, 4.e, 5 and 6) -/
def call (t : Dbl) : Interp → Nat → V × Nat
  | .const v, n => (v, n)
  | .num a d, n => (.num (a.add (t.mul d)), n)
  | .date a d, n => (.obj (.made n) (.date (timeClip (a.add (t.mul d)))) [] [], n + 1)
  | .obj k fns, n => (.obj (.made n) k (calls t fns (n + 1)).1 [], (calls t fns (n + 1)).2)
/-- The elements or properties of a new Array or object. (sec-getinterpolator steps 3.b and 4.e) -/
def calls (t : Dbl) : List (Key × Interp) → Nat → List (Key × V) × Nat
  | [], n => ([], n)
  | (k, f) :: l, n => ((k, (call t f n).1) :: (calls t l (call t f n).2).1, (calls t l (call t f n).2).2)
end

/-! ### The positions that the recursion reaches -/

/-- The elements of an Array, or the own enumerable properties of another object: what steps 3.a and 4.c take of b.
    (sec-getinterpolator) -/
def V.entries : V → List (Key × V)
  | .obj _ k own _ => own.filter fun p => k.takes p.1
  | _ => []

/-- The value at a path of keys. (sec-getinterpolator) -/
def V.at (v : V) : List Key → Option V
  | [] => some v
  | k :: p => (find k v.entries).bind fun w => w.at p

/-- lib.motion.interpolate.same applies: the same value, or the first is NaN. -/
def Kept (x y : V) : Prop := x.same y = true ∨ x = .num .nan

/-- lib.motion.interpolate.type-mismatch applies: the first value is neither `undefined`, `null` nor NaN, the values are not the same, and
    `typeof` differs, or one is an Array and the other is not. -/
def Mismatch (x y : V) : Prop :=
  ¬ Kept x y ∧ x ≠ .undef ∧ x ≠ .null ∧ (x.typeOf ≠ y.typeOf ∨ x.isArr ≠ y.isArr)

/-- lib.motion.interpolate.null applies: the first value is an object, and the second is `null`. -/
def ToNull (x y : V) : Prop := (∃ i k own rest, x = .obj i k own rest) ∧ y = .null

/-- Two Arrays that are not the same. (lib.motion.interpolate.array) -/
def Arrays (x y : V) : Prop :=
  ∃ i l own rest j m own' rest', x = .obj i (.arr l) own rest ∧ y = .obj j (.arr m) own' rest' ∧ i ≠ j

/-- Two objects that are not the same, not Arrays, and not both Date objects. (lib.motion.interpolate.object) -/
def Objects (x y : V) : Prop :=
  ∃ i k own rest j k' own' rest', x = .obj i k own rest ∧ y = .obj j k' own' rest' ∧ i ≠ j ∧
    x.isArr = false ∧ y.isArr = false ∧ (x.time = none ∨ y.time = none)

/-- GetInterpolator(a, b) comes to the values x and y at the path p: from two Arrays or two objects it goes to the elements or properties of
    the second, with what Get finds in the first. (sec-getinterpolator steps 3.a and 4.d) -/
inductive Reached : V → V → List Key → V → V → Prop where
  | here (a b : V) : Reached a b [] a b
  | down {a b y x' y' : V} {k : Key} {p : List Key} (h : Arrays a b ∨ Objects a b) (hk : find k b.entries = some y)
      (r : Reached (a.get k) y p x' y') : Reached a b (k :: p) x' y'

mutual
/-- The keys of every object in a value are distinct, as they are in ECMAScript. (sec-getinterpolator) -/
def V.distinct : V → Bool
  | .obj _ _ own _ => distincts own
  | _ => true
/-- Distinct keys, and the same in every value. (sec-getinterpolator) -/
def distincts : List (Key × V) → Bool
  | [] => true
  | (k, v) :: l => v.distinct && l.all (fun p => p.1 != k) && distincts l
end

/-! ### A Tween with the default interpolator -/

/-- The options of a movement that matter here: Numbers for `delay` and `duration`, and an easing function that returns a Number.
    (sec-tween-options) -/
structure Opts where
  delay : Dbl
  dur : Dbl
  ease : Dbl → Dbl

/-- The variables of the frame task that `set` creates; `go` is the interpolator once the movement has started. (sec-tween-set) -/
structure Move where
  start : Dbl
  value : V
  opts : Opts
  go : Option Interp

/-- The slots of a `Tween`, with the number of objects that interpolators have made. (sec-tween) -/
structure Slots where
  cur : V
  tgt : V
  mine : List Nat
  next : Nat

/-- A `Tween` with its frame tasks (Pkg21StdlibMotion09Frames.lean). (sec-tween, sec-frame-tasks) -/
abbrev St := Host Slots Move

/-- `new Tween(value)`. (sec-tween-constructor) -/
def construct (value : V) : St := ⟨⟨value, value, [], 0⟩, [], []⟩

/-- Steps 8.c to 8.f of `set`, for a movement that has started; `ab` is the tasks that step 8.b.v aborts. (sec-tween-set) -/
def advance (i : Nat) (now : Dbl) (s : Slots) (m : Move) (f : Interp) (ab : List Nat) : Ret Slots Move :=
  let elapsed := now.sub m.start
  if m.opts.dur.lt elapsed then
    ⟨{ s with cur := m.value, mine := s.mine.filter (· != i) }, { m with go := some f }, ab, false⟩
  else
    let r := call (m.opts.ease (elapsed.div m.opts.dur)) f s.next
    ⟨{ s with cur := r.1, next := r.2 }, { m with go := some f }, ab, true⟩

/-- The callback of step 8 of `set`; `none` when GetInterpolator throws. (sec-tween-set) -/
def callback : Callback Slots Move := fun i now s m =>
  if now.lt m.start then some ⟨s, m, [], true⟩
  else match m.go with
    | some f => some (advance i now s m f [])
    | none => (getInterpolator s.cur m.value).map fun f =>
      advance i now { s with mine := s.mine.filter (fun j => !decide (j < i)) } m f (s.mine.filter fun j => decide (j < i))

/-- The condition of step 5 of `set`, without an `interpolate` option. (sec-tween-set) -/
def immediate (o : Opts) (cur : V) : Bool := o.dur.seq (litD 0 0) || cur.nullish

/-- `Tween.prototype.set(value, options)` at the time `now`; it does not throw. (sec-tween-set) -/
def set (w : St) (now : Dbl) (value : V) (o : Opts) : St :=
  if immediate o w.obj.cur then
    let w' := w.obj.mine.foldl abort w
    { w' with obj := { w.obj with tgt := value, cur := value, mine := [] } }
  else
    create { w with obj := { w.obj with tgt := value, mine := w.obj.mine ++ [w.tasks.length] } } ⟨now.add o.delay, value, o, none⟩

/-- Animation frames, each with its time and the order of the callbacks; `none` when a callback throws. (sec-runframetasks) -/
def frames (w : St) : List (Dbl × List Nat) → Option St
  | [] => some w
  | f :: fs => (runFrame callback f.1 f.2 w).bind fun w => frames w fs

end Pkg21StdlibMotion10
end SvelteStdlib
