/-
  Annex D (SvelteStdlib, area "full"): GetInterpolator (sec-getinterpolator), the default
  `interpolate` option of `Tween` and `tweened`, over JavaScript values whose numbers are those of
  an ordered field `F`.

  JavaScript values enter as the type `JV F`, a description of the values that GetInterpolator
  distinguishes (sec-annex-d-stdlib-javascript): `undefined`, `null`, NaN, numbers, Date objects
  (by their time value), strings, Booleans, arrays and plain objects (with their own enumerable
  string keys, in order). Object identity is not modelled: two object values are never
  IsStrictlyEqual (step 1 compares them by identity; the same object passed twice is the case of
  step 1 that the model leaves out).
-/
import SvelteStdlib.Motion

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace FullInterp

open Lean.Grind Motion

/-- JavaScript values as GetInterpolator sees them. (sec-getinterpolator) -/
inductive JV (F : Type) where
  | undef
  | null
  | nan
  | num (x : F)
  | date (t : F)
  | str (s : String)
  | bool (b : Bool)
  | arr (xs : List (JV F))
  | obj (kvs : List (String × JV F))

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F] [OrderedRing F]
  [DecidableEq F] [DecidableLT F]

namespace JV

/-- `typeof` (ECMA-262 13.5.3). (sec-getinterpolator) -/
def typeOf : JV F → String
  | undef => "undefined"
  | null | date _ | arr _ | obj _ => "object"
  | nan | num _ => "number"
  | str _ => "string"
  | bool _ => "boolean"

/-- IsArray. (sec-getinterpolator) -/
def isArr : JV F → Bool
  | arr _ => true
  | _ => false

/-- IsStrictlyEqual (ECMA-262 7.2.15) for the values of the model: primitives by value, NaN equal
    to nothing, objects never (identity is not modelled). (sec-getinterpolator step 1) -/
def seq : JV F → JV F → Bool
  | undef, undef => true
  | null, null => true
  | num x, num y => decide (x = y)
  | str a, str b => a == b
  | bool a, bool b => a == b
  | _, _ => false

/-- Whether a value is NaN, for step 1 (sec-getinterpolator step 1). -/
def isNaN : JV F → Bool
  | nan => true
  | _ => false

/-- Whether a value is `undefined` or `null`, for step 1 (sec-getinterpolator step 1). -/
def isNullish : JV F → Bool
  | undef | null => true
  | _ => false

/-- The property `k` of a value (undefined when absent; Date objects have no own enumerable
    properties). (sec-getinterpolator) -/
def getKey (a : JV F) (k : String) : JV F :=
  match a with
  | obj kvs => (kvs.find? (fun p => p.1 == k)).map (·.2) |>.getD undef
  | _ => undef

/-- The element `i` of a value (undefined when absent). (sec-getinterpolator) -/
def getIdx (a : JV F) (i : Nat) : JV F :=
  match a with
  | arr xs => xs.getD i undef
  | _ => undef

end JV

open JV

mutual
/-- GetInterpolator(a, b) (sec-getinterpolator): `none` when it throws an Error (steps 2 and
    4.a), otherwise the interpolator, a function of t. -/
def interp : JV F → JV F → Option (F → JV F)
  | a, b =>
    if seq a b || isNaN a then some (fun _ => a)
    else if isNullish a then some (fun _ => b)
    else if typeOf a != typeOf b || isArr a != isArr b then none
    else match b with
      | arr bs => (interpArr a 0 bs).map (fun fs t => arr (fs.map (fun f => f t)))
      | null => none
      | date y => match a with
        | date x => some (fun t => date (x + t * (y - x)))
        | _ => some (fun _ => obj [])
      | obj kvs => (interpObj a kvs).map (fun fs t => obj (fs.map (fun p => (p.1, p.2 t))))
      | num y => match a with
        | num x => some (fun t => num (lerp x y t))
        | _ => some (fun _ => b)
      | _ => some (fun _ => b)

/-- Step 3.a: an interpolator for each index i of b (from index `i`). (sec-getinterpolator) -/
def interpArr (a : JV F) (i : Nat) : List (JV F) → Option (List (F → JV F))
  | [] => some []
  | b :: bs => do
    let f ← interp (getIdx a i) b
    let fs ← interpArr a (i + 1) bs
    some (f :: fs)

/-- Steps 4.c and 4.d: an interpolator for each own enumerable key of b. (sec-getinterpolator) -/
def interpObj (a : JV F) : List (String × JV F) → Option (List (String × (F → JV F)))
  | [] => some []
  | (k, b) :: kvs => do
    let f ← interp (getKey a k) b
    let fs ← interpObj a kvs
    some ((k, f) :: fs)
end

mutual
/-- `a` contains neither NaN nor a Date object, at any depth. (sec-getinterpolator) -/
def plain : JV F → Bool
  | nan => false
  | date _ => false
  | arr xs => plains xs
  | obj kvs => plainKV kvs
  | _ => true
/-- `plain` for every element (sec-getinterpolator). -/
def plains : List (JV F) → Bool
  | [] => true
  | x :: xs => plain x && plains xs
/-- `plain` for every value (sec-getinterpolator). -/
def plainKV : List (String × JV F) → Bool
  | [] => true
  | (_, x) :: xs => plain x && plainKV xs
end

end FullInterp
end SvelteStdlib
