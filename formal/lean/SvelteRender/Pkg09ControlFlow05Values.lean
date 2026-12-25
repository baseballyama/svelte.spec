/-
  Annex D.6 (SvelteRender): the values that each blocks iterate over and compare.

  The model of client rendering takes the operations on JavaScript values from an oracle
  (`SvelteCore.JsOracle`). This module gives a concrete oracle, `oracle`, whose values include the
  ones for which the clauses of chapter 09 make distinctions: `NaN`, `-0` and `+0`, infinities,
  fractions, BigInt, Strings as sequences of UTF-16 code units, Symbols, arrays, state proxies,
  Sets, Maps, objects with arbitrary properties and with an iterator, and functions. Its
  operations are the algorithms of ECMA-262: ToBoolean, IsStrictlyEqual, SameValueZero,
  ToLength, GetV, `%Array.from%` with the iterator protocol, CreateListFromArrayLike.

  `devCtx` is the evaluation of a component compiled in development mode: the key expression of
  a keyed each block is evaluated twice in succession (sec-createeachblock step 3.d.iii).

  Simplifications (Annex D.6): numbers are exact rationals (arithmetic is not rounded); the
  contents of an object are part of its value, next to its identity, and nothing mutates it; an
  iteration that never ends is not a value of the model (`JIter.halts`); properties are data
  properties (an exception can come from an iterator, not from a property).
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Blocks
import SvelteRender.Tiny

namespace SvelteRender.Pkg09ControlFlow05

open SvelteCore

/-! ## Values -/

/-- A Number value (ECMA-262 6.1.6.1): NaN, an infinity (`neg`: -∞), -0, or a finite number, where
    `fin 0` is +0 (if.truthiness, each.key.equality). -/
inductive JNum where
  | nan
  | inf (neg : Bool)
  | negZero
  | fin (q : Rat)
deriving DecidableEq, Inhabited

/-- A property key (ECMA-262 6.1.7): an array index, which stands for its canonical String
    (`! ToString(i)`, sec-createeachblock step 3.d.i), or any other String. -/
inductive PKey where
  | idx (n : Nat)
  | name (s : String)
deriving DecidableEq, Inhabited, Repr

/-- An ECMAScript language value. A String is its sequence of UTF-16 code units (ECMA-262 6.1.4).
    An object has an identity `id` and its contents:

* `arr`: an Array with its elements (each.collection.array);
* `arrOwn`: an Array with an own `@@iterator` property, which replaces the iterator of its elements:
  a method, given by the number of its iterator in the heap, or undefined;
* `set`, `map`: a Set, a Map, with their entries in insertion order (each.collection.iterable);
* `plain`: an object with data properties and, if it has an `@@iterator` method, the number of
  its iterator in the heap (each.collection.iterable, each.collection.array-like);
* `fn`: a function with its name and its `length`;
* `proxy`: a state proxy (sec-createstateproxy) of its target: reads go to the target.

  `intr` is a well-known intrinsic, a function of the model, or a runtime error. -/
inductive JV where
  | undef
  | null
  | bool (b : Bool)
  | num (x : JNum)
  | big (n : Int)
  | str (u : List UInt16)
  | sym (id : Nat)
  | intr (name : String)
  | arr (id : Nat) (xs : List JV)
  | arrOwn (id : Nat) (xs : List JV) (iter : Option Nat)
  | set (id : Nat) (xs : List JV)
  | map (id : Nat) (kvs : List (JV × JV))
  | plain (id : Nat) (props : List (PKey × JV)) (iter : Option Nat)
  | fn (id : Nat) (name : String) (arity : Nat)
  | proxy (id : Nat) (target : JV)
deriving Inhabited

/-- The UTF-16 code units of a code point (ECMA-262 11.1.1, UTF16EncodeCodePoint). -/
def encodeChar (c : Char) : List UInt16 :=
  if c.toNat < 0x10000 then [UInt16.ofNat c.toNat]
  else [UInt16.ofNat (0xD800 + (c.toNat - 0x10000) / 0x400),
        UInt16.ofNat (0xDC00 + (c.toNat - 0x10000) % 0x400)]

/-- The UTF-16 code units of a text (ECMA-262 11.1.2, CodePointsToString). -/
def units (s : List Char) : List UInt16 := s.flatMap encodeChar

/-- The String value of a Lean string (sec-annex-d-render-javascript). -/
def ofS (s : String) : JV := .str (units s.toList)

/-- Whether a code unit is a leading surrogate (ECMA-262 6.1.4). -/
def isLead (u : UInt16) : Bool := 0xD800 ≤ u.toNat && u.toNat ≤ 0xDBFF
/-- Whether a code unit is a trailing surrogate (ECMA-262 6.1.4). -/
def isTrail (u : UInt16) : Bool := 0xDC00 ≤ u.toNat && u.toNat ≤ 0xDFFF

/-- The pieces that the iterator of a String produces, one per code point (ECMA-262 22.1.5.1 and
    11.1.4 CodePointAt; each.collection.iterable): a surrogate pair is one piece, every other
    code unit, a lone surrogate included, is a piece of its own. -/
def codePoints : List UInt16 → List (List UInt16)
  | [] => []
  | [u] => [[u]]
  | u :: v :: rest =>
    if isLead u && isTrail v then [u, v] :: codePoints rest else [u] :: codePoints (v :: rest)

/-- The text of a sequence of code units, for the DOM; a lone surrogate, which a Lean string
    cannot hold, becomes U+FFFD (sec-annex-d-render-dom). -/
def textOfUnits (u : List UInt16) : String :=
  String.ofList ((codePoints u).map fun p => match p with
    | [a, b] => Char.ofNat (0x10000 + (a.toNat - 0xD800) * 0x400 + (b.toNat - 0xDC00))
    | [a] => if isLead a || isTrail a then '\uFFFD' else Char.ofNat a.toNat
    | _ => '\uFFFD')

/-! ## Conversions -/

/-- The digits after the decimal point of `r / d`, at most `n` of them (Number::toString). -/
def fracDigits (d : Nat) : Nat → Nat → List Char
  | 0, _ => []
  | n + 1, r => if r = 0 then [] else Char.ofNat (48 + r * 10 / d) :: fracDigits d n (r * 10 % d)

/-- Number::toString (ECMA-262 6.1.6.1.20) for numbers without an exponent. -/
def JNum.toS : JNum → String
  | .nan => "NaN"
  | .inf neg => if neg then "-Infinity" else "Infinity"
  | .negZero => "0"
  | .fin q =>
    let s := toString (q.num.natAbs / q.den)
    let f := fracDigits q.den 20 (q.num.natAbs % q.den)
    (if q.num < 0 then "-" else "") ++ s ++ (if f.isEmpty then "" else "." ++ String.ofList f)

mutual
/-- ToString (ECMA-262 7.1.17), with `Array.prototype.join` for arrays and
    `Object.prototype.toString` for the other objects. -/
def toS : JV → String
  | .undef => "undefined"
  | .null => "null"
  | .bool b => if b then "true" else "false"
  | .num x => x.toS
  | .big n => toString n
  | .str u => textOfUnits u
  | .sym _ => "Symbol()"
  | .intr n => n
  | .arr _ xs => joinS xs
  | .arrOwn _ xs _ => joinS xs
  | .set _ _ => "[object Set]"
  | .map _ _ => "[object Map]"
  | .plain _ _ _ => "[object Object]"
  | .fn _ n _ => n
  | .proxy _ t => toS t
/-- `Array.prototype.join` with "," (ECMA-262 23.1.3.18). -/
def joinS : List JV → String
  | [] => ""
  | [x] => elemS x
  | x :: xs => elemS x ++ "," ++ joinS xs
/-- An element in `Array.prototype.join`: empty for undefined and null (ECMA-262 23.1.3.18). -/
def elemS : JV → String
  | .undef => ""
  | .null => ""
  | v => toS v
end

/-- ToBoolean (ECMA-262 7.1.2; if.truthiness): undefined, null, false, ±0, NaN, 0n and the empty
    String are false; every other value, so every object, is true. -/
def toBool : JV → Bool
  | .undef => false
  | .null => false
  | .bool b => b
  | .num .nan => false
  | .num (.inf _) => true
  | .num .negZero => false
  | .num (.fin q) => q != 0
  | .big n => n != 0
  | .str u => !u.isEmpty
  | _ => true

/-- Type(v) (ECMA-262 6.1). -/
def typeOf : JV → JsType
  | .undef => .undefined
  | .null => .null
  | .bool _ => .boolean
  | .num _ => .number
  | .big _ => .bigint
  | .str _ => .string
  | .sym _ => .symbol
  | _ => .object

/-- The identity of an object (ECMA-262 6.1.7): objects are the same value only when they are the
    same object (each.key.equality). -/
def objId : JV → Option Nat
  | .arr i _ | .arrOwn i _ _ | .set i _ | .map i _ | .plain i _ _ | .fn i _ _ | .proxy i _ => some i
  | _ => none

/-- Number::equal (ECMA-262 6.1.6.1.13): NaN is not equal to NaN, +0 is equal to -0. -/
def JNum.eqv : JNum → JNum → Bool
  | .nan, _ => false
  | _, .nan => false
  | .inf a, .inf b => a == b
  | .negZero, .negZero => true
  | .negZero, .fin q => q == 0
  | .fin q, .negZero => q == 0
  | .fin a, .fin b => a == b
  | _, _ => false

/-- The equality of two values that are not both Numbers, which IsStrictlyEqual, SameValue and
    SameValueZero share (ECMA-262 7.2.12, SameValueNonNumber). -/
def eqNonNum : JV → JV → Bool
  | .undef, .undef => true
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .big a, .big b => a == b
  | .str a, .str b => a == b
  | .sym a, .sym b => a == b
  | .intr a, .intr b => a == b
  | a, b => match objId a, objId b with
    | some i, some j => i == j
    | _, _ => false

/-- IsStrictlyEqual (ECMA-262 7.2.14; each.key.volatile). -/
def strictEq : JV → JV → Bool
  | .num a, .num b => a.eqv b
  | a, b => eqNonNum a b

/-- SameValueZero (ECMA-262 7.2.11; each.key.equality, each.key.duplicate). -/
def sameValueZero : JV → JV → Bool
  | .num .nan, .num .nan => true
  | .num a, .num b => a.eqv b
  | a, b => eqNonNum a b

/-- SameValue (ECMA-262 7.2.10). -/
def sameValue : JV → JV → Bool
  | .num a, .num b => a == b
  | a, b => eqNonNum a b

/-- The runtime error or exception named `name` (sec-annex-d-render-javascript). -/
def err (name : String) : JV := .intr name

/-- StringToNumber (ECMA-262 7.1.4.1.1), for decimal integer literals; other texts give NaN
    (sec-annex-d-render-javascript, a simplification). -/
def strNum (s : String) : JNum :=
  let t := s.trimAscii.toString
  if t = "" then .fin 0 else match t.toInt? with
    | some n => .fin n
    | none => .nan

/-- ToNumber (ECMA-262 7.1.4). -/
def toNum : JV → Except JV JNum
  | .undef => .ok .nan
  | .null => .ok (.fin 0)
  | .bool b => .ok (.fin (if b then 1 else 0))
  | .num x => .ok x
  | .big _ => .error (err "TypeError")
  | .sym _ => .error (err "TypeError")
  | .intr _ => .ok .nan
  | v => .ok (strNum (toS v))

/-- 2^53 - 1, the largest value of ToLength (ECMA-262 7.1.20). -/
def maxSafe : Nat := 9007199254740991
/-- 2^32 - 1, the largest length of an Array (ECMA-262 10.4.2). -/
def maxLen : Nat := 4294967295

/-- ToLength of a Number (ECMA-262 7.1.20; each.collection.array-like): the integral part between 0
    and 2^53 - 1. -/
def JNum.toLength : JNum → Nat
  | .nan => 0
  | .inf neg => if neg then 0 else maxSafe
  | .negZero => 0
  | .fin q => min q.floor.toNat maxSafe

/-- ToLength (ECMA-262 7.1.20). -/
def toLength (v : JV) : Except JV Nat := (toNum v).map JNum.toLength

/-! ## Properties and iterators -/

/-- The property key of a String (ECMA-262 6.1.7): an array index when the String is the canonical
    text of a natural number. -/
def toKey (s : String) : PKey :=
  match s.toNat? with
  | some n => if toString n = s then .idx n else .name s
  | none => .name s

/-- The property `k` of a value that is neither undefined nor null (GetV, ECMA-262 7.3.3): a
    missing property is undefined (each.collection.array-like). -/
def prop : JV → PKey → JV
  | .arr _ xs, .idx n => xs[n]?.getD .undef
  | .arr _ xs, .name s => if s = "length" then .num (.fin (xs.length : Nat)) else .undef
  | .arrOwn _ xs _, .idx n => xs[n]?.getD .undef
  | .arrOwn _ xs _, .name s => if s = "length" then .num (.fin (xs.length : Nat)) else .undef
  | .str u, .idx n => (u[n]?.map (fun c => JV.str [c])).getD .undef
  | .str u, .name s => if s = "length" then .num (.fin (u.length : Nat)) else .undef
  | .set _ xs, .name s => if s = "size" then .num (.fin (xs.length : Nat)) else .undef
  | .map _ kvs, .name s => if s = "size" then .num (.fin (kvs.length : Nat)) else .undef
  | .plain _ props _, k => (props.lookup k).getD .undef
  | .fn _ n a, .name s =>
    if s = "length" then .num (.fin (a : Nat)) else if s = "name" then ofS n else .undef
  | .proxy _ t, k => prop t k
  | _, _ => .undef

/-- Whether a value is undefined or null (each.collection.nullish). -/
def nullish : JV → Bool
  | .undef | .null => true
  | _ => false

/-- GetV(v, k) (ECMA-262 7.3.3): a TypeError for undefined and null. -/
def getV (v : JV) (k : PKey) : Except JV JV :=
  if nullish v then .error (err "TypeError") else .ok (prop v k)

/-- The result of one call of the `next` method of an iterator (ECMA-262 7.4, IteratorStepValue):
    a value, the end of the iteration, or an exception. -/
inductive IterStep where
  | yield (v : JV)
  | done
  | throw (e : JV)

/-- Whether an iterator goes on after a step (ECMA-262 7.4). -/
def IterStep.goesOn : IterStep → Bool
  | .yield _ => true
  | _ => false

/-- An iterator, as the results of its successive calls of `next`: `next n` is the result of call
    number `n`. Every iterator, whatever its internal state (a generator, a cursor in a
    collection), gives such a sequence in one iteration (each.collection.iterable). The iteration
    ends: an endless one never gives a list, and %Array.from% never returns. -/
structure JIter where
  next : Nat → IterStep
  halts : ∃ n, (next n).goesOn = false

/-- The iterator that produces the values `xs` and then ends, or throws `e` (ECMA-262 7.4). -/
def JIter.ofList (xs : List JV) (e : Option JV := none) : JIter where
  next n := match xs[n]? with
    | some x => .yield x
    | none => match e with
      | none => .done
      | some e => .throw e
  halts := ⟨xs.length, by
    rw [List.getElem?_eq_none (Nat.le_refl _)]; cases e <;> rfl⟩

/-- Whether the iterator ends at call number `i` or later (ECMA-262 7.4). -/
def JIter.Ends (it : JIter) (i : Nat) : Prop := ∃ n, i ≤ n ∧ (it.next n).goesOn = false

/-- After a call that produced a value, the end is at a later call (ECMA-262 7.4). -/
theorem JIter.Ends.succ {it : JIter} {i : Nat} (h : it.Ends i) (hg : (it.next i).goesOn = true) :
    it.Ends (i + 1) := by
  obtain ⟨n, hn, he⟩ := h
  refine ⟨n, ?_, he⟩
  rcases Nat.lt_or_eq_of_le hn with h | h
  · exact h
  · subst h; rw [hg] at he; cases he

/-- The order in which the calls of `next` are made, which ends (`JIter.halts`; ECMA-262 7.4). -/
instance JIter.wf (it : JIter) : WellFoundedRelation {i : Nat // it.Ends i} where
  rel a b := a.1 = b.1 + 1 ∧ (it.next b.1).goesOn = true
  wf := by
    refine ⟨fun ⟨i, hi⟩ => ?_⟩
    obtain ⟨n, hn, he⟩ := hi
    have key : ∀ d i (h : it.Ends i), i + d = n →
        Acc (fun a b : {i : Nat // it.Ends i} => a.1 = b.1 + 1 ∧ (it.next b.1).goesOn = true)
          ⟨i, h⟩ := by
      intro d
      induction d with
      | zero =>
        intro i h hi
        refine ⟨_, fun ⟨j, hj'⟩ hj => ?_⟩
        have hg := hj.2
        rw [Nat.add_zero] at hi
        subst hi
        simp only at hg
        rw [he] at hg
        cases hg
      | succ d ih =>
        intro i h hi
        refine ⟨_, fun ⟨j, hj'⟩ hj => ?_⟩
        have h1 := hj.1
        simp only at h1
        subst h1
        exact ih (i + 1) hj' (by omega)
    exact key (n - i) i _ (by omega)

/-- The loop of `%Array.from%` over an iterator from call number `i` on (ECMA-262 23.1.2.1 step
    6.e; each.collection.iterable): the values produced, in order, or the exception thrown. -/
def JIter.collect (it : JIter) (i : {i : Nat // it.Ends i}) : Except JV (List JV) :=
  match h : it.next i.1 with
  | .yield v => do
    let vs ← it.collect ⟨i.1 + 1, i.2.succ (by rw [h]; rfl)⟩
    pure (v :: vs)
  | .done => pure []
  | .throw e => throw e
termination_by i
decreasing_by exact ⟨by trivial, by rw [h]; rfl⟩

/-- The values that an iterator produces, from the first call of `next` on (ECMA-262 7.4,
    each.collection.iterable). -/
def JIter.run (it : JIter) : Except JV (List JV) :=
  it.collect ⟨0, it.halts.elim fun n h => ⟨n, Nat.zero_le _, h⟩⟩

/-- The heap (sec-annex-d-render-javascript): the next free object identity, the counter that the
    impure function `tick` of the generated tests increments, and the iterators of the `plain`
    objects. -/
structure JHeap where
  fresh : Nat := 0
  count : Nat := 0
  iters : List JIter := []

/-- Fresh entry arrays `[key, value]` for the iterator of a Map (ECMA-262 24.1.5.1), with
    identities from `n` on. -/
def entryArrays : Nat → List (JV × JV) → List JV
  | _, [] => []
  | n, (k, v) :: kvs => .arr n [k, v] :: entryArrays (n + 1) kvs

/-- The iterator of a value: the call of its `@@iterator` method, `none` when it has none
    (ECMA-262 7.3.11 GetMethod; each.collection.iterable). Strings, arrays, Sets and Maps have the
    iterators of ECMA-262; a `plain` object, and an Array with an own `@@iterator` property, has the
    one that it declares. -/
def iteratorOf (h : JHeap) : JV → Option JIter
  | .str u => some (.ofList ((codePoints u).map .str))
  | .arr _ xs => some (.ofList xs)
  | .arrOwn _ _ (some i) => h.iters[i]?
  | .set _ xs => some (.ofList xs)
  | .map _ kvs => some (.ofList (entryArrays h.fresh kvs))
  | .plain _ _ (some i) => h.iters[i]?
  | .proxy _ t => iteratorOf h t
  | _ => none

/-- IsArray (ECMA-262 7.2.2): an Array, or a proxy of one (each.collection.array). -/
def isArray : JV → Bool
  | .arr _ _ => true
  | .arrOwn _ _ _ => true
  | .proxy _ t => isArray t
  | _ => false

/-- The `length` of a value read as an array-like, then its properties at the indices below it
    (LengthOfArrayLike and CreateListFromArrayLike, ECMA-262 7.3.18 and 7.3.19). -/
def readArrayLike (v : JV) : Except JV (List JV) := do
  let l ← getV v (.name "length")
  let n ← toLength l
  (List.range n).mapM (fun i => getV v (.idx i))

/-- `%Array.from%(v)` (ECMA-262 23.1.2.1), as the list of the elements of the new array: the values
    of the iterator of `v` if it has one (each.collection.iterable), otherwise the properties of
    `v` read as an array-like (each.collection.array-like, each.collection.other). A length above
    2^32 - 1 is a RangeError. -/
def arrayFrom (h : JHeap) (v : JV) : Except JV (List JV) :=
  if nullish v then throw (err "TypeError") else
  match iteratorOf h v with
  | some it => do
    let xs ← it.run
    if maxLen < xs.length then throw (err "RangeError") else pure xs
  | none => do
    let l ← getV v (.name "length")
    let n ← toLength l
    if maxLen < n then throw (err "RangeError")
    else (List.range n).mapM (fun i => getV v (.idx i))

/-! ## Evaluation of the expressions of the generated tests -/

section eval
variable {m : Type → Type} [Monad m] [MonadExceptOf JV m] (h : JsHost m JV JHeap)

/-- Throw the exception of a pure computation (sec-annex-d-render-tiny). -/
def liftE {α : Type} : Except JV α → m α
  | .ok a => pure a
  | .error e => throwThe JV e

/-- A new object identity (ECMA-262 10.1.12, OrdinaryObjectCreate). -/
def alloc : m Nat := do
  let hp ← h.getHeap
  h.setHeap { hp with fresh := hp.fresh + 1 }
  pure hp.fresh

/-- A literal of the tiny language (sec-annex-d-render-tiny). -/
def ofTiny : Tiny.TV → JV
  | .undef => .undef
  | .null => .null
  | .bool b => .bool b
  | .num n => .num (.fin n)
  | .str s => ofS s
  | _ => .undef

/-- The negation of a Number (ECMA-262 6.1.6.1.1). -/
def JNum.neg : JNum → JNum
  | .nan => .nan
  | .inf n => .inf (!n)
  | .negZero => .fin 0
  | .fin q => if q = 0 then .negZero else .fin (-q)

/-- The operators `+`, `-`, `*` on finite Numbers, NaN otherwise (sec-annex-d-render-tiny). -/
def arith (op : String) : JNum → JNum → JNum
  | .fin a, .fin b => if op == "+" then .fin (a + b) else if op == "-" then .fin (a - b)
    else .fin (a * b)
  | _, _ => .nan

/-- The code units of the String of a value (ToString, sec-annex-d-render-tiny). -/
def strUnits : JV → List UInt16
  | .str u => u
  | v => units (toS v).toList

/-- The binary operators that evaluate both operands (sec-annex-d-render-tiny). -/
def binop (op : String) (a b : JV) : Except JV JV :=
  if op == "===" then .ok (.bool (strictEq a b))
  else if op == "!==" then .ok (.bool (!strictEq a b))
  else if op == "+" && (typeOf a == .string || typeOf b == .string || typeOf a == .object ||
      typeOf b == .object) then .ok (.str (strUnits a ++ strUnits b))
  else if op == "+" || op == "-" || op == "*" then do
    let x ← toNum a
    let y ← toNum b
    pure (.num (arith op x y))
  else .error (err s!"unsupported operator {op}")

/-- The global names of the generated tests (sec-annex-d-render-tiny): `NaN`, `Infinity`, the
    functions `String` and `Symbol`, and `tick`, which returns 0, 1, 2, ... on successive calls. -/
def globals : String → Option JV
  | "NaN" => some (.num .nan)
  | "Infinity" => some (.num (.inf false))
  | "String" => some (.intr "String")
  | "Symbol" => some (.intr "Symbol")
  | "tick" => some (.intr "tick")
  | _ => none

/-- The property key of the value of a computed member access (ToPropertyKey, ECMA-262 7.1.19). -/
def keyOf : JV → PKey
  | v => toKey (toS v)

/-- Call a function of the tests (`globals`; sec-annex-d-render-tiny). -/
def callGlobal (f : JV) (args : List JV) : m JV :=
  match f with
  | .intr "String" => pure (.str (strUnits (args.headD (.str []))))
  | .intr "Symbol" => do pure (.sym (← alloc h))
  | .intr "tick" => do
    let hp ← h.getHeap
    h.setHeap { hp with count := hp.count + 1 }
    pure (.num (.fin (hp.count : Nat)))
  | _ => throwThe JV (err "TypeError")

mutual
/-- Evaluate an expression of the tiny language on the values of this module
    (sec-annex-d-render-tiny); an array or object literal creates a new object. -/
def evalJ : Nat → Tiny.TE → m JV
  | 0, _ => throwThe JV (err "evaluation bound")
  | _ + 1, .lit v => pure (ofTiny v)
  | _ + 1, .var n => match h.resolve n with
    | some l => h.read l
    | none => match globals n with
      | some v => pure v
      | none => h.readGlobal n
  | n + 1, .arr es => do
    let xs ← evalJL n es
    pure (.arr (← alloc h) xs)
  | n + 1, .obj kvs => do
    let ps ← evalJP n kvs
    pure (.plain (← alloc h) ps none)
  | n + 1, .mem e k opt => do
    let v ← evalJ n e
    if opt && nullish v then pure .undef else liftE (getV v (toKey k))
  | n + 1, .idx e i => do
    let v ← evalJ n e
    let k ← evalJ n i
    liftE (getV v (keyOf k))
  | n + 1, .un op e => do
    let v ← evalJ n e
    if op == "!" then pure (.bool (!toBool v))
    else match v with
      | .big b => pure (.big (-b))
      | _ => liftE ((toNum v).map (fun x => .num x.neg))
  | n + 1, .bin op a b => do
    let x ← evalJ n a
    if op == "&&" then (if toBool x then evalJ n b else pure x)
    else if op == "||" then (if toBool x then pure x else evalJ n b)
    else if op == "??" then (if nullish x then evalJ n b else pure x)
    else do
      let y ← evalJ n b
      liftE (binop op x y)
  | n + 1, .cond c a b => do
    let x ← evalJ n c
    if toBool x then evalJ n a else evalJ n b
  | n + 1, .call f args => do
    let g ← evalJ n f
    let vs ← evalJL n args
    callGlobal h g vs
/-- Evaluate a list of expressions (sec-annex-d-render-tiny). -/
def evalJL : Nat → List Tiny.TE → m (List JV)
  | 0, _ => pure []
  | _ + 1, [] => pure []
  | n + 1, e :: es => do
    let v ← evalJ n e
    let vs ← evalJL n es
    pure (v :: vs)
/-- Evaluate the properties of an object literal (sec-annex-d-render-tiny). -/
def evalJP : Nat → List (String × Tiny.TE) → m (List (PKey × JV))
  | 0, _ => pure []
  | _ + 1, [] => pure []
  | n + 1, (k, e) :: kvs => do
    let v ← evalJ n e
    let rest ← evalJP n kvs
    pure ((toKey k, v) :: rest)
end

mutual
/-- BindingInitialization of a pattern (ECMA-262 8.6.2; each.context-pattern). -/
def bindJ : Nat → Tiny.TP → JV → m (List (String × JV))
  | 0, _, _ => throwThe JV (err "binding bound")
  | _ + 1, .id x, v => pure [(x, v)]
  | n + 1, .dflt p e, v => match v with
    | .undef => do let d ← evalJ h n e; bindJ n p d
    | _ => bindJ n p v
  | n + 1, .arr ps, v => do
    let hp ← h.getHeap
    match iteratorOf hp v with
    | none => throwThe JV (err "TypeError")
    | some it => do
      let xs ← liftE it.run
      bindJs n ps xs
  | n + 1, .obj kvs, v =>
    if nullish v then throwThe JV (err "TypeError") else bindJKs n kvs v
/-- BindingInitialization of a list of patterns with a list of values (ECMA-262 8.6.2). -/
def bindJs : Nat → List Tiny.TP → List JV → m (List (String × JV))
  | 0, _, _ => pure []
  | _ + 1, [], _ => pure []
  | n + 1, p :: ps, xs => do
    let a ← bindJ n p (xs.headD .undef)
    let b ← bindJs n ps xs.tail
    pure (a ++ b)
/-- BindingInitialization of the properties of an object pattern (ECMA-262 8.6.2). -/
def bindJKs : Nat → List (String × Tiny.TP) → JV → m (List (String × JV))
  | 0, _, _ => pure []
  | _ + 1, [], _ => pure []
  | n + 1, (k, p) :: kvs, v => do
    let a ← bindJ n p (prop v (toKey k))
    let b ← bindJKs n kvs v
    pure (a ++ b)
end

/-- Evaluate an expression fragment (sec-annex-d-render-tiny). -/
def evaluate (js : Js) : m JV :=
  match Tiny.parseExpr js.text with
  | some e => evalJ h (Tiny.fuelOf js.text) e
  | none => throwThe JV (err s!"SyntaxError: {js.text}")

/-- BindingInitialization of a pattern fragment (sec-annex-d-render-tiny). -/
def bindPattern (js : Js) (v : JV) : m (List (String × JV)) :=
  match Tiny.parsePattern js.text with
  | some p => bindJ h (Tiny.fuelOf js.text) p v
  | none => throwThe JV (err s!"SyntaxError: {js.text}")

/-- BindingInitialization of a parameter list (snippet.params.values). -/
def bindParameters (js : Js) (vs : List JV) : m (List (String × JV)) :=
  match Tiny.parseParams js.text with
  | some ps => bindJs h (Tiny.fuelOf js.text) ps vs
  | none => throwThe JV (err s!"SyntaxError: {js.text}")

/-- Call (ECMA-262 7.3.14): `%Array.from%`, which returns a new array with the elements of
    `arrayFrom`, and the functions of the tests. -/
def callJ (f : JV) (args : List JV) : m JV :=
  match f with
  | .intr "%Array.from%" => do
    let hp ← h.getHeap
    let xs ← liftE (arrayFrom hp (args.headD .undef))
    pure (.arr (← alloc h) xs)
  | f => callGlobal h f args

end eval

/-- The runtime oracle on the values of this module (sec-annex-d-core-javascript). -/
def oracle : JsOracle JV JHeap where
  undefined := .undef
  null := .null
  ofBool := .bool
  ofString := ofS
  ofNat n := .num (.fin (n : Nat))
  ofHost _ := .undef
  toHost? _ := none
  intrinsic := .intr
  typeOf := typeOf
  toBoolean := toBool
  isStrictlyEqual := strictEq
  sameValue := sameValue
  sameValueZero := sameValueZero
  isCallable _ v := match v with | .intr _ | .fn _ _ _ => true | _ => false
  isArray _ v := isArray v
  evaluate h js := evaluate h js
  execute _ _ := throwThe JV (err "unsupported: statements")
  instantiate _ _ := throwThe JV (err "unsupported: declarations")
  bindPattern h p v := bindPattern h p v
  bindParameters h ps vs := bindParameters h ps vs
  call h f _ args := callJ h f args
  get _ v k := liftE (getV v (toKey k))
  set _ _ _ _ := throwThe JV (err "unsupported: assignment")
  toStr _ v := pure (toS v)
  listFromArrayLike _ v := liftE (readArrayLike v)
  ownEntries _ v := match v with
    | .plain _ ps _ => pure (ps.map fun (k, x) => (match k with
      | .idx n => toString n
      | .name s => s, x))
    | _ => pure []

/-- The environment with the heap `hp` and no thenables (sec-annex-d-render-javascript). -/
def envOf (hp : JHeap) : Env JV JHeap := { heap := hp, settled := fun _ => none }

/-! ## Development mode -/

/-- Mark the key expression of a keyed each block, for the evaluation in development mode
    (sec-createeachblock step 3.d.iii): U+0000 in front of its text. No ECMAScript expression
    starts with this character (ECMA-262 12), so no other expression is marked. -/
def markKey (k : Js) : Js := { k with text := String.ofList ('\u0000' :: k.text.toList) }

/-- The key expression that `markKey` marked, `none` for any other expression
    (sec-createeachblock step 3.d.iii). -/
def unmarkKey (e : Js) : Option Js :=
  match e.text.toList with
  | '\u0000' :: cs => some { e with text := String.ofList cs }
  | _ => none

section dev
variable {V H : Type} (O : JsOracle V H) (E : Env V H)

/-- The two evaluations of a key expression in scope `sc`, one after the other, the second from
    the heap that the first leaves (sec-createeachblock steps 3.d.ii and 3.d.iii.1,
    each.key.volatile). -/
def keyTwice (k : Js) (sc : Scope V) : R V (V × V) := runO E (do
  let a ← O.evaluate (host sc) k
  let b ← O.evaluate (host sc) k
  pure (a, b))

/-- The runtime error each_key_volatile (each.key.volatile). -/
def volatileError : V := O.intrinsic "each_key_volatile"

/-- The operations of rendering for a component compiled in development mode: those of `ctxOf`,
    except that a marked key expression is evaluated twice, and each_key_volatile is thrown when
    the two values are not IsStrictlyEqual (sec-createeachblock step 3.d.iii). -/
def devCtx : RCtx V := { ctxOf O E with
  eval := fun sc e => match unmarkKey e with
    | none => (ctxOf O E).eval sc e
    | some k => do
      let p ← keyTwice O E k sc
      if O.isStrictlyEqual p.1 p.2 then pure p.1 else throw (.js (volatileError O)) }

/-- The operations of rendering in development mode (`dev`) or production mode
    (sec-createeachblock step 3.d.iii). -/
def modeCtx (dev : Bool) : RCtx V := if dev then devCtx O E else ctxOf O E

end dev

end SvelteRender.Pkg09ControlFlow05
