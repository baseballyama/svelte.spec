/-
  Annex D.1, package 00-front-30: the primitive values of ECMAScript.

  A Number is its 64 bits (IEEE 754), with one NaN, so equality of the representation is SameValue (`Object.is`): it tells `0` from `-0`,
  and `NaN` is the same as `NaN`. `===` is `Prim.strictEq`. The arithmetic is that of the `Float` of Lean, and no theorem says more
  about it than that it is a function.

  Simplifications: a String is a list of Unicode scalar values, so there are no lone surrogates and `length` counts scalar values. `%` is exact when the
  quotient is below 2^53.

  Clause references: sec-reactivity-equality, sec-strictequals.
-/
import SvelteReactivity.StateExtSnapshot

namespace SvelteReactivity.Pkg00Front30

open SvelteReactivity.StateExt

/-- A Number. -/
structure Num where
  bits : UInt64
deriving DecidableEq, Repr, Inhabited

/-- The bits of NaN in this model. -/
def nanBits : UInt64 := 0x7FF8000000000000

/-- A Number of a `Float`. -/
def Num.of (x : Float) : Num := ⟨if x.isNaN then nanBits else x.toBits⟩

/-- The `Float`. -/
def Num.fl (n : Num) : Float := Float.ofBits n.bits

def Num.isNaN (n : Num) : Bool := n.bits == nanBits

/-- `0` or `-0`. -/
def Num.isZero (n : Num) : Bool := n.bits == 0 || n.bits == 0x8000000000000000

def Num.neg (n : Num) : Bool := !n.isNaN && n.bits ≥ 0x8000000000000000

/-- The absolute value as `m * 2 ^ e`, for a finite Number. -/
def Num.parts (n : Num) : Nat × Int :=
  let b : Nat := n.bits.toNat % 2 ^ 63
  let e : Nat := b / 2 ^ 52
  let m : Nat := b % 2 ^ 52
  if e = 0 then (m, -1074) else (m + 2 ^ 52, (e : Int) - 1075)

def Num.isInf (n : Num) : Bool := !n.isNaN && n.bits.toNat % 2 ^ 63 == 0x7FF0000000000000

/-- The integer part of the absolute value, for a finite Number. -/
def Num.trunc (n : Num) : Nat :=
  let (m, e) := n.parts
  if e ≥ 0 then m * 2 ^ e.toNat else m / 2 ^ (-e).toNat

/-- `p` digits of `m * 2 ^ e` (rounded, and to the even digit if both are as close, as ECMA-262 recommends) and the position of the point, when `10 ^ (k - 1) ≤ m * 2 ^ e < 10 ^ k`. -/
def digits (m : Nat) (e k : Int) (p : Nat) : Nat :=
  let num := m * 2 ^ e.toNat * 10 ^ ((p : Int) - k).toNat
  let den := 2 ^ (-e).toNat * 10 ^ (k - (p : Int)).toNat
  let d := num / den
  let r := 2 * (num % den)
  if r < den ∨ (r = den ∧ d % 2 = 0) then d else d + 1

/-- The least `k` from `k0` with `m * 2 ^ e < 10 ^ k`. -/
def pointFrom (m : Nat) (e : Int) : Nat → Int → Int
  | 0, k => k
  | n + 1, k => if m * 2 ^ e.toNat * 10 ^ (-k).toNat < 2 ^ (-e).toNat * 10 ^ k.toNat then k else pointFrom m e n (k + 1)

/-- Number::toString (ECMA-262 6.1.6.1.20): the fewest digits that give the Number back. -/
def Num.str (n : Num) : String :=
  if n.isNaN then "NaN" else if n.isZero then "0" else
    let sign := if n.neg then "-" else ""
    if n.isInf then sign ++ "Infinity" else
      let (m, e) := n.parts
      let k := pointFrom m e 640 (-324)
      let abs := Float.ofBits (UInt64.ofNat (n.bits.toNat % 2 ^ 63))
      let back := fun p => let d := digits m e k p; let x := k - (p : Int); Float.ofScientific d (x < 0) x.natAbs == abs
      let p := ((List.range 18).find? fun p => p > 0 && back p).getD 17
      let d := digits m e k p
      -- rounding can give one more digit
      let (d, k) := if d ≥ 10 ^ p then (d / 10, k + 1) else (d, k)
      let ds := toString d
      let len : Int := ds.length
      let zeros := fun (x : Int) => String.ofList (List.replicate x.toNat '0')
      let cs := ds.toList
      let body :=
        if len ≤ k ∧ k ≤ 21 then ds ++ zeros (k - len)
        else if 0 < k ∧ k ≤ 21 then String.ofList (cs.take k.toNat) ++ "." ++ String.ofList (cs.drop k.toNat)
        else if -6 < k ∧ k ≤ 0 then "0." ++ zeros (-k) ++ ds
        else
          let x := k - 1
          let ex := (if x < 0 then "e-" else "e+") ++ toString x.natAbs
          if len = 1 then ds ++ ex else String.ofList (cs.take 1) ++ "." ++ String.ofList (cs.drop 1) ++ ex
      sign ++ body

/-- The primitive values other than `undefined`: `null`, Booleans, Numbers, BigInts, Strings, and Symbols by identity. -/
inductive Prim where
  | null
  | bool (b : Bool)
  | num (n : Num)
  | big (n : Int)
  | str (s : String)
  | sym (n : Nat)
deriving DecidableEq, Repr, Inhabited

def Prim.nat (n : Nat) : Prim := .num (.of n.toFloat)

/-- IsStrictlyEqual of primitives (ECMA-262 7.2.15): NaN is not equal to itself, and `0` is equal to `-0`. -/
def Prim.strictEq : Prim → Prim → Bool
  | .num a, .num b => !a.isNaN && (decide (a = b) || (a.isZero && b.isZero))
  | a, b => decide (a = b)

/-- SameValueZero (ECMA-262 7.2.12), the equality of the keys of a `Map`. -/
def Prim.sameZero (a b : Prim) : Bool := decide (a = b) || a.strictEq b

/-- ToBoolean (ECMA-262 7.1.2). -/
def Prim.truthy : Prim → Bool
  | .null => false
  | .bool b => b
  | .num n => !(n.isNaN || n.isZero)
  | .big n => n != 0
  | .str s => s != ""
  | .sym _ => true

/-- ToString (ECMA-262 7.1.17); `none` for a Symbol, which throws. -/
def Prim.toStr : Prim → Option String
  | .null => some "null"
  | .bool b => some (if b then "true" else "false")
  | .num n => some n.str
  | .big n => some (toString n)
  | .str s => some s
  | .sym _ => none

/-- WhiteSpace and LineTerminator (ECMA-262 12.2, 12.3), which StringToNumber skips at both ends. -/
def isWs (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || n = 32 || n = 0xA0 || n = 0x1680 || (0x2000 ≤ n && n ≤ 0x200A) || n = 0x2028 || n = 0x2029 || n = 0x202F || n = 0x205F || n = 0x3000 || n = 0xFEFF

/-- The value of digits in a base, `none` if one is not of the base or there is none. -/
def natIn (base : Nat) (cs : List Char) : Option Nat :=
  if cs.isEmpty then none else cs.foldl (fun acc c => acc.bind fun n =>
    let d := if c.isDigit then c.toNat - 48 else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 87 else if 'A' ≤ c ∧ c ≤ 'F' then c.toNat - 55 else 99
    if d < base then some (base * n + d) else none) (some 0)

/-- StrUnsignedDecimalLiteral: digits, a fraction, and an exponent, or `Infinity`. -/
def decNum (cs : List Char) : Option Float :=
  if cs = "Infinity".toList then some (1.0 / 0.0) else
    let i := cs.takeWhile (·.isDigit)
    let r := cs.dropWhile (·.isDigit)
    let (f, r) := match r with | '.' :: r => (r.takeWhile (·.isDigit), r.dropWhile (·.isDigit)) | r => ([], r)
    let ex : Option Int := match r with
      | [] => some 0
      | e :: r => if e ≠ 'e' ∧ e ≠ 'E' then none else match r with
        | '-' :: r => (natIn 10 r).map fun n => -(n : Int)
        | '+' :: r => (natIn 10 r).map fun n => (n : Int)
        | r => (natIn 10 r).map fun n => (n : Int)
    match natIn 10 (i ++ f), ex with
    -- beyond these exponents the value is 0 or Infinity, whatever the digits are
    | some m, some x =>
      let x := x - (f.length : Int)
      if m = 0 then some 0 else if x > 400 then some (1.0 / 0.0) else if x + (i ++ f).length < -400 then some 0 else some (Float.ofScientific m (x < 0) x.natAbs)
    | _, _ => none

/-- StringToNumber (ECMA-262 7.1.4.1.1): every StringNumericLiteral. -/
def strNum (s : String) : Num :=
  let t := ((s.toList.dropWhile isWs).reverse.dropWhile isWs).reverse
  let whole := fun (b : Nat) (r : List Char) => match natIn b r with | some n => .of (Float.ofNat n) | none => ⟨nanBits⟩
  match t with
  | [] => .of 0
  | '0' :: 'x' :: r | '0' :: 'X' :: r => whole 16 r
  | '0' :: 'o' :: r | '0' :: 'O' :: r => whole 8 r
  | '0' :: 'b' :: r | '0' :: 'B' :: r => whole 2 r
  | t =>
    let (neg, u) := match t with | '-' :: r => (true, r) | '+' :: r => (false, r) | r => (false, r)
    match decNum u with
    | some x => .of (if neg then -x else x)
    | none => ⟨nanBits⟩

/-- ToNumber (ECMA-262 7.1.4); `none` for a Symbol and a BigInt, which throw. -/
def Prim.toNum : Prim → Option Num
  | .null => some (.of 0)
  | .bool b => some (.of (if b then 1 else 0))
  | .num n => some n
  | .str s => some (strNum s)
  | .big _ | .sym _ => none

/-- ToUint32 of ToNumber (ECMA-262 7.1.7). -/
def Prim.toU32 (p : Prim) : Nat :=
  match p.toNum with
  | none => 0
  | some n => if n.isNaN || n.isInf then 0 else
    let t := n.trunc % 4294967296
    if n.neg && t != 0 then 4294967296 - t else t

/-- The Number of a BigInt or a Number, for comparisons. -/
def bigCmp (a : Int) (b : Num) : Bool × Bool :=
  -- (a < b, a = b); the integer part decides, then the fraction
  if b.isNaN then (false, false) else if b.isInf then (!b.neg, false) else
    let t : Int := if b.neg then -(b.trunc : Int) else b.trunc
    let whole := (Num.of (Float.ofInt t)).fl == b.fl
    if whole then (a < t, a == t) else if b.neg then (a < t, false) else (a ≤ t, false)

/-- The remainder of a division (ECMA-262 6.1.6.1.6). -/
def fmod (a b : Num) : Num :=
  if a.isNaN || b.isNaN || a.isInf || b.isZero then ⟨nanBits⟩ else if b.isInf || a.isZero then a else
    let (m, e) := a.parts
    let (n, f) := b.parts
    let g := min e f
    let r := (m * 2 ^ (e - g).toNat) % (n * 2 ^ (f - g).toNat)
    let x := (Float.ofNat r) * Float.pow 2 (Float.ofInt g)
    .of (if a.neg then -x else x)

/-- ToInt32 of a Number that is already converted to 32 bits. -/
def i32 (n : Nat) : Int := if n < 2147483648 then n else (n : Int) - 4294967296

/-- The bitwise operators on Numbers (ECMA-262 6.1.6.1.9 to 6.1.6.1.19), on 32 bits. -/
def bitN (op : String) (m n : Num) : Option Num :=
  let a := (Prim.num m).toU32
  let b := (Prim.num n).toU32
  let k := b % 32
  let int := fun (x : Int) => some (Num.of (Float.ofInt x))
  match op with
  | "&" => int (i32 (a &&& b))
  | "|" => int (i32 (a ||| b))
  | "^" => int (i32 (a ^^^ b))
  | "<<" => int (i32 (a * 2 ^ k % 4294967296))
  | ">>" => int ((i32 a) / (2 ^ k : Nat))
  | ">>>" => int ((a / 2 ^ k : Nat) : Int)
  | _ => none

/-- Number::exponentiate (ECMA-262 6.1.6.1.3): not that of C for an infinite exponent of 1 and -1. -/
def powN (m n : Num) : Num :=
  if n.isNaN then ⟨nanBits⟩ else if n.isZero then .of 1 else if n.isInf && (m.fl == 1 || m.fl == -1) then ⟨nanBits⟩ else .of (Float.pow m.fl n.fl)

/-- The number of binary digits. -/
def bitsOf (n : Nat) : Nat := if n = 0 then 0 else n.log2 + 1

/-- The bitwise operators, the shifts and `**` on BigInts (ECMA-262 6.1.6.2), with as many bits as both operands need. A String for a RangeError. -/
def bitB (op : String) (m n : Int) : Option (Except String Int) :=
  let w := max (bitsOf m.natAbs) (bitsOf n.natAbs) + 1
  let two := (2 ^ w : Nat)
  let lift := fun (f : Nat → Nat → Nat) =>
    let r := f (m % (two : Int)).toNat (n % (two : Int)).toNat
    some (.ok (if r < 2 ^ (w - 1) then (r : Int) else (r : Int) - two))
  let shl := fun (k : Int) => if k ≥ 0 then m * (2 ^ k.toNat : Nat) else m / (2 ^ (-k).toNat : Nat)
  match op with
  | "&" => lift (· &&& ·)
  | "|" => lift (· ||| ·)
  | "^" => lift (· ^^^ ·)
  | "<<" => some (.ok (shl n))
  | ">>" => some (.ok (shl (-n)))
  | "**" => some (if n < 0 then .error "Exponent must be non-negative" else .ok (m ^ n.toNat))
  | _ => none

/-- The binary operators on primitives (ECMA-262 13.15.3) except `===`: a String for a TypeError. -/
def binP (op : String) (a b : Prim) : Except String Prim :=
  let cmp := fun (lt eq : Bool) (nan : Bool) => match op with
    | "<" => some (!nan && lt)
    | "<=" => some (!nan && (lt || eq))
    | ">" => some (!nan && !lt && !eq)
    | ">=" => some (!nan && !lt)
    | _ => none
  let str : Prim → Except String String := fun p => match p.toStr with | some s => .ok s | none => .error "Cannot convert a Symbol value to a string"
  match op, a, b with
  | "+", .str s, b => do pure (.str (s ++ (← str b)))
  | "+", a, .str s => do pure (.str ((← str a) ++ s))
  | _, .str s, .str t => match cmp (s < t) (s == t) false with
    | some r => pure (.bool r)
    | none => arith (strNum s) (strNum t)
  | _, .big m, .big n => match op with
    | "+" => pure (.big (m + n))
    | "-" => pure (.big (m - n))
    | "*" => pure (.big (m * n))
    | "/" => if n = 0 then .error "Division by zero" else pure (.big (m.tdiv n))
    | "%" => if n = 0 then .error "Division by zero" else pure (.big (m.tmod n))
    | _ => match bitB op m n with
      | some r => r.map .big
      | none => match cmp (m < n) (m == n) false with
        | some r => pure (.bool r)
        | none => .error "operator"
  | _, a, b => match op, a, b with
    | _, .big m, b => match b.toNum with
      | some n => let r := bigCmp m n; match cmp r.1 r.2 n.isNaN with
        | some r => pure (.bool r)
        | none => .error "Cannot mix BigInt and other types, use explicit conversions"
      | none => .error "Cannot convert a Symbol value to a number"
    | _, a, .big n => match a.toNum with
      | some m => let r := bigCmp n m; match cmp (!r.1 && !r.2) r.2 m.isNaN with
        | some r => pure (.bool r)
        | none => .error "Cannot mix BigInt and other types, use explicit conversions"
      | none => .error "Cannot convert a Symbol value to a number"
    | _, a, b => match a.toNum, b.toNum with
      | some m, some n => match cmp (m.fl < n.fl) (m.fl == n.fl) (m.isNaN || n.isNaN) with
        | some r => pure (.bool r)
        | none => arith m n
      | _, _ => .error "Cannot convert a Symbol value to a number"
where
  /-- The arithmetic operators on Numbers. -/
  arith (m n : Num) : Except String Prim := match op with
    | "+" => pure (.num (.of (m.fl + n.fl)))
    | "-" => pure (.num (.of (m.fl - n.fl)))
    | "*" => pure (.num (.of (m.fl * n.fl)))
    | "/" => pure (.num (.of (m.fl / n.fl)))
    | "%" => pure (.num (fmod m n))
    | "**" => pure (.num (powN m n))
    | _ => match bitN op m n with
      | some r => pure (.num r)
      | none => .error "operator"

/-- IsLooselyEqual of primitives other than `null` (ECMA-262 7.2.14). -/
def Prim.looseEq : Prim → Prim → Bool
  | .null, .null => true
  | .null, _ | _, .null => false
  | .sym a, .sym b => a == b
  | .sym _, _ | _, .sym _ => false
  | .str a, .str b => a == b
  | .big a, .big b => a == b
  | .big a, b => match b.toNum with | some n => (bigCmp a n).2 | none => false
  | a, .big b => match a.toNum with | some n => (bigCmp b n).2 | none => false
  | a, b => match a.toNum, b.toNum with | some m, some n => m.fl == n.fl | _, _ => false

/-- The primitives as the oracle of the model of state proxies (`StateExtCore.lean`). -/
def O : POracle Prim where
  strictEq := Prim.strictEq
  sameValue := fun a b => decide (a = b)
  ofNat := Prim.nat
  toU32 := Prim.toU32
  numIs := fun p n => match p.toNum with
    | some x => x.fl == n.toFloat
    | none => false
  isSymbol := fun p => match p with | .sym _ => true | _ => false

/-- **SameValue is equality of the representation**, and `===` differs from it for `NaN`, `0` and `-0` only. -/
theorem strictEq_iff (a b : Prim) : a.strictEq b = true ↔
    (a = b ∧ ∀ n, a = .num n → n.isNaN = false) ∨ ∃ m n, a = .num m ∧ b = .num n ∧ m.isZero = true ∧ n.isZero = true := by
  cases a with
  | num m =>
    cases b with
    | num n =>
      have hz : m.isZero = true → m.isNaN = false := by
        intro h
        simp only [Num.isZero, Bool.or_eq_true, beq_iff_eq] at h
        rcases h with h | h <;> simp [Num.isNaN, h, nanBits]
      simp only [Prim.strictEq, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, decide_eq_true_eq, Prim.num.injEq]
      constructor
      · rintro ⟨h, rfl | ⟨h1, h2⟩⟩
        · exact .inl ⟨rfl, fun _ e => e ▸ h⟩
        · exact .inr ⟨m, n, rfl, rfl, h1, h2⟩
      · rintro (⟨rfl, h⟩ | ⟨_, _, rfl, rfl, h1, h2⟩)
        · exact ⟨h _ rfl, .inl rfl⟩
        · exact ⟨hz h1, .inr ⟨h1, h2⟩⟩
    | _ => simp [Prim.strictEq]
  | _ => cases b <;> simp [Prim.strictEq]

theorem near_truthy {a b : Prim} (h : a.strictEq b = true) : a.truthy = b.truthy := by
  rcases (strictEq_iff a b).mp h with ⟨rfl, _⟩ | ⟨m, n, rfl, rfl, h1, h2⟩
  · rfl
  · simp [Prim.truthy, h1, h2]

theorem near_toStr {a b : Prim} (h : a.strictEq b = true) : a.toStr = b.toStr := by
  rcases (strictEq_iff a b).mp h with ⟨rfl, _⟩ | ⟨m, n, rfl, rfl, h1, h2⟩
  · rfl
  · have : ∀ n : Num, n.isZero = true → n.str = "0" := by
      intro n h
      have hn : n.isNaN = false := by
        simp only [Num.isZero, Bool.or_eq_true, beq_iff_eq] at h
        rcases h with h | h <;> simp [Num.isNaN, h, nanBits]
      simp [Num.str, hn, h]
    simp [Prim.toStr, this m h1, this n h2]

end SvelteReactivity.Pkg00Front30
