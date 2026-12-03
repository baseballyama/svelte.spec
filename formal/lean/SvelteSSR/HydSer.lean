/-
  Annex D.7 (SvelteSSR): the serialization of hydratable values (sec-annex-d-ssr-hydser).

  `FullHydratable.lean` takes the serialization of hydratable values as a parameter (`Ser`) with
  laws (`Ser.Lawful`). This file gives a model of it and proves the laws, so that the theorems of
  `FullHydratable.lean` hold for it with only the texts of Numbers and BigInts left to ECMAScript:

  * `JV`: JavaScript values that a `hydratable` function can return (sec-hydratable-serialize):
    primitives (`undefined`, `null`, Booleans, Numbers, BigInts, Strings), arrays, plain objects,
    `Map`, `Set`, `Date`, `RegExp` and `URL` objects, promises (with whether they settled before
    the content of the render was produced, and how), and the values that are not serializable:
    symbols, functions and instances of other classes. Numbers and BigInts are values of
    parameter types; their texts are oracles (`NumO`, `BigO`, sec-annex-d-core-javascript) whose
    laws are properties of ECMA-262 (Number::toString and StringToNumber, BigInt::toString and
    StringToBigInt).
  * `SV`: serializations (sec-hydratable-serialize step 2): the same values without the ones that
    are not serializable, where a promise is represented by the serialization of its fulfillment
    value, or by nothing when it is rejected or its fulfillment value is not serializable.
  * `ser`, `deser`: Serialize and the reconstruction; `proms`: the promises that a value contains
    (sec-serializehydratables steps 2 to 4).
  * `toJE`, `enc`: the text of the script (sec-serializehydratables step 5), with the forms of
    `HydSerText.lean`: `void 0`, `Number("…")`, `BigInt("…")`, string literals, array literals,
    `Object.fromEntries([…])`, `new Map([…])`, `new Set([…])`, `new Date(Number("…"))`,
    `new RegExp("…","…")`, `new URL("…")`, `Promise.resolve(…)` and `Promise.reject()`; `run` reads
    it back (`ofJE`), standing for the evaluation of the text by ECMAScript.
  * `hser`: the parameter `Ser` of `FullHydratable.lean`; `hser_lawful`: it satisfies `Ser.Lawful`.

  The model has no shared or cyclic references: values are trees (sec-annex-d-ssr-hydser-not-proved).
-/
import SvelteSSR.HydSerText

namespace SvelteSSR.HSer

open SvelteSSR SvelteSSR.Hydratable

set_option linter.unusedSectionVars false

/-! ## Oracles of ECMAScript for Numbers and BigInts -/

/-- The Number values of ECMAScript and their texts, as an oracle (sec-annex-d-core-javascript,
    sec-hydratable-serialize): `toStr` is Number::toString (ECMA-262 §6.1.6.1.20) for radix 10,
    `negZero` is -0𝔽, and `ofStr` is StringToNumber (ECMA-262 §7.1.4.1.1). -/
structure NumO (N : Type) where
  toStr : N → Str
  negZero : N
  ofStr : Str → N

/-- The properties of ECMA-262 that the model uses (sec-hydratable-serialize: "-0, NaN … preserved"):
    for every Number other than -0𝔽, ToNumber(ToString(x)) is x (ECMA-262 §6.1.6.1.20, Note 2),
    and StringToNumber("-0") is -0𝔽. -/
structure NumO.Lawful {N : Type} (O : NumO N) : Prop where
  ofStr_toStr : ∀ n, n ≠ O.negZero → O.ofStr (O.toStr n) = n
  ofStr_negZero : O.ofStr ['-', '0'] = O.negZero

/-- The BigInt values of ECMAScript and their texts, as an oracle (sec-annex-d-core-javascript):
    `toStr` is BigInt::toString (ECMA-262 §6.1.6.2.23) for radix 10 and `ofStr` is StringToBigInt
    (ECMA-262 §7.1.14). -/
structure BigO (B : Type) where
  toStr : B → Str
  ofStr : Str → B

/-- StringToBigInt(BigInt::toString(x)) is x (sec-hydratable-serialize: "BigInts preserved"). -/
structure BigO.Lawful {B : Type} (O : BigO B) : Prop where
  ofStr_toStr : ∀ b, O.ofStr (O.toStr b) = b

/-! ## Values and serializations -/

/-- A JavaScript value returned by the function of `hydratable` (sec-hydratable-serialize):
    `undefined`, `null`, a Boolean, a Number, a BigInt, a String; a symbol, a function or an
    instance of a class other than the supported ones, which are not serializable; an array, a
    plain object with its String keys in order, a `Map` with its entries in order, a `Set`, a
    `Date` with its time value, a `RegExp` with its source and flags, a `URL` with its `href`; a
    promise with whether it settled before the content of the render was produced and its
    fulfillment value, none when it is rejected (sec-serializehydratables). -/
inductive JV (N B : Type) where
  | undef
  | null
  | bool (b : Bool)
  | num (n : N)
  | big (b : B)
  | str (s : Str)
  | sym
  | fn
  | inst
  | arr (xs : List (JV N B))
  | obj (ps : List (Str × JV N B))
  | map (es : List (JV N B × JV N B))
  | set (xs : List (JV N B))
  | date (t : N)
  | regexp (src flags : Str)
  | url (href : Str)
  | promise (early : Bool) (out : Option (JV N B))

/-- A serialization (sec-hydratable-serialize step 2): a serializable value, in which each
    promise is represented by the serialization of its fulfillment value, or by none when the
    promise is rejected or its fulfillment value is not serializable (which makes
    SerializeHydratables fail, sec-serializehydratables step 4). -/
inductive SV (N B : Type) where
  | undef
  | null
  | bool (b : Bool)
  | num (n : N)
  | big (b : B)
  | str (s : Str)
  | arr (xs : List (SV N B))
  | obj (ps : List (Str × SV N B))
  | map (es : List (SV N B × SV N B))
  | set (xs : List (SV N B))
  | date (t : N)
  | regexp (src flags : Str)
  | url (href : Str)
  | promise (v : Option (SV N B))

variable {N B : Type}

mutual
/-- Serialize (sec-hydratable-serialize): none when the value, ignoring the fulfillment values of
    the promises that it contains, is not serializable (step 1); otherwise its serialization, in
    which a promise is represented by the serialization of its fulfillment value (step 2). -/
def ser : JV N B → Option (SV N B)
  | .undef => some .undef
  | .null => some .null
  | .bool b => some (.bool b)
  | .num n => some (.num n)
  | .big b => some (.big b)
  | .str s => some (.str s)
  | .sym => none
  | .fn => none
  | .inst => none
  | .arr xs => (serL xs).map .arr
  | .obj ps => (serP ps).map .obj
  | .map es => (serM es).map .map
  | .set xs => (serL xs).map .set
  | .date t => some (.date t)
  | .regexp s f => some (.regexp s f)
  | .url h => some (.url h)
  | .promise _ out => some (.promise (serO out))

/-- The serialization of the fulfillment value of a promise: none when it is rejected or not
    serializable (sec-hydratable-serialize step 2). -/
def serO : Option (JV N B) → Option (SV N B)
  | none => none
  | some v => ser v

/-- `ser` of each element of an array or a `Set`. -/
def serL : List (JV N B) → Option (List (SV N B))
  | [] => some []
  | x :: xs =>
    match ser x, serL xs with
    | some a, some b => some (a :: b)
    | _, _ => none

/-- `ser` of the values of the properties of a plain object. -/
def serP : List (Str × JV N B) → Option (List (Str × SV N B))
  | [] => some []
  | (k, x) :: xs =>
    match ser x, serP xs with
    | some a, some b => some ((k, a) :: b)
    | _, _ => none

/-- `ser` of the keys and values of the entries of a `Map`. -/
def serM : List (JV N B × JV N B) → Option (List (SV N B × SV N B))
  | [] => some []
  | (k, x) :: xs =>
    match ser k, ser x, serM xs with
    | some a, some b, some c => some ((a, b) :: c)
    | _, _, _ => none
end

mutual
/-- The reconstruction of a value from its serialization (sec-hydratable-client step 1.a: "a
    deserialized copy of the server value, in which each promise is a promise for the deserialized
    fulfillment value"): a promise is settled, fulfilled with the reconstruction of its fulfillment
    value, or rejected when the serialization has none. -/
def deser : SV N B → JV N B
  | .undef => .undef
  | .null => .null
  | .bool b => .bool b
  | .num n => .num n
  | .big b => .big b
  | .str s => .str s
  | .arr xs => .arr (deserL xs)
  | .obj ps => .obj (deserP ps)
  | .map es => .map (deserM es)
  | .set xs => .set (deserL xs)
  | .date t => .date t
  | .regexp s f => .regexp s f
  | .url h => .url h
  | .promise v => .promise true (deserO v)

/-- `deser` of the fulfillment value of a promise. -/
def deserO : Option (SV N B) → Option (JV N B)
  | none => none
  | some v => some (deser v)

/-- `deser` of each element. -/
def deserL : List (SV N B) → List (JV N B)
  | [] => []
  | x :: xs => deser x :: deserL xs

/-- `deser` of the values of the properties. -/
def deserP : List (Str × SV N B) → List (Str × JV N B)
  | [] => []
  | (k, x) :: xs => (k, deser x) :: deserP xs

/-- `deser` of the keys and values of the entries. -/
def deserM : List (SV N B × SV N B) → List (JV N B × JV N B)
  | [] => []
  | (k, x) :: xs => (deser k, deser x) :: deserM xs
end

mutual
/-- The promises that a value contains, at any depth, also inside fulfillment values, with how
    they settle in the render (sec-serializehydratables steps 2 to 4): fulfilled with a value that
    is serializable (ignoring its own promises), rejected, or fulfilled with a value that is not
    serializable. -/
def proms : JV N B → List Hydratable.Promise
  | .arr xs => promsL xs
  | .obj ps => promsP ps
  | .map es => promsM es
  | .set xs => promsL xs
  | .promise early out => ⟨early, settleOf out⟩ :: promsO out
  | _ => []

/-- How a promise settles, from its fulfillment value (sec-serializehydratables step 4). -/
def settleOf : Option (JV N B) → Settle
  | none => .rejected
  | some v => if (ser v).isSome then .fulfilled else .unserializable

/-- The promises of a fulfillment value. -/
def promsO : Option (JV N B) → List Hydratable.Promise
  | none => []
  | some v => proms v

/-- The promises of each element. -/
def promsL : List (JV N B) → List Hydratable.Promise
  | [] => []
  | x :: xs => proms x ++ promsL xs

/-- The promises of the values of the properties. -/
def promsP : List (Str × JV N B) → List Hydratable.Promise
  | [] => []
  | (_, x) :: xs => proms x ++ promsP xs

/-- The promises of the keys and values of the entries. -/
def promsM : List (JV N B × JV N B) → List Hydratable.Promise
  | [] => []
  | (k, x) :: xs => proms k ++ proms x ++ promsM xs
end

/-! ## The text -/

section text
variable [DecidableEq N] (O : NumO N) (BO : BigO B)

/-- The text of a Number in the script (sec-hydratable-serialize: "-0 … preserved"): its
    Number::toString, except `-0` for -0𝔽, whose Number::toString is `0`. -/
def numText (n : N) : Str := if n = O.negZero then ['-', '0'] else O.toStr n

/-- The form of a Number: `Number("…")` (sec-serializehydratables step 5, model choice). -/
def numJE (n : N) : JE := .call "Number".toList [.str (numText O n)]

mutual
/-- The form of a serialization in the text of the script (sec-serializehydratables step 5,
    model choice): an expression whose evaluation is the reconstruction of the value. -/
def toJE : SV N B → JE
  | .undef => .word "void 0".toList
  | .null => .word "null".toList
  | .bool true => .word "true".toList
  | .bool false => .word "false".toList
  | .num n => numJE O n
  | .big b => .call "BigInt".toList [.str (BO.toStr b)]
  | .str s => .str s
  | .arr xs => .arr (toJEL xs)
  | .obj ps => .call "Object.fromEntries".toList [.arr (toJEP ps)]
  | .map es => .call "new Map".toList [.arr (toJEM es)]
  | .set xs => .call "new Set".toList [.arr (toJEL xs)]
  | .date t => .call "new Date".toList [numJE O t]
  | .regexp s f => .call "new RegExp".toList [.str s, .str f]
  | .url h => .call "new URL".toList [.str h]
  | .promise (some v) => .call "Promise.resolve".toList [toJE v]
  | .promise none => .call "Promise.reject".toList []

/-- `toJE` of each element. -/
def toJEL : List (SV N B) → List JE
  | [] => []
  | x :: xs => toJE x :: toJEL xs

/-- The properties of a plain object as `[key, value]` pairs. -/
def toJEP : List (Str × SV N B) → List JE
  | [] => []
  | (k, x) :: xs => .arr [.str k, toJE x] :: toJEP xs

/-- The entries of a `Map` as `[key, value]` pairs. -/
def toJEM : List (SV N B × SV N B) → List JE
  | [] => []
  | (k, x) :: xs => .arr [toJE k, toJE x] :: toJEM xs
end

mutual
/-- The evaluation of a form of the text (sec-serializehydratables step 5,
    sec-hydratable-client step 1.a): the reconstructed serialization, or none for a form that
    `toJE` does not write. It stands for the ECMAScript evaluation of the expression. -/
def ofJE : JE → Option (SV N B)
  | .word w =>
    if w = "void 0".toList then some .undef
    else if w = "null".toList then some .null
    else if w = "true".toList then some (.bool true)
    else if w = "false".toList then some (.bool false)
    else none
  | .str s => some (.str s)
  | .arr xs => (ofJEL xs).map .arr
  | .call f args =>
    if f = "Number".toList then
      match args with
      | [.str t] => some (.num (O.ofStr t))
      | _ => none
    else if f = "BigInt".toList then
      match args with
      | [.str t] => some (.big (BO.ofStr t))
      | _ => none
    else if f = "Object.fromEntries".toList then
      match args with
      | [.arr ps] => (ofJEP ps).map .obj
      | _ => none
    else if f = "new Map".toList then
      match args with
      | [.arr es] => (ofJEM es).map .map
      | _ => none
    else if f = "new Set".toList then
      match args with
      | [.arr xs] => (ofJEL xs).map .set
      | _ => none
    else if f = "new Date".toList then
      match args with
      | [.call g [.str t]] => if g = "Number".toList then some (.date (O.ofStr t)) else none
      | _ => none
    else if f = "new RegExp".toList then
      match args with
      | [.str s, .str fl] => some (.regexp s fl)
      | _ => none
    else if f = "new URL".toList then
      match args with
      | [.str h] => some (.url h)
      | _ => none
    else if f = "Promise.resolve".toList then
      match args with
      | [a] => (ofJE a).map (fun v => .promise (some v))
      | _ => none
    else if f = "Promise.reject".toList then
      match args with
      | [] => some (.promise none)
      | _ => none
    else none

/-- `ofJE` of each element. -/
def ofJEL : List JE → Option (List (SV N B))
  | [] => some []
  | x :: xs =>
    match ofJE x, ofJEL xs with
    | some a, some b => some (a :: b)
    | _, _ => none

/-- The properties of a plain object from `[key, value]` pairs. -/
def ofJEP : List JE → Option (List (Str × SV N B))
  | [] => some []
  | .arr [.str k, x] :: xs =>
    match ofJE x, ofJEP xs with
    | some a, some b => some ((k, a) :: b)
    | _, _ => none
  | _ :: _ => none

/-- The entries of a `Map` from `[key, value]` pairs. -/
def ofJEM : List JE → Option (List (SV N B × SV N B))
  | [] => some []
  | .arr [k, x] :: xs =>
    match ofJE k, ofJE x, ofJEM xs with
    | some a, some b, some c => some ((a, b) :: c)
    | _, _, _ => none
  | _ :: _ => none
end

/-- The form of the entries of a hydratable table (sec-serializehydratables step 5): an array of
    `[key, value]` pairs. -/
def entriesJE (es : List (String × SV N B)) : JE :=
  .arr (es.map fun e => .arr [.str e.1.toList, toJE O BO e.2])

/-- The text of the script for the entries (sec-serializehydratables step 5, model choice). -/
def enc (es : List (String × SV N B)) : Str := prE (entriesJE O BO es)

/-- The entries from the forms of `[key, value]` pairs (sec-hydratable-client step 1.a). -/
def entriesOf : List JE → Option (List (String × SV N B))
  | [] => some []
  | .arr [.str k, x] :: xs =>
    match ofJE O BO x, entriesOf xs with
    | some a, some b => some ((String.ofList k, a) :: b)
    | _, _ => none
  | _ :: _ => none

/-- What executing the script text makes available to `hydratable` on the client
    (sec-serializehydratables step 5, sec-hydratable-client): the entries that the text denotes,
    none for a text that the model does not write. -/
def run (t : Str) : List (String × SV N B) :=
  match readAll t with
  | some (.arr xs) => (entriesOf O BO xs).getD []
  | _ => []

end text

/-- The serialization of hydratable values as the parameter `Ser` of `FullHydratable.lean`
    (sec-hydratable-serialize, sec-serializehydratables, sec-hydratable-client). -/
def hser [DecidableEq N] (O : NumO N) (BO : BigO B) : Ser (JV N B) (SV N B) where
  ser := ser
  deser := deser
  enc := enc O BO
  run := run O BO
  promises := proms

/-! ## The laws -/

mutual
/-- **A reconstructed value serializes as the original** (sec-hydratable-serialize: "equal
    serializations reconstruct equal values"). -/
theorem ser_deser : ∀ (s : SV N B), ser (deser s) = some s
  | .undef => rfl
  | .null => rfl
  | .bool _ => rfl
  | .num _ => rfl
  | .big _ => rfl
  | .str _ => rfl
  | .arr xs => by simp [deser, ser, ser_deserL xs]
  | .obj ps => by simp [deser, ser, ser_deserP ps]
  | .map es => by simp [deser, ser, ser_deserM es]
  | .set xs => by simp [deser, ser, ser_deserL xs]
  | .date _ => rfl
  | .regexp _ _ => rfl
  | .url _ => rfl
  | .promise v => by simp [deser, ser, ser_deserO v]

theorem ser_deserO : ∀ (v : Option (SV N B)), serO (deserO v) = v
  | none => rfl
  | some v => by simp [deserO, serO, ser_deser v]

theorem ser_deserL : ∀ (xs : List (SV N B)), serL (deserL xs) = some xs
  | [] => rfl
  | x :: xs => by simp [deserL, serL, ser_deser x, ser_deserL xs]

theorem ser_deserP : ∀ (ps : List (Str × SV N B)), serP (deserP ps) = some ps
  | [] => rfl
  | (k, x) :: ps => by simp [deserP, serP, ser_deser x, ser_deserP ps]

theorem ser_deserM : ∀ (es : List (SV N B × SV N B)), serM (deserM es) = some es
  | [] => rfl
  | (k, x) :: es => by simp [deserM, serM, ser_deser k, ser_deser x, ser_deserM es]
end

section text
variable [DecidableEq N] (O : NumO N) (BO : BigO B)

theorem ofStr_numText (hO : O.Lawful) (n : N) : O.ofStr (numText O n) = n := by
  unfold numText
  by_cases h : n = O.negZero
  · simp [h, hO.ofStr_negZero]
  · simp [h, hO.ofStr_toStr n h]

mutual
/-- **The text denotes the serialization** (sec-serializehydratables step 5): evaluating the form
    of a serialization gives it back. -/
theorem ofJE_toJE (hO : O.Lawful) (hB : BO.Lawful) : ∀ (s : SV N B), ofJE O BO (toJE O BO s) = some s
  | .undef => by simp [toJE, ofJE]
  | .null => by simp [toJE, ofJE]
  | .bool true => by simp [toJE, ofJE]
  | .bool false => by simp [toJE, ofJE]
  | .num n => by simp [toJE, numJE, ofJE, ofStr_numText O hO n]
  | .big b => by simp [toJE, ofJE, hB.ofStr_toStr b]
  | .str _ => by simp [toJE, ofJE]
  | .arr xs => by simp [toJE, ofJE, ofJE_toJEL hO hB xs]
  | .obj ps => by simp [toJE, ofJE, ofJE_toJEP hO hB ps]
  | .map es => by simp [toJE, ofJE, ofJE_toJEM hO hB es]
  | .set xs => by simp [toJE, ofJE, ofJE_toJEL hO hB xs]
  | .date t => by simp [toJE, numJE, ofJE, ofStr_numText O hO t]
  | .regexp _ _ => by simp [toJE, ofJE]
  | .url _ => by simp [toJE, ofJE]
  | .promise (some v) => by simp [toJE, ofJE, ofJE_toJE hO hB v]
  | .promise none => by simp [toJE, ofJE]

theorem ofJE_toJEL (hO : O.Lawful) (hB : BO.Lawful) :
    ∀ (xs : List (SV N B)), ofJEL O BO (toJEL O BO xs) = some xs
  | [] => rfl
  | x :: xs => by simp [toJEL, ofJEL, ofJE_toJE hO hB x, ofJE_toJEL hO hB xs]

theorem ofJE_toJEP (hO : O.Lawful) (hB : BO.Lawful) :
    ∀ (ps : List (Str × SV N B)), ofJEP O BO (toJEP O BO ps) = some ps
  | [] => rfl
  | (k, x) :: ps => by simp [toJEP, ofJEP, ofJE_toJE hO hB x, ofJE_toJEP hO hB ps]

theorem ofJE_toJEM (hO : O.Lawful) (hB : BO.Lawful) :
    ∀ (es : List (SV N B × SV N B)), ofJEM O BO (toJEM O BO es) = some es
  | [] => rfl
  | (k, x) :: es => by simp [toJEM, ofJEM, ofJE_toJE hO hB k, ofJE_toJE hO hB x, ofJE_toJEM hO hB es]
end

theorem wfw (w : String) (h : w.toList.all isW = true) (hne : w.toList ≠ []) :
    w.toList ≠ [] ∧ ∀ c ∈ w.toList, isW c = true := ⟨hne, by simpa using h⟩

mutual
/-- The forms that `toJE` writes are well formed (sec-annex-d-ssr-hydser). -/
theorem toJE_wf : ∀ (s : SV N B), WF (toJE O BO s)
  | .undef => by simp only [toJE, WF]; exact wfw _ (by decide) (by decide)
  | .null => by simp only [toJE, WF]; exact wfw _ (by decide) (by decide)
  | .bool true => by simp only [toJE, WF]; exact wfw _ (by decide) (by decide)
  | .bool false => by simp only [toJE, WF]; exact wfw _ (by decide) (by decide)
  | .num _ => by simp only [toJE, numJE, WF, WFL]; exact ⟨wfw _ (by decide) (by decide), trivial, trivial⟩
  | .big _ => by simp only [toJE, WF, WFL]; exact ⟨wfw _ (by decide) (by decide), trivial, trivial⟩
  | .str _ => trivial
  | .arr xs => toJEL_wf xs
  | .obj ps => by simp only [toJE, WF, WFL]; exact ⟨wfw _ (by decide) (by decide), toJEP_wf ps, trivial⟩
  | .map es => by simp only [toJE, WF, WFL]; exact ⟨wfw _ (by decide) (by decide), toJEM_wf es, trivial⟩
  | .set xs => by simp only [toJE, WF, WFL]; exact ⟨wfw _ (by decide) (by decide), toJEL_wf xs, trivial⟩
  | .date _ => by
    simp only [toJE, numJE, WF, WFL]
    exact ⟨wfw _ (by decide) (by decide), ⟨wfw _ (by decide) (by decide), trivial, trivial⟩, trivial⟩
  | .regexp _ _ => by simp only [toJE, WF, WFL]; exact ⟨wfw _ (by decide) (by decide), trivial, trivial, trivial⟩
  | .url _ => by simp only [toJE, WF, WFL]; exact ⟨wfw _ (by decide) (by decide), trivial, trivial⟩
  | .promise (some v) => by
    simp only [toJE, WF, WFL]; exact ⟨wfw _ (by decide) (by decide), toJE_wf v, trivial⟩
  | .promise none => by simp only [toJE, WF, WFL]; exact ⟨wfw _ (by decide) (by decide), trivial⟩

theorem toJEL_wf : ∀ (xs : List (SV N B)), WFL (toJEL O BO xs)
  | [] => trivial
  | x :: xs => ⟨toJE_wf x, toJEL_wf xs⟩

theorem toJEP_wf : ∀ (ps : List (Str × SV N B)), WFL (toJEP O BO ps)
  | [] => trivial
  | (_, x) :: ps => ⟨⟨trivial, toJE_wf x, trivial⟩, toJEP_wf ps⟩

theorem toJEM_wf : ∀ (es : List (SV N B × SV N B)), WFL (toJEM O BO es)
  | [] => trivial
  | (k, x) :: es => ⟨⟨toJE_wf k, toJE_wf x, trivial⟩, toJEM_wf es⟩
end

theorem entries_wf : ∀ (es : List (String × SV N B)),
    WFL (es.map fun e => JE.arr [.str e.1.toList, toJE O BO e.2])
  | [] => trivial
  | _ :: es => ⟨⟨trivial, toJE_wf O BO _, trivial⟩, entries_wf es⟩

theorem entriesOf_map (hO : O.Lawful) (hB : BO.Lawful) : ∀ (es : List (String × SV N B)),
    entriesOf O BO (es.map fun e => JE.arr [.str e.1.toList, toJE O BO e.2]) = some es
  | [] => rfl
  | (k, s) :: es => by simp [entriesOf, ofJE_toJE O BO hO hB s, entriesOf_map hO hB es]

/-- **Executing the text makes the entries available** (sec-serializehydratables step 5): the
    text that the model writes for some entries, with `<` escaped, denotes exactly those
    entries. -/
theorem run_enc (hO : O.Lawful) (hB : BO.Lawful) (es : List (String × SV N B)) :
    run O BO (escLt (enc O BO es)) = es := by
  have hwf : WF (entriesJE O BO es) := entries_wf O BO es
  have hsafe := prE_safe _ hwf
  rw [enc, escLt_id _ (fun d hd => (hsafe d hd).1), run, readAll_prE _ hwf]
  simp [entriesJE, entriesOf_map O BO hO hB es]

/-- **The model's serialization satisfies the laws of `FullHydratable.lean`**
    (sec-hydratable-serialize, sec-serializehydratables step 5, api.hydratable.server.escape): a
    reconstructed value serializes as the original, executing the escaped text makes exactly the
    entries available, the text has no U+0000 and no U+000D, and it is not empty. Only the texts
    of Numbers and BigInts are oracles of ECMAScript, with their laws. -/
theorem hser_lawful (hO : O.Lawful) (hB : BO.Lawful) : (hser O BO).Lawful where
  ser_deser := ser_deser
  run_enc := run_enc O BO hO hB
  enc_ok es c hc := by
    have hwf : WF (entriesJE O BO es) := entries_wf O BO es
    have := prE_safe _ hwf c hc
    exact ⟨this.2.1, this.2.2⟩
  enc_ne es := by simp [hser, enc, entriesJE, prE]

end text

end SvelteSSR.HSer
