/-
  Annex D.7 (SvelteSSR), package 18-ssr-hydration-01: the host with which `svelte-model` runs the
  model (`tinyHost`), and the proof that it satisfies what the theorems assume of a host.

  Values and expressions are those of the tiny language (`SvelteRender/Tiny.lean`); `await e` is an
  `await` expression whose operand `e` is one of them. Hydratable values are written with the
  encoding of `HydSer.lean`; SHA-256 is `sha256`.
-/
import SvelteSSR.Pkg18SsrHydration01Perform
import SvelteSSR.HydSer
import SvelteSSR.Exe

namespace SvelteSSR.Pkg18SsrHydration01

open SvelteCore SvelteRender SvelteRender.Tiny SvelteSSR SvelteSSR.HSer

/-! ## The encoding of the values -/

/-- A Number of the tiny language or -0: its sign and its magnitude. -/
abbrev Num := Bool × Nat

/-- The texts of the Numbers of the tiny language (`HSer.NumO`). -/
def numO : NumO Num where
  toStr n := if n.1 then '-' :: Nat.toDigits 10 n.2 else Nat.toDigits 10 n.2
  negZero := (true, 0)
  ofStr s := match s with
    | '-' :: ds => (true, Nat.ofDigitChars 10 ds 0)
    | ds => (false, Nat.ofDigitChars 10 ds 0)

/-- The tiny language has no BigInts: one value stands for them. -/
def bigO : BigO Unit where
  toStr _ := ['0']
  ofStr _ := ()

theorem numO_lawful : numO.Lawful where
  ofStr_toStr n _ := by
    obtain ⟨b, m⟩ := n
    cases b with
    | true => simp [numO, Nat.ofDigitChars_ten_toDigits]
    | false =>
      simp only [numO, Bool.false_eq_true, ite_false]
      split
      · rename_i ds h
        have hd : Char.isDigit '-' = true :=
          Nat.isDigit_of_mem_toDigits (b := 10) (n := m) (by omega) (by omega) (by rw [h]; exact List.mem_cons_self)
        exact absurd hd (by decide)
      · simp [Nat.ofDigitChars_ten_toDigits]
  ofStr_negZero := by rfl

theorem bigO_lawful : bigO.Lawful where
  ofStr_toStr _ := rfl

mutual
/-- A tiny value as a serialization (`HSer.SV`). A host object and an intrinsic, which no expression
    of the tiny language gives, are written as a `Date` and a `RegExp`. -/
def toSV : TV → SV Num Unit
  | .undef => .undef
  | .null => .null
  | .bool b => .bool b
  | .num n => .num (decide (n < 0), n.natAbs)
  | .str s => .str s.toList
  | .arr xs => .arr (toSVL xs)
  | .obj ps => .obj (toSVP ps)
  | .host n => .date (false, n)
  | .intr s => .regexp s.toList []
/-- `toSV` of each element. -/
def toSVL : List TV → List (SV Num Unit)
  | [] => []
  | x :: xs => toSV x :: toSVL xs
/-- `toSV` of the values of the properties. -/
def toSVP : List (String × TV) → List (Str × SV Num Unit)
  | [] => []
  | (k, x) :: ps => (k.toList, toSV x) :: toSVP ps
end

mutual
/-- The tiny value of a serialization that `toSV` gives. -/
def ofSV : SV Num Unit → TV
  | .undef => .undef
  | .null => .null
  | .bool b => .bool b
  | .num (neg, m) => .num (if neg then -(m : Int) else m)
  | .str s => .str (String.ofList s)
  | .arr xs => .arr (ofSVL xs)
  | .obj ps => .obj (ofSVP ps)
  | .date (_, n) => .host n
  | .regexp s _ => .intr (String.ofList s)
  | _ => .undef
/-- `ofSV` of each element. -/
def ofSVL : List (SV Num Unit) → List TV
  | [] => []
  | x :: xs => ofSV x :: ofSVL xs
/-- `ofSV` of the values of the properties. -/
def ofSVP : List (Str × SV Num Unit) → List (String × TV)
  | [] => []
  | (k, x) :: ps => (String.ofList k, ofSV x) :: ofSVP ps
end

mutual
theorem ofSV_toSV : ∀ v : TV, ofSV (toSV v) = v
  | .undef => rfl
  | .null => rfl
  | .bool _ => rfl
  | .num n => by
    simp only [toSV, ofSV, TV.num.injEq]
    by_cases h : n < 0
    · simp [h]; omega
    · simp [h]; omega
  | .str s => by simp [toSV, ofSV]
  | .arr xs => by simp [toSV, ofSV, ofSVL_toSVL xs]
  | .obj ps => by simp [toSV, ofSV, ofSVP_toSVP ps]
  | .host _ => rfl
  | .intr s => by simp [toSV, ofSV]
theorem ofSVL_toSVL : ∀ xs : List TV, ofSVL (toSVL xs) = xs
  | [] => rfl
  | x :: xs => by simp [toSVL, ofSVL, ofSV_toSV x, ofSVL_toSVL xs]
theorem ofSVP_toSVP : ∀ ps : List (String × TV), ofSVP (toSVP ps) = ps
  | [] => rfl
  | (k, x) :: ps => by simp [toSVP, ofSVP, ofSV_toSV x, ofSVP_toSVP ps]
end

/-- The serialization of hydratable values for the tiny language (sec-hydratable-serialize): every
    value is serializable, and none contains a promise; the text is that of `HSer.enc`. -/
def tinySer : Hydratable.Ser TV TV where
  ser v := some v
  deser v := v
  enc es := HSer.enc numO bigO (es.map fun e => (e.1, toSV e.2))
  run t := (HSer.run numO bigO t).map fun e => (e.1, ofSV e.2)
  promises _ := []

theorem tinySer_lawful : tinySer.Lawful where
  ser_deser _ := rfl
  run_enc es := by
    have h := (hser_lawful numO bigO numO_lawful bigO_lawful).run_enc (es.map fun e => (e.1, toSV e.2))
    simp only [hser] at h
    simp only [tinySer, h, List.map_map]
    have : ((fun e : String × SV Num Unit => (e.1, ofSV e.2)) ∘ fun e : String × TV => (e.1, toSV e.2)) = id := by
      funext e; simp [ofSV_toSV]
    rw [this, List.map_id]
  enc_ok es := (hser_lawful numO bigO numO_lawful bigO_lawful).enc_ok _
  enc_ne es := (hser_lawful numO bigO numO_lawful bigO_lawful).enc_ne _

/-- Two tiny values are equal when their texts are. -/
instance : DecidableEq TV := fun a b =>
  decidable_of_iff (tinySer.enc [("", a)] = tinySer.enc [("", b)]) ⟨fun h => by
    have h1 := tinySer_lawful.run_enc [("", a)]
    rw [h, tinySer_lawful.run_enc] at h1
    simpa using h1.symm, fun h => by rw [h]⟩

/-! ## The host -/

/-- The operand of an `await` expression of the generated tests. -/
def operand (e : Js) : Js := { e with text := String.ofList (e.text.toList.drop 6) }

/-- `await e` for an expression `e` of the tiny language settles with the value of `e`, or is
    rejected with the exception that `e` throws (sec-async-expressions). -/
def tinyAsync : Async.AsyncOracle TV where
  isAsync e := "await ".toList.isPrefixOf e.text.toList
  settled sc e := match Cmd.tinyS.eval sc (operand e) with
    | .ok v => some (.ok v)
    | .error (.js r) => some (.error r)
    | .error (.model _) => none
  awaitInvalid := .str "await_invalid"

/-- The identifiers of the tokens of an expression of the tiny language, without the names of members
    and of the properties of object literals; `prev` is the token before. -/
def identsOf : Option Tok → List Tok → List String
  | _, [] => []
  | prev, t :: ts =>
    let rest := identsOf (some t) ts
    match t with
    | .ident n =>
      if prev == some (.punct ".") || prev == some (.punct "?.") then rest
      else if (prev == some (.punct "{") || prev == some (.punct ",")) && ts.head? == some (.punct ":")
      then rest
      else n :: rest
    | _ => rest

/-- The identifiers that an expression reads (sec-async-script-steps). -/
def tinyRefs (e : Js) : List String :=
  identsOf none ((tokenize (e.text.length + 1) e.text.toList).getD [])

#guard tinyRefs { (default : Js) with text := "{ a: b, c } ? [d.e, 'f'] : g?.h" } = ["b", "c", "d", "g"]
#guard tinyRefs { (default : Js) with text := "await (c ?? 'n')" } = ["await", "c"]

/-- The host of `svelte-model render-api`. Outside async mode, its `then` throws the exception of a
    failed render, as svelte 5.59.2 does. -/
def tinyHost (asyncMode : Bool) : Host TV TV where
  S := Cmd.tinyS
  A := tinyAsync
  M := Cmd.modelMarkers
  Z := tinySer
  mkObj := .obj
  digest := sha256
  asyncMode := asyncMode
  fuel := 64
  refs := tinyRefs
  thenThrows := true

theorem tinyS_string (t : String) : Cmd.tinyS.string? (.str t) = some t := by
  have ss : (JsType.string == JsType.string) = true := by decide
  simp only [Cmd.tinyS, Tiny.ctx, ctxOf, oracle, Tiny.typeOf, ss, ite_true, runO, Tiny.toStr]
  rfl

/-- The host of the executable satisfies the laws of Strings that the theorems assume. -/
theorem tinyHost_laws (m : Bool) : StrLaws (tinyHost m).S where
  truthy_string v s h := by
    cases v with
    | str t =>
      have ht := tinyS_string t
      have h : Cmd.tinyS.string? (.str t) = some s := h
      rw [ht] at h
      cases h
      show (s != "") = decide (s ≠ "")
      by_cases hs : s = "" <;> simp [hs]
    | _ => exact nomatch (show (none : Option String) = some s from h)
  text_string := Cmd.tinyS_lawful.text_string

end SvelteSSR.Pkg18SsrHydration01
