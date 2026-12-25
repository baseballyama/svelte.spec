/-
  Annex D.6 (SvelteRender), work package 14-element-directives-04: the oracle of the subcommand
  `style-directives`, and the laws that the theorems of `Pkg14ElementDirectives04Reqs.lean` ask of
  it: `StyleLaws` (`tinyLaws`), `StringLaw` (`tinyString`), `TextLaw` (`tinyText`) and `IdentLaw`
  (`tinyIdent`).
-/
import SvelteRender.Pkg14ElementDirectives04Reqs
import SvelteRender.Pkg14ElementDirectives01
import SvelteRender.Tiny

namespace SvelteRender.Pkg14ElementDirectives04

open SvelteCore SvelteRender.Tiny

/-- Whether a String is a list of component values, which may be empty (CSS Variables §2), without a
    semicolon or `!` outside a block and with closed blocks (CSS Syntax §5.3.9, `<declaration-value>`), for the tokens of `CssTok.tok`. -/
def plainValue (s : String) : Bool :=
  let ts := Integ.CssTok.tok s
  Integ.runSt [] ts == some [] &&
    ts.all (fun t => match t with
      | .delim c => c != '!' && c != '"' && c != '\\'
      | _ => true)

/-- The numbers of the subset: integers and decimals without superfluous zeros. -/
def number (s : String) : Bool :=
  match s.toList with
  | ['0'] => true
  | '0' :: '.' :: c :: cs => (c :: cs).all Char.isDigit && (c :: cs).getLast? != some '0'
  | c :: cs => c != '0' && (c :: cs).all Char.isDigit
  | [] => false

/-- A length of the subset: a number with a unit. -/
def length (s : String) : Bool :=
  s == "auto" || ["px", "em", "%"].any (fun u => s.endsWith u && number (s.dropEnd u.length).toString)

/-- The CSS of the subcommand, a subset of the standards (sec-annex-d-render-tiny): some properties
    with some of their values, and custom properties. The values are those that CSSOM serializes as
    they are written (`0` for a width becomes `0px`, and is not in the subset). -/
def tinyCss : Css where
  tok := Integ.CssTok.tok
  known n := n.startsWith "--" ||
    ["color", "background-color", "width", "height", "top", "left", "opacity", "z-index", "display"].contains n
  fits n v :=
    if n.startsWith "--" then plainValue v
    else if n == "color" || n == "background-color" then
      ["red", "green", "blue", "black", "white", "gray", "orange"].contains v
    else if n == "opacity" then number v
    else if n == "z-index" then number v && !v.contains '.'
    else if n == "display" then ["none", "block", "inline"].contains v
    else length v

/-- The values of the tiny language for ApplySpreadAttributes (sec-applyspreadattributes): the own
    enumerable properties of a spread value are those of `entriesT`. The elements of the tests have no `EK` facts
    that a `style` depends on. -/
def tinyX : SX TV where
  O := { sameValue := strictEq
         nullish := fun v => typeOf v == .undefined || typeOf v == .null
         isUndef := fun v => typeOf v == .undefined
         isFn := fun v => match v with | .intr _ => true | _ => false
         isStr := fun v => typeOf v == .string
         truthy := toBoolean
         null := .null
         undef := .undef
         empty := .str ""
         false_ := .bool false
         classValue := id }
  E := { input := false, option := false, custom := false, hasSetter := fun _ => false, norm := id }
  own v := runO env (entriesT v)
  css := tinyCss

/-- The oracle of the subcommand satisfies `StyleLaws`. -/
theorem tinyLaws : StyleLaws tinyX ctx := ⟨rfl⟩

/-- A String of the tiny language as a String. -/
theorem tiny_string (s : String) : ctx.string? (.str s) = some s := by
  show some (toStr (.str s)) = _
  simp [toStr]

/-- The oracle of the subcommand satisfies `StringLaw`. -/
theorem tinyString : StringLaw ctx where
  string := tiny_string
  value v s h := by
    cases v with
    | str s' =>
      rw [tiny_string] at h; cases h
      show Except.ok (toStr (.str s)) = _
      simp [toStr]
    | _ => cases h
  nullish _ := rfl
  text s := by show Except.ok (toStr (.str s)) = _; simp [toStr]

/-- The value of an expression of the tiny language does not depend on its position. -/
theorem tinyText : TextLaw ctx := by
  intro sc e e' _ ht
  show runO env (evaluate (host sc) e) = runO env (evaluate (host sc) e')
  simp only [evaluate, ht]

/-- The identifiers of the tiny language (sec-annex-d-render-tiny): a letter, `_` or `$`, and then
    letters, digits, `_` and `$`; except the four words that are literals or `undefined`. -/
def TinyIdent (n : String) : Prop :=
  (∃ c cs, n.toList = c :: cs ∧ isIdStart c = true ∧ cs.all isIdPart = true) ∧
    n ≠ "true" ∧ n ≠ "false" ∧ n ≠ "null" ∧ n ≠ "undefined"

theorem takeWhile_all {p : Char → Bool} : ∀ {cs : List Char}, cs.all p = true → takeWhile' p cs = (cs, [])
  | [], _ => rfl
  | c :: cs, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [takeWhile', ite_eq_left h.1, takeWhile_all h.2]

theorem idStart_not {c : Char} (h : isIdStart c = true) :
    (c == ' ' || c == '\n' || c == '\t' || c == '\r') = false ∧ c.isDigit = false := by
  constructor
  · rw [Bool.eq_false_iff]
    intro hs
    simp only [Bool.or_eq_true, beq_iff_eq] at hs
    rcases hs with ((rfl | rfl) | rfl) | rfl <;> revert h <;> decide
  · rw [Bool.eq_false_iff]
    intro hd
    simp only [isIdStart, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (h | rfl) | rfl
    · simp only [Char.isDigit, Char.isAlpha, Char.isUpper, Char.isLower, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, UInt32.le_iff_toNat_le] at h hd
      simp at h hd
      omega
    · revert hd; decide
    · revert hd; decide

theorem tokenize_ident {n : String} (h : TinyIdent n) : tokenize (n.length + 1) n.toList = some [.ident n] := by
  obtain ⟨⟨c, cs, hn, h1, h2⟩, -⟩ := h
  have hl : n.length = cs.length + 1 := by rw [← String.length_toList, hn]; rfl
  rw [hl, hn, tokenize]
  obtain ⟨h3, h4⟩ := idStart_not h1
  rw [ite_eq_right (by simp [h3]), ite_eq_right (by simp [h4]), ite_eq_left h1,
    takeWhile_all (by rw [List.all_cons, h2]; simp [isIdPart, h1])]
  dsimp only
  rw [tokenize, ← hn, String.ofList_toList]
  rfl

theorem parse_ident {n : String} (h : TinyIdent n) : parseExpr n = some (.var n) := by
  unfold parseExpr
  rw [tokenize_ident h]
  have hf : fuelOf n = (8 * n.length + 58) + 6 := rfl
  obtain ⟨-, h1, h2, h3, h4⟩ := h
  rw [hf]
  generalize 8 * n.length + 58 = k
  have hp : pPrimary (k + 3) [.ident n] = some (.var n, []) := by
    rw [pPrimary] <;> (intros; simp_all)
  have hq : pUnary (k + 4) [.ident n] = some (.var n, []) := by
    rw [pUnary, hp]
    · rfl
    all_goals (intros; simp_all)
  have hb : pBin (k + 5) 1 [.ident n] = some (.var n, []) := by
    rw [pBin, hq]; rfl
  dsimp only [bind, Option.bind]
  rw [pExpr, hb]
  rfl

/-- An identifier of the tiny language has the value of the innermost binding of its name. -/
theorem tinyIdent : IdentLaw ctx TinyIdent := by
  intro sc sp n x v hn hs
  show runO env (evaluate (host sc) ⟨.expression, sp, n⟩) = _
  unfold evaluate
  dsimp only
  rw [parse_ident hn]
  have hf : fuelOf n = (8 * n.length + 63) + 1 := rfl
  dsimp only
  rw [hf, evalT]
  obtain ⟨i, h1, h2⟩ := Pkg14ElementDirectives01.findIdx_read n sc _ hs
  show runO env (readVar (host sc) n) = _
  unfold readVar
  rw [show (host (H := Unit) sc).resolve n = some i from h1]
  dsimp only
  unfold host
  dsimp only
  rw [h2]
  rfl

end SvelteRender.Pkg14ElementDirectives04
