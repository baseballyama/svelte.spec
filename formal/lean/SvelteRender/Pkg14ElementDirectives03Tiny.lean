/-
  Annex D.6 (SvelteRender), work package 14-element-directives-03: the oracle of the subcommand
  `class-directives`, and the laws that the theorems of `Pkg14ElementDirectives03Reqs.lean` ask of
  it: `ClassLaws` (`tinyLaws`), `TextLaw` (`tinyText`) and `IdentLaw` (`tinyIdent`).
-/
import SvelteRender.Pkg14ElementDirectives03Reqs
import SvelteRender.Pkg14ElementDirectives01
import SvelteRender.Tiny

namespace SvelteRender.Pkg14ElementDirectives03

open SvelteCore SvelteRender.Tiny

/-- The values of the tiny language for ApplySpreadAttributes (sec-applyspreadattributes): the own
    enumerable properties of a spread value are those of `entriesT`, and a merged `class` is
    converted where it is applied. The elements of the tests have no `EK` facts that a `class`
    depends on. -/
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

/-- The oracle of the subcommand satisfies `ClassLaws`. -/
theorem tinyLaws : ClassLaws tinyX ctx := ⟨rfl, fun _ _ => rfl⟩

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

end SvelteRender.Pkg14ElementDirectives03
