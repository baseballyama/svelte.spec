/-
  Annex D.5 (SvelteStatic), work package 00-front-16: source texts, answers of the external nonterminals and
  answers of the ECMAScript analysis that satisfy the hypotheses of `whitespace_insignificant`
  (notation.tests.whitespace-insignificant), and one to which the early error applies.
-/
import SvelteStatic.Pkg00Front16Command

namespace SvelteStatic.Pkg00Front16

open SvelteCore SvelteSyntax SvelteSyntax.Pkg00Front03 SvelteSyntax.Pkg00Front16

/-- The code points of a text. -/
def src (s : String) : Array Nat := (stringToCps s).toArray

/-- An ECMAScript parser for texts whose only expression is `a`: `@Expression` and the other external
    nonterminals for expressions and patterns match an `a` (sec-external-nonterminals). -/
def letterX (S : Array Nat) : Ext := fun x i =>
  if (x = .expression ∨ x = .eachBlockExpression ∨ x = .pattern) ∧ S[i]? = some 97 then some (i + 1) else none

/-- A source text whose only expression is `a`. -/
def letter (s : String) : Text := { S := src s, X := letterX (src s), refs := [], topLevel := fun _ => [] }

theorem letterX_some {S : Array Nat} {x : External} {i j : Nat} (h : letterX S x i = some j) :
    (x = .expression ∨ x = .eachBlockExpression ∨ x = .pattern) ∧ S[i]? = some 97 ∧ j = i + 1 := by
  unfold letterX at h
  split at h
  · rename_i hc; exact ⟨hc.1, hc.2, (Option.some.inj h).symm⟩
  · cases h

/-- `Answers` holds for any two texts and this parser. -/
theorem letter_answers (s₁ s₂ : String) : Answers (letter s₁) (letter s₂) where
  refs := rfl
  ext₁ := fun x i j h => by
    obtain ⟨-, h2, rfl⟩ := letterX_some h
    have := (Array.getElem?_eq_some_iff.mp h2).1
    exact ⟨by omega, this, fun _ => by omega⟩
  ext₂ := fun x i j h => by
    obtain ⟨-, h2, rfl⟩ := letterX_some h
    have := (Array.getElem?_eq_some_iff.mp h2).1
    exact ⟨by omega, this, fun _ => by omega⟩
  vis₁ := fun x i j _ _ h => by
    obtain ⟨-, h2, rfl⟩ := letterX_some h
    exact ⟨97, List.mem_iff_getElem?.mpr ⟨0, by rw [slice_get, ite_eq_left (by omega)]; exact h2⟩, by decide⟩
  vis₂ := fun x i j _ _ h => by
    obtain ⟨-, h2, rfl⟩ := letterX_some h
    exact ⟨97, List.mem_iff_getElem?.mpr ⟨0, by rw [slice_get, ite_eq_left (by omega)]; exact h2⟩, by decide⟩
  top := ⟨fun _ => [], fun _ _ h => (nomatch h), fun _ => rfl, fun _ => rfl⟩
  par₁ := fun a b h => by
    obtain ⟨h1, -⟩ := letterX_some (show letterX (src s₁) .snippetParameters a = some b from h)
    simp at h1
  par₂ := fun a b h => by
    obtain ⟨h1, -⟩ := letterX_some (show letterX (src s₂) .snippetParameters a = some b from h)
    simp at h1

/-- Tags, an attribute, blocks, a style sheet: with one space where `_` or `__` needs or allows it, and with
    other white space there. -/
def one : Text := letter "<p title = \"t\">{a}{#if a}x{/if}</p><style>p > b{c:d}</style>"
/-- The same with other white space, also none and line terminators. -/
def two : Text := letter "<p\n\ttitle=\"t\"\u3000>{ a }{#if  a }x{ /if\n}</p ><style\t>p>b{c:d}</style >"

/-- **The hypotheses of `whitespace_insignificant` can be satisfied** (notation.tests.whitespace-insignificant). -/
theorem example_pair : Answers one two ∧ SameUpToWs one.S one.X two.S two.X ∧
    isTs one.S.toList = isTs two.S.toList :=
  ⟨letter_answers _ _, sameSkeleton_sound (by decide +kernel), by decide +kernel⟩

/-- Answers of the ECMAScript analysis for a program without references, in runes mode or not. -/
def noFacts (runes : Bool) : Unified.UInput where
  «syntax» := { externals := [], fragments := [] }
  «static» := { bound := [], sites := [] }
  codes := {}
  compileOptions := .object [⟨"runes", .bool runes⟩]

/-- `noFacts` is the same for every move of the positions. -/
theorem noFacts_move (σ : Mv) (r : Bool) : S.SvelteStatic.Unified.UInput σ (noFacts r) (noFacts r) := by
  exact ⟨.nil, ⟨trivial, .nil, fun _ h => (nomatch h)⟩, rfl, ⟨fun _ _ _ => .nil, fun _ _ _ => rfl, fun _ _ _ => .nil,
    fun _ _ _ => .nil, fun _ _ _ => .nil, trivial⟩, rfl, rfl, rfl, rfl, rfl, trivial⟩

theorem noFacts_apart (r : Bool) (c : Component) : ClassApart ((noFacts r).ctx c) ∧ ClassApart (lateCtx (noFacts r) c) := by
  have h : ((noFacts r).ctx c).classRefs = [] := by
    show classRefOccs _ _ c = []
    unfold classRefOccs
    rw [List.flatMap_eq_nil_iff]
    intro f _
    rfl
  constructor
  · intro q hr; rw [h] at hr; cases hr
  · intro q hr; rw [show (lateCtx _ c).classRefs = _ from h] at hr; cases hr

/-- White space after the `{` of an if block in runes mode (sec-blocks-syntax). -/
def spaced : Component := ⟨"{ #if a}x{/if}", false, [], [], [],
  [.ifBlock ⟨[⟨⟨.expression, ⟨6, 7⟩, "a"⟩, [.text ⟨"x", "x", ⟨8, 9⟩⟩], ⟨0, 8⟩⟩], none, ⟨0, 14⟩⟩]⟩

/-- **The early error applies to a component** in runes mode, and not to the same one in legacy mode
    (`block_unexpected_character`, sec-blocks-syntax). -/
theorem example_brace : BraceError (noFacts true) spaced ∧ ¬ BraceError (noFacts false) spaced := by
  unfold BraceError
  rw [Classical.not_not, ← braceFree_iff, ← braceFree_iff]
  exact ⟨by decide +kernel, by decide +kernel⟩

/-- **The two texts have the same behavior** in every setting (notation.tests.whitespace-insignificant). -/
theorem example_behavior (p : Setting) : behavior p one = behavior p two ∧ (behavior p one).isSome = true :=
  behaviors_same example_pair.1 (by
    simp only [samePair, Bool.and_eq_true, beq_iff_eq]
    exact ⟨by decide +kernel, example_pair.2.2⟩) p

end SvelteStatic.Pkg00Front16
