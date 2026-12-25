/-
  Annex D.4 (SvelteSyntax): the code of a source text whose first error is in the content of a
  top-level `script` element (sec-script-element, notation.syntax-error.js-parse-error).

  `syntaxCode` classifies the farthest failure of the match. That is not always the failure of
  `@Program`: in `<script lang="ts'>` the grammar first tries a quoted attribute value, which fails at
  the end of the source text, after the content that the ECMAScript parser rejects.
  `componentSyntaxCode` looks for a `script` element whose start tag matches and whose content does
  not, with an end tag after it, and is `markupSyntaxCode` where there is none. The command
  `svelte-model component-code` runs it (tools/lean-check/unified-run.js).
-/
import SvelteSyntax.Pkg02Markup01Command

namespace SvelteSyntax.ScriptCode

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.Pkg02Markup01 Lean

/-- One item of `Component` (sec-component-syntax). -/
def item : Expr :=
  .choice (.ref NT.ScriptElement)
    (.choice (.ref NT.StyleElement) (.seq (.not (.ref NT.ComponentRawTextStart)) (.ref NT.Node)))

/-- What stands before `@Program` in `ScriptElement` (sec-script-element). -/
def startTag : Expr :=
  .seq (.lit [60, 115, 99, 114, 105, 112, 116] false)
    (.seq (.not (.ref NT.ComponentTagNameChar))
      (.seq (.ref NT.OptionalWhiteSpace)
        (.seq (.star (.seq (.ref NT.ComponentStaticAttribute) (.ref NT.OptionalWhiteSpace)))
          (.lit [62] false))))

/-- What stands after `@Program` in `ScriptElement` (sec-script-element). -/
def endTag : Expr :=
  .seq (.lit [60, 47, 115, 99, 114, 105, 112, 116] false) (.seq (.ref NT.OptionalWhiteSpace) (.lit [62] false))

/-- `Component` is the repetition of `item` (sec-component-syntax). -/
theorem component_items : grammar.rules[NT.Component]? = some (.star item) := by decide +kernel

/-- Where the match of `e` at `i` ends, or `none`. -/
@[irreducible] def endOf (S : Array Nat) (X : Ext) (e : Expr) (i : Nat) : Option Nat :=
  match interp grammar S X (fuel S.size) e i [] with
  | some (some (j, _, _)) => some j
  | _ => none

/-- The start of the content of a `script` element at `i` that has an end tag and whose content the
    ECMAScript parser rejects (sec-script-element). -/
@[irreducible] def rejectedAt (S : Array Nat) (X : Ext) (i : Nat) : Option Nat :=
  (endOf S X startTag i).filter fun c =>
    (X .program c).isNone &&
      (List.range (S.size + 1 - c)).any fun d => (endOf S X endTag (c + d)).isSome

/-- `rejectedAt` for the first item for which it gives a position, from the item at `i` on. `n` bounds
    the number of items. -/
def rejectedScript (S : Array Nat) (X : Ext) : Nat → Nat → Option Nat
  | 0, _ => none
  | n + 1, i =>
    match rejectedAt S X i with
    | some c => some c
    | none =>
      match endOf S X item i with
      | some j => if i < j then rejectedScript S X n j else none
      | none => none

/-- **The code of the syntax error of a component**: `js_parse_error`, with the retry of
    notation.syntax-error.ts-retry, where the content of a `script` element is rejected, else
    `markupSyntaxCode`. -/
def componentSyntaxCode (S : Array Nat) (X : Ext) (XTs : Option Ext) (D : DeclOracle) (F : SlashOracle) :
    Option String :=
  (markupSyntaxCode S X XTs D F).map fun c =>
    if (rejectedScript S X (S.size + 1) 0).isSome then withRetry S X XTs "js_parse_error" else c

/-- An end that `endOf` gives is one of Match (sec-match). -/
theorem endOf_sound {S : Array Nat} {X : Ext} {e : Expr} {i j : Nat} (h : endOf S X e i = some j) :
    ∃ Γ, Match grammar S X e i [] (some (j, Γ)) := by
  unfold endOf at h
  split at h
  · next j' Γ T hI =>
    cases h
    exact ⟨Γ, by simpa [strip] using interp_sound_match hI⟩
  · cases h

/-- **What `rejectedScript` finds** (sec-script-element, notation.syntax-error.js-parse-error): the
    start tag of a `script` element matches up to `c`, `@Program` fails at `c`, and an end tag
    follows. -/
theorem rejectedScript_sound {S : Array Nat} {X : Ext} {c : Nat} (n i : Nat)
    (h : rejectedScript S X n i = some c) :
    (∃ k Γ, Match grammar S X startTag k [] (some (c, Γ))) ∧ X .program c = none ∧
      ∃ d j Γ, Match grammar S X endTag (c + d) [] (some (j, Γ)) := by
  induction n generalizing i with
  | zero => simp [rejectedScript] at h
  | succ n ih =>
    unfold rejectedScript at h
    split at h
    · next c' hc =>
      cases h
      unfold rejectedAt at hc
      obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.mp hc
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, List.any_eq_true] at h2
      obtain ⟨h2, d, -, hd⟩ := h2
      obtain ⟨Γ, hm⟩ := endOf_sound h1
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hd
      obtain ⟨Γ', hm'⟩ := endOf_sound hj
      exact ⟨⟨i, Γ, hm⟩, h2, d, j, Γ', hm'⟩
    · split at h
      · split at h
        · exact ih _ h
        · cases h
      · cases h

/-- A source text without such an element has the code of `markupSyntaxCode`. -/
theorem componentSyntaxCode_other {S : Array Nat} {X : Ext} (XTs : Option Ext) (D : DeclOracle)
    (F : SlashOracle) (h : rejectedScript S X (S.size + 1) 0 = none) :
    componentSyntaxCode S X XTs D F = markupSyntaxCode S X XTs D F := by
  simp [componentSyntaxCode, h]

/-- `componentSyntaxCode` gives a code for the same source texts as `markupSyntaxCode`. -/
theorem componentSyntaxCode_isSome (S : Array Nat) (X : Ext) (XTs : Option Ext) (D : DeclOracle)
    (F : SlashOracle) :
    (componentSyntaxCode S X XTs D F).isSome = (markupSyntaxCode S X XTs D F).isSome := by
  simp [componentSyntaxCode]

/-- `svelte-model component-code` (sec-annex-d-core-executable): input as `syntax-code`, output an
    array of the codes of `componentSyntaxCode`. -/
def componentCodeCommand : SvelteCore.Command where
  name := "component-code"
  summary := "the code of the syntax error of each component, or null, with js_parse_error where the content of a script element is rejected (sec-script-element, Annex D.4); input as syntax-code"
  run j := do
    let items ← (← j.getObjVal? "items").getArr?
    return Json.arr (← items.mapM fun x => do
      let slash : Option (List Nat) ← x.getObjValAs? _ "selfClosing"
      runSyntaxCode (← fromJson? x) (slash.getD []) componentSyntaxCode)

end SvelteSyntax.ScriptCode
