/-
  Annex D.5 (SvelteStatic), work package 00-front-16: the command `svelte-model white-space-behavior`, which
  reads two components from their source texts, says whether they differ only in the white space of `_` and
  `__` and whether IsTypeScriptSource gives the same result for both, and gives the outputs of both in the
  same setting (`outputs`). `behaviors_same` says that the two outputs are the same when the first two
  answers are yes. The diagnostics are those of the command `check-unified` (`unifiedLate`).
  The generator tools/lean-packages/00-front-16.js takes its cases from it.
-/
import SvelteStatic.Pkg00Front16
import SvelteSyntax.Pkg00Front03Command

namespace SvelteStatic.Pkg00Front16

open SvelteCore SvelteSyntax SvelteSyntax.Pkg00Front03
open Lean (Json ToJson FromJson toJson fromJson?)

/-- A pair of source texts, as for `ast`, and the setting in which both run
    (notation.tests.whitespace-insignificant). -/
structure PairItem where
  first : AstItem
  second : AstItem
  setting : Setting
deriving FromJson

/-- The input of `white-space-behavior` (sec-annex-d-core-executable). -/
structure PairInput where
  namedReferences : Option (List (String × Nat))
  namedReferencesTwo : Option (List (String × Nat × Nat))
  items : List PairItem
deriving FromJson

/-- A source text of the input, with [TS] as IsTypeScriptSource gives it (sec-istypescriptsource). -/
def textOf (refs : NamedRefs) (it : AstItem) : Except String Text := do
  let (C, X) ← inputOf refs it
  return { S := C.S, X, refs, topLevel := C.topLevel }

/-- Whether two source texts differ only in the amount or kind of white space matched by `_` or `__`, and
    have the same [TS] (notation.tests.whitespace-insignificant). -/
def samePair (t₁ t₂ : Text) : Bool :=
  sameSkeleton t₁.S t₁.X t₂.S t₂.X && isTs t₁.S.toList == isTs t₂.S.toList

/-- The outputs of the component of a source text, if it is one. -/
def behavior (p : Setting) (t : Text) : Option Json := t.component?.map (outputs p)

/-- **The command gives the same outputs for the two source texts** when it says that they differ only in white
    space (notation.tests.whitespace-insignificant): both are components. -/
theorem behaviors_same {t₁ t₂ : Text} (h : Answers t₁ t₂) (hs : samePair t₁ t₂ = true) (p : Setting) :
    behavior p t₁ = behavior p t₂ ∧ (behavior p t₁).isSome = true := by
  simp only [samePair, Bool.and_eq_true, beq_iff_eq] at hs
  obtain ⟨c₁, c₂, k₁, k₂, _, _, _, _, _, ho, -⟩ := whitespace_insignificant h (sameSkeleton_sound hs.1) hs.2
  unfold behavior
  rw [k₁, k₂]
  exact ⟨congrArg some (ho p), rfl⟩

/-- One pair of `white-space-behavior`. -/
def runPair (refs : NamedRefs) (it : PairItem) : Except String Json := do
  let t₁ ← textOf refs it.first
  let t₂ ← textOf refs it.second
  return Json.mkObj [("same", toJson (samePair t₁ t₂)),
    ("first", (behavior it.setting t₁).getD Json.null), ("second", (behavior it.setting t₂).getD Json.null)]

/-- `svelte-model white-space-behavior` (sec-annex-d-core-executable). -/
def whiteSpaceBehaviorCommand : SvelteCore.Command where
  name := "white-space-behavior"
  summary := "whether two source texts differ only in the white space of _ and __, and the client, server and style outputs of both (notation.tests.whitespace-insignificant, Annex D.5); input {namedReferences?, namedReferencesTwo?, items: [{first, second, setting}]}, with source texts as items of `ast`"
  run j := do
    let inp : PairInput ← fromJson? j
    let refs := refsOf inp.namedReferences inp.namedReferencesTwo
    return Json.arr (← inp.items.toArray.mapM (runPair refs))

end SvelteStatic.Pkg00Front16
