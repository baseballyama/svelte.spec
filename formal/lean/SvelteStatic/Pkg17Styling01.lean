/-
  Annex D.5 (SvelteStatic), work package 17-styling-01: css.syntax.accept, for the diagnostics of a
  component: the content of a top-level `style` element is a syntax error exactly when it is not a
  well-formed style sheet.
  See spec/93-annex-d-formal/04-syntax.md.
-/
import SvelteSyntax.Pkg17Styling01Accept
import SvelteStatic.UnifiedEarly

namespace SvelteStatic.Pkg17Styling01

open SvelteStatic SvelteStatic.Unified SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Pkg17Styling01

/-- The component `<style>s</style>` is its own [[Source]]: it begins with no byte order mark and ends
    with no white space (sec-preprocesscomponentsource). -/
theorem sourceOf_style (s : List Nat) : sourceOf (styleSource s) = (styleSource s).toArray := by
  unfold sourceOf preprocess
  simp only [styleSource, List.cons_append]
  congr 1
  simp [trimEndWs, isWs]

/-- **The content of a `style` element is rejected with a compile error exactly when it is not a
    well-formed style sheet** (css.syntax.accept), for every content `s` without an end tag inside
    it and all answers of the oracles: the component `<style>s</style>` has a
    syntax error, the error of `syntaxErrorInt`, if and only if `s` is not matched in its entirety
    by `Css`. -/
theorem style_syntaxError_iff (s : List Nat)
    (hno : ∀ k, ¬ endTagIn s k) (ts : Bool) (refs : NamedRefs) (X XTs : Ext) (D : Full.DeclOracle) (u : UInput)
    (hX : ExtSound External.mayBeEmpty (styleSource s).toArray X) :
    (∃ e, earlyUnified (styleSource s) ts refs X XTs D u = .syntaxError e) ↔ ¬ WellFormedSheet s := by
  have hsrc := sourceOf_style s
  rw [earlyUnified_syntaxError_iff (styleSource s) ts refs X XTs D u (hsrc ▸ hX), ← style_content_accept s hno X hX, hsrc]
  have hs : (styleSource s).toArray.size = (styleSource s).length := by simp
  rw [hs]
  refine not_congr ⟨fun ⟨Γ, h⟩ => ?_, fun h => ⟨[], h⟩⟩
  obtain ⟨b, r, hb, h1, he⟩ := ref_env h
  cases r with
  | none => cases he
  | some p =>
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
    rw [he.2] at h; exact h

/-- **A well-formed style sheet is accepted, subject to the early errors** (css.syntax.accept): the
    diagnostics of the component are then those that `checkUnifiedFull` finds in its abstract syntax,
    and no syntax error. -/
theorem style_checked (s : List Nat)
    (hno : ∀ k, ¬ endTagIn s k) (ts : Bool) (refs : NamedRefs) (X XTs : Ext) (D : Full.DeclOracle) (u : UInput)
    (hX : ExtSound External.mayBeEmpty (styleSource s).toArray X) (hw : WellFormedSheet s) :
    ∃ c, Full.constructFull (buildCtx (styleSource s) ts refs u.syntax.toJsSyntax) X = some c ∧
      earlyUnified (styleSource s) ts refs X XTs D u = .checked c (checkUnifiedFull u c) := by
  have hsrc := sourceOf_style s
  refine earlyUnified_checked (styleSource s) ts refs X XTs D u (hsrc ▸ hX) (Γ := []) ?_
  have h := (style_content_accept s hno X hX).mpr hw
  rw [hsrc]
  simpa using h

end SvelteStatic.Pkg17Styling01
