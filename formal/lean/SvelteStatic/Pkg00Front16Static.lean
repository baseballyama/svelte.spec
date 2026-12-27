/-
  Annex D.5 (SvelteStatic), work package 00-front-16: **the diagnostics of two components that are one
  component with moved positions** (notation.tests.whitespace-insignificant).

  `static_same`: the subcommand `check-unified` (`unifiedLate`) reports the same codes, in the same
  order, for the two components, or one of the two has white space after a `{` where an early error
  forbids it, and that component is rejected with `block_unexpected_character`.
-/
import SvelteStatic.Pkg00Front16Brace

set_option linter.unusedVariables false
set_option maxHeartbeats 0

namespace SvelteStatic.Pkg00Front16

open SvelteCore

/-- The source text `src` of a component that is `c` with the positions moved by `σ`, seen from `c`:
    whether white space follows the first character of a span of `c`. -/
def spaceAt (σ : Mv) (src : String) (sp : Span) : Bool := spaceAfter src (A.SvelteCore.Span σ sp)

/-- `NoBrace` as a function. -/
def braceFree (sab : Span → Bool) (x : Ctx) : Bool :=
  x.visits.all (fun v => v.nodes.all (fun n => !braceErr sab x.runes n))

theorem braceFree_iff {sab : Span → Bool} {x : Ctx} : braceFree sab x = true ↔ NoBrace sab x := by
  simp [braceFree, NoBrace]

param SvelteStatic.Pkg00Front16.braceFree SvelteStatic.Unified.UInput.ctx

/-- What the source text of a component `c₁` that is `c` with moved positions has to do with `c`: at the
    end of an element that is closed implicitly stands the end tag `f` (sec-closed-by-end-tag). -/
structure Placed (σ : Mv) (f : Span → String) (c₁ c : Component) : Prop where
  moved : S.SvelteCore.Component σ c₁ c
  closer : ∀ e, Inside (.element e) c.fragment → e.ending = .implicit →
    XCtx.endTagName c₁.source (σ.en e.span.stop) = f e.span

/-- The early error of white space after `{` applies to a construct of the component
    (`block_unexpected_character`, sec-blocks-syntax). -/
def BraceError (u : Unified.UInput) (c : Component) : Prop := ¬ NoBrace (spaceAfter c.source) (u.ctx c)

/-- **A component with white space where the early error forbids it is rejected** (sec-blocks-syntax). -/
theorem rejected_of_braceError {u : Unified.UInput} {c : Component} (h : BraceError u c) :
    ∃ sp, (⟨.base .block_unexpected_character, sp⟩ : Unified.UDiag) ∈ _root_.SvelteStatic.unifiedLate u c := by
  rw [unifiedLate_eq]
  exact unifiedLate_brace _ h

theorem noBrace_move {σ : Mv} {u₁ u : Unified.UInput} {c₁ c : Component}
    (hu : S.SvelteStatic.Unified.UInput σ u₁ u) (hc : S.SvelteCore.Component σ c₁ c) :
    ¬ BraceError u₁ c₁ ↔ NoBrace (spaceAt σ c₁.source) (u.ctx c) := by
  unfold BraceError
  rw [Classical.not_not, ← braceFree_iff, ← braceFree_iff,
    R.SvelteStatic.Pkg00Front16.braceFree σ (spaceAfter c₁.source) (spaceAt σ c₁.source)
      (fun x' x hx => by subst hx; rfl) _ _ (R.SvelteStatic.Unified.UInput.ctx σ u₁ u hu c₁ c hc)]

/-- The diagnostics of a component with moved positions, from the component whose positions were moved. -/
theorem unifiedLate_move {σ : Mv} {f : Span → String} {u₁ u : Unified.UInput} {c₁ c : Component}
    (hu : S.SvelteStatic.Unified.UInput σ u₁ u) (hc : Placed σ f c₁ c) :
    _root_.SvelteStatic.unifiedLate u₁ c₁ = (W.SvelteStatic.unifiedLate (spaceAt σ c₁.source)
      ((closedBy f 1 none c.fragment).1.map (xdiag .element_implicitly_closed)) u c).map
        (A.SvelteStatic.Unified.UDiag σ) := by
  rw [unifiedLate_eq]
  refine L2.toMap (fun _ _ h => h) (R.SvelteStatic.Pkg00Front16.W.SvelteStatic.unifiedLate σ _ _
    (fun x' x hx => by subst hx; rfl) _ _ ?_ u₁ u hu c₁ c hc.moved)
  have h := (autoClosed_move σ c₁.source f 1 none c₁.fragment c.fragment
    (R.SvelteCore.Component.fragment σ c₁ c hc.moved) hc.closer).1
  exact R.List.map _ _ _ _ (fun x' x hx => by subst hx; rfl) _ _ h

/-- **The static semantics does not depend on the amount or kind of white space**
    (notation.tests.whitespace-insignificant): two components with the same nodes at moved positions have
    the same diagnostics, in the same order and at corresponding places, unless the early error
    `block_unexpected_character` applies to one of them. -/
theorem static_same {σ₁ σ₂ : Mv} {f : Span → String} {u₁ u₂ u : Unified.UInput} {c₁ c₂ c : Component}
    (hu₁ : S.SvelteStatic.Unified.UInput σ₁ u₁ u) (hu₂ : S.SvelteStatic.Unified.UInput σ₂ u₂ u)
    (hc₁ : Placed σ₁ f c₁ c) (hc₂ : Placed σ₂ f c₂ c)
    (h1 : ClassApart (u.ctx c)) (h2 : ClassApart (lateCtx u c))
    (n₁ : ¬ BraceError u₁ c₁) (n₂ : ¬ BraceError u₂ c₂) :
    ∃ ds : List Unified.UDiag, _root_.SvelteStatic.unifiedLate u₁ c₁ = ds.map (A.SvelteStatic.Unified.UDiag σ₁) ∧
      _root_.SvelteStatic.unifiedLate u₂ c₂ = ds.map (A.SvelteStatic.Unified.UDiag σ₂) := by
  refine ⟨_, unifiedLate_move hu₁ hc₁, ?_⟩
  rw [unifiedLate_move hu₂ hc₂, unifiedLate_congr _ ((noBrace_move hu₂ hc₂.moved).mp n₂)
    ((noBrace_move hu₁ hc₁.moved).mp n₁) h1 h2]

end SvelteStatic.Pkg00Front16
