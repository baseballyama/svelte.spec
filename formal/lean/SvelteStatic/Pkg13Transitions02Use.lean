/-
  Annex D.3 (SvelteStatic), work package 13-transitions-02: acceptance of transition and animate
  directives by `check` in every component (transition.syntax, animate.syntax).

  `asUse d` is the directive `use:name={value}` with the name and the value of `d` and without its
  modifiers. An action has no rule about its number, its kind or its place, but its name is a
  reference and its value is an expression as for a transition (sec-use-directive), so the errors
  that come from the name and from the expression are the same.

  * `check_asUse`: if no element has two directives of a kind, a conflict or a misplaced `animate:`,
    `check` reports the same list for the component and for the component with every
    `transition:`, `in:`, `out:` and `animate:` directive replaced by that action.
  * `accepted_everywhere`: a component is accepted exactly when the component with the actions is
    accepted and no early error of sec-transition-directive-early-errors and
    sec-animate-directive-early-errors applies.

  No assumption is made about the component: scripts, options, mode, content and nesting of the
  elements, blocks, component elements, and the answers of the syntax oracles are arbitrary.
  See spec/93-annex-d-formal/05-static.md.
-/
import SvelteStatic.Pkg13Transitions02Strip

namespace SvelteStatic.Pkg13Transitions02

open SvelteCore Ctx
open Pkg13Transitions01 (IsMotion IsTransition Reported watched mem_elementDiags_iff mem_check_iff
  severity_of_watched)

/-- The action `use:name={value}` with the name and the value of the directive `d`, without the
    modifiers (sec-use-directive). -/
def asUse (d : Directive) : Directive := { d with kind := .use, modifiers := [] }

/-- The effect of `asUse` on the kinds. -/
def useKind (k : DirectiveKind) : DirectiveKind := if IsMotion k then .use else k

theorem keeps_asUse : KeepsCheck useKind asUse where
  kind _ h := (ite_eq_left h).symm
  motion _ h := .inr (ite_eq_left h)
  other _ h := ite_eq_right h
  name _ _ := rfl
  nameSpan _ _ := rfl
  span _ _ := rfl
  invalid d h := by
    unfold invalidDirectiveValue asUse
    rcases h with (h | h | h) | h <;> rw [h]
  isNone _ _ := rfl
  single _ _ := rfl
  exprs _ _ := rfl
  text _ _ := rfl

/-- No transition or animate directive is left. -/
theorem motionDiags_asUse (k : FragKind) (e : Element) : motionDiags k (mapElement asUse e) = [] := by
  have hc : ∀ (t : DirectiveKind) (_ : IsMotion t) (l : List Directive),
      ((l.map (mapD asUse)).filter (·.kind == t)).length = 0 := by
    intro t ht l
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro d hd
    obtain ⟨d', _, rfl⟩ := List.mem_map.mp hd
    rw [Bool.not_eq_true]
    unfold mapD
    split
    · show (DirectiveKind.use == t) = false
      rcases ht with (rfl | rfl | rfl) | rfl <;> rfl
    · rename_i hn
      cases hb : d'.kind == t with
      | false => rfl
      | true => exact absurd ((Pkg13Transitions01.kind_beq _ _).mp hb ▸ ht) hn
  unfold motionDiags
  rw [attributes_map, dirs_map (f := asUse) (fun a => by
      cases a with
      | directive d => simp only [mapItem, mapD, Option.map_some]
      | _ => rfl)]
  simp only [hc .transition (.inl (.inl rfl)), hc .in_ (.inl (.inr (.inl rfl))),
    hc .out (.inl (.inr (.inr rfl))), hc .animate (.inr rfl)]
  simp

/-- What the rules that count the directives report is one of the early errors (`Reported`). -/
theorem reported_of_motionDiags (x : Ctx) (v : FragVisit) (e : Element) {D : Diagnostic}
    (h : D ∈ motionDiags v.kind e) : Reported v.kind e D := by
  have hw : AllWatched (motionDiags v.kind e) := by
    unfold motionDiags
    dsimp only
    repeat' (first
      | exact all_nil
      | exact all_one rfl
      | refine all_append ?_ ?_
      | split)
  refine (mem_elementDiags_iff x v [] e D (hw D h)).mp ?_
  have h0 : ∀ {l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 : List Diagnostic}, D ∈ l6 →
      D ∈ l1 ++ l2 ++ l3 ++ l4 ++ l5 ++ l6 ++ l7 ++ l8 ++ l9 ++ l10 ++ l11 ++ l12 ++ l13 := by
    intro l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 h
    simp only [List.mem_append, h, true_or, or_true]
  unfold elementDiags
  exact h0 h

/-- **transition.syntax and animate.syntax, no other rule**: in a component in which no element has
    two transition directives of a kind, a conflict, two `animate:` directives or a misplaced one,
    `check` reports the same errors and warnings, at the same positions, as when each of these
    directives is the action with its name and value. -/
theorem check_asUse (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (h : ∀ v ∈ fragVisits st c, ∀ e, Node.element e ∈ v.nodes → motionDiags v.kind e = []) :
    check syn st o (mapMotion asUse c) = check syn st o c :=
  check_mapMotion keeps_asUse syn st o c
    (fun v hv e he => (motionDiags_asUse v.kind e).trans (h v hv e he).symm)

/-- **transition.syntax and animate.syntax in every component, "subject to the early errors below"**:
    a component is accepted by `check` exactly when no early error of
    sec-transition-directive-early-errors and sec-animate-directive-early-errors applies to an element
    of its template (`Reported`), and the component is accepted with each `transition:`, `in:`,
    `out:` and `animate:` directive replaced by the action with the same name and value. So for
    every element at every depth, with any content, neither the presence of such a directive, nor
    its modifiers, nor its notation is a reason to reject the component; what remains are errors of
    the rest of the component, of the name as a reference and of the parameters expression. -/
theorem accepted_everywhere (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component) :
    errors (check syn st o c) = [] ↔ errors (check syn st o (mapMotion asUse c)) = [] ∧
      ∀ v ∈ fragVisits st c, ∀ e, Node.element e ∈ v.nodes → ∀ D, ¬ Reported v.kind e D := by
  have quiet : (∀ v ∈ fragVisits st c, ∀ e, Node.element e ∈ v.nodes → ∀ D, ¬ Reported v.kind e D) →
      check syn st o (mapMotion asUse c) = check syn st o c := fun h =>
    check_asUse syn st o c (fun v hv e he => List.eq_nil_iff_forall_not_mem.mpr (fun D hD =>
      h v hv e he D (reported_of_motionDiags (mkCtx syn st o c) v e hD)))
  constructor
  · intro h
    have h0 : ∀ v ∈ fragVisits st c, ∀ e, Node.element e ∈ v.nodes → ∀ D, ¬ Reported v.kind e D := by
      intro v hv e he D hD
      have hw : watched D.code = true := by cases hD <;> rfl
      have ha : D.code ≠ .illegal_await_expression := by
        cases hD <;> exact fun h => by cases h
      have hm := (mem_check_iff syn st o c D hw ha).mpr (.inl ⟨v, hv, e, he, hD⟩)
      unfold errors at h
      exact List.filter_eq_nil_iff.mp h D hm (by simp [severity_of_watched hw])
    exact ⟨by rw [quiet h0]; exact h, h0⟩
  · rintro ⟨h, h0⟩
    rw [← quiet h0]; exact h

end SvelteStatic.Pkg13Transitions02
