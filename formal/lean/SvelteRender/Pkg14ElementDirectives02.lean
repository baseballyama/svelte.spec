/-
  Annex D.6 (SvelteRender), work package 14-element-directives-02: `use:a="{x}"` is equivalent to
  `use:a={x}` at run time (use.syntax, class.syntax; the same for `style:`).

  `lowerAttrs` and `lowerTargetAttrs` are the lowerings that `render` runs, and
  `d.value.bind (·.singleExpression?)` is the parameter that the subcommand `directive-values`
  gives to `applyAction` and `class:`.
-/
import SvelteRender.Pkg14ElementDirectives01
import SvelteStatic.Pkg14ElementDirectives02Quoted

namespace SvelteRender.Pkg14ElementDirectives02

open SvelteCore
open SvelteRender.Lower (avalOf lowerAttrs lowerTargetAttrs)
open SvelteRender.Pkg14ElementDirectives01 (applyAction avalOf_single)
open SvelteStatic.Pkg14ElementDirectives02 (SameExpression withValue)

variable {d : Directive} {v w : AttrValue} {ex : Js}

theorem single (h : SameExpression v w ex) :
    v.singleExpression? = some ex ∧ w.singleExpression? = some ex :=
  ⟨(AttrValue.singleExpression?_iff v ex).mpr h.left, (AttrValue.singleExpression?_iff w ex).mpr h.right⟩

/-- **use.syntax, class.syntax, "`use:a="{x}"` is equivalent to `use:a={x}`", at run time**, for
    any two values that consist of the same expression chunk: a start tag with one of the values is
    lowered to the same attributes and directives as with the other, among any other items. -/
theorem quoted_lowered (h : SameExpression v w ex) (l r : List AttrItem) :
    lowerAttrs (l ++ .directive (withValue d v) :: r) = lowerAttrs (l ++ .directive (withValue d w) :: r) ∧
    lowerTargetAttrs (l ++ .directive (withValue d v) :: r) =
      lowerTargetAttrs (l ++ .directive (withValue d w) :: r) := by
  obtain ⟨h1, h2⟩ := single h
  constructor
  · induction l with
    | nil =>
      simp only [List.nil_append, lowerAttrs, withValue, Option.bind_some, h1, h2, avalOf_single h1, avalOf_single h2]
    | cons i l ih => simp only [List.cons_append, lowerAttrs, ih]
  · induction l with
    | nil => simp only [List.nil_append, lowerTargetAttrs, withValue]
    | cons i l ih => simp only [List.cons_append, lowerTargetAttrs, ih]

/-- **use.syntax, the same equivalence for the action**: ApplyAction evaluates the same parameter
    expression `ex` and calls the action with its value, for both values. -/
theorem quoted_action {V H : Type} (O : JsOracle V H) (h : SameExpression v w ex)
    (host : JsHost (OM V H) V H) (el : V) :
    applyAction O host (withValue d v).name ((withValue d v).value.bind (·.singleExpression?)) el =
        applyAction O host d.name (some ex) el ∧
      applyAction O host (withValue d w).name ((withValue d w).value.bind (·.singleExpression?)) el =
        applyAction O host d.name (some ex) el := by
  obtain ⟨h1, h2⟩ := single h
  simp only [withValue, Option.bind_some, h1, h2, and_self]

end SvelteRender.Pkg14ElementDirectives02
