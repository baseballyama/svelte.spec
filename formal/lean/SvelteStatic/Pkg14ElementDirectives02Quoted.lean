/-
  Annex D.3 (SvelteStatic), work package 14-element-directives-02: `use:a="{x}"` is equivalent to
  `use:a={x}` in every rule of `check` (use.syntax, class.syntax; the same for `style:`).

  `quoted_same` (SvelteSyntax) gives the two directives: the same kind, name, modifiers and
  expression, and a value that is quoted in one and not in the other. Here two values with the same
  single expression are exchanged in a directive: the rules of its element, the JavaScript fragments
  and references that all other rules of `check` read, and the keys of duplicate names are the
  same. The runtime half is SvelteRender/Pkg14ElementDirectives02.lean.
-/
import SvelteStatic.Pkg14ElementDirectives02Accept

namespace SvelteStatic.Pkg14ElementDirectives02

open SvelteCore
open SvelteStatic.Pkg14ElementDirectives01 (SingleExpression)
open SvelteStatic.Pkg91AnnexBLegacy01 (withItems PlainExpr Site Bare)

/-- The directive with this value. -/
def withValue (d : Directive) (v : AttrValue) : Directive := { d with value := some v }

/-- The two values of use.syntax and class.syntax, `"{x}"` (or `'{x}'`) and `{x}`: each consists of
    the expression chunk `ex` and nothing else. -/
structure SameExpression (v w : AttrValue) (ex : Js) : Prop where
  left : ∃ sp, v.chunkList = [.expression ex sp]
  right : ∃ sp, w.chunkList = [.expression ex sp]

theorem sameExpression_quoted (q : Quote) (ex : Js) (b : Bool) (sp sp' : Span) :
    SameExpression (.chunks q [.expression ex sp]) (.expression ex b sp') ex := ⟨⟨sp, rfl⟩, ⟨sp', rfl⟩⟩

variable {d : Directive} {v w : AttrValue} {ex : Js}

theorem SameExpression.symm (h : SameExpression v w ex) : SameExpression w v ex := ⟨h.right, h.left⟩

theorem error_swap (h : SameExpression v w ex) {syn : JsSyntax} {e : Element} {D : Diagnostic}
    (hD : ItemError syn e (.directive (withValue d v)) D) : ItemError syn e (.directive (withValue d w)) D := by
  cases hD with
  | name h1 => exact ItemError.name (d := withValue d w) h1
  | value _ h1 h2 =>
    cases h1
    exact absurd (h.left.elim fun sp hs => ⟨ex, sp, hs⟩) h2
  | component h1 => exact ItemError.component (d := withValue d w) h1
  | modifier h1 h2 => exact ItemError.modifier (d := withValue d w) h1 h2

/-- **use.syntax, class.syntax, "`use:a="{x}"` is equivalent to `use:a={x}`", the rules of the
    element**: in every component, mode, nesting and start tag, the diagnostics of the rules of the
    element are the same for the two values. -/
theorem quoted_rules (hk : d.kind = .use ∨ d.kind = .class_ ∨ d.kind = .style) (h : SameExpression v w ex)
    (x : Ctx) (f : FragVisit) (ign : List String) (e : Element) (l r : List AttrItem)
    (hh : Hosts f.ancestors e) (D : Diagnostic) :
    D ∈ x.elementDiags f ign (withItems e (l ++ .directive (withValue d v) :: r)) ↔
      D ∈ x.elementDiags f ign (withItems e (l ++ .directive (withValue d w) :: r)) := by
  rw [adds x f ign e l r (.directive (d := withValue d v) hk) hh, adds x f ign e l r (.directive (d := withValue d w) hk) hh]
  exact or_congr Iff.rfl ⟨error_swap h, error_swap h.symm⟩

theorem valueExprs_eq (h : SameExpression v w ex) : valueExprs v = [ex] ∧ valueExprs w = [ex] := by
  obtain ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ := h
  unfold valueExprs
  rw [h1, h2]
  exact ⟨rfl, rfl⟩

/-- **use.syntax, class.syntax, the same equivalence for what the rules outside the element read**:
    the JavaScript fragments with their scopes and roles, the references that the names of
    directives make, and the key of duplicate names are equal for the two values. -/
theorem quoted_reads (h : SameExpression v w ex) :
    (∀ env anc, attrFrags env anc (.directive (withValue d v)) = attrFrags env anc (.directive (withValue d w))) ∧
    Ctx.attrKey (.directive (withValue d v)) = Ctx.attrKey (.directive (withValue d w)) ∧
    ∀ (f : FragVisit) (e : Element) (l r : List AttrItem),
      nameRefs { f with nodes := [.element (withItems e (l ++ .directive (withValue d v) :: r))] } =
        nameRefs { f with nodes := [.element (withItems e (l ++ .directive (withValue d w) :: r))] } := by
  obtain ⟨h1, h2⟩ := valueExprs_eq h
  refine ⟨fun env anc => ?_, rfl, fun f e l r => ?_⟩
  · simp only [attrFrags, withValue, Option.elim, h1, h2]
  · simp only [nameRefs, withItems, List.flatMap_append, List.flatMap_cons]
    rfl

/-- **use.syntax, class.syntax, the same equivalence for whole components**: on each element of
    `items_accepted`, `check` accepts the directive with one value exactly when it accepts it with
    the other. -/
theorem quoted_accepted (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) {p : Site} {src : String}
    {ts : Bool} {e : Element} {l r : List AttrItem}
    (hk : d.kind = .use ∨ d.kind = .class_ ∨ d.kind = .style) (h : SameExpression v w ex) (hb : Bare p e)
    (hslot : Ctx.isSlotElement p.ancestors e = false)
    (hl : ∀ i ∈ l, ElementItem i) (hr : ∀ i ∈ r, ElementItem i) (hp : p.Plain syn st src)
    (hx : ∀ i ∈ l ++ .directive (withValue d v) :: (e.attributes ++ r), ∀ f ∈ attrFrags [] [] i, PlainExpr syn st f.js)
    (hn : ∀ i ∈ l ++ .directive (withValue d v) :: r, PlainRefs i) :
    errors (check syn st o (p.component src ts (withItems e (l ++ .directive (withValue d v) :: (e.attributes ++ r))))) = [] ↔
      errors (check syn st o (p.component src ts (withItems e (l ++ .directive (withValue d w) :: (e.attributes ++ r))))) = [] := by
  have hsplit : ∀ i : AttrItem, l ++ i :: (e.attributes ++ r) = (l ++ [i]) ++ e.attributes ++ r := by simp
  have hall : ∀ u, ∀ i ∈ l ++ [.directive (withValue d u)], ElementItem i := by
    intro u i hi
    rcases List.mem_append.mp hi with hi | hi
    · exact hl i hi
    · cases List.mem_singleton.mp hi; exact .directive (d := withValue d u) hk
  have key := fun u hx hn => items_accepted (e := e) (src := src) (ts := ts) syn st o hb hslot (hall u) hr hp hx hn
  have hread := quoted_reads (d := d) h
  have hxv : ∀ i ∈ (l ++ [.directive (withValue d v)]) ++ e.attributes ++ r,
      ∀ f ∈ attrFrags [] [] i, PlainExpr syn st f.js := by
    rw [← hsplit]; exact hx
  have hxw : ∀ i ∈ (l ++ [.directive (withValue d w)]) ++ e.attributes ++ r,
      ∀ f ∈ attrFrags [] [] i, PlainExpr syn st f.js := by
    rw [← hsplit]
    intro i hi f hf
    rcases List.mem_append.mp hi with hi | hi
    · exact hx i (List.mem_append_left _ hi) f hf
    · rcases List.mem_cons.mp hi with rfl | hi
      · exact hx _ (List.mem_append_right _ List.mem_cons_self) f (hread.1 [] [] ▸ hf)
      · exact hx i (List.mem_append_right _ (List.mem_cons_of_mem _ hi)) f hf
  have hnv : ∀ i ∈ (l ++ [.directive (withValue d v)]) ++ r, PlainRefs i := by
    simpa using hn
  have hnw : ∀ i ∈ (l ++ [.directive (withValue d w)]) ++ r, PlainRefs i := by
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · rcases List.mem_append.mp hi with hi | hi
      · exact hn i (List.mem_append_left _ hi)
      · cases List.mem_singleton.mp hi
        exact ⟨(hn _ (List.mem_append_right _ List.mem_cons_self)).1, fun _ h => by cases h⟩
    · exact hn i (List.mem_append_right _ (List.mem_cons_of_mem _ hi))
  rw [hsplit, hsplit, key v hxv hnv, key w hxw hnw]
  refine and_congr ⟨fun hh i hi D hD => ?_, fun hh i hi D hD => ?_⟩ (by
    simp only [List.filterMap_append, List.filterMap_cons, hread.2.1])
  all_goals
    rcases List.mem_append.mp hi with hi | hi
    · rcases List.mem_append.mp hi with hi | hi
      · exact hh i (List.mem_append_left _ (List.mem_append_left _ hi)) D hD
      · cases List.mem_singleton.mp hi
        exact hh _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)) D
          (by first | exact error_swap h hD | exact error_swap h.symm hD)
    · exact hh i (List.mem_append_right _ hi) D hD

end SvelteStatic.Pkg14ElementDirectives02
