/-
  Annex D.3 (SvelteStatic), work package 14-element-directives-02: the hypotheses of the theorems
  can be satisfied together (use.syntax, class.syntax, style.syntax, attach.syntax).

  * `<svelte:window use:C|b = "{ h }"{@attach h } style:c|important={h}/>`, from the source text;
  * a component, `<svelte:element this={h}>` and an element in an `{#if}` block with the items;
  * one element for each early error of the items.
-/
import SvelteStatic.Pkg14ElementDirectives02Source
import SvelteStatic.Pkg91AnnexBLegacy01Examples
import SvelteSyntax.Pkg14ElementDirectives02Examples

namespace SvelteStatic.Pkg14ElementDirectives02.Examples

open SvelteCore SvelteSyntax SvelteStatic SvelteStatic.Pkg15Components02 SvelteSyntax.Pkg14ElementDirectives02
open SvelteStatic.Pkg91AnnexBLegacy01 (PlainExpr PlainName Plain Bare withItems first_C)
open SvelteStatic.Pkg91AnnexBLegacy01.Examples (syn st js plain_h thisH bare inIf)
open SvelteSyntax.Pkg14ElementDirectives02.Examples (text ext agrees items useD styleD attachI)

theorem e1 : PlainExpr syn st (SvelteSyntax.Pkg91AnnexBLegacy01.exprOf text 28 29) := by
  have : SvelteSyntax.Pkg91AnnexBLegacy01.exprOf text 28 29 = js 28 29 "h" := by decide +kernel
  rw [this]; exact plain_h _ _

theorem e2 : PlainExpr syn st (SvelteSyntax.Pkg91AnnexBLegacy01.exprOf text 41 42) := by
  have : SvelteSyntax.Pkg91AnnexBLegacy01.exprOf text 41 42 = js 41 42 "h" := by decide +kernel
  rw [this]; exact plain_h _ _

theorem e3 : PlainExpr syn st (SvelteSyntax.Pkg91AnnexBLegacy01.exprOf text 64 65) := by
  have : SvelteSyntax.Pkg91AnnexBLegacy01.exprOf text 64 65 = js 64 65 "h" := by decide +kernel
  rw [this]; exact plain_h _ _

/-- The three items. -/
def list : List AttrItem := [.directive useD, attachI, .directive styleD]

theorem list_items : ∀ i ∈ list, ElementItem i := by
  intro i hi
  simp only [list, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl
  · exact .directive (.inl rfl)
  · exact .attach
  · exact .directive (.inr (.inr rfl))

theorem list_exprs : ∀ i ∈ list, ∀ f ∈ attrFrags [] [] i, PlainExpr syn st f.js := by
  intro i hi f hf
  simp only [list, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl <;> cases List.mem_singleton.mp hf
  · exact e1
  · exact e2
  · exact e3

theorem list_refs : ∀ i ∈ list, PlainRefs i := by
  intro i hi
  simp only [list, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl
  · have h : useD.name = "C" := by decide +kernel
    refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    rw [h, first_C]; constructor <;> decide +kernel
  · trivial
  · exact ⟨fun h => (by cases h), fun _ h => (by cases h)⟩

/-- `source_accepted`: the source text has the three items, and `check` reports no error for it in
    either mode. -/
example (o : CheckOptions) : ∃ c, Build.construct text (guardExt text.S ext) = some c ∧
    errors (check syn st o c) = [] := by
  obtain ⟨c, el, h, -, -, -, h1⟩ := source_accepted syn st o (t := .window) (l := list) (m := []) (r := [])
    (guardExt_sound _ _) agrees (.none (by simp [Plain])) list_items (fun _ h => by cases h)
    (by simpa [list] using items) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by simpa using list_exprs) (by simpa using list_refs)
  refine ⟨c, h, h1.mpr ⟨fun i hi => ?_, by decide +kernel⟩⟩
  simp only [list, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hi
  have hc : ¬ ComponentTag .window := by simp [ComponentTag]
  rcases hi with rfl | rfl | rfl
  · refine ⟨by decide +kernel, hc, fun _ v hv => ?_, fun h => by cases h⟩
    cases hv; exact ⟨_, _, rfl⟩
  · exact fun h => absurd h hc
  · exact ⟨by decide +kernel, hc, (fun h => by rcases h with h | h <;> cases h), fun _ => .inr (by decide +kernel)⟩

/-- `items_accepted`: the items before the `this` attribute of `svelte:element` in an `{#if}` block
    are accepted exactly when no early error applies to them; their names are different. -/
example (o : CheckOptions) :
    errors (check syn st o (inIf.component "{#if h}" false
      (withItems (bare (.special .element) "" [.attribute thisH]) (list ++ [.attribute thisH] ++ [])))) = [] ↔
      ∀ i ∈ list ++ [], ∀ D, ¬ ItemError syn (bare (.special .element) "" [.attribute thisH]) i D := by
  refine (items_accepted syn st o (p := inIf) (src := "{#if h}") (ts := false) (e := bare (.special .element) "" [.attribute thisH]) (r := [])
    (.element rfl rfl ⟨rfl, _, _, rfl⟩ rfl) rfl list_items (fun _ h => by cases h) ⟨plain_h _ _, by decide +kernel⟩
    ?_ (by simpa using list_refs)).trans (and_iff_left (by decide +kernel))
  intro i hi f hf
  simp only [List.append_nil, List.mem_append, bare, List.mem_singleton] at hi
  rcases hi with hi | rfl
  · exact list_exprs i hi f hf
  · cases List.mem_singleton.mp hf; exact plain_h _ _

def seqSyn : JsSyntax := { syn with shape := fun f => .sequence [f] }

/-- Each early error of `ItemError` applies to some item. -/
example : (∃ i D, ItemError syn (bare .component "C" []) i D ∧ D = diag .component_invalid_directive ⟨15, 32⟩) ∧
    ItemError seqSyn (bare .component "C" []) attachI (diag .attribute_invalid_sequence_expression ⟨32, 44⟩) ∧
    ItemError syn (bare .regular "p" []) (.directive { styleD with modifiers := ["a"] })
      (diag .style_directive_invalid_modifier styleD.span) ∧
    ItemError syn (bare .regular "p" []) (.directive { styleD with name := "" })
      (diag .directive_missing_name styleD.span) ∧
    ItemError syn (bare .regular "p" []) (.directive { useD with value := some (.chunks .double []) })
      (diag .directive_invalid_value useD.span) := by
  refine ⟨⟨.directive useD, _, .component (.inl rfl), rfl⟩, .sequence (.inl rfl) rfl, .modifier rfl ?_, .name rfl,
    .value (.inl rfl) rfl ?_⟩
  · rw [Pkg14ElementDirectives01.badStyleModifiers_iff]; simp
  · rintro ⟨_, _, h⟩; cases h

end SvelteStatic.Pkg14ElementDirectives02.Examples
