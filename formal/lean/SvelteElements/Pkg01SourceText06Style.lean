/-
  Annex D.12 (SvelteElements), work package 01-source-text-06: the attributes of a top-level `style`
  element have no effect on what the style sheet does (source.style.attributes): the elements and
  selectors that PruneStyleSheet marks, and the scoping class of every element, are the same for any
  attributes, also `lang`, `media` or `type`. The diagnostics are in
  SvelteStatic/Pkg01SourceText06Frame.lean (`style_attributes`).
-/
import SvelteElements.Pkg22CustomRenderers04

namespace SvelteElements.Pkg01SourceText06

open SvelteCore SvelteElements.Pkg22CustomRenderers04

/-- **source.style.attributes, scoping**: for any attributes `g` of the top-level `style` elements, the
    marks of the style sheet and the scoping class of each element are those of the component. -/
theorem style_attributes_scoping (gx : Js → SvelteStyle.GExpr) (n : Nat) (hash : String) (c : Component)
    (g : Style → List StaticAttribute) :
    marksOf gx n { c with styles := c.styles.map (fun s => { s with attributes := g s }) } = marksOf gx n c ∧
      ∀ e, scopeOf gx n hash { c with styles := c.styles.map (fun s => { s with attributes := g s }) } e =
        scopeOf gx n hash c e := by
  have h : marksOf gx n { c with styles := c.styles.map (fun s => { s with attributes := g s }) } =
      marksOf gx n c := by
    unfold marksOf
    simp only [List.head?_map]
    cases c.styles.head? <;> rfl
  exact ⟨h, fun e => by unfold scopeOf; rw [h]⟩

/-- info: 'SvelteElements.Pkg01SourceText06.style_attributes_scoping' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms style_attributes_scoping

end SvelteElements.Pkg01SourceText06
