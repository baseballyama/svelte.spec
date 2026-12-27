/-
  Annex D.4 (SvelteSyntax), work package 00-front-16: **style sheets with other positions, and without
  the parts that no early error reads** (sec-style-sheet-abstract-syntax, sec-style-early-errors-list,
  notation.tests.whitespace-insignificant).

  A style sheet contains texts with the white space of `_` in them (the An+B expression of a
  `:nth-child(2n + 1)`, a value). `n* m` writes `m.st` of its start and `m.en` of its stop for each
  span that an early error of sec-style-early-errors-list can report, and removes the texts and the
  spans that no early error reads; `Pkg00Front16Css.lean` (SvelteStatic) proves that they are not read.
-/
import SvelteSyntax.Pkg00Front16Map

namespace SvelteSyntax.Pkg00Front16

open SvelteCore

/-- The span for a part that no early error reads (sec-style-early-errors-list). -/
def zeroSpan : Span := ⟨0, 0⟩

section
variable (m : Pm)

mutual
/-- A simple selector (sec-style-early-errors-list) with other positions. -/
def nSimple : CssSimpleSelector → CssSimpleSelector
  | .nesting s => .nesting (gSpan m s)
  | .type _ _ s => .type "" none (gSpan m s)
  | .id _ s => .id "" (gSpan m s)
  | .class_ _ s => .class_ "" (gSpan m s)
  | .attribute _ _ _ _ s => .attribute "" none none "" (gSpan m s)
  | .pseudoClass n a s => .pseudoClass n (nOptList a) (gSpan m s)
  | .pseudoElement _ _ s => .pseudoElement "" none (gSpan m s)
  | .nth _ _ => .nth "" zeroSpan
  | .percentage _ s => .percentage "" (gSpan m s)
/-- The simple selectors of a compound selector with other positions. -/
def nSimples : List CssSimpleSelector → List CssSimpleSelector
  | [] => []
  | s :: ss => nSimple s :: nSimples ss
/-- A relative selector with other positions. -/
def nRelative : CssRelativeSelector → CssRelativeSelector
  | ⟨c, ss, s⟩ => ⟨c, nSimples ss, gSpan m s⟩
/-- The relative selectors of a complex selector with other positions. -/
def nRelatives : List CssRelativeSelector → List CssRelativeSelector
  | [] => []
  | s :: ss => nRelative s :: nRelatives ss
/-- A complex selector with other positions. -/
def nComplex : CssComplexSelector → CssComplexSelector
  | ⟨rs, _⟩ => ⟨nRelatives rs, zeroSpan⟩
/-- The complex selectors of a selector list with other positions. -/
def nComplexes : List CssComplexSelector → List CssComplexSelector
  | [] => []
  | s :: ss => nComplex s :: nComplexes ss
/-- A selector list with other positions. -/
def nList : CssSelectorList → CssSelectorList
  | ⟨cs, s⟩ => ⟨nComplexes cs, gSpan m s⟩
/-- The arguments of a pseudo-class with other positions. -/
def nOptList : Option CssSelectorList → Option CssSelectorList
  | none => none
  | some l => some (nList l)
end

theorem nSimples_map (l : List CssSimpleSelector) : nSimples m l = l.map (nSimple m) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [nSimples, ih]
theorem nRelatives_map (l : List CssRelativeSelector) : nRelatives m l = l.map (nRelative m) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [nRelatives, ih]
theorem nComplexes_map (l : List CssComplexSelector) : nComplexes m l = l.map (nComplex m) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [nComplexes, ih]

mutual
/-- An item of a style sheet or of a block with other positions (sec-style-sheet-syntax-rules). -/
def nNode : CssNode → CssNode
  | .rule ⟨l, b, s⟩ => .rule ⟨nList m l, nNodes b, gSpan m s⟩
  | .atRule ⟨_, _, b, _⟩ => .atRule ⟨"", "", nOptNodes b, zeroSpan⟩
  | .declaration _ => .declaration ⟨"", "", zeroSpan⟩
/-- The items of a block with other positions (sec-style-sheet-syntax-rules). -/
def nNodes : List CssNode → List CssNode
  | [] => []
  | s :: ss => nNode s :: nNodes ss
/-- The optional block of an at-rule with other positions (sec-style-sheet-syntax-rules). -/
def nOptNodes : Option (List CssNode) → Option (List CssNode)
  | none => none
  | some b => some (nNodes b)
end

theorem nNodes_map (l : List CssNode) : nNodes m l = l.map (nNode m) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [nNodes, ih]

/-- A style sheet with other positions (sec-style-sheet-abstract-syntax). -/
def nSheet (s : StyleSheet) : StyleSheet := ⟨nNodes m s.children, zeroSpan⟩

/-- A `style` element with other positions (sec-style-element). -/
def nStyle (s : Style) : Style := ⟨gSpan m s.span, s.attributes.map (gStatic m), zeroSpan, nSheet m s.sheet⟩

end

section
variable (m k : Pm)

mutual
theorem nSimple_comp : ∀ s, nSimple m (nSimple k s) = nSimple (m.comp k) s
  | .nesting _ | .type _ _ _ | .id _ _ | .class_ _ _ | .attribute _ _ _ _ _ | .pseudoElement _ _ _
  | .nth _ _ | .percentage _ _ => rfl
  | .pseudoClass n a s => by simp only [nSimple, nOptList_comp a, gSpan_comp]
theorem nSimples_comp : ∀ s, nSimples m (nSimples k s) = nSimples (m.comp k) s
  | [] => rfl
  | s :: ss => by simp only [nSimples, nSimple_comp s, nSimples_comp ss]
theorem nRelative_comp : ∀ s, nRelative m (nRelative k s) = nRelative (m.comp k) s
  | ⟨c, ss, s⟩ => by simp only [nRelative, nSimples_comp ss, gSpan_comp]
theorem nRelatives_comp : ∀ s, nRelatives m (nRelatives k s) = nRelatives (m.comp k) s
  | [] => rfl
  | s :: ss => by simp only [nRelatives, nRelative_comp s, nRelatives_comp ss]
theorem nComplex_comp : ∀ s, nComplex m (nComplex k s) = nComplex (m.comp k) s
  | ⟨rs, _⟩ => by simp only [nComplex, nRelatives_comp rs]
theorem nComplexes_comp : ∀ s, nComplexes m (nComplexes k s) = nComplexes (m.comp k) s
  | [] => rfl
  | s :: ss => by simp only [nComplexes, nComplex_comp s, nComplexes_comp ss]
theorem nList_comp : ∀ s, nList m (nList k s) = nList (m.comp k) s
  | ⟨cs, _⟩ => by simp only [nList, nComplexes_comp cs, gSpan_comp]
theorem nOptList_comp : ∀ s, nOptList m (nOptList k s) = nOptList (m.comp k) s
  | none => rfl
  | some l => by simp only [nOptList, nList_comp l]
end

mutual
theorem nNode_comp : ∀ s, nNode m (nNode k s) = nNode (m.comp k) s
  | .rule ⟨l, b, s⟩ => by simp only [nNode, nList_comp, nNodes_comp b, gSpan_comp]
  | .atRule ⟨_, _, b, _⟩ => by simp only [nNode, nOptNodes_comp b]
  | .declaration _ => rfl
theorem nNodes_comp : ∀ s, nNodes m (nNodes k s) = nNodes (m.comp k) s
  | [] => rfl
  | s :: ss => by simp only [nNodes, nNode_comp s, nNodes_comp ss]
theorem nOptNodes_comp : ∀ s, nOptNodes m (nOptNodes k s) = nOptNodes (m.comp k) s
  | none => rfl
  | some b => by simp only [nOptNodes, nNodes_comp b]
end

theorem nSheet_comp (s : StyleSheet) : nSheet m (nSheet k s) = nSheet (m.comp k) s := by
  simp only [nSheet, nNodes_comp]

theorem nStyle_comp (s : Style) : nStyle m (nStyle k s) = nStyle (m.comp k) s := by
  simp only [nStyle, nSheet_comp, gSpan_comp, List.map_map, gStatic_comp]

end

end SvelteSyntax.Pkg00Front16
