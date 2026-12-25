/-
  Annex D.8 (SvelteStyle), work package 17-styling-01: css.analysis.escapes, the names of selectors
  are compared by the value of their identifier.

  `ofSheet` is the style sheet of the analysis of chapter 17 (`Item`) for the style sheet that
  SvelteSyntax constructs from the source text (`Full.sheetOf`): the two models had no connection.
  The theorems start from a parse tree of a selector in the source text and say what the analysis
  compares: the value of the identifier (`SvelteSyntax.Pkg17Styling01.Spells`), however it is
  written.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteSyntax.Pkg17Styling01Escapes
import SvelteStyle.FullEscapes
import SvelteStyle.FullAnalysis

namespace SvelteStyle.Pkg17Styling01

open SvelteStyle SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Pkg17Styling01
open SvelteSyntax.Pkg00Front01 (WsRun)

/-! ## From the abstract syntax to the analysis -/

/-- The combinators of the two models (sec-style-sheet-abstract-syntax). -/
def ofComb : CssCombinator → Comb
  | .descendant => .desc
  | .child => .child
  | .nextSibling => .next
  | .subsequentSibling => .sub
  | .column => .column

/-- The matchers of the two models (sec-style-sheet-syntax-selectors). -/
def ofMatcher : CssAttributeMatcher → Matcher
  | .equals => .eq
  | .includes => .incl
  | .dashMatch => .dash
  | .prefixMatch => .pre
  | .suffixMatch => .suf
  | .substringMatch => .sub

mutual

/-- A simple selector of the abstract syntax, as the analysis takes it
    (sec-style-sheet-abstract-syntax): the names are those of the abstract syntax, the values of
    their identifiers; the value of an attribute selector is given with its escapes replaced
    (`cssUnescape`, css.analysis.attribute-value-escapes). -/
def ofSimple : CssSimpleSelector → Simple
  | .nesting _ => .nest
  | .type n ns _ => .type n ns
  | .id n _ => .id n
  | .class_ n _ => .cls n
  | .attribute n m v f _ => .attr n (m.map ofMatcher) (v.map cssUnescape) f
  | .pseudoClass n a _ => .pc n (ofArgs a)
  | .pseudoElement n a _ => .pe n (ofArgs a)
  | .nth t _ => .nth t
  | .percentage t _ => .pct t

/-- The arguments of a pseudo-class or pseudo-element (sec-style-sheet-abstract-syntax). -/
def ofArgs : Option CssSelectorList → Option (List Cx)
  | none => none
  | some ⟨cs, _⟩ => some (ofComplexes cs)

/-- Complex selectors, each identified by its position in the source text
    (sec-style-sheet-abstract-syntax). -/
def ofComplexes : List CssComplexSelector → List Cx
  | [] => []
  | ⟨rs, sp⟩ :: cs => ⟨sp.start, ofRelatives rs⟩ :: ofComplexes cs

/-- Relative selectors, each identified by its position in the source text
    (sec-style-sheet-abstract-syntax). -/
def ofRelatives : List CssRelativeSelector → List Rel
  | [] => []
  | ⟨c, ss, sp⟩ :: rs => ⟨sp.start, c.map ofComb, ofSimples ss⟩ :: ofRelatives rs

/-- Compound selectors (sec-style-sheet-abstract-syntax). -/
def ofSimples : List CssSimpleSelector → List Simple
  | [] => []
  | s :: ss => ofSimple s :: ofSimples ss

end

mutual

/-- An item of a style sheet or of a block (sec-style-sheet-abstract-syntax). -/
def ofNode : CssNode → Item
  | .rule ⟨sl, b, _⟩ => .rule (ofComplexes sl.selectors) (ofNodes b)
  | .atRule ⟨n, p, none, _⟩ => .at n p none
  | .atRule ⟨n, p, some b, _⟩ => .at n p (some (ofNodes b))
  | .declaration d => .decl d.property d.value

/-- The items of a style sheet or of a block (sec-style-sheet-abstract-syntax). -/
def ofNodes : List CssNode → List Item
  | [] => []
  | n :: ns => ofNode n :: ofNodes ns

end

/-- **The style sheet of the analysis** for a style sheet of the abstract syntax
    (sec-style-sheet-abstract-syntax, sec-prunestylesheet). -/
def ofSheet (s : StyleSheet) : List Item := ofNodes s.children

/-! ## What the analysis compares -/

/-- Whether the simple selector `s`, alone in its compound selector, might match the element `e`
    (step 2 of sec-relativeselectormightapplytonode), with any of the versions `P` of the analysis,
    among them the one that the executable runs (`AParams.fixZWith`). -/
def mightMatch (P : AParams) (env : Env) (fuel : Nat) (r : Rel) (rc : RCtx) (e : TRef) (dir : Dir) (s : Simple) : Bool :=
  (simplesApplyP P env (fuel + 1) r rc e dir [s]).1

theorem simplesApply_nil (P : AParams) (env : Env) (fuel : Nat) (r : Rel) (rc : RCtx) (e : TRef) (dir : Dir) :
    simplesApplyP P env fuel r rc e dir [] = (true, {}) := by
  cases fuel <;> simp [simplesApplyP]

section
variable {X : Ext} (C : Build.Ctx) {i j : Nat} {Γ Γ' : SvelteSyntax.Env} {t : PNode} {v : List Nat}
  (P : AParams) (env : Env) (fuel : Nat) (r : Rel) (rc : RCtx) (e : TRef) (dir : Dir)

/-- **Class names are compared by value** (css.analysis.escapes), for every text, every way to write
    the class and every element: the class that AttributeMightMatch looks for is the value of the
    identifier after the `.`. -/
theorem class_by_value (h : MatchT grammar C.S X (.ref NT.CssClassSelector) i Γ (some (j, Γ', [t]))) (hc : Full.OkC t)
    (hv : Spells (C.cps (i + 1) j) v) :
    mightMatch P env fuel r rc e dir (ofSimple (Full.simpleAltOf C t hc)) =
      ammP P.pav "class" (some (cpsToString v)) (some .incl) false e.node.attrs := by
  rw [class_name C h hc hv]
  simp only [ofSimple, mightMatch, simplesApplyP, simplesApply_nil]
  split <;> simp_all

/-- **Id names are compared by value** (css.analysis.escapes), as `class_by_value`. -/
theorem id_by_value (h : MatchT grammar C.S X (.ref NT.CssIdSelector) i Γ (some (j, Γ', [t]))) (hc : Full.OkC t)
    (hv : Spells (C.cps (i + 1) j) v) :
    mightMatch P env fuel r rc e dir (ofSimple (Full.simpleAltOf C t hc)) =
      ammP P.pav "id" (some (cpsToString v)) (some .eq) false e.node.attrs := by
  rw [id_name C h hc hv]
  simp only [ofSimple, mightMatch, simplesApplyP, simplesApply_nil]
  split <;> simp_all

/-- **Type names are compared by value** (css.analysis.escapes): the element's name is compared with
    the value of the identifier. -/
theorem type_by_value {k : Nat} (h : MatchT grammar C.S X (.ref NT.CssTypeSelector) i Γ (some (j, Γ', [t])))
    (hc : Full.OkC t) (hk : run C.S (.ref NT.CssIdentifier) i = some k) (hns : C.S[k]? ≠ some 124)
    (hv : Spells (C.cps i k) v) :
    mightMatch P env fuel r rc e dir (ofSimple (Full.simpleAltOf C t hc)) =
      (cpsToString v == "*" || e.isDyn || e.tagIs (cpsToString v)) := by
  rw [type_name C h hc hk hns hv]
  simp only [ofSimple, mightMatch, simplesApplyP, simplesApply_nil]
  split <;> simp_all

/-- **Type names after a namespace prefix are compared by value** (css.analysis.escapes): for
    `ns|name`, as `type_by_value`; the prefix is not compared. -/
theorem type_ns_by_value {k : Nat} {w : List Nat} (h : MatchT grammar C.S X (.ref NT.CssTypeSelector) i Γ (some (j, Γ', [t])))
    (hc : Full.OkC t) (hk : run C.S (.ref NT.CssIdentifier) i = some k) (hns : C.S[k]? = some 124)
    (hst : C.S[k + 1]? ≠ some 42) (hw : Spells (C.cps i k) w) (hv : Spells (C.cps (k + 1) j) v) :
    mightMatch P env fuel r rc e dir (ofSimple (Full.simpleAltOf C t hc)) =
      (cpsToString v == "*" || e.isDyn || e.tagIs (cpsToString v)) := by
  rw [type_name_ns C h hc hk hns hst hw hv]
  simp only [ofSimple, mightMatch, simplesApplyP, simplesApply_nil]
  split <;> simp_all

/-- Type names after `*|` are compared by value (css.analysis.escapes): as `type_ns_by_value`. -/
theorem any_ns_by_value (h : MatchT grammar C.S X (.ref NT.CssUniversalSelector) i Γ (some (j, Γ', [t])))
    (hc : Full.OkC t) (hns : C.S[i + 1]? = some 124) (hst : C.S[i + 2]? ≠ some 42) (hv : Spells (C.cps (i + 2) j) v) :
    mightMatch P env fuel r rc e dir (ofSimple (Full.simpleAltOf C t hc)) =
      (cpsToString v == "*" || e.isDyn || e.tagIs (cpsToString v)) := by
  rw [any_ns_name C h hc hns hst hv]
  simp only [ofSimple, mightMatch, simplesApplyP, simplesApply_nil]
  split <;> simp_all

/-- **Attribute names are compared by value** (css.analysis.escapes): AttributeMightMatch takes the
    value of the identifier after the `[` as the name of the attribute. -/
theorem attribute_by_value {a b : Nat} (h : MatchT grammar C.S X (.ref NT.CssAttributeSelector) i Γ (some (j, Γ', [t])))
    (hc : Full.OkC t) (ha : WsRun C.S (i + 1) a) (hb : run C.S (.ref NT.CssIdentifier) a = some b)
    (hv : Spells (C.cps a b) v) :
    ∃ m val flags, ofSimple (Full.simpleAltOf C t hc) = .attr (cpsToString v) m val flags ∧
      mightMatch P env fuel r rc e dir (ofSimple (Full.simpleAltOf C t hc)) =
        (((e.tagIs "details" || e.tagIs "dialog") && ciEq (cpsToString v) "open") ||
          ammP P.pav (cpsToString v) val m (htmlAttrCi (cpsToString v) flags) e.node.attrs) := by
  obtain ⟨m, val, flags, hs⟩ := attribute_name C h hc ha hb hv
  rw [hs]
  refine ⟨m.map ofMatcher, val.map cssUnescape, flags, rfl, ?_⟩
  simp only [ofSimple, mightMatch, simplesApplyP, simplesApply_nil]
  split
  · simp_all
  · split <;> simp_all

/-- **The spelling of a name makes no difference** (css.analysis.escapes): two class selectors, in any
    two texts, whose identifiers have the same value are the same selector of the analysis, so
    PruneStyleSheet treats them alike. -/
theorem class_spelling {X' : Ext} (C' : Build.Ctx) {i' j' : Nat} {Δ Δ' : SvelteSyntax.Env} {t' : PNode}
    (h : MatchT grammar C.S X (.ref NT.CssClassSelector) i Γ (some (j, Γ', [t]))) (hc : Full.OkC t)
    (h' : MatchT grammar C'.S X' (.ref NT.CssClassSelector) i' Δ (some (j', Δ', [t']))) (hc' : Full.OkC t')
    (hv : Spells (C.cps (i + 1) j) v) (hv' : Spells (C'.cps (i' + 1) j') v) :
    ofSimple (Full.simpleAltOf C t hc) = ofSimple (Full.simpleAltOf C' t' hc') := by
  rw [class_name C h hc hv, class_name C' h' hc' hv']; rfl

end

/-! ## Elements with one static attribute -/

/-- For a static `class` attribute, a class selector might match exactly when its value is one of the
    classes (css.analysis.escapes): `.a\\:b` matches `class="a:b"`, `.\\63 ` matches `class="c"`. -/
theorem static_class (P : AParams) (v s : String) :
    ammP P.pav "class" (some v) (some .incl) false [.attr "class" (.text s)] = (wsSplit s).contains v := by
  have h : ciEq "class" "class" = true := by simp [ciEq]
  simp [ammP, ammListP, Attr.isSpread, h, testAttribute]

/-- For a static `id` attribute, an id selector might match exactly when its value is the id
    (css.analysis.escapes). -/
theorem static_id (P : AParams) (v s : String) :
    ammP P.pav "id" (some v) (some .eq) false [.attr "id" (.text s)] = (s == v) := by
  have h : ciEq "id" "id" = true := by simp [ciEq]
  simp [ammP, ammListP, Attr.isSpread, h, testAttribute]
  exact fun h => .inl h

/-- For one static attribute, a selector without a value might match exactly when its name, with
    escapes replaced, is the name of the attribute, ASCII case-insensitively
    (css.analysis.escapes): `[data\\-x]` matches an element with a `data-x` attribute. -/
theorem static_attribute (P : AParams) (n v s : String) (ci : Bool) :
    ammP P.pav v none none ci [.attr n (.text s)] = ciEq n v := by
  cases h : ciEq n v <;> simp [ammP, ammListP, Attr.isSpread, h]

end SvelteStyle.Pkg17Styling01
