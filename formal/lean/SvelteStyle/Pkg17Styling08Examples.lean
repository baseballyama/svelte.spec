/-
  Annex D.8 (SvelteStyle), work package 17-styling-08: examples. They show that the hypotheses of the
  theorems of `Pkg17Styling08Scope`, `Pkg17Styling08Where` and `Pkg17Styling08Sheet` can hold, and
  which selectors are outside of them.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling08Command

namespace SvelteStyle.Pkg17Styling08.Examples

open SvelteStyle SvelteStyle.Pkg17Styling08

/-- A complex selector with one compound selector (sec-style-sheet-abstract-syntax). -/
def one (ci ri : Nat) (l : List Simple) : Cx := ⟨ci, [⟨ri, none, l⟩]⟩

/-- `div p .a`, all scoped (css.scope.specificity). -/
def cDesc : Cx := ⟨1, [⟨1, none, [.type "div" none]⟩, ⟨2, some .desc, [.type "p" none]⟩,
  ⟨3, some .desc, [.cls "a"]⟩]⟩

/-- `p:is(.a, #u):not(.b .c)`, with `#u` unused (css.scope.specificity-is). -/
def cIs : Cx := one 1 1 [.type "p" none, .pc "is" (some [one 2 2 [.cls "a"], one 3 3 [.id "u"]]),
  .pc "not" (some [⟨4, [⟨4, none, [.cls "b"]⟩, ⟨5, some .desc, [.cls "c"]⟩]⟩])]

/-- `:is(p, .a)` (css.scope.specificity-is). -/
def cLone : Cx := one 1 1 [.pc "is" (some [one 2 2 [.type "p" none], one 3 3 [.cls "a"]])]

/-- `:where(#u p)` (css.scope.where). -/
def cWhere : Cx := one 1 1 [.pc "where" (some [⟨2, [⟨2, none, [.id "u"]⟩, ⟨3, some .desc, [.type "p" none]⟩]⟩])]

/-- `:root:has(p) p` (css.global.root). -/
def cRoot : Cx := ⟨1, [⟨1, none, [.pc "root" none, .pc "has" (some [one 2 2 [.type "p" none]])]⟩,
  ⟨3, some .desc, [.type "p" none]⟩]⟩

/-- `:is(p) :is(.a)` (css.scope.specificity-is). -/
def cTwice : Cx := ⟨1, [⟨1, none, [.pc "is" (some [one 2 2 [.type "p" none]])]⟩,
  ⟨3, some .desc, [.pc "is" (some [one 4 4 [.cls "a"]])]⟩]⟩

/-- The CSS text of an effective selector of a rule without a parent rule (sec-effective-selector). -/
def eff (D sc : List Nat) (c : Cx) : String := (effCx none D sc false c).text "S"

-- The hypotheses of `scope_specificity` (css.scope.specificity).
example : wfCx [] cDesc = true ∧ scopedAsClass [1, 2, 3] cDesc.rels = true := by decide
#guard eff [] [1, 2, 3] cDesc == "div.S p:where(.S) .a:where(.S)"
#guard effSpc (effCx none [] [1, 2, 3] false cDesc) == ⟨0, 2, 2⟩ && written none [] cDesc == ⟨0, 1, 2⟩

-- With arguments in `:is(...)` and `:not(...)`, and an unused argument (css.scope.specificity-is).
example : wfCx [3] cIs = true ∧ scopedAsClass [1, 2, 4, 5] cIs.rels = true := by decide
#guard eff [3] [1, 2, 4, 5] cIs == "p.S:is(.a:where(.S)):not(.b:where(.S) .c:where(.S))"
#guard effSpc (effCx none [3] [1, 2, 4, 5] false cIs) == ⟨0, 4, 1⟩ && written none [3] cIs == ⟨0, 3, 1⟩
-- The unused argument decides the specificity of the selector if it is not removed.
#guard written none [] cIs == ⟨1, 2, 1⟩

/-- The hypotheses of `scope_specificity_is` hold for `:is(p, .a)`, whose effective selector
    `:is(p.S, .a.S)` gains (0,1,0) (css.scope.specificity-is). -/
example : effSpc (effCx none [] [1, 2, 3] false cLone) = (written none [] cLone).add ⟨0, 1, 0⟩ :=
  scope_specificity_is none [] [1, 2, 3] 1 [] [] 1 none [] [] "is" _ (Or.inl rfl) (by decide)
    (by simp) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
#guard eff [] [1, 2, 3] cLone == ":is(p.S, .a.S)"

-- `:where(...)`: the arguments are scoped, the specificity is zero (css.scope.where).
example : wfCx [] cWhere = true ∧ outRels [1, 2, 3] cWhere.rels = false := by decide
#guard eff [] [1, 2, 3] cWhere == ":where(#u.S p:where(.S))"
#guard effSpc (effCx none [] [1, 2, 3] false cWhere) == ⟨0, 0, 0⟩
example : (∀ c ∈ [(⟨2, [⟨2, none, [.id "u"]⟩, ⟨3, some .desc, [.type "p" none]⟩]⟩ : Cx)],
    ∀ r ∈ c.rels, r.scopeFrag = true) ∧
    needsScopeFix [1, 2, 3] ⟨2, none, [.id "u"]⟩ = true := by decide

-- `:root:has(p) p`: `.S` occurs only inside `:where(...)` (css.scope.specificity, css.global.root).
example : wfCx [] cRoot = true ∧ bRels [] (scopeCxFix [1, 2, 3] false false cRoot).rels = 0 := by
  decide
#guard eff [] [1, 2, 3] cRoot == ":root:has(p:where(.S)) p:where(.S)"
#guard effSpc (effCx none [] [1, 2, 3] false cRoot) == written none [] cRoot

/-- With two relative selectors that consist only of `:is(...)`, the algorithm of
    sec-scopecomplexselector (and svelte 5.59.2) adds the class selector `.S` in both, so the
    specificity increases by (0,2,0) and not by (0,1,0): step 4 restores the state after each
    argument. The sentence of css.scope.specificity-is that the (0,1,0) is counted once for the whole
    complex selector does not hold here (sec-scopeselectorlist). -/
theorem twice_gains_two :
    effSpc (effCx none [] [1, 2, 3, 4] false cTwice) = (written none [] cTwice).add ⟨0, 2, 0⟩ := by
  decide
#guard eff [] [1, 2, 3, 4] cTwice == ":is(p.S) :is(.a.S)"

-- The hypothesis of `scoped_arguments_specificity`: `(p, :global(.x))`.
example : wfList [] [one 2 2 [.type "p" none], one 3 3 [.pc "global" (some [one 4 4 [.cls "x"]])]] = true ∧
    ∀ c ∈ [one 2 2 [.type "p" none], one 3 3 [.pc "global" (some [one 4 4 [.cls "x"]])]],
      ([] : List Nat).contains c.id = false →
        scopedAsClass [2, 3] c.rels = true ∨ outRels [2, 3] c.rels = false := by decide

/-! ## Style sheets -/

/-- `div { p { .a { } :global.a { } } }`, everything used and scoped
    (css.scope.specificity-nested). -/
def sheetNest : List Item :=
  [.rule [one 1 1 [.type "div" none]]
    [.rule [one 2 2 [.type "p" none]]
      [.rule [one 3 3 [.cls "a"]] [], .rule [one 4 4 [.pc "global" none, .cls "a"]] []]]]

/-- `:global(.x) { p { } @media print { &:hover { } } }`, everything used
    (css.global.nested-rules). -/
def sheetGlobal : List Item :=
  [.rule [one 1 1 [.pc "global" (some [one 9 9 [.cls "x"]])]]
    [.rule [one 2 2 [.type "p" none]] [],
     .at "media" "print" (some [.rule [one 3 3 [.nest, .pc "hover" none]] []])]]

/-- The marks of the two examples (sec-prunestylesheet). -/
def marks : Marks := { rels := [1, 2, 3, 4], used := [1, 2, 3, 4, 9] }

-- The hypotheses of `local_rule_specificity` and `nested_specificity`.
example : wfItems marks.used sheetNest = true ∧
    hasLocal (envOf sheetNest) [one 1 1 [.type "div" none]] = true ∧
    isLoneGlobal [one 1 1 [.type "div" none]] = false := by
  refine ⟨by simp +decide [sheetNest, wfItems], ?_, by decide⟩
  simp +decide [sheetNest, hasLocal, envOf, afterBlockItems, one, Rel.isGlobal, selsGlobal,
    Env.globalLike, Rel.globalLikeOwn, Simple.isPseudo, Simple.isPC]
#guard (effectiveU sheetNest marks).map (fun r => r.sel.map effSpc) ==
  [[⟨0, 1, 1⟩], [⟨0, 1, 2⟩], [⟨0, 2, 2⟩], [⟨0, 2, 2⟩]]

-- The hypotheses of `global_nested_specificity`.
example : hasLocal (envOf sheetGlobal) [one 1 1 [.pc "global" (some [one 9 9 [.cls "x"]])]] = false ∧
    isGlobalBlockRule [one 1 1 [.pc "global" (some [one 9 9 [.cls "x"]])]] = false ∧
    scopedAsClass marks.rels (one 2 2 [.type "p" none]).rels = true ∧
    wfItems marks.used sheetGlobal = true := by
  refine ⟨by decide, by decide,
    by decide, ?_⟩
  simp +decide [sheetGlobal, wfItems]
#guard (effectiveU sheetGlobal marks).map (fun r => (r.sel.map (Cx.text "S"), r.sel.map effSpc)) ==
  [([".x"], [⟨0, 1, 0⟩]), ([":is(.x) p.S"], [⟨0, 2, 1⟩]), ([":is(.x):hover"], [⟨0, 2, 0⟩])]

-- The hypothesis of `effectiveU_eq`.
example : argsUsed marks.used sheetNest = true ∧ argsUsed marks.used sheetGlobal = true := by
  constructor <;> simp +decide [sheetNest, sheetGlobal, argsUsed]

/-! ## Style sheets with a template -/

/-- `<div class="x"><p><span></span></p></div>` (sec-css-analysis-template). -/
def tpl : List Node := [.el 1 "div" [.attr "class" (.text "x")] [.el 2 "p" [] [.el 3 "span" [] []]]]

/-- The hypothesis of `global_nested_scoped` and `where_args_scoped` on ApplySelector for some
    element of `tpl`, with the fuel of the executable (sec-applyselector). -/
def mightMatch (sheet : List Item) (rc : RCtx) (ms : List Rel) : Bool :=
  (elements tpl).any fun e =>
    (applySelectorP Integ.slotP (envOf sheet) defaultFuel ms rc e .bwd 0 ms.length).1

/-- `:global(.x) { @media print { :global(.x) { p > span { } } } }`
    (css.global.nested-rules). -/
def sheetDeep : List Item :=
  [.rule [one 1 1 [.pc "global" (some [one 9 9 [.cls "x"]])]]
    [.at "media" "print" (some [.rule [one 2 2 [.pc "global" (some [one 8 8 [.cls "x"]])]]
      [.rule [cDeep] [.decl "color" "red"]]])]]
where
  /-- `p > span` (css.global.nested-rules). -/
  cDeep : Cx := ⟨3, [⟨3, none, [.type "p" none]⟩, ⟨4, some .child, [.type "span" none]⟩]⟩

-- The hypotheses of `global_nested_scoped`, and its conclusion.
#guard synItems sheetDeep && sheetErrors sheetDeep == []
#guard combsOk sheetDeep.cDeep.rels && sheetDeep.cDeep.rels.all plainRel
#guard mightMatch sheetDeep [[sheetDeep.cDeep], [one 2 2 [.pc "global" (some [one 8 8 [.cls "x"]])]],
    [one 1 1 [.pc "global" (some [one 9 9 [.cls "x"]])]]]
  (matchingSelectors (envOf sheetDeep) [[], [], []] sheetDeep.cDeep)
example (sheet : List Item) (rc : RCtx) (h : (envOf sheet).afterBlock = []) :
    Ordinary (envOf sheet) rc 1 ⟨3, none, [.type "p" none]⟩ :=
  ordinary_named _ _ _ _ (List.mem_singleton.mpr rfl) rfl (by simp) (by decide)
    (by simp [Env.globalLike, h, Rel.globalLikeOwn, Simple.isPseudo, Simple.isPC]) (by decide)
#guard ((effectiveU sheetDeep (Integ.pruneSlot sheetDeep tpl)).map
    (fun r => (r.sel.map (Cx.text "S"), r.sel.map effSpc))).getLast? ==
  some ([":is(:is(.x) .x) p.S > span:where(.S)"], [⟨0, 3, 2⟩])

/-- `:global(.x) { & em { } }` (css.analysis.nesting-global-parent). -/
def sheetUnmatched : List Item :=
  [.rule [one 1 1 [.pc "global" (some [one 9 9 [.cls "x"]])]]
    [.rule [⟨2, [⟨2, none, [.nest]⟩, ⟨3, some .desc, [.type "em" none]⟩]⟩] [.decl "color" "red"]]]

-- No element of `tpl` might match `& em`, but the selector is used (IsNestedInGlobalParent), so it
-- stays in the effective style sheet with nothing scoped: it applies to every `em` in an element
-- with class `x`, and the (0,1,0) is not added. The sentence of css.global.nested-rules does not
-- name this case; `global_nested_scoped` excludes it by its hypothesis on ApplySelector.
#guard sheetErrors sheetUnmatched == []
#guard ((effectiveU sheetUnmatched (Integ.pruneSlot sheetUnmatched tpl)).map
    (fun r => (r.sel.map (Cx.text "S"), r.sel.map effSpc))).getLast? ==
  some ([":is(.x) em"], [⟨0, 1, 1⟩])

/-- `:where(#u p, span)` (css.scope.where). -/
def sheetWhere : List Item :=
  [.rule [one 1 1 [.pc "where" (some [⟨2, [⟨2, none, [.id "u"]⟩, ⟨3, some .desc, [.type "p" none]⟩]⟩,
    one 4 4 [.type "span" none]])]] []]

-- The hypotheses of `where_args_scoped`: the first argument has two relative selectors, the second one
-- might match the `span`; and its conclusion.
#guard synItems sheetWhere && sheetErrors sheetWhere == []
#guard mightMatch sheetWhere [[]] (truncate (envOf sheetWhere) (one 4 4 [.type "span" none]))
#guard (effectiveU sheetWhere (Integ.pruneSlot sheetWhere tpl)).map
    (fun r => (r.sel.map (Cx.text "S"), r.sel.map effSpc)) ==
  [([":where(#u.S p:where(.S), span.S)"], [⟨0, 0, 0⟩])]

-- `p:is(:global(.x) :global .y)` has no early error: the condition on bare `:global` in arguments is
-- only on the first relative selector.
#guard sheetErrors [.rule [one 1 1 [.type "p" none, .pc "is" (some [⟨2, [⟨2, none,
    [.pc "global" (some [one 9 9 [.cls "x"]])]⟩, ⟨3, some .desc, [.pc "global" none]⟩,
    ⟨4, some .desc, [.cls "y"]⟩]⟩])]] []] == []

end SvelteStyle.Pkg17Styling08.Examples
