/-
  Annex D.8 (SvelteStyle): examples, checked when the library is built. The `#guard` checks
  evaluate the executable model (`prune`, `effective`, `cssRun`); the `example`s are kernel-checked
  proofs. The last section evaluates the counterexamples to the over-approximation claim of
  sec-css-selector-analysis that the analysis of chapter 17 (and the reference implementation)
  has, reported in sec-annex-d-style-not-proved.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Command
import SvelteStyle.Semantics
import SvelteStyle.PruneProofs

namespace SvelteStyle.Examples

open SvelteStyle

/-- A one-rule style sheet: the rule `c { color: red }` (sec-style-sheet-abstract-syntax). -/
def sheet1 (c : Cx) : List Item := [.rule [c] [.decl "color" "red"]]

/-- `c` is used by PruneStyleSheet against the template `t` (sec-prunestylesheet). -/
def usedIn (t : List Node) (c : Cx) : Bool := (prune (sheet1 c) t).used.contains c.id

/-- The effective selectors (scope `S`) of the one-rule style sheet (sec-effective-selector). -/
def eff (t : List Node) (c : Cx) : List String :=
  (effective (sheet1 c) (prune (sheet1 c) t)).map fun r => listText "S" r.sel

/-- A compound selector (sec-style-sheet-abstract-syntax). -/
def cmp (i : Nat) (cb : Option Comb) (ss : List Simple) : Rel := ⟨i, cb, ss⟩

/-- `<p class="b"></p>` (sec-css-analysis-template) -/
def pB : Node := .el 2 "p" [.attr "class" (.text "b")] []

/-- `<div><p class="b"></p></div>` (sec-css-analysis-template) -/
def divP : Node := .el 1 "div" [] [pB]

/-- The template `<div><p class="b"></p></div>` (sec-css-analysis-template). -/
def t1 : List Node := [divP]

-- `div > .b` is used and scoped; `span .b` is unused.
/-- `div > .b` (sec-prunestylesheet, sec-effective-selector). -/
def divB : Cx := ⟨1, [cmp 1 none [.type "div" none], cmp 2 (some .child) [.cls "b"]]⟩
#guard usedIn t1 divB
#guard eff t1 divB == ["div.S > .b:where(.S)"]
/-- `span .b` (sec-prunestylesheet, css.unused.warning). -/
def spanB : Cx := ⟨1, [cmp 1 none [.type "span" none], cmp 2 (some .desc) [.cls "b"]]⟩
#guard !usedIn t1 spanB
#guard eff t1 spanB == []

-- `:global(.x) .b` is used; the global relative selector is not scoped (css.global.fn-compound).
/-- `:global(.x) .b` (css.global.fn-compound). -/
def globB : Cx := ⟨1, [cmp 1 none [.pc "global" (some [⟨2, [cmp 3 none [.cls "x"]]⟩])],
  cmp 4 (some .desc) [.cls "b"]]⟩
#guard usedIn t1 globB
#guard eff t1 globB == [".x .b.S"]

-- `:global(span) p` is used whatever the template (`global_used` does not cover it: only its
-- first relative selector is global).
#guard usedIn [] ⟨1, [cmp 1 none [.pc "global" (some [⟨2, [cmp 3 none [.type "span" none]]⟩])]]⟩

-- `:is(span, div) > p` is used; `:not(.b)` is used (sec-relativeselectormightapply).
/-- `:is(span, div) > p` (sec-relativeselectormightapply, css.analysis.is-where). -/
def isP : Cx := ⟨1, [cmp 1 none [.pc "is" (some [⟨2, [cmp 3 none [.type "span" none]]⟩,
  ⟨4, [cmp 5 none [.type "div" none]]⟩])], cmp 6 (some .child) [.type "p" none]]⟩
#guard usedIn t1 isP
#guard usedIn t1 ⟨1, [cmp 1 none [.pc "not" (some [⟨2, [cmp 3 none [.cls "b"]]⟩])]]⟩

-- `div:has(> .b)` is used, `div:has(> span)` is not.
#guard usedIn t1 ⟨1, [cmp 1 none [.type "div" none,
  .pc "has" (some [⟨2, [cmp 3 (some .child) [.cls "b"]]⟩])]]⟩
#guard !usedIn t1 ⟨1, [cmp 1 none [.type "div" none,
  .pc "has" (some [⟨2, [cmp 3 (some .child) [.type "span" none]]⟩])]]⟩

-- Siblings across blocks: `{#if x}<i></i>{/if}<b></b>` with `i + b` is used.
/-- `{#if x}<i></i>{/if}<b></b>` (sec-possibleelementsiblings, css.analysis.sibling). -/
def tSib : List Node := [.cond [some [.el 1 "i" [] []], none] 0, .el 2 "b" [] []]
#guard usedIn tSib ⟨1, [cmp 1 none [.type "i" none], cmp 2 (some .next) [.type "b" none]]⟩
#guard !usedIn tSib ⟨1, [cmp 1 none [.type "b" none], cmp 2 (some .next) [.type "i" none]]⟩

-- The `css` subcommand on the first example.
#guard (cssRun { template := t1, sheet := sheet1 divB }).compress ==
  "{\"applied\":[{\"id\":1,\"props\":[],\"scoped\":true},{\"id\":2,\"props\":[\"color\"],\"scoped\":true}],\"effective\":[\"div.S > .b:where(.S)\"],\"scopedElements\":[1,2],\"scopedRelatives\":[1,2],\"used\":[1],\"warnings\":0}"

/-! ## Possible renders -/

/-- The oracle of a template without expressions (sec-annex-d-core-javascript). -/
def noJs : AttrOracle := ⟨fun _ _ => False⟩

/-- The element instance of `<p class="b">` in a render of `t1` (sec-annex-d-style-theorems). -/
def pInst : Tree TRef :=
  .mk ⟨"p", [("class", "b")], some ⟨pB, [⟨divP, 0, 0⟩, ⟨.root t1, 0, 0⟩]⟩, true⟩ []

/-- The element instance of `<div>` in a render of `t1` (sec-annex-d-style-theorems). -/
def divInst : Tree TRef := .mk ⟨"div", [], some ⟨divP, [⟨.root t1, 0, 0⟩]⟩, true⟩ [pInst]

/-- A possible render of `t1` (sec-annex-d-style-theorems). -/
theorem t1_renders : Renders noJs t1 [divInst] := by
  refine Rend.cons (Rend.el true ?_ ?_) Rend.nil
  · intro n w h
    simp at h
  · refine Rend.cons (Rend.el true ?_ Rend.nil) Rend.nil
    intro n w h
    by_cases hc : ciEq "class" n = true
    · simp [List.find?, hc] at h
      subst h
      exact ⟨.text "b", by simp [firstAttr, hc], rfl⟩
    · simp [List.find?, hc] at h

/-- The mount target that the render of `t1` is placed under (sec-annex-d-style-theorems). -/
def topI : Info TRef := { tag := "main", attrs := [] }

/-- The position of the element instance of `<p class="b">` in the document
    `<main><div><p class="b"></p></div></main>` (sec-annex-d-style-theorems). -/
def pPos : Pos TRef := ⟨pInst, [⟨divInst.info, [], []⟩, ⟨topI, [], []⟩]⟩

/-- `div > p` (sec-annex-d-style-theorems). -/
def divPSel : Cx := ⟨1, [cmp 1 none [.type "div" none], cmp 2 (some .child) [.type "p" none]]⟩

/-- All the hypotheses of `prune_sound` can be met together: `div > p` matches the element
    instance of `<p class="b">` in the render `divInst` of `t1`, both relative selectors matching
    element instances that bear the scope, so `prune_sound` shows that it is used, for every fuel
    and with or without the marking of `staticUsed`. (`div > .b` would do as well; its class test
    splits a string, which the kernel does not evaluate.) -/
example (fuel : Nat) (sx : Bool) : divPSel.id ∈ (prune (sheet1 divPSel) t1 fuel sx).used := by
  refine prune_sound noJs Opq.none t1 (sheet1 divPSel) [divPSel] [.decl "color" "red"]
    (by simp [sheet1]) divPSel (by simp) (by simp [divPSel, cmp]) ?hpl ?hab ?hT [divInst]
    t1_renders topI rfl rfl (fun _ q => q.info.bears) (fun _ _ q h => Or.inl h) pPos ?hp ?hm
    fuel sx
  case hpl =>
    intro i r h
    rcases i with _ | _ | i <;> simp [divPSel, cmp] at h <;> subst h <;> simp [Simple.plain]
  case hab =>
    intro r _
    simp [afterBlockItems, sheet1, divPSel, cmp, Rel.startsBlock, Simple.isBareGlobal]
  case hT =>
    intro x hx
    simp [elements, nodeElems, fragElems, t1, divP, pB] at hx
    rcases hx with rfl | rfl
    · exact ⟨rfl, fun n cs hm => by simp [Node.attrs] at hm⟩
    · exact ⟨rfl, fun n cs hm => by simp [Node.attrs] at hm⟩
  case hp =>
    simp [treePos, kidsPos, pPos, divInst, pInst, topI, Tree.info]
  case hm =>
    simp [matchesWith, divPSel, cmp, mRels_succ, mCmp_cons, mCmp_nil, mS, basicMatch, combCands,
      pPos, Pos.ancestors, ancestorsAux, Frame.parentTree, Pos.info, Tree.info, pInst, divInst, ciEq]

/-! ## Counterexamples to the over-approximation claim (sec-css-selector-analysis)

  Each template below has a render in which the selector matches an element instance of the
  component, so the effective selector applies; the analysis (as specified, and as the
  reference implementation does) reports it unused and removes it. -/

-- PossibleAttributeValues is unsound for `=`: `<p title="y {a ? 'x' : 'z'}">` renders
-- `title="y x"`, but `p[title="y x"]` is unused (only `~=` is handled per word).
/-- `<p title="y {a ? 'x' : 'z'}">` (sec-possibleattributevalues). -/
def tPav : List Node := [.el 1 "p" [.attr "title" (.chunks [.text "y ",
  .expr (.cond (.lit "x") (.lit "z")) "x"])] []]
#guard !usedIn tPav ⟨1, [cmp 1 none [.type "p" none, .attr "title" (some .eq) (some "y x") ""]]⟩
#guard ((treePos [] (documentOf tPav {})).filter (·.info.src.isSome)).any
  (matchCx Opq.none ⟨1, [cmp 1 none [.type "p" none, .attr "title" (some .eq) (some "y x") ""]]⟩)

-- css.analysis.attribute-case: the analysis compares `lang` case-insensitively, as HTML does, so
-- `<p lang="en">` with `p[lang="EN"]` is used, and the selector matches the element instance in a
-- browser (`basicMatch`). (The reference implementation uses another list and reports it unused,
-- sec-annex-f-css-attr-case.)
/-- `<p lang="en">` (css.analysis.attribute-case). -/
def tLang : List Node := [.el 1 "p" [.attr "lang" (.text "en")] []]
/-- `p[lang="EN"]` (css.analysis.attribute-case). -/
def langSel : Cx := ⟨1, [cmp 1 none [.type "p" none, .attr "lang" (some .eq) (some "EN") ""]]⟩
#guard usedIn tLang langSel
#guard ((treePos [] (documentOf tLang {})).filter (·.info.src.isSome)).any (matchCx Opq.none langSel)
#guard Simple.plain (.attr "lang" (some .eq) (some "EN") "")

/-! ## The marking of `staticUsed` (sec-prunestylesheet, css.unused.in-is)

  `<p>t</p>` with `:root:is(.a) p { ... }`: PruneStyleSheet as specified does not mark `.a` as
  used, so a `css_unused_selector` warning is required for it; the reference implementation,
  and the model by default, mark it and report nothing. -/

/-- `:root:is(.a) p` (sec-prunestylesheet, css.unused.in-is). -/
def rootIs : Cx := ⟨1, [cmp 1 none [.pc "root" none, .pc "is" (some [⟨3, [cmp 4 none [.cls "a"]]⟩])],
  cmp 2 (some .desc) [.type "p" none]]⟩
/-- `<p>t</p>` (sec-css-analysis-template). -/
def tP : List Node := [.el 1 "p" [] [.text]]
#guard (prune (sheet1 rootIs) tP).used.contains 1
#guard warnItems (prune (sheet1 rootIs) tP).used (sheet1 rootIs) == 0
#guard warnItems (prune (sheet1 rootIs) tP defaultFuel false).used (sheet1 rootIs) == 1

-- A boolean attribute renders as `disabled=""`, but `input[disabled=""]` is unused.
#guard !usedIn [.el 1 "input" [.attr "disabled" .none] []]
  ⟨1, [cmp 1 none [.type "input" none, .attr "disabled" (some .eq) (some "") ""]]⟩

-- Step c.ii of RelativeSelectorMightApply: `:global(.a .b) > .c` is unused against
-- `<div class="b"><p class="c"></p></div>`, while `:global(.a) .b > .c` is used.
/-- `<div class="b"><p class="c"></p></div>` (step 1.c.ii of sec-relativeselectormightapply). -/
def tGc : List Node := [.el 1 "div" [.attr "class" (.text "b")] [.el 2 "p" [.attr "class" (.text "c")] []]]
#guard !usedIn tGc ⟨1, [cmp 1 none [.pc "global" (some [⟨2, [cmp 3 none [.cls "a"],
  cmp 4 (some .desc) [.cls "b"]]⟩])], cmp 5 (some .child) [.cls "c"]]⟩
#guard usedIn tGc ⟨1, [cmp 1 none [.pc "global" (some [⟨2, [cmp 3 none [.cls "a"]]⟩])],
  cmp 4 (some .desc) [.cls "b"], cmp 5 (some .child) [.cls "c"]]⟩

-- A component may render its children twice: `<C><i></i></C>` with `i + i` is unused.
#guard !usedIn [.comp [.el 1 "i" [] []]]
  ⟨1, [cmp 1 none [.type "i" none], cmp 2 (some .next) [.type "i" none]]⟩

-- NestedSiblings skips a component inside a block: `{#if x}<C><i></i></C>{/if}<p></p>` with
-- `i + p` is unused.
#guard !usedIn [.cond [some [.comp [.el 1 "i" [] []]], none] 0, .el 2 "p" [] []]
  ⟨1, [cmp 1 none [.type "i" none], cmp 2 (some .next) [.type "p" none]]⟩

-- AncestorElements is transparent for components with `>`: `<div><C><p class="b"></p></C></div>`
-- with `:global(.a) > .b` is unused, although C may wrap its children in `<div class="a">`.
#guard !usedIn [.el 1 "div" [] [.comp [.el 2 "p" [.attr "class" (.text "b")] []]]]
  ⟨1, [cmp 1 none [.pc "global" (some [⟨2, [cmp 3 none [.cls "a"]]⟩])],
    cmp 4 (some .child) [.cls "b"]]⟩

-- `{@html ...}` may render siblings: `<div>{@html s}<p></p></div>` with `:global(.x) + p` is
-- used (css.analysis.sibling-html); with `.x + p` it is unused, because the content of the tag is
-- not scoped.
#guard !usedIn [.el 1 "div" [] [.html, .el 2 "p" [] []]]
  ⟨1, [cmp 1 none [.cls "x"], cmp 4 (some .next) [.type "p" none]]⟩
#guard usedIn [.el 1 "div" [] [.html, .el 2 "p" [] []]]
  ⟨1, [cmp 1 none [.pc "global" (some [⟨2, [cmp 3 none [.cls "x"]]⟩])],
    cmp 4 (some .next) [.type "p" none]]⟩

-- Gather step 3.a: `title={0 && "x"}` renders `title="0"`, but `p[title="0"]` is unused.
#guard !usedIn [.el 1 "p" [.attr "title" (.chunks [.expr (.and_ (.lit "0") (.lit "x")) "0"])] []]
  ⟨1, [cmp 1 none [.type "p" none, .attr "title" (some .eq) (some "0") ""]]⟩

end SvelteStyle.Examples
