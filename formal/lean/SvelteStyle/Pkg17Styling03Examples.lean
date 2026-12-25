/-
  Annex D.8 (SvelteStyle), work package 17-styling-03: for each condition of the early errors of style
  sheets (sec-style-early-errors-list) a style sheet that satisfies it and a similar one that does not,
  a style sheet that satisfies the hypothesis of `reports_nesting`, and a source text that satisfies
  those of `source_rejected`.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling03Source
import SvelteStyle.Pkg17Styling01Command

namespace SvelteStyle.Pkg17Styling03.Examples

open SvelteStyle SvelteCore

/-- The type selector `p`. -/
def p : Simple := .type "p" none
/-- The class selector `.x`. -/
def x : Simple := .cls "x"
/-- A bare `:global`. -/
def g : Simple := .pc "global" none
/-- A relative selector. -/
def r (sels : List Simple) (c : Option Comb := none) : Rel := ⟨0, c, sels⟩
/-- A complex selector. -/
def c (rels : List Rel) : Cx := ⟨0, rels⟩
/-- `:global(...)`. -/
def fn (a : List Cx) : Simple := .pc "global" (some a)
/-- A rule with an empty block. -/
def rule (sel : List Cx) (block : List Item := []) : Item := .rule sel block

/-- Computes the early errors of a given style sheet. -/
macro "errs" : tactic => `(tactic| simp [sheetErrors, itemsErrs, ruleErrs, cxsErrs, relsArgErrs, selsArgErrs,
  cxOwnErrs, globalSimpleErrs, bareGlobalErrs, firstBareGlobal, listMixed, isGlobalBlockRule, isLoneGlobal,
  nestException, cxsNestCount, relsNestCount, selsNestCount, Simple.nestCount, Rel.isGlobal, Rel.startsBlock,
  Rel.loneBare, Simple.isBareGlobal, Simple.isType, selsGlobal, selsUnscopedOrPE, Simple.isPE,
  Simple.unscopedPC, List.findIdx?_cons, List.zipIdx, rule, c, r, p, x, g, fn] <;> decide)

/-- `:global.x {}` and `p :global.x {}` (css.global-block.modifier-start). -/
example : ModifierStart [rule [c [r [g, x]]]] :=
  ⟨_, _, .here (List.mem_singleton.mpr rfl), _, List.mem_singleton.mpr rfl, _, _, rfl, ⟨_, rfl⟩, by decide⟩
#guard sheetErrors [rule [c [r [p], r [g, x] (some .desc)]]] == []

/-- `:global { p { &.x {} } }` is allowed and `:global { @media q { &.x {} } }` is not
    (css.global-block.nested-modifier-start). -/
example : NestedStart [rule [c [r [g]]] [.at "media" "q" (some [rule [c [r [.nest, x]]]])]] :=
  ⟨_, _, _, .rule (List.mem_singleton.mpr rfl) (.at (List.mem_singleton.mpr rfl) (.here (List.mem_singleton.mpr rfl))),
    ⟨_, rfl, _, rfl, rfl⟩, _, .here (i := 0) (j := 0) (k := 0) rfl rfl rfl⟩
#guard sheetErrors [rule [c [r [g]]] [rule [c [r [p]]] [rule [c [r [.nest, x]]]]]] == []

/-- `.x:global {}` and `p :global:global {}` (css.global-block.modifier). -/
example : Modifier [rule [c [r [x, g]]]] := (modifier _).mp (by errs)
#guard sheetErrors [rule [c [r [p], r [g, g] (some .desc)]]] == []

/-- `p > :global {}` and `p :global {}` (css.global-block.combinator). -/
example : BlockCombinator [rule [c [r [p], r [g] (some .child)]]] := (block_combinator _).mp (by errs)
#guard sheetErrors [rule [c [r [p], r [g] (some .desc)]]] == []

/-- `:global, :global .x {}` and `:global p, :global .x {}` (css.global-block.list). -/
example : LoneInList [rule [c [r [g]], c [r [g], r [x] (some .desc)]]] :=
  ⟨_, _, _, .here (List.mem_singleton.mpr rfl), by decide, _, List.mem_cons_self, _, rfl, rfl⟩
example : ¬ MixedList [rule [c [r [g]], c [r [g], r [x] (some .desc)]]] := by
  rintro ⟨_, _, _, h, _, d, hd, hno⟩
  cases h with
  | here h =>
    cases List.mem_singleton.mp h
    rcases List.mem_cons.mp hd with rfl | hd
    · exact hno _ List.mem_cons_self ⟨_, rfl⟩
    · cases List.mem_singleton.mp hd
      exact hno _ List.mem_cons_self ⟨_, rfl⟩
  | rule h h' => cases List.mem_singleton.mp h; cases h' <;> contradiction
  | «at» h _ => cases List.mem_singleton.mp h
#guard sheetErrors [rule [c [r [g], r [p] (some .desc)], c [r [g], r [x] (some .desc)]]] == []

/-- `.x, p :global {}` in both orders (css.global-block.list-mixed). -/
example : MixedList [rule [c [r [x]], c [r [p], r [g] (some .desc)]]] :=
  ⟨_, _, _, .here (List.mem_singleton.mpr rfl),
    ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, _, List.mem_cons_of_mem _ List.mem_cons_self, _, rfl⟩,
    _, List.mem_cons_self, by rintro _ h ⟨_, h'⟩; cases List.mem_singleton.mp h; cases h'⟩

/-- `:global { a: b }` and `p :global { a: b }` (css.global-block.declaration). -/
example : LoneDeclaration [rule [c [r [g]]] [.decl "a" "b"]] := (lone_declaration _).mp (by errs)
#guard sheetErrors [rule [c [r [p], r [g] (some .desc)]] [.decl "a" "b"]] == []

/-- `p:is(.x:has(p :global)) {}` and `p:is(:global(.x)) {}` (css.global-block.placement). -/
example : BlockPlacement [rule [c [r [p, .pc "is" (some [c [r [x, .pc "has" (some [c [r [p], r [g] (some .desc)]])]]])]]]] :=
  (block_placement _).mp (by errs)
#guard sheetErrors [rule [c [r [p, .pc "is" (some [c [r [fn [c [r [x]]]]]])]]]] == []

/-- `p :global(.x) p {}` and `p :global(.x) :global(p) {}` (css.global.placement). -/
example : GlobalPlacement [rule [c [r [p], r [fn [c [r [x]]]] (some .desc), r [p] (some .desc)]]] :=
  (global_placement _).mp (by errs)
#guard sheetErrors [rule [c [r [p], r [fn [c [r [x]]]] (some .desc), r [fn [c [r [p]]]] (some .desc)]]] == []

/-- `.x:global(p) {}` and `:global(p).x {}` (css.global.selector-list). -/
example : TypeNotFirst [rule [c [r [x, fn [c [r [p]]]]]]] := (global_selector_list _).mp (by errs)
#guard sheetErrors [rule [c [r [fn [c [r [p]]], x]]]] == []

/-- `:global(.x)p {}` and `:global(.x) p {}` (css.global.type-after). -/
example : TypeAfter [rule [c [r [fn [c [r [x]]], p]]]] := (type_after _).mp (by errs)
#guard sheetErrors [rule [c [r [fn [c [r [x]]]], r [p] (some .desc)]]] == []

/-- `:global(p, .x).x {}` and `:global(p, .x) {}` (css.global.selector). -/
example : SeveralArguments [rule [c [r [fn [c [r [p]], c [r [x]]], x]]]] := (global_selector _).mp (by errs)
#guard sheetErrors [rule [c [r [fn [c [r [p]], c [r [x]]]]]]] == []

/-- `:global(& &) {}` and `:global(&) p {}`: in the first, the second `&` is not the one that
    css.nesting.placement allows. -/
example : NestingPlacement [rule [c [r [fn [c [r [.nest], r [.nest] (some .desc)]]]]]] :=
  ⟨_, _, .here (List.mem_singleton.mpr rfl), [(0, 0, 0), (0, 1, 0)],
    .arg rfl rfl rfl (.here rfl rfl rfl), by rintro ⟨_, h⟩; simp at h⟩
#guard sheetErrors [rule [c [r [fn [c [r [.nest]]]], r [p] (some .desc)]]] == []

/-- `@media q { > p {} }` and `p { > p {} }` (css.selector.leading-combinator). -/
example : LeadingCombinator [.at "media" "q" (some [rule [c [r [p] (some .child)]]])] :=
  (leading_combinator _).mp (by errs)
#guard sheetErrors [rule [c [r [p]]] [rule [c [r [p] (some .child)]]]] == []

/-- The hypothesis of `reports_nesting` holds for the style sheet of `<style>& & {}</style>`, and the
    static semantics reports the error of css.nesting.placement for it. -/
def twice : StyleSheet :=
  { children := [.rule ⟨⟨[⟨[⟨none, [.nesting ⟨7, 8⟩], ⟨7, 8⟩⟩, ⟨some .descendant, [.nesting ⟨9, 10⟩], ⟨8, 10⟩⟩],
      ⟨7, 10⟩⟩], ⟨7, 10⟩⟩, [], ⟨7, 13⟩⟩],
    span := ⟨7, 13⟩ }
example : distinctNesting twice = true := by decide +kernel
example : NestingPlacement (Pkg17Styling01.ofSheet twice) :=
  (reports_nesting twice (by decide)).mp ⟨⟨7, 8⟩, by decide⟩

/-! ## A source text -/

/-- The construction for the component `<style>content</style>` (sec-style-element). -/
def ctxOf (content : String) : SvelteSyntax.Build.Ctx :=
  { S := (SvelteSyntax.Pkg17Styling01.styleSource (SvelteSyntax.stringToCps content)).toArray, ts := false, refs := {},
    topLevel := fun _ => [] }

/-- The early errors of the style sheets that are read from a source text. `noExt`, which `css-errors`
    uses, satisfies the hypothesis of `source_rejected` (`noExt_sound`). -/
def sourceErrors (content : String) : Option (List (List String)) :=
  (SvelteSyntax.Full.constructFull (ctxOf content) SvelteSyntax.Pkg17Styling01.noExt).map fun k =>
    k.styles.map fun s => sheetErrors (Pkg17Styling01.ofSheet s.sheet)

#guard sourceErrors ":global(& &) {}" == some [["css_nesting_selector_invalid_placement"]]
#guard sourceErrors ":global(&) p {} p { & {} }" == some [[]]

end SvelteStyle.Pkg17Styling03.Examples
