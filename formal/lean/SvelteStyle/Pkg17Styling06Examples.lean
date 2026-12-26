/-
  Annex D.8 (SvelteStyle), work package 17-styling-06: examples (sec-annex-d-lean-checking). Each nontrivial
  hypothesis of the theorems is satisfied by an example, and what the theorems leave out is shown by one.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling06Command

namespace SvelteStyle.Pkg17Styling06.Examples

open SvelteStyle SvelteStyle.Pkg17Styling06
open SvelteStyle.Pkg17Styling05 (Distinct)
open SvelteStyle.Pkg17Styling08 (effectiveU rulesIn RuleAt)

/-- A type selector. -/
def ty (n : String) : Simple := .type n none
/-- A complex selector with one relative selector. -/
def one (i : Nat) (ss : List Simple) : Cx := ⟨i, [⟨i + 1, none, ss⟩]⟩
/-- A complex selector with two relative selectors. -/
def two (i : Nat) (a : List Simple) (k : Comb) (b : List Simple) : Cx := ⟨i, [⟨i + 1, none, a⟩, ⟨i + 2, some k, b⟩]⟩

/-- `{#snippet s()}<i>x</i><b></b>{/snippet}<div>{@render s()}</div><C><p></p>{@render s()}</C>{@html ...}`. -/
def t : List Node := [.snippet 1 "s" [.el 2 "i" [] [.text], .el 3 "b" [] []],
  .el 4 "div" [] [.wrap 5 .render [] [.snip 1]],
  .wrap 6 .comp [.el 7 "p" [] [], .wrap 8 .render [] [.snip 1]] [], .wrap 9 .html [] []]

/-- C shows `<em></em>` and its children in a `section`; the `{@html ...}` tag creates `<em></em>`; the page has two
    instances of the component, one of them after an element of its own. -/
def W : World where
  lays := [(5, [.snip 1]), (6, [.own "section" "" [.own "em" "" [], .kids]]), (8, [.snip 1]), (9, [.own "em" "" []])]
  page := [.own "i" "" [], .kids, .own "div" "" [.kids]]

/-- `div i, p + i, em, i + p { }`. -/
def sel : List Cx := [two 10 [ty "div"] .desc [ty "i"], two 20 [ty "p"] .next [ty "i"], one 30 [ty "em"], two 40 [ty "i"] .next [ty "p"]]
/-- The style sheet with this rule. -/
def sheet : List Item := [.rule sel [.decl "color" "red"]]

/-! The hypotheses of `used_iff`, `unused_reported`, `own_elements` and `rule_only_own` hold. -/

example : Top sheet sel [.decl "color" "red"] (two 10 [ty "div"] .desc [ty "i"]) where
  rule := by rw [sheet, rulesIn]; exact List.mem_cons_self
  mem := List.mem_cons_self
  plain := by
    refine ⟨by simp [two], fun i r hi => ?_⟩
    match i with
    | 0 => simp only [two, List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; exact ⟨by simp, rfl, rfl⟩
    | 1 => simp only [two, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; exact ⟨by simp, rfl, .inl rfl⟩
    | i + 2 => simp [two] at hi
  noBlock := by
    intro r _
    have h : afterBlockItems sheet = [] := by
      simp [afterBlockItems, sheet, sel, one, two, ty, Rel.startsBlock, Simple.isBareGlobal]
    rw [h]; rfl

example : NoNested sheet sel := by
  intro s hs
  simp [ctxs, sheet] at hs

example : NoArgs sel := by
  intro c hc
  simp only [sel, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl <;> simp [one, two, ty, Pkg17Styling08.argIdsRels, Pkg17Styling08.argIdsSels, Pkg17Styling08.argIdsS]

#guard decide (Distinct sheet) && decide (DistinctEls t)

/-- Attributes without expressions satisfy `AttrsHypG`, here for a template without attributes. -/
example (O : AttrOracle) : AttrsHypG possibleValuesFix O (elements t) := by
  have h : (elements t).all (fun e => e.node.attrs.isEmpty) = true := by decide
  intro x hx
  have := List.isEmpty_iff.mp (List.all_eq_true.mp h x hx)
  rw [this]
  exact ⟨rfl, fun n cs h => by simp at h⟩

/-- There is a page with two instances of the component (`Page`). -/
example (O : AttrOracle) : ∃ D, Page t O (marked sheet t) Other D := by
  have h : (pageOf W t (marked sheet t)).isSome = true := by decide
  exact ⟨_, page_ok (Option.some_get h).symm⟩

/-- The positions of the page of `W`. -/
def positions : List (Pos At) := match pageOf W t (marked sheet t) with | some D => treePos [] D | none => []

-- `own_elements`: `div i`, each part of it an element instance, matches one `i` in each instance of the component; the
-- rule, with `p + i`, applies to the `i` elements at both render sites in both instances
#guard ((positions.filter fun p => matchesWith Opq.none (fun _ q => q.info.src.isSome) (two 10 [ty "div"] .desc [ty "i"]) p).map
  fun p => (p.info.tag, p.info.bears)) == [("i", true), ("i", true)]
#guard ((positions.filter fun p => (effectiveU sheet (prune sheet t)).any fun r => r.sel.any fun k => matchCx Opq.none k p).map
  fun p => (p.info.tag, p.info.src.isSome)) == [("i", true), ("i", true), ("i", true), ("i", true)]
-- `unused_reported`: `em` matches elements of the page, but none of the template (css.analysis.child-component,
-- css.analysis.html-tag); `i + p` is reported because `p` stands before the render tag
#guard warnings sheet t == [30, 40]
#guard (positions.filter fun p => matchCx Opq.none (one 30 [ty "em"]) p).length == 4
#guard (subjects t).all fun e => ![ty "em"].all (fits possibleValuesFix e)
-- css.scope.only-own-elements: the `i` of the page itself does not bear the scope, although the component has an `i`
#guard ((positions.filter fun p => p.info.tag == "i").map (·.info.bears)) == [false, true, true, true, true]

/-- `needsR` holds for effective selectors (css.scope.only-own-elements), with the scope requirement itself or in
    `:where(...)`. -/
example : needsR (two 1 [ty "p"] .desc [ty "i", .scope]).rels = true := by decide
#guard (effectiveU sheet (prune sheet t)).all fun r => r.sel.all fun k => needsR k.rels

/-! ## Selectors of any shape and pages of any shape -/

/-- A check of `Unfit` for a list of elements that is computed. -/
def unfit (env : Env) (els : List At) (rc : RCtx) (c : Cx) : Bool :=
  ((matchingSelectors env rc c).any fun r => !Pkg17Styling05.isGlobalish env r && r.sels.all (!·.isBareGlobal) &&
    r.sels.any fun s => asks s && els.all fun e => !fits possibleValuesFix e s) &&
  ((matchingSelectors env rc c).drop 1).all fun r => r.comb.isSome && r.comb != some .column

theorem unfit_ok {env : Env} {els : List At} {rc : RCtx} {c : Cx} (h : unfit env els rc c = true) : Unfit env (fun e => e ∈ els) rc c := by
  unfold unfit at h
  rw [Bool.and_eq_true, List.any_eq_true, List.all_eq_true] at h
  obtain ⟨⟨r, hr, h1⟩, h2⟩ := h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.any_eq_true] at h1
  obtain ⟨⟨a, b⟩, s, hs, h3, h4⟩ := h1
  refine ⟨⟨r, hr, a, b, s, hs, h3, h4⟩, fun i q hq => ?_⟩
  have h5 := h2 q (List.mem_of_getElem? (i := i) (by rw [List.getElem?_drop, Nat.add_comm]; exact hq))
  rw [Bool.and_eq_true] at h5
  cases hc : q.comb with
  | none => rw [hc] at h5; simp at h5
  | some k => exact ⟨k, rfl, fun hk => by rw [hc, hk] at h5; exact absurd h5.2 (by decide)⟩

/-- `.card { &.x { } i { } }`: the rule has nested rules, which evaluate `.card` at other elements. -/
def emSel : List Cx := [one 10 [.cls "card"]]
/-- The block of the rule. -/
def emBlock : List Item := [.rule [one 20 [.nest, .cls "x"]] [], .rule [one 30 [ty "i"]] []]
/-- `.card { &.x { } i { } } section:has(i) { } i:is(em i, div i) { }`. -/
def deep : List Item := [.rule emSel emBlock, .rule [one 40 [ty "section", .pc "has" (some [one 50 [ty "i"]])]] [],
  .rule [one 60 [ty "i", .pc "is" (some [two 70 [ty "em"] .desc [ty "i"], two 80 [ty "div"] .desc [ty "i"]])]] []]

/-- The hypotheses of `absent_unused` hold for `.card`, which has nested rules, for `i` in it (`.card i`), and for
    `section:has(i)`: no element of the template has the class or the name. -/
example : Unfit (envOf deep false) (fun e => e ∈ elements t) [emSel] (one 10 [.cls "card"]) := by
  have h : envOf deep false = { staticMarks := false } := by
    simp [envOf, afterBlockItems, deep, emSel, emBlock, one, two, ty, Rel.startsBlock, Simple.isBareGlobal]
  rw [h]
  exact unfit_ok (by decide)
example : RuleAt [] deep [] emSel emBlock := .here (by rw [deep, rulesIn]; exact List.mem_cons_self)
example : RuleAt [] deep [emSel] [one 30 [ty "i"]] [] :=
  .nested (block := emBlock) (by rw [deep, rulesIn]; exact List.mem_cons_self) (by decide)
    (.here (by rw [emBlock, rulesIn, rulesIn]; exact List.mem_cons_of_mem _ List.mem_cons_self))
#guard unfit (envOf deep false) (elements t) [[one 30 [ty "i"]], emSel] (one 30 [ty "i"]) == false
#guard unfit (envOf deep false) (elements t) [[one 40 [ty "section", .pc "has" (some [one 50 [ty "i"]])]]]
  (one 40 [ty "section", .pc "has" (some [one 50 [ty "i"]])])
#guard decide (Distinct deep) && !isNestedInGlobalParent (one 10 [.cls "card"]) [emSel]
#guard warnings deep t == [10, 20, 30, 40]

/-- Two instances of the component side by side, and one in an element of the page: a page of `AnyPage`
    (`any_page_ok`) that `Page` leaves out. -/
def W2 : World := { W with page := [.kids, .kids, .own "div" "" [.kids]] }
example : ∃ D, AnyPage t (marked sheet t) Other D := by
  have h : (anyPageOf W2 t (marked sheet t)).isSome = true := by decide
  exact ⟨_, any_page_ok (Option.some_get h).symm⟩
#guard (pageOf W2 t (marked sheet t)).isNone
-- `any_page_bears`: the same elements bear the scope in each of the three instances
#guard match anyPageOf W2 t (marked sheet t) with
  | some D => (((treePos [] D).filter fun p => p.info.tag == "i").map (·.info.bears)) == List.replicate 6 true
  | none => false

/-! ## css.analysis.snippet, css.nested-style.element -/

/-- A snippet that nothing renders is in the template, and so is a `style` element inside it. -/
def lone : List Node := [.snippet 1 "s" [.el 2 "style" [] []]]
example : InT lone ⟨.snippet 1 "s" [.el 2 "style" [] []], [⟨.root lone, 0, 0⟩]⟩ := .kid .self rfl rfl
example : InT lone ⟨.el 2 "style" [] [], [⟨.snippet 1 "s" [.el 2 "style" [] []], 0, 0⟩, ⟨.root lone, 0, 0⟩]⟩ :=
  .kid (.kid .self rfl rfl) rfl rfl
#guard warnings [.rule [one 10 [ty "style"], one 20 [ty "i"]] []] lone == [20]

/-! ## css.analysis.svelte-head -/

/-- A check of `HeadApart` that is computed. -/
def headApart (t : List Node) : Bool := (allNodes t).all fun a =>
  (match a.node with | .head _ => a.ctx.length == 1 | _ => true) &&
  (!inHead a.ctx || ((match a.node with | .snippet .. => false | _ => true) && (mayRender t a.node).isEmpty))

theorem headApart_ok {t : List Node} (h : headApart t = true) : HeadApart t := by
  unfold headApart at h
  rw [List.all_eq_true] at h
  constructor
  · intro k c hc
    have h1 := h _ ((allNodes_iff t _).mpr hc)
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    obtain ⟨f, rfl⟩ := List.length_eq_one_iff.mp h1.1
    obtain ⟨h2, ns, h3, _⟩ := hc.owner
    have h4 : f.owner = .root t := by
      unfold InT at h2
      generalize hb : (⟨f.owner, []⟩ : At) = b at h2
      cases h2 with
      | self => simp only [At.mk.injEq] at hb; exact hb.1
      | kid => simp at hb
    obtain ⟨o, fi, idx⟩ := f
    simp only at h4 h3; subst h4
    cases fi with
    | zero => exact ⟨idx, rfl⟩
    | succ => simp [Node.frags] at h3
  · intro a ha hh
    have h1 := h _ ((allNodes_iff t _).mpr ha)
    simp only [hh, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.isEmpty_iff] at h1
    refine ⟨fun s nm k hs => ?_, h1.2.2⟩
    simp [hs] at h1

/-- `<svelte:head><link></svelte:head><p></p>`. -/
def withHead : List Node := [.head [.el 1 "link" [] []], .el 2 "p" [] []]
example : HeadApart withHead := headApart_ok (by decide)
#guard warnings [.rule [one 10 [ty "link"], two 20 [ty "link"] .sub [ty "p"]] []] withHead == [10, 20]

/-- `{#snippet s()}<p></p>{/snippet}<svelte:head><noscript>{@render s()}</noscript></svelte:head>`: without `HeadApart`
    the analysis of the specification and the reference find an element of `svelte:head` as an ancestor:
    `noscript p` is used, and `noscript` gets the scope class. -/
def notApart : List Node := [.snippet 1 "s" [.el 2 "p" [] []], .head [.el 3 "noscript" [] [.wrap 4 .render [] [.snip 1]]]]
/-- `noscript p { }`. -/
def noscript : List Item := [.rule [two 10 [ty "noscript"] .desc [ty "p"]] []]
#guard !headApart notApart && warnings noscript notApart == [] && (prune noscript notApart).els.contains 3

end SvelteStyle.Pkg17Styling06.Examples
