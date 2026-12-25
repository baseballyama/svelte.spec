/-
  Annex D.8 (SvelteStyle), work package 17-styling-05: examples (sec-annex-d-lean-checking). Each
  nontrivial hypothesis of the theorems is satisfied by an example, computed by the kernel.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling05Command

namespace SvelteStyle.Pkg17Styling05.Examples

open SvelteStyle SvelteStyle.Pkg17Styling08

instance (P : AParams) (env : Env) (rc : RCtx) (l : List Rel) (e : TRef) (dir : Dir) : Decidable (Applies P env rc l e dir) :=
  inferInstanceAs (Decidable (_ = true))
instance (env : Env) (rc : RCtx) (r : Rel) : Decidable (Glob env rc r) := inferInstanceAs (Decidable (_ = true))
instance (P : AParams) (env : Env) (rc : RCtx) (e : TRef) (c : Cx) : Decidable (IsOk P env rc e c) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _))
instance (sheet : List Item) (o : Occ) : Decidable (StepOne sheet o) := inferInstanceAs (Decidable (_ ∨ _))

/-- The analysis that the executable runs. -/
def P : AParams := AParams.fixZWith []
/-- A type selector. -/
def ty (n : String) : Simple := .type n none
/-- A complex selector with one relative selector. -/
def one (i : Nat) (ss : List Simple) : Cx := ⟨i, [⟨i + 1, none, ss⟩]⟩
/-- `<p><b></b></p>`. -/
def t : List Node := [.el 0 "p" [] [.el 1 "b" [] []]]

/-- `p:is(q, b, p) { }`. -/
def sheetIs : List Item := [.rule [one 10 [ty "p", .pc "is" (some [one 20 [ty "q"], one 30 [ty "b"], one 40 [ty "p"]])]] []]

/-- The arguments of `p:is(q, b, p)` are visited, and the hypotheses of `in_is` hold for `q`: the selector is used,
    `q` is not used by step 1, and might match no element (css.unused.in-is). `b` is reported as well: the analysis
    compares the arguments only with the elements that the simple selectors before them allow. -/
def isRc : RCtx := [[one 10 [ty "p", .pc "is" (some [one 20 [ty "q"], one 30 [ty "b"], one 40 [ty "p"]])]]]
def isArg : Occ := ⟨isRc, ["is"], false, one 20 [ty "q"]⟩
example : SibsIn P t := sibsIn_fixZ [] t
example : ∃ x, Visits sheetIs (some ⟨isRc, [], false, one 10 [ty "p", .pc "is" (some [one 20 [ty "q"], one 30 [ty "b"], one 40 [ty "p"]])]⟩)
    ⟨isRc, ["is"], x, one 20 [ty "q"]⟩ :=
  ⟨_, .arg (.rule (.here (by rw [sheetIs, rulesIn]; exact List.mem_cons_self)) (List.mem_singleton.mpr rfl))
    (List.mem_singleton.mpr rfl) (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)) (Or.inl rfl) List.mem_cons_self⟩
#guard decide (Distinct sheetIs) && (pruneU P sheetIs t).used.contains 10 && !decide (StepOne sheetIs isArg) &&
  (elements t).all fun e => !decide (IsOk P (envOf sheetIs false) isRc e isArg.c)
#guard warnings P sheetIs t == [20, 30]
-- `Distinct` is needed: two selectors with one number share a mark
#guard warnings P [.rule [one 10 [ty "p"], one 10 [ty "q"]] []] t == [] && !decide (Distinct [.rule [one 10 [ty "p"], one 10 [ty "q"]] []])

/-- `b:has(p), p:has(b), p > b, p + b { }`. -/
def sheetList : List Item := [.rule [one 10 [ty "b", .pc "has" (some [one 20 [ty "p"]])],
  one 30 [ty "p", .pc "has" (some [one 40 [ty "b"]])], ⟨50, [⟨51, none, [ty "p"]⟩, ⟨52, some .child, [ty "b"]⟩]⟩,
  ⟨60, [⟨61, none, [ty "p"]⟩, ⟨62, some .next, [ty "b"]⟩]⟩] []]
#guard warnings P sheetList t == [10, 60]

/-- Selectors without `:root`, `:global(...)`, and `:is(...)` make no global context: the hypothesis `hg` of
    `list_entry` holds for a list of them (css.unused.list-entry). -/
theorem no_context (l : List (Nat × String)) :
    ¬ InGlobalContext ⟨[], false⟩ [l.map fun x => one x.1 [ty x.2]] := by
  rintro (⟨i, q, hq, c, hc, p, hp, h⟩ | ⟨q, hq, c, hc, r, hr, s, hs, h⟩)
  · cases i with
    | succ i => simp at hq
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hq
      subst hq
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hc
      simp only [one, List.mem_singleton] at hp
      subst hp
      unfold Glob at h
      rw [Nat.add_comm, globalFM_succ] at h
      simp [Rel.isGlobal, selsGlobal, Env.globalLike, Rel.globalLikeOwn, ty, globS, Simple.isPC, Simple.isPseudo] at h
  · simp only [List.getLast?_singleton, Option.some.injEq] at hq
    subst hq
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hc
    simp only [one, List.mem_singleton] at hr
    subst hr
    simp only [ty, List.mem_singleton] at hs
    subst hs
    simp at h
example : InGlobalContext ⟨[], false⟩ [[one 1 [ty "p"], one 3 [ty "q"]]] ↔ InGlobalContext ⟨[], false⟩ [[one 3 [ty "q"]]] :=
  ⟨fun h => absurd h (no_context [(1, "p"), (3, "q")]), fun h => absurd h (no_context [(3, "q")])⟩
-- the hypothesis is needed: `p:has(p)` might match nothing by itself, and might match the `p` in `:root, p:has(p) { }`
#guard warnings P [.rule [one 10 [ty "p", .pc "has" (some [one 20 [ty "p"]])]] []] t == [10]
#guard warnings P [.rule [one 1 [.pc "root" none], one 10 [ty "p", .pc "has" (some [one 20 [ty "p"]])]] []] t == []

/-- `:global(.x) q { }`: the hypotheses of `scoped_part_reported`, with the scoped part `q`
    (css.unused.global). -/
def part : Cx := ⟨10, [⟨11, none, [.pc "global" (some [one 20 [.cls "x"]])]⟩, ⟨12, some .desc, [ty "q"]⟩]⟩
def sheetPart : List Item := [.rule [part] []]
example : RuleAt [] sheetPart [] [part] [] := .here (by rw [sheetPart, rulesIn]; exact List.mem_cons_self)
#guard decide (Distinct sheetPart) && !decide (Glob (envOf sheetPart false) [[part]]
    (rootHas (envOf sheetPart false) ⟨12, some .desc, [ty "q"]⟩)) && !decide (Glob (envOf sheetPart false) [[part]] ⟨12, some .desc, [ty "q"]⟩) &&
  !isNestedInGlobalParent part [[part]] && (elements t).all (fun e => [Dir.bwd, .fwd].all fun dir =>
    !decide (Applies P (envOf sheetPart false) [[part]] (matchingSelectors (envOf sheetPart false) [[part]] part) e dir))
#guard warnings P sheetPart t == [10]

/-- `:is(:global(.x), .y), :root:is(.z) q:not(.w) { }`, for an empty component: global selectors and the arguments
    that step 1 marks are used (css.unused.global, css.unused.global-arguments, css.analysis.not); `.y` and the
    selector with `q` are reported. -/
def sheetStep : List Item := [.rule [one 10 [.pc "is" (some [one 20 [.pc "global" (some [one 30 [.cls "x"]])], one 40 [.cls "y"]])],
  ⟨50, [⟨51, none, [.pc "root" none, .pc "is" (some [one 60 [.cls "z"]])]⟩,
    ⟨52, some .desc, [ty "q", .pc "not" (some [one 70 [.cls "w"]])]⟩]⟩] []]
#guard warnings P sheetStep [] == [40, 50] && [10, 20, 30, 60, 70].all (pruneU P sheetStep []).used.contains

/-- `:global(.x) { &.bar { a: b } &:is(.q) { } }`: `&.bar` satisfies the hypotheses of `nested_global_parent`,
    and `&:is(.q)` is reported (css.analysis.nesting-global-parent). -/
def par : Cx := one 10 [.pc "global" (some [one 20 [.cls "x"]])]
def nestedRules : List Item := [.rule [one 30 [.nest, .cls "bar"]] [.decl "a" "b"], .rule [one 40 [.nest, .pc "is" (some [one 50 [.cls "q"]])]] []]
example (used : List Nat) : KeptAt used [] [.rule [par] nestedRules] [] [par] nestedRules :=
  .here (by rw [rulesIn]; exact List.mem_cons_self)
example : ([one 30 [.nest, .cls "bar"]], [Item.decl "a" "b"]) ∈ rulesIn nestedRules := by
  rw [nestedRules, rulesIn]; exact List.mem_cons_self
example : isGlobalBlockRule [par] = false ∧ isNestedInGlobalParent (one 30 [.nest, .cls "bar"]) [[one 30 [.nest, .cls "bar"]], [par]] = true := by
  decide +kernel
#guard warnings P [.rule [par] nestedRules] [] == [40] && (pruneU P [.rule [par] nestedRules] []).used.contains 30

-- a nested rule is matched as if the selectors of the parent rule preceded it: in `p { b { } p { } & > b { } }` the
-- second nested selector might match nothing (css.analysis.nesting)
#guard warnings P [.rule [one 10 [ty "p"]] [.rule [one 20 [ty "b"]] [], .rule [one 30 [ty "p"]] [],
  .rule [⟨40, [⟨41, none, [.nest]⟩, ⟨42, some .child, [ty "b"]⟩]⟩] []]] t == [30]

-- the elements that take part in a match are marked: `p :global(.y) { }`, `b { }`, `q { }` (css.scope.mark)
#guard (pruneU P [.rule [⟨10, [⟨11, none, [ty "p"]⟩, ⟨12, some .desc, [.pc "global" (some [one 20 [.cls "y"]])]⟩]⟩] []] t).els.eraseDups == [0]
#guard (pruneU P [.rule [one 10 [ty "b"]] []] t).els.eraseDups == [1] && (pruneU P [.rule [one 10 [ty "q"]] []] t).els == []

-- `:root:has(q) p { }`: the scoped part has a `:root`, of which only `:has(q)` is matched (css.unused.global)
def rootPart : Rel := ⟨11, none, [.pc "root" none, .pc "has" (some [one 20 [ty "q"]])]⟩
def sheetRoot : List Item := [.rule [⟨10, [rootPart]⟩] []]
#guard !decide (Glob (envOf sheetRoot false) [[⟨10, [rootPart]⟩]] rootPart) &&
  !decide (Glob (envOf sheetRoot false) [[⟨10, [rootPart]⟩]] (rootHas (envOf sheetRoot false) rootPart)) &&
  warnings P sheetRoot t == [10]

/-- `q { }`: no element of `<p><b></b></p>` takes part in a match (`Takes`), so by `render_takes` none bears the
    scope (css.scope.mark). -/
example : DistinctEls t := by decide +kernel
theorem none_takes : ∀ e ∈ elements t,
    ¬ Takes P (envOf [.rule [one 10 [ty "q"]] []] false) (occItems (envOf [.rule [one 10 [ty "q"]] []] false) [] [.rule [one 10 [ty "q"]] []]) e := by
  intro e he
  have hq : ∀ (env : Env) rc dir, ¬ Applies P env rc [⟨11, none, [ty "q"]⟩] e dir := by
    intro env rc dir h
    have hm : Might P env rc ⟨11, none, [ty "q"]⟩ e dir := by
      cases dir with
      | fwd => exact ((applies_fwd (P := P) rc [] _ e).mp h).1
      | bwd => exact ((applies_bwd (P := P) rc [] _ e).mp h).1
    have hb := (might_iff rc _ e dir (by rintro ⟨a, h⟩; simp [ty] at h)).mp hm (ty "q") (by simp [ty, Simple.isBareGlobal])
    have hb : basicOk P e (ty "q") = true := hb
    have : ∀ x ∈ elements t, basicOk P x (ty "q") = false := by decide +kernel
    rw [this e he] at hb; simp at hb
  have hocc : ∀ env : Env, occItems env [] [.rule [one 10 [ty "q"]] []] = [⟨[[one 10 [ty "q"]]], [], false, one 10 [ty "q"]⟩] := by
    intro env; simp [occItems, occL, occR, occS, one, ty]
  rw [hocc]
  rintro (⟨o, ho, l, hl, frm, to, dir, h⟩ | ⟨o, ho, h, _⟩)
  · obtain rfl := List.mem_singleton.mp ho
    have ht : truncate (envOf [.rule [one 10 [ty "q"]] []] false) (one 10 [ty "q"]) = [⟨11, none, [ty "q"]⟩] := by
      have h0 : ∀ env : Env, truncate env ⟨10, []⟩ = [] := fun _ => rfl
      rw [one, truncate_step _ 10, h0]
      simp [keeps, rootHas, ty, Rel.startsBlock, Simple.isBareGlobal, Rel.isGlobal, selsGlobal, Env.globalLike,
        Rel.globalLikeOwn, Simple.isPC, Simple.isPseudo, envOf, afterBlockItems]
    have hl : l = [⟨11, none, [ty "q"]⟩] := by
      rw [show l = _ from hl, ← ht]; simp [matchingSelectors]
    subst hl
    rcases frm with _ | frm
    · rcases to with _ | to
      · exact applies_nil _ _ _ h
      · exact hq _ _ _ (by simpa [range] using h)
    · exact applies_nil _ e dir (by simpa [range] using h)
  · obtain rfl := List.mem_singleton.mp ho
    simp at h

-- an entry that might match nothing is reported beside used ones and beside another unused one, and each entry once
-- (css.unused.list-entry, `entry_reported`)
#guard warnings P [.rule [one 10 [ty "q"], one 20 [ty "p"], one 30 [ty "u"]] []] t == [10, 30]

/-- An element outside the component is the parent of a render (hypotheses of `render_bears`). -/
example : ({ tag := "main", attrs := [] } : Info TRef).src = none ∧ ({ tag := "main", attrs := [] } : Info TRef).bears = false :=
  ⟨rfl, rfl⟩
example (O : AttrOracle) : RendersC O [] [] := .nil

/-! ## The comment before the style element -/

open SvelteCore in
/-- `<!-- svelte-ignore css_unused_selector -->`, white space, the style element: the hypotheses of `topBefore_eq`
    and the condition of `ignore_iff` hold (css.unused.ignore). -/
theorem comment_example (c : Component) (s : Style) (h1 : c.options = [])
    (h2 : c.fragment = [.comment ⟨" svelte-ignore css_unused_selector ", ⟨0, 43⟩⟩, .text ⟨"\n", "\n", ⟨43, 44⟩⟩]) (h3 : s.span.start = 44) :
    CommentBefore c s ⟨" svelte-ignore css_unused_selector ", ⟨0, 43⟩⟩ := by
  have h := topBefore_eq c s _ [] h1 (by rw [h2, List.append_nil]) (by simp [SvelteStatic.nodeSpan]) (by simp [SvelteStatic.nodeSpan, h3]) (by simp)
  exact ⟨[], _, h, by simp [WsText]; decide +kernel, .text ⟨"\n", "\n", ⟨43, 44⟩⟩, by rw [h]; rfl, h3.symm⟩

/-- The words that name the code: in legacy mode every word counts, in runes mode the list ends at the first word
    that no comma follows, and a dashed code names the warning in legacy mode only
    (sec-svelteignorecodes, css.unused.ignore). -/
def names (runes : Bool) (text : String) : Bool := (SvelteStatic.Ctx.ignoreCodes runes text).contains "css_unused_selector"
#guard names true " svelte-ignore css_unused_selector " && names false " svelte-ignore css_unused_selector "
#guard names true "svelte-ignore a11y_autofocus, css_unused_selector (reason)"
#guard !names true "svelte-ignore a11y_autofocus css_unused_selector" && names false "svelte-ignore a11y_autofocus css_unused_selector"
#guard !names true "svelte-ignore css-unused-selector" && names false "svelte-ignore css-unused-selector"

end SvelteStyle.Pkg17Styling05.Examples
