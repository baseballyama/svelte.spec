/-
  Annex D.12 (SvelteElements), package "00-front-07": the errors of the rules of `checkAll` and of the
  unified check for two contexts that differ in the `customElement` option and attribute only.
-/
import SvelteElements.Pkg00Front07Errors

namespace SvelteElements.Pkg00Front07

open SvelteCore SvelteStatic SvelteStatic.Unified SvelteStatic.Pkg08Async01
open SvelteStatic.Pkg91AnnexBLegacy03 (withoutAttribute withOption get_withOption get_withOption_ne mode_without
  effectiveRunes_attribute optionAttribute_without)
open SvelteElements.Pkg19CustomElements02 (xctx ofCompile_ceOption)
open SvelteElements.Pkg22CustomRenderers01 (optAttr compileOptionsDiags)
open SvelteElements.Pkg22CustomRenderers02 (Clean.disabledDiags Clean.customElementDiags
  Clean.checkOptionsAttributes_eq)

/-! ## The compile options -/

theorem foldlM_rows_congr (f g : String × Options.Accept → Except XCode (List AnyCode)) :
    ∀ (l : List (String × Options.Accept)) (acc : List AnyCode), (∀ p ∈ l, f p = g p) →
      l.foldlM (m := Except XCode) (fun acc p => do let w ← f p; pure (acc ++ w)) acc =
        l.foldlM (m := Except XCode) (fun acc p => do let w ← g p; pure (acc ++ w)) acc
  | [], _, _ => rfl
  | p :: l, acc, h => by
    simp only [List.foldlM_cons, h p List.mem_cons_self]
    congr 1
    funext w
    exact foldlM_rows_congr f g l w (fun q hq => h q (List.mem_cons_of_mem _ hq))

/-- A value of the `customElement` option whose result is a Boolean is accepted by
    ValidateCompileOptions (sec-validatecompileoptions). -/
theorem checkValue_customElement {y : XCtx} {b : Bool} (h : y.ceOption = some b) :
    Options.checkValue .boolOrFunction (y.co.get "customElement") = .ok [] := by
  unfold XCtx.ceOption Options.evaluateFunction at h
  revert h
  cases y.co.get "customElement" with
  | undefined => intro _; rfl
  | bool b => intro _; rfl
  | function r => intro _; rfl
  | _ => intro h; exfalso; revert h; simp

/-- ValidateCompileOptions does not depend on the value of the `customElement` option, when it is
    a Boolean (or the result of a function is). -/
theorem validate_set {y : XCtx} {ps : List OptProp} {b0 : Bool} (hco : y.co = .object ps)
    (h : y.ceOption = some b0) (b : Bool) :
    Options.validate (withOption y.co "customElement" b) = Options.validate y.co := by
  have hv := checkValue_customElement h
  have hget : ∀ k, k ≠ "customElement" →
      (withOption y.co "customElement" b).get k = y.co.get k :=
    fun k hk => get_withOption_ne _ _ hk
  have hrow : ∀ p ∈ Options.topRows,
      Options.checkValue p.2 ((withOption y.co "customElement" b).get p.1) =
        Options.checkValue p.2 (y.co.get p.1) := by
    intro p hp
    by_cases hk : p.1 = "customElement"
    · have ha : p.2 = .boolOrFunction := by
        simp only [Options.topRows, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd hk (by decide)
      rw [ha, hk, hv, get_withOption]
      rfl
    · rw [hget _ hk]
  have hfold := foldlM_rows_congr _ _ Options.topRows [] hrow
  have hrem : (Options.removedErrors.any fun k => ((withOption y.co "customElement" b).get k).isDefined)
      = (Options.removedErrors.any fun k => (y.co.get k).isDefined) := by
    simp only [Options.removedErrors, List.any_cons, List.any_nil]
    rw [hget "legacy" (by decide), hget "format" (by decide), hget "tag" (by decide),
      hget "sveltePath" (by decide), hget "errorMode" (by decide), hget "varsReport" (by decide)]
  have hrw : (Options.removedWarnings.filterMap fun (k, c) =>
      if ((withOption y.co "customElement" b).get k).isDefined then some (AnyCode.ext c) else none) =
      (Options.removedWarnings.filterMap fun (k, c) =>
      if (y.co.get k).isDefined then some (AnyCode.ext c) else none) := by
    simp only [Options.removedWarnings, List.filterMap_cons, List.filterMap_nil]
    rw [hget "loopGuardTimeout" (by decide), hget "enableSourcemap" (by decide),
      hget "hydratable" (by decide)]
  have how : Options.otherWarnings (withOption y.co "customElement" b) =
      Options.otherWarnings y.co := by
    simp only [Options.otherWarnings]
    rw [hget "accessors" (by decide), hget "immutable" (by decide), hget "generate" (by decide)]
  rw [hco] at hfold hrem hrw how ⊢
  unfold withOption at hfold hrem hrw how ⊢
  dsimp only at hfold hrem hrw how ⊢
  have hk : ∀ g : OptProp → Bool, g ⟨"customElement", .bool b⟩ = false →
      (OptProp.mk "customElement" (.bool b) :: ps).any g = ps.any g := by
    intro g hg; rw [List.any_cons, hg, Bool.false_or]
  unfold Options.validate
  dsimp only
  rw [hk _ (by cases b <;> decide), hfold, hrem, hrw, how]

/-! ## The rules of `checkAll` -/

theorem stripParens_congr (y y' : XCtx) (hs : y'.x.syn = y.x.syn) (e : Js) :
    y'.stripParens e = y.stripParens e := by
  rw [XCtx.stripParens, XCtx.stripParens, hs]
  split
  · split
    · exact stripParens_congr y y' hs _
    · rfl
  · rfl
termination_by e.text.length

theorem renderDiags_congr (y y' : XCtx) (hs : y'.x.syn = y.x.syn) (t : RenderTag) :
    y'.renderDiags t = y.renderDiags t := by
  unfold XCtx.renderDiags XCtx.isCallApplyBind
  simp only [stripParens_congr y y' hs, hs]

theorem debugDiags_congr (y y' : XCtx) (hs : y'.x.syn = y.x.syn) (t : DebugTag) :
    y'.debugDiags t = y.debugDiags t := by
  unfold XCtx.debugDiags
  simp only [stripParens_congr y y' hs, hs]

section rules
variable {syn : JsSyntax} {st : JsStatic} (jc : JsCodes) {co : OptValue} {c : Component} {b b0 : Bool}

/-- The context of the rules for the component without the attribute. -/
theorem xctx_change : xctx syn st jc (withOption co "customElement" b)
      (withoutAttribute c "customElement") =
    ⟨change (mkCtx syn st (CheckOptions.ofCompile co) c) b (c.options.map (strip "customElement")), jc,
      withOption co "customElement" b⟩ := by
  unfold xctx
  rw [mkCtx_change]

theorem optionsAttr_change {n : String} (hn : n ≠ "customElement") :
    (xctx syn st jc (withOption co "customElement" b) (withoutAttribute c "customElement")).optionsAttr n
      = (xctx syn st jc co c).optionsAttr n :=
  optionsAttr_strip _ _ "customElement" n hn (by rw [xctx_change]; rfl)

theorem isCustomRenderer_change :
    (xctx syn st jc (withOption co "customElement" b)
      (withoutAttribute c "customElement")).isCustomRenderer =
      (xctx syn st jc co c).isCustomRenderer := by
  unfold XCtx.isCustomRenderer
  rw [optionsAttr_change jc (by decide)]
  have : (xctx syn st jc (withOption co "customElement" b)
      (withoutAttribute c "customElement")).co.get "experimental" =
      (xctx syn st jc co c).co.get "experimental" := get_withOption_ne _ _ (by decide)
  rw [this]
  rfl

/-- Whether the value of the `customElement` option gives a Boolean (sec-evaluatefunctionoption). -/
theorem ceOption_isSome {y : XCtx} (h : y.ceOption = some b0) :
    (Options.evaluateFunction (match y.co.get "customElement" with
      | .undefined => .bool false | v => v) [.bool true, .bool false]).isSome = true := by
  unfold XCtx.ceOption at h
  dsimp only at h
  split at h
  · rename_i hh; exact (congrArg Option.isSome hh).trans rfl
  · cases h

theorem checkCompileOptions_change {ps : List OptProp} (hco : co = .object ps)
    (h0 : (xctx syn st jc co c).ceOption = some b0)
    (h1 : (xctx syn st jc (withOption co "customElement" b)
      (withoutAttribute c "customElement")).ceOption = some b) :
    (xctx syn st jc (withOption co "customElement" b)
      (withoutAttribute c "customElement")).checkCompileOptions =
      (xctx syn st jc co c).checkCompileOptions := by
  have hv := validate_set (y := xctx syn st jc co c) hco h0 b
  have hs0 := ceOption_isSome h0
  have hs1 := ceOption_isSome h1
  have e1 : (xctx syn st jc (withOption co "customElement" b)
      (withoutAttribute c "customElement")).co = withOption co "customElement" b := rfl
  have e2 : (xctx syn st jc co c).co = co := rfl
  rw [e2] at hv hs0
  rw [e1] at hs1
  have key : ∀ (val : Except XCode (List AnyCode)) (css ce ce' : OptValue) (cr : List XDiagnostic),
      (Options.evaluateFunction (match ce with | .undefined => .bool false | v => v)
        [.bool true, .bool false]).isSome = true →
      (Options.evaluateFunction (match ce' with | .undefined => .bool false | v => v)
        [.bool true, .bool false]).isSome = true →
      compileOptionsDiags c val css ce cr = compileOptionsDiags c val css ce' cr := by
    intro val css ce ce' cr h h'
    unfold compileOptionsDiags
    cases val with
    | error e => rfl
    | ok ws =>
      have e1 : ∀ (P : Prop) [Decidable P] (l : List XDiagnostic), P →
          (if P then [] else l) = [] := fun P _ l h => ite_eq_left h
      have a1 : ∀ ce : OptValue, (Options.evaluateFunction (match ce with
          | .undefined => .bool false | v => v) [.bool true, .bool false]).isSome = true →
          compileOptionsDiags c (.ok ws) css ce cr = ws.map (fun c => ⟨c, noSpan⟩) ++
      (if (optAttr c "css").isSome then [] else
        if (Options.evaluateFunction (match css with | .undefined => .string "external" | v => v)
          [.string "external", .string "injected"]).isSome then []
        else [xdiag .options_invalid_value noSpan]) ++ [] ++
      (if (optAttr c "customRenderer").isSome then [] else cr) := by
        intro ce h
        unfold compileOptionsDiags
        exact congrArg (fun l => _ ++ _ ++ l ++ _) (e1 _ _ h)
      exact (a1 ce h).trans (a1 ce' h').symm
  have hy : ∀ co, (xctx syn st jc co c).checkCompileOptions =
      compileOptionsDiags c (Options.validate co) (co.get "css") (co.get "customElement")
        (match (co.get "experimental").get "customRenderer" with
         | .function r => match r with
           | .string _ | .null => []
           | _ => [xdiag .options_invalid_value noSpan]
         | _ => []) := fun _ => rfl
  have ha : ∀ n, n ≠ "customElement" → optAttr (withoutAttribute c "customElement") n = optAttr c n :=
    fun n hn => optionsAttr_change (syn := syn) (st := st) (co := co) (b := b) jc hn
  have hc : (xctx syn st jc (withOption co "customElement" b)
      (withoutAttribute c "customElement")).checkCompileOptions =
      (xctx syn st jc (withOption co "customElement" b) c).checkCompileOptions := by
    show compileOptionsDiags (withoutAttribute c "customElement") _ _ _ _ = compileOptionsDiags c _ _ _ _
    unfold compileOptionsDiags
    rw [ha _ (by decide), ha _ (by decide)]
    rfl
  rw [hc, hy, hy, hv, get_withOption_ne _ _ (show "css" ≠ "customElement" by decide),
    get_withOption_ne _ _ (show "experimental" ≠ "customElement" by decide)]
  exact key _ _ _ _ _ hs1 hs0

/-- props.warn.custom-element is a warning. -/
theorem customElementProps_warning (y : XCtx) {d : XDiagnostic} (hd : d.severity = .error) :
    d ∉ y.checkCustomElementProps := by
  intro h
  unfold XCtx.checkCustomElementProps at h
  split at h
  · cases h
  · obtain ⟨it, _, h⟩ := List.mem_flatMap.mp h
    split at h
    · obtain ⟨dd, _, h⟩ := List.mem_flatMap.mp h
      split at h
      · cases h
      · split at h
        · rw [List.mem_singleton] at h; subst h; cases hd
        · split at h
          · rw [List.mem_singleton] at h; subst h; cases hd
          · cases h
        · cases h
    · cases h

/-- A component without the attribute has no errors of the attribute. -/
theorem customElementDiags_without : Clean.customElementDiags (xctx syn st jc
    (withOption co "customElement" b) (withoutAttribute c "customElement")) = [] := by
  unfold Clean.customElementDiags
  rw [Pkg19CustomElements02.optionsAttr_noAttr]
  intro e he a ha
  rw [withoutAttribute_eq] at he
  obtain ⟨e', _, rfl⟩ := List.mem_map.mp he
  have := (List.mem_filter.mp ha).2
  simpa [keeps] using this

/-- The rules of `checkAll` other than those of the attribute itself give the same errors. -/
theorem mem_rules_change {ps : List OptProp} (hco : co = .object ps)
    (h0 : (xctx syn st jc co c).ceOption = some b0)
    (h1 : (xctx syn st jc (withOption co "customElement" b)
      (withoutAttribute c "customElement")).ceOption = some b)
    (hb : b = ((CheckOptions.ofCompile co).customElement || elementFlag syn c.options))
    {d : XDiagnostic} (hd : d.severity = .error) :
    d ∈ (xctx syn st jc co c).rules ↔
      d ∈ Clean.customElementDiags (xctx syn st jc co c) ∨
      d ∈ (xctx syn st jc (withOption co "customElement" b)
        (withoutAttribute c "customElement")).rules := by
  have hsame := same_strip syn st co c b hb
  -- the warnings
  have hw1 : ∀ y : XCtx, d ∉ y.checkCustomElementProps := fun y => customElementProps_warning y hd
  have hw2 : ∀ y : XCtx, d ∉ y.checkIgnoreWords := by
    intro y h
    have key : ∀ data sp, d ∉ y.wordDiags data sp := by
      intro data sp h
      unfold XCtx.wordDiags at h
      split at h
      · cases h
      · obtain ⟨w, _, h⟩ := List.mem_filterMap.mp h
        obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp h
        unfold ignoreWordCode at hk
        split at hk
        · cases hk
        · split at hk <;> cases hk <;> cases hd
    unfold XCtx.checkIgnoreWords at h
    simp only [List.mem_append, List.mem_flatMap] at h
    rcases h with ((⟨v, _, h⟩ | ⟨s, _, z, _, h⟩) | ⟨s, _, z, _, h⟩) | ⟨f, _, z, _, h⟩
    · unfold XCtx.htmlIgnoreDiags at h
      obtain ⟨⟨n, i⟩, _, h⟩ := List.mem_flatMap.mp h
      dsimp only at h
      split at h
      · cases h
      · split at h
        · obtain ⟨z, _, h⟩ := List.mem_flatMap.mp h; exact key _ _ h
        · cases h
      · obtain ⟨z, _, h⟩ := List.mem_flatMap.mp h; exact key _ _ h
    · exact key _ _ h
    · exact key _ _ h
    · exact key _ _ h
  have hw3 : ∀ y : XCtx, d ∉ y.checkBidi := by
    intro y h
    have key : ∀ ign sp, d ∉ XCtx.warn ign .bidirectional_control_characters sp := by
      intro ign sp h
      unfold XCtx.warn at h
      split at h
      · cases h
      · rw [List.mem_singleton] at h; subst h; cases hd
    unfold XCtx.checkBidi at h
    simp only [List.mem_append, List.mem_flatMap] at h
    rcases h with (⟨v, _, ⟨n, i⟩, _, h⟩ | ⟨f, _, sp, _, h⟩) | ⟨v, _, ⟨n, i⟩, _, f, _, sp, _, h⟩
    · dsimp only at h
      split at h
      · obtain ⟨_, _, h⟩ := List.mem_flatMap.mp h; exact key _ _ h
      · obtain ⟨z, _, h⟩ := List.mem_flatMap.mp h
        obtain ⟨w, _, h⟩ := List.mem_flatMap.mp h
        split at h
        · obtain ⟨_, _, h⟩ := List.mem_flatMap.mp h; exact key _ _ h
        · cases h
      · cases h
    · exact key _ _ h
    · exact key _ _ h
  have ho := checkCompileOptions_change jc hco h0 h1
  have hdis : Clean.disabledDiags (xctx syn st jc (withOption co "customElement" b)
      (withoutAttribute c "customElement")) = Clean.disabledDiags (xctx syn st jc co c) := by
    unfold Clean.disabledDiags
    rw [optionsAttr_change jc (by decide)]
    have : (xctx syn st jc (withOption co "customElement" b)
        (withoutAttribute c "customElement")).co.get "experimental" =
        (xctx syn st jc co c).co.get "experimental" := get_withOption_ne _ _ (by decide)
    rw [this]
  have hcee := customElementDiags_without (syn := syn) (st := st) (co := co) (c := c) (b := b) jc
  have hcr := isCustomRenderer_change (syn := syn) (st := st) (co := co) (c := c) (b := b) jc
  have hcss := optionsAttr_change (syn := syn) (st := st) (co := co) (c := c) (b := b) jc
    (show "css" ≠ "customElement" by decide)
  have hsyn : (xctx syn st jc (withOption co "customElement" b)
      (withoutAttribute c "customElement")).x.syn = (xctx syn st jc co c).x.syn := rfl
  have htags : (xctx syn st jc (withOption co "customElement" b)
      (withoutAttribute c "customElement")).checkTags = (xctx syn st jc co c).checkTags := by
    unfold XCtx.checkTags
    simp only [renderDiags_congr _ _ hsyn, debugDiags_congr _ _ hsyn, hcr]
    rw [xctx_change]
    rfl
  have hren : (xctx syn st jc (withOption co "customElement" b)
      (withoutAttribute c "customElement")).checkCustomRenderer =
        (xctx syn st jc co c).checkCustomRenderer := by
    unfold XCtx.checkCustomRenderer
    rw [hcr, hcss, xctx_change]
    rfl
  have hru : (xctx syn st jc (withOption co "customElement" b)
      (withoutAttribute c "customElement")).checkRuneUsage =
        (xctx syn st jc co c).checkRuneUsage := by
    unfold XCtx.checkRuneUsage
    rw [xctx_change]
    have hx : (mkCtx syn st (CheckOptions.ofCompile co) c).syn = syn := rfl
    have hx' : (mkCtx syn st (CheckOptions.ofCompile co) c).st = st := rfl
    have h3 := hsame.storeSubscription
    have e1 : (change (mkCtx syn st (CheckOptions.ofCompile co) c) b
      (c.options.map (strip "customElement"))).syn = syn := rfl
    have e2 : (change (mkCtx syn st (CheckOptions.ofCompile co) c) b
      (c.options.map (strip "customElement"))).st = st := rfl
    rw [hx, hx'] at h3
    simp only [e1, e2, h3]
    rfl
  unfold XCtx.rules
  rw [Clean.checkOptionsAttributes_eq, Clean.checkOptionsAttributes_eq, ho, hdis, hcee, htags, hren, hru]
  simp only [List.mem_append, hw1, hw2, hw3, or_false, List.not_mem_nil, false_or]
  have hp : (xctx syn st jc (withOption co "customElement" b)
      (withoutAttribute c "customElement")).checkPlacement = (xctx syn st jc co c).checkPlacement := by
    rw [xctx_change]; rfl
  have hst : (xctx syn st jc (withOption co "customElement" b)
      (withoutAttribute c "customElement")).checkStructure = (xctx syn st jc co c).checkStructure := by
    rw [xctx_change]; rfl
  have hac : (xctx syn st jc (withOption co "customElement" b)
      (withoutAttribute c "customElement")).checkAutoClosed = (xctx syn st jc co c).checkAutoClosed := by
    rw [xctx_change]; rfl
  have hel : (xctx syn st jc (withOption co "customElement" b)
      (withoutAttribute c "customElement")).checkElements = (xctx syn st jc co c).checkElements := by
    rw [xctx_change]; rfl
  have hbi : (xctx syn st jc (withOption co "customElement" b)
      (withoutAttribute c "customElement")).checkBindings = (xctx syn st jc co c).checkBindings := by
    unfold XCtx.checkBindings
    simp only [bindTarget_congr _ _ hsyn]
    rw [xctx_change]
    rfl
  have hts : (xctx syn st jc (withOption co "customElement" b)
      (withoutAttribute c "customElement")).checkTypeScript = (xctx syn st jc co c).checkTypeScript := by
    rw [xctx_change]; rfl
  have hsy : (xctx syn st jc (withOption co "customElement" b)
      (withoutAttribute c "customElement")).x.c.styles = (xctx syn st jc co c).x.c.styles := by
    rw [xctx_change]; rfl
  rw [hp, hst, hac, hel, hbi, hts, hsy]
  simp only [or_assoc, or_left_comm]

/-- The errors of `checkAll`: comments of JavaScript and `warningFilter` remove warnings only. -/
theorem mem_checkAll_error (syn : JsSyntax) (st : JsStatic) (jc : JsCodes) (co : OptValue)
    (filtered : List String) (c : Component) {d : XDiagnostic} (hd : d.severity = .error) :
    d ∈ checkAll syn st jc co filtered c ↔
      (d ∈ (check syn st (CheckOptions.ofCompile co) c).map XDiagnostic.ofBase ∨
        d ∈ (xctx syn st jc co c).rules) ∧
      ((xctx syn st jc co c).isCustomRenderer = true → XCtx.rendererExempt d.code = false) := by
  unfold checkAll
  dsimp only
  rw [List.mem_filter]
  refine (and_iff_left (by rw [hd]; rfl)).trans ?_
  change d ∈ (if (xctx syn st jc co c).isCustomRenderer then _ else _) ↔ _
  have key : d ∈ (check syn st (CheckOptions.ofCompile co) c).map XDiagnostic.ofBase ++
      (xctx syn st jc co c).rules.filter (fun d => !(d.severity == .warning &&
        ((mkCtx syn st (CheckOptions.ofCompile co) c).scriptIgnoreCodes d.span).contains d.code.name))
      ↔ d ∈ (check syn st (CheckOptions.ofCompile co) c).map XDiagnostic.ofBase ∨
        d ∈ (xctx syn st jc co c).rules := by
    rw [List.mem_append, List.mem_filter]
    refine or_congr_right (and_iff_left ?_)
    rw [hd]; rfl
  split
  · rename_i hr
    rw [List.mem_filter]
    refine and_congr key ?_
    simp [hr]
  · rename_i hr
    refine key.trans (and_iff_left ?_).symm
    intro h; exact absurd h hr

theorem mem_checkAll_change (filtered : List String) {ps : List OptProp} (hco : co = .object ps)
    {a : Attribute} (hs : Sole "customElement" c.options a)
    (h0 : (xctx syn st jc co c).ceOption = some b0)
    (h1 : (xctx syn st jc (withOption co "customElement" b)
      (withoutAttribute c "customElement")).ceOption = some b)
    (hb : b = ((CheckOptions.ofCompile co).customElement || elementFlag syn c.options))
    {d : XDiagnostic} (hd : d.severity = .error) :
    d ∈ checkAll syn st jc co filtered c ↔
      (d ∈ Clean.customElementDiags (xctx syn st jc co c) ∧
        ((xctx syn st jc co c).isCustomRenderer = true → XCtx.rendererExempt d.code = false)) ∨
      d ∈ checkAll syn st jc (withOption co "customElement" b) filtered
        (withoutAttribute c "customElement") := by
  have hbase : d ∈ (check syn st (CheckOptions.ofCompile co) c).map XDiagnostic.ofBase ↔
      d ∈ (check syn st (CheckOptions.ofCompile (withOption co "customElement" b))
        (withoutAttribute c "customElement")).map XDiagnostic.ofBase := by
    rw [List.mem_map, List.mem_map]
    refine exists_congr fun d' => and_congr_left fun he => ?_
    subst he
    exact (check_error_strip syn st co c b hs hb hd).symm
  rw [mem_checkAll_error _ _ _ _ _ _ hd, mem_checkAll_error _ _ _ _ _ _ hd,
    isCustomRenderer_change, hbase, mem_rules_change jc hco h0 h1 hb hd]
  constructor
  · rintro ⟨h | h | h, hx⟩
    · exact .inr ⟨.inl h, hx⟩
    · exact .inl ⟨h, hx⟩
    · exact .inr ⟨.inr h, hx⟩
  · rintro (⟨h, hx⟩ | ⟨h | h, hx⟩)
    · exact ⟨.inr (.inl h), hx⟩
    · exact ⟨.inl h, hx⟩
    · exact ⟨.inr (.inr h), hx⟩

end rules

end SvelteElements.Pkg00Front07
