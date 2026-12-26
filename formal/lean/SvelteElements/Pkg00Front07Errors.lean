/-
  Annex D.12 (SvelteElements), package "00-front-07": the errors of the whole check (`checkAsync`)
  for two contexts that differ in the `customElement` option and attribute only.

  `errors_strip`: when the attribute is left out and the option is set so that the component is a
  custom element component exactly as before, every error other than those of the attribute itself
  stays, and no error is added.
-/
import SvelteElements.Pkg00Front07Groups

namespace SvelteElements.Pkg00Front07

open SvelteCore SvelteStatic SvelteStatic.Unified SvelteStatic.Pkg08Async01
open SvelteStatic.Pkg91AnnexBLegacy03 (withoutAttribute withOption get_withOption get_withOption_ne mode_without
  effectiveRunes_attribute optionAttribute_without)

/-! ## `check` -/

theorem base_strip {x : Ctx} {b : Bool} {a : Attribute}
    (h : Same x b (x.c.options.map (strip "customElement")))
    (hs : Sole "customElement" x.c.options a) :
    (change x b (x.c.options.map (strip "customElement"))).base = x.base := by
  have ht : (change x b (x.c.options.map (strip "customElement"))).checkTemplate =
      x.checkTemplate := by
    unfold Ctx.checkTemplate
    rw [checkComponentWide_strip]
    congr 1
    exact congrArg (List.flatMap · x.visits) (funext h.fragmentDiags)
  have hi : (change x b (x.c.options.map (strip "customElement"))).checkImportsExports =
      x.checkImportsExports := by
    unfold Ctx.checkImportsExports
    simp only [reassigned_congr x (change x b (x.c.options.map (strip "customElement"))) rfl rfl rfl]
    rfl
  have hn : (change x b (x.c.options.map (strip "customElement"))).checkNonReactive =
      x.checkNonReactive := by
    unfold Ctx.checkNonReactive
    simp only [reassigned_congr x (change x b (x.c.options.map (strip "customElement"))) rfl rfl rfl]
    rfl
  unfold Ctx.base
  rw [h.checkStores, h.checkDollarSnippets, h.checkMode, h.checkBinds, h.checkRunes, h.checkLegacy,
    ht, hi, hn, checkScriptWarnings_strip, checkOptionsElement_strip,
    checkAttributeDuplicates_strip x b _ hs (by decide)]
  rfl

theorem checkClassNames_strip {x : Ctx} {b : Bool} {a : Attribute}
    (h : Same x b (x.c.options.map (strip "customElement")))
    (hs : Sole "customElement" x.c.options a) :
    (change x b (x.c.options.map (strip "customElement"))).checkClassNames = x.checkClassNames := by
  unfold Ctx.checkClassNames
  refine congrArg (List.flatMap · x.classRefs) (funext fun r => ?_)
  obtain ⟨h1, h2⟩ := h.withRef r
  rw [h1]
  exact congrArg (Ctx.classNameDiags · r) (base_strip (x := x.withRef r) h2 hs)

/-! ## The contexts of `checkAll` -/

/-- The options of `check` for compile options whose `customElement` option is set to a Boolean. -/
theorem ofCompile_set (co : OptValue) (b : Bool) :
    CheckOptions.ofCompile (withOption co "customElement" b) =
      { CheckOptions.ofCompile co with customElement := b } := by
  unfold CheckOptions.ofCompile
  rw [get_withOption, get_withOption_ne _ _ (show "runes" ≠ "customElement" by decide),
    get_withOption_ne _ _ (show "experimental" ≠ "customElement" by decide)]
  cases b <;> rfl

section ctx
variable (syn : JsSyntax) (st : JsStatic) (jc : JsCodes) (co : OptValue) (c : Component) (b : Bool)

/-- The component without the attribute has the context of the component, changed by `change`. -/
theorem mkCtx_change : mkCtx syn st (CheckOptions.ofCompile (withOption co "customElement" b))
      (withoutAttribute c "customElement") =
    change (mkCtx syn st (CheckOptions.ofCompile co) c) b (c.options.map (strip "customElement")) := by
  have hm : determineMode syn st (CheckOptions.ofCompile (withOption co "customElement" b))
      (withoutAttribute c "customElement") = determineMode syn st (CheckOptions.ofCompile co) c := by
    rw [mode_without _ _ _ _ (by decide), ofCompile_set]
    rfl
  unfold mkCtx
  rw [hm, ofCompile_set, withoutAttribute_eq]
  rfl

theorem runes_change : effectiveRunes syn
      { CheckOptions.ofCompile co with customElement := b }
      { c with options := c.options.map (strip "customElement") } =
    effectiveRunes syn (CheckOptions.ofCompile co) c := by
  rw [← withoutAttribute_eq, effectiveRunes_attribute, effectiveRunes_attribute,
    optionAttribute_without c (by decide)]

/-- No element has a `customElement` attribute after the attribute is left out. -/
theorem elementFlag_strip (os : List Element) :
    elementFlag syn (os.map (strip "customElement")) = false := by
  unfold elementFlag
  rw [List.any_map, List.any_eq_false]
  intro e _
  simp only [Function.comp, Bool.not_eq_true, List.any_eq_false]
  intro i hi
  have hk := (List.mem_filter.mp hi).2
  cases i with
  | «attribute» a =>
    have : (a.name == "customElement") = false := by simpa [keeps] using hk
    simp [this]
  | _ => simp

theorem same_strip (hb : b = ((CheckOptions.ofCompile co).customElement || elementFlag syn c.options)) :
    Same (mkCtx syn st (CheckOptions.ofCompile co) c) b (c.options.map (strip "customElement")) where
  runes := runes_change syn co c b
  ce := by
    show (b || elementFlag syn (c.options.map (strip "customElement"))) =
      ((CheckOptions.ofCompile co).customElement || elementFlag syn c.options)
    rw [elementFlag_strip, hb, Bool.or_false]

/-- The errors of `check` (sec-diagnostic-codes): comments of JavaScript remove warnings only. -/
theorem mem_check_error {o : CheckOptions} {d : Diagnostic} (hd : d.severity = .error) :
    d ∈ check syn st o c ↔ d ∈ (mkCtx syn st o c).base ++ (mkCtx syn st o c).checkClassNames := by
  unfold check
  rw [List.mem_filter]
  refine and_iff_left ?_
  unfold Ctx.suppressed
  rw [hd]; rfl

theorem check_error_strip {a : Attribute} (hs : Sole "customElement" c.options a)
    (hb : b = ((CheckOptions.ofCompile co).customElement || elementFlag syn c.options))
    {d : Diagnostic} (hd : d.severity = .error) :
    d ∈ check syn st (CheckOptions.ofCompile (withOption co "customElement" b))
        (withoutAttribute c "customElement") ↔ d ∈ check syn st (CheckOptions.ofCompile co) c := by
  have h := same_strip syn st co c b hb
  rw [mem_check_error _ _ _ hd, mem_check_error _ _ _ hd, mkCtx_change]
  have h1 := base_strip h hs
  have h2 := checkClassNames_strip h hs
  exact iff_of_eq (congrArg (d ∈ ·) (congr (congrArg HAppend.hAppend h1) h2))

end ctx

end SvelteElements.Pkg00Front07
