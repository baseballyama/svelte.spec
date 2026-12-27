/-
  Annex D.8 (SvelteStyle), work package 17-styling-12: which rules of `checkAll` can report the early errors
  of style sheets (sec-style-early-errors-list): only `Css.sheetDiags`, on the top-level `style` elements
  (css.nested-style.as-is). `XClean l` says that no diagnostic of `l` has one of these codes. The proofs are
  those of `SvelteStatic/Pkg02Markup06Clean.lean` for another set of codes.
-/
import SvelteStatic.CodesTheorems

namespace SvelteStyle.Pkg17Styling12.Clean

open SvelteCore SvelteStatic

/-- The early errors of a style sheet (sec-style-early-errors-list). -/
def isCss : XCode → Bool
  | .css_global_block_invalid_combinator | .css_global_block_invalid_declaration
  | .css_global_block_invalid_list | .css_global_block_invalid_modifier
  | .css_global_block_invalid_modifier_start | .css_global_block_invalid_placement
  | .css_global_invalid_placement | .css_global_invalid_selector
  | .css_global_invalid_selector_list | .css_nesting_selector_invalid_placement
  | .css_selector_invalid | .css_type_selector_invalid_placement => true
  | _ => false

/-- A code other than the early errors of a style sheet (sec-style-early-errors-list). -/
def ok : AnyCode → Bool
  | .ext c => !isCss c
  | _ => true

/-- No diagnostic of `l` has an early error of a style sheet (sec-style-early-errors-list). -/
def XClean (l : List XDiagnostic) : Prop := ∀ d ∈ l, ok d.code = true

/-- An optional diagnostic does not have an early error of a style sheet (sec-style-early-errors-list). -/
def XCleanO (o : Option XDiagnostic) : Prop := ∀ d, o = some d → ok d.code = true

/-- An optional code is not an early error of a style sheet (sec-style-early-errors-list). -/
def XCleanC (o : Option XCode) : Prop := ∀ c, o = some c → ok (.ext c) = true

/-- The error or the warnings of the validation of the compile options do not include the codes
    (sec-style-early-errors-list, sec-validatecompileoptions). -/
def XCleanE : Except XCode (List AnyCode) → Prop
  | .error c => ok (.ext c) = true
  | .ok l => ∀ c ∈ l, ok c = true

theorem nil : XClean [] := fun _ h => by cases h

theorem cons {d : XDiagnostic} {l : List XDiagnostic} (h : ok d.code = true) (hl : XClean l) :
    XClean (d :: l) := by
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact h
  · exact hl e he

theorem append {l l' : List XDiagnostic} (h : XClean l) (h' : XClean l') : XClean (l ++ l') := by
  intro d hd
  rcases List.mem_append.mp hd with hd | hd
  · exact h d hd
  · exact h' d hd

theorem flatMap {α : Type} {l : List α} {f : α → List XDiagnostic} (h : ∀ a, XClean (f a)) :
    XClean (l.flatMap f) := by
  intro d hd
  obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hd
  exact h a d ha

theorem map {α : Type} {l : List α} {f : α → XDiagnostic} (h : ∀ a, ok (f a).code = true) :
    XClean (l.map f) := by
  intro d hd
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hd
  exact h a

theorem filterMap {α : Type} {l : List α} {f : α → Option XDiagnostic} (h : ∀ a, XCleanO (f a)) :
    XClean (l.filterMap f) := by
  intro d hd
  obtain ⟨a, _, ha⟩ := List.mem_filterMap.mp hd
  exact h a d ha

theorem warn {ign : List String} {code : XCode} {sp : Span} (h : ok (.ext code) = true) :
    XClean (XCtx.warn ign code sp) := by
  unfold XCtx.warn
  split
  · exact nil
  · exact cons h nil

theorem noneO : XCleanO none := fun _ h => by cases h
theorem someO {d : XDiagnostic} (h : ok d.code = true) : XCleanO (some d) := by
  intro e he; cases he; exact h
theorem noneC : XCleanC none := fun _ h => by cases h
theorem someC {c : XCode} (h : ok (.ext c) = true) : XCleanC (some c) := by
  intro e he; cases he; exact h

theorem mapO {o : Option XCode} {sp : Span} (h : XCleanC o) : XCleanO (o.map (xdiag · sp)) := by
  intro d hd
  cases o with
  | none => cases hd
  | some c => cases hd; exact h c rfl

theorem toListMap {o : Option XCode} {sp : Span} (h : XCleanC o) :
    XClean (o.toList.map (fun c => xdiag c sp)) := by
  intro d hd
  cases o with
  | none => cases hd
  | some c =>
    simp only [Option.toList, List.map_cons, List.map_nil, List.mem_singleton] at hd
    subst hd; exact h c rfl

/-- Decides `XClean` by the structure of the list: every diagnostic in it is written with its
    code. -/
syntax "clean1712" : tactic
macro_rules
  | `(tactic| clean1712) => `(tactic| repeat' (first
      | assumption
      | with_reducible exact nil
      | with_reducible exact noneO
      | with_reducible exact noneC
      | with_reducible exact warn rfl
      | with_reducible exact someO rfl
      | with_reducible exact someC rfl
      | with_reducible exact map (fun _ => rfl)
      | with_reducible refine append ?_ ?_
      | with_reducible refine cons rfl ?_
      | with_reducible refine flatMap (fun _ => ?_)
      | with_reducible refine filterMap (fun _ => ?_)
      | with_reducible refine toListMap ?_
      | with_reducible refine mapO ?_
      | split
      | dsimp only))

/-! ### The compile options -/

theorem validateFlat_clean (rows : List (String × Options.Accept)) (o : OptValue) :
    XCleanE (Options.validateFlat rows o) := by
  unfold Options.validateFlat
  split
  · split
    · rfl
    · split
      · rfl
      · intro c hc; cases hc
  · rfl

theorem checkValue_clean (a : Options.Accept) (v : OptValue) : XCleanE (Options.checkValue a v) := by
  unfold Options.checkValue
  split
  · intro c hc; cases hc
  · split
    · exact validateFlat_clean _ _
    · exact validateFlat_clean _ _
    · split
      · intro c hc; cases hc
      · rfl

theorem foldlM_clean (o : OptValue) : ∀ (rows : List (String × Options.Accept)) (acc : List AnyCode),
    (∀ c ∈ acc, ok c = true) →
    XCleanE (rows.foldlM (fun acc (k, a) => do
      let w ← Options.checkValue a (o.get k)
      pure (acc ++ w)) acc)
  | [], acc, h => h
  | (k, a) :: rows, acc, h => by
    rw [List.foldlM_cons]
    have hv := checkValue_clean a (o.get k)
    dsimp only
    cases hc : Options.checkValue a (o.get k) with
    | error e => rw [hc] at hv; exact hv
    | ok w =>
      rw [hc] at hv
      show XCleanE (List.foldlM _ (acc ++ w) rows)
      refine foldlM_clean o rows (acc ++ w) ?_
      intro c hc'
      rcases List.mem_append.mp hc' with h' | h'
      · exact h c h'
      · exact hv c h'

theorem validate_clean (o : OptValue) : XCleanE (Options.validate o) := by
  unfold Options.validate
  split
  · rename_i ps
    split
    · rfl
    · have hf := foldlM_clean (.object ps) Options.topRows [] (fun _ h => by cases h)
      revert hf
      generalize (List.foldlM _ _ _ : Except XCode (List AnyCode)) = r
      intro hf
      cases r with
      | error e => exact hf
      | ok ws =>
        simp only [bind, Except.bind]
        split
        · rfl
        · intro c hc
          rcases List.mem_append.mp hc with hc | hc
          · rcases List.mem_append.mp hc with hc | hc
            · exact hf c hc
            · obtain ⟨⟨k, c'⟩, hm, hc⟩ := List.mem_filterMap.mp hc
              split at hc
              · cases hc
                simp only [Options.removedWarnings, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
                  or_false] at hm
                rcases hm with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
              · cases hc
          · unfold Options.otherWarnings at hc
            simp only [List.mem_append] at hc
            rcases hc with (hc | hc) | hc <;> split at hc <;>
              first | (cases hc; done) | (rw [List.mem_singleton] at hc; subst hc; rfl)
  · rfl

variable (y : XCtx)

theorem checkCompileOptions_clean : XClean y.checkCompileOptions := by
  have h := validate_clean y.co
  unfold XCtx.checkCompileOptions
  split
  · rename_i c hc; rw [hc] at h; exact cons h nil
  · rename_i ws hw
    rw [hw] at h
    have hws : XClean (ws.map (fun c => (⟨c, noSpan⟩ : XDiagnostic))) := by
      intro d hd
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
      exact h c hc
    dsimp only
    refine append (append (append hws ?_) ?_) ?_ <;> clean1712

theorem validateTagName_clean (t : Option String) : XCleanC (XCtx.validateTagName t) := by
  unfold XCtx.validateTagName; clean1712

theorem ite_error {α : Type} {b : Bool} {c c' : XCode} {e : Except XCode α}
    (h : (if (!b) = true then .error c' else e) = .error c) (h' : ok (.ext c') = true)
    (he : e = .error c → ok (.ext c) = true) : ok (.ext c) = true := by
  cases b
  · cases h; exact h'
  · exact he h

theorem readCustomElement_clean (a : Attribute) {c : XCode} (h : y.readCustomElement a = .error c) :
    ok (.ext c) = true := by
  have ht := validateTagName_clean
  unfold XCtx.readCustomElement at h
  split at h
  · cases h; rfl
  · split at h
    · cases h
    · dsimp only at h
      split at h
      · rename_i hv; cases h; exact ht _ _ hv
      · cases h
    · split at h
      · cases h
      · split at h
        · cases h; rfl
        · dsimp only at h
          split at h
          · rename_i hv
            cases h
            split at hv
            · split at hv
              · exact ht _ _ hv
              · cases hv; rfl
            · cases hv
          · refine ite_error h rfl (fun h => ?_)
            refine ite_error h rfl (fun h => ?_)
            cases h
      · cases h; rfl

theorem checkOptionsAttributes_clean : XClean y.checkOptionsAttributes := by
  unfold XCtx.checkOptionsAttributes
  refine append ?_ ?_
  · split
    · split
      · rename_i hc; exact cons (readCustomElement_clean y _ hc) nil
      · clean1712
    · exact nil
  · clean1712

/-! ### The template and the scripts -/

theorem checkCustomElementProps_clean : XClean y.checkCustomElementProps := by
  unfold XCtx.checkCustomElementProps; clean1712
theorem checkStructure_clean : XClean y.checkStructure := by unfold XCtx.checkStructure; clean1712
theorem checkPlacement_clean : XClean y.checkPlacement := by
  unfold XCtx.checkPlacement XCtx.elementPlacement XCtx.textPlacement XCtx.placementDiag; clean1712
theorem checkAutoClosed_clean : XClean y.checkAutoClosed := by unfold XCtx.checkAutoClosed; clean1712
theorem checkElements_clean : XClean y.checkElements := by
  unfold XCtx.checkElements XCtx.elementDiags; clean1712
theorem validateBindTarget_clean (d : Directive) (e : Element) (en : String) :
    XCleanC (XCtx.validateBindTarget d e en) := by
  unfold XCtx.validateBindTarget; clean1712
  all_goals
    rename_i heq
    intro c' h'
    cases h'
    repeat' split at heq
    all_goals first | (cases heq; done) | (cases heq; rfl)
theorem checkBindings_clean : XClean y.checkBindings := by
  have h := validateBindTarget_clean
  unfold XCtx.checkBindings; clean1712
  all_goals exact h _ _ _
theorem checkRuneUsage_clean : XClean y.checkRuneUsage := by
  unfold XCtx.checkRuneUsage; clean1712
theorem checkTags_clean : XClean y.checkTags := by
  unfold XCtx.checkTags XCtx.renderDiags XCtx.debugDiags; clean1712
theorem checkCustomRenderer_clean : XClean y.checkCustomRenderer := by
  unfold XCtx.checkCustomRenderer; clean1712
theorem checkTypeScript_clean : XClean y.checkTypeScript := by unfold XCtx.checkTypeScript; clean1712
theorem checkBidi_clean : XClean y.checkBidi := by unfold XCtx.checkBidi; clean1712
theorem ignoreWordCode_clean (w : String) : XCleanC (ignoreWordCode w) := by
  unfold ignoreWordCode; clean1712
theorem wordDiags_clean (d : String) (sp : Span) : XClean (y.wordDiags d sp) := by
  have h := ignoreWordCode_clean
  unfold XCtx.wordDiags; clean1712
  all_goals exact h _
theorem checkIgnoreWords_clean : XClean y.checkIgnoreWords := by
  have h := wordDiags_clean y
  unfold XCtx.checkIgnoreWords XCtx.htmlIgnoreDiags; clean1712
  all_goals exact h _ _

/-! ## The errors of chapter 17 -/

theorem rules_css {d : XDiagnostic} {x : XCode} (hc : d.code = .ext x) (hx : isCss x = true) :
    d ∈ y.rules ↔ ∃ s ∈ y.x.c.styles, d ∈ Css.sheetDiags s.sheet := by
  have no : ∀ {l : List XDiagnostic}, XClean l → ¬ d ∈ l := by
    intro l hl h
    have := hl _ h
    rw [hc] at this
    simp [ok, hx] at this
  unfold XCtx.rules
  simp only [List.mem_append, no (checkCompileOptions_clean _), no (checkOptionsAttributes_clean _),
    no (checkCustomElementProps_clean _), no (checkStructure_clean _), no (checkPlacement_clean _),
    no (checkAutoClosed_clean _), no (checkElements_clean _), no (checkBindings_clean _), no (checkTags_clean _),
    no (checkRuneUsage_clean _), no (checkCustomRenderer_clean _), no (checkTypeScript_clean _),
    no (checkBidi_clean _), no (checkIgnoreWords_clean _), false_or, List.mem_flatMap]

/-- **The early errors of chapter 17 are those of the top-level `style` elements** (css.nested-style.as-is,
    sec-style-early-errors-list): a diagnostic with one of their codes is reported exactly when `sheetDiags` gives
    it for the style sheet of a style of the component. `c.styles` has the top-level `style` elements only
    (`Pkg01SourceText06.styles_outside`), so no content of a nested `style` element, valid CSS or not, and no
    other part of the template can add or remove one. -/
theorem checkAll_css (syn : JsSyntax) (st : JsStatic) (jc : JsCodes) (co : OptValue) (filtered : List String)
    (c : Component) {d : XDiagnostic} {x : XCode} (hc : d.code = .ext x) (hx : isCss x = true) :
    d ∈ checkAll syn st jc co filtered c ↔ ∃ s ∈ c.styles, d ∈ Css.sheetDiags s.sheet := by
  have hs : d.severity = .error := by
    unfold XDiagnostic.severity; rw [hc]; cases x <;> first | rfl | cases hx
  have hw : (d.severity == Severity.warning) = false := by rw [hs]; rfl
  have he : XCtx.rendererExempt d.code = false := by
    rw [hc]; cases x <;> first | rfl | cases hx
  have hb : ¬ d ∈ (check syn st (CheckOptions.ofCompile co) c).map XDiagnostic.ofBase := by
    intro h
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp h
    cases hc
  have key := rules_css (⟨mkCtx syn st (CheckOptions.ofCompile co) c, jc, co⟩ : XCtx) hc hx
  unfold checkAll
  dsimp only
  rw [List.mem_filter, hw]
  split
  · simp only [List.mem_filter, List.mem_append, hb, he, hw, false_or, Bool.false_and, Bool.not_false, and_true]
    exact key
  · simp only [List.mem_filter, List.mem_append, hb, hw, false_or, Bool.false_and, Bool.not_false, and_true]
    exact key

end SvelteStyle.Pkg17Styling12.Clean
