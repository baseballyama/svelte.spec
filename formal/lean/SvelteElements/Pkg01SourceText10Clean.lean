/-
  Annex D.12 (SvelteElements), package 01-source-text-10: which rule of `checkAll` can report the five
  codes of ReadCustomElementOption (sec-readcustomelementoption).

  `XClean l` says that no diagnostic of `l` has one of the codes. Every group of `XCtx.rules` other than
  `XCtx.checkOptionsAttributes` is clean (`mem_rules`). The lemmas have the form of those of
  `Pkg19CustomElements02Clean.lean`, for other codes.
-/
import SvelteElements.Pkg19CustomElements02

namespace SvelteElements.Pkg01SourceText10.XClean

open SvelteCore SvelteStatic

/-- A code other than the five codes of ReadCustomElementOption (sec-readcustomelementoption). -/
def ok : AnyCode → Bool
  | .ext .svelte_options_invalid_customelement | .ext .svelte_options_invalid_tagname
  | .ext .svelte_options_reserved_tagname | .ext .svelte_options_invalid_customelement_props
  | .ext .svelte_options_invalid_customelement_shadow => false
  | _ => true

/-- No diagnostic of `l` has one of the codes (sec-readcustomelementoption). -/
def XClean (l : List XDiagnostic) : Prop := ∀ d ∈ l, ok d.code = true

/-- An optional diagnostic does not have one of the codes (sec-readcustomelementoption). -/
def XCleanO (o : Option XDiagnostic) : Prop := ∀ d, o = some d → ok d.code = true

/-- An optional code is not one of the codes (sec-readcustomelementoption). -/
def XCleanC (o : Option XCode) : Prop := ∀ c, o = some c → ok (.ext c) = true

/-- The error or the warnings of the validation of the compile options do not include one of the
    codes (sec-readcustomelementoption, sec-validatecompileoptions). -/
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
syntax "xclean_value" : tactic
macro_rules
  | `(tactic| xclean_value) => `(tactic| repeat' (first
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
    refine append (append (append hws ?_) ?_) ?_ <;> xclean_value

theorem checkRuneUsage_clean : XClean y.checkRuneUsage := by
  unfold XCtx.checkRuneUsage; xclean_value

/-! ### The template and the scripts -/

theorem checkCustomElementProps_clean : XClean y.checkCustomElementProps := by
  unfold XCtx.checkCustomElementProps; xclean_value
theorem checkStructure_clean : XClean y.checkStructure := by unfold XCtx.checkStructure; xclean_value
theorem checkPlacement_clean : XClean y.checkPlacement := by
  unfold XCtx.checkPlacement XCtx.elementPlacement XCtx.textPlacement XCtx.placementDiag; xclean_value
theorem checkAutoClosed_clean : XClean y.checkAutoClosed := by unfold XCtx.checkAutoClosed; xclean_value
theorem checkElements_clean : XClean y.checkElements := by
  unfold XCtx.checkElements XCtx.elementDiags; xclean_value
theorem validateBindTarget_clean (d : Directive) (e : Element) (en : String) :
    XCleanC (XCtx.validateBindTarget d e en) := by
  unfold XCtx.validateBindTarget
  dsimp only
  split
  · exact someC rfl
  · split
    · rename_i h; intro c' hc; cases hc
      split at h <;> split at h <;> first | (cases h; done) | (cases h; rfl)
    · split
      · rename_i h; intro c' hc; cases hc
        repeat' split at h
        all_goals first | (cases h; done) | (cases h; rfl)
      · xclean_value
theorem checkBindings_clean : XClean y.checkBindings := by
  have h := validateBindTarget_clean
  unfold XCtx.checkBindings; xclean_value
  all_goals exact h _ _ _
theorem checkTags_clean : XClean y.checkTags := by
  unfold XCtx.checkTags XCtx.renderDiags XCtx.debugDiags; xclean_value
theorem checkCustomRenderer_clean : XClean y.checkCustomRenderer := by
  unfold XCtx.checkCustomRenderer; xclean_value
theorem checkTypeScript_clean : XClean y.checkTypeScript := by unfold XCtx.checkTypeScript; xclean_value
theorem checkBidi_clean : XClean y.checkBidi := by unfold XCtx.checkBidi; xclean_value
theorem ignoreWordCode_clean (w : String) : XCleanC (ignoreWordCode w) := by
  unfold ignoreWordCode; xclean_value
theorem wordDiags_clean (d : String) (sp : Span) : XClean (y.wordDiags d sp) := by
  have h := ignoreWordCode_clean
  unfold XCtx.wordDiags; xclean_value
  all_goals exact h _
theorem checkIgnoreWords_clean : XClean y.checkIgnoreWords := by
  have h := wordDiags_clean y
  unfold XCtx.checkIgnoreWords XCtx.htmlIgnoreDiags; xclean_value
  all_goals exact h _ _

theorem complexDiags_clean (c : CssComplexSelector) (b : Bool) : XClean (Css.complexDiags c b) := by
  unfold Css.complexDiags; xclean_value
theorem ruleDiags_clean (a b : Bool) (l : CssSelectorList) (bl : List CssNode) (sp : Span) :
    XClean (Css.ruleDiags a b l bl sp) := by
  have h := complexDiags_clean
  unfold Css.ruleDiags; xclean_value
  all_goals exact h _ _

mutual
theorem nodesDiags_clean (a b : Bool) : ∀ l, XClean (Css.nodesDiags a b l)
  | [] => by simp only [Css.nodesDiags]; exact nil
  | n :: ns => by
    simp only [Css.nodesDiags]
    exact append (nodeDiags_clean a b n) (nodesDiags_clean a b ns)
theorem nodeDiags_clean (a b : Bool) : ∀ n, XClean (Css.nodeDiags a b n)
  | .rule ⟨l, block, sp⟩ => by
    simp only [Css.nodeDiags]
    exact append (ruleDiags_clean _ _ _ _ _) (nodesDiags_clean _ _ block)
  | .atRule ⟨_, _, some block, _⟩ => by simp only [Css.nodeDiags]; exact nodesDiags_clean a b block
  | .atRule ⟨_, _, none, _⟩ => by simp only [Css.nodeDiags]; exact nil
  | .declaration _ => by simp only [Css.nodeDiags]; exact nil
end

/-- Only `XCtx.checkOptionsAttributes` reports the codes of ReadCustomElementOption
    (sec-readcustomelementoption). -/
theorem mem_rules {d : XDiagnostic} (hd : ok d.code = false) :
    d ∈ y.rules ↔ d ∈ y.checkOptionsAttributes := by
  have no : ∀ {l : List XDiagnostic}, XClean l → (d ∈ l) = False := by
    intro l hl; refine eq_false fun h => ?_
    rw [hl d h] at hd; cases hd
  have hcss : (d ∈ y.x.c.styles.flatMap (fun s => Css.sheetDiags s.sheet)) = False :=
    no (flatMap (fun _ => nodesDiags_clean _ _ _))
  unfold XCtx.rules
  simp only [List.mem_append, no (checkCompileOptions_clean y), no (checkRuneUsage_clean y),
    no (checkCustomElementProps_clean y), no (checkStructure_clean y), no (checkPlacement_clean y),
    no (checkAutoClosed_clean y), no (checkElements_clean y), no (checkBindings_clean y),
    no (checkTags_clean y), no (checkCustomRenderer_clean y), no (checkTypeScript_clean y),
    no (checkBidi_clean y), no (checkIgnoreWords_clean y), hcss, false_or, or_false]

end SvelteElements.Pkg01SourceText10.XClean
