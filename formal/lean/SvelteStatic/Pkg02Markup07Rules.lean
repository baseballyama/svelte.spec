/-
  Annex D.3 (SvelteStatic), work package 02-markup-07: the rules of `XCtx.rules` report no code of
  `check`, except the two warnings about deprecated compile options (sec-diagnostic-codes), so `checkAll` reports such a code exactly where `check` does
  (attr.duplicate, markup.classify.slot-shadowroot). The method is that of `Pkg02Markup06Clean.lean`.
-/
import SvelteStatic.CodesTheorems

namespace SvelteStatic.Pkg02Markup07.Rules

open SvelteCore

/-- A code that `check` does not report, or one of the two warnings about compile options that
    `checkCompileOptions` reports with a code of `check` (sec-diagnostic-codes,
    sec-validatecompileoptions). -/
def ok : AnyCode → Bool
  | .base .options_deprecated_accessors | .base .options_deprecated_immutable => true
  | .base _ => false
  | .ext _ => true

/-- No diagnostic of `l` has a code of `check` (`ok`, sec-diagnostic-codes). -/
def XClean (l : List XDiagnostic) : Prop := ∀ d ∈ l, ok d.code = true

/-- An optional diagnostic does not have a code of `check` (`ok`, sec-diagnostic-codes). -/
def XCleanO (o : Option XDiagnostic) : Prop := ∀ d, o = some d → ok d.code = true

/-- An optional code is not a code of `check` (`ok`, sec-diagnostic-codes). -/
def XCleanC (o : Option XCode) : Prop := ∀ c, o = some c → ok (.ext c) = true

/-- The error or the warnings of the validation of the compile options do not include the codes
    (sec-validatecompileoptions). -/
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
syntax "rules0207" : tactic
macro_rules
  | `(tactic| rules0207) => `(tactic| repeat' (first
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
    refine append (append (append hws ?_) ?_) ?_ <;> rules0207

theorem validateTagName_clean (t : Option String) : XCleanC (XCtx.validateTagName t) := by
  unfold XCtx.validateTagName; rules0207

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
      · rules0207
    · exact nil
  · rules0207

/-! ### The template and the scripts -/

theorem checkCustomElementProps_clean : XClean y.checkCustomElementProps := by
  unfold XCtx.checkCustomElementProps; rules0207
theorem checkStructure_clean : XClean y.checkStructure := by unfold XCtx.checkStructure; rules0207
theorem checkElements_clean : XClean y.checkElements := by
  unfold XCtx.checkElements XCtx.elementDiags; rules0207
theorem validateBindTarget_clean (d : Directive) (e : Element) (en : String) :
    XCleanC (XCtx.validateBindTarget d e en) := by
  unfold XCtx.validateBindTarget; rules0207
  all_goals
    rename_i heq
    intro c' h'
    cases h'
    repeat' split at heq
    all_goals first | (cases heq; done) | (cases heq; rfl)
theorem checkBindings_clean : XClean y.checkBindings := by
  have h := validateBindTarget_clean
  unfold XCtx.checkBindings; rules0207
  all_goals exact h _ _ _
theorem checkRuneUsage_clean : XClean y.checkRuneUsage := by
  unfold XCtx.checkRuneUsage; rules0207
theorem checkTags_clean : XClean y.checkTags := by
  unfold XCtx.checkTags XCtx.renderDiags XCtx.debugDiags; rules0207
theorem checkCustomRenderer_clean : XClean y.checkCustomRenderer := by
  unfold XCtx.checkCustomRenderer; rules0207
theorem checkTypeScript_clean : XClean y.checkTypeScript := by unfold XCtx.checkTypeScript; rules0207
theorem checkBidi_clean : XClean y.checkBidi := by unfold XCtx.checkBidi; rules0207
theorem ignoreWordCode_clean (w : String) : XCleanC (ignoreWordCode w) := by
  unfold ignoreWordCode; rules0207
theorem wordDiags_clean (d : String) (sp : Span) : XClean (y.wordDiags d sp) := by
  have h := ignoreWordCode_clean
  unfold XCtx.wordDiags; rules0207
  all_goals exact h _
theorem checkIgnoreWords_clean : XClean y.checkIgnoreWords := by
  have h := wordDiags_clean y
  unfold XCtx.checkIgnoreWords XCtx.htmlIgnoreDiags; rules0207
  all_goals exact h _ _

theorem complexDiags_clean (c : CssComplexSelector) (b : Bool) : XClean (Css.complexDiags c b) := by
  unfold Css.complexDiags; rules0207
theorem ruleDiags_clean (a b : Bool) (l : CssSelectorList) (bl : List CssNode) (sp : Span) :
    XClean (Css.ruleDiags a b l bl sp) := by
  have h := complexDiags_clean
  unfold Css.ruleDiags; rules0207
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

theorem checkPlacement_clean : XClean y.checkPlacement := by
  unfold XCtx.checkPlacement XCtx.elementPlacement XCtx.textPlacement XCtx.placementDiag; rules0207

theorem checkAutoClosed_clean : XClean y.checkAutoClosed := by unfold XCtx.checkAutoClosed; rules0207

/-- No rule of `XCtx.rules` reports a code of `check`, except the two of `ok` (sec-diagnostic-codes). -/
theorem rules_clean : XClean y.rules := by
  intro d h
  unfold XCtx.rules at h
  simp only [List.mem_append, or_assoc] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact checkCompileOptions_clean _ d h
  · exact checkOptionsAttributes_clean _ d h
  · exact checkCustomElementProps_clean _ d h
  · exact checkStructure_clean _ d h
  · exact checkPlacement_clean _ d h
  · exact checkAutoClosed_clean _ d h
  · exact checkElements_clean _ d h
  · exact checkBindings_clean _ d h
  · exact checkTags_clean _ d h
  · exact checkCustomRenderer_clean _ d h
  · exact checkRuneUsage_clean _ d h
  · exact checkTypeScript_clean _ d h
  · exact checkBidi_clean _ d h
  · exact checkIgnoreWords_clean _ d h
  · exact flatMap (fun _ => nodesDiags_clean _ _ _) d h

end SvelteStatic.Pkg02Markup07.Rules
