/-
  Annex D.5 (SvelteStatic), package 11-bindings-03: no group of rules of `checkAll` other than
  `XCtx.checkBindings` reports one of the six codes of ValidateBindTarget (sec-validatebindtarget):
  `bind_invalid_name`, `bind_invalid_target`, `attribute_invalid_type`, `attribute_invalid_multiple`,
  `attribute_contenteditable_missing` and `attribute_contenteditable_dynamic`. The proof has the form of
  that of `Pkg16SpecialElements02Names.lean`, which is for the first two codes. `mem_checkAll_iff` is the
  result.
-/
import SvelteStatic.ScopedCommand

namespace SvelteStatic.Pkg11Bindings03

open SvelteCore

namespace Clean

/-- A code other than the six codes of ValidateBindTarget (sec-validatebindtarget). -/
def ok : AnyCode → Bool
  | .ext .bind_invalid_name | .ext .bind_invalid_target | .ext .attribute_invalid_type
  | .ext .attribute_invalid_multiple | .ext .attribute_contenteditable_missing
  | .ext .attribute_contenteditable_dynamic => false
  | _ => true

/-- No diagnostic of `l` has one of the six codes (sec-bind-targets-early-errors). -/
def XClean (l : List XDiagnostic) : Prop := ∀ d ∈ l, ok d.code = true

/-- An optional diagnostic does not have one of the six codes (sec-bind-targets-early-errors). -/
def XCleanO (o : Option XDiagnostic) : Prop := ∀ d, o = some d → ok d.code = true

/-- An optional code is not one of the six codes (sec-bind-targets-early-errors). -/
def XCleanC (o : Option XCode) : Prop := ∀ c, o = some c → ok (.ext c) = true

/-- The error or the warnings of the validation of the compile options do not include the codes
    (sec-bind-targets-early-errors, sec-validatecompileoptions). -/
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
syntax "names1103" : tactic
macro_rules
  | `(tactic| names1103) => `(tactic| repeat' (first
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
    refine append (append (append hws ?_) ?_) ?_ <;> names1103

theorem validateTagName_clean (t : Option String) : XCleanC (XCtx.validateTagName t) := by
  unfold XCtx.validateTagName; names1103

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
      · names1103
    · exact nil
  · names1103

/-! ### The template and the scripts -/

theorem checkCustomElementProps_clean : XClean y.checkCustomElementProps := by
  unfold XCtx.checkCustomElementProps; names1103
theorem checkStructure_clean : XClean y.checkStructure := by unfold XCtx.checkStructure; names1103
theorem checkPlacement_clean : XClean y.checkPlacement := by
  unfold XCtx.checkPlacement XCtx.elementPlacement XCtx.textPlacement XCtx.placementDiag; names1103
theorem checkAutoClosed_clean : XClean y.checkAutoClosed := by unfold XCtx.checkAutoClosed; names1103
theorem checkElements_clean : XClean y.checkElements := by
  unfold XCtx.checkElements XCtx.elementDiags; names1103
theorem checkRuneUsage_clean : XClean y.checkRuneUsage := by
  unfold XCtx.checkRuneUsage; names1103
theorem checkTags_clean : XClean y.checkTags := by
  unfold XCtx.checkTags XCtx.renderDiags XCtx.debugDiags; names1103
theorem checkCustomRenderer_clean : XClean y.checkCustomRenderer := by
  unfold XCtx.checkCustomRenderer; names1103
theorem checkTypeScript_clean : XClean y.checkTypeScript := by unfold XCtx.checkTypeScript; names1103
theorem checkBidi_clean : XClean y.checkBidi := by unfold XCtx.checkBidi; names1103
theorem ignoreWordCode_clean (w : String) : XCleanC (ignoreWordCode w) := by
  unfold ignoreWordCode; names1103
theorem wordDiags_clean (d : String) (sp : Span) : XClean (y.wordDiags d sp) := by
  have h := ignoreWordCode_clean
  unfold XCtx.wordDiags; names1103
  all_goals exact h _
theorem checkIgnoreWords_clean : XClean y.checkIgnoreWords := by
  have h := wordDiags_clean y
  unfold XCtx.checkIgnoreWords XCtx.htmlIgnoreDiags; names1103
  all_goals exact h _ _

theorem complexDiags_clean (c : CssComplexSelector) (b : Bool) : XClean (Css.complexDiags c b) := by
  unfold Css.complexDiags; names1103
theorem ruleDiags_clean (a b : Bool) (l : CssSelectorList) (bl : List CssNode) (sp : Span) :
    XClean (Css.ruleDiags a b l bl sp) := by
  have h := complexDiags_clean
  unfold Css.ruleDiags; names1103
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

end Clean

open Clean

/-- The six codes of ValidateBindTarget (sec-validatebindtarget). -/
def targetCodes : List XCode :=
  [.bind_invalid_name, .bind_invalid_target, .attribute_invalid_type, .attribute_invalid_multiple,
    .attribute_contenteditable_missing, .attribute_contenteditable_dynamic]

theorem not_ok {k : XCode} (h : k ∈ targetCodes) : ok (.ext k) = false := by
  simp only [targetCodes, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- They are compile errors, and no custom renderer component is exempt from them
    (sec-diagnostic-codes). -/
theorem error_code {k : XCode} (h : k ∈ targetCodes) (s : Span) :
    (xdiag k s).severity = .error ∧ XCtx.rendererExempt (.ext k) = false := by
  simp only [targetCodes, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

theorem not_clean {l : List XDiagnostic} (h : XClean l) {k : XCode} (hk : k ∈ targetCodes) (s : Span) :
    xdiag k s ∉ l := fun hd => by
  have := h _ hd
  rw [show (xdiag k s).code = .ext k from rfl, not_ok hk] at this; cases this

/-- **The codes of ValidateBindTarget in the output of `check-codes`** (sec-validatebindtarget): they
    are reported exactly when the rule for bindings reports them. No filter removes them, and no
    other rule reports them. -/
theorem mem_checkAll_iff (syn : JsSyntax) (st : JsStatic) (jc : JsCodes) (co : OptValue)
    (filtered : List String) (c : Component) {k : XCode} (hk : k ∈ targetCodes) (s : Span) :
    xdiag k s ∈ checkAll syn st jc co filtered c ↔
      xdiag k s ∈ (XCtx.mk (mkCtx syn st (CheckOptions.ofCompile co) c) jc co).checkBindings := by
  obtain ⟨hsev, hex⟩ := error_code hk s
  have hbase : xdiag k s ∉ (check syn st (CheckOptions.ofCompile co) c).map XDiagnostic.ofBase := by
    intro h; obtain ⟨_, _, h⟩ := List.mem_map.mp h; cases h
  have hr : xdiag k s ∈ checkAll syn st jc co filtered c ↔
      xdiag k s ∈ (XCtx.mk (mkCtx syn st (CheckOptions.ofCompile co) c) jc co).rules := by
    have hw : ((xdiag k s).severity == .warning) = false := by rw [hsev]; rfl
    have hex' : XCtx.rendererExempt (xdiag k s).code = false := hex
    unfold checkAll
    dsimp only
    split <;>
      simp only [List.mem_filter, List.mem_append, hbase, false_or, hw, hex', Bool.false_and,
        Bool.not_false, and_true]
  rw [hr]
  unfold XCtx.rules
  simp only [List.mem_append]
  constructor
  · rintro ((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
    · exact (not_clean (checkCompileOptions_clean _) hk s h).elim
    · exact (not_clean (checkOptionsAttributes_clean _) hk s h).elim
    · exact (not_clean (checkCustomElementProps_clean _) hk s h).elim
    · exact (not_clean (checkStructure_clean _) hk s h).elim
    · exact (not_clean (checkPlacement_clean _) hk s h).elim
    · exact (not_clean (checkAutoClosed_clean _) hk s h).elim
    · exact (not_clean (checkElements_clean _) hk s h).elim
    · exact h
    · exact (not_clean (checkTags_clean _) hk s h).elim
    · exact (not_clean (checkCustomRenderer_clean _) hk s h).elim
    · exact (not_clean (checkRuneUsage_clean _) hk s h).elim
    · exact (not_clean (checkTypeScript_clean _) hk s h).elim
    · exact (not_clean (checkBidi_clean _) hk s h).elim
    · exact (not_clean (checkIgnoreWords_clean _) hk s h).elim
    · exact (not_clean (Clean.flatMap (fun _ => nodesDiags_clean _ _ _)) hk s h).elim
  · intro h; simp only [h, true_or, or_true]

/-- **The same for `checkAllScoped`, the function that the subcommand `check-codes` of `svelte-model`
    runs** (sec-annex-d-static-executable). -/
theorem mem_checkAllScoped_iff (syn : JsSyntax) (st : JsStatic) (jc : JsCodes) (co : OptValue)
    (filtered : List String) (c : Component) {k : XCode} (hk : k ∈ targetCodes) (s : Span) :
    xdiag k s ∈ checkAllScoped syn st jc co filtered c ↔
      xdiag k s ∈ (XCtx.mk (mkCtx syn st (CheckOptions.ofCompile co) c) jc co).checkBindings := by
  rw [checkAllScoped_other syn st c jc co filtered rfl, mem_checkAll_iff syn st jc co filtered c hk]

end SvelteStatic.Pkg11Bindings03
