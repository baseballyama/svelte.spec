/-
  Annex D.5 (SvelteStatic), package 04-state-01: `rune_invalid_usage`, the declarations with `$state`,
  `$derived` or `$props` of a component in legacy mode (state.rune.invalid-usage,
  state.rune.invalid-usage-instance), for `checkAll` as a whole. `XClean l` says that no diagnostic
  of `l` has that code; only `XCtx.checkRuneUsage` can report it.
-/
import SvelteStatic.Pkg04State01Component

namespace SvelteStatic.Pkg04State01

open SvelteCore

/-! ## No other group of rules reports the code -/

namespace Usage

/-- A code other than `rune_invalid_usage` (state.rune.invalid-usage). -/
def ok : AnyCode → Bool
  | .ext .rune_invalid_usage => false
  | _ => true

/-- No diagnostic of `l` has the code `rune_invalid_usage` (state.rune.invalid-usage). -/
def XClean (l : List XDiagnostic) : Prop := ∀ d ∈ l, ok d.code = true

/-- An optional diagnostic does not have the code (state.rune.invalid-usage). -/
def XCleanO (o : Option XDiagnostic) : Prop := ∀ d, o = some d → ok d.code = true

/-- An optional code is not the code (state.rune.invalid-usage). -/
def XCleanC (o : Option XCode) : Prop := ∀ c, o = some c → ok (.ext c) = true

/-- The error or the warnings of the validation of the compile options do not include the code
    (state.rune.invalid-usage, sec-validatecompileoptions). -/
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
syntax "xclean" : tactic
macro_rules
  | `(tactic| xclean) => `(tactic| repeat' (first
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
    refine append (append (append hws ?_) ?_) ?_ <;> xclean

theorem validateTagName_clean (t : Option String) : XCleanC (XCtx.validateTagName t) := by
  unfold XCtx.validateTagName; xclean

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
      · xclean
    · exact nil
  · xclean

/-! ### The template and the scripts -/

theorem checkCustomElementProps_clean : XClean y.checkCustomElementProps := by
  unfold XCtx.checkCustomElementProps; xclean
theorem checkStructure_clean : XClean y.checkStructure := by unfold XCtx.checkStructure; xclean
theorem checkPlacement_clean : XClean y.checkPlacement := by
  unfold XCtx.checkPlacement XCtx.elementPlacement XCtx.textPlacement XCtx.placementDiag; xclean
theorem checkAutoClosed_clean : XClean y.checkAutoClosed := by unfold XCtx.checkAutoClosed; xclean
theorem checkElements_clean : XClean y.checkElements := by
  unfold XCtx.checkElements XCtx.elementDiags; xclean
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
      · xclean
theorem checkBindings_clean : XClean y.checkBindings := by
  have h := validateBindTarget_clean
  unfold XCtx.checkBindings; xclean
  all_goals exact h _ _ _
theorem checkTags_clean : XClean y.checkTags := by
  unfold XCtx.checkTags XCtx.renderDiags XCtx.debugDiags; xclean
theorem checkCustomRenderer_clean : XClean y.checkCustomRenderer := by
  unfold XCtx.checkCustomRenderer; xclean
theorem checkTypeScript_clean : XClean y.checkTypeScript := by unfold XCtx.checkTypeScript; xclean
theorem checkBidi_clean : XClean y.checkBidi := by unfold XCtx.checkBidi; xclean
theorem ignoreWordCode_clean (w : String) : XCleanC (ignoreWordCode w) := by
  unfold ignoreWordCode; xclean
theorem wordDiags_clean (d : String) (sp : Span) : XClean (y.wordDiags d sp) := by
  have h := ignoreWordCode_clean
  unfold XCtx.wordDiags; xclean
  all_goals exact h _
theorem checkIgnoreWords_clean : XClean y.checkIgnoreWords := by
  have h := wordDiags_clean y
  unfold XCtx.checkIgnoreWords XCtx.htmlIgnoreDiags; xclean
  all_goals exact h _ _

theorem complexDiags_clean (c : CssComplexSelector) (b : Bool) : XClean (Css.complexDiags c b) := by
  unfold Css.complexDiags; xclean
theorem ruleDiags_clean (a b : Bool) (l : CssSelectorList) (bl : List CssNode) (sp : Span) :
    XClean (Css.ruleDiags a b l bl sp) := by
  have h := complexDiags_clean
  unfold Css.ruleDiags; xclean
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

end Usage

open Usage

/-! ## The declarations of legacy mode -/

/-- `UsageDecl x r`: the reference `r` to `$state`, `$derived` or `$props`, unresolved, is the
    identifier callee of a call that is the init of a `VariableDeclarator` (state.rune.invalid-usage,
    state.rune.invalid-usage-instance); the call and the declarator are the site's
    (`JsStatic.site`). -/
def UsageDecl (x : Ctx) (r : RefOcc) : Prop :=
  (r.name = "$state" ∨ r.name = "$derived" ∨ r.name = "$props") ∧ r.binding = none ∧
    ∃ spread o a k t b, x.st.site r.ref.span =
      { x.st.site r.ref.span with steps := [.callee spread o a], parent := .declaratorInit k t b }

/-- In legacy mode every reference to `$state`, `$derived` or `$props` of the component that does
    not resolve to a binding is a store subscription for IsStoreSubscription (sec-store-subscriptions;
    `legacy_dollar_isStoreSub`): so the instance script has no `rune_invalid_usage`
    (state.rune.invalid-usage-instance). -/
theorem legacy_isStoreSubscription {syn : JsSyntax} {st : JsStatic} {o : CheckOptions}
    {c : Component} {r : RefOcc} (hm : determineMode syn st o c = .legacy)
    (hr : r ∈ refOccs syn st c)
    (hn : r.name = "$state" ∨ r.name = "$derived" ∨ r.name = "$props") (hb : r.binding = none) :
    isStoreSubscription syn st o c r.name = true := by
  have hd : r.isDollar = true := by
    simp only [RefOcc.isDollar, hb]
    rcases hn with hn | hn | hn <;> rw [hn] <;> simp
  have := legacy_dollar_isStoreSub syn st o c r hm hr hd
  unfold RefOcc.isStoreSub at this
  rw [hd, Bool.true_and] at this
  exact this

/-- `rune_invalid_usage` in the rule that reports it. -/
theorem mem_checkRuneUsage {syn : JsSyntax} {st : JsStatic} {o : CheckOptions} {c : Component}
    {jc : JsCodes} {co : OptValue} {s : Span} :
    xdiag .rune_invalid_usage s ∈ (XCtx.mk (mkCtx syn st o c) jc co).checkRuneUsage ↔
      determineMode syn st o c = .legacy ∧ ∃ r ∈ refOccs syn st c, r.ref.span = s ∧
        UsageDecl (mkCtx syn st o c) r ∧ r.occ.place = .moduleScript := by
  unfold XCtx.checkRuneUsage
  by_cases hm : determineMode syn st o c = .legacy
  · have hrm : (mkCtx syn st o c).runes = false := by simp [Ctx.runes, mkCtx, hm]
    simp only [hrm, Bool.false_eq_true, ↓reduceIte, List.mem_filterMap, hm, true_and]
    refine exists_congr fun r => and_congr_right fun hr => ?_
    have hr' : r ∈ refOccs syn st c := hr
    by_cases hc : (["$state", "$derived", "$props"].contains r.name && r.binding.isNone) = true
    · have hnb : (r.name = "$state" ∨ r.name = "$derived" ∨ r.name = "$props") ∧
          r.binding = none := by simpa using hc
      have hsub := legacy_isStoreSubscription hm hr' hnb.1 hnb.2
      simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hsub' : isStoreSubscription (mkCtx syn st o c).syn (mkCtx syn st o c).st
          (mkCtx syn st o c).opts (mkCtx syn st o c).c r.name = true := hsub
      rw [hsub', Bool.and_true]
      unfold UsageDecl
      simp only [hnb.2, true_and, hnb.1]
      generalize (mkCtx syn st o c).st.site r.ref.span = q
      obtain ⟨steps, parent, l, e⟩ := q
      constructor
      · intro h
        split at h
        · rename_i h3 h4
          split at h
          · rename_i hi
            cases h; cases h3; cases h4
            refine ⟨rfl, ⟨_, _, _, _, _, _, rfl⟩, ?_⟩
            cases hp : r.occ.place <;> simp [hp] at hi ⊢
          · cases h
        · simp at h
      · rintro ⟨rfl, ⟨_, _, _, _, _, _, hq⟩, hp⟩
        cases hq
        simp [hp]
    · simp only [hc, Bool.not_false, ↓reduceIte, reduceCtorEq, false_iff]
      rintro ⟨_, ⟨hn, hb, _⟩, _⟩
      apply hc
      rcases hn with hn | hn | hn <;> simp [hn, hb]
  · have hrm : (mkCtx syn st o c).runes = true := by
      cases h : determineMode syn st o c
      · simp [Ctx.runes, mkCtx, h]
      · exact absurd h hm
    simp [hrm, hm]

/-- **state.rune.invalid-usage**, for `checkAll` as a whole: for every component and all options,
    `rune_invalid_usage` is reported at `s` if and only if the component is in legacy mode and a
    declarator of the module script has as its init a call whose callee is the identifier `$state`,
    `$derived` or `$props` at `s`, which does not resolve to a binding. In the module script such an
    identifier is never the store subscription binding (sec-store-subscriptions). -/
theorem invalidUsage_iff (syn : JsSyntax) (st : JsStatic) (jc : JsCodes) (co : OptValue)
    (filtered : List String) (c : Component) (s : Span) :
    xdiag .rune_invalid_usage s ∈ checkAll syn st jc co filtered c ↔
      determineMode syn st (CheckOptions.ofCompile co) c = .legacy ∧
      ∃ r ∈ refOccs syn st c, r.ref.span = s ∧
        UsageDecl (mkCtx syn st (CheckOptions.ofCompile co) c) r ∧ r.occ.place = .moduleScript := by
  rw [← mem_checkRuneUsage (jc := jc) (co := co)]
  have no : ∀ {l : List XDiagnostic}, XClean l → ¬ xdiag .rune_invalid_usage s ∈ l := by
    intro l hl h; have := hl _ h; cases this
  have hbase : ¬ xdiag .rune_invalid_usage s ∈
      (check syn st (CheckOptions.ofCompile co) c).map XDiagnostic.ofBase := by
    intro h; obtain ⟨_, _, h⟩ := List.mem_map.mp h; cases h
  have hcss : ¬ xdiag .rune_invalid_usage s ∈
      (mkCtx syn st (CheckOptions.ofCompile co) c).c.styles.flatMap (fun s => Css.sheetDiags s.sheet) :=
    no (Usage.flatMap (fun _ => nodesDiags_clean _ _ _))
  have hsev : (xdiag .rune_invalid_usage s).severity = .error := rfl
  have hex : XCtx.rendererExempt (xdiag .rune_invalid_usage s).code = false := rfl
  have hrules : xdiag .rune_invalid_usage s ∈
      (XCtx.mk (mkCtx syn st (CheckOptions.ofCompile co) c) jc co).rules ↔
      xdiag .rune_invalid_usage s ∈
        (XCtx.mk (mkCtx syn st (CheckOptions.ofCompile co) c) jc co).checkRuneUsage := by
    unfold XCtx.rules
    simp only [List.mem_append, no (checkCompileOptions_clean _), no (checkOptionsAttributes_clean _),
      no (checkCustomElementProps_clean _), no (checkStructure_clean _), no (checkPlacement_clean _),
      no (checkAutoClosed_clean _), no (checkElements_clean _), no (checkBindings_clean _),
      no (checkTags_clean _), no (checkCustomRenderer_clean _), no (checkTypeScript_clean _),
      no (checkBidi_clean _), no (checkIgnoreWords_clean _), hcss, false_or, or_false]
  have hs : ((Severity.error == Severity.warning) : Bool) = false := rfl
  unfold checkAll
  dsimp only
  split <;> simp [List.mem_filter, List.mem_append, hbase, hsev, hex, hrules, hs]

/-- **state.rune.invalid-usage-instance**: a call of `$state`, `$derived` or `$props` in the instance
    script (or the template) of any component never causes `rune_invalid_usage`, and in legacy mode
    it is a reference of the store subscription of that name. -/
theorem invalidUsage_instance (syn : JsSyntax) (st : JsStatic) (jc : JsCodes) (co : OptValue)
    (filtered : List String) (c : Component) {s : Span}
    (h : ∀ r ∈ refOccs syn st c, r.ref.span = s → r.occ.place ≠ .moduleScript) :
    xdiag .rune_invalid_usage s ∉ checkAll syn st jc co filtered c ∧
      (determineMode syn st (CheckOptions.ofCompile co) c = .legacy →
        ∀ r ∈ refOccs syn st c, r.ref.span = s →
          (r.name = "$state" ∨ r.name = "$derived" ∨ r.name = "$props") → r.binding = none →
          isStoreSubscription syn st (CheckOptions.ofCompile co) c r.name = true) := by
  refine ⟨?_, fun hm r hr _ hn hb => legacy_isStoreSubscription hm hr hn hb⟩
  rw [invalidUsage_iff]
  rintro ⟨_, r, hr, hs, _, hp⟩
  exact h r hr hs hp

/-- In runes mode `rune_invalid_usage` is never reported (state.rune.invalid-usage is a rule of
    legacy mode). -/
theorem invalidUsage_runes (syn : JsSyntax) (st : JsStatic) (jc : JsCodes) (co : OptValue)
    (filtered : List String) (c : Component) (s : Span)
    (h : determineMode syn st (CheckOptions.ofCompile co) c = .runes) :
    xdiag .rune_invalid_usage s ∉ checkAll syn st jc co filtered c := by
  rw [invalidUsage_iff]
  rintro ⟨h', _⟩
  rw [h] at h'; cases h'

end SvelteStatic.Pkg04State01
