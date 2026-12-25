/-
  Annex D.3 (SvelteStatic), package 91-annex-b-legacy-03: which rules of `check` can report the
  warnings of this package (legacy.reactive.invalid-placement, legacy.reactive.module-dependency,
  legacy.props.unused, legacy.accessors.deprecated, legacy.immutable.deprecated).

  `watched` marks the five codes. `Clean l` says that no diagnostic of `l` has one of them. Every
  group of rules of `Ctx.base` other than `checkScriptWarnings` and `checkLegacy` is clean, so that
  the "only if" halves of the theorems of `Pkg91AnnexBLegacy03.lean` hold for the whole check and not
  only for one rule. The method is that of `Pkg01SourceText02Clean.lean`; the difference is that the
  codes are warnings, which `svelte-ignore` comments and the `warningFilter` option can drop.
-/
import SvelteStatic.RuleTheorems
import SvelteStatic.UnifiedFull
import SvelteStatic.Pkg01SourceText01Mode

namespace SvelteStatic.Pkg91AnnexBLegacy03

open SvelteCore

/-- The codes of legacy.reactive.invalid-placement, legacy.reactive.module-dependency,
    legacy.props.unused, legacy.accessors.deprecated and legacy.immutable.deprecated. -/
def watched : Code → Bool
  | .reactive_declaration_invalid_placement | .reactive_declaration_module_script_dependency
  | .export_let_unused | .options_deprecated_accessors | .options_deprecated_immutable => true
  | _ => false

/-- No diagnostic of `l` has a watched code. -/
def Clean (l : List Diagnostic) : Prop := ∀ d ∈ l, watched d.code = false

/-- An optional diagnostic does not have a watched code. -/
def CleanO (o : Option Diagnostic) : Prop := ∀ d, o = some d → watched d.code = false

theorem clean_nil : Clean [] := fun _ h => by cases h

theorem clean_cons {d : Diagnostic} {l : List Diagnostic} (h : watched d.code = false)
    (hl : Clean l) : Clean (d :: l) := by
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact h
  · exact hl e he

theorem clean_append {l l' : List Diagnostic} (h : Clean l) (h' : Clean l') : Clean (l ++ l') := by
  intro d hd
  rcases List.mem_append.mp hd with hd | hd
  · exact h d hd
  · exact h' d hd

theorem clean_flatMap {α : Type} {l : List α} {f : α → List Diagnostic}
    (h : ∀ a, Clean (f a)) : Clean (l.flatMap f) := by
  intro d hd
  obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hd
  exact h a d ha

theorem clean_map {α : Type} {l : List α} {f : α → Diagnostic}
    (h : ∀ a, watched (f a).code = false) : Clean (l.map f) := by
  intro d hd
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hd
  exact h a

theorem clean_filterMap {α : Type} {l : List α} {f : α → Option Diagnostic}
    (h : ∀ a, CleanO (f a)) : Clean (l.filterMap f) := by
  intro d hd
  obtain ⟨a, _, ha⟩ := List.mem_filterMap.mp hd
  exact h a d ha

theorem clean_warn {ign : List String} {code : Code} {sp : Span} (h : watched code = false) :
    Clean (Ctx.warn ign code sp) := by
  unfold Ctx.warn
  split
  · exact clean_nil
  · exact clean_cons h clean_nil

theorem cleanO_none : CleanO none := fun _ h => by cases h

theorem cleanO_some {d : Diagnostic} (h : watched d.code = false) : CleanO (some d) := by
  intro e he; cases he; exact h

/-- A code computed by a function that never gives a watched code. -/
def CleanC (o : Option Code) : Prop := ∀ c, o = some c → watched c = false

theorem cleanO_map {o : Option Code} {sp : Span} (h : CleanC o) :
    CleanO (o.map (fun c => diag c sp)) := by
  intro d hd
  cases o with
  | none => cases hd
  | some c => cases hd; exact h c rfl

theorem clean_toList_map {o : Option Code} {sp : Span} (h : CleanC o) :
    Clean (o.toList.map (fun c => diag c sp)) := by
  intro d hd
  cases o with
  | none => cases hd
  | some c =>
    simp only [Option.toList, List.map_cons, List.map_nil, List.mem_singleton] at hd
    subst hd; exact h c rfl

theorem cleanC_none : CleanC none := fun _ h => by cases h
theorem cleanC_some {c : Code} (h : watched c = false) : CleanC (some c) := by
  intro e he; cases he; exact h

theorem cleanO_bind {α : Type} {o : Option α} {f : α → Option Diagnostic}
    (h : ∀ a, CleanO (f a)) : CleanO (o.bind f) := by
  intro d hd
  cases o with
  | none => cases hd
  | some a => exact h a d hd

/-- Decides `Clean` by the structure of the list: every diagnostic in it is written with its code. -/
syntax "clean93" : tactic
macro_rules
  | `(tactic| clean93) => `(tactic| repeat' (first
      | assumption
      | with_reducible exact clean_nil
      | with_reducible exact cleanO_none
      | with_reducible exact cleanC_none
      | with_reducible exact clean_warn rfl
      | with_reducible exact cleanO_some rfl
      | with_reducible exact cleanC_some rfl
      | with_reducible exact clean_map (fun _ => rfl)
      | with_reducible refine clean_append ?_ ?_
      | with_reducible refine clean_cons rfl ?_
      | with_reducible refine clean_flatMap (fun _ => ?_)
      | with_reducible refine clean_filterMap (fun _ => ?_)
      | with_reducible refine clean_toList_map ?_
      | with_reducible refine cleanO_map ?_
      | with_reducible refine cleanO_bind (fun _ => ?_)
      | split
      | dsimp only))

variable (x : Ctx)

/-! ## The groups of rules other than the template -/

theorem clean_checkDuplicates : Clean x.checkDuplicates := by unfold Ctx.checkDuplicates; clean93

theorem cleanC_checkDeclaredName (f : DeclForm) (n : String) :
    CleanC (Ctx.checkDeclaredName f n) := by unfold Ctx.checkDeclaredName; clean93

theorem clean_checkDollarNames : Clean x.checkDollarNames := by
  have h := cleanC_checkDeclaredName
  unfold Ctx.checkDollarNames; clean93
  all_goals exact h _ _

theorem clean_checkGlobalRefs : Clean x.checkGlobalRefs := by unfold Ctx.checkGlobalRefs; clean93
theorem clean_checkArguments : Clean x.checkArguments := by unfold Ctx.checkArguments; clean93
theorem clean_storeDiags (n : String) : Clean (x.storeDiags n) := by unfold Ctx.storeDiags; clean93

theorem clean_checkStores : Clean x.checkStores := by
  unfold Ctx.checkStores; exact clean_flatMap (clean_storeDiags x)

theorem clean_checkDollarSnippets : Clean x.checkDollarSnippets := by
  unfold Ctx.checkDollarSnippets; clean93

theorem clean_checkImportsExports : Clean x.checkImportsExports := by
  unfold Ctx.checkImportsExports; clean93

theorem cleanC_assignCode (b : Bool) (bd : Binding) : CleanC (x.assignCode b bd) := by
  unfold Ctx.assignCode; cases b <;> clean93

theorem clean_checkBinds : Clean x.checkBinds := by
  have h := cleanC_assignCode x
  unfold Ctx.checkBinds; clean93
  all_goals exact h _ _

theorem cleanC_placementCode (f : FragOcc) (r : Rune) (p : RefParent) :
    CleanC (x.placementCode f r p) := by unfold Ctx.placementCode; clean93

theorem clean_checkAwait : Clean x.checkAwait := by unfold Ctx.checkAwait; clean93

theorem clean_callDiags (r : RefOcc) (s : RefSite) (n : String) (sp : List Bool) (aw : Bool)
    (rest : List RefStep) : Clean (x.callDiags r s n sp aw rest) := by
  have h := cleanC_placementCode x
  unfold Ctx.callDiags; clean93
  all_goals exact h _ _ _

theorem clean_walk (r : RefOcc) (s : RefSite) (sp : Span) :
    ∀ (steps : List RefStep) (n : String), Clean (Ctx.runeDiags.walk x r s sp n steps)
  | [], n => by unfold Ctx.runeDiags.walk; clean93
  | .computed :: _, n => by unfold Ctx.runeDiags.walk; clean93
  | .callee .. :: _, n => by unfold Ctx.runeDiags.walk; exact clean_callDiags x _ _ _ _ _ _
  | .member p :: rest, n => by
    have ih := clean_walk r s sp rest
    unfold Ctx.runeDiags.walk
    clean93
    all_goals exact ih _

theorem clean_checkRunes : Clean x.checkRunes := by
  have h : ∀ r, Clean (x.runeDiags r) := fun r => clean_walk x _ _ _ _ _
  unfold Ctx.checkRunes; clean93
  all_goals exact h _

theorem clean_checkMode : Clean x.checkMode := by unfold Ctx.checkMode; clean93

theorem clean_checkProps : Clean x.checkProps := by
  unfold Ctx.checkProps
  split
  · exact clean_nil
  · dsimp only
    refine clean_append ?_ (by clean93)
    intro d hd
    obtain ⟨p, hp, h⟩ := List.mem_flatMap.mp hd
    obtain ⟨dc, _, rfl⟩ := List.mem_map.mp hp
    revert h
    suffices Clean _ from this d
    split <;> clean93

theorem clean_checkAssignments : Clean x.checkAssignments := by
  have h := cleanC_assignCode x
  unfold Ctx.checkAssignments; clean93
  all_goals exact h _ _

theorem clean_checkNonReactive : Clean x.checkNonReactive := by
  unfold Ctx.checkNonReactive; clean93

theorem clean_checkAttributeDuplicates : Clean x.checkAttributeDuplicates := by
  unfold Ctx.checkAttributeDuplicates; clean93

theorem clean_checkOptionsElement : Clean x.checkOptionsElement := by
  unfold Ctx.checkOptionsElement; clean93

theorem clean_checkComponentWide : Clean x.checkComponentWide := by
  unfold Ctx.checkComponentWide; clean93

/-! ## The rules of one element that are not those of this package -/

theorem clean_directiveDiags (e : Element) : Clean (Ctx.directiveDiags e) := by
  unfold Ctx.directiveDiags; clean93

theorem clean_dups : ∀ (l : List (String × Span)) (seen : List String),
    Clean (Ctx.legacyElementDiags.dups l seen)
  | [], _ => by unfold Ctx.legacyElementDiags.dups; clean93
  | (t, s) :: rest, seen => by
    have ih := clean_dups rest
    unfold Ctx.legacyElementDiags.dups; clean93
    all_goals exact ih _

theorem clean_legacyElementDiags (v : FragVisit) (ign : List String) (e : Element) :
    Clean (x.legacyElementDiags v ign e) := by
  have h := clean_dups
  unfold Ctx.legacyElementDiags; clean93
  all_goals exact h _ _

theorem clean_elementDiags (v : FragVisit) (ign : List String) (e : Element) :
    Clean (x.elementDiags v ign e) := by
  have h1 := clean_directiveDiags e
  have h2 := clean_legacyElementDiags x v ign e
  unfold Ctx.elementDiags; clean93

theorem clean_fragmentDiags (v : FragVisit) : Clean (x.fragmentDiags v) := by
  have h := clean_elementDiags x v
  unfold Ctx.fragmentDiags; clean93
  all_goals exact h _ _

theorem clean_checkTemplate : Clean x.checkTemplate := by
  unfold Ctx.checkTemplate
  exact clean_append (clean_flatMap (clean_fragmentDiags x)) (clean_checkComponentWide x)

/-! ## The extended rules -/

/-- The watched codes that the rules of the extended model never report: the deprecations of the
    options `accessors` and `immutable` are also warnings of the compile options
    (options.compile.deprecated-warning), which `XCtx.checkCompileOptions` reports. -/
def watchedX : Code → Bool
  | .reactive_declaration_invalid_placement | .reactive_declaration_module_script_dependency
  | .export_let_unused => true
  | _ => false

/-- No diagnostic of the extended model in `l` has a code of `watched`. -/
def CleanX (l : List XDiagnostic) : Prop := ∀ d ∈ l, ∀ c, d.code = .base c → watched c = false

/-- An optional diagnostic of the extended model does not have a code of `watched`. -/
def CleanXO (o : Option XDiagnostic) : Prop :=
  ∀ d, o = some d → ∀ c, d.code = .base c → watched c = false

theorem cleanX_nil : CleanX [] := fun _ h => by cases h
theorem cleanXO_none : CleanXO none := fun _ h => by cases h

theorem cleanX_cons {c : XCode} {sp : Span} {l : List XDiagnostic} (hl : CleanX l) :
    CleanX (xdiag c sp :: l) := by
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · intro c' h; cases h
  · exact hl e he

theorem cleanXO_some {c : XCode} {sp : Span} : CleanXO (some (xdiag c sp)) := by
  intro d hd c' h; cases hd; cases h

theorem cleanX_append {l l' : List XDiagnostic} (h : CleanX l) (h' : CleanX l') :
    CleanX (l ++ l') := by
  intro d hd
  rcases List.mem_append.mp hd with hd | hd
  · exact h d hd
  · exact h' d hd

theorem cleanX_flatMap {α : Type} {l : List α} {f : α → List XDiagnostic}
    (h : ∀ a, CleanX (f a)) : CleanX (l.flatMap f) := by
  intro d hd
  obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hd
  exact h a d ha

theorem cleanX_map {α : Type} {l : List α} {f : α → XCode} {g : α → Span} :
    CleanX (l.map (fun a => xdiag (f a) (g a))) := by
  intro d hd c h
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hd
  cases h

theorem cleanX_filterMap {α : Type} {l : List α} {f : α → Option XDiagnostic}
    (h : ∀ a, CleanXO (f a)) : CleanX (l.filterMap f) := by
  intro d hd
  obtain ⟨a, _, ha⟩ := List.mem_filterMap.mp hd
  exact h a d ha

theorem cleanX_warn {ign : List String} {code : XCode} {sp : Span} :
    CleanX (XCtx.warn ign code sp) := by
  unfold XCtx.warn
  split
  · exact cleanX_nil
  · exact cleanX_cons cleanX_nil

theorem cleanX_take {l : List XDiagnostic} (n : Nat) (h : CleanX l) : CleanX (l.take n) :=
  fun d hd => h d (List.mem_of_mem_take hd)

theorem cleanXO_map {o : Option XCode} {sp : Span} : CleanXO (o.map (fun c => xdiag c sp)) := by
  intro d hd c h
  cases o with
  | none => cases hd
  | some c => cases hd; cases h

theorem cleanXO_bind {α : Type} {o : Option α} {f : α → Option XDiagnostic}
    (h : ∀ a, CleanXO (f a)) : CleanXO (o.bind f) := by
  intro d hd
  cases o with
  | none => cases hd
  | some a => exact h a d hd

/-- Decides `CleanX` by the structure of the list. -/
syntax "cleanx93" : tactic
macro_rules
  | `(tactic| cleanx93) => `(tactic| repeat' (first
      | assumption
      | with_reducible exact cleanX_nil
      | with_reducible exact cleanXO_none
      | with_reducible exact cleanX_warn
      | with_reducible exact cleanXO_some
      | with_reducible exact cleanX_map
      | with_reducible exact cleanXO_map
      | with_reducible refine cleanX_append ?_ ?_
      | with_reducible refine cleanX_cons ?_
      | with_reducible refine cleanX_flatMap (fun _ => ?_)
      | with_reducible refine cleanX_filterMap (fun _ => ?_)
      | with_reducible refine cleanXO_bind (fun _ => ?_)
      | with_reducible refine cleanX_take _ ?_
      | split
      | dsimp only))

variable (y : XCtx)

theorem cx1 : CleanX y.checkOptionsAttributes := by unfold XCtx.checkOptionsAttributes; cleanx93
theorem cx2 : CleanX y.checkCustomElementProps := by unfold XCtx.checkCustomElementProps; cleanx93
theorem cx3 : CleanX y.checkStructure := by unfold XCtx.checkStructure; cleanx93

theorem cx_placementDiag (ign : List String) (b : Bool) (sp : Span) :
    CleanX (XCtx.placementDiag ign b sp) := by unfold XCtx.placementDiag; cleanx93
theorem cx_elementPlacement (ign : List String) (anc : List Anc) (c : String) (sp : Span) :
    CleanX (XCtx.elementPlacement ign anc c sp) := by
  have h := cx_placementDiag
  unfold XCtx.elementPlacement; cleanx93
  all_goals exact h _ _ _
theorem cx_textPlacement (anc : List Anc) (sp : Span) : CleanX (XCtx.textPlacement anc sp) := by
  unfold XCtx.textPlacement; cleanx93
theorem cx_elementDiags (v : FragVisit) (ign : List String) (e : Element) :
    CleanX (y.elementDiags v ign e) := by unfold XCtx.elementDiags; cleanx93
theorem cx_renderDiags (t : RenderTag) : CleanX (y.renderDiags t) := by
  unfold XCtx.renderDiags; cleanx93
theorem cx_debugDiags (t : DebugTag) : CleanX (y.debugDiags t) := by
  unfold XCtx.debugDiags; cleanx93
theorem cx_wordDiags (d : String) (sp : Span) : CleanX (y.wordDiags d sp) := by
  unfold XCtx.wordDiags; cleanx93
theorem cx_htmlIgnoreDiags (v : FragVisit) : CleanX (y.htmlIgnoreDiags v) := by
  have h := cx_wordDiags y
  unfold XCtx.htmlIgnoreDiags; cleanx93
  all_goals exact h _ _

theorem cx4 : CleanX y.checkPlacement := by
  have h1 := cx_elementPlacement
  have h2 := cx_textPlacement
  unfold XCtx.checkPlacement; cleanx93
  all_goals first | exact h1 _ _ _ _ | exact h2 _ _
theorem cx5 : CleanX y.checkAutoClosed := by unfold XCtx.checkAutoClosed; cleanx93
theorem cx6 : CleanX y.checkElements := by
  unfold XCtx.checkElements; cleanx93
  all_goals exact cx_elementDiags y _ _ _
theorem cx7 : CleanX y.checkBindings := by unfold XCtx.checkBindings; cleanx93
theorem cx8 : CleanX y.checkTags := by
  unfold XCtx.checkTags; cleanx93
  all_goals first | exact cx_renderDiags y _ | exact cx_debugDiags y _
theorem cx9 : CleanX y.checkCustomRenderer := by unfold XCtx.checkCustomRenderer; cleanx93
theorem cx10 : CleanX y.checkRuneUsage := by unfold XCtx.checkRuneUsage; cleanx93
theorem cx11 : CleanX y.checkTypeScript := by unfold XCtx.checkTypeScript; cleanx93
theorem cx12 : CleanX y.checkBidi := by unfold XCtx.checkBidi; cleanx93
theorem cx13 : CleanX y.checkIgnoreWords := by
  unfold XCtx.checkIgnoreWords; cleanx93
  all_goals first | exact cx_htmlIgnoreDiags y _ | exact cx_wordDiags y _ _
/-- The warnings of the compile options have no code of `watchedX`. -/
def CleanA (l : List AnyCode) : Prop := ∀ a ∈ l, ∀ c, a = .base c → watchedX c = false

theorem validateFlat_ok {rows : List (String × Options.Accept)} {o : OptValue} {ws : List AnyCode}
    (h : Options.validateFlat rows o = .ok ws) : ws = [] := by
  unfold Options.validateFlat at h
  repeat' split at h
  all_goals first | (cases h; rfl; done) | (cases h; done)

theorem checkValue_ok {a : Options.Accept} {v : OptValue} {ws : List AnyCode}
    (h : Options.checkValue a v = .ok ws) : ws = [] := by
  unfold Options.checkValue at h
  repeat' split at h
  all_goals first | (cases h; rfl; done) | (cases h; done) | exact validateFlat_ok h

theorem foldlM_nil {α : Type} {f : List AnyCode → α → Except XCode (List AnyCode)}
    (hf : ∀ acc a r, f acc a = .ok r → r = acc) :
    ∀ (l : List α) (acc r : List AnyCode), l.foldlM f acc = .ok r → r = acc
  | [], acc, r, h => by simp only [List.foldlM_nil, pure, Except.pure] at h; cases h; rfl
  | a :: l, acc, r, h => by
    rw [List.foldlM_cons] at h
    cases hx : f acc a with
    | error e => rw [hx] at h; cases h
    | ok r' =>
      rw [hx] at h
      have := foldlM_nil hf l r' r h
      rw [this, hf acc a r' hx]

theorem cleanA_validate {o : OptValue} {ws : List AnyCode} (h : Options.validate o = .ok ws) :
    CleanA ws := by
  unfold Options.validate at h
  split at h
  · split at h
    · cases h
    · dsimp only at h
      generalize hfold : List.foldlM (m := Except XCode) (_ : List AnyCode → _ → _) _ Options.topRows = q at h
      cases q with
      | error e => cases h
      | ok r =>
        have hr : r = [] := by
          refine foldlM_nil ?_ _ _ _ hfold
          rintro acc ⟨k, a⟩ r' h'
          dsimp only at h'
          generalize hc : Options.checkValue a _ = w at h'
          cases w with
          | error e => cases h'
          | ok w => cases h'; rw [checkValue_ok hc]; simp
        subst hr
        simp only [bind, Except.bind] at h
        split at h
        · cases h
        · cases h
          intro a ha c hc
          subst hc
          simp only [List.nil_append, List.mem_append, List.mem_filterMap] at ha
          rcases ha with ⟨x, _, ha⟩ | ha
          · split at ha <;> cases ha
          · unfold Options.otherWarnings at ha
            simp only [List.mem_append] at ha
            rcases ha with (ha | ha) | ha <;> split at ha <;>
              simp only [List.mem_singleton, List.not_mem_nil, AnyCode.base.injEq,
                reduceCtorEq] at ha <;> subst ha <;> rfl
  · cases h

/-- The compile options object gives no code of `watchedX`, and its diagnostics have no place in
    the source. -/
theorem options_diag {d : XDiagnostic} (h : d ∈ y.checkCompileOptions) :
    d.span = noSpan ∧ ∀ c, d.code = .base c → watchedX c = false := by
  unfold XCtx.checkCompileOptions at h
  split at h
  · simp only [List.mem_singleton] at h
    subst h; exact ⟨rfl, by intro c h; cases h⟩
  · rename_i ws hv
    simp only [List.mem_append, List.mem_map] at h
    rcases h with ((⟨a, ha, rfl⟩ | h) | h) | h
    · exact ⟨rfl, fun c hc => cleanA_validate hv a ha c hc⟩
    all_goals
      repeat' split at h
      all_goals first
        | (simp only [List.not_mem_nil] at h; done)
        | (simp only [List.mem_singleton] at h; subst h; exact ⟨rfl, by intro c h; cases h⟩)

theorem cx_complexDiags (c : CssComplexSelector) (b : Bool) : CleanX (Css.complexDiags c b) := by
  unfold Css.complexDiags; cleanx93

theorem cx_ruleDiags (a b : Bool) (l : CssSelectorList) (block : List CssNode) (sp : Span) :
    CleanX (Css.ruleDiags a b l block sp) := by
  have h := cx_complexDiags
  unfold Css.ruleDiags; cleanx93
  all_goals exact h _ _

mutual
theorem cx_nodesDiags (a b : Bool) : ∀ l, CleanX (Css.nodesDiags a b l)
  | [] => by unfold Css.nodesDiags; cleanx93
  | n :: ns => by
    unfold Css.nodesDiags
    exact cleanX_append (cx_nodeDiags a b n) (cx_nodesDiags a b ns)
theorem cx_nodeDiags (a b : Bool) : ∀ n, CleanX (Css.nodeDiags a b n)
  | .rule ⟨l, block, sp⟩ => by
    unfold Css.nodeDiags
    exact cleanX_append (cx_ruleDiags _ _ _ _ _) (cx_nodesDiags _ _ _)
  | .atRule ⟨_, _, some block, _⟩ => by unfold Css.nodeDiags; exact cx_nodesDiags _ _ _
  | .atRule ⟨_, _, none, _⟩ => by unfold Css.nodeDiags; cleanx93
  | .declaration _ => by unfold Css.nodeDiags; cleanx93
end

/-- Of the rules that the extended model adds to `check`, only those of the compile options object
    give a watched code. -/
theorem rules_watched {d : XDiagnostic} (h : d ∈ y.rules) {c : Code} (hc : d.code = .base c)
    (hw : watched c = true) : d ∈ y.checkCompileOptions := by
  have no : ∀ {l : List XDiagnostic}, CleanX l → d ∈ l → False := fun h hd => by
    have := h d hd c hc; rw [hw] at this; cases this
  unfold XCtx.rules at h
  simp only [List.mem_append] at h
  rcases h with (((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
  · exact h
  · exact (no (cx1 y) h).elim
  · exact (no (cx2 y) h).elim
  · exact (no (cx3 y) h).elim
  · exact (no (cx4 y) h).elim
  · exact (no (cx5 y) h).elim
  · exact (no (cx6 y) h).elim
  · exact (no (cx7 y) h).elim
  · exact (no (cx8 y) h).elim
  · exact (no (cx9 y) h).elim
  · exact (no (cx10 y) h).elim
  · exact (no (cx11 y) h).elim
  · exact (no (cx12 y) h).elim
  · exact (no (cx13 y) h).elim
  · exact (no (cleanX_flatMap (fun _ => cx_nodesDiags _ _ _)) h).elim

/-! ## Where a watched code comes from -/

theorem severity_of_watched {c : Code} (hw : watched c = true) : c.severity = .warning := by
  cases c <;> first | rfl | (cases hw; done)

theorem parse_of_watched {c : Code} (hw : watched c = true) : Ctx.parseWarning c = false := by
  cases c <;> first | rfl | (cases hw; done)

/-- A watched code of the groups of rules (`Ctx.base`) comes from `checkScriptWarnings` or
    `checkLegacy`. -/
theorem mem_base_iff (d : Diagnostic) (hw : watched d.code = true) :
    d ∈ x.base ↔ d ∈ x.checkScriptWarnings ∨ d ∈ x.checkLegacy := by
  have no : ∀ {l : List Diagnostic}, Clean l → d ∈ l → False := fun h hd => by
    have := h d hd; rw [hw] at this; cases this
  simp only [Ctx.base, List.mem_append]
  constructor
  · intro h
    rcases h with (((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) |
      h) | h) | h) | h) | h) | h
    · exact (no (clean_checkDuplicates x) h).elim
    · exact (no (clean_checkDollarNames x) h).elim
    · exact (no (clean_checkGlobalRefs x) h).elim
    · exact (no (clean_checkArguments x) h).elim
    · exact (no (clean_checkStores x) h).elim
    · exact (no (clean_checkDollarSnippets x) h).elim
    · exact (no (clean_checkImportsExports x) h).elim
    · exact (no (clean_checkMode x) h).elim
    · exact (no (clean_checkBinds x) h).elim
    · exact (no (clean_checkAwait x) h).elim
    · exact (no (clean_checkRunes x) h).elim
    · exact (no (clean_checkProps x) h).elim
    · exact (no (clean_checkAssignments x) h).elim
    · exact (no (clean_checkTemplate x) h).elim
    · exact .inl h
    · exact (no (clean_checkNonReactive x) h).elim
    · exact .inr h
    · exact (no (clean_checkAttributeDuplicates x) h).elim
    · exact (no (clean_checkOptionsElement x) h).elim
  · rintro (h | h) <;> simp only [h, true_or, or_true]

/-- A watched code of `check` comes from the two groups, and no `svelte-ignore` comment of a script
    that names it applies at its span (markup.ignore.script). -/
theorem mem_check_iff (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (d : Diagnostic) (hw : watched d.code = true) :
    d ∈ check syn st o c ↔ (d ∈ (mkCtx syn st o c).checkScriptWarnings ∨
        d ∈ (mkCtx syn st o c).checkLegacy) ∧
      d.code.name ∉ (mkCtx syn st o c).scriptIgnoreCodes d.span := by
  have hs : d.severity = .warning := severity_of_watched hw
  have hp := parse_of_watched hw
  have hcls : d ∉ (mkCtx syn st o c).checkClassNames := by
    intro h
    unfold Ctx.checkClassNames at h
    obtain ⟨r, _, h⟩ := List.mem_flatMap.mp h
    unfold Ctx.classNameDiags at h
    dsimp only at h
    split at h
    · simp only [List.mem_singleton] at h
      subst h; cases hw
    · have := (List.mem_filter.mp h).2
      rw [hs] at this; simp at this
  rw [← mem_base_iff _ d hw]
  unfold check
  simp only [List.mem_filter, List.mem_append, hcls, or_false]
  refine and_congr_right fun _ => ?_
  unfold Ctx.suppressed
  rw [hs, hp]
  simp

open SvelteStatic.Unified in
/-- **The unified check and `check`** (sec-diagnostic-codes): a watched code that is no code of the
    compile options is reported by the whole check exactly when `check` reports it and the
    `warningFilter` option keeps it (options.compile.warning-filter). At a span of the source this
    also holds for the codes of the options (`sp ≠ noSpan`: a warning of the options object itself
    has no place in the source). -/
theorem mem_unified_iff (u : UInput) (c : Component) (k : Code) (sp : Span)
    (hw : watched k = true) (hx : watchedX k = true ∨ sp ≠ noSpan) :
    (⟨.base k, sp⟩ : UDiag) ∈ checkUnifiedFull u c ↔
      diag k sp ∈ check (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static)
        (CheckOptions.ofCompile u.compileOptions) c ∧ k.name ∉ u.filtered := by
  have hs := severity_of_watched hw
  have hall : (⟨.base k, sp⟩ : XDiagnostic) ∈ checkAll (uSyn u.groups u.syntax)
      (uSt u.groups u.syntax u.static) u.codes u.compileOptions u.filtered c ↔
      diag k sp ∈ check (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static)
        (CheckOptions.ofCompile u.compileOptions) c ∧ k.name ∉ u.filtered := by
    have hsev : (⟨.base k, sp⟩ : XDiagnostic).severity = .warning := hs
    have hex : XCtx.rendererExempt (.base k) = false := by
      cases k <;> first | rfl | (cases hw; done)
    have hbase : (⟨.base k, sp⟩ : XDiagnostic) ∈ (check (uSyn u.groups u.syntax)
        (uSt u.groups u.syntax u.static) (CheckOptions.ofCompile u.compileOptions) c).map
          XDiagnostic.ofBase ↔ diag k sp ∈ check (uSyn u.groups u.syntax)
        (uSt u.groups u.syntax u.static) (CheckOptions.ofCompile u.compileOptions) c := by
      rw [List.mem_map]
      constructor
      · rintro ⟨d, hd, he⟩
        unfold XDiagnostic.ofBase at he
        cases d
        cases he
        exact hd
      · intro h; exact ⟨_, h, rfl⟩
    unfold checkAll
    dsimp only
    rw [List.mem_filter]
    have hnot : ∀ y : XCtx, (⟨.base k, sp⟩ : XDiagnostic) ∉ y.rules := by
      intro y h
      rcases hx with hx | hx
      · have := (options_diag y (rules_watched y h rfl hw)).2 k rfl
        rw [hx] at this; cases this
      · exact hx (options_diag y (rules_watched y h rfl hw)).1
    have hite : ∀ (b : Bool) (l : List XDiagnostic), (⟨.base k, sp⟩ : XDiagnostic) ∈
        (if b = true then l.filter (fun d => !XCtx.rendererExempt d.code) else l) ↔
          (⟨.base k, sp⟩ : XDiagnostic) ∈ l := by
      intro b l
      cases b
      · exact Iff.rfl
      · simp only [↓reduceIte, List.mem_filter, hex, Bool.not_false, and_true]
    rw [hite, List.mem_append, hbase]
    have hn : (⟨.base k, sp⟩ : XDiagnostic).code.name = k.name := rfl
    constructor
    · rintro ⟨h | h, hf⟩
      · refine ⟨h, ?_⟩
        rw [hsev, hn] at hf
        simpa using hf
      · exact absurd (List.mem_filter.mp h).1 (hnot _)
    · rintro ⟨h, hf⟩
      exact ⟨.inl h, by rw [hsev, hn]; simpa using hf⟩
  rw [← hall]
  unfold checkUnifiedFull checkUnified
  simp only [List.mem_append, List.mem_map, List.mem_filter]
  constructor
  · rintro ((((⟨d, hd, he⟩ | ⟨(⟨d, _, he⟩ | ⟨s, _, he⟩), _⟩) | ⟨s, _, he⟩) | ⟨d, _, he⟩) | ⟨s, _, he⟩)
    · obtain ⟨dc, ds⟩ := d
      unfold UDiag.ofX at he
      split at he
      · cases he; simp_all
      · cases he
    all_goals cases he
  · intro h
    exact .inl (.inl (.inl (.inl ⟨_, h, rfl⟩)))

end SvelteStatic.Pkg91AnnexBLegacy03
