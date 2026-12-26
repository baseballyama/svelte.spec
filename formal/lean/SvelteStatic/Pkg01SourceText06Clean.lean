/-
  Annex D.3 (SvelteStatic), package 01-source-text-06: which rules can report the codes of this package
  (sec-component-structure-early-errors, sec-component-structure-warnings).

  `Clean l`: no diagnostic of `l` has the code `script_unknown_attribute` or
  `script_context_deprecated`. Every group of rules of `Ctx.base` other than `checkScriptWarnings` is
  clean. `XClean l`: no diagnostic of `l` has one of the codes of the package. Every group of
  `XCtx.rules` other than `checkStructure` is clean. So the theorems of `Pkg01SourceText06.lean` hold in
  both directions for the check as a whole. The method is that of `Pkg01SourceText03Clean.lean` and
  `Pkg11Bindings03Clean.lean`.
-/
import SvelteStatic.RuleTheorems
import SvelteStatic.ScopedCommand

namespace SvelteStatic.Pkg01SourceText06

open SvelteCore

/-- The two warnings about the start tags of scripts (source.script.unknown-attribute,
    source.script.context-deprecated). -/
def watched : Code → Bool
  | .script_unknown_attribute | .script_context_deprecated => true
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
syntax "clean0106" : tactic
macro_rules
  | `(tactic| clean0106) => `(tactic| repeat' (first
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

theorem clean_checkDuplicates : Clean x.checkDuplicates := by unfold Ctx.checkDuplicates; clean0106

theorem cleanC_checkDeclaredName (f : DeclForm) (n : String) :
    CleanC (Ctx.checkDeclaredName f n) := by unfold Ctx.checkDeclaredName; clean0106

theorem clean_checkDollarNames : Clean x.checkDollarNames := by
  have h := cleanC_checkDeclaredName
  unfold Ctx.checkDollarNames; clean0106
  all_goals exact h _ _

theorem clean_checkGlobalRefs : Clean x.checkGlobalRefs := by unfold Ctx.checkGlobalRefs; clean0106
theorem clean_checkArguments : Clean x.checkArguments := by unfold Ctx.checkArguments; clean0106
theorem clean_storeDiags (n : String) : Clean (x.storeDiags n) := by unfold Ctx.storeDiags; clean0106

theorem clean_checkStores : Clean x.checkStores := by
  unfold Ctx.checkStores; exact clean_flatMap (clean_storeDiags x)

theorem clean_checkDollarSnippets : Clean x.checkDollarSnippets := by
  unfold Ctx.checkDollarSnippets; clean0106

theorem cleanC_assignCode (b : Bool) (bd : Binding) : CleanC (x.assignCode b bd) := by
  unfold Ctx.assignCode; cases b <;> clean0106

theorem clean_checkBinds : Clean x.checkBinds := by
  have h := cleanC_assignCode x
  unfold Ctx.checkBinds; clean0106
  all_goals exact h _ _

theorem clean_checkAwait : Clean x.checkAwait := by unfold Ctx.checkAwait; clean0106

theorem cleanC_placementCode (f : FragOcc) (r : Rune) (p : RefParent) :
    CleanC (x.placementCode f r p) := by unfold Ctx.placementCode; clean0106

theorem clean_callDiags (r : RefOcc) (s : RefSite) (n : String) (sp : List Bool) (aw : Bool)
    (rest : List RefStep) : Clean (x.callDiags r s n sp aw rest) := by
  have h := cleanC_placementCode x
  unfold Ctx.callDiags; clean0106
  all_goals exact h _ _ _

theorem clean_walk (r : RefOcc) (s : RefSite) (sp : Span) :
    ∀ (steps : List RefStep) (n : String), Clean (Ctx.runeDiags.walk x r s sp n steps)
  | [], n => by unfold Ctx.runeDiags.walk; clean0106
  | .computed :: _, n => by unfold Ctx.runeDiags.walk; clean0106
  | .callee .. :: _, n => by unfold Ctx.runeDiags.walk; exact clean_callDiags x _ _ _ _ _ _
  | .member p :: rest, n => by
    have ih := clean_walk r s sp rest
    unfold Ctx.runeDiags.walk
    clean0106
    all_goals exact ih _

theorem clean_checkRunes : Clean x.checkRunes := by
  have h : ∀ r, Clean (x.runeDiags r) := fun r => clean_walk x _ _ _ _ _
  unfold Ctx.checkRunes; clean0106
  all_goals exact h _

theorem clean_checkProps : Clean x.checkProps := by
  unfold Ctx.checkProps
  split
  · exact clean_nil
  · dsimp only
    refine clean_append ?_ (by clean0106)
    intro d hd
    obtain ⟨p, hp, h⟩ := List.mem_flatMap.mp hd
    obtain ⟨dc, _, rfl⟩ := List.mem_map.mp hp
    revert h
    suffices Clean _ from this d
    split <;> clean0106

theorem clean_checkAssignments : Clean x.checkAssignments := by
  have h := cleanC_assignCode x
  unfold Ctx.checkAssignments; clean0106
  all_goals exact h _ _

theorem clean_checkImportsExports : Clean x.checkImportsExports := by
  unfold Ctx.checkImportsExports; clean0106

theorem clean_checkMode : Clean x.checkMode := by unfold Ctx.checkMode; clean0106

theorem clean_checkNonReactive : Clean x.checkNonReactive := by
  unfold Ctx.checkNonReactive; clean0106

theorem clean_checkLegacy : Clean x.checkLegacy := by unfold Ctx.checkLegacy; clean0106

theorem clean_checkAttributeDuplicates : Clean x.checkAttributeDuplicates := by
  unfold Ctx.checkAttributeDuplicates; clean0106

theorem clean_checkOptionsElement : Clean x.checkOptionsElement := by
  unfold Ctx.checkOptionsElement; clean0106

theorem clean_checkComponentWide : Clean x.checkComponentWide := by
  unfold Ctx.checkComponentWide; clean0106

/-! ## The rules of one element that are not those of this package -/

theorem clean_directiveDiags (e : Element) : Clean (Ctx.directiveDiags e) := by
  unfold Ctx.directiveDiags; clean0106

theorem clean_dups : ∀ (l : List (String × Span)) (seen : List String),
    Clean (Ctx.legacyElementDiags.dups l seen)
  | [], _ => by unfold Ctx.legacyElementDiags.dups; clean0106
  | (t, s) :: rest, seen => by
    have ih := clean_dups rest
    unfold Ctx.legacyElementDiags.dups; clean0106
    all_goals exact ih _

theorem clean_legacyElementDiags (v : FragVisit) (ign : List String) (e : Element) :
    Clean (x.legacyElementDiags v ign e) := by
  have h := clean_dups
  unfold Ctx.legacyElementDiags; clean0106
  all_goals exact h _ _

theorem clean_elementDiags (v : FragVisit) (ign : List String) (e : Element) :
    Clean (x.elementDiags v ign e) := by
  have h1 := clean_directiveDiags e
  have h2 := clean_legacyElementDiags x v ign e
  unfold Ctx.elementDiags; clean0106

theorem clean_fragmentDiags (v : FragVisit) : Clean (x.fragmentDiags v) := by
  have h := clean_elementDiags x v
  unfold Ctx.fragmentDiags; clean0106
  all_goals exact h _ _

theorem clean_checkTemplate : Clean x.checkTemplate := by
  unfold Ctx.checkTemplate
  exact clean_append (clean_flatMap (clean_fragmentDiags x)) (clean_checkComponentWide x)

/-! ## The extended rules -/

namespace X

/-- A code other than those of the package (sec-component-structure-early-errors,
    sec-component-structure-warnings). -/
def ok : AnyCode → Bool
  | .ext .script_duplicate | .ext .script_invalid_attribute_value | .ext .script_invalid_context
  | .ext .script_reserved_attribute | .ext .style_duplicate | .base .script_unknown_attribute
  | .base .script_context_deprecated | .base .attribute_duplicate => false
  | _ => true

/-- No diagnostic of `l` has a code of the package. -/
def XClean (l : List XDiagnostic) : Prop := ∀ d ∈ l, ok d.code = true

/-- An optional diagnostic does not have a code of the package. -/
def XCleanO (o : Option XDiagnostic) : Prop := ∀ d, o = some d → ok d.code = true

/-- An optional code is not a code of the package. -/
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
syntax "names0106" : tactic
macro_rules
  | `(tactic| names0106) => `(tactic| repeat' (first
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
    refine append (append (append hws ?_) ?_) ?_ <;> names0106

theorem validateTagName_clean (t : Option String) : XCleanC (XCtx.validateTagName t) := by
  unfold XCtx.validateTagName; names0106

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
      · names0106
    · exact nil
  · names0106

/-! ### The template and the scripts -/

theorem checkCustomElementProps_clean : XClean y.checkCustomElementProps := by
  unfold XCtx.checkCustomElementProps; names0106
theorem checkPlacement_clean : XClean y.checkPlacement := by
  unfold XCtx.checkPlacement XCtx.elementPlacement XCtx.textPlacement XCtx.placementDiag; names0106
theorem checkAutoClosed_clean : XClean y.checkAutoClosed := by unfold XCtx.checkAutoClosed; names0106
theorem checkElements_clean : XClean y.checkElements := by
  unfold XCtx.checkElements XCtx.elementDiags; names0106
theorem validateBindTarget_clean (d : Directive) (e : Element) (n : String) :
    XCleanC (XCtx.validateBindTarget d e n) := by
  unfold XCtx.validateBindTarget; names0106
  all_goals
    rename_i h
    repeat' split at h
    all_goals first | (cases h; done) | (cases h; exact someC rfl)
theorem checkBindings_clean : XClean y.checkBindings := by
  have h := validateBindTarget_clean
  unfold XCtx.checkBindings; names0106
  all_goals exact h _ _ _
theorem checkRuneUsage_clean : XClean y.checkRuneUsage := by
  unfold XCtx.checkRuneUsage; names0106
theorem checkTags_clean : XClean y.checkTags := by
  unfold XCtx.checkTags XCtx.renderDiags XCtx.debugDiags; names0106
theorem checkCustomRenderer_clean : XClean y.checkCustomRenderer := by
  unfold XCtx.checkCustomRenderer; names0106
theorem checkTypeScript_clean : XClean y.checkTypeScript := by unfold XCtx.checkTypeScript; names0106
theorem checkBidi_clean : XClean y.checkBidi := by unfold XCtx.checkBidi; names0106
theorem ignoreWordCode_clean (w : String) : XCleanC (ignoreWordCode w) := by
  unfold ignoreWordCode; names0106
theorem wordDiags_clean (d : String) (sp : Span) : XClean (y.wordDiags d sp) := by
  have h := ignoreWordCode_clean
  unfold XCtx.wordDiags; names0106
  all_goals exact h _
theorem checkIgnoreWords_clean : XClean y.checkIgnoreWords := by
  have h := wordDiags_clean y
  unfold XCtx.checkIgnoreWords XCtx.htmlIgnoreDiags; names0106
  all_goals exact h _ _

theorem complexDiags_clean (c : CssComplexSelector) (b : Bool) : XClean (Css.complexDiags c b) := by
  unfold Css.complexDiags; names0106
theorem ruleDiags_clean (a b : Bool) (l : CssSelectorList) (bl : List CssNode) (sp : Span) :
    XClean (Css.ruleDiags a b l bl sp) := by
  have h := complexDiags_clean
  unfold Css.ruleDiags; names0106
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

end X

end SvelteStatic.Pkg01SourceText06
