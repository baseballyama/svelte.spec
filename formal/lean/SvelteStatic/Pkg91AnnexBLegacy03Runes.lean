/-
  Annex D.3 (SvelteStatic), package 91-annex-b-legacy-03: what is no error in runes mode
  (legacy.reactive.runes-invalid, legacy.props.runes-invalid).

  `ordinary c` is the component `c` in which every labelled statement at the top level of the module
  script, and every export specifier list `export { ... }` of the instance script that does not
  export the name `default`, is an ordinary statement with the same text. `check_ord` and `full_ord`:
  in runes mode the full check gives the same diagnostics for the two components, except the
  warnings `non_reactive_update` and `state_referenced_locally`, which count an exported variable as
  reassigned (state.variable.reassigned-export-specifier). In particular all errors are the same.
  The method is that of `Pkg01SourceText02Plain.lean`.

  * legacy.reactive.runes-invalid: `label_no_error`, `nested_label_no_error`,
    `reactive_only_instance`, `no_legacy_warning`
  * legacy.props.runes-invalid: `specifier_no_error` (that the specifier is an export is
    `runes_specifier_is_export` of `Pkg91AnnexBLegacy03Options`)
-/
import SvelteStatic.Pkg91AnnexBLegacy03
import SvelteStatic.Pkg91AnnexBLegacy03Classes
import SvelteStatic.Pkg01SourceText02
import SvelteStatic.Pkg01SourceText02Nested
import SvelteStatic.Pkg01SourceText03

namespace SvelteStatic.Pkg91AnnexBLegacy03

open SvelteCore SvelteStatic SvelteStatic.Pkg01SourceText01
open SvelteStatic.Pkg01SourceText03 (exportsDefault)
open SvelteStatic.Pkg01SourceText02 (withRef_runes)

/-- A labelled statement of the module script as an ordinary statement
    (legacy.reactive.runes-invalid). -/
def ordModule : TopLevelItem → TopLevelItem
  | .labeled _ _ code => .statement code
  | it => it

/-- An export specifier list of the instance script as an ordinary statement, unless it exports the
    name `default` (legacy.props.runes-invalid, source.export.default-specifier). -/
def ordInstance : TopLevelItem → TopLevelItem
  | .exportNamed specs none code =>
    if exportsDefault specs then .exportNamed specs none code else .statement code
  | it => it

theorem ordInstance_cases (specs : List ExportSpecifier) (code : Js) :
    ordInstance (.exportNamed specs none code) = .exportNamed specs none code ∨
      ordInstance (.exportNamed specs none code) = .statement code := by
  unfold ordInstance
  dsimp only
  split
  · exact .inl rfl
  · exact .inr rfl

/-- The statements of a script with `ordModule` or `ordInstance` (sec-script-content). -/
def ordScript (s : Script) : Script :=
  { s with body := s.body.map (if scriptIsModule s then ordModule else ordInstance) }

/-- The component whose module script has no labelled statement and whose instance script has no
    export specifier list at the top level (legacy.reactive.runes-invalid,
    legacy.props.runes-invalid). -/
def ordinary (c : Component) : Component := { c with scripts := c.scripts.map ordScript }

/-- A function of the statements does not tell `ordModule it` from `it`. -/
syntax "ordm" : tactic
macro_rules | `(tactic| ordm) => `(tactic| (intro it; cases it <;> rfl))
/-- A function of the statements does not tell `ordInstance it` from `it`. -/
syntax "ordi" : tactic
macro_rules | `(tactic| ordi) => `(tactic| (intro it; cases it <;> first
  | rfl
  | (rename_i src _; cases src <;> first
      | rfl
      | (rcases ordInstance_cases _ _ with h | h
         all_goals first | (rw [h]; done) | (rw [h]; rfl)))))

section Frames
variable (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)

theorem ord_isModule (s : Script) : scriptIsModule (ordScript s) = scriptIsModule s := rfl

theorem ord_instance : instanceScript (ordinary c) = (instanceScript c).map ordScript := by
  unfold instanceScript ordinary
  rw [List.find?_map]; rfl

theorem ord_module : moduleScript (ordinary c) = (moduleScript c).map ordScript := by
  unfold moduleScript ordinary
  rw [List.find?_map]; rfl

theorem ord_items : itemsOf (instanceScript (ordinary c)) =
    (itemsOf (instanceScript c)).map ordInstance := by
  rw [ord_instance]
  cases h : instanceScript c with
  | none => rfl
  | some s =>
    have : scriptIsModule s = false := by simpa using List.find?_some h
    simp [itemsOf, ordScript, this]

theorem ord_modItems : itemsOf (moduleScript (ordinary c)) =
    (itemsOf (moduleScript c)).map ordModule := by
  rw [ord_module]
  cases h : moduleScript c with
  | none => rfl
  | some s =>
    have : scriptIsModule s = true := by simpa using List.find?_some h
    simp [itemsOf, ordScript, this]

theorem map_flatMap {α : Type} {g : TopLevelItem → TopLevelItem} (f : TopLevelItem → List α)
    (h : ∀ it, f (g it) = f it) (l : List TopLevelItem) : (l.map g).flatMap f = l.flatMap f := by
  rw [List.flatMap_map]; congr 1; funext it; exact h it

theorem map_filterMap {α : Type} {g : TopLevelItem → TopLevelItem} (f : TopLevelItem → Option α)
    (h : ∀ it, f (g it) = f it) (l : List TopLevelItem) : (l.map g).filterMap f = l.filterMap f := by
  rw [List.filterMap_map]; congr 1; funext it; exact h it

theorem map_any {g : TopLevelItem → TopLevelItem} (f : TopLevelItem → Bool)
    (h : ∀ it, f (g it) = f it) (l : List TopLevelItem) : (l.map g).any f = l.any f := by
  rw [List.any_map]; congr 1; funext it; exact h it

theorem ordModule_bindings (s : ScopeKind) (l : List TopLevelItem) :
    (l.map ordModule).flatMap (itemBindings s) = l.flatMap (itemBindings s) :=
  map_flatMap _ (by ordm) l

theorem ordInstance_bindings (s : ScopeKind) (l : List TopLevelItem) :
    (l.map ordInstance).flatMap (itemBindings s) = l.flatMap (itemBindings s) :=
  map_flatMap _ (by ordi) l

theorem ord_moduleFrame : moduleFrame (ordinary c) = moduleFrame c := by
  unfold moduleFrame
  rw [ord_modItems, ord_items, ordModule_bindings, ordInstance_bindings]

theorem ord_declared : declaredInstanceBindings (ordinary c) = declaredInstanceBindings c := by
  unfold declaredInstanceBindings
  rw [ord_items, ordInstance_bindings]

theorem ord_implicit : implicitBindings st (ordinary c) = implicitBindings st c := by
  unfold implicitBindings
  rw [ord_items, map_flatMap _ (by ordi), ord_declared, ord_moduleFrame]

theorem ord_instanceFrame : instanceFrame st (ordinary c) = instanceFrame st c := by
  unfold instanceFrame; rw [ord_declared, ord_implicit]

theorem ord_effective : effectiveRunes syn o (ordinary c) = effectiveRunes syn o c := rfl

theorem ord_moduleEnv : moduleEnv (ordinary c) = moduleEnv c := by
  unfold moduleEnv; rw [ord_moduleFrame]

theorem ord_topSnippet : topSnippetFrame (ordinary c) = topSnippetFrame c := rfl

theorem ord_scopeEnv : instanceScopeEnv st (ordinary c) = instanceScopeEnv st c := by
  unfold instanceScopeEnv; rw [ord_instanceFrame, ord_moduleFrame]

theorem ord_instanceEnv : instanceEnv st (ordinary c) = instanceEnv st c := by
  unfold instanceEnv; rw [ord_instanceFrame, ord_moduleFrame, ord_topSnippet]

theorem ord_rune (b : Binding) : bindingRune syn (ordinary c) b = bindingRune syn c b := by
  unfold bindingRune declaredScopeEnv
  rw [ord_moduleEnv, ord_declared, ord_moduleFrame]

theorem ord_visits : fragVisits st (ordinary c) = fragVisits st c := by
  unfold fragVisits rootEnv
  rw [ord_moduleFrame, ord_instanceFrame]
  rfl

theorem ordModule_code : ∀ it : TopLevelItem,
    fragOccs.itemCode (ordModule it) = fragOccs.itemCode it := by ordm

theorem ordInstance_code : ∀ it : TopLevelItem,
    fragOccs.itemCode (ordInstance it) = fragOccs.itemCode it := by ordi

theorem ord_frags : fragOccs st (ordinary c) = fragOccs st c := by
  unfold fragOccs
  rw [ord_modItems, ord_moduleEnv, ord_items, ord_instanceEnv, ord_visits, List.map_map, List.map_map]
  congr 3
  · funext it; simp only [Function.comp, ordModule_code]
  · funext it; simp only [Function.comp, ordInstance_code]

theorem ord_snippets : moduleSnippetFrame syn st (ordinary c) =
    moduleSnippetFrame syn st c := by
  unfold moduleSnippetFrame snippetExportable templateRefOccs
  rw [ord_frags, ord_visits, ord_moduleFrame]
  rfl

theorem ord_refs : refOccs syn st (ordinary c) = refOccs syn st c := by
  unfold refOccs
  rw [ord_frags, ord_visits, ord_snippets]

theorem ord_classRefs : classRefOccs syn st (ordinary c) = classRefOccs syn st c := by
  unfold classRefOccs
  rw [ord_frags, ord_snippets]

theorem ord_candidate (n : String) : isStoreCandidate syn st (ordinary c) n =
    isStoreCandidate syn st c n := by
  unfold isStoreCandidate
  simp only [ord_instanceFrame, ord_moduleFrame, ord_rune]

theorem ord_free (r : RefOcc) : r.isFreeRune syn st (ordinary c) =
    r.isFreeRune syn st c := by
  unfold RefOcc.isFreeRune; rw [ord_candidate]

theorem ord_await : hasTopLevelAwait syn st (ordinary c) =
    hasTopLevelAwait syn st c := by
  unfold hasTopLevelAwait
  rw [ord_frags, ord_instance]
  cases instanceScript c <;> rfl

theorem ord_mode : determineMode syn st o (ordinary c) =
    determineMode syn st o c := by
  unfold determineMode
  simp only [ord_effective, ord_await, ord_refs, ord_free]

theorem ord_storeSubscription (n : String) :
    isStoreSubscription syn st o (ordinary c) n = isStoreSubscription syn st o c n := by
  unfold isStoreSubscription
  simp only [ord_effective, ord_scopeEnv, ord_rune]

theorem ord_storeSub (r : RefOcc) : r.isStoreSub syn st o (ordinary c) =
    r.isStoreSub syn st o c := by
  unfold RefOcc.isStoreSub; rw [ord_storeSubscription]

theorem ord_isRune (r : RefOcc) : r.isRune syn st o (ordinary c) =
    r.isRune syn st o c := by
  unfold RefOcc.isRune; rw [ord_storeSub, ord_effective]

end Frames

/-! ## The groups of rules -/

section Groups
variable (x : Ctx)

/-- The context with the statements of `ordinary` (legacy.reactive.runes-invalid,
    legacy.props.runes-invalid). -/
def ordCtx (x : Ctx) : Ctx := { x with c := ordinary x.c }

theorem ord_inst : (ordCtx x).instItems = x.instItems.map ordInstance := ord_items x.c
theorem ord_mod : (ordCtx x).modItems = x.modItems.map ordModule := ord_modItems x.c
theorem fragDecls_ord (sc : ScopeKind) (ns : List Node) :
    fragDecls x.st sc ns = fragDecls x.st sc ns := rfl

theorem ord_scriptMap {c : Component} {α : Type} (f : Script → α) (h : ∀ s, f (ordScript s) = f s) :
    (ordinary c).scripts.map f = c.scripts.map f := by
  unfold ordinary
  simp only [List.map_map]
  congr 1
  funext s
  exact h s

theorem ord_scriptFlat {c : Component} {α : Type} (f : Script → List α) (h : ∀ s, f (ordScript s) = f s) :
    (ordinary c).scripts.flatMap f = c.scripts.flatMap f := by
  rw [List.flatMap_def, List.flatMap_def, ord_scriptMap f h]

theorem ord_attrs {c : Component} : (ordinary c).scripts.map (·.attributes) = c.scripts.map (·.attributes) :=
  ord_scriptMap _ (fun _ => rfl)

theorem ord_attrFlat {c : Component} {α : Type} (f : List StaticAttribute → List α) :
    (ordinary c).scripts.flatMap (fun s => f s.attributes) =
      c.scripts.flatMap (fun s => f s.attributes) :=
  ord_scriptFlat _ (fun _ => rfl)

theorem ord_storeDiags (n : String) : (ordCtx x).storeDiags n = x.storeDiags n := by
  unfold Ctx.storeDiags
  simp only [ordCtx, ord_storeSub, ord_scopeEnv, ord_effective]
  rfl

theorem ord_storeNames : (ordCtx x).storeNames = x.storeNames := by
  unfold Ctx.storeNames
  simp only [ordCtx, ord_storeSub]

theorem ord_memberRoot (e : Js) : (ordCtx x).memberRoot e = x.memberRoot e := by
  induction e using (measure (fun e : Js => e.text.length)).wf.induction with
  | h e ih =>
    rw [Ctx.memberRoot, Ctx.memberRoot]
    have : (ordCtx x).syn = x.syn := rfl
    rw [this]
    split
    · rfl
    · split
      · exact ih _ (by assumption)
      · rfl
    · split
      · exact ih _ (by assumption)
      · rfl
    · split
      · exact ih _ (by assumption)
      · rfl
    · rfl

theorem ord_bindTarget (b : Directive) : (ordCtx x).bindTarget b = x.bindTarget b := by
  unfold Ctx.bindTarget
  simp only [ord_memberRoot]
  rfl

theorem ord_reassigned (b : Binding) : (ordCtx x).reassigned b = x.reassigned b := by
  unfold Ctx.reassigned
  simp only [ord_bindTarget]
  rfl

theorem ord_assignCode (b : Bool) (bd : Binding) :
    (ordCtx x).assignCode b bd = x.assignCode b bd := by
  unfold Ctx.assignCode Ctx.isLetPropsId
  simp only [ordCtx, ord_rune]
  rfl

theorem ord_callDiags (r : RefOcc) (site : RefSite) (n : String) (sp : List Bool) (aw : Bool)
    (rest : List RefStep) :
    (ordCtx x).callDiags r site n sp aw rest = x.callDiags r site n sp aw rest := rfl

theorem ord_runeWalk (r : RefOcc) (site : RefSite) (sp : Span) :
    ∀ (steps : List RefStep) (n : String), Ctx.runeDiags.walk (ordCtx x) r site sp n steps =
      Ctx.runeDiags.walk x r site sp n steps
  | [], n => by simp only [Ctx.runeDiags.walk]
  | .computed :: _, n => by simp only [Ctx.runeDiags.walk]
  | .member p :: rest, n => by simp only [Ctx.runeDiags.walk, ord_runeWalk r site sp rest]
  | .callee .. :: _, n => by simp only [Ctx.runeDiags.walk, ord_callDiags]

theorem ord_runeDiags (r : RefOcc) : (ordCtx x).runeDiags r = x.runeDiags r := by
  unfold Ctx.runeDiags
  exact ord_runeWalk x r _ _ _ _

theorem p1 : (ordCtx x).checkDuplicates = x.checkDuplicates := by
  unfold Ctx.checkDuplicates
  rw [ord_mod, ord_inst]
  simp only [ordModule_bindings, ordInstance_bindings]
  rw [map_flatMap _ (g := ordInstance) (by ordi)]
  simp only [ordCtx, ord_instanceFrame]
  rfl
theorem ord_reactive (js : Js) : (ordCtx x).isReactiveStatement js = x.isReactiveStatement js := by
  unfold Ctx.isReactiveStatement
  rw [ord_inst, map_any _ (by ordi)]
theorem p2 : (ordCtx x).checkDollarNames = x.checkDollarNames := by
  have hb : ∀ f, (ordCtx x).baseDepth f = x.baseDepth f := by
    intro f
    unfold Ctx.baseDepth
    rw [ord_reactive]
  unfold Ctx.checkDollarNames
  simp only [hb]
  rfl
theorem p3 : (ordCtx x).checkGlobalRefs = x.checkGlobalRefs := by
  rfl
theorem p4 : (ordCtx x).checkArguments = x.checkArguments := by
  rfl
theorem p5 : (ordCtx x).checkStores = x.checkStores := by
  unfold Ctx.checkStores
  rw [ord_storeNames]
  congr 1
  funext n
  exact ord_storeDiags x n
theorem p6 : (ordCtx x).checkDollarSnippets = x.checkDollarSnippets := by
  unfold Ctx.checkDollarSnippets
  simp only [ord_storeDiags, ord_storeNames]
  simp only [ordCtx, ord_storeSub]
  rfl
theorem p7 : (ordCtx x).checkImportsExports = x.checkImportsExports := by
  unfold Ctx.checkImportsExports
  rw [ord_mod, ord_inst]
  simp only [List.filterMap_append, List.flatMap_append]
  rw [ordModule_bindings, ordInstance_bindings, map_flatMap _ (g := ordModule) (by ordm),
    map_filterMap _ (g := ordModule) (by ordm), map_filterMap _ (g := ordInstance),
    map_flatMap _ (g := ordModule) (by ordm), map_flatMap _ (g := ordInstance) (by ordi)]
  · simp only [ord_reassigned]
    simp only [ordCtx, ord_rune, ord_snippets, ord_moduleFrame]
    rfl
  · intro it
    cases it <;> try rfl
    rename_i specs src code
    cases src with
    | some _ => rfl
    | none =>
      cases h : exportsDefault specs with
      | true => simp only [ordInstance, h, ↓reduceIte]
      | false =>
        unfold exportsDefault at h
        simp [ordInstance, exportsDefault, h]
theorem p8 (hr : x.runes = true) : (ordCtx x).checkMode = x.checkMode := by
  have hr' : (ordCtx x).runes = true := hr
  unfold Ctx.checkMode
  rw [hr, hr', ord_inst]
  simp only [↓reduceIte]
  rw [map_filterMap _ (by ordi)]
  rfl
theorem p9 : (ordCtx x).checkBinds = x.checkBinds := by
  unfold Ctx.checkBinds
  simp only [ord_bindTarget, ord_assignCode]
  simp only [ordCtx, ord_storeSubscription]
  rfl
theorem p10 : (ordCtx x).checkAwait = x.checkAwait := by
  unfold Ctx.checkAwait
  rw [ord_inst, map_filterMap]
  · rfl
  · intro it; dsimp only; rw [ordInstance_code]
theorem p11 : (ordCtx x).checkRunes = x.checkRunes := by
  unfold Ctx.checkRunes Ctx.runeRefs
  have h : (ordCtx x).runeDiags = x.runeDiags := funext (ord_runeDiags x)
  rw [h]
  simp only [ordCtx, ord_isRune]
  rfl
theorem p12 : (ordCtx x).checkProps = x.checkProps := by
  unfold Ctx.checkProps
  rw [ord_inst, map_flatMap _ (by ordi)]
  simp only [ordCtx, ord_scopeEnv]
  rfl
theorem p13 : (ordCtx x).checkAssignments = x.checkAssignments := by
  unfold Ctx.checkAssignments
  simp only [ord_assignCode]
  rfl
theorem p14 : (ordCtx x).checkTemplate = x.checkTemplate := by
  rfl
theorem p15 : (ordCtx x).checkScriptWarnings = x.checkScriptWarnings := by
  unfold Ctx.checkScriptWarnings
  simp only [ordCtx, ord_module]
  rw [ord_attrFlat (fun as => as.filterMap _)]
  cases moduleScript x.c <;> rfl
/-- The warnings that count an exported variable as reassigned
    (state.variable.reassigned-export-specifier). -/
def exportWarning (d : Diagnostic) : Bool := decide (d.code = .non_reactive_update)

theorem nonReactive_only {d : Diagnostic} (h : d ∈ x.checkNonReactive) : exportWarning d = true := by
  unfold Ctx.checkNonReactive at h
  split at h
  · cases h
  · obtain ⟨b, _, h⟩ := List.mem_filterMap.mp h
    dsimp only at h
    split at h <;> cases h
    rfl

theorem p16 : (ordCtx x).checkNonReactive.filter (fun d => !exportWarning d) =
    x.checkNonReactive.filter (fun d => !exportWarning d) := by
  have h : ∀ y : Ctx, y.checkNonReactive.filter (fun d => !exportWarning d) = [] := by
    intro y
    rw [List.filter_eq_nil_iff]
    intro d hd
    simp [nonReactive_only y hd]
  rw [h, h]
theorem p17 (hr : x.runes = true) : (ordCtx x).checkLegacy = x.checkLegacy := by
  have hr' : (ordCtx x).runes = true := hr
  unfold Ctx.checkLegacy
  rw [hr, hr']
  rfl
theorem p18 : (ordCtx x).checkAttributeDuplicates = x.checkAttributeDuplicates := by
  unfold Ctx.checkAttributeDuplicates
  simp (disch := (intros; exact rfl)) only [ordCtx, ord_attrs]
  rfl
theorem p19 : (ordCtx x).checkOptionsElement = x.checkOptionsElement := by
  rfl

theorem ord_base (hr : x.runes = true) : (ordCtx x).base.filter (fun d => !exportWarning d) =
    x.base.filter (fun d => !exportWarning d) := by
  unfold Ctx.base
  rw [p1, p2, p3, p4, p5, p6, p7, p8 _ hr, p9, p10, p11, p12, p13, p14, p15, p17 _ hr, p18, p19]
  simp only [List.filter_append, p16]

theorem ord_ignores (sp : Span) : (ordCtx x).scriptIgnoreCodes sp = x.scriptIgnoreCodes sp := by
  unfold Ctx.scriptIgnoreCodes
  have h : (ordCtx x).c.scripts.filter (fun s => s.content.span.contains sp) =
      (x.c.scripts.filter (fun s => s.content.span.contains sp)).map ordScript := by
    unfold ordCtx ordinary
    simp only [List.filter_map]
    rfl
  rw [h]
  simp only [List.flatMap_map]
  rfl

theorem ord_withRef (r : RefOcc) : (ordCtx x).withRef r = ordCtx (x.withRef r) := by
  unfold Ctx.withRef ordCtx
  have h : ({ x with c := ordinary x.c } : Ctx).modeWith r =
      x.modeWith r := by
    unfold Ctx.modeWith
    simp only [ord_effective, ord_free]
  rw [h]

end Groups

theorem ord_mkCtx (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component) :
    mkCtx syn st o (ordinary c) = ordCtx (mkCtx syn st o c) := by
  unfold mkCtx ordCtx
  rw [ord_mode, ord_frags, ord_refs, ord_visits, ord_classRefs]

theorem mem_of_filter {l l' : List Diagnostic}
    (h : l.filter (fun d => !exportWarning d) = l'.filter (fun d => !exportWarning d))
    {d : Diagnostic} (hd : exportWarning d = false) : d ∈ l ↔ d ∈ l' := by
  have h1 : d ∈ l.filter (fun d => !exportWarning d) ↔ d ∈ l'.filter (fun d => !exportWarning d) := by
    rw [h]
  simpa [List.mem_filter, hd] using h1

/-- The errors of a list do not depend on its warnings. -/
theorem errors_only (r : RefOcc) (l : List Diagnostic) :
    l.filter (fun d => d.severity == .error && decide (d.span = r.ref.span)) =
      (l.filter (fun d => !exportWarning d)).filter
        (fun d => d.severity == .error && decide (d.span = r.ref.span)) := by
  rw [List.filter_filter]
  congr 1
  funext d
  cases hw : exportWarning d with
  | false => simp
  | true =>
    have : d.code = .non_reactive_update := by simpa [exportWarning] using hw
    have : d.severity = .warning := by unfold Diagnostic.severity; rw [this]; rfl
    rw [this]; rfl

theorem classNames_congr {l l' : List Diagnostic} (r : RefOcc)
    (h : l.filter (fun d => !exportWarning d) = l'.filter (fun d => !exportWarning d)) :
    Ctx.classNameDiags l r = Ctx.classNameDiags l' r := by
  unfold Ctx.classNameDiags
  rw [errors_only r l, errors_only r l', h]

/-- **In runes mode the labels of the module script and the export specifiers of the instance
    script change no diagnostic of `check`**, except the warning `non_reactive_update`
    (legacy.reactive.runes-invalid, legacy.props.runes-invalid). -/
theorem check_ord (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (hm : determineMode syn st o c = .runes) (d : Diagnostic) (hd : exportWarning d = false) :
    d ∈ check syn st o (ordinary c) ↔ d ∈ check syn st o c := by
  have hr : (mkCtx syn st o c).runes = true := by
    unfold Ctx.runes mkCtx; rw [hm]; rfl
  unfold check
  simp only [List.mem_filter, List.mem_append]
  rw [ord_mkCtx, mem_of_filter (ord_base _ hr) hd]
  have h1 : (ordCtx (mkCtx syn st o c)).checkClassNames = (mkCtx syn st o c).checkClassNames := by
    unfold Ctx.checkClassNames
    have h2 : (ordCtx (mkCtx syn st o c)).classRefs = (mkCtx syn st o c).classRefs := by
      unfold ordCtx; rfl
    rw [h2]
    have h3 : (fun r => Ctx.classNameDiags ((ordCtx (mkCtx syn st o c)).withRef r).base r) =
        fun r => Ctx.classNameDiags ((mkCtx syn st o c).withRef r).base r := by
      funext r
      rw [ord_withRef]
      exact classNames_congr r (ord_base _ (withRef_runes hm r))
    exact congrArg (fun f => List.flatMap f (mkCtx syn st o c).classRefs) h3
  rw [h1]
  refine and_congr_right fun _ => ?_
  unfold Ctx.suppressed
  rw [ord_ignores]

/-! ## The rules of the extended model -/

section Extended
variable (y : XCtx)

/-- `ordCtx` in the context of the extended model (mode.runes.other-labels). -/
def ordX (y : XCtx) : XCtx := { y with x := ordCtx y.x }

theorem x_checkCompileOptions : (ordX y).checkCompileOptions = y.checkCompileOptions := by
  rfl

theorem x_checkOptionsAttributes : (ordX y).checkOptionsAttributes = y.checkOptionsAttributes := by
  rfl

theorem x_checkCustomElementProps : (ordX y).checkCustomElementProps = y.checkCustomElementProps := by
  unfold XCtx.checkCustomElementProps
  have h : (ordX y).x.instItems = y.x.instItems.map ordInstance := ord_inst y.x
  rw [h, map_flatMap _ (by ordi)]
  simp only [ordX, ordCtx, ord_scopeEnv]
  rfl

theorem x_checkStructure : (ordX y).checkStructure = y.checkStructure := by
  have h : ∀ p : Script → Bool, (∀ s, p (ordScript s) = p s) →
      ((ordinary y.x.c).scripts.filter p) = (y.x.c.scripts.filter p).map ordScript := by
    intro p hp
    unfold ordinary
    simp only [List.filter_map]
    congr 2
    funext s
    exact hp s
  unfold XCtx.checkStructure
  simp only [ordX, ordCtx]
  rw [ord_attrFlat (fun as => as.flatMap _), h _ (fun _ => rfl), h _ (fun _ => rfl)]
  simp only [← List.map_drop, ← List.map_append, List.map_map]
  congr 3

theorem x_checkPlacement : (ordX y).checkPlacement = y.checkPlacement := by
  rfl

theorem x_checkAutoClosed : (ordX y).checkAutoClosed = y.checkAutoClosed := by
  rfl

theorem x_checkElements : (ordX y).checkElements = y.checkElements := by
  rfl

theorem x_checkBindings : (ordX y).checkBindings = y.checkBindings := by
  unfold XCtx.checkBindings
  have h : ∀ b, (ordX y).x.bindTarget b = y.x.bindTarget b := ord_bindTarget y.x
  simp only [h]
  rfl

theorem ord_stripParens (e : Js) : (ordX y).stripParens e = y.stripParens e := by
  induction e using (measure (fun e : Js => e.text.length)).wf.induction with
  | h e ih =>
    rw [XCtx.stripParens, XCtx.stripParens]
    have : (ordX y).x.syn = y.x.syn := rfl
    rw [this]
    split
    · split
      · exact ih _ (by assumption)
      · rfl
    · rfl

theorem x_checkTags : (ordX y).checkTags = y.checkTags := by
  unfold XCtx.checkTags XCtx.renderDiags XCtx.debugDiags
  simp only [ord_stripParens]
  rfl

theorem x_checkCustomRenderer : (ordX y).checkCustomRenderer = y.checkCustomRenderer := by
  rfl

theorem x_checkRuneUsage : (ordX y).checkRuneUsage = y.checkRuneUsage := by
  unfold XCtx.checkRuneUsage
  simp only [ordX, ordCtx, ord_storeSubscription]
  rfl

theorem x_checkTypeScript : (ordX y).checkTypeScript = y.checkTypeScript := by
  rfl

theorem x_checkBidi : (ordX y).checkBidi = y.checkBidi := by
  unfold XCtx.checkBidi
  have h : ∀ sp, (ordX y).x.scriptIgnoreCodes sp = y.x.scriptIgnoreCodes sp :=
    ord_ignores y.x
  simp only [h]
  rfl

theorem x_checkIgnoreWords : (ordX y).checkIgnoreWords = y.checkIgnoreWords := by
  unfold XCtx.checkIgnoreWords
  have h : (ordX y).x.c = ordinary y.x.c := rfl
  have h1 : ∀ s, scriptIgnoreComment (ordinary y.x.c) s = scriptIgnoreComment y.x.c s :=
    fun _ => rfl
  simp only [h]
  rw [ord_scriptFlat]
  · simp only [h1]
    rfl
  · intro s; rfl

theorem ord_rules : (ordX y).rules = y.rules := by
  unfold XCtx.rules
  rw [x_checkCompileOptions, x_checkOptionsAttributes, x_checkCustomElementProps, x_checkStructure,
    x_checkPlacement, x_checkAutoClosed, x_checkElements, x_checkBindings, x_checkTags,
    x_checkCustomRenderer, x_checkRuneUsage, x_checkTypeScript, x_checkBidi, x_checkIgnoreWords]
  rfl

end Extended

/-- Whether a code is one of the two warnings that count an exported variable as reassigned
    (state.variable.reassigned-export-specifier). -/
def exportCode (k : SvelteStatic.Unified.UCode) : Prop :=
  k = .base .non_reactive_update ∨ k = .es .state_referenced_locally

/-- `check_ord` for the extended model. -/
theorem checkAll_ord (syn : JsSyntax) (st : JsStatic) (jc : JsCodes) (co : OptValue)
    (filtered : List String) (c : Component)
    (hm : determineMode syn st (CheckOptions.ofCompile co) c = .runes) (d : XDiagnostic)
    (hd : d.code ≠ .base .non_reactive_update) :
    d ∈ checkAll syn st jc co filtered (ordinary c) ↔ d ∈ checkAll syn st jc co filtered c := by
  unfold checkAll
  simp only
  rw [ord_mkCtx]
  have h : (⟨ordCtx (mkCtx syn st (CheckOptions.ofCompile co) c), jc, co⟩ : XCtx) =
      ordX ⟨mkCtx syn st (CheckOptions.ofCompile co) c, jc, co⟩ := rfl
  have hb : d ∈ (check syn st (CheckOptions.ofCompile co) (ordinary c)).map XDiagnostic.ofBase ↔
      d ∈ (check syn st (CheckOptions.ofCompile co) c).map XDiagnostic.ofBase := by
    simp only [List.mem_map]
    refine exists_congr fun e => and_congr_left fun he => ?_
    refine check_ord _ _ _ _ hm e ?_
    subst he
    simpa [exportWarning, XDiagnostic.ofBase] using hd
  have hc : (ordX ⟨mkCtx syn st (CheckOptions.ofCompile co) c, jc, co⟩).isCustomRenderer =
      XCtx.isCustomRenderer ⟨mkCtx syn st (CheckOptions.ofCompile co) c, jc, co⟩ := rfl
  rw [h, ord_rules, hc]
  simp only [ord_ignores]
  split <;> simp only [List.mem_filter, List.mem_append, hb]

/-! ## The unified check -/

section Full
open SvelteStatic.Unified SvelteStatic.Es SvelteStatic.Rows

theorem ord_componentDiags (x : Ctx) (gs : List PlacedGroup) (d : EDiag)
    (hd : d.code ≠ .state_referenced_locally) :
    d ∈ componentDiags (ordCtx x) gs ↔ d ∈ componentDiags x gs := by
  have h : ∀ l, declTagDiags (ordCtx x) l = declTagDiags x l := by
    intro l
    unfold declTagDiags
    simp only [ord_reassigned]
    rfl
  have h1 : ∀ A ρ, d ∉ referencedLocally A ρ := by
    intro A ρ hm
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm
    exact hd rfl
  have h2 : ∀ A ρ, d ∉ referencedInFunctions A ρ := by
    intro A ρ hm
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm
    exact hd rfl
  have h3 : ∀ (x : Ctx) (g : PlacedGroup), d ∉ (if (!x.runes) = true then [] else
      if (g.place == .template) = true then
        referencedInFunctions (analyze g.roots) (reassignedIn x g.place (analyze g.roots))
      else referencedLocally (analyze g.roots) (reassignedIn x g.place (analyze g.roots))) := by
    intro x g
    split
    · exact List.not_mem_nil
    · split
      · exact h2 _ _
      · exact h1 _ _
  unfold componentDiags
  simp only [h, List.mem_append, List.mem_flatMap, h3, false_or]
  exact Iff.rfl

theorem ord_creation (x : Ctx) (side : SideTable) (gs : List PlacedGroup) :
    componentCreationSpans (ordCtx x) side gs = componentCreationSpans x side gs := by
  have h : ∀ b, isDefaultSvelteBinding (ordinary x.c) b = isDefaultSvelteBinding x.c b := by
    intro b
    unfold isDefaultSvelteBinding
    rw [ord_modItems, ord_items, List.any_append, map_any _ (by ordm), map_any _ (by ordi),
      ← List.any_append]
  have h2 : (ordCtx x).c = ordinary x.c := rfl
  have h3 : ∀ isp, calleeIsComponent (ordCtx x) isp = calleeIsComponent x isp := by
    intro isp
    unfold calleeIsComponent
    rw [h2]
    simp only [show isDefaultSvelteBinding (ordinary x.c) = isDefaultSvelteBinding x.c from
      funext h]
    rfl
  unfold componentCreationSpans
  congr 1
  funext e
  unfold compCreationOf
  simp only [h3]

theorem ord_tagInvalid (x : Ctx) (u : UniOracle) :
    tagInvalidSpans u (ordCtx x) = tagInvalidSpans u x := rfl

/-- **`check_ord` for the full check that the executable runs**: in runes mode a labelled statement of
    the module script and an export specifier list of the instance script (that does not export
    the name `default`) are diagnosed like an ordinary statement with the same text, except for the
    two warnings of `exportCode`. In particular they are never an error
    (legacy.reactive.runes-invalid, legacy.props.runes-invalid). -/
theorem full_ord (u : UInput) (c : Component) (hm : modeOf u c = .runes) (d : UDiag)
    (hd : ¬exportCode d.code) :
    d ∈ checkUnifiedFull u (ordinary c) ↔ d ∈ checkUnifiedFull u c := by
  have hx : u.ctx (ordinary c) = ordCtx (u.ctx c) := ord_mkCtx _ _ _ _
  have h1 : d ∈ (checkAll (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static) u.codes
      u.compileOptions u.filtered (ordinary c)).map UDiag.ofX ↔
      d ∈ (checkAll (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static) u.codes
        u.compileOptions u.filtered c).map UDiag.ofX := by
    simp only [List.mem_map]
    refine exists_congr fun e => and_congr_left fun he => ?_
    refine checkAll_ord _ _ _ _ _ _ hm e ?_
    intro hc
    obtain ⟨k, s⟩ := e
    cases hc
    subst he
    exact hd (.inl rfl)
  have h2 : constRefSpans (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static)
      (CheckOptions.ofCompile u.compileOptions) (ordinary c) =
      constRefSpans (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static)
        (CheckOptions.ofCompile u.compileOptions) c := by
    unfold constRefSpans
    rw [ord_visits, ord_refs]
  have h3 : SvelteStatic.A11y.a11yCheck (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static)
      (CheckOptions.ofCompile u.compileOptions) u.text.toJsText u.renderer (ordinary c) =
      SvelteStatic.A11y.a11yCheck (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static)
        (CheckOptions.ofCompile u.compileOptions) u.text.toJsText u.renderer c := by
    unfold SvelteStatic.A11y.a11yCheck
    rw [ord_mode]
    rfl
  have hk : keepW (ordCtx (u.ctx c)) u.filtered = keepW (u.ctx c) u.filtered := by
    funext e
    unfold keepW
    rw [ord_ignores]
  have h4 : d ∈ (componentDiags (ordCtx (u.ctx c)) u.groups).map UDiag.ofE ↔
      d ∈ (componentDiags (u.ctx c) u.groups).map UDiag.ofE := by
    simp only [List.mem_map]
    refine exists_congr fun e => and_congr_left fun he => ?_
    refine ord_componentDiags _ _ e ?_
    intro hc
    subst he
    exact hd (.inr (by unfold UDiag.ofE; rw [hc]))
  unfold checkUnifiedFull checkUnified
  rw [hx, ord_tagInvalid]
  dsimp only
  change _ ∈ _ ++ ((componentDiags (u.ctx (ordinary c)) _).map _ ++
    (componentCreationSpans (u.ctx (ordinary c)) _ _).map _).filter
      (keepW (u.ctx (ordinary c)) _) ++ _ ++ _ ++ _ ↔ _
  rw [hx, h2, h3, ord_creation, hk]
  simp only [List.mem_append, List.mem_filter, h1, h4]
  exact Iff.rfl

end Full

/-! ## The requirements -/

section Requirements
open SvelteStatic.Unified SvelteStatic.Es
open SvelteStatic.Rows (constRefSpans)
open SvelteStatic.Pkg01SourceText02 (withDollar relabelGroups)

section Dollar
variable (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component) (d : Js → List Span)

theorem dollar_mode : determineMode syn (withDollar st d) o c = determineMode syn st o c :=
  (Pkg01SourceText02.plain_mode syn (withDollar st d) o c d).symm.trans
    (Pkg01SourceText02.plain_mode syn st o c d)

theorem dollar_visits : fragVisits (withDollar st d) c = fragVisits st c :=
  (Pkg01SourceText02.plain_visits (withDollar st d) c d).symm.trans
    (Pkg01SourceText02.plain_visits st c d)

theorem dollar_refs : refOccs syn (withDollar st d) c = refOccs syn st c :=
  (Pkg01SourceText02.plain_refs syn (withDollar st d) c d).symm.trans
    (Pkg01SourceText02.plain_refs syn st c d)

theorem dollar_ctx : mkCtx syn (withDollar st d) o c =
    { mkCtx syn st o c with st := withDollar st d } := by
  have h1 := dollar_mode syn st o c d
  have h2 := dollar_visits st c d
  have h3 := dollar_refs syn st c d
  have h4 : fragOccs (withDollar st d) c = fragOccs st c :=
    (Pkg01SourceText02.plain_frags (withDollar st d) c d).symm.trans
      (Pkg01SourceText02.plain_frags st c d)
  have h5 : classRefOccs syn (withDollar st d) c = classRefOccs syn st c :=
    (Pkg01SourceText02.plain_classRefs syn (withDollar st d) c d).symm.trans
      (Pkg01SourceText02.plain_classRefs syn st c d)
  unfold mkCtx
  simp only [h1, h2, h3, h4, h5]

end Dollar

variable (u : UInput) (c : Component)

/-- The warnings of legacy script rules do not exist in runes mode: a statement labelled `$` that is
    not a reactive statement, a reference to a module binding in one, and an unused exported `let`
    are no warnings either (legacy.reactive.runes-invalid, legacy.props.runes-invalid). -/
theorem no_legacy_warning (hm : modeOf u c = .runes) (k : Code)
    (hk : k = .reactive_declaration_invalid_placement ∨
      k = .reactive_declaration_module_script_dependency ∨ k = .export_let_unused) (sp : Span) :
    ¬Reported u c k sp := by
  have hr : (u.ctx c).runes = true := (runes_iff u c).mpr hm
  rcases hk with rfl | rfl | rfl
  · rw [reported_iff u c _ sp rfl (by decide) (.inl rfl), (mem_checkLegacy _ sp).1, hr]
    rintro ⟨⟨h | h, _⟩, _⟩
    · exact (mem_checkScriptWarnings (u.ctx c) sp).2.2.1 h
    · cases h.1
  · rw [mem_recomputed u c _ sp (.inr rfl), mem_moduleDependencies, hr]
    rintro ⟨h | h, _⟩
    · cases h.1
    · cases unusedProps_code h
  · rw [unused_iff, hm]
    rintro ⟨h, _⟩
    cases h

/-- In runes mode none of the codes that `checkReported` corrects is reported. -/
theorem no_corrected (hm : modeOf u c = .runes) (d : UDiag) (h : corrected d.code) :
    d ∉ checkReported u c := by
  obtain ⟨k, sp⟩ := d
  rcases h with h | h | h <;> cases h
  · exact no_legacy_warning u c hm _ (.inr (.inr rfl)) sp
  · exact no_legacy_warning u c hm _ (.inr (.inl rfl)) sp
  · exact no_legacy_warning u c hm _ (.inl rfl) sp

/-- `full_ord` for the check that the executable runs. -/
theorem reported_ord (hm : modeOf u c = .runes) (d : UDiag) (hd : ¬exportCode d.code) :
    d ∈ checkReported u (ordinary c) ↔ d ∈ checkReported u c := by
  have hm' : modeOf u (ordinary c) = .runes := by
    unfold modeOf at hm ⊢
    rw [show u.ctx (ordinary c) = ordCtx (u.ctx c) from ord_mkCtx _ _ _ _]
    exact hm
  by_cases h : corrected d.code
  · exact ⟨fun hr => absurd hr (no_corrected u _ hm' d h), fun hr => absurd hr (no_corrected u _ hm d h)⟩
  · rw [checkReported_other u _ d h, checkReported_other u _ d h, full_ord u c hm d hd]

/-- **In runes mode a statement labelled `$` of the module script is no error**
    (legacy.reactive.runes-invalid, "it is an ordinary labelled statement"): an error is reported for
    the component exactly when it is reported for the component in which each labelled statement of
    the module script is an unlabelled statement with the same text (`ordinary`). The only
    statements with the label `$` that are an error are those at the top level of the instance
    script, `reactive_only_instance`. -/
theorem label_no_error (hm : modeOf u c = .runes) (d : UDiag) (he : d.code.severity = .error) :
    d ∈ checkReported u (ordinary c) ↔ d ∈ checkReported u c := by
  refine reported_ord u c hm d ?_
  rintro (h | h) <;> rw [h] at he <;> exact absurd he (by decide)

/-- In runes mode the error for a statement labelled `$` needs one at the top level of the instance
    script (legacy.reactive.runes-invalid). -/
theorem reactive_only_instance (hm : modeOf u c = .runes) :
    (∃ sp, Reported u c .legacy_reactive_statement_invalid sp) ↔
      ∃ b code, TopLevelItem.labeled "$" b code ∈ itemsOf (instanceScript c) := by
  rw [← Pkg01SourceText02.reactive_iff (u := u) hm]
  unfold Pkg01SourceText02.Reported
  exact exists_congr fun sp => checkReported_other u c _ (by simp [corrected])

/-- **In runes mode a nested statement labelled `$`** (in a block or a function of either script, or
    in a function of a template expression) **is no error** (legacy.reactive.runes-invalid): with
    every nested label `$` replaced by another label in the syntax trees (`relabelGroups`), the full
    check reports the same errors, those of the class rules, which read the trees, included; and the
    same warnings, except that the statement leaves out the warnings of the rules that read the trees
    themselves (the codes `.es`, about the places of references and of classes, and
    `legacy_component_creation`). -/
theorem nested_label_no_error (hm : modeOf u c = .runes) (d : UDiag)
    (h1 : d.code.severity = .error ∨
      (∀ k, d.code ≠ .es k) ∧ d.code ≠ .new .legacy_component_creation) :
    d ∈ checkReported { u with groups := Pkg01SourceText02.relabelGroups u.groups } c ↔
      d ∈ checkReported u c := by
  let u' : UInput := { u with groups := relabelGroups u.groups }
  have hsyn : uSyn u'.groups u.syntax = uSyn u.groups u.syntax :=
    Pkg01SourceText02.uSyn_relabel u.groups u.syntax
  have hst := Pkg01SourceText02.uSt_relabel u.groups u.syntax u.static
  have hall : checkAll (uSyn u'.groups u.syntax) (uSt u'.groups u.syntax u.static) u.codes
      u.compileOptions u.filtered c = checkAll (uSyn u.groups u.syntax)
        (uSt u.groups u.syntax u.static) u.codes u.compileOptions u.filtered c :=
    Pkg01SourceText02.nested_label_kept _ _ _ _ _ _ _ hm
  have hctx : u'.ctx c = { u.ctx c with st := uSt u'.groups u.syntax u.static } := by
    show mkCtx (uSyn u'.groups u.syntax) (uSt u'.groups u.syntax u.static) _ c = _
    rw [hsyn, hst, dollar_ctx]
    rfl
  have hm' : modeOf u' c = .runes := by
    unfold modeOf; rw [hctx]; exact hm
  have hconst : constRefSpans (uSyn u'.groups u.syntax) (uSt u'.groups u.syntax u.static)
      (CheckOptions.ofCompile u.compileOptions) c = constRefSpans (uSyn u.groups u.syntax)
        (uSt u.groups u.syntax u.static) (CheckOptions.ofCompile u.compileOptions) c := by
    rw [hsyn, hst]
    unfold constRefSpans
    rw [dollar_visits, dollar_refs]
    rfl
  have ha11y : SvelteStatic.A11y.a11yCheck (uSyn u'.groups u.syntax)
      (uSt u'.groups u.syntax u.static) (CheckOptions.ofCompile u.compileOptions)
        u.text.toJsText u.renderer c = SvelteStatic.A11y.a11yCheck (uSyn u.groups u.syntax)
      (uSt u.groups u.syntax u.static) (CheckOptions.ofCompile u.compileOptions)
        u.text.toJsText u.renderer c := by
    rw [hsyn, hst]
    unfold SvelteStatic.A11y.a11yCheck
    rw [dollar_mode]
  have htag : tagInvalidSpans u.side.uni (u'.ctx c) = tagInvalidSpans u.side.uni (u.ctx c) := by
    rw [hctx]; rfl
  have hes : ∀ (x x' : Ctx), x'.runes = x.runes →
      (d ∈ ((componentDiags x' u'.groups).map UDiag.ofE ++ (componentCreationSpans x' u.side u'.groups).map
        (fun s => (⟨.new .legacy_component_creation, s⟩ : UDiag))).filter (keepW x' u.filtered) ↔
      d ∈ ((componentDiags x u.groups).map UDiag.ofE ++ (componentCreationSpans x u.side u.groups).map
        (fun s => (⟨.new .legacy_component_creation, s⟩ : UDiag))).filter (keepW x u.filtered)) := by
    intro x x' hx
    have hcreate : ∀ l : List Span, d.code ≠ .new .legacy_component_creation →
        d ∉ l.map (fun s => (⟨.new .legacy_component_creation, s⟩ : UDiag)) := by
      intro l h hm
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hm
      exact h rfl
    have hc : d.code ≠ .new .legacy_component_creation := by
      rcases h1 with h1 | h1
      · intro h; rw [h] at h1; cases h1
      · exact h1.2
    simp only [List.mem_filter, List.mem_append, hcreate _ hc, or_false, List.mem_map]
    rcases h1 with h1 | h1
    · have hk : ∀ x, keepW x u.filtered d = true := by
        intro x
        unfold keepW
        rw [show d.severity = .error from h1]; rfl
      simp only [hk, and_true]
      refine exists_congr fun e => and_congr_left fun he => ?_
      have hs : e.code.severity = .error := by rw [← he] at h1; exact h1
      rw [componentErrors_relabel x' u.groups e hs, componentErrors x' _ e hs, componentErrors x _ e hs, hx]
    · have hno : ∀ e : EDiag, UDiag.ofE e ≠ d := fun e he => h1.1 e.code (by rw [← he]; rfl)
      simp only [hno, and_false, exists_false, false_and]
  by_cases h : corrected d.code
  · exact ⟨fun hr => absurd hr (no_corrected u' c hm' d h), fun hr => absurd hr (no_corrected u c hm d h)⟩
  · rw [checkReported_other _ c d h, checkReported_other _ c d h]
    unfold checkUnifiedFull checkUnified
    dsimp only
    rw [hall, hconst, ha11y, htag]
    simp only [List.mem_append]
    refine or_congr_left (or_congr_left (or_congr_left (or_congr_right ?_)))
    refine hes (u.ctx c) (u'.ctx c) ?_
    rw [(runes_iff u' c).mpr hm', (runes_iff u c).mpr hm]

/-- **In runes mode an export specifier of a `let` binding is no error**
    (legacy.props.runes-invalid): `legacy_export_invalid` is reported exactly at the exported `let`
    declarations, so never at a specifier; and any other error is reported exactly when it is
    reported without the specifier list (`label_no_error`, whose component `ordinary c` has no such
    list). What the specifier does instead is `runes_specifier_is_export`. -/
theorem specifier_no_error (hm : modeOf u c = .runes) :
    (∀ sp, Reported u c .legacy_export_invalid sp ↔ Pkg01SourceText03.ExportLet c sp) ∧
    (∀ d : UDiag, d.code.severity = .error →
      (d ∈ checkReported u (ordinary c) ↔ d ∈ checkReported u c)) ∧
    ∀ specs code, .exportNamed specs none code ∈ itemsOf (instanceScript (ordinary c)) →
      exportsDefault specs = true := by
  refine ⟨fun sp => ?_, label_no_error u c hm, fun specs code h => ?_⟩
  · rw [← Pkg01SourceText03.let_runes_iff u c sp hm]
    exact checkReported_other u c _ (by simp [corrected])
  · rw [ord_items] at h
    obtain ⟨it, _, h⟩ := List.mem_map.mp h
    cases it with
    | exportNamed sp f cd =>
      cases f with
      | none =>
        unfold ordInstance at h
        dsimp only at h
        split at h
        · cases h; assumption
        · cases h
      | some _ => cases h
    | _ => cases h

end Requirements

end SvelteStatic.Pkg91AnnexBLegacy03
