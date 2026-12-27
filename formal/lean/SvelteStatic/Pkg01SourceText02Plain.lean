/-
  Annex D.3 (SvelteStatic), package 01-source-text-02: labelled statements that are ordinary
  statements in runes mode (mode.runes.other-labels, mode.runes.nested-dollar-label).

  `plainLabels c` is the component in which every top-level statement of the instance script with a
  label other than `$` is recorded as a statement without a label. `check_plain`: in runes mode the
  check gives the same diagnostics for the two components, and it does not read where the nested
  statements labelled `$` are (`JsStatic.dollarLabels`).

  See spec/93-annex-d-formal/05-static.md (sec-annex-d-static-mode-errors).
-/
import SvelteStatic.Pkg01SourceText02Clean
import SvelteStatic.UnifiedFull

namespace SvelteStatic.Pkg01SourceText02

open SvelteCore SvelteStatic SvelteStatic.Pkg01SourceText01

/-- A labelled statement with a label other than `$` as a statement without a label
    (mode.runes.other-labels). -/
def plainItem : TopLevelItem → TopLevelItem
  | .labeled l b code => if l = "$" then .labeled l b code else .statement code
  | it => it

/-- The statements of the script without labels other than `$` (mode.runes.other-labels). -/
def plainScript (s : Script) : Script := { s with body := s.body.map plainItem }

/-- The component whose instance script has no top-level statement with a label other than `$`
    (mode.runes.other-labels). -/
def plainLabels (c : Component) : Component :=
  { c with scripts := c.scripts.map (fun s => if scriptIsModule s then s else plainScript s) }

/-- The static oracle with other answers about the nested statements labelled `$`
    (mode.runes.nested-dollar-label). -/
def withDollar (st : JsStatic) (d : Js → List Span) : JsStatic := { st with dollarLabels := d }

section Frames
variable (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component) (d : Js → List Span)

theorem plain_isModule (s : Script) : scriptIsModule (plainScript s) = scriptIsModule s := rfl

theorem plain_instance : instanceScript (plainLabels c) = (instanceScript c).map plainScript := by
  unfold instanceScript plainLabels
  simp only
  induction c.scripts with
  | nil => rfl
  | cons s l ih =>
    cases h : scriptIsModule s
    · simp [h, plain_isModule]
    · simpa [h] using ih

theorem plain_module : moduleScript (plainLabels c) = moduleScript c := by
  unfold moduleScript plainLabels
  simp only
  induction c.scripts with
  | nil => rfl
  | cons s l ih =>
    cases h : scriptIsModule s
    · simpa [h, plain_isModule] using ih
    · simp [h]

theorem plain_items : itemsOf (instanceScript (plainLabels c)) =
    (itemsOf (instanceScript c)).map plainItem := by
  rw [plain_instance]
  cases instanceScript c <;> rfl

theorem plain_bindings (s : ScopeKind) (it : TopLevelItem) :
    itemBindings s (plainItem it) = itemBindings s it := by
  cases it <;> try rfl
  unfold plainItem
  dsimp only
  split <;> rfl

theorem plain_flatMap {α : Type} (f : TopLevelItem → List α)
    (h : ∀ l b code, l ≠ "$" → f (.statement code) = f (.labeled l b code)) (l : List TopLevelItem) :
    (l.map plainItem).flatMap f = l.flatMap f := by
  rw [List.flatMap_map]
  congr 1
  funext it
  cases it <;> try rfl
  unfold plainItem
  dsimp only
  split
  · rfl
  · exact h _ _ _ (by assumption)

theorem plain_bind (s : ScopeKind) (l : List TopLevelItem) :
    (l.map plainItem).flatMap (itemBindings s) = l.flatMap (itemBindings s) :=
  plain_flatMap _ (fun _ _ _ _ => rfl) l

theorem plain_filterMap {α : Type} (f : TopLevelItem → Option α)
    (h : ∀ l b code, l ≠ "$" → f (.statement code) = f (.labeled l b code)) (l : List TopLevelItem) :
    (l.map plainItem).filterMap f = l.filterMap f := by
  rw [List.filterMap_map]
  congr 1
  funext it
  cases it <;> try rfl
  unfold plainItem
  dsimp only [Function.comp]
  split
  · rfl
  · exact h _ _ _ (by assumption)

theorem match_dollar {α : Type} (f : Js → Js → α) (y : α) {l : String} {b code : Js} (h : l ≠ "$") :
    (match TopLevelItem.labeled l b code with | .labeled "$" b c => f b c | _ => y) = y := by
  split
  · rename_i he; cases he; exact absurd rfl h
  · rfl

theorem plain_moduleFrame : moduleFrame (plainLabels c) = moduleFrame c := by
  unfold moduleFrame
  rw [plain_module, plain_items, plain_flatMap _ (fun _ _ _ _ => rfl)]

theorem plain_declared : declaredInstanceBindings (plainLabels c) = declaredInstanceBindings c := by
  unfold declaredInstanceBindings
  rw [plain_items, plain_flatMap _ (fun _ _ _ _ => rfl)]

theorem plain_implicit : implicitBindings (withDollar st d) (plainLabels c) = implicitBindings st c := by
  unfold implicitBindings
  rw [plain_items, plain_flatMap, plain_declared, plain_moduleFrame]
  · rfl
  · intro l b code hl
    exact (match_dollar _ _ hl).symm

theorem plain_instanceFrame : instanceFrame (withDollar st d) (plainLabels c) = instanceFrame st c := by
  unfold instanceFrame; rw [plain_declared, plain_implicit]

theorem plain_effective : effectiveRunes syn o (plainLabels c) = effectiveRunes syn o c := rfl

theorem plain_moduleEnv : moduleEnv (plainLabels c) = moduleEnv c := by
  unfold moduleEnv; rw [plain_moduleFrame]

theorem plain_topSnippet : topSnippetFrame (plainLabels c) = topSnippetFrame c := rfl

theorem plain_scopeEnv : instanceScopeEnv (withDollar st d) (plainLabels c) = instanceScopeEnv st c := by
  unfold instanceScopeEnv; rw [plain_instanceFrame, plain_moduleFrame]

theorem plain_instanceEnv : instanceEnv (withDollar st d) (plainLabels c) = instanceEnv st c := by
  unfold instanceEnv; rw [plain_instanceFrame, plain_moduleFrame, plain_topSnippet]

theorem plain_rune (b : Binding) : bindingRune syn (plainLabels c) b = bindingRune syn c b := by
  unfold bindingRune declaredScopeEnv
  rw [plain_moduleEnv, plain_declared, plain_moduleFrame]

theorem plain_visits : fragVisits (withDollar st d) (plainLabels c) = fragVisits st c := by
  rw [← fragVisits_congr (st := withDollar st d) (st' := st) rfl c]
  unfold fragVisits rootEnv
  rw [plain_moduleFrame]
  have h : instanceFrame (withDollar st d) (plainLabels c) = instanceFrame (withDollar st d) c := by
    rw [plain_instanceFrame]; exact (instanceFrame_congr (st := withDollar st d) (st' := st) rfl c).symm
  rw [h]
  rfl

theorem plain_code (it : TopLevelItem) :
    fragOccs.itemCode (plainItem it) = fragOccs.itemCode it := by
  cases it <;> try rfl
  unfold plainItem
  dsimp only
  split <;> rfl

theorem plain_frags : fragOccs (withDollar st d) (plainLabels c) = fragOccs st c := by
  unfold fragOccs
  rw [plain_module, plain_moduleEnv, plain_items, plain_instanceEnv, plain_visits, List.map_map]
  congr 3
  funext it
  simp only [Function.comp, plain_code]

theorem plain_snippets : moduleSnippetFrame syn (withDollar st d) (plainLabels c) =
    moduleSnippetFrame syn st c := by
  unfold moduleSnippetFrame snippetExportable templateRefOccs
  rw [plain_frags, plain_visits, plain_moduleFrame]
  rfl

theorem plain_refs : refOccs syn (withDollar st d) (plainLabels c) = refOccs syn st c := by
  unfold refOccs
  rw [plain_frags, plain_visits, plain_snippets]

theorem plain_classRefs : classRefOccs syn (withDollar st d) (plainLabels c) = classRefOccs syn st c := by
  unfold classRefOccs
  rw [plain_frags, plain_snippets]
  rfl

theorem plain_candidate (n : String) : isStoreCandidate syn (withDollar st d) (plainLabels c) n =
    isStoreCandidate syn st c n := by
  unfold isStoreCandidate
  simp only [plain_instanceFrame, plain_moduleFrame, plain_rune]

theorem plain_free (r : RefOcc) : r.isFreeRune syn (withDollar st d) (plainLabels c) =
    r.isFreeRune syn st c := by
  unfold RefOcc.isFreeRune; rw [plain_candidate]

theorem plain_await : hasTopLevelAwait syn (withDollar st d) (plainLabels c) =
    hasTopLevelAwait syn st c := by
  unfold hasTopLevelAwait
  rw [plain_frags, plain_instance]
  cases instanceScript c <;> rfl

theorem plain_mode : determineMode syn (withDollar st d) o (plainLabels c) =
    determineMode syn st o c := by
  unfold determineMode
  simp only [plain_effective, plain_await, plain_refs, plain_free]

theorem plain_storeSubscription (n : String) :
    isStoreSubscription syn (withDollar st d) o (plainLabels c) n = isStoreSubscription syn st o c n := by
  unfold isStoreSubscription
  simp only [plain_effective, plain_scopeEnv, plain_rune]

theorem plain_storeSub (r : RefOcc) : r.isStoreSub syn (withDollar st d) o (plainLabels c) =
    r.isStoreSub syn st o c := by
  unfold RefOcc.isStoreSub; rw [plain_storeSubscription]

theorem plain_isRune (r : RefOcc) : r.isRune syn (withDollar st d) o (plainLabels c) =
    r.isRune syn st o c := by
  unfold RefOcc.isRune; rw [plain_storeSub, plain_effective]; rfl

end Frames

/-! ## The groups of rules -/

section Groups
variable (x : Ctx) (d : Js → List Span)

/-- The context with the statements of `plainLabels` and other answers about nested `$` labels
    (mode.runes.other-labels, mode.runes.nested-dollar-label). -/
def plainCtx (x : Ctx) (d : Js → List Span) : Ctx :=
  { x with st := withDollar x.st d, c := plainLabels x.c }

theorem plain_inst : (plainCtx x d).instItems = x.instItems.map plainItem := plain_items x.c
theorem plain_mod : (plainCtx x d).modItems = x.modItems := by
  unfold Ctx.modItems plainCtx; rw [plain_module]
theorem fragDecls_plain (sc : ScopeKind) (ns : List Node) :
    fragDecls (withDollar x.st d) sc ns = fragDecls x.st sc ns := rfl

theorem plain_scriptMap {c : Component} {α : Type} (f : Script → α) (h : ∀ s, f (plainScript s) = f s) :
    (plainLabels c).scripts.map f = c.scripts.map f := by
  unfold plainLabels
  simp only [List.map_map]
  congr 1
  funext s
  simp only [Function.comp]
  split
  · rfl
  · exact h s

theorem plain_scriptFlat {c : Component} {α : Type} (f : Script → List α) (h : ∀ s, f (plainScript s) = f s) :
    (plainLabels c).scripts.flatMap f = c.scripts.flatMap f := by
  rw [List.flatMap_def, List.flatMap_def, plain_scriptMap f h]

theorem plain_attrs {c : Component} : (plainLabels c).scripts.map (·.attributes) = c.scripts.map (·.attributes) :=
  plain_scriptMap _ (fun _ => rfl)

theorem plain_attrFlat {c : Component} {α : Type} (f : List StaticAttribute → List α) :
    (plainLabels c).scripts.flatMap (fun s => f s.attributes) =
      c.scripts.flatMap (fun s => f s.attributes) :=
  plain_scriptFlat _ (fun _ => rfl)

theorem plain_storeDiags (n : String) : (plainCtx x d).storeDiags n = x.storeDiags n := by
  unfold Ctx.storeDiags
  simp only [plainCtx, plain_storeSub, plain_scopeEnv, plain_effective]
  rfl

theorem plain_storeNames : (plainCtx x d).storeNames = x.storeNames := by
  unfold Ctx.storeNames
  simp only [plainCtx, plain_storeSub]

theorem plain_memberRoot (e : Js) : (plainCtx x d).memberRoot e = x.memberRoot e := by
  induction e using (measure (fun e : Js => e.text.length)).wf.induction with
  | h e ih =>
    rw [Ctx.memberRoot, Ctx.memberRoot]
    have : (plainCtx x d).syn = x.syn := rfl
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

theorem plain_bindTarget (b : Directive) : (plainCtx x d).bindTarget b = x.bindTarget b := by
  unfold Ctx.bindTarget
  simp only [plain_memberRoot]
  rfl

theorem plain_reassigned (b : Binding) : (plainCtx x d).reassigned b = x.reassigned b := by
  unfold Ctx.reassigned
  simp only [plain_bindTarget]
  rfl

theorem plain_assignCode (b : Bool) (bd : Binding) :
    (plainCtx x d).assignCode b bd = x.assignCode b bd := by
  unfold Ctx.assignCode Ctx.isLetPropsId
  simp only [plainCtx, plain_rune]
  rfl

theorem plain_callDiags (r : RefOcc) (site : RefSite) (n : String) (sp : List Bool) (aw : Bool)
    (rest : List RefStep) :
    (plainCtx x d).callDiags r site n sp aw rest = x.callDiags r site n sp aw rest := rfl

theorem plain_runeWalk (r : RefOcc) (site : RefSite) (sp : Span) :
    ∀ (steps : List RefStep) (n : String), Ctx.runeDiags.walk (plainCtx x d) r site sp n steps =
      Ctx.runeDiags.walk x r site sp n steps
  | [], n => by simp only [Ctx.runeDiags.walk]
  | .computed :: _, n => by simp only [Ctx.runeDiags.walk]
  | .member p :: rest, n => by simp only [Ctx.runeDiags.walk, plain_runeWalk r site sp rest]
  | .callee .. :: _, n => by simp only [Ctx.runeDiags.walk, plain_callDiags]

theorem plain_runeDiags (r : RefOcc) : (plainCtx x d).runeDiags r = x.runeDiags r := by
  unfold Ctx.runeDiags
  exact plain_runeWalk x d r _ _ _ _

theorem p1 : (plainCtx x d).checkDuplicates = x.checkDuplicates := by
  unfold Ctx.checkDuplicates
  rw [plain_mod, plain_inst]
  simp (disch := (intros; exact rfl)) only [plain_bind, plain_flatMap]
  simp only [plainCtx, plain_instanceFrame, fragDecls_plain]
  rfl
theorem plain_reactive (js : Js) : (plainCtx x d).isReactiveStatement js = x.isReactiveStatement js := by
  unfold Ctx.isReactiveStatement
  rw [plain_inst, List.any_map]
  congr 1
  funext it
  cases it with
  | labeled l b code =>
    by_cases hl : l = "$"
    · subst hl; rfl
    · simp only [Function.comp_apply, plainItem, hl, ↓reduceIte]
      symm; split
      · rename_i h; cases h; exact absurd rfl hl
      · rfl
  | _ => rfl
theorem p2 : (plainCtx x d).checkDollarNames = x.checkDollarNames := by
  have hb : ∀ f, (plainCtx x d).baseDepth f = x.baseDepth f := by
    intro f
    unfold Ctx.baseDepth
    rw [plain_reactive]
  unfold Ctx.checkDollarNames
  simp only [hb]
  rfl
theorem p3 : (plainCtx x d).checkGlobalRefs = x.checkGlobalRefs := by
  rfl
theorem p4 : (plainCtx x d).checkArguments = x.checkArguments := by
  rfl
theorem p5 : (plainCtx x d).checkStores = x.checkStores := by
  unfold Ctx.checkStores
  rw [plain_storeNames]
  congr 1
  funext n
  exact plain_storeDiags x d n
theorem p6 : (plainCtx x d).checkDollarSnippets = x.checkDollarSnippets := by
  unfold Ctx.checkDollarSnippets
  simp only [plain_storeDiags, plain_storeNames]
  simp only [plainCtx, plain_storeSub, fragDecls_plain]
  rfl
theorem p7 : (plainCtx x d).checkImportsExports = x.checkImportsExports := by
  unfold Ctx.checkImportsExports
  rw [plain_mod, plain_inst]
  simp only [List.filterMap_append, List.flatMap_append]
  simp (disch := (intros; exact rfl)) only [plain_bind, plain_flatMap, plain_filterMap, plain_reassigned]
  simp only [plainCtx, plain_rune, plain_snippets, plain_moduleFrame]
  rfl
theorem p8 (hr : x.runes = true) : (plainCtx x d).checkMode = x.checkMode := by
  have hr' : (plainCtx x d).runes = true := hr
  unfold Ctx.checkMode
  rw [hr, hr', plain_inst]
  simp only [↓reduceIte]
  rw [plain_filterMap]
  · rfl
  · intro l b code hl
    split
    · rename_i he; cases he
    · rename_i he; cases he
    · split
      · rename_i he; cases he; exact absurd rfl hl
      · rename_i he; cases he
      · rfl
theorem p9 : (plainCtx x d).checkBinds = x.checkBinds := by
  unfold Ctx.checkBinds
  simp only [plain_bindTarget, plain_assignCode]
  simp only [plainCtx, plain_storeSubscription]
  rfl
theorem p10 : (plainCtx x d).checkAwait = x.checkAwait := by
  unfold Ctx.checkAwait
  rw [plain_inst, plain_filterMap _ (fun _ _ _ _ => rfl)]
  rfl
theorem p11 : (plainCtx x d).checkRunes = x.checkRunes := by
  unfold Ctx.checkRunes Ctx.runeRefs
  have h : (plainCtx x d).runeDiags = x.runeDiags := funext (plain_runeDiags x d)
  rw [h]
  simp only [plainCtx, plain_isRune]
  rfl
theorem p12 : (plainCtx x d).checkProps = x.checkProps := by
  unfold Ctx.checkProps
  rw [plain_inst, plain_flatMap _ (fun _ _ _ _ => rfl)]
  simp only [plainCtx, plain_scopeEnv]
  rfl
theorem p13 : (plainCtx x d).checkAssignments = x.checkAssignments := by
  unfold Ctx.checkAssignments
  simp only [plain_assignCode]
  rfl
theorem p14 : (plainCtx x d).checkTemplate = x.checkTemplate := by
  rfl
theorem p15 : (plainCtx x d).checkScriptWarnings = x.checkScriptWarnings := by
  unfold Ctx.checkScriptWarnings
  simp (disch := (intros; exact rfl)) only [plainCtx, plain_module]
  rw [plain_attrFlat (fun as => as.filterMap _)]
  rfl
theorem p16 : (plainCtx x d).checkNonReactive = x.checkNonReactive := by
  unfold Ctx.checkNonReactive
  rw [plain_mod, plain_inst]
  simp (disch := (intros; exact rfl)) only [plain_flatMap, plain_reassigned]
  simp only [plainCtx, plain_instanceFrame, plain_rune]
  rfl
theorem p17 (hr : x.runes = true) : (plainCtx x d).checkLegacy = x.checkLegacy := by
  have hr' : (plainCtx x d).runes = true := hr
  unfold Ctx.checkLegacy
  rw [hr, hr']
  rfl
theorem p18 : (plainCtx x d).checkAttributeDuplicates = x.checkAttributeDuplicates := by
  unfold Ctx.checkAttributeDuplicates
  simp (disch := (intros; exact rfl)) only [plainCtx, plain_attrs]
  rfl
theorem p19 : (plainCtx x d).checkOptionsElement = x.checkOptionsElement := by
  rfl

theorem plain_base (hr : x.runes = true) : (plainCtx x d).base = x.base := by
  unfold Ctx.base
  rw [p1, p2, p3, p4, p5, p6, p7, p8 _ _ hr, p9, p10, p11, p12, p13, p14, p15, p16, p17 _ _ hr, p18, p19]

theorem plain_ignores (sp : Span) : (plainCtx x d).scriptIgnoreCodes sp = x.scriptIgnoreCodes sp := by
  unfold Ctx.scriptIgnoreCodes
  have h : (plainCtx x d).c.scripts.filter (fun s => s.content.span.contains sp) =
      (x.c.scripts.filter (fun s => s.content.span.contains sp)).map
        (fun s => if scriptIsModule s then s else plainScript s) := by
    unfold plainCtx plainLabels
    simp only [List.filter_map]
    congr 2
    funext s
    simp only [Function.comp]
    split <;> rfl
  rw [h]
  simp only [List.flatMap_map]
  congr 2
  funext s
  split <;> rfl

theorem plain_withRef (r : RefOcc) : (plainCtx x d).withRef r = plainCtx (x.withRef r) d := by
  unfold Ctx.withRef plainCtx
  have h : ({ x with st := withDollar x.st d, c := plainLabels x.c } : Ctx).modeWith r =
      x.modeWith r := by
    unfold Ctx.modeWith
    simp only [plain_effective, plain_free]
  rw [h]

end Groups

theorem plain_mkCtx (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (d : Js → List Span) : mkCtx syn (withDollar st d) o (plainLabels c) =
      plainCtx (mkCtx syn st o c) d := by
  unfold mkCtx plainCtx
  rw [plain_mode, plain_frags, plain_refs, plain_visits, plain_classRefs]

/-- A component in runes mode stays in it with the name of a class expression as an additional
    reference (sec-freerunereference). -/
theorem withRef_runes {syn : JsSyntax} {st : JsStatic} {o : CheckOptions} {c : Component}
    (hm : determineMode syn st o c = .runes) (r : RefOcc) :
    ((mkCtx syn st o c).withRef r).runes = true := by
  have h : (mkCtx syn st o c).modeWith r = .runes := by
    have hx : (mkCtx syn st o c).mode = .runes := hm
    unfold Ctx.modeWith
    rw [hx]
    have h2 : effectiveRunes (mkCtx syn st o c).syn (mkCtx syn st o c).opts (mkCtx syn st o c).c =
        effectiveRunes syn o c := rfl
    rw [h2]
    unfold determineMode at hm
    cases he : effectiveRunes syn o c with
    | none => rfl
    | some b =>
      cases b
      · rw [he] at hm; cases hm
      · rfl
  unfold Ctx.runes Ctx.withRef
  rw [h]; rfl

/-- **Labelled statements are ordinary statements in runes mode** (mode.runes.other-labels,
    mode.runes.nested-dollar-label): a component in runes mode has the same diagnostics as the
    component in which each top-level statement of the instance script with a label other than `$`
    is a statement without a label, whatever the oracle answers about nested statements labelled
    `$`. The label of a statement is thus no reason to reject a component, except a `$` at the top
    level (mode.runes.reactive-statement). -/
theorem check_plain (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (d : Js → List Span) (hm : determineMode syn st o c = .runes) :
    check syn (withDollar st d) o (plainLabels c) = check syn st o c := by
  have hr : (mkCtx syn st o c).runes = true := by
    unfold Ctx.runes mkCtx; rw [hm]; rfl
  unfold check
  simp only
  rw [plain_mkCtx, plain_base _ _ hr]
  have h1 : (plainCtx (mkCtx syn st o c) d).checkClassNames = (mkCtx syn st o c).checkClassNames := by
    unfold Ctx.checkClassNames
    have h2 : (plainCtx (mkCtx syn st o c) d).classRefs = (mkCtx syn st o c).classRefs := by
      unfold plainCtx; rfl
    rw [h2]
    have h3 : (fun r => Ctx.classNameDiags
        ((plainCtx (mkCtx syn st o c) d).withRef r).base r) =
        fun r => Ctx.classNameDiags ((mkCtx syn st o c).withRef r).base r := by
      funext r
      rw [plain_withRef, plain_base _ _ (withRef_runes hm r)]
    exact congrArg (fun f => List.flatMap f (mkCtx syn st o c).classRefs) h3
  rw [h1]
  congr 1
  funext e
  unfold Ctx.suppressed
  rw [plain_ignores]

/-! ## The rules of the extended model -/

section Extended
variable (y : XCtx) (d : Js → List Span)

/-- `plainCtx` in the context of the extended model (mode.runes.other-labels). -/
def plainX (y : XCtx) (d : Js → List Span) : XCtx := { y with x := plainCtx y.x d }

theorem x_checkCompileOptions : (plainX y d).checkCompileOptions = y.checkCompileOptions := by
  rfl

theorem x_checkOptionsAttributes : (plainX y d).checkOptionsAttributes = y.checkOptionsAttributes := by
  rfl

theorem x_checkCustomElementProps : (plainX y d).checkCustomElementProps = y.checkCustomElementProps := by
  unfold XCtx.checkCustomElementProps
  have h : (plainX y d).x.instItems = y.x.instItems.map plainItem := plain_inst y.x d
  rw [h]
  simp (disch := (intros; exact rfl)) only [plain_flatMap]
  simp only [plainX, plainCtx, plain_scopeEnv]
  rfl

theorem x_checkStructure : (plainX y d).checkStructure = y.checkStructure := by
  have h : ∀ p : Script → Bool, (∀ s, p (plainScript s) = p s) →
      ((plainLabels y.x.c).scripts.filter p) = (y.x.c.scripts.filter p).map
        (fun s => if scriptIsModule s then s else plainScript s) := by
    intro p hp
    unfold plainLabels
    simp only [List.filter_map]
    congr 2
    funext s
    simp only [Function.comp]
    split
    · rfl
    · exact hp s
  unfold XCtx.checkStructure
  simp only [plainX, plainCtx]
  rw [plain_attrFlat (fun as => as.flatMap _), h _ (fun _ => rfl), h _ (fun _ => rfl)]
  simp only [← List.map_drop, ← List.map_append, List.map_map]
  congr 3
  funext s
  simp only [Function.comp]
  split <;> rfl

theorem x_checkPlacement : (plainX y d).checkPlacement = y.checkPlacement := by
  rfl

theorem x_checkAutoClosed : (plainX y d).checkAutoClosed = y.checkAutoClosed := by
  rfl

theorem x_checkElements : (plainX y d).checkElements = y.checkElements := by
  rfl

theorem x_checkBindings : (plainX y d).checkBindings = y.checkBindings := by
  unfold XCtx.checkBindings
  have h : ∀ b, (plainX y d).x.bindTarget b = y.x.bindTarget b := plain_bindTarget y.x d
  simp only [h]
  rfl

theorem plain_stripParens (e : Js) : (plainX y d).stripParens e = y.stripParens e := by
  induction e using (measure (fun e : Js => e.text.length)).wf.induction with
  | h e ih =>
    rw [XCtx.stripParens, XCtx.stripParens]
    have : (plainX y d).x.syn = y.x.syn := rfl
    rw [this]
    split
    · split
      · exact ih _ (by assumption)
      · rfl
    · rfl

theorem x_checkTags : (plainX y d).checkTags = y.checkTags := by
  unfold XCtx.checkTags XCtx.renderDiags XCtx.debugDiags
  simp only [plain_stripParens]
  rfl

theorem x_checkCustomRenderer : (plainX y d).checkCustomRenderer = y.checkCustomRenderer := by
  rfl

theorem x_checkRuneUsage : (plainX y d).checkRuneUsage = y.checkRuneUsage := by
  unfold XCtx.checkRuneUsage
  simp only [plainX, plainCtx, plain_storeSubscription]
  rfl

theorem x_checkTypeScript : (plainX y d).checkTypeScript = y.checkTypeScript := by
  rfl

theorem x_checkBidi : (plainX y d).checkBidi = y.checkBidi := by
  unfold XCtx.checkBidi
  have h : ∀ sp, (plainX y d).x.scriptIgnoreCodes sp = y.x.scriptIgnoreCodes sp :=
    plain_ignores y.x d
  simp only [h]
  rfl

theorem x_checkIgnoreWords : (plainX y d).checkIgnoreWords = y.checkIgnoreWords := by
  unfold XCtx.checkIgnoreWords
  have h : (plainX y d).x.c = plainLabels y.x.c := rfl
  have h1 : ∀ s, scriptIgnoreComment (plainLabels y.x.c) s = scriptIgnoreComment y.x.c s :=
    fun _ => rfl
  simp only [h]
  rw [plain_scriptFlat]
  · simp only [h1]
    rfl
  · intro s; rfl

theorem plain_rules : (plainX y d).rules = y.rules := by
  unfold XCtx.rules
  rw [x_checkCompileOptions, x_checkOptionsAttributes, x_checkCustomElementProps, x_checkStructure,
    x_checkPlacement, x_checkAutoClosed, x_checkElements, x_checkBindings, x_checkTags,
    x_checkCustomRenderer, x_checkRuneUsage, x_checkTypeScript, x_checkBidi, x_checkIgnoreWords]
  rfl

end Extended

/-- `check_plain` for the extended model (mode.runes.other-labels, mode.runes.nested-dollar-label). -/
theorem checkAll_plain (syn : JsSyntax) (st : JsStatic) (jc : JsCodes) (co : OptValue)
    (filtered : List String) (c : Component) (d : Js → List Span)
    (hm : determineMode syn st (CheckOptions.ofCompile co) c = .runes) :
    checkAll syn (withDollar st d) jc co filtered (plainLabels c) = checkAll syn st jc co filtered c := by
  unfold checkAll
  simp only
  rw [check_plain _ _ _ _ _ hm, plain_mkCtx]
  have h : (⟨plainCtx (mkCtx syn st (CheckOptions.ofCompile co) c) d, jc, co⟩ : XCtx) =
      plainX ⟨mkCtx syn st (CheckOptions.ofCompile co) c, jc, co⟩ d := rfl
  rw [h, plain_rules]
  simp only [plain_ignores]
  rfl

/-! ## The unified check -/

section Full
open SvelteStatic.Unified SvelteStatic.Es SvelteStatic.Rows

theorem plain_reassignedIn (x : Ctx) (d : Js → List Span) (p : Es.Place) (A : List Item) :
    reassignedIn (plainCtx x d) p A = reassignedIn x p A := by
  funext e
  unfold reassignedIn
  rw [plain_inst]
  simp (disch := (intros; exact rfl)) only [plain_flatMap, plain_reassigned]
  simp only [plainCtx, plain_moduleFrame, plain_instanceFrame]

theorem plain_componentDiags (x : Ctx) (d : Js → List Span) (gs : List PlacedGroup) :
    componentDiags (plainCtx x d) gs = componentDiags x gs := by
  have h : ∀ l, declTagDiags (plainCtx x d) l = declTagDiags x l := by
    intro l
    unfold declTagDiags
    simp only [plain_reassigned]
    rfl
  unfold componentDiags
  simp only [plain_reassignedIn, h]
  rfl

theorem any_map_plain (f : TopLevelItem → Bool)
    (h : ∀ l b code, f (.statement code) = f (.labeled l b code)) (l : List TopLevelItem) :
    (l.map plainItem).any f = l.any f := by
  rw [List.any_map]
  congr 1
  funext it
  cases it <;> try rfl
  simp only [Function.comp, plainItem]
  split
  · rfl
  · exact h _ _ _

theorem plain_creation (x : Ctx) (d : Js → List Span) (side : SideTable) (gs : List PlacedGroup) :
    componentCreationSpans (plainCtx x d) side gs = componentCreationSpans x side gs := by
  have h : ∀ b, isDefaultSvelteBinding (plainLabels x.c) b = isDefaultSvelteBinding x.c b := by
    intro b
    unfold isDefaultSvelteBinding
    rw [plain_module, plain_items, List.any_append, any_map_plain _ (fun _ _ _ => rfl),
      ← List.any_append]
  have h2 : (plainCtx x d).c = plainLabels x.c := rfl
  have h3 : ∀ isp, calleeIsComponent (plainCtx x d) isp = calleeIsComponent x isp := by
    intro isp
    unfold calleeIsComponent
    rw [h2]
    simp only [show isDefaultSvelteBinding (plainLabels x.c) = isDefaultSvelteBinding x.c from
      funext h]
    rfl
  unfold componentCreationSpans
  congr 1
  funext e
  unfold compCreationOf
  simp only [h3]

theorem plain_tagInvalid (x : Ctx) (d : Js → List Span) (u : UniOracle) :
    tagInvalidSpans u (plainCtx x d) = tagInvalidSpans u x := rfl

/-- **`check_plain` for the full check** (mode.runes.other-labels): the check that the executable runs
    gives the same diagnostics for a component in runes mode and for the component in which each
    top-level statement of the instance script with a label other than `$` is a statement without
    a label. -/
theorem full_plain (u : UInput) (c : Component) (hm : (u.ctx c).mode = .runes) :
    checkUnifiedFull u (plainLabels c) = checkUnifiedFull u c := by
  have hx : u.ctx (plainLabels c) = plainCtx (u.ctx c) (uSt u.groups u.syntax u.static).dollarLabels :=
    plain_mkCtx _ (uSt u.groups u.syntax u.static) _ _ (uSt u.groups u.syntax u.static).dollarLabels
  have h1 := checkAll_plain (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static) u.codes
    u.compileOptions u.filtered c (uSt u.groups u.syntax u.static).dollarLabels hm
  have h2 : constRefSpans (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static)
      (CheckOptions.ofCompile u.compileOptions) (plainLabels c) =
      constRefSpans (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static)
        (CheckOptions.ofCompile u.compileOptions) c := by
    unfold constRefSpans
    have hv := plain_visits (uSt u.groups u.syntax u.static) c
      (uSt u.groups u.syntax u.static).dollarLabels
    have hr := plain_refs (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static) c
      (uSt u.groups u.syntax u.static).dollarLabels
    change fragVisits (uSt u.groups u.syntax u.static) (plainLabels c) = _ at hv
    change refOccs _ (uSt u.groups u.syntax u.static) (plainLabels c) = _ at hr
    rw [hv, hr]
  have h3 : SvelteStatic.A11y.a11yCheck (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static)
      (CheckOptions.ofCompile u.compileOptions) u.text.toJsText u.renderer (plainLabels c) =
      SvelteStatic.A11y.a11yCheck (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static)
        (CheckOptions.ofCompile u.compileOptions) u.text.toJsText u.renderer c := by
    unfold SvelteStatic.A11y.a11yCheck
    have hd := plain_mode (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static)
      (CheckOptions.ofCompile u.compileOptions) c (uSt u.groups u.syntax u.static).dollarLabels
    change determineMode _ (uSt u.groups u.syntax u.static) _ (plainLabels c) = _ at hd
    rw [hd]
    rfl
  change checkAll _ (uSt u.groups u.syntax u.static) _ _ _ (plainLabels c) = _ at h1
  have hk : keepW (plainCtx (u.ctx c) (uSt u.groups u.syntax u.static).dollarLabels) u.filtered =
      keepW (u.ctx c) u.filtered := by
    funext e
    unfold keepW
    rw [plain_ignores]
  unfold checkUnifiedFull checkUnified
  rw [hx, plain_tagInvalid]
  dsimp only
  rw [h1, h2, h3]
  change _ ++ ((componentDiags (u.ctx (plainLabels c)) _).map _ ++
    (componentCreationSpans (u.ctx (plainLabels c)) _ _).map _).filter
      (keepW (u.ctx (plainLabels c)) _) ++ _ ++ _ ++ _ = _
  rw [hx, plain_componentDiags, plain_creation, hk]
  rfl

end Full

end SvelteStatic.Pkg01SourceText02
