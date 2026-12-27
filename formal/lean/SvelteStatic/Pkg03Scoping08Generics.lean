/-
  Annex D.3 (SvelteStatic), work package 03-scoping-08: the `generics` attribute (ts.generics).

  `drop c` is the component `c` without the `generics` attributes of its scripts. This file proves that every rule
  of `checkIgnores` gives the same diagnostics for `drop c` and for `c`: no scope, no mode and no rule reads
  the attribute. The proofs follow those of `Pkg01SourceText06Frame`, which changes only the value of the attribute.
-/
import SvelteStatic.Pkg01SourceText06Frame

namespace SvelteStatic.Pkg03Scoping08

open SvelteCore SvelteStatic.Unified SvelteStatic.Pkg02Markup05
open SvelteStatic.Pkg01SourceText06 hiding genScript retag tagCtx tagX

/-- A script without its `generics` attributes (ts.generics). -/
def genScript (s : Script) : Script := { s with attributes := s.attributes.filter (·.name != "generics") }

/-- `c` without the `generics` attributes of its scripts (ts.generics). -/
def drop (c : Component) : Component := { c with scripts := c.scripts.map genScript }

variable (c : Component)

theorem gen_flat {α : Type} (f : StaticAttribute → List α) (h : ∀ a : StaticAttribute, a.name = "generics" → f a = [])
    (s : Script) : (genScript s).attributes.flatMap f = s.attributes.flatMap f := by
  unfold genScript
  simp only
  induction s.attributes with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : a.name = "generics"
    · simp [ha, h a ha, ih]
    · simp [ha, ih]

theorem gen_filterMap {α : Type} (f : StaticAttribute → Option α) (h : ∀ a : StaticAttribute, a.name = "generics" → f a = none)
    (s : Script) : (genScript s).attributes.filterMap f = s.attributes.filterMap f := by
  unfold genScript
  simp only
  induction s.attributes with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : a.name = "generics"
    · simp [ha, h a ha, ih]
    · simp [ha, List.filterMap_cons, ih]

theorem gen_module (s : Script) : scriptIsModule (genScript s) = scriptIsModule s := by
  unfold scriptIsModule genScript
  simp only
  induction s.attributes with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : a.name = "generics"
    · simp [ha, ih]
    · simp [ha, ih]

theorem find_gen (p : Script → Bool) (hp : ∀ s, p (genScript s) = p s) (l : List Script) :
    (l.map genScript).find? p = (l.find? p).map genScript := by
  rw [List.find?_map]; exact congrArg (fun q => (l.find? q).map _) (funext hp)

theorem filter_gen (p : Script → Bool) (hp : ∀ s, p (genScript s) = p s) (l : List Script) :
    (l.map genScript).filter p = (l.filter p).map genScript := by
  rw [List.filter_map]; exact congrArg (fun q => (l.filter q).map _) (funext hp)

/-! ## The scopes and the mode -/

variable (syn : JsSyntax) (st : JsStatic) (o : CheckOptions)

theorem r_instance : instanceScript (drop c) = (instanceScript c).map (genScript) :=
  find_gen _ (fun s => by rw [gen_module]) c.scripts
theorem r_module : moduleScript (drop c) = (moduleScript c).map (genScript) :=
  find_gen _ (fun s => gen_module s) c.scripts
theorem r_inst : itemsOf (instanceScript (drop c)) = itemsOf (instanceScript c) := by
  rw [r_instance]; cases instanceScript c <;> rfl
theorem r_mod : itemsOf (moduleScript (drop c)) = itemsOf (moduleScript c) := by
  rw [r_module]; cases moduleScript c <;> rfl
theorem r_moduleFrame : moduleFrame (drop c) = moduleFrame c := by
  unfold moduleFrame; rw [r_inst, r_mod]
theorem r_declared : declaredInstanceBindings (drop c) = declaredInstanceBindings c := by
  unfold declaredInstanceBindings; rw [r_inst]
theorem r_implicit : implicitBindings st (drop c) = implicitBindings st c := by
  unfold implicitBindings; rw [r_inst, r_declared, r_moduleFrame]
theorem r_instanceFrame : instanceFrame st (drop c) = instanceFrame st c := by
  unfold instanceFrame; rw [r_declared, r_implicit]
theorem r_moduleEnv : moduleEnv (drop c) = moduleEnv c := by
  unfold moduleEnv; rw [r_moduleFrame]
theorem r_scopeEnv : instanceScopeEnv st (drop c) = instanceScopeEnv st c := by
  unfold instanceScopeEnv; rw [r_moduleFrame, r_instanceFrame]
theorem r_declaredEnv : declaredScopeEnv (drop c) = declaredScopeEnv c := by
  unfold declaredScopeEnv; rw [r_moduleFrame, r_declared]
theorem r_instanceEnv : instanceEnv st (drop c) = instanceEnv st c := by
  unfold instanceEnv; rw [r_moduleFrame, r_instanceFrame]; rfl
theorem r_rootEnv : rootEnv st (drop c) = rootEnv st c := by
  unfold rootEnv; rw [r_moduleFrame, r_instanceFrame]; rfl
theorem r_visits : fragVisits st (drop c) = fragVisits st c := by
  unfold fragVisits; simp only [r_rootEnv]; rfl
theorem r_frags : fragOccs st (drop c) = fragOccs st c := by
  unfold fragOccs; rw [r_inst, r_mod, r_moduleEnv, r_instanceEnv, r_visits]
theorem r_templateRefs : templateRefOccs syn st (drop c) = templateRefOccs syn st c := by
  unfold templateRefOccs; rw [r_frags, r_visits]
theorem r_exportable (s : SnippetBlock) : snippetExportable syn st (drop c) s = snippetExportable syn st c s := by
  unfold snippetExportable; rw [r_templateRefs]; rfl
theorem r_snippets : moduleSnippetFrame syn st (drop c) = moduleSnippetFrame syn st c := by
  unfold moduleSnippetFrame; simp only [r_exportable, r_moduleFrame]; rfl
theorem r_refs : refOccs syn st (drop c) = refOccs syn st c := by
  unfold refOccs; rw [r_frags, r_visits, r_snippets]
theorem r_classRefs : classRefOccs syn st (drop c) = classRefOccs syn st c := by
  unfold classRefOccs; rw [r_frags, r_snippets]
theorem r_rune (b : Binding) : bindingRune syn (drop c) b = bindingRune syn c b := by
  unfold bindingRune; rw [r_moduleEnv, r_declaredEnv]
theorem r_candidate (n : String) : isStoreCandidate syn st (drop c) n = isStoreCandidate syn st c n := by
  unfold isStoreCandidate; simp only [r_instanceFrame, r_moduleFrame, r_rune]
theorem r_free (r : RefOcc) : r.isFreeRune syn st (drop c) = r.isFreeRune syn st c := by
  unfold RefOcc.isFreeRune; rw [r_candidate]
theorem r_await : hasTopLevelAwait syn st (drop c) = hasTopLevelAwait syn st c := by
  unfold hasTopLevelAwait; rw [r_frags, r_instance]; cases instanceScript c <;> rfl
theorem r_effective : effectiveRunes syn o (drop c) = effectiveRunes syn o c := rfl
theorem r_mode : determineMode syn st o (drop c) = determineMode syn st o c := by
  unfold determineMode; simp only [r_await, r_refs, r_free, r_effective]
theorem r_store (n : String) : isStoreSubscription syn st o (drop c) n = isStoreSubscription syn st o c n := by
  unfold isStoreSubscription; simp only [r_scopeEnv, r_rune, r_effective]
theorem r_storeSub (r : RefOcc) : r.isStoreSub syn st o (drop c) = r.isStoreSub syn st o c := by
  unfold RefOcc.isStoreSub; rw [r_store]
theorem r_isRune (r : RefOcc) : r.isRune syn st o (drop c) = r.isRune syn st o c := by
  unfold RefOcc.isRune; rw [r_storeSub]; rfl

/-! ## The groups of rules -/

section Groups
variable (x : Ctx)

/-- The context of the rules for `drop c`. -/
def tagCtx (x : Ctx) : Ctx := { x with c := drop x.c }

theorem r_mkCtx : mkCtx syn st o (drop c) = tagCtx (mkCtx syn st o c) := by
  unfold mkCtx tagCtx; rw [r_mode, r_frags, r_refs, r_visits, r_classRefs]

theorem c_inst : (tagCtx x).instItems = x.instItems := r_inst x.c
theorem c_mod : (tagCtx x).modItems = x.modItems := r_mod x.c

theorem c_memberRoot (e : Js) : (tagCtx x).memberRoot e = x.memberRoot e := by
  induction e using (measure (fun e : Js => e.text.length)).wf.induction with
  | h e ih =>
    rw [Ctx.memberRoot, Ctx.memberRoot, show (tagCtx x).syn = x.syn from rfl]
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

theorem c_bindTarget (b : Directive) : (tagCtx x).bindTarget b = x.bindTarget b := by
  unfold Ctx.bindTarget; simp only [c_memberRoot]; rfl
theorem c_reassigned (b : Binding) : (tagCtx x).reassigned b = x.reassigned b := by
  unfold Ctx.reassigned; simp only [c_bindTarget]; rfl
theorem c_assignCode (b : Bool) (bd : Binding) : (tagCtx x).assignCode b bd = x.assignCode b bd := by
  unfold Ctx.assignCode Ctx.isLetPropsId; simp only [tagCtx, r_rune]; rfl

theorem t1 : (tagCtx x).checkDuplicates = x.checkDuplicates := by
  unfold Ctx.checkDuplicates
  rw [c_inst, c_mod]
  simp only [tagCtx, r_instanceFrame]; rfl
theorem t2 : (tagCtx x).checkDollarNames = x.checkDollarNames := by
  have hr : ∀ js, (tagCtx x).isReactiveStatement js = x.isReactiveStatement js := by
    intro js; unfold Ctx.isReactiveStatement; rw [c_inst]
  have hb : ∀ f, (tagCtx x).baseDepth f = x.baseDepth f := by
    intro f; unfold Ctx.baseDepth; simp only [hr]
  unfold Ctx.checkDollarNames; simp only [hb]; rfl
theorem t3 : (tagCtx x).checkGlobalRefs = x.checkGlobalRefs := rfl
theorem t4 : (tagCtx x).checkArguments = x.checkArguments := rfl
theorem c_storeDiags (n : String) : (tagCtx x).storeDiags n = x.storeDiags n := by
  unfold Ctx.storeDiags; simp only [tagCtx, r_storeSub, r_scopeEnv, r_effective]; rfl
theorem c_storeNames : (tagCtx x).storeNames = x.storeNames := by
  unfold Ctx.storeNames; simp only [tagCtx, r_storeSub]
theorem t5 : (tagCtx x).checkStores = x.checkStores := by
  unfold Ctx.checkStores; rw [c_storeNames]; exact congrArg (List.flatMap · _) (funext (c_storeDiags x))
theorem t6 : (tagCtx x).checkDollarSnippets = x.checkDollarSnippets := by
  unfold Ctx.checkDollarSnippets; simp only [c_storeDiags, c_storeNames]; simp only [tagCtx, r_storeSub]; rfl
theorem t7 : (tagCtx x).checkImportsExports = x.checkImportsExports := by
  unfold Ctx.checkImportsExports
  simp only [c_inst, c_mod, c_reassigned]
  simp only [tagCtx, r_moduleFrame, r_snippets, r_rune]; rfl
theorem c_unmarked : isUnmarked syn st o (drop c) = isUnmarked syn st o c := by
  unfold isUnmarked; simp only [r_declared, r_moduleFrame, r_inst, r_refs, r_effective]
theorem t8 : (tagCtx x).checkMode = x.checkMode := by
  unfold Ctx.checkMode; rw [c_inst]; simp only [tagCtx, c_unmarked]; rfl
theorem t9 : (tagCtx x).checkBinds = x.checkBinds := by
  unfold Ctx.checkBinds; simp only [c_bindTarget, c_assignCode]; simp only [tagCtx, r_store]; rfl
theorem t10 : (tagCtx x).checkAwait = x.checkAwait := by
  unfold Ctx.checkAwait; rw [c_inst]; rfl
theorem c_runeWalk (r : RefOcc) (site : RefSite) (sp : Span) : ∀ (steps : List RefStep) (n : String),
    Ctx.runeDiags.walk (tagCtx x) r site sp n steps = Ctx.runeDiags.walk x r site sp n steps
  | [], n => by simp only [Ctx.runeDiags.walk]
  | .computed :: _, n => by simp only [Ctx.runeDiags.walk]
  | .member p :: rest, n => by simp only [Ctx.runeDiags.walk, c_runeWalk r site sp rest]
  | .callee .. :: _, n => by simp only [Ctx.runeDiags.walk]; rfl
theorem t11 : (tagCtx x).checkRunes = x.checkRunes := by
  have hr : (tagCtx x).runeRefs = x.runeRefs := by
    unfold Ctx.runeRefs; simp only [tagCtx, r_isRune]; rfl
  have hd : ∀ r, (tagCtx x).runeDiags r = x.runeDiags r := by
    intro r; unfold Ctx.runeDiags; exact c_runeWalk x r _ _ _ _
  unfold Ctx.checkRunes; rw [show (tagCtx x).runeDiags = x.runeDiags from funext hd]; simp only [hr]; rfl
theorem t12 : (tagCtx x).checkProps = x.checkProps := by
  unfold Ctx.checkProps; rw [c_inst]; simp only [tagCtx, r_scopeEnv]; rfl
theorem t13 : (tagCtx x).checkAssignments = x.checkAssignments := by
  unfold Ctx.checkAssignments; simp only [c_assignCode]; rfl
theorem t14 : (tagCtx x).checkTemplate = x.checkTemplate := rfl
theorem t15 : (tagCtx x).checkScriptWarnings = x.checkScriptWarnings := by
  unfold Ctx.checkScriptWarnings
  simp only [tagCtx, r_module]
  refine congr (congrArg _ (congr (congrArg _ ?_) ?_)) rfl
  · unfold drop; simp only [List.flatMap_map]
    exact congrArg (List.flatMap · _) (funext fun s => gen_filterMap _ (fun a h => by simp [h]) s)
  · rw [show Ctx.runes { x with c := drop x.c } = x.runes from rfl]
    split
    · cases moduleScript x.c with
      | none => rfl
      | some s =>
        simp only [Option.map_some, Option.toList_some, List.flatMap_cons, List.flatMap_nil]
        rw [gen_filterMap _ (fun a h => by simp [h]) s]
    · rfl
theorem t16 : (tagCtx x).checkNonReactive = x.checkNonReactive := by
  unfold Ctx.checkNonReactive
  simp only [c_inst, c_mod, c_reassigned]
  simp only [tagCtx, r_instanceFrame, r_rune]; rfl
theorem t17 : (tagCtx x).checkLegacy = x.checkLegacy := by
  have hs : (tagCtx x).reactiveStatements = x.reactiveStatements := by
    unfold Ctx.reactiveStatements; rw [c_inst]
  have he : (tagCtx x).reactiveEdges = x.reactiveEdges := by
    unfold Ctx.reactiveEdges; rw [hs]; rfl
  unfold Ctx.checkLegacy
  simp only [c_inst, c_mod, c_reassigned, hs, he]
  simp only [tagCtx, r_declared]; rfl
theorem t19 : (tagCtx x).checkOptionsElement = x.checkOptionsElement := rfl

/-! ### Duplicate attributes -/

theorem t18 (h : ∀ s ∈ x.c.scripts, dups (genScript s).attributes = dups s.attributes) :
    (tagCtx x).checkAttributeDuplicates = x.checkAttributeDuplicates := by
  unfold Ctx.checkAttributeDuplicates
  simp only [tagCtx, List.flatMap_append, drop, List.flatMap_map]
  refine congr rfl (congrArg (List.map _) (congr (congrArg _ ?_) rfl))
  unfold List.flatMap
  exact congrArg List.flatten (List.map_congr_left h)

theorem c_base (h : ∀ s ∈ x.c.scripts, dups (genScript s).attributes = dups s.attributes) : (tagCtx x).base = x.base := by
  unfold Ctx.base
  rw [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18 _ h, t19]

theorem c_ignores (sp : Span) : (tagCtx x).scriptIgnoreCodes sp = x.scriptIgnoreCodes sp := by
  unfold Ctx.scriptIgnoreCodes
  have hf : (tagCtx x).c.scripts.filter (fun s => s.content.span.contains sp) =
      (x.c.scripts.filter (fun s => s.content.span.contains sp)).map (genScript) :=
    filter_gen _ (fun _ => rfl) _
  rw [hf]; simp only [List.flatMap_map]; rfl

theorem c_withRef (r : RefOcc) : (tagCtx x).withRef r = tagCtx (x.withRef r) := by
  have hm : (tagCtx x).modeWith r = x.modeWith r := by
    unfold Ctx.modeWith; simp only [tagCtx, r_effective, r_free]
  unfold Ctx.withRef; rw [hm]; rfl

theorem c_classNames (h : ∀ s ∈ x.c.scripts, dups (genScript s).attributes = dups s.attributes) :
    (tagCtx x).checkClassNames = x.checkClassNames := by
  unfold Ctx.checkClassNames
  refine congrArg (List.flatMap · _) (funext fun r => ?_)
  rw [c_withRef, c_base (x.withRef r) h]

theorem c_suppressed : (tagCtx x).suppressed = x.suppressed := by
  funext d; unfold Ctx.suppressed; rw [c_ignores]

theorem c_check (h : ∀ s ∈ c.scripts, dups (genScript s).attributes = dups s.attributes) :
    check syn st o (drop c) = check syn st o c := by
  unfold check
  simp only
  rw [r_mkCtx]
  generalize hx : mkCtx syn st o c = x
  have hc : x.c = c := by subst hx; rfl
  rw [← hc] at h
  rw [c_base x h]
  rw [c_classNames x h]
  exact congrArg (List.filter · _) (funext fun d => by rw [c_suppressed])

end Groups

section Extended
variable (y : XCtx)

/-- `tagCtx` in the context of the extended model. -/
def tagX (y : XCtx) : XCtx := { y with x := tagCtx y.x }

theorem x3 : (tagX y).checkCustomElementProps = y.checkCustomElementProps := by
  unfold XCtx.checkCustomElementProps
  rw [show (tagX y).x.instItems = y.x.instItems from c_inst y.x]
  simp only [tagX, tagCtx, r_scopeEnv]; rfl
theorem x4 : (tagX y).checkStructure = y.checkStructure := by
  rw [checkStructure_eq, checkStructure_eq]
  show structureErrors (drop y.x.c) = _
  unfold structureErrors drop
  dsimp only
  rw [filter_gen _ (fun s => by rw [gen_module]), filter_gen _ (gen_module), List.flatMap_map]
  simp only [← List.map_drop, ← List.map_append, List.map_map]
  refine congr (congrArg _ (congr rfl ?_)) rfl
  exact congrArg (List.flatMap · _) (funext fun s => gen_flat _ (fun a h => by simp [h]) s)
theorem x_parens (e : Js) : (tagX y).stripParens e = y.stripParens e := by
  induction e using (measure (fun e : Js => e.text.length)).wf.induction with
  | h e ih =>
    rw [XCtx.stripParens, XCtx.stripParens, show (tagX y).x.syn = y.x.syn from rfl]
    split
    · split
      · exact ih _ (by assumption)
      · rfl
    · rfl
theorem x8 : (tagX y).checkBindings = y.checkBindings := by
  unfold XCtx.checkBindings
  simp only [show ∀ b, (tagX y).x.bindTarget b = y.x.bindTarget b from c_bindTarget y.x]; rfl
theorem x9 : (tagX y).checkTags = y.checkTags := by
  unfold XCtx.checkTags XCtx.renderDiags XCtx.debugDiags; simp only [x_parens]; rfl
theorem x11 : (tagX y).checkRuneUsage = y.checkRuneUsage := by
  unfold XCtx.checkRuneUsage; simp only [tagX, tagCtx, r_store]; rfl
theorem x13 : (tagX y).checkBidi = y.checkBidi := by
  unfold XCtx.checkBidi
  simp only [show ∀ sp, (tagX y).x.scriptIgnoreCodes sp = y.x.scriptIgnoreCodes sp from c_ignores y.x]; rfl
theorem x14 : (tagX y).checkIgnoreWords = y.checkIgnoreWords := by
  unfold XCtx.checkIgnoreWords
  simp only [show (tagX y).x.c.scripts = y.x.c.scripts.map (genScript) from rfl,
    List.flatMap_map]
  rfl
theorem x_rules : (tagX y).rules = y.rules := by
  unfold XCtx.rules
  rw [show (tagX y).checkCompileOptions = y.checkCompileOptions from rfl,
    show (tagX y).checkOptionsAttributes = y.checkOptionsAttributes from rfl, x3, x4,
    show (tagX y).checkPlacement = y.checkPlacement from rfl,
    show (tagX y).checkAutoClosed = y.checkAutoClosed from rfl,
    show (tagX y).checkElements = y.checkElements from rfl, x8, x9,
    show (tagX y).checkCustomRenderer = y.checkCustomRenderer from rfl, x11,
    show (tagX y).checkTypeScript = y.checkTypeScript from rfl, x13, x14]
  rfl

end Extended

theorem c_checkAll (jc : JsCodes) (co : OptValue) (filtered : List String)
    (h : ∀ s ∈ c.scripts, dups (genScript s).attributes = dups s.attributes) :
    checkAll syn st jc co filtered (drop c) = checkAll syn st jc co filtered c := by
  unfold checkAll
  simp only
  rw [c_check c _ _ _ h, r_mkCtx]
  rw [show (⟨tagCtx (mkCtx syn st (CheckOptions.ofCompile co) c), jc, co⟩ : XCtx) =
    tagX ⟨mkCtx syn st (CheckOptions.ofCompile co) c, jc, co⟩ from rfl, x_rules]
  simp only [c_ignores]
  rfl

/-! ## The unified check -/

section Full
open SvelteStatic.Es SvelteStatic.Rows

theorem c_componentDiags (x : Ctx) (gs : List PlacedGroup) :
    componentDiags (tagCtx x) gs = componentDiags x gs := by
  have h : ∀ p A, reassignedIn (tagCtx x) p A = reassignedIn x p A := by
    intro p A; funext e
    unfold reassignedIn
    rw [c_inst]
    simp only [c_reassigned]
    simp only [tagCtx, r_moduleFrame, r_instanceFrame]
  have h' : ∀ l, declTagDiags (tagCtx x) l = declTagDiags x l := by
    intro l; unfold declTagDiags; simp only [c_reassigned]; rfl
  unfold componentDiags; simp only [h, h']; rfl

theorem c_creation (x : Ctx) (side : SideTable) (gs : List PlacedGroup) :
    componentCreationSpans (tagCtx x) side gs = componentCreationSpans x side gs := by
  have h : ∀ b, isDefaultSvelteBinding (drop x.c) b = isDefaultSvelteBinding x.c b := by
    intro b; unfold isDefaultSvelteBinding; rw [r_inst, r_mod]
  have h3 : ∀ isp, calleeIsComponent (tagCtx x) isp = calleeIsComponent x isp := by
    intro isp; unfold calleeIsComponent
    simp only [tagCtx, show isDefaultSvelteBinding (drop x.c) = isDefaultSvelteBinding x.c from funext h]
  unfold componentCreationSpans compCreationOf; simp only [h3]

theorem c_full (u : UInput) (h : ∀ s ∈ c.scripts, dups (genScript s).attributes = dups s.attributes) :
    checkUnifiedFull u (drop c) = checkUnifiedFull u c := by
  have hx : u.ctx (drop c) = tagCtx (u.ctx c) := r_mkCtx c _ _ _
  have h2 : ∀ syn st o, constRefSpans syn st o (drop c) = constRefSpans syn st o c := by
    intro syn st o; unfold constRefSpans; rw [r_visits, r_refs]
  have h3 : ∀ syn st o t r, SvelteStatic.A11y.a11yCheck syn st o t r (drop c) =
      SvelteStatic.A11y.a11yCheck syn st o t r c := by
    intro syn st o t r; unfold SvelteStatic.A11y.a11yCheck; rw [r_mode]; rfl
  have hk : keepW (tagCtx (u.ctx c)) u.filtered = keepW (u.ctx c) u.filtered := by
    funext e; unfold keepW; rw [c_ignores]
  unfold checkUnifiedFull checkUnified
  dsimp only
  rw [c_checkAll c _ _ _ _ _ h, h2, h3, hx,
    show mkCtx (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static) (CheckOptions.ofCompile u.compileOptions)
      (drop c) = tagCtx (u.ctx c) from hx, c_componentDiags, c_creation, hk]
  rfl

theorem c_late (u : UInput) (h : ∀ s ∈ c.scripts, dups (genScript s).attributes = dups s.attributes) :
    unifiedLate u (drop c) = unifiedLate u c := by
  have h1 : ∀ hs syn st o, lateDiags hs syn st o (drop c) = lateDiags hs syn st o c := by
    intro hs syn st o
    have hx : slotCtx syn st o (drop c) = tagCtx (slotCtx syn st o c) := by
      unfold slotCtx
      rw [r_mkCtx]
      unfold Pkg03Scoping04.slotRefs Pkg91AnnexBLegacy01.templateRefs
      rw [r_refs, r_visits]; rfl
    unfold lateDiags
    simp only [hx, r_visits]
    have hc : (slotCtx syn st o c).c = c := rfl
    generalize slotCtx syn st o c = x at hc ⊢
    subst hc
    have hb : Pkg03Scoping04.checkCtx (tagCtx x) = Pkg03Scoping04.checkCtx x := by
      unfold Pkg03Scoping04.checkCtx; rw [c_base x h, c_classNames x h, c_suppressed]
    have hp : Pkg91AnnexBLegacy03.unusedProps (tagCtx x) = Pkg91AnnexBLegacy03.unusedProps x := by
      unfold Pkg91AnnexBLegacy03.unusedProps
      have h1 : Pkg91AnnexBLegacy03.declaredProps (tagCtx x) = Pkg91AnnexBLegacy03.declaredProps x := by
        unfold Pkg91AnnexBLegacy03.declaredProps; simp only [c_inst]; simp only [tagCtx, r_declared]
      have h2 : ∀ b, Pkg91AnnexBLegacy03.usesProp (tagCtx x) b = Pkg91AnnexBLegacy03.usesProp x b := by
        intro b; unfold Pkg91AnnexBLegacy03.usesProp Pkg91AnnexBLegacy03.exportSpans
        simp only [c_inst]; simp only [tagCtx, r_storeSub]
      simp only [h1, h2]; rfl
    have hm : Pkg91AnnexBLegacy03.moduleDependencies (tagCtx x) hs = Pkg91AnnexBLegacy03.moduleDependencies x hs := by
      unfold Pkg91AnnexBLegacy03.moduleDependencies
      have hs' : (tagCtx x).reactiveStatements = x.reactiveStatements := by
        unfold Ctx.reactiveStatements; rw [c_inst]
      have h3 : ∀ b, Pkg91AnnexBLegacy03.reassignedByExpr (tagCtx x) hs b = Pkg91AnnexBLegacy03.reassignedByExpr x hs b := by
        intro b; unfold Pkg91AnnexBLegacy03.reassignedByExpr; simp only [c_bindTarget]; rfl
      simp only [hs', h3]; rfl
    simp only [hb, hp, hm, c_suppressed]
    rfl
  have h2 : ∀ syn st o, scopeDiags syn st o (drop c) = scopeDiags syn st o c := by
    intro syn st o; unfold scopeDiags; rw [r_mkCtx]
    generalize mkCtx syn st o c = x
    have h1 : Pkg91AnnexBLegacy01.bindDiags (tagCtx x) = Pkg91AnnexBLegacy01.bindDiags x := by
      unfold Pkg91AnnexBLegacy01.bindDiags
      refine congrArg (List.flatMap · _) (funext fun w => congrArg (List.flatMap · _) (funext fun n => ?_))
      exact t9 (Pkg91AnnexBLegacy01.nodeCtx x w n)
    have h2 : Pkg91AnnexBLegacy01.assignDiags (tagCtx x) = Pkg91AnnexBLegacy01.assignDiags x := by
      unfold Pkg91AnnexBLegacy01.assignDiags Pkg91AnnexBLegacy01.templateRefs
      have key : ∀ R, ({ tagCtx x with refs := R } : Ctx).checkAssignments =
          ({ x with refs := R } : Ctx).checkAssignments := fun R => t13 { x with refs := R }
      rw [key, show (tagCtx x).c = drop x.c from rfl, show (tagCtx x).st = x.st from rfl, r_visits]
      rfl
    rw [h1, h2]
  unfold unifiedLate; rw [c_full c u h, h1, h2]

theorem c_scriptB (x : Ctx) (code : String) (sp : Span) :
    scriptB (tagCtx x) code sp = scriptB x code sp := by
  unfold scriptB
  rw [show (tagCtx x).c.scripts = x.c.scripts.map (genScript) from rfl, List.any_map]
  exact congrArg (List.any _ ·) (funext fun _ => rfl)
theorem c_nodeB (x : Ctx) (code : String) (sp : Span) : nodeB (tagCtx x) code sp = nodeB x code sp := rfl
theorem c_textB (x : Ctx) (code : String) (sp : Span) : textB (tagCtx x) code sp = textB x code sp := rfl

/-- The whole check gives the same diagnostics, in the same order, without the `generics` attributes (ts.generics). -/
theorem checkIgnores_drop0 (u : UInput) (js : JsFacts)
    (h : ∀ s ∈ c.scripts, dups (genScript s).attributes = dups s.attributes) :
    checkIgnores u js (drop c) = checkIgnores u js c := by
  have hx : u.ctx (drop c) = tagCtx (u.ctx c) := r_mkCtx c _ _ _
  have hr : rulesRaw u (drop c) = rulesRaw u c := by
    unfold rulesRaw
    rw [show mute (drop c) = drop (mute c) from rfl, c_late (mute c) _ h]
  have hb : bidiDiags (stOf u) js (drop c) = bidiDiags (stOf u) js c := by
    unfold bidiDiags textValues; rw [r_visits]
  have hw : wordWarnings u js (drop c) = wordWarnings u js c := by
    have : wordCtx u (drop c) = tagX (wordCtx u c) := by unfold wordCtx; rw [hx]; rfl
    unfold wordWarnings; rw [this, x14]; rfl
  have hk : keptB u js (drop c) = keptB u js c := by
    funext d; unfold keptB suppressedB; rw [hx, c_scriptB, c_nodeB, c_textB]; rfl
  unfold checkIgnores rawCheck
  rw [hr, hb, hw, hk]

end Full

/-! ## ts.generics -/

theorem later_filter (R : Nat × String × Span → Nat × String × Span → Bool) (hR : ∀ a b, R a b = true ↔ a.1 = b.1 ∧ a.2.1 = b.2.1) :
    ∀ (l : List StaticAttribute) (seen seen' : List (Nat × String × Span)),
      (∀ b : Nat × String × Span, b.2.1 ≠ "generics" → seen'.any (R · b) = seen.any (R · b)) →
      ((∃ a ∈ seen, a.2.1 = "generics") → ∀ a ∈ l, a.name ≠ "generics") →
      (l.filter (·.name == "generics")).length ≤ 1 →
      Ctx.laterDups R seen' ((l.filter (·.name != "generics")).map fun a => (0, a.name, a.span)) =
        Ctx.laterDups R seen (l.map fun a => (0, a.name, a.span))
  | [], _, _, _, _, _ => rfl
  | a :: l, seen, seen', h1, h2, h3 => by
    by_cases ha : a.name = "generics"
    · have hn : ∀ b ∈ l, b.name ≠ "generics" := by
        intro b hb hb'
        have : b ∈ l.filter (·.name == "generics") := by simp [hb, hb']
        have := List.length_pos_of_mem this
        simp [ha] at h3
        exact h3 b hb hb'
      have h0 : seen.any (R · (0, a.name, a.span)) = false := by
        rw [List.any_eq_false]
        intro b hb hb'
        exact h2 ⟨b, hb, by rw [((hR _ _).mp hb').2]; exact ha⟩ a (by simp) ha
      rw [List.filter_cons_of_neg (by simp [ha]), List.map_cons, Ctx.laterDups, h0]
      refine later_filter R hR l _ _ (fun b hb => ?_) (fun _ => hn) ?_
      · rw [h1 b hb, List.any_append, List.any_cons, List.any_nil]
        have : R (0, a.name, a.span) b = false := by
          rw [Bool.eq_false_iff]; intro h; exact hb (((hR _ _).mp h).2 ▸ ha)
        simp [this]
      · rw [List.filter_eq_nil_iff.mpr (by simpa using hn)]; simp
    · rw [List.filter_cons_of_pos (by simp [ha]), List.map_cons, List.map_cons, Ctx.laterDups, Ctx.laterDups,
        h1 _ ha]
      refine congrArg _ (later_filter R hR l _ _ (fun b hb => ?_) (fun ⟨b, hb, hb'⟩ => ?_) ?_)
      · rw [List.any_append, List.any_append, h1 b hb]
      · rcases List.mem_append.mp hb with hb | hb
        · exact fun c hc => h2 ⟨b, hb, hb'⟩ c (by simp [hc])
        · rw [List.mem_singleton.mp hb] at hb'; exact absurd hb' ha
      · simpa [ha] using h3

/-- **ts.generics**: a component whose scripts have a `generics` attribute, at most one each and with any value or none, has
    exactly the diagnostics of the component without these attributes, whatever the compile options and [TS] are: no
    error, since any value is accepted, and no warning, not even `script_unknown_attribute`. -/
theorem generics_ignored (u : UInput) (js : JsFacts) (h : ∀ s ∈ c.scripts, (s.attributes.filter (·.name == "generics")).length ≤ 1) :
    checkIgnores u js (drop c) = checkIgnores u js c := by
  refine checkIgnores_drop0 c u js fun s hs => ?_
  unfold dups Ctx.laterDuplicates
  refine congrArg (List.map _) (later_filter _ (fun a b => by simp) s.attributes [] [] (fun _ _ => rfl) (by simp) (h s hs))

end SvelteStatic.Pkg03Scoping08
