/-
  Annex D.3 (SvelteStatic), package 01-source-text-06: what the compiler does not read in the start tags
  of the top-level `script` and `style` elements (source.script.generics, source.style.attributes).

  `retag v g c` is the component `c` with other values of the `generics` attributes of its scripts and
  other attributes of its `style` elements. This file proves that every rule of `checkIgnores` gives the
  same diagnostics for `retag v g c` and for `c`: no scope, no mode and no rule reads these parts.
-/
import SvelteStatic.Pkg01SourceText06Warn

namespace SvelteStatic.Pkg01SourceText06

open SvelteCore SvelteStatic.Unified SvelteStatic.Pkg02Markup05

/-- A static attribute with the value `v` in place of its value, if it is a `generics` attribute
    (source.script.generics). -/
def genAttr (v : StaticAttribute → Option String) (a : StaticAttribute) : StaticAttribute :=
  if a.name = "generics" then { a with value := v a } else a

/-- `genAttr` for the attributes of a script. -/
def genScript (v : StaticAttribute → Option String) (s : Script) : Script :=
  { s with attributes := s.attributes.map (genAttr v) }

/-- `c` with the values `v` of the `generics` attributes of its scripts, and the attributes `g` of its
    `style` elements. -/
def retag (v : StaticAttribute → Option String) (g : Style → List StaticAttribute) (c : Component) : Component :=
  { c with scripts := c.scripts.map (genScript v), styles := c.styles.map (fun s => { s with attributes := g s }) }

/-- The attributes have distinct names (no error source.static-attribute.duplicate). -/
def Distinct (as : List StaticAttribute) : Prop := (as.map (·.name)).Nodup

instance (as : List StaticAttribute) : Decidable (Distinct as) := by unfold Distinct; exact inferInstance

variable (v : StaticAttribute → Option String) (g : Style → List StaticAttribute) (c : Component)

theorem genAttr_name (a : StaticAttribute) : (genAttr v a).name = a.name ∧ (genAttr v a).span = a.span := by
  unfold genAttr; split <;> exact ⟨rfl, rfl⟩

theorem genAttr_value (a : StaticAttribute) (h : a.name ≠ "generics") : genAttr v a = a := by
  unfold genAttr; rw [ite_eq_right h]

/-- A function of the attributes that reads the value only for another name. -/
theorem genAttr_fun {α : Type} (f : StaticAttribute → α)
    (h : ∀ a w, a.name = "generics" → f { a with value := w } = f a) (a : StaticAttribute) :
    f (genAttr v a) = f a := by
  unfold genAttr
  split
  · exact h a _ (by assumption)
  · rfl

theorem gen_module (s : Script) : scriptIsModule (genScript v s) = scriptIsModule s := by
  unfold scriptIsModule genScript
  simp only [List.any_map]
  refine congrArg (List.any _ ·) (funext fun a => ?_)
  exact genAttr_fun v (fun a : StaticAttribute => a.name == "module" || (a.name == "context" && a.value == some "module"))
    (fun a w h => by simp [h]) a

theorem gen_flat {α : Type} (f : StaticAttribute → List α)
    (h : ∀ a w, a.name = "generics" → f { a with value := w } = f a) (s : Script) :
    (genScript v s).attributes.flatMap f = s.attributes.flatMap f := by
  unfold genScript; rw [List.flatMap_map]
  exact congrArg (List.flatMap · _) (funext fun a => genAttr_fun v f h a)

theorem gen_filterMap {α : Type} (f : StaticAttribute → Option α)
    (h : ∀ a w, a.name = "generics" → f { a with value := w } = f a) (s : Script) :
    (genScript v s).attributes.filterMap f = s.attributes.filterMap f := by
  unfold genScript; rw [List.filterMap_map]
  exact congrArg (List.filterMap · _) (funext fun a => genAttr_fun v f h a)

theorem find_gen (p : Script → Bool) (hp : ∀ s, p (genScript v s) = p s) (l : List Script) :
    (l.map (genScript v)).find? p = (l.find? p).map (genScript v) := by
  rw [List.find?_map]; exact congrArg (fun q => (l.find? q).map _) (funext hp)

theorem filter_gen (p : Script → Bool) (hp : ∀ s, p (genScript v s) = p s) (l : List Script) :
    (l.map (genScript v)).filter p = (l.filter p).map (genScript v) := by
  rw [List.filter_map]; exact congrArg (fun q => (l.filter q).map _) (funext hp)

/-! ## The scopes and the mode -/

variable (syn : JsSyntax) (st : JsStatic) (o : CheckOptions)

theorem r_instance : instanceScript (retag v g c) = (instanceScript c).map (genScript v) :=
  find_gen v _ (fun s => by rw [gen_module]) c.scripts
theorem r_module : moduleScript (retag v g c) = (moduleScript c).map (genScript v) :=
  find_gen v _ (fun s => gen_module v s) c.scripts
theorem r_inst : itemsOf (instanceScript (retag v g c)) = itemsOf (instanceScript c) := by
  rw [r_instance]; cases instanceScript c <;> rfl
theorem r_mod : itemsOf (moduleScript (retag v g c)) = itemsOf (moduleScript c) := by
  rw [r_module]; cases moduleScript c <;> rfl
theorem r_moduleFrame : moduleFrame (retag v g c) = moduleFrame c := by
  unfold moduleFrame; rw [r_inst, r_mod]
theorem r_declared : declaredInstanceBindings (retag v g c) = declaredInstanceBindings c := by
  unfold declaredInstanceBindings; rw [r_inst]
theorem r_implicit : implicitBindings st (retag v g c) = implicitBindings st c := by
  unfold implicitBindings; rw [r_inst, r_declared, r_moduleFrame]
theorem r_instanceFrame : instanceFrame st (retag v g c) = instanceFrame st c := by
  unfold instanceFrame; rw [r_declared, r_implicit]
theorem r_moduleEnv : moduleEnv (retag v g c) = moduleEnv c := by
  unfold moduleEnv; rw [r_moduleFrame]
theorem r_scopeEnv : instanceScopeEnv st (retag v g c) = instanceScopeEnv st c := by
  unfold instanceScopeEnv; rw [r_moduleFrame, r_instanceFrame]
theorem r_declaredEnv : declaredScopeEnv (retag v g c) = declaredScopeEnv c := by
  unfold declaredScopeEnv; rw [r_moduleFrame, r_declared]
theorem r_instanceEnv : instanceEnv st (retag v g c) = instanceEnv st c := by
  unfold instanceEnv; rw [r_moduleFrame, r_instanceFrame]; rfl
theorem r_rootEnv : rootEnv st (retag v g c) = rootEnv st c := by
  unfold rootEnv; rw [r_moduleFrame, r_instanceFrame]; rfl
theorem r_visits : fragVisits st (retag v g c) = fragVisits st c := by
  unfold fragVisits; simp only [r_rootEnv]; rfl
theorem r_frags : fragOccs st (retag v g c) = fragOccs st c := by
  unfold fragOccs; rw [r_inst, r_mod, r_moduleEnv, r_instanceEnv, r_visits]
theorem r_templateRefs : templateRefOccs syn st (retag v g c) = templateRefOccs syn st c := by
  unfold templateRefOccs; rw [r_frags, r_visits]
theorem r_exportable (s : SnippetBlock) : snippetExportable syn st (retag v g c) s = snippetExportable syn st c s := by
  unfold snippetExportable; rw [r_templateRefs]; rfl
theorem r_snippets : moduleSnippetFrame syn st (retag v g c) = moduleSnippetFrame syn st c := by
  unfold moduleSnippetFrame; simp only [r_exportable, r_moduleFrame]; rfl
theorem r_refs : refOccs syn st (retag v g c) = refOccs syn st c := by
  unfold refOccs; rw [r_frags, r_visits, r_snippets]
theorem r_classRefs : classRefOccs syn st (retag v g c) = classRefOccs syn st c := by
  unfold classRefOccs; rw [r_frags, r_snippets]
theorem r_rune (b : Binding) : bindingRune syn (retag v g c) b = bindingRune syn c b := by
  unfold bindingRune; rw [r_moduleEnv, r_declaredEnv]
theorem r_candidate (n : String) : isStoreCandidate syn st (retag v g c) n = isStoreCandidate syn st c n := by
  unfold isStoreCandidate; simp only [r_instanceFrame, r_moduleFrame, r_rune]
theorem r_free (r : RefOcc) : r.isFreeRune syn st (retag v g c) = r.isFreeRune syn st c := by
  unfold RefOcc.isFreeRune; rw [r_candidate]
theorem r_await : hasTopLevelAwait syn st (retag v g c) = hasTopLevelAwait syn st c := by
  unfold hasTopLevelAwait; rw [r_frags, r_instance]; cases instanceScript c <;> rfl
theorem r_effective : effectiveRunes syn o (retag v g c) = effectiveRunes syn o c := rfl
theorem r_mode : determineMode syn st o (retag v g c) = determineMode syn st o c := by
  unfold determineMode; simp only [r_await, r_refs, r_free, r_effective]
theorem r_store (n : String) : isStoreSubscription syn st o (retag v g c) n = isStoreSubscription syn st o c n := by
  unfold isStoreSubscription; simp only [r_scopeEnv, r_rune, r_effective]
theorem r_storeSub (r : RefOcc) : r.isStoreSub syn st o (retag v g c) = r.isStoreSub syn st o c := by
  unfold RefOcc.isStoreSub; rw [r_store]
theorem r_isRune (r : RefOcc) : r.isRune syn st o (retag v g c) = r.isRune syn st o c := by
  unfold RefOcc.isRune; rw [r_storeSub]; rfl

/-! ## The groups of rules -/

section Groups
variable (x : Ctx)

/-- The context of the rules for `retag v g c`. -/
def tagCtx (x : Ctx) : Ctx := { x with c := retag v g x.c }

theorem r_mkCtx : mkCtx syn st o (retag v g c) = tagCtx v g (mkCtx syn st o c) := by
  unfold mkCtx tagCtx; rw [r_mode, r_frags, r_refs, r_visits, r_classRefs]

theorem c_inst : (tagCtx v g x).instItems = x.instItems := r_inst v g x.c
theorem c_mod : (tagCtx v g x).modItems = x.modItems := r_mod v g x.c

theorem c_memberRoot (e : Js) : (tagCtx v g x).memberRoot e = x.memberRoot e := by
  induction e using (measure (fun e : Js => e.text.length)).wf.induction with
  | h e ih =>
    rw [Ctx.memberRoot, Ctx.memberRoot, show (tagCtx v g x).syn = x.syn from rfl]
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

theorem c_bindTarget (b : Directive) : (tagCtx v g x).bindTarget b = x.bindTarget b := by
  unfold Ctx.bindTarget; simp only [c_memberRoot]; rfl
theorem c_reassigned (b : Binding) : (tagCtx v g x).reassigned b = x.reassigned b := by
  unfold Ctx.reassigned; simp only [c_bindTarget]; rfl
theorem c_assignCode (b : Bool) (bd : Binding) : (tagCtx v g x).assignCode b bd = x.assignCode b bd := by
  unfold Ctx.assignCode Ctx.isLetPropsId; simp only [tagCtx, r_rune]; rfl

theorem t1 : (tagCtx v g x).checkDuplicates = x.checkDuplicates := by
  unfold Ctx.checkDuplicates
  rw [c_inst, c_mod]
  simp only [tagCtx, r_instanceFrame]; rfl
theorem t2 : (tagCtx v g x).checkDollarNames = x.checkDollarNames := by
  have hr : ∀ js, (tagCtx v g x).isReactiveStatement js = x.isReactiveStatement js := by
    intro js; unfold Ctx.isReactiveStatement; rw [c_inst]
  have hb : ∀ f, (tagCtx v g x).baseDepth f = x.baseDepth f := by
    intro f; unfold Ctx.baseDepth; simp only [hr]
  unfold Ctx.checkDollarNames; simp only [hb]; rfl
theorem t3 : (tagCtx v g x).checkGlobalRefs = x.checkGlobalRefs := rfl
theorem t4 : (tagCtx v g x).checkArguments = x.checkArguments := rfl
theorem c_storeDiags (n : String) : (tagCtx v g x).storeDiags n = x.storeDiags n := by
  unfold Ctx.storeDiags; simp only [tagCtx, r_storeSub, r_scopeEnv, r_effective]; rfl
theorem c_storeNames : (tagCtx v g x).storeNames = x.storeNames := by
  unfold Ctx.storeNames; simp only [tagCtx, r_storeSub]
theorem t5 : (tagCtx v g x).checkStores = x.checkStores := by
  unfold Ctx.checkStores; rw [c_storeNames]; exact congrArg (List.flatMap · _) (funext (c_storeDiags v g x))
theorem t6 : (tagCtx v g x).checkDollarSnippets = x.checkDollarSnippets := by
  unfold Ctx.checkDollarSnippets; simp only [c_storeDiags, c_storeNames]; simp only [tagCtx, r_storeSub]; rfl
theorem t7 : (tagCtx v g x).checkImportsExports = x.checkImportsExports := by
  unfold Ctx.checkImportsExports
  simp only [c_inst, c_mod, c_reassigned]
  simp only [tagCtx, r_moduleFrame, r_snippets, r_rune]; rfl
theorem c_unmarked : isUnmarked syn st o (retag v g c) = isUnmarked syn st o c := by
  unfold isUnmarked; simp only [r_declared, r_moduleFrame, r_inst, r_refs, r_effective]
theorem t8 : (tagCtx v g x).checkMode = x.checkMode := by
  unfold Ctx.checkMode; rw [c_inst]; simp only [tagCtx, c_unmarked]; rfl
theorem t9 : (tagCtx v g x).checkBinds = x.checkBinds := by
  unfold Ctx.checkBinds; simp only [c_bindTarget, c_assignCode]; simp only [tagCtx, r_store]; rfl
theorem t10 : (tagCtx v g x).checkAwait = x.checkAwait := by
  unfold Ctx.checkAwait; rw [c_inst]; rfl
theorem c_runeWalk (r : RefOcc) (site : RefSite) (sp : Span) : ∀ (steps : List RefStep) (n : String),
    Ctx.runeDiags.walk (tagCtx v g x) r site sp n steps = Ctx.runeDiags.walk x r site sp n steps
  | [], n => by simp only [Ctx.runeDiags.walk]
  | .computed :: _, n => by simp only [Ctx.runeDiags.walk]
  | .member p :: rest, n => by simp only [Ctx.runeDiags.walk, c_runeWalk r site sp rest]
  | .callee .. :: _, n => by simp only [Ctx.runeDiags.walk]; rfl
theorem t11 : (tagCtx v g x).checkRunes = x.checkRunes := by
  have hr : (tagCtx v g x).runeRefs = x.runeRefs := by
    unfold Ctx.runeRefs; simp only [tagCtx, r_isRune]; rfl
  have hd : ∀ r, (tagCtx v g x).runeDiags r = x.runeDiags r := by
    intro r; unfold Ctx.runeDiags; exact c_runeWalk v g x r _ _ _ _
  unfold Ctx.checkRunes; rw [show (tagCtx v g x).runeDiags = x.runeDiags from funext hd]; simp only [hr]; rfl
theorem t12 : (tagCtx v g x).checkProps = x.checkProps := by
  unfold Ctx.checkProps; rw [c_inst]; simp only [tagCtx, r_scopeEnv]; rfl
theorem t13 : (tagCtx v g x).checkAssignments = x.checkAssignments := by
  unfold Ctx.checkAssignments; simp only [c_assignCode]; rfl
theorem t14 : (tagCtx v g x).checkTemplate = x.checkTemplate := rfl
theorem t15 : (tagCtx v g x).checkScriptWarnings = x.checkScriptWarnings := by
  unfold Ctx.checkScriptWarnings
  simp only [tagCtx, r_module]
  refine congr (congrArg _ (congr (congrArg _ ?_) ?_)) rfl
  · unfold retag; simp only [List.flatMap_map]
    exact congrArg (List.flatMap · _) (funext fun s => gen_filterMap v _ (fun a w h => by simp [h]) s)
  · rw [show Ctx.runes { x with c := retag v g x.c } = x.runes from rfl]
    split
    · cases moduleScript x.c with
      | none => rfl
      | some s =>
        simp only [Option.map_some, Option.toList_some, List.flatMap_cons, List.flatMap_nil]
        rw [gen_filterMap v _ (fun a w h => by simp [h]) s]
    · rfl
theorem t16 : (tagCtx v g x).checkNonReactive = x.checkNonReactive := by
  unfold Ctx.checkNonReactive
  simp only [c_inst, c_mod, c_reassigned]
  simp only [tagCtx, r_instanceFrame, r_rune]; rfl
theorem t17 : (tagCtx v g x).checkLegacy = x.checkLegacy := by
  have hs : (tagCtx v g x).reactiveStatements = x.reactiveStatements := by
    unfold Ctx.reactiveStatements; rw [c_inst]
  have he : (tagCtx v g x).reactiveEdges = x.reactiveEdges := by
    unfold Ctx.reactiveEdges; rw [hs]; rfl
  unfold Ctx.checkLegacy
  simp only [c_inst, c_mod, c_reassigned, hs, he]
  simp only [tagCtx, r_declared]; rfl
theorem t19 : (tagCtx v g x).checkOptionsElement = x.checkOptionsElement := rfl

/-! ### Duplicate attributes -/

theorem later_nil : ∀ l : List (Nat × String × Span), (l.map (fun a => (a.1, a.2.1))).Nodup → Ctx.laterDuplicates l = [] := by
  intro l h
  rw [List.eq_nil_iff_forall_not_mem]
  intro sp hsp
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hsp
  obtain ⟨a, b, rfl, y, hy, he⟩ := (mem_laterDups _ _ _ _).mp hx
  rw [List.nil_append] at hy
  rw [List.map_append, List.nodup_append] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at he
  exact h.2.2 (y.1, y.2.1) (List.mem_map_of_mem hy) (x.1, x.2.1) (List.mem_map_of_mem List.mem_cons_self)
    (Prod.ext he.1 he.2)

/-- The errors source.static-attribute.duplicate of a start tag. -/
def dups (as : List StaticAttribute) : List Span := Ctx.laterDuplicates (as.map (fun a => (0, a.name, a.span)))

theorem distinct_nil {as : List StaticAttribute} (h : Distinct as) : dups as = [] := by
  refine later_nil _ ?_
  rw [List.map_map]
  unfold Distinct at h
  have : (as.map (·.name)).map (fun n => (0, n)) = as.map ((fun a : Nat × String × Span => (a.1, a.2.1)) ∘
      fun a : StaticAttribute => (0, a.name, a.span)) := by rw [List.map_map]; rfl
  rw [← this]
  exact List.Pairwise.map _ (fun a b hab h => hab (Prod.ext_iff.mp h).2) h

theorem t18 (h : ∀ s ∈ x.c.styles, dups (g s) = dups s.attributes) :
    (tagCtx v g x).checkAttributeDuplicates = x.checkAttributeDuplicates := by
  unfold Ctx.checkAttributeDuplicates
  simp only [tagCtx, List.flatMap_append, List.flatMap_map]
  refine congr rfl (congrArg (List.map _) (congr (congrArg _ ?_) ?_))
  · unfold retag; simp only [List.flatMap_map]
    refine congrArg (List.flatMap · _) (funext fun s => congrArg Ctx.laterDuplicates ?_)
    unfold genScript; rw [List.map_map]
    exact congrArg (List.map · _) (funext fun a => by simp only [Function.comp, genAttr_name])
  · unfold retag; simp only [List.flatMap_map]
    unfold List.flatMap
    exact congrArg List.flatten (List.map_congr_left h)

theorem c_base (h : ∀ s ∈ x.c.styles, dups (g s) = dups s.attributes) : (tagCtx v g x).base = x.base := by
  unfold Ctx.base
  rw [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18 _ _ _ h, t19]

theorem c_ignores (sp : Span) : (tagCtx v g x).scriptIgnoreCodes sp = x.scriptIgnoreCodes sp := by
  unfold Ctx.scriptIgnoreCodes
  have hf : (tagCtx v g x).c.scripts.filter (fun s => s.content.span.contains sp) =
      (x.c.scripts.filter (fun s => s.content.span.contains sp)).map (genScript v) :=
    filter_gen v _ (fun _ => rfl) _
  rw [hf]; simp only [List.flatMap_map]; rfl

theorem c_withRef (r : RefOcc) : (tagCtx v g x).withRef r = tagCtx v g (x.withRef r) := by
  have hm : (tagCtx v g x).modeWith r = x.modeWith r := by
    unfold Ctx.modeWith; simp only [tagCtx, r_effective, r_free]
  unfold Ctx.withRef; rw [hm]; rfl

theorem c_classNames (h : ∀ s ∈ x.c.styles, dups (g s) = dups s.attributes) :
    (tagCtx v g x).checkClassNames = x.checkClassNames := by
  unfold Ctx.checkClassNames
  refine congrArg (List.flatMap · _) (funext fun r => ?_)
  rw [c_withRef, c_base v g (x.withRef r) h]

theorem c_suppressed : (tagCtx v g x).suppressed = x.suppressed := by
  funext d; unfold Ctx.suppressed; rw [c_ignores]

theorem c_check (h : ∀ s ∈ c.styles, dups (g s) = dups s.attributes) :
    check syn st o (retag v g c) = check syn st o c := by
  unfold check
  simp only
  rw [r_mkCtx]
  generalize hx : mkCtx syn st o c = x
  have hc : x.c = c := by subst hx; rfl
  rw [← hc] at h
  rw [c_base v g x h]
  rw [c_classNames v g x h]
  exact congrArg (List.filter · _) (funext fun d => by rw [c_suppressed])

end Groups

section Extended
variable (y : XCtx)

/-- `tagCtx` in the context of the extended model. -/
def tagX (y : XCtx) : XCtx := { y with x := tagCtx v g y.x }

theorem x3 : (tagX v g y).checkCustomElementProps = y.checkCustomElementProps := by
  unfold XCtx.checkCustomElementProps
  rw [show (tagX v g y).x.instItems = y.x.instItems from c_inst v g y.x]
  simp only [tagX, tagCtx, r_scopeEnv]; rfl
theorem x4 : (tagX v g y).checkStructure = y.checkStructure := by
  rw [checkStructure_eq, checkStructure_eq]
  show structureErrors (retag v g y.x.c) = _
  unfold structureErrors retag
  dsimp only
  rw [filter_gen v _ (fun s => by rw [gen_module]), filter_gen v _ (gen_module v), List.flatMap_map]
  simp only [← List.map_drop, ← List.map_append, List.map_map]
  refine congr (congrArg _ (congr rfl ?_)) rfl
  exact congrArg (List.flatMap · _) (funext fun s => gen_flat v _ (fun a w h => by simp [h]) s)
theorem x_parens (e : Js) : (tagX v g y).stripParens e = y.stripParens e := by
  induction e using (measure (fun e : Js => e.text.length)).wf.induction with
  | h e ih =>
    rw [XCtx.stripParens, XCtx.stripParens, show (tagX v g y).x.syn = y.x.syn from rfl]
    split
    · split
      · exact ih _ (by assumption)
      · rfl
    · rfl
theorem x8 : (tagX v g y).checkBindings = y.checkBindings := by
  unfold XCtx.checkBindings
  simp only [show ∀ b, (tagX v g y).x.bindTarget b = y.x.bindTarget b from c_bindTarget v g y.x]; rfl
theorem x9 : (tagX v g y).checkTags = y.checkTags := by
  unfold XCtx.checkTags XCtx.renderDiags XCtx.debugDiags; simp only [x_parens]; rfl
theorem x11 : (tagX v g y).checkRuneUsage = y.checkRuneUsage := by
  unfold XCtx.checkRuneUsage; simp only [tagX, tagCtx, r_store]; rfl
theorem x13 : (tagX v g y).checkBidi = y.checkBidi := by
  unfold XCtx.checkBidi
  simp only [show ∀ sp, (tagX v g y).x.scriptIgnoreCodes sp = y.x.scriptIgnoreCodes sp from c_ignores v g y.x]; rfl
theorem x14 : (tagX v g y).checkIgnoreWords = y.checkIgnoreWords := by
  unfold XCtx.checkIgnoreWords
  simp only [show (tagX v g y).x.c.scripts = y.x.c.scripts.map (genScript v) from rfl,
    show (tagX v g y).x.c.styles = y.x.c.styles.map (fun s => { s with attributes := g s }) from rfl,
    List.flatMap_map, ← List.map_take]
  rfl
theorem x_rules : (tagX v g y).rules = y.rules := by
  unfold XCtx.rules
  rw [show (tagX v g y).checkCompileOptions = y.checkCompileOptions from rfl,
    show (tagX v g y).checkOptionsAttributes = y.checkOptionsAttributes from rfl, x3, x4,
    show (tagX v g y).checkPlacement = y.checkPlacement from rfl,
    show (tagX v g y).checkAutoClosed = y.checkAutoClosed from rfl,
    show (tagX v g y).checkElements = y.checkElements from rfl, x8, x9,
    show (tagX v g y).checkCustomRenderer = y.checkCustomRenderer from rfl, x11,
    show (tagX v g y).checkTypeScript = y.checkTypeScript from rfl, x13, x14,
    show (tagX v g y).x.c.styles = y.x.c.styles.map (fun s => { s with attributes := g s }) from rfl,
    List.flatMap_map]

end Extended

theorem c_checkAll (jc : JsCodes) (co : OptValue) (filtered : List String)
    (h : ∀ s ∈ c.styles, dups (g s) = dups s.attributes) :
    checkAll syn st jc co filtered (retag v g c) = checkAll syn st jc co filtered c := by
  unfold checkAll
  simp only
  rw [c_check v g c _ _ _ h, r_mkCtx]
  rw [show (⟨tagCtx v g (mkCtx syn st (CheckOptions.ofCompile co) c), jc, co⟩ : XCtx) =
    tagX v g ⟨mkCtx syn st (CheckOptions.ofCompile co) c, jc, co⟩ from rfl, x_rules]
  simp only [c_ignores]
  rfl

/-! ## The unified check -/

section Full
open SvelteStatic.Es SvelteStatic.Rows

theorem c_componentDiags (x : Ctx) (gs : List PlacedGroup) :
    componentDiags (tagCtx v g x) gs = componentDiags x gs := by
  have h : ∀ p A, reassignedIn (tagCtx v g x) p A = reassignedIn x p A := by
    intro p A; funext e
    unfold reassignedIn
    rw [c_inst]
    simp only [c_reassigned]
    simp only [tagCtx, r_moduleFrame, r_instanceFrame]
  have h' : ∀ l, declTagDiags (tagCtx v g x) l = declTagDiags x l := by
    intro l; unfold declTagDiags; simp only [c_reassigned]; rfl
  unfold componentDiags; simp only [h, h']; rfl

theorem c_creation (x : Ctx) (side : SideTable) (gs : List PlacedGroup) :
    componentCreationSpans (tagCtx v g x) side gs = componentCreationSpans x side gs := by
  have h : ∀ b, isDefaultSvelteBinding (retag v g x.c) b = isDefaultSvelteBinding x.c b := by
    intro b; unfold isDefaultSvelteBinding; rw [r_inst, r_mod]
  have h3 : ∀ isp, calleeIsComponent (tagCtx v g x) isp = calleeIsComponent x isp := by
    intro isp; unfold calleeIsComponent
    simp only [tagCtx, show isDefaultSvelteBinding (retag v g x.c) = isDefaultSvelteBinding x.c from funext h]
  unfold componentCreationSpans compCreationOf; simp only [h3]

theorem c_full (u : UInput) (h : ∀ s ∈ c.styles, dups (g s) = dups s.attributes) :
    checkUnifiedFull u (retag v g c) = checkUnifiedFull u c := by
  have hx : u.ctx (retag v g c) = tagCtx v g (u.ctx c) := r_mkCtx v g c _ _ _
  have h2 : ∀ syn st o, constRefSpans syn st o (retag v g c) = constRefSpans syn st o c := by
    intro syn st o; unfold constRefSpans; rw [r_visits, r_refs]
  have h3 : ∀ syn st o t r, SvelteStatic.A11y.a11yCheck syn st o t r (retag v g c) =
      SvelteStatic.A11y.a11yCheck syn st o t r c := by
    intro syn st o t r; unfold SvelteStatic.A11y.a11yCheck; rw [r_mode]; rfl
  have hk : keepW (tagCtx v g (u.ctx c)) u.filtered = keepW (u.ctx c) u.filtered := by
    funext e; unfold keepW; rw [c_ignores]
  unfold checkUnifiedFull checkUnified
  dsimp only
  rw [c_checkAll v g c _ _ _ _ _ h, h2, h3, hx,
    show mkCtx (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static) (CheckOptions.ofCompile u.compileOptions)
      (retag v g c) = tagCtx v g (u.ctx c) from hx, c_componentDiags, c_creation, hk]
  rfl

theorem c_late (u : UInput) (h : ∀ s ∈ c.styles, dups (g s) = dups s.attributes) :
    unifiedLate u (retag v g c) = unifiedLate u c := by
  have h1 : ∀ hs syn st o, lateDiags hs syn st o (retag v g c) = lateDiags hs syn st o c := by
    intro hs syn st o
    have hx : slotCtx syn st o (retag v g c) = tagCtx v g (slotCtx syn st o c) := by
      unfold slotCtx
      rw [r_mkCtx]
      unfold Pkg03Scoping04.slotRefs Pkg91AnnexBLegacy01.templateRefs
      rw [r_refs, r_visits]; rfl
    unfold lateDiags
    simp only [hx, r_visits]
    have hc : (slotCtx syn st o c).c = c := rfl
    generalize slotCtx syn st o c = x at hc ⊢
    subst hc
    have hb : Pkg03Scoping04.checkCtx (tagCtx v g x) = Pkg03Scoping04.checkCtx x := by
      unfold Pkg03Scoping04.checkCtx; rw [c_base v g x h, c_classNames v g x h, c_suppressed]
    have hp : Pkg91AnnexBLegacy03.unusedProps (tagCtx v g x) = Pkg91AnnexBLegacy03.unusedProps x := by
      unfold Pkg91AnnexBLegacy03.unusedProps
      have h1 : Pkg91AnnexBLegacy03.declaredProps (tagCtx v g x) = Pkg91AnnexBLegacy03.declaredProps x := by
        unfold Pkg91AnnexBLegacy03.declaredProps; simp only [c_inst]; simp only [tagCtx, r_declared]
      have h2 : ∀ b, Pkg91AnnexBLegacy03.usesProp (tagCtx v g x) b = Pkg91AnnexBLegacy03.usesProp x b := by
        intro b; unfold Pkg91AnnexBLegacy03.usesProp Pkg91AnnexBLegacy03.exportSpans
        simp only [c_inst]; simp only [tagCtx, r_storeSub]
      simp only [h1, h2]; rfl
    have hm : Pkg91AnnexBLegacy03.moduleDependencies (tagCtx v g x) hs = Pkg91AnnexBLegacy03.moduleDependencies x hs := by
      unfold Pkg91AnnexBLegacy03.moduleDependencies
      have hs' : (tagCtx v g x).reactiveStatements = x.reactiveStatements := by
        unfold Ctx.reactiveStatements; rw [c_inst]
      have h3 : ∀ b, Pkg91AnnexBLegacy03.reassignedByExpr (tagCtx v g x) hs b = Pkg91AnnexBLegacy03.reassignedByExpr x hs b := by
        intro b; unfold Pkg91AnnexBLegacy03.reassignedByExpr; simp only [c_bindTarget]; rfl
      simp only [hs', h3]; rfl
    simp only [hb, hp, hm, c_suppressed]
    rfl
  have h2 : ∀ syn st o, scopeDiags syn st o (retag v g c) = scopeDiags syn st o c := by
    intro syn st o; unfold scopeDiags; rw [r_mkCtx]
    generalize mkCtx syn st o c = x
    have h1 : Pkg91AnnexBLegacy01.bindDiags (tagCtx v g x) = Pkg91AnnexBLegacy01.bindDiags x := by
      unfold Pkg91AnnexBLegacy01.bindDiags
      refine congrArg (List.flatMap · _) (funext fun w => congrArg (List.flatMap · _) (funext fun n => ?_))
      exact t9 v g (Pkg91AnnexBLegacy01.nodeCtx x w n)
    have h2 : Pkg91AnnexBLegacy01.assignDiags (tagCtx v g x) = Pkg91AnnexBLegacy01.assignDiags x := by
      unfold Pkg91AnnexBLegacy01.assignDiags Pkg91AnnexBLegacy01.templateRefs
      have key : ∀ R, ({ tagCtx v g x with refs := R } : Ctx).checkAssignments =
          ({ x with refs := R } : Ctx).checkAssignments := fun R => t13 v g { x with refs := R }
      rw [key, show (tagCtx v g x).c = retag v g x.c from rfl, show (tagCtx v g x).st = x.st from rfl, r_visits]
      rfl
    rw [h1, h2]
  unfold unifiedLate; rw [c_full v g c u h, h1, h2]

theorem c_scriptB (x : Ctx) (code : String) (sp : Span) :
    scriptB (tagCtx v g x) code sp = scriptB x code sp := by
  unfold scriptB
  rw [show (tagCtx v g x).c.scripts = x.c.scripts.map (genScript v) from rfl, List.any_map]
  exact congrArg (List.any _ ·) (funext fun _ => rfl)
theorem c_nodeB (x : Ctx) (code : String) (sp : Span) : nodeB (tagCtx v g x) code sp = nodeB x code sp := rfl
theorem c_textB (x : Ctx) (code : String) (sp : Span) : textB (tagCtx v g x) code sp = textB x code sp := rfl

/-- **Nothing of the start tags of the scripts and styles but what the requirements name is read**: the
    whole check gives the same diagnostics, in the same order, when the values of the `generics`
    attributes of the scripts are any other ones, and the attributes of the `style` elements are any
    others with the same errors source.static-attribute.duplicate. -/
theorem checkIgnores_retag (u : UInput) (js : JsFacts)
    (h : ∀ s ∈ c.styles, dups (g s) = dups s.attributes) :
    checkIgnores u js (retag v g c) = checkIgnores u js c := by
  have hx : u.ctx (retag v g c) = tagCtx v g (u.ctx c) := r_mkCtx v g c _ _ _
  have hr : rulesRaw u (retag v g c) = rulesRaw u c := by
    unfold rulesRaw
    rw [show mute (retag v g c) = retag v g (mute c) from rfl, c_late v g (mute c) _ h]
  have hb : bidiDiags (stOf u) js (retag v g c) = bidiDiags (stOf u) js c := by
    unfold bidiDiags textValues; rw [r_visits]
  have hw : wordWarnings u js (retag v g c) = wordWarnings u js c := by
    have : wordCtx u (retag v g c) = tagX v g (wordCtx u c) := by unfold wordCtx; rw [hx]; rfl
    unfold wordWarnings; rw [this, x14]; rfl
  have hk : keptB u js (retag v g c) = keptB u js c := by
    funext d; unfold keptB suppressedB; rw [hx, c_scriptB, c_nodeB, c_textB]; rfl
  unfold checkIgnores rawCheck
  rw [hr, hb, hw, hk]

end Full

/-- **source.script.generics**: the diagnostics of a component are the same for every value of the
    `generics` attributes of its scripts (also none, the empty one, and text that is no list of type
    parameters), whatever the compile options and [TS] are: the value is not interpreted, and is
    accepted exactly when any other is. -/
theorem script_generics (u : UInput) (js : JsFacts) :
    checkIgnores u js { c with scripts := c.scripts.map (genScript v) } = checkIgnores u js c := by
  have h : ({ c with scripts := c.scripts.map (genScript v) } : Component) = retag v (·.attributes) c := by
    unfold retag; congr 1; exact (List.map_id _).symm
  rw [h]
  exact checkIgnores_retag v _ c u js (fun _ _ => rfl)

/-- **source.style.attributes**: the diagnostics of a component are the same for any attributes of its
    top-level `style` elements, whatever their names and values are, as long as no name is repeated
    (source.static-attribute.duplicate). -/
theorem style_attributes (u : UInput) (js : JsFacts)
    (h : ∀ s ∈ c.styles, Distinct s.attributes ∧ Distinct (g s)) :
    checkIgnores u js { c with styles := c.styles.map (fun s => { s with attributes := g s }) } =
      checkIgnores u js c := by
  have h1 : ({ c with styles := c.styles.map (fun s => { s with attributes := g s }) } : Component) =
      retag (·.value) g c := by
    unfold retag; congr 1
    refine ((List.map_congr_left (fun s _ => ?_)).trans (List.map_id _)).symm
    unfold genScript
    rw [show s.attributes.map (genAttr (·.value)) = s.attributes from
      (List.map_congr_left (fun a _ => by unfold genAttr; split <;> rfl)).trans (List.map_id _)]
    rfl
  rw [h1]
  exact checkIgnores_retag _ g c u js (fun s hs => by rw [distinct_nil (h s hs).1, distinct_nil (h s hs).2])

end SvelteStatic.Pkg01SourceText06
