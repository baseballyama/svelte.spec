/-
  Annex D.12 (SvelteElements), package "00-front-07": the experimental async profile
  (conformance.profile.experimental-async, conformance.profile.experimental-async.gated).
-/
import SvelteElements.Pkg00Front07Renderer

namespace SvelteElements.Pkg00Front07

open SvelteCore SvelteStatic SvelteStatic.Unified SvelteStatic.Pkg08Async01
open SvelteStatic.Es (Es ModuleInput)
open SvelteElements.Pkg22CustomRenderers01 (ROpt compileOptions get_experimental get_customRenderer
  get_async stripParens_co renderDiags_co debugDiags_co optAttr compileOptionsDiags)

/-! ## Without the option -/

theorem awaitDiags_error {b l : Bool} {R : Runes} {srcs : List Src} {d : UDiag}
    (h : d ∈ awaitDiags b l R srcs) : d.severity = .error ∧ isAwaitDiag d = true := by
  unfold awaitDiags at h
  split at h
  · rw [List.mem_append] at h
    rcases h with h | h
    · split at h
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; exact ⟨rfl, rfl⟩
      · cases h
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; exact ⟨rfl, rfl⟩
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; exact ⟨rfl, rfl⟩

/-- **conformance.profile.experimental-async.gated**, components: a component with a suspending
    `await` (`Suspends`, sec-issuspendingawait: in a template expression, in the argument of
    `$derived`, or at the top level of the instance script) is rejected, in either mode, when the
    option `experimental.async` is not `true`: with `experimental_async` at every such `await`, and
    this is the first of the errors that concern `await`. -/
theorem async_gated (u : UInput) (c : Component) (ho : ¬asyncOn u c) {sp : Span}
    (h : Suspends u c sp) :
    RejectedWith u c "experimental_async" sp ∧ ¬Accepted u c ∧
      ∃ d, firstAwait (compile u c).diagnostics = some d ∧ d.code.name = "experimental_async" := by
  have hr : RejectedWith u c "experimental_async" sp := by
    obtain ⟨d, hd, hn, hs⟩ := (experimental_iff u c sp).mpr ⟨ho, h⟩
    refine ⟨d, hd, ?_, hn, hs⟩
    have := (checkAsync_await u c d (by simp [isAwaitDiag, awaitCodes, hn])).mp hd
    exact (awaitDiags_error this).1
  exact ⟨hr, hr.not_accepted, (order_option_first u c ho).2 ⟨sp, h⟩⟩

/-- **conformance.profile.experimental-async.gated**, Svelte modules: a module with an `await` in the
    argument of `$derived` is rejected with `experimental_async` at the `await` when the option is
    not `true`. -/
theorem async_gated_module (m : ModuleInput) (side : SideTable) (co : OptValue)
    (filtered : List String) {ws : List AnyCode} (hv : validateModule co = .ok ws)
    (ho : (co.get "experimental").get "async" ≠ .bool true) {r : Es} (hr : r ∈ m.roots)
    {p : List Step} {a : Es} {sp : Span} (hat : At r p (.await a sp))
    (hd : InDerivedArg (moduleRunes m.roots) p) :
    ∃ d ∈ checkAsyncModule m side co filtered, d.severity = .error ∧
      d.code.name = "experimental_async" ∧ d.span = sp :=
  ⟨⟨.base .experimental_async, sp⟩,
    (module_iff m side co filtered hv _ rfl).mpr ⟨ho, rfl, r, hr, p, a, hat, hd⟩, rfl, rfl, rfl⟩

/-! ## The option changes nothing else -/

/-- The context `x` with another answer to whether `experimental.async` is set. -/
def asyncCtx (x : Ctx) (e : Bool) : Ctx := { x with opts := { x.opts with experimentalAsync := e } }

/-- Whether a code of `check` is not one of the codes about `await`. -/
def other (d : Diagnostic) : Prop := isAwaitDiag (UDiag.ofBase d) = false

theorem not_other {sp : Span} {k : Code} (h : k = .experimental_async ∨ k = .legacy_await_invalid ∨
    k = .illegal_await_expression) : ¬other (diag k sp) := by
  rcases h with rfl | rfl | rfl <;> (intro h; cases h)

theorem checkAwait_other (x : Ctx) {d : Diagnostic} (hd : other d) : d ∉ x.checkAwait := by
  intro h
  unfold Ctx.checkAwait at h
  dsimp only at h
  split at h
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
    exact not_other (.inl rfl) hd
  · rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · split at h
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
          exact not_other (.inr (.inl rfl)) hd
        · cases h
      · obtain ⟨f, _, h⟩ := List.mem_filterMap.mp h
        split at h <;> first
          | (simp only [Option.some.injEq] at h; subst h; exact not_other (.inr (.inr rfl)) hd)
          | cases h
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
      exact not_other (.inr (.inr rfl)) hd

theorem callDiags_async (x : Ctx) (e : Bool) (r : RefOcc) (site : RefSite) (name : String)
    (spread : List Bool) (aw : Bool) (rest : List RefStep) {d : Diagnostic} (hd : other d) :
    d ∈ (asyncCtx x e).callDiags r site name spread aw rest ↔
      d ∈ x.callDiags r site name spread aw rest := by
  have h1 : ∀ (P : Prop) [Decidable P] (sp : Span) (l : List Diagnostic),
      d ∈ l ++ (if P then [diag .experimental_async sp] else []) ↔ d ∈ l := by
    intro P _ sp l
    rw [List.mem_append]
    refine or_iff_left ?_
    split
    · rw [List.mem_singleton]; rintro rfl; exact not_other (.inl rfl) hd
    · simp
  unfold Ctx.callDiags
  dsimp only
  split
  · exact Iff.rfl
  · rw [h1, h1]
    exact Iff.rfl

theorem runeDiags_async (x : Ctx) (e : Bool) (r : RefOcc) {d : Diagnostic} (hd : other d) :
    d ∈ (asyncCtx x e).runeDiags r ↔ d ∈ x.runeDiags r := by
  have key : ∀ site sp (l : List RefStep) (n : String),
      d ∈ Ctx.runeDiags.walk (asyncCtx x e) r site sp n l ↔ d ∈ Ctx.runeDiags.walk x r site sp n l := by
    intro site sp l
    induction l with
    | nil => intro n; simp only [Ctx.runeDiags.walk]
    | cons s l ih =>
      intro n
      cases s with
      | member p =>
        simp only [Ctx.runeDiags.walk]
        split
        · exact ih _
        · exact Iff.rfl
      | callee _ _ _ => simp only [Ctx.runeDiags.walk]; exact callDiags_async x e _ _ _ _ _ _ hd
      | _ => simp only [Ctx.runeDiags.walk]
  unfold Ctx.runeDiags
  exact key _ _ _ _

theorem checkRunes_async (x : Ctx) (e : Bool) {d : Diagnostic} (hd : other d) :
    d ∈ (asyncCtx x e).checkRunes ↔ d ∈ x.checkRunes := by
  unfold Ctx.checkRunes
  simp only [List.mem_append]
  refine or_congr (or_congr (or_congr ?_ Iff.rfl) Iff.rfl) Iff.rfl
  rw [List.mem_flatMap, List.mem_flatMap]
  exact exists_congr fun r => and_congr Iff.rfl (runeDiags_async x e r hd)

theorem base_async (x : Ctx) (e : Bool) {d : Diagnostic} (hd : other d) :
    d ∈ (asyncCtx x e).base ↔ d ∈ x.base := by
  have hr : ∀ bd, (asyncCtx x e).reassigned bd = x.reassigned bd :=
    reassigned_congr x (asyncCtx x e) rfl rfl rfl
  have hi : (asyncCtx x e).checkImportsExports = x.checkImportsExports := by
    unfold Ctx.checkImportsExports; simp only [hr]; rfl
  have hn : (asyncCtx x e).checkNonReactive = x.checkNonReactive := by
    unfold Ctx.checkNonReactive; simp only [hr]; rfl
  have hl : (asyncCtx x e).checkLegacy = x.checkLegacy := by
    unfold Ctx.checkLegacy; simp only [hr]; rfl
  have hb : (asyncCtx x e).checkBinds = x.checkBinds := by
    unfold Ctx.checkBinds; simp only [bindTarget_congr x (asyncCtx x e) rfl]; rfl
  unfold Ctx.base
  simp only [List.mem_append, hi, hn, hl, hb, checkRunes_async x e hd, checkAwait_other _ hd]
  exact Iff.rfl

/-! ## The rules of `checkAll` -/

section
variable (syn : JsSyntax) (st : JsStatic) (jc : JsCodes) (base : List OptProp) (e e' : Bool) (o : ROpt)
  (filename : String) (c : Component)

/-- The compile options with `experimental.async` set to `e`. -/
abbrev asyncOpts : OptValue := compileOptions base (.bool e) o filename

theorem get_async_other (k : String) (hk : k ≠ "experimental") :
    (asyncOpts base e o filename).get k = (asyncOpts base e' o filename).get k := by
  have : ("experimental" == k) = false := by simpa using fun h => hk h.symm
  simp [asyncOpts, compileOptions, OptValue.get, this]

theorem ofCompile_async : CheckOptions.ofCompile (asyncOpts base e o filename) =
    { CheckOptions.ofCompile (asyncOpts base e' o filename) with
      experimentalAsync := (CheckOptions.ofCompile (asyncOpts base e o filename)).experimentalAsync } := by
  unfold CheckOptions.ofCompile
  rw [get_async_other base e e' o filename "runes" (by decide),
    get_async_other base e e' o filename "customElement" (by decide)]

theorem mkCtx_async : mkCtx syn st (CheckOptions.ofCompile (asyncOpts base e o filename)) c =
    asyncCtx (mkCtx syn st (CheckOptions.ofCompile (asyncOpts base e' o filename)) c)
      (CheckOptions.ofCompile (asyncOpts base e o filename)).experimentalAsync := by
  have h : ∀ (o1 o2 : CheckOptions), o1 = { o2 with experimentalAsync := o1.experimentalAsync } →
      mkCtx syn st o1 c = asyncCtx (mkCtx syn st o2 c) o1.experimentalAsync := by
    intro o1 o2 h
    rw [h]
    rfl
  exact h _ _ (ofCompile_async base e e' o filename)

theorem validate_async : Options.validate (asyncOpts base e o filename) =
    Options.validate (asyncOpts base e' o filename) := by
  have hother := get_async_other base e e' o filename
  have hexp : Options.checkValue .experimental ((asyncOpts base e o filename).get "experimental") =
      Options.checkValue .experimental ((asyncOpts base e' o filename).get "experimental") := by
    rw [get_experimental, get_experimental]
    simp only [Options.checkValue, OptValue.isDefined, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Options.validateFlat, List.any_cons, List.any_nil, Options.experimentalRows, OptValue.get]
    simp [Options.accepts]
  have hfold := foldlM_rows_congr
    (fun p => Options.checkValue p.2 ((asyncOpts base e o filename).get p.1))
    (fun p => Options.checkValue p.2 ((asyncOpts base e' o filename).get p.1)) Options.topRows [] (by
      intro p hp
      by_cases hk : p.1 = "experimental"
      · have ha : p.2 = .experimental := by
          simp only [Options.topRows, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | rfl | exact absurd hk (by decide)
        rw [ha, hk, hexp]
      · rw [hother _ hk])
  have hrem : (Options.removedErrors.any fun k => ((asyncOpts base e o filename).get k).isDefined)
      = (Options.removedErrors.any fun k => ((asyncOpts base e' o filename).get k).isDefined) := by
    simp only [Options.removedErrors, List.any_cons, List.any_nil]
    rw [hother "legacy" (by decide), hother "format" (by decide), hother "tag" (by decide),
      hother "sveltePath" (by decide), hother "errorMode" (by decide), hother "varsReport" (by decide)]
  have hrw : (Options.removedWarnings.filterMap fun (k, c) =>
      if ((asyncOpts base e o filename).get k).isDefined then some (AnyCode.ext c) else none) =
      (Options.removedWarnings.filterMap fun (k, c) =>
      if ((asyncOpts base e' o filename).get k).isDefined then some (AnyCode.ext c) else none) := by
    simp only [Options.removedWarnings, List.filterMap_cons, List.filterMap_nil]
    rw [hother "loopGuardTimeout" (by decide), hother "enableSourcemap" (by decide),
      hother "hydratable" (by decide)]
  have how : Options.otherWarnings (asyncOpts base e o filename) =
      Options.otherWarnings (asyncOpts base e' o filename) := by
    simp only [Options.otherWarnings]
    rw [hother "accessors" (by decide), hother "immutable" (by decide), hother "generate" (by decide)]
  exact Pkg22CustomRenderers01.validate_object_congr _ _ (by simp) hfold hrem hrw how

open SvelteElements.Pkg19CustomElements02 (xctx)

theorem customRenderer_async :
    ((asyncOpts base e o filename).get "experimental").get "customRenderer" =
    ((asyncOpts base e' o filename).get "experimental").get "customRenderer" := by
  rw [get_customRenderer, get_customRenderer]

theorem isCustomRenderer_async :
    (xctx syn st jc (asyncOpts base e o filename) c).isCustomRenderer =
      (xctx syn st jc (asyncOpts base e' o filename) c).isCustomRenderer := by
  unfold XCtx.isCustomRenderer xctx
  dsimp only
  rw [customRenderer_async base e e' o filename, mkCtx_async syn st base e e' o filename c]
  rfl

theorem rules_async : (xctx syn st jc (asyncOpts base e o filename) c).rules =
    (xctx syn st jc (asyncOpts base e' o filename) c).rules := by
  have hcr := isCustomRenderer_async syn st jc base e e' o filename c
  have hx : (xctx syn st jc (asyncOpts base e o filename) c).x =
      asyncCtx (xctx syn st jc (asyncOpts base e' o filename) c).x
        (CheckOptions.ofCompile (asyncOpts base e o filename)).experimentalAsync :=
    mkCtx_async syn st base e e' o filename c
  have hsyn : (xctx syn st jc (asyncOpts base e o filename) c).x.syn =
      (xctx syn st jc (asyncOpts base e' o filename) c).x.syn := rfl
  have hce : (xctx syn st jc (asyncOpts base e o filename) c).ceOption =
      (xctx syn st jc (asyncOpts base e' o filename) c).ceOption := by
    unfold XCtx.ceOption xctx
    dsimp only
    rw [get_async_other base e e' o filename "customElement" (by decide)]
  have h1 : (xctx syn st jc (asyncOpts base e o filename) c).checkCompileOptions =
      (xctx syn st jc (asyncOpts base e' o filename) c).checkCompileOptions := by
    have hy : ∀ co, (xctx syn st jc co c).checkCompileOptions =
        compileOptionsDiags c (Options.validate co) (co.get "css") (co.get "customElement")
          (match (co.get "experimental").get "customRenderer" with
           | .function r => match r with
             | .string _ | .null => []
             | _ => [xdiag .options_invalid_value noSpan]
           | _ => []) := fun _ => rfl
    rw [hy, hy, validate_async base e e' o filename, customRenderer_async base e e' o filename,
      get_async_other base e e' o filename "customElement" (by decide),
      get_async_other base e e' o filename "css" (by decide)]
  have h2 : (xctx syn st jc (asyncOpts base e o filename) c).checkOptionsAttributes =
      (xctx syn st jc (asyncOpts base e' o filename) c).checkOptionsAttributes := by
    unfold XCtx.checkOptionsAttributes
    rw [hce]
    have : ((xctx syn st jc (asyncOpts base e o filename) c).co.get "experimental").get
        "customRenderer" = ((xctx syn st jc (asyncOpts base e' o filename) c).co.get
        "experimental").get "customRenderer" := customRenderer_async base e e' o filename
    rw [this]
    rfl
  have h3 : (xctx syn st jc (asyncOpts base e o filename) c).checkCustomElementProps =
      (xctx syn st jc (asyncOpts base e' o filename) c).checkCustomElementProps := by
    unfold XCtx.checkCustomElementProps XCtx.isCustomElement
    rw [hce]
    rfl
  have h4 : (xctx syn st jc (asyncOpts base e o filename) c).checkTags =
      (xctx syn st jc (asyncOpts base e' o filename) c).checkTags := by
    unfold XCtx.checkTags
    simp only [renderDiags_congr _ _ hsyn, debugDiags_congr _ _ hsyn, hcr]
    unfold xctx
    rw [mkCtx_async syn st base e e' o filename c]
    rfl
  have h5 : (xctx syn st jc (asyncOpts base e o filename) c).checkCustomRenderer =
      (xctx syn st jc (asyncOpts base e' o filename) c).checkCustomRenderer := by
    unfold XCtx.checkCustomRenderer
    rw [hcr]
    rfl
  have h6 : (xctx syn st jc (asyncOpts base e o filename) c).checkBindings =
      (xctx syn st jc (asyncOpts base e' o filename) c).checkBindings := by
    unfold XCtx.checkBindings
    simp only [bindTarget_congr _ _ hsyn]
    unfold xctx
    rw [mkCtx_async syn st base e e' o filename c]
    rfl
  unfold XCtx.rules
  rw [h1, h2, h3, h4, h5, h6]
  unfold xctx
  rw [mkCtx_async syn st base e e' o filename c]
  rfl

/-- **The option changes no other rule of `checkAll`**: for a component without a class expression whose
    name starts with `$` (which has errors of its own, scope.dollar.class-expression), the errors
    whose code is not about `await` are the same with `experimental.async` on and off. -/
theorem checkAll_async (filtered : List String) (hcls : classRefOccs syn st c = []) {d : XDiagnostic}
    (hd : d.severity = .error) (ho : isAwaitDiag (UDiag.ofX d) = false) :
    d ∈ checkAll syn st jc (asyncOpts base e o filename) filtered c ↔
      d ∈ checkAll syn st jc (asyncOpts base e' o filename) filtered c := by
  rw [mem_checkAll_error _ _ _ _ _ _ hd, mem_checkAll_error _ _ _ _ _ _ hd,
    rules_async syn st jc base e e' o filename c, isCustomRenderer_async syn st jc base e e' o filename c]
  refine and_congr_left' (or_congr_left ?_)
  rw [List.mem_map, List.mem_map]
  refine exists_congr fun d' => and_congr_left fun he => ?_
  subst he
  have hcn : ∀ co, (mkCtx syn st (CheckOptions.ofCompile co) c).checkClassNames = [] := by
    intro co
    unfold Ctx.checkClassNames
    show (classRefOccs syn st c).flatMap _ = []
    rw [hcls]; rfl
  rw [mem_check_error _ _ _ hd, mem_check_error _ _ _ hd, hcn, hcn, List.append_nil, List.append_nil,
    mkCtx_async syn st base e e' o filename c]
  exact base_async _ _ ho

end

/-! ## With the option -/

section
variable {u : UInput} (c : Component) {base : List OptProp} {o : ROpt} {filename : String}

/-- The input with the option off. -/
def asyncOff (u : UInput) (base : List OptProp) (o : ROpt) (filename : String) : UInput :=
  withCo u (asyncOpts base false o filename)

/-- Every `await` of the template is in a position where async.enable.illegal-directive allows it: not
    in an expression of a `use:`, `transition:`, `in:`, `out:`, `animate:` or `bind:` directive or of
    an attachment, except inside a function, inside the argument of `$derived`, or as a whole `bind:`
    expression (which bind.early.expression rejects). -/
def AwaitsAllowed (u : UInput) (c : Component) : Prop :=
  ∀ v ∈ fragVisits (u.ctx c).st c, ∀ n ∈ v.nodes, ∀ js k, Position n js k → k ≠ .allowed →
    ∀ e ∈ (treesOf u.groups).tmpl js, ∀ p a asp, At e p (.await a asp) →
      InTemplateExpr (k == .binding) p →
        (∀ q ∈ p, ¬RuneArg (runesOf (u.ctx c)) "$derived" q) → IsBindTarget k p

/-- **conformance.profile.experimental-async**, the rules for `await`: with the option `true`, no rule
    about `await` rejects a component in runes mode exactly when its awaits are in allowed positions.
    So an `await` in any other template expression (expression tags, block heads, attribute values
    and the values of the other directives, tags, component props) is accepted. -/
theorem async_accepts (ho : asyncOn u c) (hm : (u.ctx c).mode = .runes) :
    (∀ d ∈ (compile u c).diagnostics, isAwaitDiag d = false) ↔ AwaitsAllowed u c :=
  Pkg08Async01.accepted_iff u c ho hm

/-- A component with an `await` at the top level of the instance script or of a template expression
    is in runes mode when the `runes` option is not set (sec-determinecomponentmode steps 5 and 6),
    so the hypothesis of `async_accepts` only excludes components that set `runes` to false. -/
theorem await_mode_runes (hr : effectiveRunes (u.ctx c).syn (u.ctx c).opts c ≠ some false)
    (ha : hasTopLevelAwait (u.ctx c).syn (u.ctx c).st c = true) : (u.ctx c).mode = .runes := by
  show determineMode (u.ctx c).syn (u.ctx c).st (u.ctx c).opts c = .runes
  unfold determineMode
  cases h : effectiveRunes (u.ctx c).syn (u.ctx c).opts c with
  | none => simp [ha]
  | some b => cases b with
    | true => rfl
    | false => exact absurd h hr

/-- **conformance.profile.experimental-async**: with the option `true` a component in runes mode is
    accepted if and only if its awaits are in allowed positions, no snippet refers to a const tag that
    snippet.props.const-reference-async forbids, and every error of the same component without the
    option is `experimental_async`. So `experimental_async` is the only thing that the option takes
    away, and a component that is rejected without it for its awaits only is accepted with it.
    (`hcls`: `checkAll_async`.) -/
theorem async_accepted_iff (hu : u.compileOptions = asyncOpts base true o filename)
    (hm : (u.ctx c).mode = .runes)
    (hcls : classRefOccs (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static) c = []) :
    Accepted u c ↔ AwaitsAllowed u c ∧
      (∀ s, (⟨.new .const_tag_invalid_reference, s⟩ : UDiag) ∉ (compile u c).diagnostics) ∧
      ∀ d ∈ (compile (asyncOff u base o filename) c).diagnostics, d.severity = .error →
        d.code = .base .experimental_async := by
  have hoff : (CheckOptions.ofCompile (asyncOpts base false o filename)).experimentalAsync = false := by
    unfold CheckOptions.ofCompile
    dsimp only
    rw [get_async]
  have hon : asyncOn u c := by
    unfold asyncOn asyncOption
    rw [hu, get_async]
  have hctx : (asyncOff u base o filename).ctx c = asyncCtx (u.ctx c)
      (CheckOptions.ofCompile (asyncOpts base false o filename)).experimentalAsync := by
    unfold asyncOff withCo UInput.ctx
    dsimp only
    rw [hu]
    exact mkCtx_async _ _ _ _ _ _ _ _
  have hoffA : asyncOption (asyncOff u base o filename).compileOptions = false := by
    unfold asyncOption asyncOff withCo
    dsimp only
    rw [get_async]
  have he : Es.componentDiags ((asyncOff u base o filename).ctx c) u.groups =
      Es.componentDiags (u.ctx c) u.groups := by
    rw [hctx]
    have hr : ∀ bd, (asyncCtx (u.ctx c) (CheckOptions.ofCompile (asyncOpts base false o
        filename)).experimentalAsync).reassigned bd = (u.ctx c).reassigned bd :=
      reassigned_congr _ _ rfl rfl rfl
    generalize (CheckOptions.ofCompile (asyncOpts base false o filename)).experimentalAsync = b at hr
    have h1 : Es.reassignedIn (asyncCtx (u.ctx c) b) = Es.reassignedIn (u.ctx c) := by
      funext p A d
      unfold Es.reassignedIn
      simp only [hr]
      rfl
    have h2 : Es.declTagDiags (asyncCtx (u.ctx c) b) = Es.declTagDiags (u.ctx c) := by
      funext A
      unfold Es.declTagDiags
      simp only [hr]
      rfl
    unfold Es.componentDiags
    rw [h1, h2]
    rfl
  have ht : tagInvalidSpans u.side.uni ((asyncOff u base o filename).ctx c) =
      tagInvalidSpans u.side.uni (u.ctx c) := by rw [hctx]; rfl
  have hsev : ∀ {s : Span}, (⟨.new .const_tag_invalid_reference, s⟩ : UDiag).severity = .error := rfl
  rw [accepted_iff_no_error]
  constructor
  · intro h
    refine ⟨(async_accepts c hon hm).mp fun d hd => ?_, fun s hs => h _ hs hsev, fun d hd hde => ?_⟩
    · cases hw : isAwaitDiag d with
      | false => rfl
      | true => exact absurd (awaitDiags_error ((checkAsync_await u c d hw).mp hd)).1 (h d hd)
    · rcases (mem_compile_error _ c hde).mp hd with ⟨x, hx, rfl, hw⟩ | hr
      · refine absurd hde (h _ ((mem_compile_error u c hde).mpr (.inl ⟨x, ?_, rfl, hw⟩)))
        rw [hu]
        exact (checkAll_async _ _ _ base true false o filename c _ hcls
          (by rw [← UDiag.severity_ofX]; exact hde) hw).mpr hx
      · rcases hr with ⟨hr, hw⟩ | hr
        · rcases hr with ⟨x, hx, hxd⟩ | ⟨s, hs, _⟩ | hr
          · refine absurd hde (h _ ((mem_compile_error u c hde).mpr (.inr (.inl ⟨.inl ⟨x, ?_, hxd⟩, hw⟩))))
            rw [← he]; exact hx
          · unfold Rows.constRefSpans asyncOff withCo at hs
            dsimp only at hs
            rw [hoff] at hs
            cases hs
          · refine absurd hde (h _ ((mem_compile_error u c hde).mpr (.inr (.inl ⟨.inr (.inr ?_), hw⟩))))
            rw [← ht]; exact hr
        · rw [hoffA] at hr
          unfold awaitDiags at hr
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr
          rfl
  · rintro ⟨h1, h2, h3⟩ d hd hde
    have hw := (async_accepts c hon hm).mpr h1 d hd
    have hne : d.code ≠ .base .experimental_async := by
      intro hc
      have : isAwaitDiag d = true := by unfold isAwaitDiag; rw [hc]; rfl
      rw [hw] at this; cases this
    rcases (mem_compile_error _ c hde).mp hd with ⟨x, hx, rfl, _⟩ | ⟨hr, _⟩ | hr
    · refine hne (h3 _ ((mem_compile_error _ c hde).mpr (.inl ⟨x, ?_, rfl, hw⟩)) hde)
      rw [hu] at hx
      exact (checkAll_async _ _ _ base true false o filename c _ hcls
        (by rw [← UDiag.severity_ofX]; exact hde) hw).mp hx
    · rcases hr with ⟨x, hx, hxd⟩ | ⟨s, _, rfl⟩ | hr
      · refine hne (h3 _ ((mem_compile_error _ c hde).mpr (.inr (.inl ⟨.inl ⟨x, ?_, hxd⟩, hw⟩))) hde)
        rw [← he] at hx; exact hx
      · exact h2 s hd
      · refine hne (h3 _ ((mem_compile_error _ c hde).mpr (.inr (.inl ⟨.inr (.inr ?_), hw⟩))) hde)
        rw [← ht] at hr; exact hr
    · have := (awaitDiags_error hr).2
      rw [hw] at this; cases this

end

end SvelteElements.Pkg00Front07
