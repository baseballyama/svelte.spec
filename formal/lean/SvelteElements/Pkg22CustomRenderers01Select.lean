/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-01": ComponentRendererModule on the
  abstract syntax of components (sec-componentrenderermodule).

  * `ROpt` is the value of `experimental.customRenderer` for a whole project: a value, or a function,
    which the compiler calls with a record `{ filename }` for one component at a time.
    `compileOptions` is the compile options object of one component, as `SvelteStatic.checkAll` reads
    it.
  * `rendererModuleOf` is ComponentRendererModule: the calls of the function that it makes, and the
    renderer module (or the error).
  * `isCustomRenderer_eq`, `a11y_rendererModule_eq` and `full_componentRendererModule_eq` prove that
    the three models that decided the renderer separately (the rules of `checkAll`, the accessibility
    checks, and `SvelteElements.Full`) agree with it.
  * `checkAll_same_module` proves that nothing else of the option matters to the compiler: two
    accepted options that give the component the same renderer module (or two DOM outcomes) give the
    same diagnostics.
-/
import SvelteStatic
import SvelteElements.Full.Select

namespace SvelteElements.Pkg22CustomRenderers01

set_option linter.unusedSimpArgs false

open SvelteCore SvelteStatic
open SvelteStatic.A11y (RendererModule)

/-! ## The option and the compile options of a component -/

/-- The value of the `experimental.customRenderer` compile option of a project
    (sec-custom-renderer-option): a value that is not a function (undefined when the option is
    absent), or a function, by what it returns for each argument. -/
inductive ROpt where
  | value (v : OptValue)
  | fn (f : OptValue → OptValue)

/-- The argument with which the compiler calls a function option (renderer.select.function): an
    object whose `filename` property is the `filename` compile option. -/
def callArg (filename : String) : OptValue := .object [⟨"filename", .string filename⟩]

/-- The option as `SvelteStatic.OptValue` represents it for the component `filename`: a function
    with what it returns for this component (sec-evaluatefunctionoption). -/
def ROpt.at (o : ROpt) (filename : String) : OptValue :=
  match o with
  | .value v => v
  | .fn f => .function (f (callArg filename))

/-- The compile options object of the component `filename` (sec-compile-options): `experimental`
    with `customRenderer` and `async`, `filename`, and the other options `base`. -/
def compileOptions (base : List OptProp) (async : OptValue) (o : ROpt) (filename : String) :
    OptValue :=
  .object (⟨"experimental", .object [⟨"customRenderer", o.at filename⟩, ⟨"async", async⟩]⟩ ::
    ⟨"filename", .string filename⟩ :: base)

/-- The attribute of `<svelte:options>` named `n` (sec-svelte-options), as `XCtx.optionsAttr`. -/
def optAttr (c : Component) (n : String) : Option Attribute :=
  c.options.head?.bind (fun e => (XCtx.plainAttrs e).find? (·.name == n))

/-- The value of a `customRenderer` attribute (sec-custom-renderer-attribute): a String (a text, or
    an expression that is a string literal) or null; any other value is the compile error of
    options.element.custom-renderer-value. -/
def attrModule (syn : JsSyntax) (a : Attribute) : Except AnyCode RendererModule :=
  match a.value.chunkList with
  | [.text _ d _] => .ok (.module d)
  | [.expression e _] =>
    match syn.bareShape e with
    | .literal (.string s) => .ok (.module s)
    | .literal .null => .ok .null
    | _ => .error (.base .svelte_options_invalid_attribute_value)
  | _ => .error (.base .svelte_options_invalid_attribute_value)

/-- What a function option may return (sec-componentrenderermodule steps 7 and 8). -/
def resultModule : OptValue → Except AnyCode RendererModule
  | .string s => .ok (.module s)
  | .null => .ok .null
  | _ => .error (.ext .options_invalid_value)

/-- ComponentRendererModule(component, options) (sec-componentrenderermodule), after the validation
    of the option (options.compile.custom-renderer-value): the arguments of the calls of the
    function option, and the renderer module or the compile error. Without the option, a
    `customRenderer` attribute is an error (options.element.custom-renderer-disabled). -/
def rendererModuleOf (syn : JsSyntax) (o : ROpt) (filename : String) (c : Component) :
    List OptValue × Except AnyCode RendererModule :=
  let v := o.at filename
  if !v.isDefined then
    match optAttr c "customRenderer" with
    | some _ => ([], .error (.ext .svelte_options_customrenderer_disabled))
    | none => ([], .ok .unset)
  else if !Options.accepts .customRenderer v then ([], .error (.ext .options_invalid_value))
  else match optAttr c "customRenderer" with
    | some a => ([], attrModule syn a)
    | none => match v with
      | .bool _ => ([], .ok .null)
      | .string s => ([], .ok (.module s))
      | .function r => ([callArg filename], resultModule r)
      | _ => ([], .error (.ext .options_invalid_value))

/-- Whether a renderer module is one of a custom renderer component (sec-custom-renderers-terms). -/
def isCustom : RendererModule → Bool
  | .module _ => true
  | _ => false

/-! ## Reading the compile options -/

section options
variable (base : List OptProp) (async : OptValue) (o : ROpt) (filename : String)

theorem get_experimental : (compileOptions base async o filename).get "experimental" =
    .object [⟨"customRenderer", o.at filename⟩, ⟨"async", async⟩] := by
  simp [compileOptions, OptValue.get]

theorem get_customRenderer :
    ((compileOptions base async o filename).get "experimental").get "customRenderer" =
      o.at filename := by
  rw [get_experimental]; simp [OptValue.get]

theorem get_async :
    ((compileOptions base async o filename).get "experimental").get "async" = async := by
  rw [get_experimental]; simp [OptValue.get]

/-- The other options do not depend on `experimental.customRenderer`. -/
theorem get_other (o' : ROpt) (k : String) (hk : k ≠ "experimental") :
    (compileOptions base async o filename).get k = (compileOptions base async o' filename).get k := by
  have : ("experimental" == k) = false := by simpa using fun h => hk h.symm
  simp [compileOptions, OptValue.get, this]

/-- `CheckOptions.ofCompile` does not read `experimental.customRenderer`. -/
theorem ofCompile_eq (o' : ROpt) : CheckOptions.ofCompile (compileOptions base async o filename) =
    CheckOptions.ofCompile (compileOptions base async o' filename) := by
  unfold CheckOptions.ofCompile
  rw [get_other base async o filename o' "runes" (by decide),
    get_other base async o filename o' "customElement" (by decide), get_async, get_async]

end options

/-- The context in which `checkAll` runs its rules. -/
def ctxOf (syn : JsSyntax) (st : JsStatic) (jc : JsCodes) (co : OptValue) (c : Component) : XCtx :=
  ⟨mkCtx syn st (CheckOptions.ofCompile co) c, jc, co⟩

theorem ctxOf_optionsAttr (syn : JsSyntax) (st : JsStatic) (jc : JsCodes) (co : OptValue)
    (c : Component) (n : String) : (ctxOf syn st jc co c).optionsAttr n = optAttr c n := rfl

/-! ## Validation -/

/-- A fold in `Except` over rows that returns a value has a value for every row. -/
theorem foldlM_ok {ε α β : Type} (f : β → Except ε (List α)) :
    ∀ (l : List β) (acc ws : List α),
      l.foldlM (fun acc b => do let w ← f b; pure (acc ++ w)) acc = .ok ws →
      ∀ b ∈ l, ∃ w, f b = .ok w
  | [], _, _, _, b, hb => by simp at hb
  | x :: xs, acc, ws, h, b, hb => by
    simp only [List.foldlM_cons] at h
    cases hx : f x with
    | error e => rw [hx] at h; cases h
    | ok w =>
      rw [hx] at h
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨w, hx⟩
      · exact foldlM_ok f xs (acc ++ w) ws h b hb

/-- options.compile.custom-renderer-value: compile options that ValidateCompileOptions accepts have
    an accepted `experimental.customRenderer`, or none. -/
theorem validate_accepts (base : List OptProp) (async : OptValue) (o : ROpt) (filename : String)
    (ws : List AnyCode) (h : Options.validate (compileOptions base async o filename) = .ok ws)
    (hd : (o.at filename).isDefined = true) :
    Options.accepts .customRenderer (o.at filename) = true := by
  have hx := get_experimental base async o filename
  unfold Options.validate at h
  simp only [compileOptions] at h hx
  split at h
  · cases h
  · simp only [bind, Except.bind] at h
    split at h
    · cases h
    · rename_i v hv
      have hrow := foldlM_ok (fun (p : String × Options.Accept) =>
        Options.checkValue p.2 ((compileOptions base async o filename).get p.1)) Options.topRows [] v hv
        ("experimental", .experimental) (by simp [Options.topRows])
      obtain ⟨w, hw⟩ := hrow
      simp only [get_experimental, Options.checkValue, OptValue.isDefined, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, Options.validateFlat] at hw
      split at hw
      · cases hw
      · split at hw
        · cases hw
        · rename_i hn
          cases ha : Options.accepts .customRenderer (o.at filename) with
          | true => rfl
          | false =>
            refine absurd (List.any_eq_true.mpr
              ⟨("customRenderer", .customRenderer), by simp [Options.experimentalRows], ?_⟩) hn
            have hg : (OptValue.object [⟨"customRenderer", o.at filename⟩, ⟨"async", async⟩]).get
                "customRenderer" = o.at filename := by simp [OptValue.get]
            show ((OptValue.get _ "customRenderer").isDefined &&
              !Options.accepts .customRenderer (OptValue.get _ "customRenderer")) = true
            rw [hg, hd, ha]
            rfl

/-- Whether the option is accepted for the component (options.compile.custom-renderer-value): it is
    undefined, `true`, a String that is not a relative path, or a function. -/
def Accepted (v : OptValue) : Prop := v.isDefined = false ∨ Options.accepts .customRenderer v = true

theorem validateFlat_experimental (async v v' : OptValue) (h : Accepted v) (h' : Accepted v') :
    Options.validateFlat Options.experimentalRows (.object [⟨"customRenderer", v⟩, ⟨"async", async⟩]) =
      Options.validateFlat Options.experimentalRows
        (.object [⟨"customRenderer", v'⟩, ⟨"async", async⟩]) := by
  have key : ∀ w, Accepted w →
      (Options.experimentalRows.any fun (k, a) =>
        ((OptValue.object [⟨"customRenderer", w⟩, ⟨"async", async⟩]).get k).isDefined &&
          !Options.accepts a ((OptValue.object [⟨"customRenderer", w⟩, ⟨"async", async⟩]).get k)) =
      (async.isDefined && !Options.accepts .bool async) := by
    intro w hw
    have : (w.isDefined && !Options.accepts .customRenderer w) = false := by
      rcases hw with hw | hw <;> simp [hw]
    simp [Options.experimentalRows, OptValue.get, this]
  simp only [Options.validateFlat, key v h, key v' h', List.any_cons, List.any_nil]

/-- ValidateCompileOptions reads an options object through its keys, its rows and the removed
    option names (sec-validatecompileoptions). -/
theorem validate_object_congr (ps ps' : List OptProp) (hk : ps.map (·.key) = ps'.map (·.key))
    (hf : Options.topRows.foldlM (m := Except XCode) (fun acc (k, a) => do
        let w ← Options.checkValue a ((OptValue.object ps).get k)
        pure (acc ++ w)) [] =
      Options.topRows.foldlM (m := Except XCode) (fun acc (k, a) => do
        let w ← Options.checkValue a ((OptValue.object ps').get k)
        pure (acc ++ w)) [])
    (hrem : (Options.removedErrors.any fun k => ((OptValue.object ps).get k).isDefined) =
      (Options.removedErrors.any fun k => ((OptValue.object ps').get k).isDefined))
    (hrw : (Options.removedWarnings.filterMap fun (k, c) =>
        if ((OptValue.object ps).get k).isDefined then some (AnyCode.ext c) else none) =
      (Options.removedWarnings.filterMap fun (k, c) =>
        if ((OptValue.object ps').get k).isDefined then some (AnyCode.ext c) else none))
    (how : Options.otherWarnings (.object ps) = Options.otherWarnings (.object ps')) :
    Options.validate (.object ps) = Options.validate (.object ps') := by
  have hany : ∀ g : String → Bool, ps.any (fun p => g p.key) = ps'.any (fun p => g p.key) := by
    intro g
    have h1 := List.any_map (f := OptProp.key) (l := ps) (p := g)
    have h2 := List.any_map (f := OptProp.key) (l := ps') (p := g)
    rw [show (fun p : OptProp => g p.key) = g ∘ OptProp.key from rfl, ← h1, ← h2, hk]
  have hkey := hany (fun k => !(Options.topRows.any (·.1 == k)) && !Options.removedErrors.contains k &&
        !(Options.removedWarnings.any (·.1 == k)) && !Options.prototypeNames.contains k)
  unfold Options.validate
  simp only [hkey, hf, hrem, hrw, how]

/-- Two accepted values of `experimental.customRenderer` are validated alike. -/
theorem validate_congr (base : List OptProp) (async : OptValue) (o o' : ROpt) (filename : String)
    (h : Accepted (o.at filename)) (h' : Accepted (o'.at filename)) :
    Options.validate (compileOptions base async o filename) =
      Options.validate (compileOptions base async o' filename) := by
  have hother := get_other base async o filename o'
  have hrow : ∀ (k : String) (a : Options.Accept), (k = "experimental" → a = .experimental) →
      Options.checkValue a ((compileOptions base async o filename).get k) =
        Options.checkValue a ((compileOptions base async o' filename).get k) := by
    intro k a hk
    by_cases he : k = "experimental"
    · subst he
      rw [hk rfl, get_experimental, get_experimental]
      simp only [Options.checkValue, OptValue.isDefined, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte]
      exact validateFlat_experimental async _ _ h h'
    · rw [hother k he]
  have hfold : ∀ (l : List (String × Options.Accept)),
      (∀ p ∈ l, p.1 = "experimental" → p.2 = .experimental) → ∀ acc : List AnyCode,
      l.foldlM (m := Except XCode) (fun acc (k, a) => do
        let w ← Options.checkValue a ((compileOptions base async o filename).get k)
        pure (acc ++ w)) acc =
      l.foldlM (m := Except XCode) (fun acc (k, a) => do
        let w ← Options.checkValue a ((compileOptions base async o' filename).get k)
        pure (acc ++ w)) acc := by
    intro l
    induction l with
    | nil => intro _ acc; rfl
    | cons p l ih =>
      intro hl acc
      simp only [List.foldlM_cons]
      rw [hrow p.1 p.2 (hl p (by simp))]
      congr 1
      funext w
      exact ih (fun q hq => hl q (by simp [hq])) w
  have hrem : (Options.removedErrors.any fun k =>
      ((compileOptions base async o filename).get k).isDefined) =
      (Options.removedErrors.any fun k =>
      ((compileOptions base async o' filename).get k).isDefined) := by
    simp only [Options.removedErrors, List.any_cons, List.any_nil]
    rw [hother "legacy" (by decide), hother "format" (by decide), hother "tag" (by decide),
      hother "sveltePath" (by decide), hother "errorMode" (by decide),
      hother "varsReport" (by decide)]
  have hrw : (Options.removedWarnings.filterMap fun (k, c) =>
      if ((compileOptions base async o filename).get k).isDefined then some (AnyCode.ext c) else none) =
      (Options.removedWarnings.filterMap fun (k, c) =>
      if ((compileOptions base async o' filename).get k).isDefined then some (AnyCode.ext c) else none) := by
    simp only [Options.removedWarnings, List.filterMap_cons, List.filterMap_nil]
    rw [hother "loopGuardTimeout" (by decide), hother "enableSourcemap" (by decide),
      hother "hydratable" (by decide)]
  have how : Options.otherWarnings (compileOptions base async o filename) =
      Options.otherWarnings (compileOptions base async o' filename) := by
    simp only [Options.otherWarnings]
    rw [hother "accessors" (by decide), hother "immutable" (by decide),
      hother "generate" (by decide)]
  exact validate_object_congr _ _ (by simp) (hfold Options.topRows (by decide) []) hrem hrw how

/-! ## The compiler reads the option only through ComponentRendererModule -/

section congr
variable (syn : JsSyntax) (st : JsStatic) (jc : JsCodes) (base : List OptProp) (async : OptValue)
  (o o' : ROpt) (filename : String) (c : Component)

/-- options.compile.custom-renderer-function: the diagnostic of `checkCompileOptions` about the
    result of a function option. -/
def resultDiags (o : ROpt) (filename : String) (c : Component) : List XDiagnostic :=
  if (optAttr c "customRenderer").isSome then [] else
    match o.at filename with
    | .function r => match r with
      | .string _ | .null => []
      | _ => [xdiag .options_invalid_value noSpan]
    | _ => []

/-- `XCtx.checkCompileOptions` as a function of what it reads: the attributes of the component, the
    validation, `css`, `customElement` and the diagnostics of the result of a function option. -/
def compileOptionsDiags (c : Component) (val : Except XCode (List AnyCode)) (css ce : OptValue)
    (cr : List XDiagnostic) : List XDiagnostic :=
  match val with
  | .error e => [xdiag e noSpan]
  | .ok ws =>
    ws.map (fun c => ⟨c, noSpan⟩) ++
      (if (optAttr c "css").isSome then [] else
        if (Options.evaluateFunction (match css with | .undefined => .string "external" | v => v)
          [.string "external", .string "injected"]).isSome then []
        else [xdiag .options_invalid_value noSpan]) ++
      (if (Options.evaluateFunction (match ce with | .undefined => .bool false | v => v)
          [.bool true, .bool false]).isSome then []
        else [xdiag .options_invalid_value noSpan]) ++
      (if (optAttr c "customRenderer").isSome then [] else cr)

/-- `checkCompileOptions` for two accepted options whose results are diagnosed alike. -/
theorem checkCompileOptions_congr (h : Accepted (o.at filename)) (h' : Accepted (o'.at filename))
    (hr : resultDiags o filename c = resultDiags o' filename c) :
    (ctxOf syn st jc (compileOptions base async o filename) c).checkCompileOptions =
      (ctxOf syn st jc (compileOptions base async o' filename) c).checkCompileOptions := by
  have key : ∀ co, (ctxOf syn st jc co c).checkCompileOptions =
      compileOptionsDiags c (Options.validate co) (co.get "css") (co.get "customElement")
        (match (co.get "experimental").get "customRenderer" with
         | .function r => match r with
           | .string _ | .null => []
           | _ => [xdiag .options_invalid_value noSpan]
         | _ => []) := fun _ => rfl
  rw [key, key, validate_congr base async o o' filename h h', get_customRenderer, get_customRenderer,
    get_other base async o filename o' "css" (by decide),
    get_other base async o filename o' "customElement" (by decide)]
  unfold resultDiags at hr
  unfold compileOptionsDiags
  rw [hr]

theorem stripParens_co (x : Ctx) (jc : JsCodes) (co co' : OptValue) (e : Js) :
    (XCtx.mk x jc co).stripParens e = (XCtx.mk x jc co').stripParens e := by
  rw [XCtx.stripParens, XCtx.stripParens]
  simp only
  split
  · rename_i i _
    split
    · exact stripParens_co x jc co co' i
    · rfl
  · rfl
termination_by e.text.length

theorem renderDiags_co (x : Ctx) (jc : JsCodes) (co co' : OptValue) (t : RenderTag) :
    (XCtx.mk x jc co).renderDiags t = (XCtx.mk x jc co').renderDiags t := by
  unfold XCtx.renderDiags
  rw [stripParens_co x jc co co']
  rfl

theorem debugDiags_co (x : Ctx) (jc : JsCodes) (co co' : OptValue) (t : DebugTag) :
    (XCtx.mk x jc co).debugDiags t = (XCtx.mk x jc co').debugDiags t := by
  unfold XCtx.debugDiags
  simp only [stripParens_co x jc co co']

/-- The rules of `checkAll` other than `checkCompileOptions` read of the option only whether the
    component is a custom renderer component and, for a component with the attribute, whether the
    option allows it: for two options that agree on both, the rules give `checkCompileOptions` and
    then the same diagnostics. -/
theorem rules_parts
    (hc : (ctxOf syn st jc (compileOptions base async o filename) c).isCustomRenderer =
      (ctxOf syn st jc (compileOptions base async o' filename) c).isCustomRenderer)
    (ht : optAttr c "customRenderer" = none ∨ (o.at filename).truthy = (o'.at filename).truthy) :
    ∃ rest, (ctxOf syn st jc (compileOptions base async o filename) c).rules =
        (ctxOf syn st jc (compileOptions base async o filename) c).checkCompileOptions ++ rest ∧
      (ctxOf syn st jc (compileOptions base async o' filename) c).rules =
        (ctxOf syn st jc (compileOptions base async o' filename) c).checkCompileOptions ++ rest := by
  have hco := ofCompile_eq base async o filename o'
  have hce : (ctxOf syn st jc (compileOptions base async o filename) c).ceOption =
      (ctxOf syn st jc (compileOptions base async o' filename) c).ceOption := by
    unfold XCtx.ceOption
    simp only [ctxOf]
    rw [get_other base async o filename o' "customElement" (by decide)]
  unfold ctxOf at hc hce ⊢
  rw [hco] at hc hce ⊢
  have h2 : (XCtx.mk (mkCtx syn st (CheckOptions.ofCompile (compileOptions base async o' filename)) c)
        jc (compileOptions base async o filename)).checkOptionsAttributes =
      (XCtx.mk (mkCtx syn st (CheckOptions.ofCompile (compileOptions base async o' filename)) c)
        jc (compileOptions base async o' filename)).checkOptionsAttributes := by
    unfold XCtx.checkOptionsAttributes
    simp only [hce, get_customRenderer]
    congr 1
    change (match optAttr c "customRenderer" with | some a => _ | none => _) =
      (match optAttr c "customRenderer" with | some a => _ | none => _)
    rcases ht with ht | ht
    · rw [ht]
    · rw [ht]
  have h3 : (XCtx.mk (mkCtx syn st (CheckOptions.ofCompile (compileOptions base async o' filename)) c)
        jc (compileOptions base async o filename)).checkCustomElementProps =
      (XCtx.mk (mkCtx syn st (CheckOptions.ofCompile (compileOptions base async o' filename)) c)
        jc (compileOptions base async o' filename)).checkCustomElementProps := by
    unfold XCtx.checkCustomElementProps XCtx.isCustomElement
    rw [hce]
    rfl
  have h4 : (XCtx.mk (mkCtx syn st (CheckOptions.ofCompile (compileOptions base async o' filename)) c)
        jc (compileOptions base async o filename)).checkTags =
      (XCtx.mk (mkCtx syn st (CheckOptions.ofCompile (compileOptions base async o' filename)) c)
        jc (compileOptions base async o' filename)).checkTags := by
    unfold XCtx.checkTags
    rw [hc]
    have hrd := fun t => renderDiags_co (mkCtx syn st
      (CheckOptions.ofCompile (compileOptions base async o' filename)) c) jc
      (compileOptions base async o filename) (compileOptions base async o' filename) t
    have hdd := fun t => debugDiags_co (mkCtx syn st
      (CheckOptions.ofCompile (compileOptions base async o' filename)) c) jc
      (compileOptions base async o filename) (compileOptions base async o' filename) t
    simp only [hrd, hdd]
    rfl
  have h5 : (XCtx.mk (mkCtx syn st (CheckOptions.ofCompile (compileOptions base async o' filename)) c)
        jc (compileOptions base async o filename)).checkCustomRenderer =
      (XCtx.mk (mkCtx syn st (CheckOptions.ofCompile (compileOptions base async o' filename)) c)
        jc (compileOptions base async o' filename)).checkCustomRenderer := by
    unfold XCtx.checkCustomRenderer
    rw [hc]
    rfl
  refine ⟨_, ?_, by unfold XCtx.rules; simp only [List.append_assoc]; rfl⟩
  unfold XCtx.rules
  rw [h2, h3, h4, h5]
  simp only [List.append_assoc]
  rfl

/-- **What `checkAll` reads of the option** (sec-annex-d-static-codes): two accepted options for
    which the component is, or is not, a custom renderer component alike, whose results are
    diagnosed alike and which allow the attribute alike, give the same diagnostics. -/
theorem checkAll_congr (filtered : List String) (h : Accepted (o.at filename))
    (h' : Accepted (o'.at filename)) (hr : resultDiags o filename c = resultDiags o' filename c)
    (hc : (ctxOf syn st jc (compileOptions base async o filename) c).isCustomRenderer =
      (ctxOf syn st jc (compileOptions base async o' filename) c).isCustomRenderer)
    (ht : optAttr c "customRenderer" = none ∨ (o.at filename).truthy = (o'.at filename).truthy) :
    checkAll syn st jc (compileOptions base async o filename) filtered c =
      checkAll syn st jc (compileOptions base async o' filename) filtered c := by
  have hco := ofCompile_eq base async o filename o'
  have h1 := checkCompileOptions_congr syn st jc base async o o' filename c h h' hr
  obtain ⟨rest, h2, h3⟩ := rules_parts syn st jc base async o o' filename c hc ht
  rw [h1, ← h3] at h2
  unfold ctxOf at h2 hc
  rw [hco] at h2 hc
  unfold checkAll
  simp only [hco, h2, hc]

/-- The diagnostics of a component without the attribute for a function option whose result is not a
    String are those for the option `true` and, at most, `options_invalid_value`. -/
theorem checkAll_function_sub (filtered : List String) (f : OptValue → OptValue)
    (hattr : optAttr c "customRenderer" = none) (hs : ∀ s, f (callArg filename) ≠ .string s)
    {d : XDiagnostic}
    (hd : d ∈ checkAll syn st jc (compileOptions base async (.fn f) filename) filtered c) :
    d = xdiag .options_invalid_value noSpan ∨
      d ∈ checkAll syn st jc (compileOptions base async (.value (.bool true)) filename)
        filtered c := by
  have hco := ofCompile_eq base async (.fn f) filename (.value (.bool true))
  have hf : (ctxOf syn st jc (compileOptions base async (.fn f) filename) c).isCustomRenderer =
      false := by
    unfold XCtx.isCustomRenderer
    rw [ctxOf_optionsAttr, hattr]
    simp only [ctxOf, get_customRenderer, ROpt.at, OptValue.isDefined, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    cases hv : f (callArg filename) with
    | string s => exact absurd hv (hs s)
    | _ => rfl
  have ht : (ctxOf syn st jc (compileOptions base async (.value (.bool true)) filename)
      c).isCustomRenderer = false := by
    unfold XCtx.isCustomRenderer
    rw [ctxOf_optionsAttr, hattr]
    simp only [ctxOf, get_customRenderer, ROpt.at, OptValue.isDefined, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
  obtain ⟨rest, h2, h3⟩ := rules_parts syn st jc base async (.fn f) (.value (.bool true)) filename c
    (hf.trans ht.symm) (.inl hattr)
  have key : ∀ co, (ctxOf syn st jc co c).checkCompileOptions =
      compileOptionsDiags c (Options.validate co) (co.get "css") (co.get "customElement")
        (match (co.get "experimental").get "customRenderer" with
         | .function r => match r with
           | .string _ | .null => []
           | _ => [xdiag .options_invalid_value noSpan]
         | _ => []) := fun _ => rfl
  have h1 : ∀ d ∈ (ctxOf syn st jc (compileOptions base async (.fn f) filename)
        c).checkCompileOptions,
      d = xdiag .options_invalid_value noSpan ∨
        d ∈ (ctxOf syn st jc (compileOptions base async (.value (.bool true)) filename)
          c).checkCompileOptions := by
    intro d hd
    rw [key, validate_congr base async (.fn f) (.value (.bool true)) filename
      (.inr rfl) (.inr rfl), get_customRenderer,
      get_other base async (.fn f) filename (.value (.bool true)) "css" (by decide),
      get_other base async (.fn f) filename (.value (.bool true)) "customElement" (by decide)] at hd
    rw [key, get_customRenderer]
    unfold compileOptionsDiags at hd ⊢
    split at hd
    · exact .inr hd
    · rcases List.mem_append.mp hd with hd | hd
      · exact .inr (List.mem_append.mpr (.inl hd))
      · left
        simp only [hattr, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, ROpt.at] at hd
        split at hd
        · cases hd
        · cases hd
        · simpa using hd
  have hr : ∀ d ∈ (ctxOf syn st jc (compileOptions base async (.fn f) filename) c).rules,
      d = xdiag .options_invalid_value noSpan ∨
        d ∈ (ctxOf syn st jc (compileOptions base async (.value (.bool true)) filename)
          c).rules := by
    intro d hd
    rw [h2] at hd
    rw [h3]
    rcases List.mem_append.mp hd with hd | hd
    · rcases h1 d hd with h | h
      · exact .inl h
      · exact .inr (List.mem_append.mpr (.inl h))
    · exact .inr (List.mem_append.mpr (.inr hd))
  unfold ctxOf at hf ht hr
  rw [hco] at hf hr
  unfold checkAll at hd ⊢
  simp only [hco, hf, ht, Bool.false_eq_true, ↓reduceIte, List.mem_filter, List.mem_append] at hd ⊢
  obtain ⟨hd | ⟨hd, hk⟩, hw⟩ := hd
  · exact .inr ⟨.inl hd, hw⟩
  · rcases hr d hd with h | h
    · exact .inl h
    · exact .inr ⟨.inr ⟨h, hk⟩, hw⟩

end congr

/-! ## The three models of ComponentRendererModule agree -/

section agree
variable (syn : JsSyntax) (st : JsStatic) (jc : JsCodes) (base : List OptProp) (async : OptValue)
  (o : ROpt) (filename : String) (c : Component)

/-- When ComponentRendererModule returns a renderer module, the option is accepted. -/
theorem accepted_of_ok {m : RendererModule} (h : (rendererModuleOf syn o filename c).2 = .ok m) :
    Accepted (o.at filename) := by
  unfold rendererModuleOf at h
  unfold Accepted
  cases hd : (o.at filename).isDefined with
  | false => exact .inl rfl
  | true =>
    cases ha : Options.accepts .customRenderer (o.at filename) with
    | true => exact .inr rfl
    | false => simp [hd, ha] at h

/-- An accepted, defined option is `true`, a String or a function. -/
theorem accepted_cases (v : OptValue) (hd : v.isDefined = true) (h : Accepted v) :
    v = .bool true ∨ (∃ s, v = .string s) ∨ ∃ r, v = .function r := by
  rcases h with h | h
  · rw [hd] at h; cases h
  · cases v with
    | bool b => cases b <;> simp_all [Options.accepts]
    | string s => exact .inr (.inl ⟨s, rfl⟩)
    | function r => exact .inr (.inr ⟨r, rfl⟩)
    | _ => simp [Options.accepts] at h

/-- `attrModule` and StaticOptionValue read a valid value alike (sec-staticoptionvalue). -/
theorem attrModule_static (x : Ctx) (a : Attribute) {m : RendererModule}
    (h : attrModule x.syn a = .ok m) :
    x.staticOptionValue a.value = (match m with | .module s => .str s | _ => .nullLit) := by
  unfold attrModule at h
  unfold Ctx.staticOptionValue
  split at h
  · cases h; rename_i hc; simp [hc]
  · rename_i e sp hc
    simp only [hc]
    split at h <;> cases h <;> (rename_i he; simp [he])
  · cases h

/-- **`XCtx.isCustomRenderer` is ComponentRendererModule returning a String**
    (sec-custom-renderers-terms): the rules of `checkAll` treat a component as a custom renderer
    component exactly when `rendererModuleOf` gives it a renderer module. -/
theorem isCustomRenderer_eq {m : RendererModule}
    (h : (rendererModuleOf syn o filename c).2 = .ok m) :
    (ctxOf syn st jc (compileOptions base async o filename) c).isCustomRenderer = isCustom m := by
  have hacc := accepted_of_ok syn o filename c h
  unfold XCtx.isCustomRenderer
  rw [ctxOf_optionsAttr]
  simp only [ctxOf, get_customRenderer]
  unfold rendererModuleOf at h
  cases hd : (o.at filename).isDefined with
  | false =>
    simp only [hd, Bool.not_false, ↓reduceIte] at h ⊢
    split at h <;> cases h
    rfl
  | true =>
    have ha : Options.accepts .customRenderer (o.at filename) = true := by
      rcases hacc with h' | h'
      · rw [hd] at h'; cases h'
      · exact h'
    simp only [hd, ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases hattr : optAttr c "customRenderer" with
    | some a =>
      simp only [hattr] at h ⊢
      have := attrModule_static (mkCtx syn st (CheckOptions.ofCompile
        (compileOptions base async o filename)) c) a h
      rw [this]
      cases m <;> rfl
    | none =>
      simp only [hattr] at h ⊢
      rcases accepted_cases _ hd hacc with hv | ⟨s, hv⟩ | ⟨r, hv⟩
      · simp only [hv] at h ⊢; cases h; rfl
      · simp only [hv] at h ⊢; cases h; rfl
      · simp only [hv] at h ⊢
        unfold resultModule at h
        split at h <;> cases h <;> rfl

/-- The option as the accessibility checks take it (`SvelteStatic.A11y.RendererOption`). -/
def a11yOption : OptValue → A11y.RendererOption
  | .undefined => .unset
  | .string s => .module s
  | .function (.string s) => .function (some s)
  | .function _ => .function none
  | _ => .true_

theorem findSome_attr (n : String) : ∀ l : List AttrItem,
    l.findSome? (fun | .attribute a => if a.name == n then some a else none | _ => none) =
      (l.filterMap (fun | .attribute a => some a | _ => none)).find? (·.name == n)
  | [] => rfl
  | .attribute a :: l => by
    simp only [List.findSome?_cons, List.filterMap_cons, List.find?_cons]
    cases h : a.name == n with
    | true => simp
    | false => simpa using findSome_attr n l
  | .spread _ _ :: l => by
    simpa only [List.findSome?_cons, List.filterMap_cons] using findSome_attr n l
  | .directive _ :: l => by
    simpa only [List.findSome?_cons, List.filterMap_cons] using findSome_attr n l
  | .attach _ _ :: l => by
    simpa only [List.findSome?_cons, List.filterMap_cons] using findSome_attr n l

/-- **`SvelteStatic.A11y.rendererModule` is ComponentRendererModule** (a11y.scope.custom-renderer)
    for a component with at most one `<svelte:options>` (more are a syntax error,
    options.element.duplicate). -/
theorem a11y_rendererModule_eq {m : RendererModule} (hone : c.options.length ≤ 1)
    (h : (rendererModuleOf syn o filename c).2 = .ok m) :
    A11y.rendererModule syn (a11yOption (o.at filename)) c = m := by
  have hacc := accepted_of_ok syn o filename c h
  have hattr : c.options.findSome? (fun e => e.attributes.findSome? (fun
      | .attribute a => if a.name == "customRenderer" then some a else none
      | _ => none)) = optAttr c "customRenderer" := by
    unfold optAttr XCtx.plainAttrs
    match hc : c.options, hone with
    | [], _ => rfl
    | [e], _ =>
      simp only [List.findSome?_cons, List.findSome?_nil, List.head?_cons, Option.bind_some]
      rw [findSome_attr]
      generalize List.find? _ (List.filterMap _ e.attributes) = z
      cases z <;> rfl
  unfold rendererModuleOf at h
  cases hd : (o.at filename).isDefined with
  | false =>
    have hu : o.at filename = .undefined := by
      cases hv : o.at filename <;> simp_all [OptValue.isDefined]
    simp only [hd, Bool.not_false, ↓reduceIte] at h
    split at h <;> cases h
    simp [hu, a11yOption, A11y.rendererModule]
  | true =>
    have ha : Options.accepts .customRenderer (o.at filename) = true := by
      rcases hacc with h' | h'
      · rw [hd] at h'; cases h'
      · exact h'
    simp only [hd, ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    have hne : a11yOption (o.at filename) ≠ .unset := by
      rcases accepted_cases _ hd hacc with hv | ⟨s, hv⟩ | ⟨r, hv⟩
      · simp [hv, a11yOption]
      · simp [hv, a11yOption]
      · rw [hv]; cases r <;> simp [a11yOption]
    have hstep : ∀ O : A11y.RendererOption, O ≠ .unset → A11y.rendererModule syn O c =
        (match optAttr c "customRenderer" with
         | some a => (match a.value.chunkList with
           | [.text _ d _] => .module d
           | [.expression e _] => (match syn.bareShape e with
             | .literal (.string s) => .module s
             | _ => .null)
           | _ => .null)
         | none => (match O with
           | .module s => .module s
           | .function (some s) => .module s
           | _ => .null)) := by
      intro O hO
      cases O with
      | unset => exact absurd rfl hO
      | _ => rw [← hattr]; rfl
    rw [hstep _ hne]
    cases hat : optAttr c "customRenderer" with
    | some a =>
      simp only [hat] at h ⊢
      unfold attrModule at h
      split at h
      · cases h; rename_i hc; simp [hc]
      · rename_i e sp hc
        split at h <;> cases h <;> (rename_i he; simp [hc, he])
      · cases h
    | none =>
      simp only [hat] at h ⊢
      rcases accepted_cases _ hd hacc with hv | ⟨s, hv⟩ | ⟨r, hv⟩
      · simp only [hv] at h ⊢; cases h; rfl
      · simp only [hv] at h ⊢; cases h; rfl
      · simp only [hv] at h ⊢
        unfold resultModule at h
        split at h <;> cases h <;> rfl

/-- The option as `SvelteElements.Full` takes it. -/
def fullOption : ROpt → Full.RendererOption
  | .value .undefined => .absent
  | .value (.bool true) => .tru
  | .value (.bool false) => .fls
  | .value (.string s) => .str s
  | .value _ => .other
  | .fn f => .fn fun n => match f (callArg n) with
    | .string s => .str s
    | .null => .null
    | _ => .other

/-- The attribute as `SvelteElements.Full` takes it; an invalid value has no counterpart there. -/
def fullAttr (syn : JsSyntax) : Option Attribute → Option Full.RendererAttr
  | none => some .absent
  | some a => match attrModule syn a with
    | .ok (.module s) => some (.str s)
    | .ok _ => some .null
    | .error _ => none

/-- The renderer module as `SvelteElements.Full` names it. -/
def fullModule : RendererModule → Full.RendererModule
  | .unset => .unset
  | .null => .dom
  | .module s => .module s

/-- **`SvelteElements.Full.componentRendererModule` is ComponentRendererModule**: for an option that
    is not a value containing a function (a function is `ROpt.fn`) and an attribute with a valid
    value, both return the same renderer module, or both fail. -/
theorem full_componentRendererModule_eq (hfn : ∀ r, o ≠ .value (.function r)) {a : Full.RendererAttr}
    (ha : fullAttr syn (optAttr c "customRenderer") = some a) :
    (Full.componentRendererModule (fullOption o) a filename).toOption =
      ((rendererModuleOf syn o filename c).2.toOption).map fullModule := by
  have hrel : ∀ s, Full.isRelative s = Options.isRelativePath s := fun _ => rfl
  unfold rendererModuleOf
  cases hattr : optAttr c "customRenderer" with
  | none =>
    simp only [hattr, fullAttr, Option.some.injEq] at ha
    subst ha
    cases o with
    | value v =>
      cases v with
      | bool b => cases b <;> rfl
      | string s =>
        cases hb : Options.isRelativePath s <;>
          simp [ROpt.at, OptValue.isDefined, Options.accepts, fullOption,
            Full.componentRendererModule, Full.validOption, hrel, hb, fullModule, Except.toOption]
      | function r => exact absurd rfl (hfn r)
      | _ => rfl
    | fn f =>
      simp only [ROpt.at, OptValue.isDefined, Options.accepts, fullOption,
        Full.componentRendererModule, Full.validOption]
      cases f (callArg filename) <;> rfl
  | some at' =>
    simp only [hattr, fullAttr] at ha
    have hm : ∃ m, attrModule syn at' = .ok m ∧
        a = (match m with | .module s => .str s | _ => .null) ∧ m ≠ .unset := by
      cases hmm : attrModule syn at' with
      | error e => simp [hmm] at ha
      | ok m =>
        refine ⟨m, rfl, ?_, ?_⟩
        · simp only [hmm] at ha
          cases m <;> simp_all
        · rintro rfl
          unfold attrModule at hmm
          split at hmm
          · cases hmm
          · split at hmm <;> cases hmm
          · cases hmm
    obtain ⟨m, hm, rfl, hu⟩ := hm
    cases o with
    | value v =>
      cases v with
      | bool b => cases b <;> cases m <;> first | contradiction |
          simp [ROpt.at, OptValue.isDefined, Options.accepts, fullOption, hm,
            Full.componentRendererModule, Full.validOption, fullModule, Except.toOption]
      | string s =>
        cases hb : Options.isRelativePath s <;> cases m <;> first | contradiction |
          simp [ROpt.at, OptValue.isDefined, Options.accepts, fullOption, hb, hm,
            Full.componentRendererModule, Full.validOption, hrel, fullModule, Except.toOption]
      | function r => exact absurd rfl (hfn r)
      | _ => cases m <;> first | contradiction |
          simp [ROpt.at, OptValue.isDefined, Options.accepts, fullOption, hm,
            Full.componentRendererModule, Full.validOption, fullModule, Except.toOption]
    | fn f =>
      cases m <;> first | contradiction |
        simp [ROpt.at, OptValue.isDefined, Options.accepts, fullOption, hm,
            Full.componentRendererModule, Full.validOption, fullModule, Except.toOption]

end agree

/-! ## The cases of the selection, in the compiler -/

section cases
variable (syn : JsSyntax) (st : JsStatic) (jc : JsCodes) (base : List OptProp) (async : OptValue)
  (o o' : ROpt) (filename : String) (filtered : List String) (c : Component)

/-- The result of a function option is diagnosed only when ComponentRendererModule fails. -/
theorem resultDiags_ok {m : RendererModule} (h : (rendererModuleOf syn o filename c).2 = .ok m) :
    resultDiags o filename c = [] := by
  unfold resultDiags
  cases hattr : optAttr c "customRenderer" with
  | some a => simp
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i r hr
      simp only [rendererModuleOf, hr, hattr, OptValue.isDefined, Options.accepts, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte] at h
      unfold resultModule at h
      split at h
      · rfl
      · rfl
      · cases h
    · rfl

/-- **Only the renderer module matters to the compiler** (sec-custom-renderer-static-semantics):
    two options that make a component without a `customRenderer` attribute a custom renderer
    component, or both a DOM component (one of them may be absent), give the same errors and
    warnings, for every component, other compile options and oracle. -/
theorem checkAll_same_module {m m' : RendererModule}
    (hattr : optAttr c "customRenderer" = none)
    (h : (rendererModuleOf syn o filename c).2 = .ok m)
    (h' : (rendererModuleOf syn o' filename c).2 = .ok m') (hm : isCustom m = isCustom m') :
    checkAll syn st jc (compileOptions base async o filename) filtered c =
      checkAll syn st jc (compileOptions base async o' filename) filtered c :=
  checkAll_congr syn st jc base async o o' filename c filtered (accepted_of_ok syn o filename c h)
    (accepted_of_ok syn o' filename c h')
    (by rw [resultDiags_ok syn o filename c h, resultDiags_ok syn o' filename c h'])
    (by rw [isCustomRenderer_eq syn st jc base async o filename c h,
          isCustomRenderer_eq syn st jc base async o' filename c h', hm])
    (.inl hattr)

/-- renderer.select.true: with the option `true`, a component without the attribute has the renderer
    module null, and no function is called. -/
theorem select_true (hattr : optAttr c "customRenderer" = none) :
    rendererModuleOf syn (.value (.bool true)) filename c = ([], .ok .null) := by
  simp [rendererModuleOf, ROpt.at, OptValue.isDefined, Options.accepts, hattr]

/-- **renderer.select.true, for the compiler**: with the option `true`, a component without the
    attribute is compiled with exactly the errors and warnings of the same component compiled without
    the option; in particular the constructs that are errors in a custom renderer component remain
    accepted. -/
theorem checkAll_true (hattr : optAttr c "customRenderer" = none) :
    checkAll syn st jc (compileOptions base async (.value (.bool true)) filename) filtered c =
      checkAll syn st jc (compileOptions base async (.value .undefined) filename) filtered c :=
  checkAll_same_module syn st jc base async _ _ filename filtered c (m := .null) (m' := .unset) hattr
    (by rw [select_true syn filename c hattr])
    (by simp [rendererModuleOf, ROpt.at, OptValue.isDefined, hattr]) rfl

/-- renderer.select.string: with a String option (not a relative path), a component without the
    attribute has that String as its renderer module. -/
theorem select_string (s : String) (hr : Options.isRelativePath s = false)
    (hattr : optAttr c "customRenderer" = none) :
    rendererModuleOf syn (.value (.string s)) filename c = ([], .ok (.module s)) := by
  simp [rendererModuleOf, ROpt.at, OptValue.isDefined, Options.accepts, hattr, hr]

/-- renderer.select.function: with a function option, for a component without the attribute the
    function is called once, with an object whose `filename` property is the `filename` compile
    option, and what it returns decides (`resultModule`: a String is the renderer module, null makes
    a DOM component, anything else is an error). -/
theorem select_function (f : OptValue → OptValue) (hattr : optAttr c "customRenderer" = none) :
    rendererModuleOf syn (.fn f) filename c =
        ([.object [⟨"filename", .string filename⟩]],
          resultModule (f (.object [⟨"filename", .string filename⟩]))) := by
  simp [rendererModuleOf, ROpt.at, OptValue.isDefined, Options.accepts, hattr, callArg]

/-- renderer.select.attribute, renderer.select.attribute-null: with any accepted option, the
    attribute decides, and a function option is not called. -/
theorem select_attribute (a : Attribute) (hd : (o.at filename).isDefined = true)
    (hacc : Accepted (o.at filename)) (hattr : optAttr c "customRenderer" = some a) :
    rendererModuleOf syn o filename c = ([], attrModule syn a) := by
  have ha : Options.accepts .customRenderer (o.at filename) = true := by
    rcases hacc with h' | h'
    · rw [hd] at h'; cases h'
    · exact h'
  simp [rendererModuleOf, hd, ha, hattr]

/-- **renderer.select.attribute, renderer.select.attribute-null, for the compiler**: with a valid
    `customRenderer` attribute, every two accepted options (`true`, a nonempty String, a function,
    whatever it returns) give the same errors and warnings. The empty String is
    implementation-defined (Annex E, sec-componentrenderermodule). -/
theorem checkAll_attribute (a : Attribute) {m : RendererModule}
    (hattr : optAttr c "customRenderer" = some a) (hm : attrModule syn a = .ok m)
    (hd : (o.at filename).truthy = true) (hacc : Accepted (o.at filename))
    (hd' : (o'.at filename).truthy = true) (hacc' : Accepted (o'.at filename)) :
    checkAll syn st jc (compileOptions base async o filename) filtered c =
      checkAll syn st jc (compileOptions base async o' filename) filtered c := by
  have def_of : ∀ v : OptValue, v.truthy = true → v.isDefined = true := by
    intro v h; cases v <;> simp_all [OptValue.truthy, OptValue.isDefined]
  have h : (rendererModuleOf syn o filename c).2 = .ok m := by
    rw [select_attribute syn o filename c a (def_of _ hd) hacc hattr, hm]
  have h' : (rendererModuleOf syn o' filename c).2 = .ok m := by
    rw [select_attribute syn o' filename c a (def_of _ hd') hacc' hattr, hm]
  exact checkAll_congr syn st jc base async o o' filename c filtered hacc hacc'
    (by rw [resultDiags_ok syn o filename c h, resultDiags_ok syn o' filename c h'])
    (by rw [isCustomRenderer_eq syn st jc base async o filename c h,
          isCustomRenderer_eq syn st jc base async o' filename c h'])
    (.inr (by rw [hd, hd']))

end cases

end SvelteElements.Pkg22CustomRenderers01
