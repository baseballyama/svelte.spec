/-
  Annex D.12 (SvelteElements), work package 01-source-text-11, part 6: the whole compilation that the subcommand
  `pkg-01-source-text-11` runs, `compileSource`. It adds to `compile`

  * the `filename` that the function options get: the option `filename` of the same options object, or its default
    (`filenameOption`, `calls_filename`; options.compile.css-function, options.compile.custom-element-function,
    options.compile.custom-renderer-function);
  * the warnings `css_unused_selector`, which the selector analysis of the library SvelteStyle finds and which
    are no `UDiag`, so that `every_warning_filtered` and `source_filter` speak about every compile warning
    (options.compile.warning-filter).

  It also completes the other parts: `rejected_only` (a value or a function result that is not accepted is the
  only error), `renderer_result` (the result of the renderer function is used) and `css_effective` (the model of
  the styles reads the `css` attribute of the record, options.combine.element-wins).
-/
import SvelteElements.Pkg01SourceText11Combine
import SvelteElements.Pkg22CustomRenderers02Css

namespace SvelteElements.Pkg01SourceText11

open SvelteCore SvelteStatic SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Pkg01SourceText11
open SvelteStatic.Pkg01SourceText09 (StaticValue)
open SvelteElements.Pkg22CustomRenderers01 (callArg optAttr)

/-! ## The file name -/

/-- The option `filename` with its default (sec-compile-options-list). -/
def filenameOption (o : PVal) : String :=
  match o.get "filename" with
  | .value (.string s) => s
  | _ => "(unknown)"

/-- The input of a compilation with the options object `options`. -/
def inputOf (u : UInput) (options : PVal) (extra : UDiag → List OptProp) : Input :=
  { u, options, filename := filenameOption options, extra }

theorem mem_bind {α β : Type} {k : Call} (m : Run α) (g : α → Run β) (h : k ∈ (m.bind g).calls) :
    k ∈ m.calls ∨ ∃ a, k ∈ (g a).calls := by
  unfold Run.bind at h
  split at h
  · exact .inl h
  · rcases List.mem_append.mp h with h | h
    · exact .inl h
    · exact .inr ⟨_, h⟩

/-- Every call of a function option has the argument `{ filename }` (sec-resolvecomponentoptions). -/
theorem resolve_arg (syn : JsSyntax) (o : PVal) (filename : String) (c : Component) :
    ∀ k ∈ (resolve syn o filename c).calls, k.arg = callArg filename := by
  intro k hk
  unfold resolve at hk
  dsimp only at hk
  rcases mem_bind _ _ hk with hk | ⟨_, hk⟩
  · rw [css_calls] at hk; split at hk <;> simp at hk; subst hk; rfl
  rcases mem_bind _ _ hk with hk | ⟨_, hk⟩
  · rw [runes_calls _ _ _ _ k hk]
  rcases mem_bind _ _ hk with hk | ⟨_, hk⟩
  · rw [ce_calls] at hk; split at hk <;> simp at hk; subst hk; rfl
  rcases mem_bind _ _ hk with hk | ⟨_, hk⟩
  · rw [renderer_calls] at hk; split at hk <;> simp at hk; subst hk; rfl
  · cases hk

theorem compile_calls_sub (i : Input) (c : Component) :
    ∀ k ∈ (compile i c).calls, k ∈ (resolve i.syn i.options i.filename c).calls := by
  intro k hk
  unfold compile at hk
  split at hk
  · cases hk
  · dsimp only at hk
    split at hk <;> exact hk

/-- **The argument of the function options** (options.compile.css-function,
    options.compile.custom-element-function, options.compile.custom-renderer-function): an object whose only
    property is `filename`, with the value of the option `filename` of the compilation, or `"(unknown)"`
    without the option. -/
theorem calls_filename (u : UInput) (options : PVal) (extra : UDiag → List OptProp) (c : Component) :
    ∀ k ∈ (compile (inputOf u options extra) c).calls,
      (∀ s, options.get "filename" = .value (.string s) → k.arg = .object [⟨"filename", .string s⟩]) ∧
      (options.get "filename" = .value .undefined → k.arg = .object [⟨"filename", .string "(unknown)"⟩]) := by
  intro k hk
  have h := resolve_arg _ _ _ _ k (compile_calls_sub _ _ k hk)
  refine ⟨fun s hs => ?_, fun hs => ?_⟩ <;>
    (rw [h]; show callArg (filenameOption options) = _; unfold filenameOption; rw [hs]; rfl)

/-! ## The error of an option that is not accepted -/

/-- A warning of the validation is no error. -/
theorem option_warnings (o : OptValue) :
    ∀ d ∈ (removedWs o ++ Options.otherWarnings o).map optionDiag, d.severity = .warning := by
  intro d hd
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hd
  rcases List.mem_append.mp hk with hk | hk
  · obtain ⟨r, hr, hk⟩ := List.mem_filterMap.mp hk
    split at hk
    · cases hk; exact removed_codes.2 r hr
    · cases hk
  · unfold Options.otherWarnings at hk
    simp only [List.mem_append] at hk
    rcases hk with (hk | hk) | hk <;> split at hk <;> first
      | (cases hk; done)
      | (rw [List.mem_singleton] at hk; subst hk; rfl)

/-- **The compilation is rejected with `options_invalid_value`** (options.compile.css-value,
    options.compile.css-function, options.compile.custom-element-function,
    options.compile.custom-renderer-function): when `Invalid` holds, this is an error, it is the only error that is
    reported, whatever the source text, and there are no resolved options. -/
theorem rejected_only {i : Input} {c : Component} (h : Invalid i c) (hv : Valid i) :
    (compile i c).effective = none ∧
      (compile i c).diagnostics.filter (fun d => d.severity == .error) =
        [optionDiag (.ext .options_invalid_value)] := by
  have hb := (invalid_iff i c hv).mp h
  refine ⟨(h.rejected hv).1, ?_⟩
  have hd : (compile i c).diagnostics =
      ((removedWs i.object ++ Options.otherWarnings i.object).map optionDiag ++
        [optionDiag (.ext .options_invalid_value)]).filter (passes i.options i.extra) := by
    unfold compile
    rw [validate_ok hv]
    dsimp only
    obtain ⟨_, _, _, ⟨_, hr⟩ | ⟨hn, _⟩⟩ := resolve_spec i.syn i.options i.filename c
    · rw [hr]
    · exact absurd hb hn
  have hw : ((removedWs i.object ++ Options.otherWarnings i.object).map optionDiag).filter
      (fun d => d.severity == .error && passes i.options i.extra d) = [] := by
    rw [List.filter_eq_nil_iff]
    intro d hd h
    rw [option_warnings _ d hd] at h
    cases h
  rw [hd, List.filter_filter, List.filter_append, hw]
  rfl

/-- **options.compile.custom-renderer-function**: without the attribute, the result of the function is the renderer
    option of the component (for a compilation that gets its resolved options). -/
theorem renderer_result {i : Input} {c : Component} (hv : Valid i) (ha : optAttr c "customRenderer" = none)
    {f : OptValue → OptValue} (hf : ((i.options.get "experimental").get "customRenderer").asFn = some f)
    {e : Effective} (h : (compile i c).effective = some e) :
    e.customRenderer = .function (f (callArg i.filename)) ∧
      ((∃ s, f (callArg i.filename) = .string s) ∨ f (callArg i.filename) = .null) := by
  unfold compile at h
  rw [validate_ok hv] at h
  dsimp only at h
  obtain ⟨_, _, _, ⟨_, hr⟩ | ⟨_, _, _, _, v, _, _, _, hc, hr⟩⟩ := resolve_spec i.syn i.options i.filename c
  · rw [hr] at h; cases h
  · rw [hr] at h
    cases h
    unfold resolveRenderer at hc
    dsimp only at hc
    rw [hf, ha] at hc
    dsimp only at hc
    rw [bind_ok (a := f (callArg i.filename)) rfl] at hc
    dsimp only
    cases hm : f (callArg i.filename)
    case string s => rw [hm] at hc; cases hc; exact ⟨rfl, .inl ⟨s, rfl⟩⟩
    case null => rw [hm] at hc; cases hc; exact ⟨rfl, .inr rfl⟩
    all_goals (rw [hm] at hc; cases hc)

/-! ## options.combine.element-wins: the styles -/

/-- **`css`**: with a `css` attribute, the model of the styles (`Pkg22CustomRenderers02.cssOut`, sec-css-output)
    takes the styles as injected, as the record says, for every compile options object. -/
theorem css_effective {i : Input} {c : Component} {e : Effective} (h : (compile i c).effective = some e)
    {a : Attribute} (ha : optAttr c "css" = some a) (hs : StaticValue i.syn a.value (.string "injected"))
    (y : XCtx) (hc : y.x.c = c) (hy : y.x.syn = i.syn) :
    e.css = .injected ∧ Pkg22CustomRenderers02.cssIsInjected y = true := by
  refine ⟨(element_wins h).2.2.1 a ha, ?_⟩
  have h1 : y.optionsAttr "css" = some a := by
    rw [← ha, ← hc]; rfl
  have h2 : y.x.staticOptionValue a.value = .str "injected" := by
    unfold Ctx.staticOptionValue
    generalize a.value = v at hs ⊢
    cases hs with
    | text h => rw [h]
    | literal h h' => rw [h]; dsimp only; rw [hy, h']
  unfold Pkg22CustomRenderers02.cssIsInjected
  rw [h1]
  dsimp only
  rw [h2]
  rfl

/-! ## Every warning -/

/-- The complex selectors of the style sheet that the selector analysis reports (css.unused.warning; the answer of
    the library SvelteStyle, as `Pkg00Front08.componentWarnings` takes it), with the implementation-defined
    properties of their warning objects. -/
structure Selectors where
  spans : List Span
  extra : Span → List OptProp := fun _ => []

/-- The object that `warningFilter` gets for a selector that is not used. -/
def selectorObject (x : Selectors) (s : Span) : OptValue :=
  .object (⟨"code", .string "css_unused_selector"⟩ :: x.extra s)

/-- Whether the warning about a selector is reported (options.compile.warning-filter). -/
def passesSelector (o : PVal) (x : Selectors) (s : Span) : Bool :=
  match (o.get "warningFilter").asFn with
  | some f => (f (selectorObject x s)).truthy
  | none => true

/-- The result of a compilation: that of `compile`, and the selectors for which `css_unused_selector` is reported. -/
structure SourceOutcome where
  outcome : Outcome
  selectors : List Span

/-- The compilation of a component with a style sheet. The style sheet is analysed only when the options are
    accepted (sec-compile-options-errors). -/
def compileSource (i : Input) (x : Selectors) (c : Component) : SourceOutcome :=
  let o := compile i c
  ⟨o, if o.effective.isSome then x.spans.filter (passesSelector i.options x) else []⟩

/-- All compile warnings that are reported: the code, and the object that describes the warning. -/
def SourceOutcome.warnings (o : SourceOutcome) (extra : UDiag → List OptProp) (x : Selectors) :
    List (String × OptValue) :=
  (o.outcome.diagnostics.filter (fun d => d.severity == .warning)).map
      (fun d => (d.code.name, warningObject extra d)) ++
    o.selectors.map fun s => ("css_unused_selector", selectorObject x s)

/-- **options.compile.warning-filter**: for every compile warning that is reported, of the options, a script, the
    template or the style sheet, the function returns a value that is not falsy for the object that describes the warning,
    whose property `code` is the code of the warning. -/
theorem every_warning_filtered (i : Input) (x : Selectors) (c : Component) {f : OptValue → OptValue}
    (hf : (i.options.get "warningFilter").asFn = some f) :
    ∀ w ∈ (compileSource i x c).warnings i.extra x, (f w.2).truthy = true ∧ w.2.get "code" = .string w.1 := by
  intro w hw
  rcases List.mem_append.mp hw with hw | hw
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hw
    obtain ⟨hd, hs⟩ := List.mem_filter.mp hd
    exact ⟨filtered_not_reported i c hf hd (by simpa using hs), oget_cons_self _ _ _⟩
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hw
    refine ⟨?_, oget_cons_self _ _ _⟩
    unfold compileSource at hs
    dsimp only at hs
    split at hs
    · have := (List.mem_filter.mp hs).2
      unfold passesSelector at this
      rwa [hf] at this
    · cases hs

/-- The filter has no influence on the resolved options. -/
theorem filter_effective (i : Input) (c : Component) (f : OptValue → OptValue) (ps : List PProp) :
    (compile (withOption i "warningFilter" (.fn f) ps) c).effective =
      (compile (withOption i "warningFilter" (.value .undefined) ps) c).effective := by
  let I := fun v => withOption i "warningFilter" v ps
  have hget : ∀ k, "warningFilter" ≠ k → (I (.fn f)).options.get k = (I (.value .undefined)).options.get k := by
    intro k hk
    show (PVal.object _).get k = (PVal.object _).get k
    rw [get_cons_ne hk, get_cons_ne hk]
  have hval : Options.validate (I (.fn f)).object = Options.validate (I (.value .undefined)).object :=
    validate_filter _ (.inr ⟨_, rfl⟩) _
  have hres : resolve i.syn (I (.fn f)).options i.filename c =
      resolve i.syn (I (.value .undefined)).options i.filename c := by
    unfold resolve
    dsimp only
    rw [hget "namespace" (by decide), hget "immutable" (by decide), hget "accessors" (by decide),
      hget "preserveWhitespace" (by decide), hget "experimental" (by decide)]
    unfold resolveCss resolveRunes resolveCe resolveRenderer
    rw [hget "css" (by decide), hget "runes" (by decide), hget "customElement" (by decide),
      hget "experimental" (by decide)]
  have eff : ∀ val r p p' g g', (outcome val r p g).effective = (outcome val r p' g').effective := by
    intro val r p p' g g'
    unfold outcome
    split
    · rfl
    · split <;> rfl
  show (compile (I (.fn f)) c).effective = (compile (I (.value .undefined)) c).effective
  rw [compile_eq, compile_eq, hval]
  show (outcome _ (resolve i.syn (I (.fn f)).options i.filename c) _ _).effective =
    (outcome _ (resolve i.syn (I (.value .undefined)).options i.filename c) _ _).effective
  rw [hres]
  exact eff _ _ _ _ _ _

/-- **options.compile.warning-filter**, the option does nothing else: the warnings that are reported with the function
    are those of the same compilation without it for which it returns a value that is not falsy. -/
theorem source_filter (i : Input) (x : Selectors) (c : Component) (f : OptValue → OptValue) (ps : List PProp) :
    (compileSource (withOption i "warningFilter" (.fn f) ps) x c).warnings i.extra x =
      ((compileSource (withOption i "warningFilter" (.value .undefined) ps) x c).warnings i.extra x).filter
        fun w => (f w.2).truthy := by
  unfold SourceOutcome.warnings compileSource
  dsimp only
  rw [warning_filter, filter_effective, List.filter_append]
  congr 1
  · rw [List.filter_map, List.filter_filter, List.filter_filter]
    congr 1
    refine List.filter_congr fun d _ => ?_
    unfold lets
    cases h : d.severity <;> simp [Function.comp]
  · have h1 : passesSelector (withOption i "warningFilter" (.fn f) ps).options x =
        fun s => (f (selectorObject x s)).truthy := by
      funext s; unfold passesSelector
      rw [show (withOption i "warningFilter" (.fn f) ps).options.get "warningFilter" = .fn f from
        get_cons_self _ _ _]; rfl
    have h2 : passesSelector (withOption i "warningFilter" (.value .undefined) ps).options x =
        fun _ => true := by
      funext s; unfold passesSelector
      rw [show (withOption i "warningFilter" (.value .undefined) ps).options.get "warningFilter" =
        .value .undefined from get_cons_self _ _ _]; rfl
    rw [h1, h2]
    split
    · rw [List.filter_map]; simp [Function.comp_def]
    · rfl

end SvelteElements.Pkg01SourceText11
