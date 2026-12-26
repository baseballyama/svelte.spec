/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-01": the theorems about the selection of
  the renderer in compiled and mounted components (sec-custom-renderer-selection,
  sec-custom-renderer-module, sec-svelte-renderer-module).

  * `rendererModule_of_no_errors`: a component without compile errors has a renderer module, and the
    client module has it (`compileClient_ok`); `compile_function_invalid`: a result of a function
    option that is neither a String nor null is the compile error `options_invalid_value`.
    `compile_function_invalid_only`: it is the only error of a component that compiles with the
    option `true`.
  * `renderer_like_import`: the client module gets its renderer exactly as a default import with the
    same specifier in a script of the component would; `resolve_moved`, `resolve_relative_file`:
    what this means for relative specifiers.
  * `mount_custom`, `mount_dom`, and the cases of the option and the attribute
    (`mount_true`, `mount_string`, `mount_function`, `mount_attribute`, `mount_attribute_null`).
  * `mount_makers`: every element of a mounted component is created by the renderer of its component.
  * `project_true`: a project compiled with the option `true` mounts exactly as without it.
  * `createRenderer_client`, `createRenderer_server`.
-/
import SvelteElements.Pkg22CustomRenderers01Client

namespace SvelteElements.Pkg22CustomRenderers01

open SvelteCore SvelteStatic
open SvelteStatic.A11y (RendererModule)

set_option linter.unusedSimpArgs false

/-! ## A component without compile errors has a renderer module -/

section sound
variable (syn : JsSyntax) (st : JsStatic) (jc : JsCodes) (base : List OptProp) (async : OptValue)
  (o : ROpt) (filename : String) (c : Component)

/-- An error of the rules of `checkCodes` is reported by `checkAll`, unless a custom renderer
    component is exempt from its code. -/
theorem mem_checkAll_of_rules (co : OptValue) (filtered : List String) {d : XDiagnostic}
    (hd : d ∈ (ctxOf syn st jc co c).rules) (he : d.severity = .error)
    (hx : XCtx.rendererExempt d.code = false) : d ∈ checkAll syn st jc co filtered c := by
  unfold checkAll
  simp only
  have hm : d ∈ (check syn st (CheckOptions.ofCompile co) c).map XDiagnostic.ofBase ++
      (ctxOf syn st jc co c).rules.filter (fun d => !(d.severity == .warning &&
        ((mkCtx syn st (CheckOptions.ofCompile co) c).scriptIgnoreCodes d.span).contains d.code.name)) := by
    simp only [List.mem_append, List.mem_filter]
    exact .inr ⟨hd, by simp [he]⟩
  rw [List.mem_filter]
  refine ⟨?_, by simp [he]⟩
  split
  · exact List.mem_filter.mpr ⟨hm, by simp [hx]⟩
  · exact hm

/-- An error of `check` is reported by `checkAll`, unless a custom renderer component is exempt from
    its code. -/
theorem mem_checkAll_of_check (co : OptValue) (filtered : List String) {d : Diagnostic}
    (hd : d ∈ check syn st (CheckOptions.ofCompile co) c) (he : d.severity = .error)
    (hx : XCtx.rendererExempt (.base d.code) = false) :
    XDiagnostic.ofBase d ∈ checkAll syn st jc co filtered c := by
  have hs : (XDiagnostic.ofBase d).severity = .error := he
  unfold checkAll
  simp only
  rw [List.mem_filter]
  refine ⟨?_, by simp [hs]⟩
  have hm : ∀ l, XDiagnostic.ofBase d ∈
      (check syn st (CheckOptions.ofCompile co) c).map XDiagnostic.ofBase ++ l := fun l =>
    List.mem_append.mpr (.inl (List.mem_map.mpr ⟨d, hd, rfl⟩))
  split
  · exact List.mem_filter.mpr ⟨hm _, by simp [XDiagnostic.ofBase, hx]⟩
  · exact hm _

theorem mem_rules_of_compileOptions (y : XCtx) {d : XDiagnostic} (h : d ∈ y.checkCompileOptions) :
    d ∈ y.rules := by
  unfold XCtx.rules; simp [h]

theorem mem_rules_of_optionsAttributes (y : XCtx) {d : XDiagnostic}
    (h : d ∈ y.checkOptionsAttributes) : d ∈ y.rules := by
  unfold XCtx.rules; simp [h]

/-- Every error of ValidateCompileOptions is a compile error, and no custom renderer component is
    exempt from it. -/
theorem validate_error (v : OptValue) (e : XCode) (h : Options.validate v = .error e) :
    e = .options_unrecognised ∨ e = .options_invalid_value ∨ e = .options_removed := by
  have flat : ∀ rows w e, Options.validateFlat rows w = .error e →
      e = .options_unrecognised ∨ e = .options_invalid_value := by
    intro rows w e h
    unfold Options.validateFlat at h
    split at h
    · split at h
      · cases h; simp
      · split at h
        · cases h; simp
        · cases h
    · cases h; simp
  have value : ∀ a w e, Options.checkValue a w = .error e →
      e = .options_unrecognised ∨ e = .options_invalid_value := by
    intro a w e h
    unfold Options.checkValue at h
    split at h
    · cases h
    · split at h
      · exact flat _ _ _ h
      · exact flat _ _ _ h
      · split at h
        · cases h
        · cases h; simp
  have fold : ∀ (l : List (String × Options.Accept)) (acc : List AnyCode) (e : XCode),
      l.foldlM (m := Except XCode) (fun acc (k, a) => do
        let w ← Options.checkValue a (v.get k)
        pure (acc ++ w)) acc = .error e →
      e = .options_unrecognised ∨ e = .options_invalid_value := by
    intro l
    induction l with
    | nil => intro acc e h; cases h
    | cons p l ih =>
      intro acc e h
      simp only [List.foldlM_cons] at h
      cases hx : Options.checkValue p.2 (v.get p.1) with
      | error e' => rw [hx] at h; cases h; exact value _ _ _ hx
      | ok w => rw [hx] at h; exact ih _ _ h
  unfold Options.validate at h
  split at h
  · split at h
    · cases h; simp
    · rename_i ps _
      simp only [bind, Except.bind] at h
      split at h
      · rename_i e' he
        cases h
        rcases fold _ _ _ he with h | h <;> simp [h]
      · split at h
        · cases h; simp
        · cases h
  · cases h; simp

/-- The first attribute of `<svelte:options>` with a name is one of its attributes. -/
theorem optAttr_mem {n : String} {a : Attribute} (h : optAttr c n = some a) :
    ∃ e ∈ c.options, AttrItem.attribute a ∈ e.attributes ∧ a.name = n := by
  unfold optAttr XCtx.plainAttrs at h
  cases ho : c.options with
  | nil => simp [ho] at h
  | cons e es =>
    simp only [ho, List.head?_cons, Option.bind_some] at h
    have hm := List.mem_of_find?_eq_some h
    have hn := List.find?_some h
    refine ⟨e, by simp, ?_, by simpa using hn⟩
    obtain ⟨i, hi, he⟩ := List.mem_filterMap.mp hm
    split at he
    · cases he; exact hi
    · cases he

/-- options.element.custom-renderer-value: an attribute whose value `attrModule` rejects is an
    invalid option value for `check`. -/
theorem invalid_customRenderer (x : Ctx) (a : Attribute) (hname : a.name = "customRenderer")
    {e : AnyCode} (hm : attrModule x.syn a = .error e) : x.invalidOptionValue a = true := by
  unfold Ctx.invalidOptionValue
  unfold attrModule at hm
  simp only [hname]
  simp only [show (["runes", "immutable", "accessors", "preserveWhitespace"].contains
    "customRenderer") = false from by decide, show ("customRenderer" == "namespace") = false
    from by decide, show ("customRenderer" == "css") = false from by decide,
    show ("customRenderer" == "customRenderer") = true from by decide,
    Bool.false_eq_true, ↓reduceIte]
  cases hv : a.value with
  | boolean => rfl
  | expression e s sp =>
    simp only [hv, AttrValue.chunkList] at hm ⊢
    cases hs : x.syn.bareShape e with
    | literal l => cases l <;> simp [hs] at hm ⊢
    | _ => simp
  | chunks q cs =>
    simp only [hv, AttrValue.chunkList] at hm ⊢
    match cs, hm with
    | [], _ => rfl
    | [.text _ _ _], hm => simp at hm
    | [.expression e _], hm =>
      simp only at hm ⊢
      cases hs : x.syn.bareShape e with
      | literal l => cases l <;> simp [hs] at hm ⊢
      | _ => simp
    | .text _ _ _ :: _ :: _, _ => rfl
    | .expression _ _ :: _ :: _, _ => rfl

/-- A component without compile errors has valid compile options. -/
theorem validate_of_no_errors (filtered : List String)
    (h : (checkAll syn st jc (compileOptions base async o filename) filtered c).filter
      (·.severity == .error) = []) :
    ∃ ws, Options.validate (compileOptions base async o filename) = .ok ws := by
  cases hv : Options.validate (compileOptions base async o filename) with
  | ok ws => exact ⟨ws, rfl⟩
  | error e =>
    exfalso
    have hm : xdiag e noSpan ∈
        (ctxOf syn st jc (compileOptions base async o filename) c).checkCompileOptions := by
      unfold XCtx.checkCompileOptions
      simp [ctxOf, hv]
    have hin : ∀ e', e = e' → XCtx.rendererExempt (.ext e') = false →
        (xdiag e noSpan).severity = .error → False := by
      intro e' he hx hsev
      subst he
      have := mem_checkAll_of_rules syn st jc c _ filtered (mem_rules_of_compileOptions _ hm) hsev hx
      have : xdiag e noSpan ∈ (checkAll syn st jc (compileOptions base async o filename) filtered
          c).filter (·.severity == .error) := List.mem_filter.mpr ⟨this, by simp [hsev]⟩
      rw [h] at this
      cases this
    rcases validate_error _ _ hv with he | he | he <;> exact hin _ he rfl (by rw [he]; rfl)

/-- **ComponentRendererModule fails only with a compile error** (sec-componentrenderermodule): when
    it returns no renderer module, `checkAll` reports an error; so a component without compile
    errors has a renderer module. -/
theorem rendererModule_of_no_errors (filtered : List String)
    (h : (checkAll syn st jc (compileOptions base async o filename) filtered c).filter
      (·.severity == .error) = []) :
    ∃ m, (rendererModuleOf syn o filename c).2 = .ok m := by
  have hno : ∀ d ∈ checkAll syn st jc (compileOptions base async o filename) filtered c,
      d.severity ≠ .error := by
    intro d hd he
    have : d ∈ (checkAll syn st jc (compileOptions base async o filename) filtered c).filter
        (·.severity == .error) := List.mem_filter.mpr ⟨hd, by simp [he]⟩
    rw [h] at this
    cases this
  obtain ⟨ws, hws⟩ := validate_of_no_errors syn st jc base async o filename c filtered h
  unfold rendererModuleOf
  cases hd : (o.at filename).isDefined with
  | false =>
    simp only [hd, Bool.not_false, ↓reduceIte]
    cases hattr : optAttr c "customRenderer" with
    | none => exact ⟨_, rfl⟩
    | some a =>
      exfalso
      have hu : o.at filename = .undefined := by
        cases hv : o.at filename <;> simp_all [OptValue.isDefined]
      have hm : xdiag .svelte_options_customrenderer_disabled a.span ∈
          (ctxOf syn st jc (compileOptions base async o filename) c).checkOptionsAttributes := by
        unfold XCtx.checkOptionsAttributes
        refine List.mem_append.mpr (.inr ?_)
        rw [ctxOf_optionsAttr, hattr]
        simp only [ctxOf, get_customRenderer, hu]
        simp [OptValue.truthy]
      exact hno _ (mem_checkAll_of_rules syn st jc c _ filtered (mem_rules_of_optionsAttributes _ hm)
        rfl rfl) rfl
  | true =>
    have ha := validate_accepts base async o filename ws hws hd
    simp only [hd, ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hattr : optAttr c "customRenderer" with
    | some a =>
      simp only
      cases hm : attrModule syn a with
      | ok m => exact ⟨m, rfl⟩
      | error e =>
        exfalso
        obtain ⟨el, hel, hael, hname⟩ := optAttr_mem c hattr
        have hbad : (mkCtx syn st (CheckOptions.ofCompile
            (compileOptions base async o filename)) c).invalidOptionValue a = true :=
          invalid_customRenderer _ a hname hm
        have hd2 : diag .svelte_options_invalid_attribute_value a.span ∈
            (mkCtx syn st (CheckOptions.ofCompile
              (compileOptions base async o filename)) c).checkOptionsElement := by
          unfold Ctx.checkOptionsElement
          refine List.mem_flatMap.mpr ⟨el, hel, List.mem_flatMap.mpr ⟨_, hael, ?_⟩⟩
          simp only [hname, hbad]
          simp only [show (["runes", "namespace", "css", "customElement", "customRenderer",
            "immutable", "accessors", "preserveWhitespace", "tag"].contains "customRenderer") = true
            from by decide, show ("customRenderer" == "tag") = false from by decide]
          simp
        have hchk := mem_check_of_base (d := diag .svelte_options_invalid_attribute_value a.span)
          (by unfold Ctx.base; exact List.mem_append.mpr (.inr hd2)) rfl
        exact hno _ (mem_checkAll_of_check syn st jc c _ filtered hchk rfl rfl) rfl
    | none =>
      simp only
      rcases accepted_cases _ hd (.inr ha) with hv | ⟨s, hv⟩ | ⟨r, hv⟩
      · simp only [hv]; exact ⟨_, rfl⟩
      · simp only [hv]; exact ⟨_, rfl⟩
      · simp only [hv]
        cases hr : resultModule r with
        | ok m => exact ⟨m, rfl⟩
        | error e =>
          exfalso
          have hm : xdiag .options_invalid_value noSpan ∈
              (ctxOf syn st jc (compileOptions base async o filename) c).checkCompileOptions := by
            unfold XCtx.checkCompileOptions
            simp only [ctxOf_optionsAttr, hattr]
            simp only [ctxOf, hws, get_customRenderer, hv, Option.isSome_none, Bool.false_eq_true,
              ↓reduceIte]
            refine List.mem_append.mpr (.inr ?_)
            cases r with
            | string s => cases hr
            | null => cases hr
            | _ => simp
          exact hno _ (mem_checkAll_of_rules syn st jc c _ filtered
            (mem_rules_of_compileOptions _ hm) rfl rfl) rfl

/-- **renderer.select.function-invalid, for the compiler**: when a function option returns, for a
    component without a `customRenderer` attribute, a value that is neither a String nor null
    (undefined, a Boolean, a number, an object, a function), `checkAll` reports the compile error
    `options_invalid_value`, for every component, other options and oracle; the only assumption is
    that the other compile options are valid (their own error is reported first). -/
theorem checkAll_function_invalid (filtered : List String) (f : OptValue → OptValue)
    (ws : List AnyCode)
    (hopts : Options.validate (compileOptions base async (.fn f) filename) = .ok ws)
    (hattr : optAttr c "customRenderer" = none)
    (hs : ∀ s, f (callArg filename) ≠ .string s) (hn : f (callArg filename) ≠ .null) :
    xdiag .options_invalid_value noSpan ∈
      checkAll syn st jc (compileOptions base async (.fn f) filename) filtered c := by
  have hm : xdiag .options_invalid_value noSpan ∈
      (ctxOf syn st jc (compileOptions base async (.fn f) filename) c).checkCompileOptions := by
    unfold XCtx.checkCompileOptions
    simp only [ctxOf_optionsAttr, hattr]
    simp only [ctxOf, hopts, get_customRenderer, ROpt.at, Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte]
    refine List.mem_append.mpr (.inr ?_)
    cases hv : f (callArg filename) with
    | string s => exact absurd hv (hs s)
    | null => exact absurd hv hn
    | _ => simp
  exact mem_checkAll_of_rules syn st jc c _ filtered (mem_rules_of_compileOptions _ hm) rfl rfl

end sound

/-! ## The client module -/

section project
variable (P : Project) (p : Path) (c : Component)

/-- A component that compiles has the renderer module that ComponentRendererModule returns, and the
    client module is `clientModule` for it. -/
theorem compileClient_ok {m : ClientModule} (h : P.compileClient p c = .ok m) :
    (P.rendererModule p c).2 = .ok m.renderer ∧ m = clientModule p c m.renderer := by
  unfold Project.compileClient at h
  split at h
  · split at h
    · rename_i r hr; cases h; exact ⟨hr, rfl⟩
    · cases h
  · cases h

/-- Compilation succeeds exactly when there is no compile error; it never fails for a reason that
    `checkAll` does not report. -/
theorem compileClient_iff : (∃ m, P.compileClient p c = .ok m) ↔ P.errors p c = [] := by
  constructor
  · rintro ⟨m, h⟩
    unfold Project.compileClient at h
    split at h
    · assumption
    · cases h
  · intro h
    obtain ⟨m, hm⟩ := rendererModule_of_no_errors (P.syn p) (P.st p) (P.jc p) P.base P.async P.opt
      (fileName p) c [] h
    exact ⟨clientModule p c m, by
      unfold Project.compileClient
      rw [h]
      simp only [show (P.rendererModule p c).2 = .ok m from hm]⟩

/-- **renderer.select.function-invalid**: compilation fails, and `options_invalid_value` is one of
    the errors. -/
theorem compile_function_invalid (f : OptValue → OptValue) (hf : P.opt = .fn f) (ws : List AnyCode)
    (hopts : Options.validate (P.options p) = .ok ws)
    (hattr : optAttr c "customRenderer" = none)
    (hs : ∀ s, f (callArg (fileName p)) ≠ .string s) (hn : f (callArg (fileName p)) ≠ .null) :
    ∃ codes, P.compileClient p c = .error codes ∧ AnyCode.ext .options_invalid_value ∈ codes := by
  unfold Project.options at hopts
  rw [hf] at hopts
  have hm := checkAll_function_invalid (P.syn p) (P.st p) (P.jc p) P.base P.async (fileName p) c []
    f ws hopts hattr hs hn
  have he : xdiag .options_invalid_value noSpan ∈ P.errors p c := by
    unfold Project.errors Project.options
    rw [hf]
    exact List.mem_filter.mpr ⟨hm, rfl⟩
  unfold Project.compileClient
  cases hl : P.errors p c with
  | nil => rw [hl] at he; cases he
  | cons d ds =>
    rw [hl] at he
    exact ⟨_, rfl, List.mem_map.mpr ⟨_, he, rfl⟩⟩

/-- **renderer.select.function-invalid, for a component without another error**: a component that
    compiles with the option `true` fails to compile when the option is a function that returns
    neither a String nor null for its filename, and every error is `options_invalid_value`. The
    validity of the other compile options follows from the compilation with `true`. -/
theorem compile_function_invalid_only (f : OptValue → OptValue) {m : ClientModule}
    (hok : (P.withOpt (.value (.bool true))).compileClient p c = .ok m)
    (hattr : optAttr c "customRenderer" = none)
    (hs : ∀ s, f (callArg (fileName p)) ≠ .string s) (hn : f (callArg (fileName p)) ≠ .null) :
    ∃ codes, (P.withOpt (.fn f)).compileClient p c = .error codes ∧ codes ≠ [] ∧
      ∀ code ∈ codes, code = .ext .options_invalid_value := by
  have h0 := (compileClient_iff (P.withOpt (.value (.bool true))) p c).mp ⟨m, hok⟩
  obtain ⟨ws, hws⟩ := validate_of_no_errors (P.syn p) (P.st p) (P.jc p) P.base P.async
    (.value (.bool true)) (fileName p) c [] h0
  have hv : Options.validate ((P.withOpt (.fn f)).options p) = .ok ws :=
    (validate_congr P.base P.async (.fn f) (.value (.bool true)) (fileName p) (.inr rfl)
      (.inr rfl)).trans hws
  obtain ⟨codes, h1, h2⟩ := compile_function_invalid (P.withOpt (.fn f)) p c f rfl ws hv hattr hs hn
  refine ⟨codes, h1, List.ne_nil_of_mem h2, ?_⟩
  have herr : ∀ d ∈ (P.withOpt (.fn f)).errors p c, d.code = .ext .options_invalid_value := by
    intro d hd
    obtain ⟨hd, he⟩ := List.mem_filter.mp hd
    rcases checkAll_function_sub (P.syn p) (P.st p) (P.jc p) P.base P.async (fileName p) c [] f
      hattr hs hd with h | h
    · rw [h]; rfl
    · have : d ∈ (P.withOpt (.value (.bool true))).errors p c := List.mem_filter.mpr ⟨h, he⟩
      rw [h0] at this
      cases this
  unfold Project.compileClient at h1
  cases hl : (P.withOpt (.fn f)).errors p c with
  | nil =>
    obtain ⟨m', hm'⟩ := (compileClient_iff _ p c).mpr hl
    rw [show (P.withOpt (.fn f)).compileClient p c = .error codes from by
      unfold Project.compileClient; exact h1] at hm'
    cases hm'
  | cons d ds =>
    rw [hl] at h1 herr
    cases h1
    intro code hcode
    obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hcode
    exact herr d' hd'

/-- renderer.select.resolution: the client module of a custom renderer component imports its
    renderer module: one of its import declarations has the String, unchanged, as its specifier and
    binds the default export. A DOM component has the import declarations of its scripts only. -/
theorem client_imports {m : ClientModule} (h : P.compileClient p c = .ok m) :
    (∀ s, m.renderer = .module s →
      ImportDecl.mk s [("default", rendererLocal)] ∈ m.imports) ∧
    (isCustom m.renderer = false → m.imports = ownImports c) := by
  obtain ⟨-, hm⟩ := compileClient_ok P p c h
  constructor
  · intro s hs
    rw [hm]
    unfold clientModule clientImports
    simp [hs]
  · intro hs
    rw [hm]
    unfold clientModule clientImports
    generalize m.renderer = r at hs
    cases r with
    | module s => cases hs
    | _ => rfl

/-- What the client module gets as its renderer: the default export of the module that the
    specifier denotes in the component. -/
theorem link_renderer {m : ClientModule} (h : P.compileClient p c = .ok m) (s : String)
    (hs : m.renderer = .module s) :
    P.link m.path m.imports rendererLocal = P.importValue p s "default" := by
  obtain ⟨-, hm⟩ := compileClient_ok P p c h
  rw [hm, hs]
  unfold clientModule clientImports Project.link bindingOf
  simp [List.findSome?_cons, List.find?_cons]

/-- The binding of a name by the import declarations of the scripts of a component is the one of its
    client module, when the name is not `$renderer` (a declared name cannot start with `$`,
    scope.dollar.prefix). -/
theorem bindingOf_client (r : RendererModule) (x : String) (hx : x ≠ rendererLocal) :
    bindingOf (clientImports r c) x = bindingOf (ownImports c) x := by
  have : (rendererLocal == x) = false := by simpa using fun h => hx h.symm
  unfold clientImports bindingOf
  cases r <;> simp [List.findSome?_cons, List.find?_cons, this]

/-- **renderer.select.resolution, renderer.select.default-export**: the renderer of a custom
    renderer component with the renderer module `s` is the value that a component at the same path
    whose script has `import x from s` gets for `x`: the same module, whatever the host does with
    the specifier, and its default export. -/
theorem renderer_like_import {m m' : ClientModule} (c' : Component) (s x : String)
    (h : P.compileClient p c = .ok m) (hs : m.renderer = .module s)
    (h' : P.compileClient p c' = .ok m') (hx : x ≠ rendererLocal)
    (hb : bindingOf (ownImports c') x = some (s, "default")) :
    P.link m.path m.imports rendererLocal = P.link m'.path m'.imports x := by
  rw [link_renderer P p c h s hs]
  obtain ⟨-, hm'⟩ := compileClient_ok P p c' h'
  rw [hm']
  unfold clientModule Project.link
  rw [bindingOf_client c' _ x hx, hb]
  rfl

end project

/-! ## Relative and bare specifiers -/

theorem walkSegs_prefix (a : Path) : ∀ (xs : List String) (d q : Path),
    walkSegs d xs = some q → walkSegs (a ++ d) xs = some (a ++ q)
  | [], d, q, h => by simp only [walkSegs, Option.some.injEq] at h ⊢; rw [h]
  | x :: xs, d, q, h => by
    unfold walkSegs at h ⊢
    split at h
    · rename_i hx; rw [ite_eq_left hx]; exact walkSegs_prefix a xs d q h
    · rename_i hx
      rw [ite_eq_right hx]
      split at h
      · rename_i hy
        rw [ite_eq_left hy]
        cases d with
        | nil => simp at h
        | cons y ys =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at h
          have hne : (a ++ y :: ys).isEmpty = false := by simp
          rw [hne]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [List.dropLast_append_of_ne_nil (by simp)]
          exact walkSegs_prefix a xs _ q h
      · rename_i hy
        rw [ite_eq_right hy, List.append_assoc]
        exact walkSegs_prefix a xs _ q h

/-- renderer.select.resolution: a relative specifier is resolved relative to the component: moving
    the component into another directory moves the module that the specifier denotes with it. -/
theorem resolve_moved (H : Host) (a dir : Path) (file s : String) (q : Path)
    (hs : relSpecifier s = true) (h : resolve H (dir ++ [file]) s = some q) :
    resolve H (a ++ dir ++ [file]) s = some (a ++ q) := by
  unfold resolve at h ⊢
  rw [ite_eq_left hs] at h ⊢
  simp only [List.dropLast_concat] at h ⊢
  exact walkSegs_prefix a _ _ _ h

/-- renderer.select.resolution: a file next to the component: the directory is the one of the
    component, whatever its own name is. -/
theorem resolve_relative_file (H : Host) (dir : Path) (file s x : String)
    (hs : relSpecifier s = true) (hseg : segments [] s.toList = [".", x]) (h1 : x ≠ ".") (h2 : x ≠ "..") :
    resolve H (dir ++ [file]) s = some (dir ++ [x]) := by
  unfold resolve
  rw [ite_eq_left hs, hseg]
  simp [walkSegs, h1, h2]

/-- renderer.select.resolution: a bare specifier is resolved by the host alone, for the importing
    component, like any other import (`resolve` is what `Project.importValue` uses for every
    declaration). -/
theorem resolve_bare (H : Host) (p : Path) (s : String) (hs : relSpecifier s = false) :
    resolve H p s = H p s := by
  unfold resolve; simp [hs]

/-! ## Mounts -/

section mount
variable (P : Project) (fuel : Nat) (cur : Rd) (p : Path) (c : Component)

theorem mountComp_ok (hf : P.file p = some (.component c)) {m : ClientModule}
    (h : P.compileClient p c = .ok m) :
    P.mountComp fuel cur p = (P.instanceRenderer m).bind fun g =>
      enter cur g fun r => P.mountNodes fuel m r m.template := by
  unfold Project.mountComp Project.mountWith
  rw [hf]
  simp only [h]

/-- **A custom renderer component is rendered by the default export of its renderer module**
    (renderer.select.default-export, sec-custom-renderer-component-instantiation): when
    ComponentRendererModule returns the String `s` and the default export of the module that `s`
    denotes in the component is the renderer `r`, the content is rendered with `r` as the current
    renderer, in place or across a crossing (`enter`). -/
theorem mount_custom (hf : P.file p = some (.component c)) (herr : P.errors p c = []) (s : String)
    (hs : (P.rendererModule p c).2 = .ok (.module s)) (r : Rd)
    (hr : P.importValue p s "default" = some (.renderer r)) :
    P.mountComp fuel cur p =
      enter cur (some r) fun g => P.mountNodes fuel (clientModule p c (.module s)) g c.fragment := by
  obtain ⟨m, hm⟩ := (compileClient_iff P p c).mpr herr
  obtain ⟨h1, h2⟩ := compileClient_ok P p c hm
  have hren : m.renderer = .module s := (Except.ok.inj (hs.symm.trans h1)).symm
  have hl := link_renderer P p c hm s hren
  rw [mountComp_ok P fuel cur p c hf hm]
  unfold Project.instanceRenderer
  rw [hren, hl, hr]
  rw [h2, hren]
  rfl

/-- renderer.select.default-export: when the module that the specifier denotes has no default export
    that is a renderer (or there is no such module), the component is not rendered: no other export
    is used. -/
theorem mount_no_default (hf : P.file p = some (.component c)) (herr : P.errors p c = [])
    (s : String) (hs : (P.rendererModule p c).2 = .ok (.module s))
    (hr : ∀ r, P.importValue p s "default" ≠ some (.renderer r)) :
    P.mountComp fuel cur p = .error (.link "renderer") := by
  obtain ⟨m, hm⟩ := (compileClient_iff P p c).mpr herr
  obtain ⟨h1, h2⟩ := compileClient_ok P p c hm
  have hren : m.renderer = .module s := (Except.ok.inj (hs.symm.trans h1)).symm
  have hl := link_renderer P p c hm s hren
  rw [mountComp_ok P fuel cur p c hf hm]
  unfold Project.instanceRenderer
  rw [hren, hl]
  cases hv : P.importValue p s "default" with
  | none => rfl
  | some v => cases v with
    | renderer r => exact absurd hv (hr r)
    | _ => rfl

/-- **A DOM component is rendered by the DOM**: when ComponentRendererModule returns null, the
    content is rendered with the DOM as the current renderer, whatever renderer is current where the
    component is used. -/
theorem mount_dom (hf : P.file p = some (.component c)) (herr : P.errors p c = [])
    (hs : (P.rendererModule p c).2 = .ok .null) :
    P.mountComp fuel cur p =
      enter cur (some .dom) fun g => P.mountNodes fuel (clientModule p c .null) g c.fragment := by
  obtain ⟨m, hm⟩ := (compileClient_iff P p c).mpr herr
  obtain ⟨h1, h2⟩ := compileClient_ok P p c hm
  have hren : m.renderer = .null := (Except.ok.inj (hs.symm.trans h1)).symm
  rw [mountComp_ok P fuel cur p c hf hm]
  unfold Project.instanceRenderer
  rw [hren, h2, hren]
  rfl

/-- renderer.select.true, for an instance: with the option `true`, a component without the
    attribute is rendered by the DOM. -/
theorem mount_true (hf : P.file p = some (.component c)) (herr : P.errors p c = [])
    (ho : P.opt = .value (.bool true)) (hattr : optAttr c "customRenderer" = none) :
    P.mountComp fuel cur p =
      enter cur (some .dom) fun g => P.mountNodes fuel (clientModule p c .null) g c.fragment :=
  mount_dom P fuel cur p c hf herr (by
    unfold Project.rendererModule; rw [ho, select_true _ _ _ hattr])

/-- renderer.select.string, for an instance: with a String option, a component without the attribute
    is rendered by the default export of the module that this String denotes. -/
theorem mount_string (hf : P.file p = some (.component c)) (herr : P.errors p c = []) (s : String)
    (ho : P.opt = .value (.string s)) (hrel : Options.isRelativePath s = false)
    (hattr : optAttr c "customRenderer" = none) (r : Rd)
    (hr : P.importValue p s "default" = some (.renderer r)) :
    P.mountComp fuel cur p =
      enter cur (some r) fun g => P.mountNodes fuel (clientModule p c (.module s)) g c.fragment :=
  mount_custom P fuel cur p c hf herr s (by
    unfold Project.rendererModule; rw [ho, select_string _ _ _ s hrel hattr]) r hr

/-- renderer.select.function, for an instance: with a function option, a component without the
    attribute is rendered by the default export of the module that the String returned for its
    filename denotes. -/
theorem mount_function (hf : P.file p = some (.component c)) (herr : P.errors p c = [])
    (f : OptValue → OptValue) (ho : P.opt = .fn f) (hattr : optAttr c "customRenderer" = none)
    (s : String) (hs : f (.object [⟨"filename", .string (fileName p)⟩]) = .string s) (r : Rd)
    (hr : P.importValue p s "default" = some (.renderer r)) :
    P.mountComp fuel cur p =
      enter cur (some r) fun g => P.mountNodes fuel (clientModule p c (.module s)) g c.fragment :=
  mount_custom P fuel cur p c hf herr s (by
    unfold Project.rendererModule; rw [ho, select_function _ _ _ f hattr, hs]; rfl) r hr

/-- renderer.select.function, for an instance: when the function returns null for its filename, the
    component is rendered by the DOM. -/
theorem mount_function_null (hf : P.file p = some (.component c)) (herr : P.errors p c = [])
    (f : OptValue → OptValue) (ho : P.opt = .fn f) (hattr : optAttr c "customRenderer" = none)
    (hs : f (.object [⟨"filename", .string (fileName p)⟩]) = .null) :
    P.mountComp fuel cur p =
      enter cur (some .dom) fun g => P.mountNodes fuel (clientModule p c .null) g c.fragment :=
  mount_dom P fuel cur p c hf herr (by
    unfold Project.rendererModule; rw [ho, select_function _ _ _ f hattr, hs]; rfl)

/-- A component that compiles and has a `customRenderer` attribute has the renderer module of its
    attribute, whatever the option is. -/
theorem rendererModule_attribute (herr : P.errors p c = []) (a : Attribute)
    (hattr : optAttr c "customRenderer" = some a) :
    P.rendererModule p c = ([], attrModule (P.syn p) a) := by
  obtain ⟨m, hm⟩ := rendererModule_of_no_errors (P.syn p) (P.st p) (P.jc p) P.base P.async P.opt
    (fileName p) c [] herr
  have hacc := accepted_of_ok _ _ _ _ hm
  refine select_attribute (P.syn p) P.opt (fileName p) c a ?_ hacc hattr
  cases hd : (P.opt.at (fileName p)).isDefined with
  | true => rfl
  | false => simp [rendererModuleOf, hd, hattr] at hm

/-- renderer.select.attribute, for an instance: whatever the option is, a component with the String
    `s` as its `customRenderer` attribute is rendered by the default export of the module that `s`
    denotes. -/
theorem mount_attribute (hf : P.file p = some (.component c)) (herr : P.errors p c = [])
    (a : Attribute) (hattr : optAttr c "customRenderer" = some a) (s : String)
    (hs : attrModule (P.syn p) a = .ok (.module s)) (r : Rd)
    (hr : P.importValue p s "default" = some (.renderer r)) :
    P.mountComp fuel cur p =
      enter cur (some r) fun g => P.mountNodes fuel (clientModule p c (.module s)) g c.fragment :=
  mount_custom P fuel cur p c hf herr s (by rw [rendererModule_attribute P p c herr a hattr, hs]) r hr

/-- renderer.select.attribute-null, for an instance: whatever the option is, a component with the
    attribute `customRenderer={null}` is rendered by the DOM. -/
theorem mount_attribute_null (hf : P.file p = some (.component c)) (herr : P.errors p c = [])
    (a : Attribute) (hattr : optAttr c "customRenderer" = some a)
    (hs : attrModule (P.syn p) a = .ok .null) :
    P.mountComp fuel cur p =
      enter cur (some .dom) fun g => P.mountNodes fuel (clientModule p c .null) g c.fragment :=
  mount_dom P fuel cur p c hf herr (by rw [rendererModule_attribute P p c herr a hattr, hs])

end mount

/-! ## Which renderer creates each node -/

theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : x.bind f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

mutual
/-- A tree rendered with the current renderer `cur`: every element outside a crossing was created by
    `cur`, and the content of a crossing by its guest renderer, which is another one. -/
def madeBy (cur : Rd) : HTree → Prop
  | .text _ => True
  | .raw _ => True
  | .el by' _ ks => by' = cur ∧ madeByL cur ks
  | .cross _ g ks => g ≠ cur ∧ madeByL g ks

/-- `madeBy` for each tree of a list. -/
def madeByL (cur : Rd) : List HTree → Prop
  | [] => True
  | t :: ts => madeBy cur t ∧ madeByL cur ts
end

theorem madeByL_append (cur : Rd) : ∀ a b : List HTree,
    madeByL cur (a ++ b) ↔ madeByL cur a ∧ madeByL cur b
  | [], b => by simp [madeByL]
  | x :: a, b => by simp [madeByL, madeByL_append cur a b, and_assoc]

theorem enter_makers {cur : Rd} {g : Option Rd} {body : Rd → Except MErr (List HTree)}
    {hs : List HTree} (h : enter cur g body = .ok hs)
    (hb : ∀ r ks, body r = .ok ks → madeByL r ks) : madeByL cur hs := by
  unfold enter at h
  split at h
  · exact hb _ _ h
  · rename_i r
    split at h
    · rename_i hp
      rw [place_inPlace_iff] at hp
      subst hp
      exact hb _ _ h
    · cases h
    · rename_i hne _
      have hrc : r ≠ cur := fun e => hne ((place_inPlace_iff cur r).mpr e)
      obtain ⟨ks, hk, h⟩ := bind_ok h
      cases h
      exact ⟨⟨hrc, hb _ _ hk⟩, trivial⟩

theorem mountWith_makers (P : Project)
    {rec : ClientModule → Rd → List Node → Except MErr (List HTree)}
    (ih : ∀ m cur ns hs, rec m cur ns = .ok hs → madeByL cur hs) {cur : Rd} {p : Path}
    {hs : List HTree} (h : P.mountWith rec cur p = .ok hs) : madeByL cur hs := by
  unfold Project.mountWith at h
  split at h
  · split at h
    · cases h
    · obtain ⟨g, -, h⟩ := bind_ok h
      exact enter_makers h (fun r ks hk => ih _ _ _ _ hk)
  · cases h

/-- **Every element is created by the renderer of its component** (renderer.construct.components,
    renderer.select.default-export): in any mount, the elements of a component outside its crossings
    are created by the renderer that is current for it. -/
theorem mount_makers (P : Project) : ∀ (n : Nat) (m : ClientModule) (cur : Rd) (ns : List Node)
    (hs : List HTree), P.mountNodes n m cur ns = .ok hs → madeByL cur hs := by
  intro n
  induction n with
  | zero => intro m cur ns hs h; cases h
  | succ n ih =>
    intro m cur ns hs h
    cases ns with
    | nil => cases h; trivial
    | cons x xs =>
      unfold Project.mountNodes at h
      obtain ⟨a, ha, h⟩ := bind_ok h
      obtain ⟨b, hb, h⟩ := bind_ok h
      cases h
      refine (madeByL_append cur a b).mpr ⟨?_, ih _ _ _ _ hb⟩
      unfold Project.mountNode at ha
      split at ha
      · cases ha; simp [madeByL, madeBy]
      · split at ha
        · cases ha; simp [madeByL, madeBy]
        · cases ha
      · split at ha
        · cases ha
        · split at ha
          · obtain ⟨ks, hk, ha⟩ := bind_ok ha
            cases ha
            exact ⟨⟨rfl, ih _ _ _ _ hk⟩, trivial⟩
          · split at ha
            · cases ha
            · split at ha
              · exact mountWith_makers P ih ha
              · cases ha
          · cases ha
      · cases ha

/-- `mount_makers` for a component: in a crossing, the elements are created by the renderer of the
    component inside it. -/
theorem mountComp_makers (P : Project) (fuel : Nat) (cur : Rd) (p : Path) (hs : List HTree)
    (h : P.mountComp fuel cur p = .ok hs) : madeByL cur hs :=
  mountWith_makers P (mount_makers P fuel) h

/-! ## The option `true` and no option -/

/-- A client module without the renderer module: what the two compilations share. -/
def ClientModule.same (a b : ClientModule) : Prop :=
  a.path = b.path ∧ a.imports = b.imports ∧ a.template = b.template

section optTrue
variable (P : Project)
  (hall : ∀ p c, P.file p = some (.component c) → optAttr c "customRenderer" = none)
include hall

theorem compile_true (p : Path) (c : Component) (hf : P.file p = some (.component c)) :
    (∃ e, (P.withOpt (.value (.bool true))).compileClient p c = .error e ∧
        (P.withOpt (.value .undefined)).compileClient p c = .error e) ∨
      ((P.withOpt (.value (.bool true))).compileClient p c = .ok (clientModule p c .null) ∧
        (P.withOpt (.value .undefined)).compileClient p c = .ok (clientModule p c .unset)) := by
  have hattr := hall p c hf
  have he : (P.withOpt (.value (.bool true))).errors p c =
      (P.withOpt (.value .undefined)).errors p c := by
    unfold Project.errors Project.options Project.withOpt
    simp only
    rw [checkAll_true (P.syn p) (P.st p) (P.jc p) P.base P.async (fileName p) [] c hattr]
  have h1 : ((P.withOpt (.value (.bool true))).rendererModule p c).2 = .ok .null := by
    unfold Project.rendererModule Project.withOpt
    simp only
    rw [select_true _ _ _ hattr]
  have h2 : ((P.withOpt (.value .undefined)).rendererModule p c).2 = .ok .unset := by
    unfold Project.rendererModule Project.withOpt
    simp [rendererModuleOf, ROpt.at, OptValue.isDefined, hattr]
  unfold Project.compileClient
  rw [he]
  split
  · right; simp only [h1, h2]; exact ⟨trivial, trivial⟩
  · left; exact ⟨_, rfl, rfl⟩

theorem mountWith_true
    (rec rec' : ClientModule → Rd → List Node → Except MErr (List HTree))
    (ih : ∀ m m' ns, m.same m' → rec m .dom ns = rec' m' .dom ns) (p : Path) :
    (P.withOpt (.value (.bool true))).mountWith rec .dom p =
      (P.withOpt (.value .undefined)).mountWith rec' .dom p := by
  unfold Project.mountWith
  have hfile : (P.withOpt (.value (.bool true))).file p =
      (P.withOpt (.value .undefined)).file p := rfl
  rw [hfile]
  cases hc : (P.withOpt (.value .undefined)).file p with
  | none => rfl
  | some f => cases f with
    | js es => rfl
    | component c =>
      simp only
      rcases compile_true P hall p c hc with ⟨e, h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2]
        exact ih _ _ _ ⟨rfl, rfl, rfl⟩

theorem mountNodes_true : ∀ (n : Nat) (m m' : ClientModule) (ns : List Node), m.same m' →
    (P.withOpt (.value (.bool true))).mountNodes n m .dom ns =
      (P.withOpt (.value .undefined)).mountNodes n m' .dom ns := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro m m' ns hsame
    cases ns with
    | nil => rfl
    | cons x xs =>
      unfold Project.mountNodes
      rw [ih m m' xs hsame]
      congr 1
      obtain ⟨s1, s2, s3⟩ := hsame
      have hlink : ∀ name, (P.withOpt (.value (.bool true))).link m.path m.imports name =
          (P.withOpt (.value .undefined)).link m'.path m'.imports name := by
        intro name; rw [s1, s2]; rfl
      cases x with
      | element e =>
        unfold Project.mountNode
        simp only [hlink, ih m m' e.children ⟨s1, s2, s3⟩, mountWith_true P hall _ _ ih]
      | htmlTag t =>
        unfold Project.mountNode
        simp only [s1]
        rfl
      | _ => rfl

/-- **renderer.select.true: "it renders to the DOM exactly as without the option"**: a project
    without `customRenderer` attributes, compiled with the option `true`, fails with the same
    compile errors or mounts exactly the same content as the project compiled without the option,
    for every component, template and nesting of components. -/
theorem project_true (fuel : Nat) (p : Path) :
    (P.withOpt (.value (.bool true))).mountComp fuel .dom p =
      (P.withOpt (.value .undefined)).mountComp fuel .dom p :=
  mountWith_true P hall _ _ (mountNodes_true P hall fuel) p

end optTrue

/-! ## `createRenderer` -/

theorem selectEntry_renderer (conds : List String) : selectEntry conds rendererEntry =
    some (Full.resolveSvelte conds) := by
  unfold rendererEntry Full.resolveSvelte
  cases h1 : conds.contains "browser" <;> cases h2 : conds.contains "svelte-custom-renderer" <;>
    simp only [selectEntry, h1, h2] <;> rfl

/-- **renderer.module.create-renderer**: where `svelte` resolves to its client implementation (the
    condition `browser` or `svelte-custom-renderer` is set), `createRenderer` returns its first
    argument, the same value, for every type of JavaScript values, every argument and whatever
    other arguments follow. -/
theorem createRenderer_client {V : Type} (conds : List String) (undef r : V) (rest : List V)
    (h : "browser" ∈ conds ∨ "svelte-custom-renderer" ∈ conds) :
    callRendererExport conds "createRenderer" undef (r :: rest) = some (.ok r) := by
  unfold callRendererExport
  rw [selectEntry_renderer]
  have : Full.resolveSvelte conds = .client := by
    unfold Full.resolveSvelte
    rcases h with h | h <;> simp [h]
  rw [this]
  rfl

/-- **renderer.server.module-stub**: where `svelte` resolves to its server implementation (neither
    condition is set), every call of `createRenderer` throws
    `custom_renderer_unavailable_on_server`, whatever its arguments are. -/
theorem createRenderer_server {V : Type} (conds : List String) (undef : V) (args : List V)
    (h1 : "browser" ∉ conds) (h2 : "svelte-custom-renderer" ∉ conds) :
    callRendererExport conds "createRenderer" undef args =
      some (.error "custom_renderer_unavailable_on_server") := by
  unfold callRendererExport
  rw [selectEntry_renderer]
  have : Full.resolveSvelte conds = .server := by
    unfold Full.resolveSvelte
    simp [h1, h2]
  rw [this]
  rfl

/-- renderer.module.create-renderer, in a project: a renderer module may pass its renderer to
    `createRenderer` or not; the renderer of the components that use it is the same. -/
theorem exportValue_created (r : Rd) : exportValue (.renderer true r) = exportValue (.renderer false r) := by
  simp only [exportValue]
  rw [createRenderer_client ["browser"] _ _ _ (by simp)]

end SvelteElements.Pkg22CustomRenderers01
