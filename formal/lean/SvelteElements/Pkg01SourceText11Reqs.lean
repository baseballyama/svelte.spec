/-
  Annex D.12 (SvelteElements), work package 01-source-text-11, part 4: the requirements of
  sec-compile-options-errors and sec-compile-options-warnings, for `compile` and `compileModule`, which the
  subcommand `pkg-01-source-text-11` runs: for every component or module, every options object, every function
  in it, and all answers of the oracles.

  * options.compile.unrecognised: `unrecognised`, `unrecognised_module`, `unrecognised_iff`
  * options.compile.invalid-value: `invalid_value`, `invalid_value_module`, `invalid_fault_iff`
  * options.compile.custom-renderer-value: `renderer_value`, `renderer_value_module`
  * options.compile.removed: `removed`, `removed_iff`
  * options.compile.css-value, options.compile.css-function, options.compile.css-unused: `css_value`,
    `css_function`, `css_unused`
  * options.compile.custom-element-function: `custom_element_function`
  * options.compile.custom-renderer-function: `renderer_function`, `renderer_function_unused`
  * options.compile.removed-warning: `removed_warning`, `removed_option_inert`
  * options.compile.deprecated-warning: `deprecated_warning`
  * options.compile.warning-filter: `warning_filter`, `warning_filter_module`, `filtered_not_reported`
-/
import SvelteElements.Pkg01SourceText11Lemmas

namespace SvelteElements.Pkg01SourceText11

open SvelteCore SvelteStatic SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Pkg01SourceText11
open SvelteElements.Pkg22CustomRenderers01 (callArg optAttr a11yOption validate_object_congr)

/-! ## A rejected options object -/

/-- The options object `o` is rejected with the code `k`, and `ds` is all that the compilation reports: `k` is the
    code of a fault of the object, one error with the code of a fault is the only diagnostic (when there is more
    than one fault, which one is implementation-defined, sec-validatecompileoptions), and it is `k` when
    all faults have this code. -/
def Rejects (sch : Schema) (o : OptValue) (ds : List UDiag) (k : XCode) : Prop :=
  Fault sch o k ∧ (∃ k', Fault sch o k' ∧ ds = [optionDiag (.ext k')]) ∧
    ((∀ k', Fault sch o k' → k' = k) → ds = [optionDiag (.ext k)])

/-- The names of the codes, and that they are errors: a component or module with one is rejected. -/
theorem error_codes :
    [optionDiag (.ext .options_unrecognised), optionDiag (.ext .options_invalid_value),
      optionDiag (.ext .options_removed)].map (fun d => (d.code.name, d.severity)) =
    [("options_unrecognised", .error), ("options_invalid_value", .error), ("options_removed", .error)] := rfl

/-- **An options object with a fault is rejected, whatever the source text** (sec-compile-options-errors). -/
theorem rejects (i : Input) (c : Component) {k : XCode} (h : Fault component i.object k) :
    Rejects component i.object (compile i c).diagnostics k := by
  have key : ∃ k', Fault component i.object k' ∧ (compile i c).diagnostics = [optionDiag (.ext k')] := by
    cases hv : Options.validate i.object with
    | ok ws => exact absurd h ((validate_ok_iff _).mp ⟨ws, hv⟩ k)
    | error k' => exact ⟨k', validate_error hv, by unfold compile; rw [hv]⟩
  refine ⟨h, key, fun hk => ?_⟩
  obtain ⟨k', hf, hd⟩ := key
  rw [hd, hk k' hf]

/-- The same for a module compilation. -/
theorem rejects_module (i : ModInput) {k : XCode} (h : Fault module i.object k) :
    Rejects module i.object (compileModule i) k := by
  have key : ∃ k', Fault module i.object k' ∧ compileModule i = [optionDiag (.ext k')] := by
    cases hv : validateModule i.object with
    | ok ws => exact absurd h ((validateModule_ok_iff _).mp ⟨ws, hv⟩ k)
    | error k' => exact ⟨k', validateModule_error hv, by unfold compileModule; rw [hv]⟩
  refine ⟨h, key, fun hk => ?_⟩
  obtain ⟨k', hf, hd⟩ := key
  rw [hd, hk k' hf]

/-! ## options.compile.unrecognised -/

/-- An unknown name in the options object, at the top level, in `experimental`, or (for a component, whose
    compilation validates `compatibility`) in `compatibility`; the names of %Object.prototype% are left out. -/
inductive UnknownName (sch : Schema) (o : PVal) : Prop
  | top {ks : List String} {k : String} (h : o.keys = some ks) (hk : k ∈ ks) (hn : k ∉ allNames)
      (hp : k ∉ Options.prototypeNames)
  | experimental {ks : List String} {k : String} (h : (o.get "experimental").keys = some ks) (hk : k ∈ ks)
      (hn : k ∉ ["async", "customRenderer"]) (hp : k ∉ Options.prototypeNames)
  | compatibility {ks : List String} {k : String} (hs : sch = component)
      (h : (o.get "compatibility").keys = some ks) (hk : k ∈ ks) (hn : k ≠ "componentApi")
      (hp : k ∉ Options.prototypeNames)

theorem nested_unknown {rows : List (String × Options.Accept)} {v : PVal} {a : OptValue} {ks : List String}
    {k : String} (h : v.keys = some ks) (hk : k ∈ ks) (hn : k ∉ rows.map (·.1))
    (hp : k ∉ Options.prototypeNames) :
    v.at a ≠ .undefined ∧ NestedFault rows (v.at a) .options_unrecognised := by
  obtain ⟨ps, hv, rfl⟩ := (keys_at a v ks).mp h
  obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hk
  exact ⟨by rw [hv]; exact fun h => (nomatch h), .unrecognised hv hp' hn hp⟩

theorem nested_unknown_inv {rows : List (String × Options.Accept)} {v : PVal} {a : OptValue}
    (h : NestedFault rows (v.at a) .options_unrecognised) : ∃ ks k, v.keys = some ks ∧ k ∈ ks ∧
      k ∉ rows.map (·.1) ∧ k ∉ Options.prototypeNames := by
  generalize hk : XCode.options_unrecognised = k at h
  cases h with
  | notObject | value => cases hk
  | @unrecognised ps p h hp hn ho =>
    exact ⟨_, p.key, (keys_at a v _).mpr ⟨ps, h, rfl⟩, List.mem_map_of_mem hp, hn, ho⟩

/-- **options.compile.unrecognised, as a property of the object**: the object has the fault
    `options_unrecognised` exactly when it has an unknown name. -/
theorem unrecognised_iff {sch : Schema} (hs : sch = component ∨ sch = module) (o : PVal) (a : OptValue) :
    Fault sch (o.at a) .options_unrecognised ↔ UnknownName sch o := by
  have hnames : sch.names = allNames := by rcases hs with rfl | rfl <;> rfl
  have hexp : ("experimental", Options.Accept.experimental) ∈ sch.rows := by
    rcases hs with rfl | rfl <;>
      simp [component, module, Options.topRows, moduleRows, moduleRowNames]
  constructor
  · intro h
    generalize hk : XCode.options_unrecognised = k at h
    cases h with
    | notObject | value | removed => cases hk
    | @unrecognised ps p h hp hn ho =>
      exact .top ((keys_at a o _).mpr ⟨ps, h, rfl⟩) (List.mem_map_of_mem hp) (hnames ▸ hn) ho
    | @nested k ac rows e hr hn hd hf =>
      subst hk
      rw [← at_get] at hf
      obtain ⟨ks, k', h1, h2, h3, h4⟩ := nested_unknown_inv hf
      have hmem : (k, ac) ∈ Options.topRows := by
        rcases hs with rfl | rfl
        · exact hr
        · exact (List.mem_filter.mp hr).1
      have hk : k = "experimental" ∧ ac = .experimental ∨ k = "compatibility" ∧ ac = .compatibility := by
        simp only [Options.topRows, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
        rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first
            | (cases hn; done)
            | exact .inl ⟨rfl, rfl⟩
            | exact .inr ⟨rfl, rfl⟩
      rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases hn; exact .experimental h1 h2 h3 h4
      · cases hn
        rcases hs with rfl | rfl
        · exact .compatibility rfl h1 h2 (by simpa [Options.compatibilityRows] using h3) h4
        · exact absurd (List.mem_filter.mp hr).2 (by decide)
  · intro h
    cases h with
    | top h hk hn hp =>
      obtain ⟨ps, hv, rfl⟩ := (keys_at a o _).mp h
      obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hk
      exact .unrecognised hv hp' (hnames ▸ hn) hp
    | experimental h hk hn hp =>
      obtain ⟨h1, h2⟩ := nested_unknown (rows := Options.experimentalRows) (a := a) h hk hn hp
      rw [at_get] at h1 h2
      exact .nested hexp rfl h1 h2
    | compatibility hs h hk hn hp =>
      obtain ⟨h1, h2⟩ := nested_unknown (rows := Options.compatibilityRows) (a := a) h hk
        (by simpa [Options.compatibilityRows] using hn) hp
      rw [at_get] at h1 h2
      subst hs
      exact .nested (a := .compatibility) (show _ ∈ Options.topRows by simp [Options.topRows]) rfl h1 h2

/-- **options.compile.unrecognised**, component compilation: an option name that is not in the schema, at the
    top level or inside `experimental` or `compatibility`, is rejected with `options_unrecognised`. -/
theorem unrecognised (i : Input) (c : Component) (h : UnknownName component i.options) :
    Rejects component i.object (compile i c).diagnostics .options_unrecognised :=
  rejects i c ((unrecognised_iff (.inl rfl) i.options _).mpr h)

/-- **options.compile.unrecognised**, module compilation: at the top level or inside `experimental`. (A module
    compilation does not validate the value of the component-only option `compatibility`,
    sec-validatecompileoptions step 3.b, `SvelteStatic.Unified.validateModule_componentOnly`.) -/
theorem unrecognised_module (i : ModInput) (h : UnknownName module i.options) :
    Rejects module i.object (compileModule i) .options_unrecognised :=
  rejects_module i ((unrecognised_iff (.inr rfl) i.options _).mpr h)

/-! ## options.compile.invalid-value, options.compile.custom-renderer-value -/

/-- A value of `experimental.customRenderer` that is not accepted (options.compile.custom-renderer-value):
    not `true`, a String or a function, or a String that is a relative path. -/
def BadRenderer (v : OptValue) : Prop :=
  v ≠ .undefined ∧ v ≠ .bool true ∧ (∀ r, v ≠ .function r) ∧ ∀ s, v = .string s → Relative s

/-- The list of options.compile.invalid-value, with the options object `o` and the names `S` of the options that
    the compilation validates. A value that is undefined is never invalid. -/
inductive BadOption (S : List String) (o : OptValue) : Prop
  | notObject (h : ∀ ps, o ≠ .object ps)
  | boolean {k : String} (hk : k ∈ ["dev", "preserveComments", "preserveWhitespace", "discloseVersion", "hmr",
      "modernAst", "accessors", "immutable"]) (hs : k ∈ S) (hd : o.get k ≠ .undefined)
      (hb : ∀ b, o.get k ≠ .bool b)
  | customElement (hs : "customElement" ∈ S) (hd : o.get "customElement" ≠ .undefined)
      (hb : ∀ b, o.get "customElement" ≠ .bool b) (hf : ∀ r, o.get "customElement" ≠ .function r)
  | oneOf {k : String} {l : List String}
      (hk : (k, l) ∈ [("namespace", ["html", "svg", "mathml"]), ("fragments", ["html", "tree"])]) (hs : k ∈ S)
      (hd : o.get k ≠ .undefined) (hb : ∀ s ∈ l, o.get k ≠ .string s)
  | string {k : String} (hk : k ∈ ["filename", "rootDir", "name", "cssOutputFilename", "outputFilename"])
      (hs : k ∈ S) (hd : o.get k ≠ .undefined) (hb : ∀ s, o.get k ≠ .string s)
  | function {k : String} (hk : k ∈ ["warningFilter", "cssHash"]) (hs : k ∈ S) (hd : o.get k ≠ .undefined)
      (hb : ∀ r, o.get k ≠ .function r)
  | target (hs : "generate" ∈ S) (hd : o.get "generate" ≠ .undefined)
      (hb : ∀ s ∈ ["client", "server", "dom", "ssr"], o.get "generate" ≠ .string s)
      (hf : o.get "generate" ≠ .bool false)
  | nestedNotObject {k : String} (hk : k ∈ ["experimental", "compatibility"]) (hs : k ∈ S)
      (hd : o.get k ≠ .undefined) (hb : ∀ ps, o.get k ≠ .object ps)
  | async (hs : "experimental" ∈ S) (hd : (o.get "experimental").get "async" ≠ .undefined)
      (hb : ∀ b, (o.get "experimental").get "async" ≠ .bool b)
  | customRenderer (hs : "experimental" ∈ S) (hb : BadRenderer ((o.get "experimental").get "customRenderer"))
  | componentApi (hs : "compatibility" ∈ S) (hd : (o.get "compatibility").get "componentApi" ≠ .undefined)
      (h4 : (o.get "compatibility").get "componentApi" ≠ .number "4")
      (h5 : (o.get "compatibility").get "componentApi" ≠ .number "5")

theorem get_undefined {v : OptValue} {k : String} (h : v.get k ≠ .undefined) : v ≠ .undefined := by
  rintro rfl; exact h rfl

theorem badRenderer_iff (v : OptValue) :
    BadRenderer v ↔ v ≠ .undefined ∧ ¬Acceptable .customRenderer v := by
  unfold BadRenderer
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨h1, h2, h3⟩ h
    cases h with
    | rendererTrue => exact h1 rfl
    | rendererModule h => exact h (h3 _ rfl)
    | rendererFunction r => exact h2 r rfl
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl; exact h .rendererTrue
    · rintro r rfl; exact h (.rendererFunction r)
    · rintro s rfl
      exact Classical.byContradiction fun hr => h (.rendererModule hr)

/-- The options that a component and a module compilation validate. -/
def validated (sch : Schema) : List String := sch.rows.map (·.1)

theorem mem_rows_iff {sch : Schema} (hs : sch = component ∨ sch = module) (k : String) (a : Options.Accept) :
    (k, a) ∈ sch.rows ↔ (k, a) ∈ Options.topRows ∧ k ∈ validated sch := by
  rcases hs with rfl | rfl
  · exact ⟨fun h => ⟨h, List.mem_map.mpr ⟨_, h, rfl⟩⟩, fun h => h.1⟩
  · have hv : validated module = moduleRowNames := by decide
    rw [hv]
    show (k, a) ∈ moduleRows ↔ _
    simp [moduleRows]

set_option maxHeartbeats 1000000 in
/-- **options.compile.invalid-value and options.compile.custom-renderer-value, as a property of the object**: an
    options object has the fault `options_invalid_value` exactly when one of the values is not accepted; for a
    component and for a module compilation. -/
theorem invalid_fault_iff {sch : Schema} (hs : sch = component ∨ sch = module) (o : OptValue) :
    Fault sch o .options_invalid_value ↔ BadOption (validated sch) o := by
  constructor
  · intro h
    generalize hk : XCode.options_invalid_value = e at h
    cases h with
    | unrecognised | removed => cases hk
    | notObject h => exact .notObject h
    | @value k a hr hn hd hb =>
      obtain ⟨hm, hS⟩ := (mem_rows_iff hs k a).mp hr
      simp only [Options.topRows, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first
          | (cases hn; done)
          | (exact (hb (Acceptable.any _)).elim)
          | (exact (hb (Acceptable.css _)).elim)
          | exact .boolean (by decide) hS hd fun b h => hb (by rw [h]; exact .bool b)
          | exact .string (by decide) hS hd fun b h => hb (by rw [h]; exact .string b)
          | exact .function (by decide) hS hd fun b h => hb (by rw [h]; exact .function b)
          | exact .oneOf (l := ["html", "svg", "mathml"]) (by decide) hS hd fun s hs h => hb (by rw [h]; exact .oneOf hs)
          | exact .oneOf (l := ["html", "tree"]) (by decide) hS hd fun s hs h => hb (by rw [h]; exact .oneOf hs)
          | exact .customElement hS hd (fun b h => hb (by rw [h]; exact .customElement b))
              (fun r h => hb (by rw [h]; exact .customElementFunction r))
          | exact .target hS hd (fun s hs h => hb (by rw [h]; exact .target hs)) (fun h => hb (by rw [h]; exact .noCode))
    | @nested k a rows e hr hn hd hf =>
      subst hk
      obtain ⟨hm, hS⟩ := (mem_rows_iff hs k a).mp hr
      have hcase : k = "experimental" ∧ rows = Options.experimentalRows ∨
          k = "compatibility" ∧ rows = Options.compatibilityRows := by
        simp only [Options.topRows, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first
            | (cases hn; done)
            | (cases hn; exact .inl ⟨rfl, rfl⟩)
            | (cases hn; exact .inr ⟨rfl, rfl⟩)
      generalize he : XCode.options_invalid_value = e at hf
      cases hf with
      | unrecognised => cases he
      | notObject h =>
        rcases hcase with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact .nestedNotObject (by decide) hS hd h
      | @value k' a' hr' hd' hb' =>
        rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [Options.experimentalRows, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
            or_false] at hr'
          rcases hr' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact .async hS hd' fun b h => hb' (by rw [h]; exact .bool b)
          · exact .customRenderer hS ((badRenderer_iff _).mpr ⟨hd', hb'⟩)
        · simp only [Options.compatibilityRows, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
            or_false] at hr'
          obtain ⟨rfl, rfl⟩ := hr'
          exact .componentApi hS hd' (fun h => hb' (by rw [h]; exact .componentApi4)) (fun h => hb' (by rw [h]; exact .componentApi5))
  · have row : ∀ k a, (k, a) ∈ Options.topRows → k ∈ validated sch → (k, a) ∈ sch.rows :=
      fun k a h1 h2 => (mem_rows_iff hs k a).mpr ⟨h1, h2⟩
    intro h
    cases h with
    | notObject h => exact .notObject h
    | @boolean k hk hS hd hb =>
      refine .value (k := k) (a := .bool) (row _ _ ?_ hS) rfl hd ?_
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Options.topRows]
      · intro h; generalize hv : o.get k = v at h; cases h with | bool b => exact hb b hv
    | customElement hS hd hb hf =>
      refine .value (a := .boolOrFunction) (row _ _ (by simp [Options.topRows]) hS) rfl hd ?_
      intro h; generalize hv : o.get _ = v at h
      cases h with
      | customElement b => exact hb b hv
      | customElementFunction r => exact hf r hv
    | @oneOf k l hk hS hd hb =>
      refine .value (k := k) (a := .strings l) (row _ _ ?_ hS) rfl hd ?_
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hk
        rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Options.topRows]
      · intro h; generalize hv : o.get k = v at h; cases h with | oneOf hs => exact hb _ hs hv
    | @string k hk hS hd hb =>
      refine .value (k := k) (a := .string) (row _ _ ?_ hS) rfl hd ?_
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl <;> simp [Options.topRows]
      · intro h; generalize hv : o.get k = v at h; cases h with | string b => exact hb b hv
    | @function k hk hS hd hb =>
      refine .value (k := k) (a := .function) (row _ _ ?_ hS) rfl hd ?_
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl <;> simp [Options.topRows]
      · intro h; generalize hv : o.get k = v at h; cases h with | function b => exact hb b hv
    | target hS hd hb hf =>
      refine .value (a := .generate) (row _ _ (by simp [Options.topRows]) hS) rfl hd ?_
      intro h; generalize hv : o.get _ = v at h
      cases h with
      | target hs => exact hb _ hs hv
      | noCode => exact hf hv
    | @nestedNotObject k hk hS hd hb =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl
      · exact .nested (row _ .experimental (by simp [Options.topRows]) hS) rfl hd (.notObject hb)
      · exact .nested (row _ .compatibility (by simp [Options.topRows]) hS) rfl hd (.notObject hb)
    | async hS hd hb =>
      refine .nested (row _ .experimental (by simp [Options.topRows]) hS) rfl (get_undefined hd)
        (.value (a := .bool) (by simp [Options.experimentalRows]) hd ?_)
      intro h; generalize hv : (o.get _).get _ = v at h; cases h with | bool b => exact hb b hv
    | customRenderer hS hb =>
      obtain ⟨hd, hb⟩ := (badRenderer_iff _).mp hb
      exact .nested (row _ .experimental (by simp [Options.topRows]) hS) rfl (get_undefined hd)
        (.value (a := .customRenderer) (by simp [Options.experimentalRows]) hd hb)
    | componentApi hS hd h4 h5 =>
      refine .nested (row _ .compatibility (by simp [Options.topRows]) hS) rfl (get_undefined hd)
        (.value (a := .componentApi) (by simp [Options.compatibilityRows]) hd ?_)
      intro h; generalize hv : (o.get _).get _ = v at h
      cases h with
      | componentApi4 => exact h4 hv
      | componentApi5 => exact h5 hv

/-- **options.compile.invalid-value**, component compilation: a value that is not accepted is rejected with
    `options_invalid_value`. -/
theorem invalid_value (i : Input) (c : Component) (h : BadOption (validated component) i.object) :
    Rejects component i.object (compile i c).diagnostics .options_invalid_value :=
  rejects i c ((invalid_fault_iff (.inl rfl) _).mpr h)

/-- **options.compile.invalid-value**, module compilation, for the options marked "Module". -/
theorem invalid_value_module (i : ModInput) (h : BadOption (validated module) i.object) :
    Rejects module i.object (compileModule i) .options_invalid_value :=
  rejects_module i ((invalid_fault_iff (.inr rfl) _).mpr h)

/-- **options.compile.custom-renderer-value**, component compilation. -/
theorem renderer_value (i : Input) (c : Component)
    (h : BadRenderer (((i.options.get "experimental").get "customRenderer").at (callArg i.filename))) :
    Rejects component i.object (compile i c).diagnostics .options_invalid_value := by
  rw [at_get, at_get] at h
  exact invalid_value i c (.customRenderer (by decide) h)

/-- **options.compile.custom-renderer-value**, module compilation. -/
theorem renderer_value_module (i : ModInput)
    (h : BadRenderer (((i.options.get "experimental").get "customRenderer").at (callArg i.filename))) :
    Rejects module i.object (compileModule i) .options_invalid_value := by
  rw [at_get, at_get] at h
  exact invalid_value_module i (.customRenderer (by decide) h)

/-! ## options.compile.removed -/

/-- The object has the fault `options_removed` exactly when one of the six options is present. -/
theorem removed_iff (o : OptValue) : Fault component o .options_removed ↔
    ∃ k ∈ ["legacy", "format", "tag", "sveltePath", "errorMode", "varsReport"], o.get k ≠ .undefined := by
  constructor
  · intro h
    generalize he : XCode.options_removed = e at h
    cases h with
    | removed hk hd => exact ⟨_, hk, hd⟩
    | nested hr hn hd hf => subst he; generalize he : XCode.options_removed = e at hf; cases hf <;> cases he
    | _ => cases he
  · rintro ⟨k, hk, hd⟩; exact .removed hk hd

/-- **options.compile.removed**: each of the six options is rejected with `options_removed` when its value is not
    undefined. -/
theorem removed (i : Input) (c : Component) {k : String}
    (hk : k ∈ ["legacy", "format", "tag", "sveltePath", "errorMode", "varsReport"])
    (hd : i.object.get k ≠ .undefined) :
    Rejects component i.object (compile i c).diagnostics .options_removed :=
  rejects i c ((removed_iff _).mpr ⟨k, hk, hd⟩)

/-! ## The errors of the function options -/

/-- `options_invalid_value` is reported for the component. -/
def Invalid (i : Input) (c : Component) : Prop :=
  optionDiag (.ext .options_invalid_value) ∈ (compile i c).diagnostics

/-- With a valid options object, `options_invalid_value` is reported exactly when the value of `css`, or the
    result of a function that is called, is not accepted. -/
theorem invalid_iff (i : Input) (c : Component) (hv : Valid i) : Invalid i c ↔
    CssBad i.options (callArg i.filename) c ∨ CeBad i.options (callArg i.filename) ∨
      RendererBad i.options (callArg i.filename) c := by
  unfold Invalid
  rw [option_mem i c hv rfl]
  have hp : passes i.options i.extra (optionDiag (.ext .options_invalid_value)) = true := rfl
  constructor
  · rintro ⟨_, h | ⟨_, h⟩⟩
    · exfalso
      obtain ⟨k, hk, he⟩ := List.mem_map.mp h
      rcases List.mem_append.mp hk with hk | hk
      · obtain ⟨r, hr, hr'⟩ := List.mem_filterMap.mp hk
        split at hr'
        · cases hr'
          simp only [Options.removedWarnings, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl <;> cases he
        · cases hr'
      · unfold Options.otherWarnings at hk
        simp only [List.mem_append] at hk
        rcases hk with (hk | hk) | hk <;> split at hk <;> first
          | (cases hk; done)
          | (rw [List.mem_singleton] at hk; subst hk; cases he)
    · exact h
  · exact fun h => ⟨hp, .inr ⟨rfl, h⟩⟩

/-- A component compilation with a valid options object that reports `options_invalid_value` is rejected: it has
    no resolved options, so no other check runs, and the code is an error. -/
theorem Invalid.rejected {i : Input} {c : Component} (h : Invalid i c) (hv : Valid i) :
    (compile i c).effective = none ∧ (optionDiag (.ext .options_invalid_value)).severity = .error := by
  have hb := (invalid_iff i c hv).mp h
  refine ⟨?_, rfl⟩
  unfold compile
  rw [validate_ok hv]
  dsimp only
  obtain ⟨_, _, _, ⟨_, hr⟩ | ⟨hn, _⟩⟩ := resolve_spec i.syn i.options i.filename c
  · rw [hr]
  · exact absurd hb hn

theorem calls_eq (i : Input) (c : Component) (hv : Valid i) :
    (compile i c).calls = (resolve i.syn i.options i.filename c).calls := by
  unfold compile
  rw [validate_ok hv]
  dsimp only
  split <;> rfl

theorem cssMode_none (v : OptValue) :
    cssMode v = none ↔ v ≠ .string "external" ∧ v ≠ .string "injected" := by
  constructor
  · intro h; constructor <;> (rintro rfl; cases h)
  · rintro ⟨h1, h2⟩
    unfold cssMode
    split
    · exact absurd rfl h1
    · exact absurd rfl h2
    · rfl

theorem asBool_none (v : OptValue) : asBool v = none ↔ ∀ b, v ≠ .bool b := by
  cases v <;> simp [asBool]

/-- **options.compile.css-value**: without a `css` attribute, a `css` value that is not a function and is not
    `"external"` or `"injected"` is rejected with `options_invalid_value`; and these two values and undefined
    are no reason for a rejection. -/
theorem css_value (i : Input) (c : Component) (hv : Valid i) (ha : optAttr c "css" = none)
    (hf : (i.options.get "css").asFn = none) :
    (i.object.get "css" ≠ .undefined → i.object.get "css" ≠ .string "external" →
      i.object.get "css" ≠ .string "injected" → Invalid i c) ∧
    (i.object.get "css" = .undefined ∨ i.object.get "css" = .string "external" ∨
      i.object.get "css" = .string "injected" → ¬CssBad i.options (callArg i.filename) c) := by
  have hi : input (i.options.get "css") (.string "external") (callArg i.filename) =
      orElse (i.object.get "css") (.string "external") := by
    unfold input; rw [hf, at_get]; rfl
  constructor
  · intro h0 h1 h2
    refine (invalid_iff i c hv).mpr (.inl ⟨ha, ?_⟩)
    rw [hi, cssMode_none]
    unfold orElse
    rw [(isDefined_iff _).mpr h0]
    exact ⟨h1, h2⟩
  · intro h hb
    have := hb.2
    rw [hi] at this
    rcases h with h | h | h <;> rw [h] at this <;> cases this

/-- **options.compile.css-function**: without a `css` attribute, a `css` function is called, once, with
    `{ filename }`; a result other than `"external"` and `"injected"` is rejected with `options_invalid_value`, and
    otherwise the result is the option of the component. -/
theorem css_function (i : Input) (c : Component) (hv : Valid i) (ha : optAttr c "css" = none)
    {f : OptValue → OptValue} (hf : (i.options.get "css").asFn = some f) :
    callsOf "css" (compile i c).calls = [.object [⟨"filename", .string i.filename⟩]] ∧
    (f (.object [⟨"filename", .string i.filename⟩]) ≠ .string "external" →
      f (.object [⟨"filename", .string i.filename⟩]) ≠ .string "injected" → Invalid i c) ∧
    ∀ e, (compile i c).effective = some e →
      cssMode (f (.object [⟨"filename", .string i.filename⟩])) = some e.css := by
  have hi : input (i.options.get "css") (.string "external") (callArg i.filename) =
      f (callArg i.filename) := by unfold input; rw [hf]
  obtain ⟨hs, _, _, hr⟩ := resolve_spec i.syn i.options i.filename c
  refine ⟨?_, fun h1 h2 => (invalid_iff i c hv).mpr (.inl ⟨ha, ?_⟩), fun e he => ?_⟩
  · rw [calls_eq i c hv, hs, css_calls, ha, hf]; rfl
  · rw [hi, cssMode_none]; exact ⟨h1, h2⟩
  · unfold compile at he
    rw [validate_ok hv] at he
    dsimp only at he
    rcases hr with ⟨_, hr⟩ | ⟨_, css, _, _, _, hc, _, _, _, hr⟩
    · rw [hr] at he; cases he
    · rw [hr] at he
      cases he
      dsimp only
      unfold resolveCss at hc
      rw [ha] at hc
      dsimp only at hc
      rw [evaluate_eq, hi] at hc
      show cssMode (f (callArg i.filename)) = some css
      cases hm : cssMode (f (callArg i.filename)) with
      | none => rw [hm] at hc; cases hc
      | some m => rw [hm] at hc; cases hc; rfl

/-- **options.compile.custom-element-function**: a `customElement` function is called once, with `{ filename }`,
    for every component, whatever attributes its `<svelte:options>` has (`c` is arbitrary), if the compilation
    gets that far, i.e. `css` is accepted; it is never called more than once; and a result that is not a
    Boolean is rejected with `options_invalid_value`. -/
theorem custom_element_function (i : Input) (c : Component) (hv : Valid i)
    {f : OptValue → OptValue} (hf : (i.options.get "customElement").asFn = some f) :
    (¬CssBad i.options (callArg i.filename) c →
      callsOf "customElement" (compile i c).calls = [.object [⟨"filename", .string i.filename⟩]]) ∧
    ((∀ b, f (.object [⟨"filename", .string i.filename⟩]) ≠ .bool b) → Invalid i c) ∧
    ∀ e, (compile i c).effective = some e →
      f (.object [⟨"filename", .string i.filename⟩]) = .bool e.customElement := by
  have hi : input (i.options.get "customElement") (.bool false) (callArg i.filename) =
      f (callArg i.filename) := by unfold input; rw [hf]
  obtain ⟨_, hs, _, hr⟩ := resolve_spec i.syn i.options i.filename c
  refine ⟨fun hb => ?_, fun h => (invalid_iff i c hv).mpr (.inr (.inl ?_)), fun e he => ?_⟩
  · rw [calls_eq i c hv, hs hb, ce_calls, hf]; rfl
  · unfold CeBad; rw [hi, asBool_none]; exact h
  · unfold compile at he
    rw [validate_ok hv] at he
    dsimp only at he
    rcases hr with ⟨_, hr⟩ | ⟨_, _, _, ce, _, _, _, hc, _, hr⟩
    · rw [hr] at he; cases he
    · rw [hr] at he
      cases he
      dsimp only
      unfold resolveCe at hc
      rw [evaluate_eq, hi] at hc
      show f (callArg i.filename) = .bool ce
      cases hm : f (callArg i.filename)
      case bool b => rw [hm] at hc; cases hc; rfl
      all_goals (rw [hm] at hc; cases hc)

/-- **options.compile.custom-renderer-function**, without a `customRenderer` attribute: the function is called
    once, with `{ filename }`, if the compilation gets that far; a result that is neither a String nor null
    (also undefined) is rejected with `options_invalid_value`. -/
theorem renderer_function (i : Input) (c : Component) (hv : Valid i) (ha : optAttr c "customRenderer" = none)
    {f : OptValue → OptValue} (hf : ((i.options.get "experimental").get "customRenderer").asFn = some f) :
    (¬CssBad i.options (callArg i.filename) c → ¬CeBad i.options (callArg i.filename) →
      callsOf "experimental.customRenderer" (compile i c).calls =
        [.object [⟨"filename", .string i.filename⟩]]) ∧
    ((∀ s, f (.object [⟨"filename", .string i.filename⟩]) ≠ .string s) →
      f (.object [⟨"filename", .string i.filename⟩]) ≠ .null → Invalid i c) := by
  obtain ⟨_, _, hs, _⟩ := resolve_spec i.syn i.options i.filename c
  refine ⟨fun h1 h2 => ?_, fun h1 h2 => (invalid_iff i c hv).mpr (.inr (.inr ⟨ha, f, hf, h1, h2⟩))⟩
  rw [calls_eq i c hv, hs h1 h2, renderer_calls, ha, hf]; rfl

/-! ## Options objects that differ in one option -/

theorem get_cons_ne {k k' : String} (h : k ≠ k') (v : PVal) (ps : List PProp) :
    (PVal.object (⟨k, v⟩ :: ps)).get k' = (PVal.object ps).get k' := by
  have : (k == k') = false := by simpa using h
  simp [PVal.get, this]

theorem get_cons_self (k : String) (v : PVal) (ps : List PProp) :
    (PVal.object (⟨k, v⟩ :: ps)).get k = v := by simp [PVal.get]

theorem oget_cons_ne {k k' : String} (h : k ≠ k') (v : OptValue) (ps : List OptProp) :
    (OptValue.object (⟨k, v⟩ :: ps)).get k' = (OptValue.object ps).get k' := by
  have : (k == k') = false := by simpa using h
  simp [OptValue.get, this]

theorem oget_cons_self (k : String) (v : OptValue) (ps : List OptProp) :
    (OptValue.object (⟨k, v⟩ :: ps)).get k = v := by simp [OptValue.get]

/-- The validation of two objects that differ in the value of one option that is neither removed nor deprecated nor
    `generate`, and whose values are validated alike. -/
theorem validate_cons (k : String) (v v' : OptValue) (ps : List OptProp)
    (hr : k ∉ Options.removedErrors ++ Options.removedWarnings.map (·.1) ++
      ["accessors", "immutable", "generate"])
    (hc : ∀ a, (k, a) ∈ Options.topRows → Options.checkValue a v = Options.checkValue a v') :
    Options.validate (.object (⟨k, v⟩ :: ps)) = Options.validate (.object (⟨k, v'⟩ :: ps)) := by
  simp only [Options.removedErrors, Options.removedWarnings, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hr
  have hg : ∀ k', k ≠ k' → (OptValue.object (⟨k, v⟩ :: ps)).get k' = (OptValue.object (⟨k, v'⟩ :: ps)).get k' :=
    fun k' h => by rw [oget_cons_ne h, oget_cons_ne h]
  refine validate_object_congr _ _ (by simp) ?_ ?_ ?_ ?_
  · refine foldlM_congr _ _ _ _ fun r hr acc => ?_
    obtain ⟨k', a⟩ := r
    by_cases h : k = k'
    · subst h
      dsimp only
      rw [oget_cons_self, oget_cons_self, hc a hr]
    · dsimp only; rw [hg k' h]
  · simp only [Options.removedErrors, List.any_cons, List.any_nil]
    rw [hg _ h1, hg _ h2, hg _ h3, hg _ h4, hg _ h5, hg _ h6]
  · simp only [Options.removedWarnings, List.filterMap_cons, List.filterMap_nil]
    rw [hg _ h7, hg _ h8, hg _ h9]
  · simp only [Options.otherWarnings]
    rw [hg _ h10, hg _ h11, hg _ h12]

/-- A compilation as a function of the validation, the resolution, the filter and the other checks. -/
def outcome (val : Except XCode (List AnyCode)) (r : Run Effective) (p : UDiag → Bool)
    (rest : Effective → List UDiag) : Outcome :=
  match val with
  | .error k => ⟨[], [optionDiag (.ext k)], none⟩
  | .ok ws =>
    match r.result with
    | .error k => ⟨r.calls, (ws.map optionDiag ++ [optionDiag (.ext k)]).filter p, none⟩
    | .ok e => ⟨r.calls, (ws.map optionDiag ++ rest e).filter p, some e⟩

theorem compile_eq (i : Input) (c : Component) : compile i c = outcome (Options.validate i.object)
    (resolve i.syn i.options i.filename c) (passes i.options i.extra) (fun e => rest i e c) := rfl

/-- The input with the property `k` with the value `v` before the properties `ps`: the options object has the
    value `v` for `k`, whatever `ps` has. -/
def withOption (i : Input) (k : String) (v : PVal) (ps : List PProp) : Input :=
  { i with options := .object (⟨k, v⟩ :: ps) }

/-- **options.compile.css-unused**: with a `css` attribute, the `css` compile option has no influence at all
    on the compilation: two arbitrary values `v` and `v'` (also `true`, `false`, `"none"`, a function, or
    undefined, which is the absent option) give the same outcome, so the option is not validated; and no
    `css` function is called. -/
theorem css_unused (i : Input) (c : Component) {a : Attribute} (ha : optAttr c "css" = some a) (v v' : PVal)
    (ps : List PProp) :
    compile (withOption i "css" v ps) c = compile (withOption i "css" v' ps) c ∧
      callsOf "css" (compile (withOption i "css" v ps) c).calls = [] := by
  have hval : Options.validate (withOption i "css" v ps).object = Options.validate (withOption i "css" v' ps).object := by
    refine validate_cons "css" _ _ _ (by decide) fun a h => ?_
    have : a = .css := by
      simp only [Options.topRows, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
      simpa using h
    subst this
    have : ∀ w, Options.checkValue .css w = .ok [] := by intro w; cases w <;> rfl
    rw [this, this]
  have hget : ∀ k, "css" ≠ k → (withOption i "css" v ps).options.get k = (withOption i "css" v' ps).options.get k := by
    intro k hk
    show (PVal.object _).get k = (PVal.object _).get k
    rw [get_cons_ne hk, get_cons_ne hk]
  have hres : resolve i.syn (withOption i "css" v ps).options i.filename c =
      resolve i.syn (withOption i "css" v' ps).options i.filename c := by
    unfold resolve
    dsimp only
    have h1 : ∀ o arg, resolveCss o arg c = .ret .injected := by
      intro o arg; unfold resolveCss; rw [ha]
    rw [h1, h1, hget "namespace" (by decide), hget "immutable" (by decide), hget "accessors" (by decide),
      hget "preserveWhitespace" (by decide), hget "experimental" (by decide)]
    unfold resolveRunes resolveCe resolveRenderer
    rw [hget "runes" (by decide), hget "customElement" (by decide), hget "experimental" (by decide)]
  have hpass : passes (withOption i "css" v ps).options i.extra = passes (withOption i "css" v' ps).options i.extra := by
    funext d; unfold passes; rw [hget "warningFilter" (by decide)]
  constructor
  · rw [compile_eq, compile_eq, hval]
    show outcome _ (resolve i.syn (withOption i "css" v ps).options i.filename c)
      (passes (withOption i "css" v ps).options i.extra) _ =
      outcome _ (resolve i.syn (withOption i "css" v' ps).options i.filename c)
      (passes (withOption i "css" v' ps).options i.extra) _
    rw [hres, hpass]; rfl
  · unfold compile
    split
    · rfl
    · dsimp only
      obtain ⟨hs, _⟩ := resolve_spec (withOption i "css" v ps).syn (withOption i "css" v ps).options
        (withOption i "css" v ps).filename c
      rw [css_calls, ha] at hs
      split <;> exact hs

/-- **options.compile.custom-renderer-function**, with a `customRenderer` attribute: the function is not called,
    and its result is not validated: two arbitrary functions `f` and `f'` give the same outcome. -/
theorem renderer_function_unused (i : Input) (c : Component) {a : Attribute}
    (ha : optAttr c "customRenderer" = some a) (f f' : OptValue → OptValue) (qs ps : List PProp) :
    let o := fun g : OptValue → OptValue => PVal.object (⟨"customRenderer", .fn g⟩ :: qs)
    compile (withOption i "experimental" (o f) ps) c = compile (withOption i "experimental" (o f') ps) c ∧
      callsOf "experimental.customRenderer" (compile (withOption i "experimental" (o f) ps) c).calls = [] := by
  intro o
  have hval : Options.validate (withOption i "experimental" (o f) ps).object =
      Options.validate (withOption i "experimental" (o f') ps).object := by
    refine validate_cons "experimental" _ _ _ (by decide) fun a h => ?_
    have : a = .experimental := by
      simp only [Options.topRows, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
      simpa using h
    subst this
    show Options.validateFlat Options.experimentalRows (.object (⟨"customRenderer", .function _⟩ :: _)) =
      Options.validateFlat Options.experimentalRows (.object (⟨"customRenderer", .function _⟩ :: _))
    simp only [Options.validateFlat, Options.experimentalRows, List.any_cons, List.any_nil,
      oget_cons_self, oget_cons_ne (show "customRenderer" ≠ "async" by decide)]
    rfl
  have hget : ∀ k, "experimental" ≠ k → (withOption i "experimental" (o f) ps).options.get k =
      (withOption i "experimental" (o f') ps).options.get k := by
    intro k hk
    show (PVal.object _).get k = (PVal.object _).get k
    rw [get_cons_ne hk, get_cons_ne hk]
  have hexp : ∀ g, (withOption i "experimental" (o g) ps).options.get "experimental" = o g :=
    fun g => get_cons_self _ _ _
  have hasync : (o f).get "async" = (o f').get "async" := by
    show (PVal.object _).get _ = (PVal.object _).get _
    rw [get_cons_ne (by decide), get_cons_ne (by decide)]
  have hcr : ∀ g, (o g).get "customRenderer" = .fn g := fun g => get_cons_self _ _ _
  have hren : ∀ g arg, resolveRenderer (withOption i "experimental" (o g) ps).options arg c =
      .ret (.function .null) := by
    intro g arg
    unfold resolveRenderer
    simp only [hexp, hcr, PVal.asFn, ha]
  have hres : resolve i.syn (withOption i "experimental" (o f) ps).options i.filename c =
      resolve i.syn (withOption i "experimental" (o f') ps).options i.filename c := by
    unfold resolve
    dsimp only
    rw [hren, hren, hget "namespace" (by decide), hget "immutable" (by decide), hget "accessors" (by decide),
      hget "preserveWhitespace" (by decide), hexp, hexp, hasync]
    unfold resolveRunes resolveCe resolveCss
    rw [hget "runes" (by decide), hget "customElement" (by decide), hget "css" (by decide)]
  have hpass : passes (withOption i "experimental" (o f) ps).options i.extra =
      passes (withOption i "experimental" (o f') ps).options i.extra := by
    funext d; unfold passes; rw [hget "warningFilter" (by decide)]
  constructor
  · rw [compile_eq, compile_eq, hval]
    show outcome _ (resolve i.syn (withOption i "experimental" (o f) ps).options i.filename c)
      (passes (withOption i "experimental" (o f) ps).options i.extra) _ =
      outcome _ (resolve i.syn (withOption i "experimental" (o f') ps).options i.filename c)
      (passes (withOption i "experimental" (o f') ps).options i.extra) _
    rw [hres, hpass]; rfl
  · have none : callsOf "experimental.customRenderer" (resolve (withOption i "experimental" (o f) ps).syn
        (withOption i "experimental" (o f) ps).options (withOption i "experimental" (o f) ps).filename c).calls = [] := by
      unfold callsOf
      rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
      intro k hk h
      have hk' : k.option = "experimental.customRenderer" := by simpa using h
      unfold resolve at hk
      dsimp only at hk
      rw [hren] at hk
      have mem_bind : ∀ {α β : Type} (m : Run α) (g : α → Run β), k ∈ (m.bind g).calls →
          k ∈ m.calls ∨ ∃ a, k ∈ (g a).calls := by
        intro α β m g h
        unfold Run.bind at h
        split at h
        · exact .inl h
        · rcases List.mem_append.mp h with h | h
          · exact .inl h
          · exact .inr ⟨_, h⟩
      rcases mem_bind _ _ hk with hk | ⟨_, hk⟩
      · rw [css_calls] at hk; split at hk <;> simp at hk; subst hk; simp at hk'
      rcases mem_bind _ _ hk with hk | ⟨_, hk⟩
      · rw [runes_calls _ _ _ _ k hk] at hk'; simp at hk'
      rcases mem_bind _ _ hk with hk | ⟨_, hk⟩
      · rw [ce_calls] at hk; split at hk <;> simp at hk; subst hk; simp at hk'
      rcases mem_bind _ _ hk with hk | ⟨_, hk⟩ <;> cases hk
    unfold compile
    split
    · rfl
    · dsimp only
      split <;> exact none

/-! ## The warnings of the options -/

/-- The three ignored options and their warnings (options.compile.removed-warning), with the names of the codes. -/
theorem removed_codes : Options.removedWarnings.map (fun r => (r.1, (optionDiag (.ext r.2)).code.name)) =
    [("loopGuardTimeout", "options_removed_loop_guard_timeout"),
     ("enableSourcemap", "options_removed_enable_sourcemap"), ("hydratable", "options_removed_hydratable")] ∧
    ∀ r ∈ Options.removedWarnings, (optionDiag (.ext r.2)).severity = .warning := by
  constructor
  · rfl
  · decide

theorem passes_warning (o : PVal) (extra : UDiag → List OptProp) (d : UDiag)
    (h : (o.get "warningFilter").asFn = none) : passes o extra d = true := by
  unfold passes; rw [h]; exact Bool.or_true _

/-- **options.compile.removed-warning**: for an options object without an error, the warning about
    `loopGuardTimeout`, `enableSourcemap` or `hydratable` is reported exactly when the option has a value other than
    undefined, unless `warningFilter` rejects it. -/
theorem removed_warning (i : Input) (c : Component) (hv : Valid i) {r : String × XCode}
    (hr : r ∈ Options.removedWarnings) :
    optionDiag (.ext r.2) ∈ (compile i c).diagnostics ↔ i.object.get r.1 ≠ .undefined ∧
      passes i.options i.extra (optionDiag (.ext r.2)) = true := by
  have ho : isOptionDiag (optionDiag (.ext r.2)) = true := by
    revert r; decide
  have hne : optionDiag (.ext r.2) ≠ optionDiag (.ext .options_invalid_value) := by
    revert r; decide
  rw [option_mem i c hv ho, and_comm]
  refine and_congr_left fun _ => ?_
  simp only [hne, false_and, or_false]
  rw [List.map_append, List.mem_append, ← isDefined_iff]
  constructor
  · rintro (h | h)
    · obtain ⟨k, hk, he⟩ := List.mem_map.mp h
      obtain ⟨r', hr', hk⟩ := List.mem_filterMap.mp hk
      split at hk
      · rename_i hd
        cases hk
        have : r' = r := by
          simp only [Options.removedWarnings, List.mem_cons, List.not_mem_nil, or_false] at hr hr'
          rcases hr with rfl | rfl | rfl <;> rcases hr' with rfl | rfl | rfl <;> first | rfl | cases he
        rw [← this]; exact hd
      · cases hk
    · exfalso
      obtain ⟨k, hk, he⟩ := List.mem_map.mp h
      unfold Options.otherWarnings at hk
      simp only [List.mem_append] at hk
      simp only [Options.removedWarnings, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hk with (hk | hk) | hk <;> split at hk <;> first
        | (cases hk; done)
        | (rw [List.mem_singleton] at hk; subst hk; rcases hr with rfl | rfl | rfl <;> cases he)
  · intro h
    exact .inl (List.mem_map.mpr ⟨_, List.mem_filterMap.mpr ⟨r, hr, by rw [h]; rfl⟩, rfl⟩)

/-- The validation of an object with one more property whose name is one of the three ignored options, before the
    others: the same error, or the same warnings except the one about this option. -/
theorem validate_removed_cons {r : String × XCode} (hr : r ∈ Options.removedWarnings) (v : OptValue)
    (ps : List OptProp) :
    (∃ e, Options.validate (.object (⟨r.1, v⟩ :: ps)) = .error e ∧ Options.validate (.object ps) = .error e) ∨
      ∃ ws ws', Options.validate (.object (⟨r.1, v⟩ :: ps)) = .ok ws ∧ Options.validate (.object ps) = .ok ws' ∧
        (ws.map optionDiag).filter (fun d => decide (d ≠ optionDiag (.ext r.2))) =
          (ws'.map optionDiag).filter (fun d => decide (d ≠ optionDiag (.ext r.2))) := by
  have hg : ∀ k, r.1 ≠ k → (OptValue.object (⟨r.1, v⟩ :: ps)).get k = (OptValue.object ps).get k :=
    fun k h => oget_cons_ne h _ _
  have hne : ∀ k ∈ Options.topRows.map (·.1) ++ Options.removedErrors, r.1 ≠ k := by
    intro k hk h; subst h; clear hg; revert r; decide
  have hany : ((⟨r.1, v⟩ :: ps : List OptProp).any fun p => !(Options.topRows.any (·.1 == p.key)) &&
      !Options.removedErrors.contains p.key && !(Options.removedWarnings.any (·.1 == p.key)) &&
      !Options.prototypeNames.contains p.key) = ps.any fun p => !(Options.topRows.any (·.1 == p.key)) &&
      !Options.removedErrors.contains p.key && !(Options.removedWarnings.any (·.1 == p.key)) &&
      !Options.prototypeNames.contains p.key := by
    have : (Options.removedWarnings.any (·.1 == r.1)) = true :=
      List.any_eq_true.mpr ⟨r, hr, by simp⟩
    simp only [List.any_cons, this, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_or]
  have hfold : Options.topRows.foldlM (m := Except XCode) (fun acc r' => (do
        let w ← Options.checkValue r'.2 ((OptValue.object (⟨r.1, v⟩ :: ps)).get r'.1)
        pure (acc ++ w))) [] =
      Options.topRows.foldlM (m := Except XCode) (fun acc r' => (do
        let w ← Options.checkValue r'.2 ((OptValue.object ps).get r'.1)
        pure (acc ++ w))) [] :=
    foldlM_congr _ _ _ _ fun r' h' acc => by
      rw [hg r'.1 (hne _ (List.mem_append_left _ (List.mem_map_of_mem h')))]
  have hrem : (Options.removedErrors.any fun k => ((OptValue.object (⟨r.1, v⟩ :: ps)).get k).isDefined) =
      Options.removedErrors.any fun k => ((OptValue.object ps).get k).isDefined := by
    simp only [Options.removedErrors, List.any_cons, List.any_nil]
    rw [hg _ (hne _ (by decide)), hg _ (hne _ (by decide)), hg _ (hne _ (by decide)), hg _ (hne _ (by decide)),
      hg _ (hne _ (by decide)), hg _ (hne _ (by decide))]
  have how : Options.otherWarnings (.object (⟨r.1, v⟩ :: ps)) = Options.otherWarnings (.object ps) := by
    unfold Options.otherWarnings
    rw [hg _ (hne _ (by decide)), hg _ (hne _ (by decide)), hg _ (hne _ (by decide))]
  have hws : ((removedWs (.object (⟨r.1, v⟩ :: ps))).map optionDiag).filter
        (fun d => decide (d ≠ optionDiag (.ext r.2))) =
      ((removedWs (.object ps)).map optionDiag).filter (fun d => decide (d ≠ optionDiag (.ext r.2))) := by
    unfold removedWs
    simp only [Options.removedWarnings, List.mem_cons, List.not_mem_nil, or_false] at hr
    simp only [Options.removedWarnings, List.filterMap_cons, List.filterMap_nil]
    rcases hr with rfl | rfl | rfl
    · rw [hg "enableSourcemap" (by decide), hg "hydratable" (by decide)]
      cases ((OptValue.object (⟨"loopGuardTimeout", v⟩ :: ps)).get "loopGuardTimeout").isDefined <;>
        cases ((OptValue.object ps).get "loopGuardTimeout").isDefined <;> rfl
    · rw [hg "loopGuardTimeout" (by decide), hg "hydratable" (by decide)]
      cases ((OptValue.object ps).get "loopGuardTimeout").isDefined <;>
        cases ((OptValue.object (⟨"enableSourcemap", v⟩ :: ps)).get "enableSourcemap").isDefined <;>
        cases ((OptValue.object ps).get "enableSourcemap").isDefined <;> rfl
    · rw [hg "loopGuardTimeout" (by decide), hg "enableSourcemap" (by decide)]
      cases ((OptValue.object ps).get "loopGuardTimeout").isDefined <;>
        cases ((OptValue.object ps).get "enableSourcemap").isDefined <;>
        cases ((OptValue.object (⟨"hydratable", v⟩ :: ps)).get "hydratable").isDefined <;>
        cases ((OptValue.object ps).get "hydratable").isDefined <;> rfl
  have key : ∀ qs, Options.validate (.object qs) =
      if qs.any (fun p => !(Options.topRows.any (·.1 == p.key)) && !Options.removedErrors.contains p.key &&
          !(Options.removedWarnings.any (·.1 == p.key)) && !Options.prototypeNames.contains p.key) then
        .error .options_unrecognised
      else (do
        let ws ← Options.topRows.foldlM (m := Except XCode) (fun acc r' => (do
          let w ← Options.checkValue r'.2 ((OptValue.object qs).get r'.1)
          pure (acc ++ w))) []
        if Options.removedErrors.any (fun k => ((OptValue.object qs).get k).isDefined) then
          Except.error XCode.options_removed
        pure (ws ++ removedWs (.object qs) ++ Options.otherWarnings (.object qs))) := fun _ => rfl
  rw [key, key, hany, hfold, hrem, how]
  split
  · exact .inl ⟨_, rfl, rfl⟩
  · cases Options.topRows.foldlM (m := Except XCode) (fun acc r' => (do
        let w ← Options.checkValue r'.2 ((OptValue.object ps).get r'.1)
        pure (acc ++ w))) [] with
    | error e => exact .inl ⟨e, rfl, rfl⟩
    | ok ws =>
      cases Options.removedErrors.any fun k => ((OptValue.object ps).get k).isDefined with
      | true => exact .inl ⟨_, rfl, rfl⟩
      | false =>
        refine .inr ⟨_, _, rfl, rfl, ?_⟩
        simp only [List.map_append, List.filter_append, hws]

/-- **options.compile.removed-warning, "The option has no other effect"**: the compilation with one of the three
    options, with an arbitrary value, makes the same calls, has the same resolved options (or the same error)
    and the same other diagnostics as the one without it. -/
theorem removed_option_inert (i : Input) (c : Component) {r : String × XCode} (hr : r ∈ Options.removedWarnings)
    (v : PVal) (ps : List PProp) :
    let A := compile (withOption i r.1 v ps) c
    let B := compile { i with options := .object ps } c
    A.calls = B.calls ∧ A.effective = B.effective ∧
      A.diagnostics.filter (fun d => decide (d ≠ optionDiag (.ext r.2))) =
        B.diagnostics.filter (fun d => decide (d ≠ optionDiag (.ext r.2))) := by
  intro A B
  have hget : ∀ k ∈ ["css", "runes", "customElement", "experimental", "namespace", "immutable", "accessors",
      "preserveWhitespace", "warningFilter"], (withOption i r.1 v ps).options.get k = (PVal.object ps).get k := by
    intro k hk
    refine get_cons_ne ?_ _ _
    rintro rfl; revert r; decide
  have hres : resolve i.syn (withOption i r.1 v ps).options i.filename c =
      resolve i.syn (.object ps) i.filename c := by
    unfold resolve
    dsimp only
    rw [hget "namespace" (by decide), hget "immutable" (by decide), hget "accessors" (by decide),
      hget "preserveWhitespace" (by decide), hget "experimental" (by decide)]
    unfold resolveCss resolveRunes resolveCe resolveRenderer
    rw [hget "css" (by decide), hget "runes" (by decide), hget "customElement" (by decide),
      hget "experimental" (by decide)]
  have hpass : passes (withOption i r.1 v ps).options i.extra = passes (.object ps) i.extra := by
    funext d; unfold passes; rw [hget "warningFilter" (by decide)]
  have hA : A = outcome (Options.validate (.object (⟨r.1, v.at (callArg i.filename)⟩ ::
      atProps (callArg i.filename) ps))) (resolve i.syn (.object ps) i.filename c) (passes (.object ps) i.extra)
      (fun e => rest i e c) := by
    rw [← hres, ← hpass]; rfl
  have hB : B = outcome (Options.validate (.object (atProps (callArg i.filename) ps)))
      (resolve i.syn (.object ps) i.filename c) (passes (.object ps) i.extra) (fun e => rest i e c) := rfl
  rw [hA, hB]
  rcases validate_removed_cons hr (v.at (callArg i.filename)) (atProps (callArg i.filename) ps) with
    ⟨e, h1, h2⟩ | ⟨ws, ws', h1, h2, h3⟩
  · rw [h1, h2]; exact ⟨rfl, rfl, rfl⟩
  · rw [h1, h2]
    have comm : ∀ (l : List UDiag) (p q : UDiag → Bool), (l.filter p).filter q = (l.filter q).filter p := by
      intro l p q
      rw [List.filter_filter, List.filter_filter]
      exact List.filter_congr fun d _ => Bool.and_comm _ _
    have fin : ∀ X, ((ws.map optionDiag ++ X).filter (passes (.object ps) i.extra)).filter
          (fun d => decide (d ≠ optionDiag (.ext r.2))) =
        ((ws'.map optionDiag ++ X).filter (passes (.object ps) i.extra)).filter
          (fun d => decide (d ≠ optionDiag (.ext r.2))) := by
      intro X
      rw [comm (ws.map optionDiag ++ X), comm (ws'.map optionDiag ++ X),
        List.filter_append (l₁ := ws.map optionDiag), List.filter_append (l₁ := ws'.map optionDiag), h3]
    unfold outcome
    dsimp only
    split <;> exact ⟨rfl, rfl, fin _⟩

/-- **options.compile.deprecated-warning**: for an options object without an error, the warning about the compile
    option `accessors` or `immutable` is reported exactly when the option has a value other than undefined (also
    `false`), unless `warningFilter` rejects it; nothing here depends on the mode of the component or on its
    attributes. -/
theorem deprecated_warning (i : Input) (c : Component) (hv : Valid i) {k : String} {code : Code}
    (hk : (k, code) ∈ [("accessors", Code.options_deprecated_accessors),
      ("immutable", .options_deprecated_immutable)]) :
    optionDiag (.base code) ∈ (compile i c).diagnostics ↔ i.object.get k ≠ .undefined ∧
      passes i.options i.extra (optionDiag (.base code)) = true := by
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hk
  have ho : isOptionDiag (optionDiag (.base code)) = true := by
    rcases hk with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
  have hne : optionDiag (.base code) ≠ optionDiag (.ext .options_invalid_value) := fun h => (nomatch h)
  rw [option_mem i c hv ho, and_comm]
  refine and_congr_left fun _ => ?_
  simp only [hne, false_and, or_false]
  rw [List.map_append, List.mem_append, ← isDefined_iff]
  constructor
  · rintro (h | h)
    · exfalso
      obtain ⟨k', hk', he⟩ := List.mem_map.mp h
      obtain ⟨r', _, hk'⟩ := List.mem_filterMap.mp hk'
      split at hk'
      · cases hk'; cases he
      · cases hk'
    · obtain ⟨k', hk', he⟩ := List.mem_map.mp h
      unfold Options.otherWarnings at hk'
      simp only [List.mem_append] at hk'
      rcases hk' with (hk' | hk') | hk' <;> split at hk' <;> first
        | (cases hk'; done)
        | (rename_i hd; rw [List.mem_singleton] at hk'; subst hk'
           rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | exact hd | cases he)
  · intro h
    refine .inr (List.mem_map.mpr ⟨.base code, ?_, rfl⟩)
    unfold Options.otherWarnings
    simp only [List.mem_append]
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl (.inl (by rw [h]; simp))
    · exact .inl (.inr (by rw [h]; simp))

/-- `accessors` and `immutable` have the codes of the requirement, and these are warnings. -/
theorem deprecated_codes :
    (optionDiag (.base .options_deprecated_accessors)).code.name = "options_deprecated_accessors" ∧
    (optionDiag (.base .options_deprecated_immutable)).code.name = "options_deprecated_immutable" ∧
    (optionDiag (.base .options_deprecated_accessors)).severity = .warning ∧
    (optionDiag (.base .options_deprecated_immutable)).severity = .warning := by decide

/-! ## options.compile.warning-filter -/

/-- **options.compile.warning-filter**, a component: a warning for which the function returns a falsy value, when
    it is called with the object that describes it (`warningObject`: its `code`, and any other properties), is
    not reported: neither a warning of the options, nor of a script, nor of the template. -/
theorem filtered_not_reported (i : Input) (c : Component) {f : OptValue → OptValue}
    (hf : (i.options.get "warningFilter").asFn = some f) {d : UDiag} (hd : d ∈ (compile i c).diagnostics)
    (hw : d.severity = .warning) : (f (warningObject i.extra d)).truthy = true := by
  have key : passes i.options i.extra d = true → (f (warningObject i.extra d)).truthy = true := by
    unfold passes
    rw [hf, hw]
    intro h
    simpa using h
  unfold compile at hd
  split at hd
  · rw [List.mem_singleton] at hd; subst hd
    rename_i k hk
    exfalso
    have := validate_error hk
    have hs : k = .options_unrecognised ∨ k = .options_invalid_value ∨ k = .options_removed := by
      cases this with
      | nested _ _ _ hf => cases hf <;> simp
      | _ => simp
    rcases hs with rfl | rfl | rfl <;> cases hw
  · dsimp only at hd
    split at hd <;> exact key (List.mem_filter.mp hd).2

/-- The same for a module. -/
theorem filtered_not_reported_module (i : ModInput) {f : OptValue → OptValue}
    (hf : (i.options.get "warningFilter").asFn = some f) {d : UDiag} (hd : d ∈ compileModule i)
    (hw : d.severity = .warning) : (f (warningObject i.extra d)).truthy = true := by
  unfold compileModule at hd
  split at hd
  · rw [List.mem_singleton] at hd; subst hd
    rename_i k hk
    exfalso
    have := validateModule_error hk
    have hs : k = .options_unrecognised ∨ k = .options_invalid_value ∨ k = .options_removed := by
      cases this with
      | nested _ _ _ hf => cases hf <;> simp
      | _ => simp
    rcases hs with rfl | rfl | rfl <;> cases hw
  · have h := (List.mem_filter.mp hd).2
    unfold passes at h
    rw [hf, hw] at h
    simpa using h

/-- Whether the function `f` lets a diagnostic pass: it only decides about warnings. -/
def lets (f : OptValue → OptValue) (extra : UDiag → List OptProp) (d : UDiag) : Bool :=
  d.severity == .error || (f (warningObject extra d)).truthy

theorem option_error {k : XCode} (h : (∃ o, Fault component o k) ∨ ∃ o, Fault module o k) :
    (optionDiag (.ext k)).severity = .error := by
  have : ∀ sch o, Fault sch o k → (optionDiag (.ext k)).severity = .error := by
    intro sch o h
    cases h with
    | nested _ _ _ hf => cases hf <;> rfl
    | _ => rfl
  rcases h with ⟨o, h⟩ | ⟨o, h⟩ <;> exact this _ _ h

theorem validate_filter (v : OptValue) (hv : v = .undefined ∨ ∃ r, v = .function r) (ps : List OptProp) :
    Options.validate (.object (⟨"warningFilter", v⟩ :: ps)) =
      Options.validate (.object (⟨"warningFilter", .undefined⟩ :: ps)) := by
  refine validate_cons "warningFilter" _ _ _ (by decide) fun a h => ?_
  have : a = .function := by
    simp only [Options.topRows, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    simpa using h
  subst this
  rcases hv with rfl | ⟨r, rfl⟩ <;> rfl

theorem validateModule_filter (v : OptValue) (hv : v = .undefined ∨ ∃ r, v = .function r) (ps : List OptProp) :
    validateModule (.object (⟨"warningFilter", v⟩ :: ps)) =
      validateModule (.object (⟨"warningFilter", .undefined⟩ :: ps)) := by
  unfold validateModule
  dsimp only
  simp only [List.any_cons]
  rw [oget_cons_ne (by decide), oget_cons_ne (by decide)]
  refine ite_congr rfl (fun _ => rfl) fun _ => ?_
  · congr 1
    refine foldlM_congr _ _ _ _ fun r hr acc => ?_
    obtain ⟨k', a⟩ := r
    by_cases h : "warningFilter" = k'
    · subst h
      dsimp only
      have : a = .function := by
        have hm := (List.mem_filter.mp hr).1
        simp only [Options.topRows, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        simpa using hm
      subst this
      rw [oget_cons_self, oget_cons_self]
      rcases hv with rfl | ⟨r, rfl⟩ <;> rfl
    · dsimp only; rw [oget_cons_ne h, oget_cons_ne h]

/-- **options.compile.warning-filter**, a component: the option does exactly this: the diagnostics are those of the
    same compilation without the option, without the warnings for which the function returns a falsy value. -/
theorem warning_filter (i : Input) (c : Component) (f : OptValue → OptValue) (ps : List PProp) :
    (compile (withOption i "warningFilter" (.fn f) ps) c).diagnostics =
      (compile (withOption i "warningFilter" (.value .undefined) ps) c).diagnostics.filter (lets f i.extra) := by
  let I := fun v => withOption i "warningFilter" v ps
  show (compile (I (.fn f)) c).diagnostics = (compile (I (.value .undefined)) c).diagnostics.filter (lets f i.extra)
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
  have hp1 : ∀ e, passes (I (.fn f)).options e = lets f e := by
    intro e; funext d; unfold passes lets
    rw [show (I (.fn f)).options.get "warningFilter" = .fn f from get_cons_self _ _ _]; rfl
  have hp2 : ∀ e d, passes (I (.value .undefined)).options e d = true := by
    intro e d
    refine passes_warning _ _ _ ?_
    rw [show (I (.value .undefined)).options.get "warningFilter" = .value .undefined from get_cons_self _ _ _]
    rfl
  rw [compile_eq, compile_eq, hval]
  show (outcome _ (resolve i.syn (I (.fn f)).options i.filename c) (passes (I (.fn f)).options i.extra)
      (fun e => rest i e c)).diagnostics =
    (outcome _ (resolve i.syn (I (.value .undefined)).options i.filename c)
      (passes (I (.value .undefined)).options i.extra) (fun e => rest i e c)).diagnostics.filter _
  rw [hres, hp1]
  have hp2' : passes (I (.value .undefined)).options i.extra = fun _ => true := funext (hp2 _)
  rw [hp2']
  cases hv : Options.validate (I (.value .undefined)).object with
  | error k =>
    have hs := option_error (k := k) (.inl ⟨_, validate_error hv⟩)
    simp [outcome, lets, hs]
  | ok ws =>
    unfold outcome
    dsimp only
    split <;> rw [List.filter_filter] <;> exact List.filter_congr fun d _ => by simp

/-- **options.compile.warning-filter**, a module. -/
theorem warning_filter_module (i : ModInput) (f : OptValue → OptValue) (ps : List PProp) :
    compileModule { i with options := .object (⟨"warningFilter", .fn f⟩ :: ps) } =
      (compileModule { i with options := .object (⟨"warningFilter", .value .undefined⟩ :: ps) }).filter
        (lets f i.extra) := by
  let I := fun v => ({ i with options := .object (⟨"warningFilter", v⟩ :: ps) } : ModInput)
  show compileModule (I (.fn f)) = (compileModule (I (.value .undefined))).filter (lets f i.extra)
  have hval : validateModule (I (.fn f)).object = validateModule (I (.value .undefined)).object :=
    validateModule_filter _ (.inr ⟨_, rfl⟩) _
  have hexp : (I (.fn f)).object.get "experimental" = (I (.value .undefined)).object.get "experimental" := by
    show (OptValue.object (⟨"warningFilter", _⟩ :: _)).get _ = (OptValue.object (⟨"warningFilter", _⟩ :: _)).get _
    rw [oget_cons_ne (by decide), oget_cons_ne (by decide)]
  have hrest : moduleRest (I (.fn f)) = moduleRest (I (.value .undefined)) := by
    unfold moduleRest; rw [hexp]
  have hp1 : passes (I (.fn f)).options i.extra = lets f i.extra := by
    funext d; unfold passes lets
    rw [show (I (.fn f)).options.get "warningFilter" = .fn f from get_cons_self _ _ _]; rfl
  have hp2 : ∀ d, passes (I (.value .undefined)).options i.extra d = true := by
    intro d
    refine passes_warning _ _ _ ?_
    rw [show (I (.value .undefined)).options.get "warningFilter" = .value .undefined from get_cons_self _ _ _]
    rfl
  unfold compileModule
  rw [hval]
  cases hv : validateModule (I (.value .undefined)).object with
  | error k =>
    dsimp only
    have hs := option_error (k := k) (.inr ⟨_, validateModule_error hv⟩)
    simp [lets, hs]
  | ok ws =>
    dsimp only
    rw [hrest, List.filter_filter]
    show List.filter (passes (I (.fn f)).options i.extra) _ = _
    rw [hp1]
    refine List.filter_congr fun d _ => ?_
    rw [show passes (I (.value .undefined)).options (I (.value .undefined)).extra d = true from hp2 d,
      Bool.and_true]

end SvelteElements.Pkg01SourceText11
