/-
  Annex D.12 (SvelteElements), package 00-front-12: **the verdict on a component**
  (conformance.compiler.accept, conformance.compiler.reject, conformance.compiler.error-code).

  `earlyVerdict` is one list of the codes of all early errors of a component that the grammar matches.
  `EarlyErr` states the conditions of the clauses, one constructor for each group of clauses.
  `early_sound`: every code of the list is the code of a clause whose condition holds.
  `early_complete`: where the condition of a clause holds, its code is in the list; only for a fault
  of the compile options another fault may be the one that is reported.
-/
import SvelteElements.Pkg00Front12Module
import SvelteStatic.Pkg02Markup06Errors

namespace SvelteElements.Pkg00Front12

open SvelteCore SvelteStatic SvelteStatic.Unified SvelteStatic.Es
open SvelteStatic.Pkg06Props01 (xctx)
open SvelteStatic.Pkg00Front12

/-- Everything that the early errors of a component read: the input of `check-unified` (`u`), and the
    trees and property keys of its scripts and expressions. -/
structure CompInput where
  u : UInput
  tree : Js → List Es
  keys : List Pkg06Props03.KeyEntry

namespace CompInput

/-- The program of the assignments, after TypeScript erasure (ts.erase.static). -/
def assigned (i : CompInput) (c : Component) : Pkg05DerivedEffects01.Prog :=
  (Pkg03Scoping03.progOf i.u i.tree c).erase

/-- The default exports of a top-level statement of a script (source.export.default-declaration,
    source.export.default-specifier): not the type-only specifiers, which are erased
    (ts.erase.static). -/
def defaultExports : TopLevelItem → List Span
  | .exportDefault _ code => [code.span]
  | .exportNamed specs _ _ => (specs.filter (fun s => s.exported == "default" && !s.typeOnly)).map (·.span)
  | _ => []

/-- The program of the scripts and template expressions, after TypeScript erasure. -/
def prog (i : CompInput) (c : Component) : Pkg05DerivedEffects01.Prog :=
  { (Pkg05DerivedEffects01.componentProg i.tree (CheckOptions.ofCompile i.u.compileOptions).runes c).erase with
    illegalDefaults := c.scripts.flatMap fun s => s.body.flatMap defaultExports }

/-- The test of the input, which every parsed source text passes: the trees have the shape of parsed
    trees, and their spans identify them (`Prog.ok`). -/
def okB (i : CompInput) (c : Component) : Bool := (i.assigned c).ok && (i.prog c).ok

end CompInput

variable (u : UInput) (c : Component)

/-! ## The codes that `check` decides -/

/-- The codes of the groups of clauses that are decided on `check`. -/
def checkCode (k : Code) : Bool :=
  transitionCode k ||
  directiveCode k ||
  componentCode k ||
  specialCode k ||
  metaCode k ||
  modifierCode k ||
  legacyElementCode k ||
  snippetCode k ||
  blockCode k ||
  scriptCode k ||
  optionsCode k ||
  nameCode k ||
  modeCode k ||
  runeNameCode k

/-- The conditions of these groups. -/
inductive CheckErr : Code → Prop
  /-- the `transition:`, `in:`, `out:` and `animate:` directives (sec-transition-directive, sec-animate-directive) -/
  | transition {k : Code} {s : Span} : transitionCode k = true →
      TransitionErr (uSt u.groups u.syntax u.static) c k s → CheckErr k
  /-- the names and values of directives, and duplicate attributes (sec-element-directives) -/
  | directive {k : Code} {s : Span} : directiveCode k = true →
      DirectiveErr (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static) (CheckOptions.ofCompile u.compileOptions) c k s → CheckErr k
  /-- the attributes of components (sec-component-attributes) -/
  | component {k : Code} {s : Span} : componentCode k = true →
      ComponentErr (uSyn u.groups u.syntax) c k s → CheckErr k
  /-- the attributes and the content of the special elements (sec-special-elements) -/
  | special {k : Code} {s : Span} : specialCode k = true →
      SpecialErr c k s → CheckErr k
  /-- the number, the place and the content of the special elements of the top level -/
  | metaPlace {k : Code} {s : Span} : metaCode k = true →
      MetaErr (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static) (CheckOptions.ofCompile u.compileOptions) c k s → CheckErr k
  /-- the modifiers of `on:` and the places of `let:` (sec-on-directive-early-errors, sec-let-directive-early-errors) -/
  | modifier {k : Code} {s : Span} : modifierCode k = true →
      ModifierErr c k s → CheckErr k
  /-- slots, `<svelte:fragment>`, `<svelte:component>` and `<svelte:self>` (sec-annex-b-legacy) -/
  | legacyElement {k : Code} {s : Span} : legacyElementCode k = true →
      LegacyElementErr c k s → CheckErr k
  /-- snippet blocks beside other content or props (sec-snippet-blocks) -/
  | snippet {k : Code} {s : Span} : snippetCode k = true →
      SnippetErr c k s → CheckErr k
  /-- white space in block tags, and the key of an each block (sec-control-flow-blocks) -/
  | block {k : Code} {s : Span} : blockCode k = true →
      BlockErr (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static) (CheckOptions.ofCompile u.compileOptions) c k s → CheckErr k
  /-- imports and exports (sec-script-imports-early-errors, sec-script-exports-early-errors) -/
  | script {k : Code} {s : Span} : scriptCode k = true →
      ScriptErr (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static) (CheckOptions.ofCompile u.compileOptions) c k s → CheckErr k
  /-- the attributes of `<svelte:options>` (sec-svelte-options) -/
  | optionsElement {k : Code} {s : Span} : optionsCode k = true →
      OptionsErr (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static) (CheckOptions.ofCompile u.compileOptions) c u.codes u.compileOptions k s → CheckErr k
  /-- declarations, `$` names and `arguments` (sec-scoping-early-errors) -/
  | name {k : Code} {s : Span} : nameCode k = true →
      NameErr (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static) (CheckOptions.ofCompile u.compileOptions) c k s → CheckErr k
  /-- what the mode of the component excludes (sec-runes-legacy-mode) -/
  | mode {k : Code} {s : Span} : modeCode k = true →
      ModeErr (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static) (CheckOptions.ofCompile u.compileOptions) c k s → CheckErr k
  /-- the names of runes (sec-runes-early-errors) -/
  | runeName {k : Code} {s : Span} : runeNameCode k = true →
      RuneNameErr (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static) (CheckOptions.ofCompile u.compileOptions) c k s → CheckErr k

theorem check_iff {k : Code} (hk : checkCode k = true) :
    (∃ s, diag k s ∈ check (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static) (CheckOptions.ofCompile u.compileOptions) c) ↔ CheckErr u c k := by
  constructor
  · rintro ⟨s, h⟩
    unfold checkCode at hk
    simp only [Bool.or_eq_true, or_assoc] at hk
    rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk
    · exact .transition hk ((transition_iff _ _ _ _ hk).mp h)
    · exact .directive hk ((directive_iff _ _ _ _ hk).mp h)
    · exact .component hk ((component_iff _ _ _ _ hk).mp h)
    · exact .special hk ((special_iff _ _ _ _ hk).mp h)
    · exact .metaPlace hk ((meta_iff _ _ _ _ hk).mp h)
    · exact .modifier hk ((modifier_iff _ _ _ _ hk).mp h)
    · exact .legacyElement hk ((legacyElement_iff _ _ _ _ hk).mp h)
    · exact .snippet hk ((snippet_iff _ _ _ _ hk).mp h)
    · exact .block hk ((block_iff _ _ _ _ hk).mp h)
    · exact .script hk ((script_iff _ _ _ _ hk).mp h)
    · exact .optionsElement hk ((options_iff _ _ _ _ _ _ hk).mp h)
    · exact .name hk ((name_iff _ _ _ _ hk).mp h)
    · exact .mode hk ((mode_iff _ _ _ _ hk).mp h)
    · exact .runeName hk ((runeName_iff _ _ _ _ hk).mp h)
  · intro h
    cases h with
    | transition hk h => exact ⟨_, (transition_iff _ _ _ _ hk).mpr h⟩
    | directive hk h => exact ⟨_, (directive_iff _ _ _ _ hk).mpr h⟩
    | component hk h => exact ⟨_, (component_iff _ _ _ _ hk).mpr h⟩
    | special hk h => exact ⟨_, (special_iff _ _ _ _ hk).mpr h⟩
    | metaPlace hk h => exact ⟨_, (meta_iff _ _ _ _ hk).mpr h⟩
    | modifier hk h => exact ⟨_, (modifier_iff _ _ _ _ hk).mpr h⟩
    | legacyElement hk h => exact ⟨_, (legacyElement_iff _ _ _ _ hk).mpr h⟩
    | snippet hk h => exact ⟨_, (snippet_iff _ _ _ _ hk).mpr h⟩
    | block hk h => exact ⟨_, (block_iff _ _ _ _ hk).mpr h⟩
    | script hk h => exact ⟨_, (script_iff _ _ _ _ hk).mpr h⟩
    | optionsElement hk h => exact ⟨_, (options_iff _ _ _ _ _ _ hk).mpr h⟩
    | name hk h => exact ⟨_, (name_iff _ _ _ _ hk).mpr h⟩
    | mode hk h => exact ⟨_, (mode_iff _ _ _ _ hk).mpr h⟩
    | runeName hk h => exact ⟨_, (runeName_iff _ _ _ _ hk).mpr h⟩

/-! ## All early errors -/

/-- The list `l` of diagnostics, as the list of its codes that satisfy `p`. -/
def codesOf (p : UCode → Bool) (l : List UDiag) : List UCode := (l.map (·.code)).filter p

theorem mem_codesOf {p : UCode → Bool} {l : List UDiag} {k : UCode} :
    k ∈ codesOf p l ↔ p k = true ∧ Has l k := by
  unfold codesOf Has
  rw [List.mem_filter, List.mem_map, and_comm]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨⟨k', s⟩, h, rfl⟩; exact ⟨s, h⟩
  · rintro ⟨s, h⟩; exact ⟨_, h, rfl⟩

/-- A predicate on the codes of `check`, on all codes. -/
def onBase (p : Code → Bool) : UCode → Bool
  | .base k => p k
  | _ => false

/-- A predicate on the codes of the extended model, on all codes. -/
def onExt (p : XCode → Bool) : UCode → Bool
  | .ext k => p k
  | _ => false

theorem mem_base {p : Code → Bool} {l : List Diagnostic} {k : UCode} :
    k ∈ codesOf (onBase p) (l.map UDiag.ofBase) ↔ ∃ k', k = .base k' ∧ p k' = true ∧ ∃ s, diag k' s ∈ l := by
  rw [mem_codesOf]
  constructor
  · rintro ⟨h1, h2⟩
    unfold onBase at h1
    split at h1
    · exact ⟨_, rfl, h1, has_ofBase.mp h2⟩
    · cases h1
  · rintro ⟨k', rfl, h1, h2⟩; exact ⟨h1, has_ofBase.mpr h2⟩

theorem mem_ext {p : XCode → Bool} {l : List XDiagnostic} {k : UCode} :
    k ∈ codesOf (onExt p) (l.map UDiag.ofX) ↔ ∃ k', k = .ext k' ∧ p k' = true ∧ ∃ s, xdiag k' s ∈ l := by
  rw [mem_codesOf]
  constructor
  · rintro ⟨h1, h2⟩
    unfold onExt at h1
    split at h1
    · exact ⟨_, rfl, h1, has_ofX.mp h2⟩
    · cases h1
  · rintro ⟨k', rfl, h1, h2⟩; exact ⟨h1, has_ofX.mpr h2⟩

/-- Whether a code of the extended model is an error (sec-diagnostics-catalogue). -/
def isError (k : XCode) : Bool := match k.severity with
  | .error => true
  | _ => false

theorem isError_iff {k : XCode} : isError k = true ↔ k.severity = .error := by
  unfold isError; cases k.severity <;> simp


/-- The groups of the verdict: for each group of clauses, the codes that its rules report. -/
def groups (i : CompInput) (c : Component) : List (List UCode) :=
  [codesOf (onBase checkCode) ((check (uSyn i.u.groups i.u.syntax) (uSt i.u.groups i.u.syntax i.u.static) (CheckOptions.ofCompile i.u.compileOptions) c).map UDiag.ofBase),
   codesOf (onBase storeCode) ((storeErrors (uSyn i.u.groups i.u.syntax) (uSt i.u.groups i.u.syntax i.u.static) (CheckOptions.ofCompile i.u.compileOptions) c).map UDiag.ofBase),
   codesOf (onBase legacyCode) ((legacyErrors (uSyn i.u.groups i.u.syntax) (uSt i.u.groups i.u.syntax i.u.static) (CheckOptions.ofCompile i.u.compileOptions) c).map UDiag.ofBase),
   codesOf (onBase slotCode) ((slotErrors (uSt i.u.groups i.u.syntax i.u.static) c).map UDiag.ofBase),
   codesOf (onBase bindCode) ((Pkg91AnnexBLegacy01.bindDiags (mkCtx (uSyn i.u.groups i.u.syntax) (uSt i.u.groups i.u.syntax i.u.static) (CheckOptions.ofCompile i.u.compileOptions) c)).map UDiag.ofBase),
   codesOf (onBase fun _ => true) ((eachContextErrors (uSyn i.u.groups i.u.syntax) (uSt i.u.groups i.u.syntax i.u.static) (CheckOptions.ofCompile i.u.compileOptions) c).map UDiag.ofBase),
   codesOf (onBase fun _ => true) ((runeCallDiags (Pkg06Props01.compEnv i.u c) i.u.groups).map UDiag.ofBase),
   codesOf (fun _ => true) (progDiags (CheckOptions.ofCompile i.u.compileOptions).runes (i.u.ctx c).runes i.keys (i.assigned c) (i.prog c)),
   codesOf tagCode (Pkg10TemplateTags03.checkTemplateTags i.u c),
   codesOf attrCode (attrDiags i.u c),
   codesOf (onExt fun | .node_invalid_placement => true | _ => false) (placementDiags i.u c),
   codesOf eventCode (eventDiags i.u c),
   codesOf asyncCode (asyncDiags i.u c),
   codesOf (onExt Pkg11Bindings03.targetCodes.contains) ((xctx i.u c).checkBindings.map UDiag.ofX),
   codesOf (onExt fun _ => true) ((xctx i.u c).checkStructure.map UDiag.ofX),
   codesOf (onExt isError) ((xctx i.u c).checkOptionsAttributes.map UDiag.ofX),
   codesOf (onExt fun | .incompatible_with_custom_renderer => true | _ => false) ((xctx i.u c).rules.map UDiag.ofX),
   codesOf (onExt fun | .rune_invalid_usage => true | _ => false) ((xctx i.u c).checkRuneUsage.map UDiag.ofX),
   codesOf (onExt fun | .typescript_invalid_feature => true | _ => false) ((xctx i.u c).checkTypeScript.map UDiag.ofX),
   codesOf (onExt styleCode) ((styleDiags c).map UDiag.ofX),
   if (tagInvalidSpans i.u.side.uni (i.u.ctx c)).isEmpty then [] else [.new .tag_invalid_name],
   if (constReferenceSpans i.u c).isEmpty then [] else [.new .const_tag_invalid_reference],
   (optionErrors (xctx i.u c)).map UCode.ext]

/-- **The codes of the early errors of a component.** This is what the subcommand
    `check-verdict` runs. -/
def earlyVerdict (i : CompInput) (c : Component) : List UCode := (groups i c).flatten

/-- **The early errors of a component**, one constructor for each group of clauses. -/
inductive EarlyErr (i : CompInput) (c : Component) : UCode → Prop
  /-- the clauses that are decided on `check` -/
  | check {k : Code} : checkCode k = true → CheckErr i.u c k → EarlyErr i c (.base k)
  /-- store subscriptions and global references (sec-store-subscriptions, scope.dollar.global) -/
  | store {k : Code} {s : Span} : storeCode k = true → StoreErr (uSyn i.u.groups i.u.syntax) (uSt i.u.groups i.u.syntax i.u.static) (CheckOptions.ofCompile i.u.compileOptions) c k s → EarlyErr i c (.base k)
  /-- a cycle of reactive statements; slots beside render tags (sec-annex-b-legacy) -/
  | legacy {k : Code} {s : Span} : legacyCode k = true → LegacyErr (uSyn i.u.groups i.u.syntax) (uSt i.u.groups i.u.syntax i.u.static) (CheckOptions.ofCompile i.u.compileOptions) c k s → EarlyErr i c (.base k)
  /-- the places of `slot` attributes (sec-legacy-slots-early-errors) -/
  | slot {k : Code} {s : Span} : slotCode k = true → SlotErr c k s → EarlyErr i c (.base k)
  /-- the expressions of `bind:` (sec-bind-early-errors) -/
  | bind {k : Code} {s : Span} : bindCode k = true → BindErr (uSyn i.u.groups i.u.syntax) (uSt i.u.groups i.u.syntax i.u.static) (CheckOptions.ofCompile i.u.compileOptions) c k s → EarlyErr i c (.base k)
  /-- each.context-rune-name -/
  | eachContext {s : Span} : EachContextErr (uSt i.u.groups i.u.syntax i.u.static) c s → EarlyErr i c (.base .state_invalid_placement)
  /-- the arguments and the places of rune calls (sec-runes-early-errors) -/
  | runeCall {k : Code} {s : Span} : CallErr (Pkg06Props01.compEnv i.u c) i.u.groups k s → EarlyErr i c (.base k)
  /-- assignments, exports, the target of `$props()` and classes -/
  | prog {k : UCode} : ProgErr (CheckOptions.ofCompile i.u.compileOptions).runes (i.u.ctx c).runes i.keys (i.assigned c) (i.prog c) k → EarlyErr i c k
  /-- the template tags -/
  | tag {k : UCode} : tagCode k = true → TagErr i.u c k → EarlyErr i c k
  /-- elements and attributes -/
  | attr {k : UCode} : attrCode k = true → AttrErr i.u c k → EarlyErr i c k
  /-- the HTML structure (sec-content-restrictions) -/
  | placement : PlacementErr i.u c → EarlyErr i c (.ext .node_invalid_placement)
  /-- event attributes -/
  | event {k : UCode} : eventCode k = true → EventErr i.u c k → EarlyErr i c k
  /-- `await` -/
  | async {k : UCode} : asyncCode k = true → AsyncErr i.u c k → EarlyErr i c k
  /-- the targets of `bind:` -/
  | target {k : XCode} : k ∈ Pkg11Bindings03.targetCodes → TargetErr i.u c k → EarlyErr i c (.ext k)
  /-- scripts and styles (sec-component-structure-early-errors) -/
  | «structure» {k : XCode} : StructureErr c k → EarlyErr i c (.ext k)
  /-- `customElement` and `customRenderer` of `<svelte:options>` -/
  | optionsAttribute {k : XCode} : k.severity = .error → AttributeErr (xctx i.u c) k → EarlyErr i c (.ext k)
  /-- custom renderer components -/
  | renderer : RendererErr i.u c → EarlyErr i c (.ext .incompatible_with_custom_renderer)
  /-- rune declarations in the module script of a legacy component -/
  | usage : UsageErr i.u c → EarlyErr i c (.ext .rune_invalid_usage)
  /-- TypeScript (sec-typescript-early-errors) -/
  | typescript : TypeScriptErr i.u c → EarlyErr i c (.ext .typescript_invalid_feature)
  /-- style sheets -/
  | style {k : XCode} : styleCode k = true → StyleErr c k → EarlyErr i c (.ext k)
  /-- markup.name.invalid -/
  | elementName : ElementNameErr i.u c → EarlyErr i c (.new .tag_invalid_name)
  /-- async.const.reference -/
  | constReference : ConstReferenceErr i.u c → EarlyErr i c (.new .const_tag_invalid_reference)
  /-- the compile options (sec-compile-options-errors) -/
  | options {k : XCode} : OptionErr (xctx i.u c) k → EarlyErr i c (.ext k)

/-- The test of the input, as conditions. -/
def CompInput.Ok (i : CompInput) (c : Component) : Prop :=
  (i.assigned c).ok = true ∧ (i.prog c).ok = true

theorem CompInput.okB_iff (i : CompInput) (c : Component) : i.okB c = true ↔ i.Ok c := by
  unfold okB Ok
  rw [Bool.and_eq_true]

/-- **Nothing else is reported**: every code of the verdict is the code of a clause whose condition
    holds (conformance.compiler.accept, conformance.compiler.error-code). `hd` holds for every source text
    (`SvelteStyle.Pkg17Styling03.constructFull_distinct`). -/
theorem early_sound (i : CompInput) (c : Component) (ho : i.Ok c)
    (hd : ∀ s ∈ c.styles, SvelteStyle.Pkg17Styling03.distinctNesting s.sheet = true) {k : UCode}
    (h : k ∈ earlyVerdict i c) : EarlyErr i c k := by
  unfold earlyVerdict groups at h
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · obtain ⟨k, rfl, hk, h⟩ := mem_base.mp h
    exact .check hk ((check_iff _ _ hk).mp h)
  · obtain ⟨k, rfl, hk, s, h⟩ := mem_base.mp h
    exact .store hk ((store_iff _ _ _ _ hk).mp h)
  · obtain ⟨k, rfl, hk, s, h⟩ := mem_base.mp h
    exact .legacy hk ((legacy_iff _ _ _ _ hk).mp h)
  · obtain ⟨k, rfl, hk, s, h⟩ := mem_base.mp h
    exact .slot hk ((slot_iff _ _).mp h)
  · obtain ⟨k, rfl, hk, s, h⟩ := mem_base.mp h
    exact .bind hk ((bind_iff _ _ _ _).mp h)
  · obtain ⟨k, rfl, hk, s, h⟩ := mem_base.mp h
    obtain ⟨rfl, h2⟩ := (eachContext_iff _ _ _ _).mp h
    exact .eachContext h2
  · obtain ⟨k, rfl, hk, s, h⟩ := mem_base.mp h
    exact .runeCall ((mem_runeCallDiags _ _ _ _).mp h)
  · exact .prog ((prog_iff ho.1 ho.2).mp (mem_codesOf.mp h).2)
  · have h := mem_codesOf.mp h
    exact .tag h.1 ((tag_iff _ _ h.1).mp h.2)
  · have h := mem_codesOf.mp h
    exact .attr h.1 ((attr_iff _ _ h.1).mp h.2)
  · have h := mem_codesOf.mp h
    have hk := h.1
    unfold onExt at hk
    split at hk
    · dsimp only at hk
      split at hk
      · exact .placement ((placement_iff _ _).mp h.2)
      · cases hk
    · cases hk
  · have h := mem_codesOf.mp h
    exact .event h.1 ((event_iff _ _ h.1).mp h.2)
  · have h := mem_codesOf.mp h
    exact .async h.1 ((async_iff _ _ h.1).mp h.2)
  · obtain ⟨k, rfl, hk, h⟩ := mem_ext.mp h
    have hk := List.contains_iff_mem.mp hk
    exact .target hk ((target_iff _ _ hk).mp h)
  · obtain ⟨k, rfl, _, h⟩ := mem_ext.mp h
    exact .«structure» ((structure_iff (xctx i.u c) k).mp h)
  · obtain ⟨k, rfl, hk, h⟩ := mem_ext.mp h
    have hk := isError_iff.mp hk
    exact .optionsAttribute hk ((attribute_iff _ _ hk).mp h)
  · obtain ⟨k, rfl, hk, h⟩ := mem_ext.mp h
    split at hk
    · exact .renderer ((renderer_iff _ _).mp h)
    · cases hk
  · obtain ⟨k, rfl, hk, h⟩ := mem_ext.mp h
    split at hk
    · exact .usage ((usage_iff _ _).mp h)
    · cases hk
  · obtain ⟨k, rfl, hk, h⟩ := mem_ext.mp h
    split at hk
    · exact .typescript ((typescript_iff _ _).mp h)
    · cases hk
  · obtain ⟨k, rfl, hk, h⟩ := mem_ext.mp h
    exact .style hk ((style_iff _ hd hk).mp h)
  · split at h
    · cases h
    · rename_i hn
      rw [List.mem_singleton] at h; subst h
      exact .elementName ((elementName_iff _ _).mp (by simpa using hn))
  · split at h
    · cases h
    · rename_i hn
      rw [List.mem_singleton] at h; subst h
      exact .constReference ((constReference_iff _ _).mp (by simpa using hn))
  · obtain ⟨k, h2, rfl⟩ := List.mem_map.mp h
    exact .options (option_sound h2)

/-- **Every early error is reported with its code** (conformance.compiler.reject,
    conformance.compiler.error-code). For a fault of the compile options, one of their faults is
    reported (which one is implementation-defined). -/
theorem early_complete (i : CompInput) (c : Component) (ho : i.Ok c)
    (hd : ∀ s ∈ c.styles, SvelteStyle.Pkg17Styling03.distinctNesting s.sheet = true) {k : UCode} (h : EarlyErr i c k) :
    k ∈ earlyVerdict i c ∨ ∃ e e', k = .ext e ∧ OptionErr (xctx i.u c) e ∧
      OptionErr (xctx i.u c) e' ∧ .ext e' ∈ earlyVerdict i c := by
  have at_ : ∀ {k : UCode} {l : List UCode}, l ∈ groups i c → k ∈ l →
      k ∈ earlyVerdict i c := fun hl h => List.mem_flatten.mpr ⟨_, hl, h⟩
  cases h with
  | check hk h => exact .inl (at_ (.head _) (mem_base.mpr ⟨_, rfl, hk, (check_iff _ _ hk).mpr h⟩))
  | store hk h => exact .inl (at_ (.tail _ (.head _)) (mem_base.mpr ⟨_, rfl, hk, _, (store_iff _ _ _ _ hk).mpr h⟩))
  | legacy hk h => exact .inl (at_ (.tail _ (.tail _ (.head _))) (mem_base.mpr ⟨_, rfl, hk, _, (legacy_iff _ _ _ _ hk).mpr h⟩))
  | slot hk h => exact .inl (at_ (.tail _ (.tail _ (.tail _ (.head _)))) (mem_base.mpr ⟨_, rfl, hk, _, (slot_iff _ _).mpr h⟩))
  | bind hk h => exact .inl (at_ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (mem_base.mpr ⟨_, rfl, hk, _, (bind_iff _ _ _ _).mpr h⟩))
  | eachContext h => exact .inl (at_ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (mem_base.mpr ⟨_, rfl, rfl, _, (eachContext_iff _ _ _ _).mpr ⟨rfl, h⟩⟩))
  | runeCall h => exact .inl (at_ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (mem_base.mpr ⟨_, rfl, rfl, _, (mem_runeCallDiags _ _ _ _).mpr h⟩))
  | prog h => exact .inl (at_ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (mem_codesOf.mpr ⟨rfl, (prog_iff ho.1 ho.2).mpr h⟩))
  | tag hk h => exact .inl (at_ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (mem_codesOf.mpr ⟨hk, (tag_iff _ _ hk).mpr h⟩))
  | attr hk h => exact .inl (at_ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (mem_codesOf.mpr ⟨hk, (attr_iff _ _ hk).mpr h⟩))
  | placement h => exact .inl (at_ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (mem_codesOf.mpr ⟨rfl, (placement_iff _ _).mpr h⟩))
  | event hk h => exact .inl (at_ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (mem_codesOf.mpr ⟨hk, (event_iff _ _ hk).mpr h⟩))
  | async hk h => exact .inl (at_ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (mem_codesOf.mpr ⟨hk, (async_iff _ _ hk).mpr h⟩))
  | target hk h => exact .inl (at_ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (mem_ext.mpr ⟨_, rfl, List.contains_iff_mem.mpr hk, (target_iff _ _ hk).mpr h⟩))
  | «structure» h => exact .inl (at_ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (mem_ext.mpr ⟨_, rfl, rfl, (structure_iff (xctx i.u c) _).mpr h⟩))
  | optionsAttribute hk h => exact .inl (at_ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (mem_ext.mpr ⟨_, rfl, isError_iff.mpr hk, (attribute_iff _ _ hk).mpr h⟩))
  | renderer h => exact .inl (at_ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (mem_ext.mpr ⟨_, rfl, rfl, (renderer_iff _ _).mpr h⟩))
  | usage h => exact .inl (at_ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (mem_ext.mpr ⟨_, rfl, rfl, (usage_iff _ _).mpr h⟩))
  | typescript h => exact .inl (at_ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (mem_ext.mpr ⟨_, rfl, rfl, (typescript_iff _ _).mpr h⟩))
  | style hk h => exact .inl (at_ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (mem_ext.mpr ⟨_, rfl, hk, (style_iff _ hd hk).mpr h⟩))
  | elementName h => exact .inl (at_ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (by
      have := (elementName_iff _ _).mpr h
      rw [ite_eq_right (by simpa using this)]; exact List.mem_singleton.mpr rfl))
  | constReference h => exact .inl (at_ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))) (by
      have := (constReference_iff _ _).mpr h
      rw [ite_eq_right (by simpa using this)]; exact List.mem_singleton.mpr rfl))
  | @options k h =>
    refine .inr ⟨k, ?_⟩
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ (option_complete h)
    exact ⟨e, rfl, h, option_sound he, at_ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))) (List.mem_map.mpr ⟨_, he, rfl⟩)⟩

end SvelteElements.Pkg00Front12
