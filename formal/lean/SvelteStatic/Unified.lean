/-
  Annex D.5 (SvelteStatic), rows 01, 02, 03 and Annex C: **the unified check of a component**.

  `checkUnified` decides, in one function and on one oracle, every compile code of Annex C that
  the models of SvelteStatic decide for a component:

  * the codes of `check` and of `checkAll` (`Code`, `XCode`), on the oracle that the scope
    analysis of the ECMAScript syntax trees derives (`deriveSyntax`, `deriveStatic`), so that the
    declarations, references, scopes and the other answers about the inside of the fragments that
    `check-es` replaces come from the analysis, not from the tables of `convert.js`;
  * the codes decided over the syntax trees (`ECode`: `state_referenced_locally`, the
    performance warnings, the class rules);
  * `const_tag_invalid_reference` (snippet.props.const-reference-async), which only `check-rows`
    decided;
  * the accessibility warnings (`A11yCode`);
  * `legacy_component_creation` (legacy.api.creation-warning), which no function decided.

  `checkUnifiedFull` (UnifiedFull.lean) adds `tag_invalid_name` (markup.name.invalid), and
  `earlyUnified` (UnifiedEarly.lean) is the early phase of a source text with it: preprocessing,
  the grammar, `constructFull` (with style sheets) and `checkUnifiedFull`, and, for a source text
  that the grammar does not match, the syntax error of `syntaxErrorInt` (the classifier of
  sec-annex-d-syntax-errors-int). The executable runs that composition as two commands
  (`ast-int`, then `check-unified`).

  The theorems connect the parts (each part is kept, the errors of `check` on the derived oracle
  are errors of the unified check) and instantiate theorems of `check` and of the parts for it:
  constant assignments from facts of the scope analysis, `const_tag_invalid_reference` stated on
  the template, and the syntax errors of the source text.
  See spec/93-annex-d-formal/05-static.md (sec-annex-d-static-unified).
-/
import SvelteStatic.UnifiedModule
import SvelteStatic.CodesTheorems
import SvelteStatic.RowsConstRef
import SvelteStatic.FromSource
import SvelteSyntax.SyntaxIntErrors
import SvelteSyntax.SyntaxFullSheet

namespace SvelteStatic.Unified

open SvelteCore SvelteStatic.Es SvelteStatic.A11y SvelteStatic.Rows

/-! ## `legacy_component_creation` in a component -/

/-- Whether a binding of the component is the default import of a module whose specifier ends
    with `.svelte` (legacy.api.creation-warning; ECMA-262 ImportedDefaultBinding): an import
    binding with such a source that a default import specifier of a script declares. -/
def isDefaultSvelteBinding (c : Component) (b : Binding) : Bool :=
  decide (b.form = .import_) && b.source.any isSvelteSpecifier &&
    (itemsOf (moduleScript c) ++ itemsOf (instanceScript c)).any fun
      | .importDecl _ specs _ _ => specs.any fun
        | .defaultImport i => i.span == b.span
        | _ => false
      | _ => false

/-- Whether a reference of the component at the span `isp` denotes the default import of a
    `.svelte` module (legacy.api.creation-warning, scope.resolution). -/
def calleeIsComponent (x : SvelteStatic.Ctx) (isp : Span) : Bool :=
  x.refs.any fun r => r.ref.span == isp && r.binding.any (isDefaultSvelteBinding x.c)

theorem opt_any_iff {α : Type} {o : Option α} {p : α → Bool} :
    o.any p = true ↔ ∃ a, o = some a ∧ p a = true := by
  cases o <;> simp [Option.any]

/-- The span of a `new` expression statement that legacy.api.creation-warning reports in a
    component. -/
def compCreationOf (x : SvelteStatic.Ctx) (side : SideTable) (e : Es) : Option Span :=
  match newStmt e with
  | some (_, isp, args, nsp) =>
    if hasTargetKey side.objects args && calleeIsComponent x isp then some nsp else none
  | none => none

theorem compCreationOf_some {x : SvelteStatic.Ctx} {side : SideTable} {e : Es} {s : Span} :
    compCreationOf x side e = some s ↔ ∃ n isp args esp,
      e = .node "ExpressionStatement" [.new (.ident n isp) args s] esp ∧
        hasTargetKey side.objects args = true ∧ calleeIsComponent x isp = true := by
  constructor
  · intro h
    unfold compCreationOf at h
    split at h
    · rename_i n isp args nsp hn
      split at h
      · rename_i hc
        cases h
        unfold newStmt at hn
        split at hn
        · cases hn
          rw [Bool.and_eq_true] at hc
          exact ⟨_, _, _, _, rfl, hc.1, hc.2⟩
        · cases hn
      · cases h
    · cases h
  · rintro ⟨n, isp, args, esp, rfl, ht, hc⟩
    simp [compCreationOf, newStmt, ht, hc]

/-- The `new` expressions of a component that legacy.api.creation-warning reports: those of every
    group of the analysis (the scripts and the template expressions). -/
def componentCreationSpans (x : SvelteStatic.Ctx) (side : SideTable) (gs : List PlacedGroup) :
    List Span :=
  (nodesL (gs.flatMap (·.roots))).filterMap (compCreationOf x side)

/-- **`legacy_component_creation` in a component, on the trees** (legacy.api.creation-warning):
    a `new` expression is reported exactly when it is the expression of an expression statement of
    one of the trees, its argument list is one object literal with the key `target`, and a
    reference of the component at its callee denotes the default import of a `.svelte` module. -/
theorem componentCreation_iff (x : SvelteStatic.Ctx) (side : SideTable) (gs : List PlacedGroup)
    (s : Span) :
    s ∈ componentCreationSpans x side gs ↔
      ∃ g ∈ gs, ∃ r ∈ g.roots, ∃ n isp args esp,
        Sub (.node "ExpressionStatement" [.new (.ident n isp) args s] esp) r ∧
        hasTargetKey side.objects args = true ∧
        ∃ ro ∈ x.refs, ro.ref.span = isp ∧ ∃ b, ro.binding = some b ∧
          isDefaultSvelteBinding x.c b = true := by
  unfold componentCreationSpans
  rw [List.mem_filterMap]
  have hcal : ∀ isp, calleeIsComponent x isp = true ↔ ∃ ro ∈ x.refs, ro.ref.span = isp ∧
      ∃ b, ro.binding = some b ∧ isDefaultSvelteBinding x.c b = true := by
    intro isp
    unfold calleeIsComponent
    rw [List.any_eq_true]
    constructor
    · rintro ⟨ro, hro, h⟩
      rw [Bool.and_eq_true] at h
      obtain ⟨b, hb, hi⟩ := opt_any_iff.mp h.2
      exact ⟨ro, hro, span_eq_of_beq h.1, b, hb, hi⟩
    · rintro ⟨ro, hro, hs, b, hb, hi⟩
      refine ⟨ro, hro, ?_⟩
      rw [Bool.and_eq_true]
      exact ⟨by rw [hs]; exact span_beq_self _, opt_any_iff.mpr ⟨b, hb, hi⟩⟩
  constructor
  · rintro ⟨e, he, hs⟩
    obtain ⟨r, hr, hsub⟩ := (mem_nodesL_iff e _).mp he
    obtain ⟨g, hg, hrg⟩ := List.mem_flatMap.mp hr
    obtain ⟨n, isp, args, esp, rfl, ht, hc⟩ := compCreationOf_some.mp hs
    exact ⟨g, hg, r, hrg, n, isp, args, esp, hsub, ht, (hcal isp).mp hc⟩
  · rintro ⟨g, hg, r, hrg, n, isp, args, esp, hsub, ht, hc⟩
    exact ⟨_, (mem_nodesL_iff _ _).mpr ⟨r, List.mem_flatMap.mpr ⟨g, hg, hrg⟩, hsub⟩,
      compCreationOf_some.mpr ⟨_, _, _, _, rfl, ht, (hcal isp).mpr hc⟩⟩

/-! ## The unified check -/

/-- The groups of the analysis without their places (sec-annex-d-static-es). -/
def toGroups (gs : List PlacedGroup) : List Group := gs.map (fun g => ⟨g.roots, g.span⟩)

/-- The syntax oracle derived from the analysis of the groups (sec-annex-d-static-es). -/
def uSyn (gs : List PlacedGroup) (t : SyntaxTable) : JsSyntax :=
  (deriveSyntax (analysed (toGroups gs)) t).toJsSyntax

/-- The static oracle derived from the analysis of the groups (sec-annex-d-static-es). -/
def uSt (gs : List PlacedGroup) (t : SyntaxTable) (s : StaticTable) : JsStatic :=
  (deriveStatic (analysed (toGroups gs)) t s).toJsStatic

/-- The input of the unified check of a component besides the component: the oracle tables and
    syntax trees, the answers of `JsCodes`, the compile options, the codes that `warningFilter`
    rejects, the option `experimental.customRenderer`, the answers of `JsText` and the side table
    (sec-annex-d-static-unified). -/
structure UInput where
  groups : List PlacedGroup := []
  «syntax» : SyntaxTable
  «static» : StaticTable
  codes : JsCodes
  compileOptions : OptValue
  filtered : List String := []
  renderer : RendererOption := .unset
  text : TextTable := {}
  side : SideTable := {}

/-- The context of `check` on the derived oracle (sec-annex-d-static-unified). -/
def UInput.ctx (u : UInput) (c : Component) : SvelteStatic.Ctx :=
  mkCtx (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static) (CheckOptions.ofCompile u.compileOptions) c

/-- Whether a warning of the rules over syntax trees is kept: not suppressed by a `svelte-ignore`
    comment of JavaScript (markup.ignore.script) and not rejected by `warningFilter`
    (options.compile.warning-filter); errors are always kept. -/
def keepW (x : SvelteStatic.Ctx) (filtered : List String) (d : UDiag) : Bool :=
  !(d.severity == .warning &&
    ((x.scriptIgnoreCodes d.span).contains d.code.name || filtered.contains d.code.name))

/-- **The unified check of a component** (sec-diagnostic-codes, sec-annex-d-static-unified): the
    diagnostics of `checkAll` on the oracle derived from the scope analysis, of the rules over
    the syntax trees and of legacy.api.creation-warning (without the warnings that comments and
    `warningFilter` remove), `const_tag_invalid_reference`, and the accessibility warnings that
    `warningFilter` keeps. -/
def checkUnified (u : UInput) (c : Component) : List UDiag :=
  let syn := uSyn u.groups u.syntax
  let st := uSt u.groups u.syntax u.static
  let o := CheckOptions.ofCompile u.compileOptions
  let x := mkCtx syn st o c
  (checkAll syn st u.codes u.compileOptions u.filtered c).map UDiag.ofX ++
    ((componentDiags x u.groups).map UDiag.ofE ++
      (componentCreationSpans x u.side u.groups).map
        (fun s => (⟨.new .legacy_component_creation, s⟩ : UDiag))).filter
      (keepW x u.filtered) ++
    (constRefSpans syn st o c).map (fun s => (⟨.new .const_tag_invalid_reference, s⟩ : UDiag)) ++
    (a11yReported (fun d => !u.filtered.contains d.code.name)
      (a11yCheck syn st o u.text.toJsText u.renderer c)).map UDiag.ofA11y

/-! ## Theorems -/

/-- Every diagnostic of `checkAll` on the derived oracle is a diagnostic of the unified check. -/
theorem checkUnified_checkAll (u : UInput) (c : Component) (d : XDiagnostic)
    (hd : d ∈ checkAll (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static) u.codes
      u.compileOptions u.filtered c) :
    UDiag.ofX d ∈ checkUnified u c := by
  unfold checkUnified
  simp only [List.mem_append, List.mem_map]
  exact Or.inl (Or.inl (Or.inl ⟨d, hd, rfl⟩))

/-- **The errors of `check` on the oracle of the scope analysis are errors of the unified check**
    (sec-diagnostic-codes): `checkAll_keeps_errors` for the derived oracle, in a component that
    is not a custom renderer component. -/
theorem checkUnified_check_errors (u : UInput) (c : Component)
    (hcr : (XCtx.mk (u.ctx c) u.codes u.compileOptions).isCustomRenderer = false)
    (d : Diagnostic) (hd : d ∈ checkEs (toGroups u.groups) u.syntax u.static
      (CheckOptions.ofCompile u.compileOptions) c) (he : d.severity = .error) :
    UDiag.ofBase d ∈ checkUnified u c := by
  rw [← UDiag.ofX_ofBase]
  exact checkUnified_checkAll u c _ (checkAll_keeps_errors _ _ _ _ _ c hcr d hd he)

/-- **Constant assignments from the scope analysis, in the unified check** (scope.assign.const,
    scope.assign.import): a reference of the analysis that assigns or updates a name, is free in a
    fragment of the instance script or of the template, and whose name resolves in the scope of
    that fragment to a constant binding gives `constant_assignment`. This is
    `checkEs_assign_constant` carried to the unified check. -/
theorem checkUnified_assign_constant (u : UInput) (c : Component)
    (hcr : (XCtx.mk (u.ctx c) u.codes u.compileOptions).isCustomRenderer = false) {f : FragOcc}
    (hf : f ∈ fragOccs (uSt u.groups u.syntax u.static) c)
    (hp : f.place ≠ .moduleScript) {e : FragmentEntry} {g : Group} {A : List Item}
    (he : u.syntax.fragment? f.js = some e)
    (hg : groupFor (analysed (toGroups u.groups)) e.span = some (g, A))
    {x : Ref} (hx : x ∈ refs A) (hin : within f.js.span x.sp = true)
    (hfree : isFreeIn (decls A) f.js.span x = true) (hrole : x.role = .assign ∨ x.role = .update)
    {b : Binding} (hb : resolve f.env x.name = some b) (hc : Ctx.constantForm b.form = true) :
    UDiag.ofBase (diag .constant_assignment x.sp) ∈ checkUnified u c :=
  checkUnified_check_errors u c hcr _
    (checkEs_assign_constant _ u.syntax u.static _ c hf hp he hg hx hin hfree hrole hb hc) rfl

/-- **Constant assignments in the instance script, from the analysis and the component
    structure only, in the unified check** (scope.assign.const): `checkEs_assign_script_constant`
    carried to the unified check; no hypothesis is an answer of the oracle tables about scopes or
    bindings. -/
theorem checkUnified_assign_script_constant (u : UInput) (c : Component)
    (hcr : (XCtx.mk (u.ctx c) u.codes u.compileOptions).isCustomRenderer = false)
    {it : TopLevelItem} (hit : it ∈ itemsOf (instanceScript c)) {e : FragmentEntry} {g : Group}
    {A : List Item} (he : u.syntax.fragment? (fragOccs.itemCode it) = some e)
    (hg : groupFor (analysed (toGroups u.groups)) e.span = some (g, A)) {x : Ref}
    (hx : x ∈ refs A) (hin : within (fragOccs.itemCode it).span x.sp = true)
    (hfree : isFreeIn (decls A) (fragOccs.itemCode it).span x = true)
    (hrole : x.role = .assign ∨ x.role = .update) {b : Binding}
    (hsn : (topSnippetFrame c).lookup x.name = none)
    (hb : (declaredInstanceBindings c).find? (fun b => b.name == x.name) = some b)
    (hc : Ctx.constantForm b.form = true) :
    UDiag.ofBase (diag .constant_assignment x.sp) ∈ checkUnified u c :=
  checkUnified_check_errors u c hcr _
    (checkEs_assign_script_constant _ u.syntax u.static _ c hit he hg hx hin hfree hrole hsn hb hc)
    rfl

/-- The codes that the parts of the unified check other than `constRefSpans` produce are not
    `const_tag_invalid_reference`. -/
theorem checkUnified_constRef_iff (u : UInput) (c : Component) (sp : Span) :
    (⟨.new .const_tag_invalid_reference, sp⟩ : UDiag) ∈ checkUnified u c ↔
      (CheckOptions.ofCompile u.compileOptions).experimentalAsync = true ∧
        Violation (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static) c sp := by
  rw [← constRefSpans_iff]
  unfold checkUnified
  simp only [List.mem_append, List.mem_map, List.mem_filter]
  constructor
  · rintro (((⟨d, _, hd⟩ | ⟨(⟨d, _, hd⟩ | ⟨s, _, hs⟩), _⟩) | ⟨s, hs, h⟩) | ⟨d, _, hd⟩)
    · unfold UDiag.ofX at hd; split at hd <;> cases hd
    · cases hd
    · cases hs
    · cases h; exact hs
    · cases hd
  · intro h; exact Or.inl (Or.inr ⟨sp, h, rfl⟩)

/-- **`const_tag_invalid_reference` in the unified check, without the option**
    (snippet.props.const-reference): it is never reported without `experimental.async`. -/
theorem checkUnified_constRef_sync (u : UInput) (c : Component) (sp : Span)
    (h : (CheckOptions.ofCompile u.compileOptions).experimentalAsync = false) :
    (⟨.new .const_tag_invalid_reference, sp⟩ : UDiag) ∉ checkUnified u c := by
  rw [checkUnified_constRef_iff]
  rintro ⟨h', _⟩
  rw [h] at h'; cases h'

/-- **The errors of the rules over syntax trees are errors of the unified check**
    (sec-state-fields): no comment or filter removes an error. -/
theorem checkUnified_es_errors (u : UInput) (c : Component) (d : EDiag)
    (hd : d ∈ componentDiags (u.ctx c) u.groups) (he : d.code.severity = .error) :
    UDiag.ofE d ∈ checkUnified u c := by
  unfold checkUnified
  simp only [List.mem_append, List.mem_map, List.mem_filter]
  refine Or.inl (Or.inl (Or.inr ⟨Or.inl ⟨d, hd, rfl⟩, ?_⟩))
  simp [keepW, UDiag.severity, UDiag.ofE, UCode.severity, he]

/-- **`legacy_component_creation` in the unified check** (legacy.api.creation-warning,
    markup.ignore.script, options.compile.warning-filter): reported exactly for the `new`
    expressions of `componentCreationSpans` that no comment and no filter removes. -/
theorem checkUnified_creation_iff (u : UInput) (c : Component) (sp : Span) :
    (⟨.new .legacy_component_creation, sp⟩ : UDiag) ∈ checkUnified u c ↔
      sp ∈ componentCreationSpans (u.ctx c) u.side u.groups ∧
        keepW (u.ctx c) u.filtered ⟨.new .legacy_component_creation, sp⟩ = true := by
  unfold checkUnified
  simp only [List.mem_append, List.mem_map, List.mem_filter]
  constructor
  · rintro (((⟨d, _, hd⟩ | ⟨(⟨d, _, hd⟩ | ⟨s, hs, h⟩), hk⟩) | ⟨s, _, h⟩) | ⟨d, _, hd⟩)
    · unfold UDiag.ofX at hd; split at hd <;> cases hd
    · cases hd
    · cases h; exact ⟨hs, hk⟩
    · cases h
    · cases hd
  · rintro ⟨hs, hk⟩; exact Or.inl (Or.inl (Or.inr ⟨Or.inr ⟨sp, hs, rfl⟩, hk⟩))

/-- **`legacy_component_creation` from the scope analysis** (legacy.api.creation-warning,
    sec-resolvebinding): an expression statement `new C(o)` of a tree of the analysis, whose
    argument is an object literal with the key `target`, whose callee `C` is a reference `x` of the
    analysis that is free in a fragment of the instance script or of the template, and whose name
    resolves in the scope of that fragment to the default import of a `.svelte` module, is in
    `componentCreationSpans`. Only the scope chain of the fragment (`resolve f.env`) is a fact of
    `check`; the reference and that it is free are facts of the analysis. -/
theorem componentCreation_of_analysis (u : UInput) (c : Component) {f : FragOcc}
    (hf : f ∈ fragOccs (uSt u.groups u.syntax u.static) c) (hp : f.place ≠ .moduleScript)
    {e : FragmentEntry} {g : Group} {A : List Item} (he : u.syntax.fragment? f.js = some e)
    (hg : groupFor (analysed (toGroups u.groups)) e.span = some (g, A))
    {x : Ref} (hx : x ∈ refs A) (hin : within f.js.span x.sp = true)
    (hfree : isFreeIn (decls A) f.js.span x = true) {b : Binding}
    (hb : resolve f.env x.name = some b) (hi : isDefaultSvelteBinding c b = true)
    {pg : PlacedGroup} (hpg : pg ∈ u.groups) {r : Es} (hr : r ∈ pg.roots) {n : String}
    {args : List Es} {esp sp : Span}
    (hsub : Sub (.node "ExpressionStatement" [.new (.ident n x.sp) args sp] esp) r)
    (ht : hasTargetKey u.side.objects args = true) :
    sp ∈ componentCreationSpans (u.ctx c) u.side u.groups := by
  rw [componentCreation_iff]
  obtain ⟨hro, hbind⟩ := analysis_refOcc (gs := toGroups u.groups) hf hp he hg hx hin hfree
  refine ⟨pg, hpg, r, hr, n, x.sp, args, esp, hsub, ht, _, hro, rfl, b, ?_, hi⟩
  rw [hbind, hb]

/-- **The accessibility warnings that `warningFilter` keeps are in the unified check**
    (sec-a11y-diagnostics, a11y.warning-filter). -/
theorem checkUnified_a11y (u : UInput) (c : Component) (d : A11yDiag)
    (hd : d ∈ a11yCheck (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static)
      (CheckOptions.ofCompile u.compileOptions) u.text.toJsText u.renderer c)
    (hk : u.filtered.contains d.code.name = false) :
    UDiag.ofA11y d ∈ checkUnified u c := by
  unfold checkUnified
  simp only [List.mem_append, List.mem_map]
  refine Or.inr ⟨d, ?_, rfl⟩
  have hk' : d.code.name ∉ u.filtered := fun h => by
    rw [List.contains_iff_mem.mpr h] at hk; cases hk
  unfold a11yReported
  simp [hd, hk']

end SvelteStatic.Unified
