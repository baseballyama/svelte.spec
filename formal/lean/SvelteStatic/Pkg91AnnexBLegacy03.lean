/-
  Annex D.3 (SvelteStatic), package 91-annex-b-legacy-03: the warnings about the scripts of legacy
  components and about the two legacy attributes of `<svelte:options>`.

  `checkReported` is the check that the subcommand `check-legacy-script` runs: the full check
  (`checkUnifiedFull`) with three corrections (`checkReported_other`: nothing else changes).

  * `export_let_unused` is computed by `unusedProps`: `Ctx.checkLegacy` counts a template binding or
    a parameter named `$foo` as a use of the prop `foo`, and lists a prop that has two export
    specifiers twice.
  * `reactive_declaration_module_script_dependency` is computed by `moduleDependencies`:
    `Ctx.checkLegacy` takes the head of a `for`-`in` or `for`-`of` statement for a reassignment, which
    it is not in Annex B (sec-annex-b-legacy).
  * `reactive_declaration_invalid_placement` is dropped where a `svelte-ignore` comment of the
    template applies (markup.ignore.suppress), which `check` does not do for this code.

  * legacy.reactive.invalid-placement: `placement_iff`
  * legacy.reactive.module-dependency: `moduleDependency_iff`, `never_reassigned_quiet`
  * legacy.props.unused: `unused_iff`, `unused_once`, `export_not_warned`
  * legacy.accessors.deprecated, legacy.immutable.deprecated: `accessors_deprecated_iff`,
    `immutable_deprecated_iff`

  Each `_iff` theorem says at which spans the whole check reports the code, for every component,
  all options and all answers of the oracles.
-/
import SvelteStatic.Pkg91AnnexBLegacy03Clean
import SvelteStatic.Pkg91AnnexBLegacy03Labels
import SvelteStatic.Pkg91AnnexBLegacy03Heads

namespace SvelteStatic.Pkg91AnnexBLegacy03

open SvelteCore SvelteStatic SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Rows
open SvelteStatic.Pkg01SourceText01
open SvelteStatic.Pkg01SourceText03 (TreesOk BoundIn Analysed)
open SvelteStatic.Pkg03Scoping01 (Uses analyze_refs groupFor_analysed)

/-! ## The check -/

/-- The declared props (sec-legacy-props-declarations items 1 and 2): the identifiers of the
    exported `let` and `var` declarations of the instance script, and the `let` and `var` bindings
    that an export specifier of the instance script names. -/
def declaredProps (x : Ctx) : List Binding :=
  x.instItems.flatMap (fun it => match it with
    | .variableDecl k _ true _ => if k == .const_ then [] else itemBindings .instance it
    | .exportNamed specs none _ => specs.filterMap (fun sp => (declaredInstanceBindings x.c).find?
        (fun b => b.name == sp.localName && (b.form == .let_ || b.form == .var_)))
    | _ => [])

/-- The spans of the export specifier lists of the instance script (legacy.props.unused). -/
def exportSpans (x : Ctx) : List Span :=
  x.instItems.filterMap (fun | .exportNamed _ none code => some code.span | _ => none)

/-- Whether the component uses the prop `b` (legacy.props.unused): a reference that is not in an
    export specifier list resolves to it, or a reference is the store subscription `$name`. -/
def usesProp (x : Ctx) (b : Binding) : Bool :=
  x.refs.any (fun r => (r.binding.any (sameBinding b) &&
      !(exportSpans x).any (·.contains r.ref.span)) ||
    (r.isStoreSub x.syn x.st x.opts x.c && r.name == "$" ++ b.name))

/-- legacy.props.unused: one `export_let_unused` for each declared prop that is not used. -/
def unusedProps (x : Ctx) : List Diagnostic :=
  if x.runes then [] else
    ((declaredProps x).filterMap (fun b =>
      if usesProp x b then none else some (diag .export_let_unused b.span))).eraseDups

/-- legacy.reactive.module-dependency: one warning for each reference of a reactive statement to a
    binding of the module scope that is reassigned in the sense of Annex B (`reassignedByExpr`). -/
def moduleDependencies (x : Ctx) (heads : List Span) : List Diagnostic :=
  if x.runes then [] else x.reactiveStatements.flatMap (fun code =>
    (x.stmtRefs code).filterMap (fun r => match r.binding with
      | some b => if b.scope == .module && reassignedByExpr x heads b then
          some (diag .reactive_declaration_module_script_dependency r.ref.span) else none
      | none => none))

/-- The ignored codes of the node of the template whose tag holds the expression at `sp`, with the
    inherited ones (sec-svelte-ignore-scope, `Ctx.nodeIgnores`). -/
def templateIgnores (x : Ctx) (sp : Span) : List String :=
  x.visits.flatMap (fun v => v.nodes.zipIdx.flatMap (fun p =>
    if (nodeFrags x.st v.env v.ancestors p.1).any (·.js.span.contains sp) then x.nodeIgnores v p.2
    else []))

/-- The codes that `checkReported` computes itself. -/
def recomputed (d : UDiag) : Bool :=
  decide (d.code = .base .export_let_unused) ||
    decide (d.code = .base .reactive_declaration_module_script_dependency)

/-- A misplaced label that a `svelte-ignore` comment of the template covers (markup.ignore.suppress). -/
def coveredLabel (x : Ctx) (d : UDiag) : Bool :=
  decide (d.code = .base .reactive_declaration_invalid_placement) &&
    (templateIgnores x d.span).contains Code.reactive_declaration_invalid_placement.name

/-- The full check of a component with the corrections of this package (legacy.props.unused,
    legacy.reactive.module-dependency, legacy.reactive.invalid-placement). -/
def checkReported (u : UInput) (c : Component) : List UDiag :=
  (checkUnifiedFull u c).filter (fun d => !recomputed d && !coveredLabel (u.ctx c) d) ++
    ((moduleDependencies (u.ctx c) (headSpans u.groups) ++ unusedProps (u.ctx c)).map
      (fun d => (⟨.base d.code, d.span⟩ : UDiag))).filter (keepW (u.ctx c) u.filtered)

/-- `checkReported` reports the code `k` at `sp`. -/
def Reported (u : UInput) (c : Component) (k : Code) (sp : Span) : Prop :=
  (⟨.base k, sp⟩ : UDiag) ∈ checkReported u c

/-- No `svelte-ignore` comment of a script that names the warning `k` applies at `sp`
    (markup.ignore.script), and the `warningFilter` option keeps it
    (options.compile.warning-filter). -/
def Kept (u : UInput) (c : Component) (k : Code) (sp : Span) : Prop :=
  k.name ∉ (u.ctx c).scriptIgnoreCodes sp ∧ k.name ∉ u.filtered

/-- A `svelte-ignore` comment of the template covers `sp` for the warning `k`
    (markup.ignore.suppress): `sp` lies in an expression of the tag of a node of a fragment, and `k` is
    among the ignored or inherited codes of the node (sec-svelte-ignore-scope). -/
def Covered (u : UInput) (c : Component) (k : Code) (sp : Span) : Prop :=
  ∃ v ∈ (u.ctx c).visits, ∃ n i, v.nodes[i]? = some n ∧
    (∃ f ∈ nodeFrags (u.ctx c).st v.env v.ancestors n, f.js.span.contains sp = true) ∧
    k.name ∈ (u.ctx c).nodeIgnores v i

theorem covered_iff (u : UInput) (c : Component) (k : Code) (sp : Span) :
    k.name ∈ templateIgnores (u.ctx c) sp ↔ Covered u c k sp := by
  unfold templateIgnores Covered
  simp only [List.mem_flatMap, Prod.exists, List.mem_zipIdx_iff_getElem?]
  refine exists_congr fun v => and_congr_right fun _ => exists_congr fun n => exists_congr fun i =>
    and_congr_right fun _ => ?_
  rw [← List.any_eq_true]
  split
  · rename_i h; simp only [h, true_and]
  · rename_i h; simp only [h, false_and, List.not_mem_nil, Bool.false_eq_true]

/-- The mode of the component (sec-determinecomponentmode). -/
def modeOf (u : UInput) (c : Component) : Mode := (u.ctx c).mode

theorem runes_iff (u : UInput) (c : Component) : (u.ctx c).runes = true ↔ modeOf u c = .runes := by
  unfold Ctx.runes modeOf; simp

theorem legacy_iff (u : UInput) (c : Component) :
    (u.ctx c).runes = false ↔ modeOf u c = .legacy := by
  unfold Ctx.runes modeOf
  cases (u.ctx c).mode <;> decide

theorem unusedProps_code {x : Ctx} {d : Diagnostic} (h : d ∈ unusedProps x) :
    d.code = .export_let_unused := by
  unfold unusedProps at h
  split at h
  · cases h
  · obtain ⟨b, _, h⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp h)
    split at h <;> cases h
    rfl

theorem moduleDependencies_code {x : Ctx} {hs : List Span} {d : Diagnostic}
    (h : d ∈ moduleDependencies x hs) :
    d.code = .reactive_declaration_module_script_dependency := by
  unfold moduleDependencies at h
  split at h
  · cases h
  · obtain ⟨_, _, h⟩ := List.mem_flatMap.mp h
    obtain ⟨r, _, h⟩ := List.mem_filterMap.mp h
    split at h
    · split at h <;> cases h
      rfl
    · cases h

/-- The codes for which `checkReported` differs from the full check. -/
def corrected (k : UCode) : Prop :=
  k = .base .export_let_unused ∨ k = .base .reactive_declaration_module_script_dependency ∨
    k = .base .reactive_declaration_invalid_placement

/-- **Only the three corrected codes differ from the full check**: every other diagnostic is reported by
    `checkReported` exactly when `checkUnifiedFull` reports it. -/
theorem checkReported_other (u : UInput) (c : Component) (d : UDiag) (hd : ¬corrected d.code) :
    d ∈ checkReported u c ↔ d ∈ checkUnifiedFull u c := by
  unfold corrected at hd
  simp only [not_or] at hd
  obtain ⟨h1, h2, h3⟩ := hd
  unfold checkReported
  simp only [List.mem_append, List.mem_filter, List.mem_map]
  constructor
  · rintro (h | ⟨⟨e, he | he, rfl⟩, _⟩)
    · exact h.1
    · exact absurd (by rw [moduleDependencies_code he]) h2
    · exact absurd (by rw [unusedProps_code he]) h1
  · intro h
    exact .inl ⟨h, by simp [recomputed, coveredLabel, h1, h2, h3]⟩

theorem keepW_iff (u : UInput) (c : Component) (k : Code) (sp : Span) (hw : watched k = true) :
    keepW (u.ctx c) u.filtered ⟨.base k, sp⟩ = true ↔ Kept u c k sp := by
  have hs := severity_of_watched hw
  unfold keepW Kept
  show (!((k.severity == .warning) && (List.contains _ k.name || List.contains _ k.name))) = true ↔ _
  rw [hs]
  simp

/-- A code that `checkReported` computes itself. -/
theorem mem_recomputed (u : UInput) (c : Component) (k : Code) (sp : Span)
    (hk : k = .export_let_unused ∨ k = .reactive_declaration_module_script_dependency) :
    Reported u c k sp ↔ (diag k sp ∈ moduleDependencies (u.ctx c) (headSpans u.groups) ∨
      diag k sp ∈ unusedProps (u.ctx c)) ∧ Kept u c k sp := by
  have hw : watched k = true := by rcases hk with rfl | rfl <;> rfl
  unfold Reported checkReported
  rw [List.mem_append]
  have hno : (⟨.base k, sp⟩ : UDiag) ∉ (checkUnifiedFull u c).filter
      (fun d => !recomputed d && !coveredLabel (u.ctx c) d) := by
    intro h
    have := (List.mem_filter.mp h).2
    rcases hk with rfl | rfl <;> simp [recomputed] at this
  simp only [hno, false_or, List.mem_filter, List.mem_map, List.mem_append]
  rw [keepW_iff u c k sp hw]
  refine and_congr_left fun _ => ?_
  constructor
  · rintro ⟨⟨k', s⟩, h, he⟩
    cases he; exact h
  · intro h; exact ⟨_, h, rfl⟩

/-- A warning of the package that `checkReported` takes from the full check comes from one of two
    rules. -/
theorem reported_iff (u : UInput) (c : Component) (k : Code) (sp : Span) (hw : watched k = true)
    (hu : k ≠ .export_let_unused ∧ k ≠ .reactive_declaration_module_script_dependency)
    (hx : watchedX k = true ∨ sp ≠ noSpan) :
    Reported u c k sp ↔ ((diag k sp ∈ (u.ctx c).checkScriptWarnings ∨
      diag k sp ∈ (u.ctx c).checkLegacy) ∧ Kept u c k sp) ∧
        ¬(k = .reactive_declaration_invalid_placement ∧ Covered u c k sp) := by
  have h : (⟨.base k, sp⟩ : UDiag) ∈ checkReported u c ↔ (⟨.base k, sp⟩ : UDiag) ∈ checkUnifiedFull u c ∧
      ¬(k = .reactive_declaration_invalid_placement ∧ Covered u c k sp) := by
    unfold checkReported
    rw [List.mem_append, List.mem_filter]
    have hno : (⟨.base k, sp⟩ : UDiag) ∉ ((moduleDependencies (u.ctx c) (headSpans u.groups) ++
        unusedProps (u.ctx c)).map (fun d => (⟨.base d.code, d.span⟩ : UDiag))).filter
          (keepW (u.ctx c) u.filtered) := by
      intro h
      obtain ⟨e, he, h⟩ := List.mem_map.mp (List.mem_filter.mp h).1
      cases h
      rcases List.mem_append.mp he with he | he
      · exact hu.2 (moduleDependencies_code he)
      · exact hu.1 (unusedProps_code he)
    simp only [hno, or_false]
    refine and_congr_right fun _ => ?_
    rw [← covered_iff]
    by_cases hp : k = .reactive_declaration_invalid_placement
    · subst hp; simp [recomputed, coveredLabel]
    · simp [recomputed, coveredLabel, hp, hu.1, hu.2]
  unfold Reported Kept
  rw [h, mem_unified_iff u c k sp hw hx, mem_check_iff _ _ _ _ (diag k sp) hw, and_assoc, and_assoc,
    and_assoc, and_assoc]
  exact Iff.rfl

/-! ## The parts of `checkLegacy` -/

/-- Where `checkLegacy` reports the three warnings (sec-legacy-reactive-warnings). -/
theorem mem_checkLegacy (x : Ctx) (sp : Span) :
    (diag .reactive_declaration_invalid_placement sp ∈ x.checkLegacy ↔ x.runes = false ∧
      ((∃ f ∈ x.frags, sp ∈ x.st.dollarLabels f.js) ∨
        ∃ b code, .labeled "$" b code ∈ x.modItems ∧ code.span = sp)) ∧
    (diag .reactive_declaration_module_script_dependency sp ∈ x.checkLegacy ↔ x.runes = false ∧
      ∃ code ∈ x.reactiveStatements, ∃ r ∈ x.stmtRefs code, ∃ b, r.binding = some b ∧
        b.scope = .module ∧ x.reassigned b = true ∧ r.ref.span = sp) ∧
    diag .options_deprecated_accessors sp ∉ x.checkLegacy ∧
    diag .options_deprecated_immutable sp ∉ x.checkLegacy := by
  have hc : ∀ (k : Code) (l : List Js) (b : Bool), k ≠ .reactive_declaration_cycle →
      diag k sp ∉ (if b = true then (l.take 1).map (fun c => diag .reactive_declaration_cycle c.span)
        else []) := by
    intro k l b hk h
    split at h
    · obtain ⟨_, _, h⟩ := List.mem_map.mp h; unfold diag at h; cases h; exact hk rfl
    · cases h
  have hs : ∀ (k : Code) (l : List Span) (b : Bool), k ≠ .slot_snippet_conflict →
      diag k sp ∉ (if b = true then (l.take 1).map (diag .slot_snippet_conflict) else []) := by
    intro k l b hk h
    split at h
    · obtain ⟨_, _, h⟩ := List.mem_map.mp h; unfold diag at h; cases h; exact hk rfl
    · cases h
  have hp : ∀ (k : Code) (l : List Span), diag k sp ∈
      l.map (diag .reactive_declaration_invalid_placement) ↔
        k = .reactive_declaration_invalid_placement ∧ sp ∈ l := by
    intro k l
    simp only [List.mem_map, diag, Diagnostic.mk.injEq]
    constructor
    · rintro ⟨a, h, h1, rfl⟩; exact ⟨h1.symm, h⟩
    · rintro ⟨rfl, h⟩; exact ⟨sp, h, rfl, rfl⟩
  have hm : ∀ k : Code, diag k sp ∈ x.reactiveStatements.flatMap (fun code =>
      (x.stmtRefs code).filterMap (fun r => match r.binding with
        | some b => if b.scope == .module && x.reassigned b then
            some (diag .reactive_declaration_module_script_dependency r.ref.span) else none
        | none => none)) ↔ k = .reactive_declaration_module_script_dependency ∧
        ∃ code ∈ x.reactiveStatements, ∃ r ∈ x.stmtRefs code, ∃ b, r.binding = some b ∧
          b.scope = .module ∧ x.reassigned b = true ∧ r.ref.span = sp := by
    intro k
    simp only [List.mem_flatMap, List.mem_filterMap]
    constructor
    · rintro ⟨code, h1, r, h2, h⟩
      split at h
      · rename_i b hb
        split at h
        · rename_i hq
          unfold diag at h
          cases h
          simp only [Bool.and_eq_true, beq_iff_eq] at hq
          exact ⟨rfl, code, h1, r, h2, b, hb, hq.1, hq.2, rfl⟩
        · cases h
      · cases h
    · rintro ⟨rfl, code, h1, r, h2, b, hb, h3, h4, rfl⟩
      refine ⟨code, h1, r, h2, ?_⟩
      rw [hb]
      simp [h3, h4]
  have hn : ∀ (k : Code) (l : List Binding) (f : Binding → Bool), k ≠ .export_let_unused →
      diag k sp ∉ l.filterMap (fun b => if f b = true then none else
        some (diag .export_let_unused b.span)) := by
    intro k l f hk h
    obtain ⟨b, _, h⟩ := List.mem_filterMap.mp h
    split at h <;> unfold diag at h <;> cases h
    exact hk rfl
  unfold Ctx.checkLegacy
  dsimp only
  cases hr : x.runes with
  | true =>
    simp only [↓reduceIte, Bool.true_eq_false, false_and, iff_false]
    exact ⟨hs _ _ _ (by decide), hs _ _ _ (by decide), hs _ _ _ (by decide), hs _ _ _ (by decide)⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, true_and, List.mem_append]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · rintro ((((h | h) | h) | h) | h)
      · exact absurd h (hs _ _ _ (by decide))
      · exact absurd h (hc _ _ _ (by decide))
      · rcases List.mem_append.mp ((hp _ _).mp h).2 with h | h
        · obtain ⟨f, hf, h⟩ := List.mem_flatMap.mp h
          exact .inl ⟨f, hf, h⟩
        · obtain ⟨it, hit, h⟩ := List.mem_filterMap.mp h
          split at h
          · cases h; exact .inr ⟨_, _, hit, rfl⟩
          · cases h
      · exact absurd ((hm _).mp h).1 (by decide)
      · exact absurd h (hn _ _ _ (by decide))
    · intro h
      refine .inl (.inl (.inr ((hp _ _).mpr ⟨rfl, List.mem_append.mpr ?_⟩)))
      rcases h with ⟨f, hf, h⟩ | ⟨b, code, h, rfl⟩
      · exact .inl (List.mem_flatMap.mpr ⟨f, hf, h⟩)
      · exact .inr (List.mem_filterMap.mpr ⟨_, h, rfl⟩)
    · rintro ((((h | h) | h) | h) | h)
      · exact absurd h (hs _ _ _ (by decide))
      · exact absurd h (hc _ _ _ (by decide))
      · exact absurd ((hp _ _).mp h).1 (by decide)
      · exact ((hm _).mp h).2
      · exact absurd h (hn _ _ _ (by decide))
    · intro h
      exact .inl (.inr ((hm _).mpr ⟨rfl, h⟩))
    all_goals
      rintro ((((h | h) | h) | h) | h)
      · exact absurd h (hs _ _ _ (by decide))
      · exact absurd h (hc _ _ _ (by decide))
      · exact absurd ((hp _ _).mp h).1 (by decide)
      · exact absurd ((hm _).mp h).1 (by decide)
      · exact absurd h (hn _ _ _ (by decide))

/-- `checkScriptWarnings` reports the deprecated attributes in runes mode only. -/
theorem mem_checkScriptWarnings (x : Ctx) (sp : Span) :
    (diag .options_deprecated_accessors sp ∈ x.checkScriptWarnings ↔ x.runes = true ∧
      ∃ e, x.c.options.head? = some e ∧ ∃ a, .attribute a ∈ e.attributes ∧ a.name = "accessors" ∧
        a.span = sp) ∧
    (diag .options_deprecated_immutable sp ∈ x.checkScriptWarnings ↔ x.runes = true ∧
      ∃ e, x.c.options.head? = some e ∧ ∃ a, .attribute a ∈ e.attributes ∧ a.name = "immutable" ∧
        a.span = sp) ∧
    diag .reactive_declaration_invalid_placement sp ∉ x.checkScriptWarnings ∧
    diag .reactive_declaration_module_script_dependency sp ∉ x.checkScriptWarnings := by
  have h1 : ∀ k : Code, k ≠ .script_unknown_attribute →
      diag k sp ∉ x.c.scripts.flatMap (fun s => s.attributes.filterMap (fun a =>
        if ["context", "generics", "lang", "module", "server", "client", "worker", "test",
            "default"].contains a.name then none
        else some (diag .script_unknown_attribute a.span))) := by
    intro k hk h
    obtain ⟨s, _, h⟩ := List.mem_flatMap.mp h
    obtain ⟨a, _, h⟩ := List.mem_filterMap.mp h
    split at h <;> unfold diag at h <;> cases h
    exact hk rfl
  have h2 : ∀ k : Code, k ≠ .script_context_deprecated →
      diag k sp ∉ (moduleScript x.c).toList.flatMap (fun s => s.attributes.filterMap (fun a =>
        if a.name == "context" then some (diag .script_context_deprecated a.span) else none)) := by
    intro k hk h
    obtain ⟨s, _, h⟩ := List.mem_flatMap.mp h
    obtain ⟨a, _, h⟩ := List.mem_filterMap.mp h
    split at h <;> unfold diag at h <;> cases h
    exact hk rfl
  have h3 : ∀ k : Code, diag k sp ∈ (x.c.options.take 1).flatMap (fun e =>
      e.attributes.filterMap (fun
        | .attribute a =>
          if a.name == "accessors" then some (diag .options_deprecated_accessors a.span)
          else if a.name == "immutable" then some (diag .options_deprecated_immutable a.span)
          else none
        | _ => none)) ↔ ∃ e, x.c.options.head? = some e ∧ ∃ a, .attribute a ∈ e.attributes ∧
          ((k = .options_deprecated_accessors ∧ a.name = "accessors") ∨
            (k = .options_deprecated_immutable ∧ a.name = "immutable")) ∧ a.span = sp := by
    intro k
    have ht : ∀ e, e ∈ x.c.options.take 1 ↔ x.c.options.head? = some e := by
      intro e
      cases x.c.options with
      | nil => simp
      | cons a l => simp [eq_comm]
    simp only [List.mem_flatMap, List.mem_filterMap, ht]
    constructor
    · rintro ⟨e, he, it, hit, h⟩
      split at h
      · rename_i a
        split at h
        · rename_i hn
          unfold diag at h; cases h
          exact ⟨e, he, a, hit, .inl ⟨rfl, by simpa using hn⟩, rfl⟩
        · split at h
          · rename_i hn
            unfold diag at h; cases h
            exact ⟨e, he, a, hit, .inr ⟨rfl, by simpa using hn⟩, rfl⟩
          · cases h
      · cases h
    · rintro ⟨e, he, a, ha, h, rfl⟩
      refine ⟨e, he, _, ha, ?_⟩
      rcases h with ⟨rfl, hn⟩ | ⟨rfl, hn⟩ <;> simp [hn]
  unfold Ctx.checkScriptWarnings
  cases hr : x.runes with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil, false_and, iff_false]
    exact ⟨h1 _ (by decide), h1 _ (by decide), h1 _ (by decide), h1 _ (by decide)⟩
  | true =>
    simp only [↓reduceIte, List.mem_append, true_and]
    have h4 : ∀ (k : Code) (P : Prop), k ≠ .script_unknown_attribute → k ≠ .script_context_deprecated →
        ((∃ e, x.c.options.head? = some e ∧ ∃ a, .attribute a ∈ e.attributes ∧
          ((k = .options_deprecated_accessors ∧ a.name = "accessors") ∨
            (k = .options_deprecated_immutable ∧ a.name = "immutable")) ∧ a.span = sp) ↔ P) →
        ((_ ∨ _) ∨ _ ↔ P) := fun k P n1 n2 h => by
      rw [← h, ← h3 k]
      exact ⟨fun h => h.elim (fun h => h.elim (absurd · (h1 k n1)) (absurd · (h2 k n2))) id, .inr⟩
    refine ⟨h4 _ _ (by decide) (by decide) (by simp), h4 _ _ (by decide) (by decide) (by simp),
      fun h => (h4 _ False (by decide) (by decide) (by simp)).mp h,
      fun h => (h4 _ False (by decide) (by decide) (by simp)).mp h⟩

/-! ## legacy.reactive.invalid-placement -/

/-- `Misplaced u c sp` (legacy.reactive.invalid-placement): `sp` is the span of a statement labelled
    `$` that is no reactive statement: in a syntax tree of a fragment of the component (a
    top-level statement of a script, or a fragment of the template), at any depth below the
    statement or the fragment itself, or at the top level of the module script. -/
inductive Misplaced (u : UInput) (c : Component) : Span → Prop
  | nested {f : FragOcc} {sp : Span} :
      f ∈ fragOccs (uSt u.groups u.syntax u.static) c → LabelIn u.groups f.js sp → Misplaced u c sp
  | moduleTop {b code : Js} :
      .labeled "$" b code ∈ itemsOf (moduleScript c) → Misplaced u c code.span

/-- **`reactive_declaration_invalid_placement`** (legacy.reactive.invalid-placement): the check
    reports it exactly in legacy mode and at each statement labelled `$` that is not at the top
    level of the instance script, unless a `svelte-ignore` comment of a script or of the template
    (markup.ignore.suppress) or `warningFilter` drops it. -/
theorem placement_iff (u : UInput) (c : Component) (sp : Span)
    (h : Fit u.groups u.syntax u.static c) :
    Reported u c .reactive_declaration_invalid_placement sp ↔
      modeOf u c = .legacy ∧ Misplaced u c sp ∧
        Kept u c .reactive_declaration_invalid_placement sp ∧
        ¬Covered u c .reactive_declaration_invalid_placement sp := by
  rw [reported_iff u c _ sp rfl (by decide) (.inl rfl), (mem_checkLegacy _ sp).1, legacy_iff]
  simp only [(mem_checkScriptWarnings (u.ctx c) sp).2.2.1, false_or, and_assoc, true_and]
  refine and_congr_right fun _ => and_congr_left fun _ => ⟨?_, ?_⟩
  · rintro (⟨f, hf, h1⟩ | ⟨b, code, h1, rfl⟩)
    · exact .nested hf ((dollar_iff h hf sp).mp h1)
    · exact .moduleTop h1
  · rintro (⟨hf, h1⟩ | h1)
    · exact .inl ⟨_, hf, (dollar_iff h hf sp).mpr h1⟩
    · exact .inr ⟨_, _, h1, rfl⟩

/-! ## legacy.reactive.module-dependency -/

/-- `ReactiveRead u c sp b` (legacy.reactive.module-dependency): in the syntax tree of a reactive
    statement of the component an identifier reference stands at `sp`, at any depth, also in a nested
    function (`Uses`); no declaration inside the statement declares its name for it, and the name
    resolves from the instance script to the binding `b` (sec-resolvebinding). -/
def ReactiveRead (u : UInput) (c : Component) (sp : Span) (b : Binding) : Prop :=
  ∃ body code, .labeled "$" body code ∈ itemsOf (instanceScript c) ∧
    ∃ g, Analysed u ⟨code, instanceEnv (uSt u.groups u.syntax u.static) c, .instanceScript, .statement,
      []⟩ g ∧ ∃ r ∈ g.roots, ∃ n, Uses false r ⟨n, sp⟩ ∧ within code.span sp = true ∧
      (∃ x ∈ refs (analyze g.roots), x.name = n ∧ x.sp = sp ∧
        isFreeIn (decls (analyze g.roots)) code.span x = true) ∧
      Resolves (instanceEnv (uSt u.groups u.syntax u.static) c) n b

theorem mem_reactive {x : Ctx} {code : Js} :
    code ∈ x.reactiveStatements ↔ ∃ body, .labeled "$" body code ∈ x.instItems := by
  unfold Ctx.reactiveStatements
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨it, hit, h⟩
    split at h <;> cases h
    exact ⟨_, hit⟩
  · rintro ⟨b, h⟩
    exact ⟨_, h, rfl⟩

theorem js_eq_of_beq {a b : Js} (h : (a == b) = true) : a = b := by
  cases a; cases b
  have h' := h
  simp only [BEq.beq, instBEqJs.beq, Bool.and_eq_true] at h'
  obtain ⟨h1, h2, h3⟩ := h'
  have e1 := kind_eq_of_beq h1
  have e2 := span_eq_of_beq h2
  have e3 : _ = _ := of_decide_eq_true h3
  subst e1 e2 e3; rfl

theorem js_beq_self (a : Js) : (a == a) = true := by
  cases a
  simp only [BEq.beq, instBEqJs.beq, Bool.and_eq_true]
  exact ⟨kind_beq_self _, span_beq_self _, by simp⟩

/-- The names of the template outside JavaScript are in the template. -/
theorem nameRefs_place {v : FragVisit} {r : RefOcc} (h : r ∈ nameRefs v) :
    r.occ.place = .template := by
  unfold nameRefs at h
  obtain ⟨n, _, h⟩ := List.mem_flatMap.mp h
  cases n <;> simp only [List.not_mem_nil] at h
  rcases List.mem_append.mp h with h | h
  · split at h
    · rw [List.mem_singleton.mp h]
    · cases h
  · obtain ⟨a, _, h⟩ := List.mem_flatMap.mp h
    cases a <;> simp only [List.not_mem_nil] at h
    split at h
    all_goals first
      | (rw [List.mem_singleton.mp h]; done)
      | (split at h
         · rw [List.mem_singleton.mp h]
         · cases h)
      | cases h

/-- The fragments of a node of the template are in the template. -/
theorem nodeFrags_place {st : JsStatic} {env : Env} {anc : List Anc} {n : Node} {f : FragOcc}
    (h : f ∈ nodeFrags st env anc n) : f.place = .template := by
  cases n
  case element e =>
    obtain ⟨a, _, h⟩ := List.mem_flatMap.mp h
    unfold attrFrags at h
    split at h
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; rfl
    · rw [List.mem_singleton.mp h]
    · split at h
      · cases h
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; rfl
    · rw [List.mem_singleton.mp h]
  case awaitBlock b =>
    simp only [nodeFrags, List.mem_append, List.mem_singleton] at h
    rcases h with (rfl | h) | h
    · rfl
    · cases hc : b.thenClause <;> rw [hc] at h <;>
        simp only [Option.elim, List.not_mem_nil, List.mem_map] at h
      obtain ⟨_, _, rfl⟩ := h; rfl
    · cases hc : b.catchClause <;> rw [hc] at h <;>
        simp only [Option.elim, List.not_mem_nil, List.mem_map] at h
      obtain ⟨_, _, rfl⟩ := h; rfl
  case eachBlock b =>
    simp only [nodeFrags, List.mem_append, List.mem_singleton, List.mem_map] at h
    rcases h with (h | ⟨_, _, h⟩) | ⟨_, _, h⟩ <;> (subst h; rfl)
  case constTag t =>
    simp only [nodeFrags, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h <;> (subst h; rfl)
  all_goals
    simp only [nodeFrags, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at h
  all_goals first
    | exact h.elim
    | (subst h; rfl)
    | (obtain ⟨_, _, rfl⟩ := h; rfl)

/-- The fragments of the instance script are its statements (sec-scriptelementcontext). -/
theorem instance_frag {st : JsStatic} {c : Component} {f : FragOcc} (hf : f ∈ fragOccs st c)
    (hp : f.place = .instanceScript) :
    ∃ it ∈ itemsOf (instanceScript c), f = ⟨fragOccs.itemCode it, instanceEnv st c,
      .instanceScript, .statement, []⟩ := by
  unfold fragOccs at hf
  simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hf
  rcases hf with (⟨it, _, rfl⟩ | ⟨it, h, rfl⟩) | ⟨v, _, n, _, h⟩
  · cases hp
  · exact ⟨it, h, rfl⟩
  · rw [nodeFrags_place h] at hp; cases hp

/-- The references of a reactive statement are those that the syntax oracle gives for it,
    resolved in the scope of the instance script (sec-identifier-resolution). -/
theorem stmtRefs_iff (u : UInput) (c : Component) {body code : Js}
    (hi : .labeled "$" body code ∈ itemsOf (instanceScript c)) (sp : Span) (P : Binding → Prop) :
    (∃ r ∈ (u.ctx c).stmtRefs code, ∃ b, r.binding = some b ∧ P b ∧ r.ref.span = sp) ↔
      ∃ r ∈ (uSyn u.groups u.syntax).references code, ∃ b,
        Resolves (instanceEnv (uSt u.groups u.syntax u.static) c) r.name b ∧ P b ∧ r.span = sp := by
  unfold Ctx.stmtRefs
  constructor
  · rintro ⟨r, hr, b, hb, hP, hs⟩
    obtain ⟨hr, hc⟩ := List.mem_filter.mp hr
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    have hj := js_eq_of_beq hc.2
    rcases mem_refOccs.mp hr with ⟨f, hf, hx, ho⟩ | ⟨v, _, hx⟩
    · rw [ho] at hc hj
      obtain ⟨it, _, rfl⟩ := instance_frag hf hc.1
      simp only at hj hx
      rw [hj] at hx
      refine ⟨r.ref, hx, b, ?_, hP, hs⟩
      unfold RefOcc.binding at hb
      rw [ho] at hb
      exact resolve_iff.mp hb
    · have := hc.1; rw [nameRefs_place hx] at this; cases this
  · rintro ⟨r, hr, b, hb, hP, hs⟩
    have hf : (⟨code, instanceEnv (uSt u.groups u.syntax u.static) c, .instanceScript, .statement,
        []⟩ : FragOcc) ∈ fragOccs (uSt u.groups u.syntax u.static) c := by
      unfold fragOccs
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, hi, rfl⟩))
    refine ⟨⟨r, _⟩, List.mem_filter.mpr ⟨mem_refOccs.mpr (.inl ⟨_, hf, hr, rfl⟩), ?_⟩, b, ?_, hP, hs⟩
    · simp [js_beq_self]
    · exact resolve_iff.mpr hb

/-- The references that the syntax oracle gives for a reactive statement are those of its tree. -/
theorem reactiveRead_iff (u : UInput) (c : Component) (ht : TreesOk u c) (sp : Span) (b : Binding) :
    ReactiveRead u c sp b ↔ ∃ body code, .labeled "$" body code ∈ itemsOf (instanceScript c) ∧
      ∃ r ∈ (uSyn u.groups u.syntax).references code, r.span = sp ∧
        Resolves (instanceEnv (uSt u.groups u.syntax u.static) c) r.name b := by
  refine exists_congr fun body => exists_congr fun code => and_congr_right fun hi => ?_
  have hf : (⟨code, instanceEnv (uSt u.groups u.syntax u.static) c, .instanceScript, .statement,
      []⟩ : FragOcc) ∈ fragOccs (uSt u.groups u.syntax u.static) c := by
    unfold fragOccs
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, hi, rfl⟩))
  constructor
  · rintro ⟨g, ⟨e, A, he, hg⟩, _, _, n, _, hw, ⟨x, hx, rfl, rfl, hfree⟩, hb⟩
    have := derived_references (an := analysed (toGroups u.groups)) he hg
    rw [show (uSyn u.groups u.syntax).references code = _ from this, (groupFor_analysed hg).2]
    exact ⟨_, List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, by simp [hw, hfree]⟩, rfl⟩, rfl, hb⟩
  · rintro ⟨r, hr, rfl, hb⟩
    rcases ht.1 _ hf with h0 | ⟨g, e, A, he, hg⟩
    · rw [h0] at hr; cases hr
    · have := derived_references (an := analysed (toGroups u.groups)) he hg
      rw [show (uSyn u.groups u.syntax).references code = _ from this, (groupFor_analysed hg).2] at hr
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
      obtain ⟨hx, h2⟩ := List.mem_filter.mp hx
      rw [Bool.and_eq_true] at h2
      obtain ⟨r, hr, hu⟩ := (analyze_refs g.roots x.name x.sp).mp ⟨x, hx, rfl, rfl⟩
      exact ⟨g, ⟨e, A, he, hg⟩, r, hr, x.name, hu, h2.1, ⟨x, hx, rfl, rfl, h2.2⟩, hb⟩

theorem mem_moduleDependencies (x : Ctx) (hs : List Span) (sp : Span) :
    diag .reactive_declaration_module_script_dependency sp ∈ moduleDependencies x hs ↔
      x.runes = false ∧ ∃ code ∈ x.reactiveStatements, ∃ r ∈ x.stmtRefs code, ∃ b,
        r.binding = some b ∧ (b.scope = .module ∧ reassignedByExpr x hs b = true) ∧ r.ref.span = sp := by
  unfold moduleDependencies
  cases x.runes with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, true_and, List.mem_flatMap, List.mem_filterMap]
    constructor
    · rintro ⟨code, h1, r, h2, h⟩
      split at h
      · rename_i b hb
        split at h
        · rename_i hq
          unfold diag at h
          cases h
          simp only [Bool.and_eq_true, beq_iff_eq] at hq
          exact ⟨code, h1, r, h2, b, hb, hq, rfl⟩
        · cases h
      · cases h
    · rintro ⟨code, h1, r, h2, b, hb, ⟨h3, h4⟩, rfl⟩
      refine ⟨code, h1, r, h2, ?_⟩
      rw [hb]
      simp [h3, h4]

/-- **`reactive_declaration_module_script_dependency`** (legacy.reactive.module-dependency): the
    check reports it exactly in legacy mode and at each reference, anywhere inside a reactive
    statement, to a binding of the module scope that an assignment or update expression of the
    program assigns (`AssignedByExpr`) or a `bind:` directive binds (`BoundIn`), wherever this is in
    the component. A shadowed name does not resolve to the module binding, and so is not
    reported. -/
theorem moduleDependency_iff (u : UInput) (c : Component) (sp : Span) (ht : TreesOk u c) :
    Reported u c .reactive_declaration_module_script_dependency sp ↔
      modeOf u c = .legacy ∧
        (∃ b, ReactiveRead u c sp b ∧ b.scope = .module ∧
          (AssignedByExpr u c b ∨ BoundIn u c b)) ∧
        Kept u c .reactive_declaration_module_script_dependency sp := by
  rw [mem_recomputed u c _ sp (.inr rfl), ← and_assoc]
  refine and_congr_left fun _ => ?_
  have hno : diag .reactive_declaration_module_script_dependency sp ∉ unusedProps (u.ctx c) :=
    fun h => by cases unusedProps_code h
  simp only [hno, or_false]
  rw [mem_moduleDependencies, legacy_iff]
  refine and_congr_right fun _ => ?_
  have key := fun (body code : Js) (hi : .labeled "$" body code ∈ itemsOf (instanceScript c)) =>
    stmtRefs_iff u c hi sp (fun b => b.scope = .module ∧
      reassignedByExpr (u.ctx c) (headSpans u.groups) b = true)
  constructor
  · rintro ⟨code, hc, h⟩
    obtain ⟨body, hi⟩ := mem_reactive.mp hc
    obtain ⟨r, hr, b, hb, ⟨h1, h2⟩, h3⟩ := (key body code hi).mp h
    exact ⟨b, (reactiveRead_iff u c ht sp b).mpr ⟨body, code, hi, r, hr, h3, hb⟩, h1,
      (reassignedByExpr_iff u c ht b).mp h2⟩
  · rintro ⟨b, hr, h1, h2⟩
    obtain ⟨body, code, hi, r, hr, h3, hb⟩ := (reactiveRead_iff u c ht sp b).mp hr
    exact ⟨code, mem_reactive.mpr ⟨body, hi⟩, (key body code hi).mpr
      ⟨r, hr, b, hb, ⟨h1, (reassignedByExpr_iff u c ht b).mpr h2⟩, h3⟩⟩

/-- **A reference to a binding of the module script that is never reassigned is not warned about**
    (legacy.reactive.module-dependency, the second sentence): if every binding of the module scope to
    which the reference at `sp` resolves is neither assigned nor bound, there is no warning at `sp`,
    whatever happens to the other bindings and to the properties of this one. -/
theorem never_reassigned_quiet (u : UInput) (c : Component) (ht : TreesOk u c) (sp : Span)
    (h : ∀ b, ReactiveRead u c sp b → b.scope = .module → ¬AssignedByExpr u c b ∧ ¬BoundIn u c b) :
    ¬Reported u c .reactive_declaration_module_script_dependency sp := by
  rw [moduleDependency_iff u c sp ht]
  rintro ⟨_, ⟨b, hr, hb, h1 | h1⟩, _⟩
  · exact (h b hr hb).1 h1
  · exact (h b hr hb).2 h1

/-! ## legacy.props.unused -/

/-- `DeclaredProp c b` (sec-legacy-props-declarations items 1 and 2): the binding `b` is an
    identifier of an `export let` or `export var` declaration of the instance script, or the
    binding of a `let` or `var` declaration that an export specifier of the instance script
    names. -/
def DeclaredProp (c : Component) (b : Binding) : Prop :=
  (∃ k ds code, .variableDecl k ds true code ∈ itemsOf (instanceScript c) ∧ k ≠ .const_ ∧
    b ∈ itemBindings .instance (.variableDecl k ds true code)) ∨
  ∃ specs code, .exportNamed specs none code ∈ itemsOf (instanceScript c) ∧ ∃ s ∈ specs,
    (declaredInstanceBindings c).find? (fun b => b.name == s.localName &&
      (b.form == .let_ || b.form == .var_)) = some b

theorem mem_declaredProps (x : Ctx) (b : Binding) : b ∈ declaredProps x ↔ DeclaredProp x.c b := by
  unfold declaredProps DeclaredProp Ctx.instItems
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨it, hit, h⟩
    split at h
    · split at h
      · cases h
      · rename_i k _ _ _ hk
        exact .inl ⟨_, _, _, hit, by rintro rfl; exact hk rfl, h⟩
    · obtain ⟨s, hs, h⟩ := List.mem_filterMap.mp h
      exact .inr ⟨_, _, hit, s, hs, h⟩
    · cases h
  · rintro (⟨k, ds, code, hit, hk, h⟩ | ⟨specs, code, hit, s, hs, h⟩)
    · refine ⟨_, hit, ?_⟩
      cases k
      · exact h
      · exact h
      · exact absurd rfl hk
    · exact ⟨_, hit, List.mem_filterMap.mpr ⟨s, hs, h⟩⟩

/-- `PropUsed u c b` (legacy.props.unused): the component has a reference to `b` outside the export
    specifier lists of the instance script (the declaration itself is no reference), or a
    reference that is the store subscription `$name` of the prop (sec-isstoresubscription). -/
def PropUsed (u : UInput) (c : Component) (b : Binding) : Prop :=
  ∃ r ∈ refOccs (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static) c,
    (∃ b', Resolves r.occ.env r.ref.name b' ∧ sameBinding b b' = true ∧
      ∀ specs code, .exportNamed specs none code ∈ itemsOf (instanceScript c) →
        code.span.contains r.ref.span = false) ∨
    (r.isStoreSub (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static)
      (CheckOptions.ofCompile u.compileOptions) c = true ∧ r.ref.name = "$" ++ b.name)

theorem usesProp_iff (u : UInput) (c : Component) (b : Binding) :
    usesProp (u.ctx c) b = true ↔ PropUsed u c b := by
  unfold usesProp PropUsed
  rw [List.any_eq_true]
  refine exists_congr fun r => and_congr_right fun _ => ?_
  rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true]
  refine or_congr ?_ ?_
  · have hx : (!(exportSpans (u.ctx c)).any (·.contains r.ref.span)) = true ↔
        ∀ specs code, .exportNamed specs none code ∈ itemsOf (instanceScript c) →
          code.span.contains r.ref.span = false := by
      rw [Bool.not_eq_true', List.any_eq_false]
      constructor
      · intro h specs code hi
        have := h code.span (List.mem_filterMap.mpr ⟨_, hi, rfl⟩)
        simpa using this
      · intro h s hs
        obtain ⟨it, hit, he⟩ := List.mem_filterMap.mp hs
        split at he <;> cases he
        rw [h _ _ hit]; decide
    rw [hx]
    unfold RefOcc.binding
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨b', hb, hs⟩ := Option.any_eq_true _ _ |>.mp h1
      exact ⟨b', resolve_iff.mp hb, hs, h2⟩
    · rintro ⟨b', hb, hs, h2⟩
      rw [resolve_iff.mpr hb]
      exact ⟨hs, h2⟩
  · rw [beq_iff_eq]; exact Iff.rfl

/-- **`export_let_unused`** (legacy.props.unused): the check reports it exactly in legacy mode and at
    the declaration of each declared prop that the component does not use. -/
theorem unused_iff (u : UInput) (c : Component) (sp : Span) :
    Reported u c .export_let_unused sp ↔
      modeOf u c = .legacy ∧ (∃ b, DeclaredProp c b ∧ ¬PropUsed u c b ∧ b.span = sp) ∧
        Kept u c .export_let_unused sp := by
  rw [mem_recomputed u c _ sp (.inl rfl), ← and_assoc]
  refine and_congr_left fun _ => ?_
  have hno : diag .export_let_unused sp ∉ moduleDependencies (u.ctx c) (headSpans u.groups) :=
    fun h => by cases moduleDependencies_code h
  simp only [hno, false_or]
  rw [← legacy_iff]
  unfold unusedProps
  cases (u.ctx c).runes with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, List.mem_eraseDups, List.mem_filterMap, true_and]
    refine exists_congr fun b => ?_
    rw [mem_declaredProps, ← usesProp_iff]
    refine and_congr_right fun _ => ?_
    cases usesProp (u.ctx c) b <;> simp [diag]

theorem nodup_eraseDups {α : Type} [BEq α] [LawfulBEq α] : ∀ (n : Nat) (l : List α), l.length ≤ n →
    l.eraseDups.Nodup
  | _, [], _ => by rw [List.eraseDups_nil]; exact .nil
  | n + 1, a :: l, h => by
    rw [List.eraseDups_cons]
    have hl : (l.filter (fun b => !b == a)).length ≤ n :=
      Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_succ_le_succ h)
    refine List.nodup_cons.mpr ⟨fun hm => ?_, nodup_eraseDups n _ hl⟩
    have := (List.mem_filter.mp (List.mem_eraseDups.mp hm)).2
    simp at this

/-- **One warning for each prop** (legacy.props.unused): a prop with several export specifiers is
    reported once. -/
theorem unused_once (u : UInput) (c : Component) (sp : Span) :
    (checkReported u c).count ⟨.base .export_let_unused, sp⟩ ≤ 1 := by
  unfold checkReported
  rw [List.count_append, List.map_append, List.filter_append, List.count_append]
  have h0 : ((checkUnifiedFull u c).filter (fun d => !recomputed d &&
      !coveredLabel (u.ctx c) d)).count ⟨.base .export_let_unused, sp⟩ = 0 := by
    rw [List.count_eq_zero]
    intro h; have := (List.mem_filter.mp h).2; simp [recomputed] at this
  have h1 : (((moduleDependencies (u.ctx c) (headSpans u.groups)).map
      (fun d => (⟨.base d.code, d.span⟩ : UDiag))).filter (keepW (u.ctx c) u.filtered)).count
        ⟨.base .export_let_unused, sp⟩ = 0 := by
    rw [List.count_eq_zero]
    intro h
    obtain ⟨e, he, h⟩ := List.mem_map.mp (List.mem_filter.mp h).1
    have hc := moduleDependencies_code he
    rw [UDiag.mk.injEq] at h
    rw [hc] at h; cases h.1
  rw [h0, h1, Nat.zero_add, Nat.zero_add]
  have hn : (unusedProps (u.ctx c)).Nodup := by
    unfold unusedProps
    split
    · exact .nil
    · exact nodup_eraseDups _ _ (Nat.le_refl _)
  have hm : ((unusedProps (u.ctx c)).map (fun d => (⟨.base d.code, d.span⟩ : UDiag))).Nodup := by
    refine List.Pairwise.map _ ?_ hn
    rintro ⟨k, s⟩ ⟨k', s'⟩ hne he
    cases he; exact hne rfl
  exact List.nodup_iff_count.mp (hm.filter _) _

/-- **Exports are not warned about** (legacy.props.unused, the last sentence): the binding of an
    exported `const`, function or class, or of an export specifier of one, is reported for no
    use at all, because it is no declared prop. -/
theorem export_not_warned (c : Component) (b : Binding) (h : DeclaredProp c b) :
    b.form = .let_ ∨ b.form = .var_ := by
  rcases h with ⟨k, ds, code, _, hk, h⟩ | ⟨specs, code, _, s, _, h⟩
  · simp only [itemBindings, List.mem_flatMap, List.mem_map] at h
    obtain ⟨d, _, i, _, rfl⟩ := h
    cases k
    · exact .inr rfl
    · exact .inl rfl
    · exact absurd rfl hk
  · have := List.find?_some h
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at this
    exact this.2

/-! ## legacy.accessors.deprecated and legacy.immutable.deprecated -/

/-- The `<svelte:options>` element of the component has the attribute `n` at `sp`, with any value
    (sec-svelte-options). -/
def OptionAttribute (c : Component) (n : String) (sp : Span) : Prop :=
  ∃ e, c.options.head? = some e ∧ ∃ a, .attribute a ∈ e.attributes ∧ a.name = n ∧ a.span = sp

/-- **`options_deprecated_accessors`** (legacy.accessors.deprecated): at a place of the source the
    check reports it exactly in runes mode and at the attribute `accessors` of
    `<svelte:options>`, whatever its value is. (The warning about the compile option has no place
    in the source, options.compile.deprecated-warning.) -/
theorem accessors_deprecated_iff (u : UInput) (c : Component) (sp : Span) (hs : sp ≠ noSpan) :
    Reported u c .options_deprecated_accessors sp ↔
      modeOf u c = .runes ∧ OptionAttribute c "accessors" sp ∧
        Kept u c .options_deprecated_accessors sp := by
  rw [reported_iff u c _ sp rfl (by decide) (.inr hs), (mem_checkScriptWarnings _ sp).1, runes_iff]
  simp only [(mem_checkLegacy (u.ctx c) sp).2.2.1, or_false, and_assoc, reduceCtorEq, false_and,
    not_false_eq_true, and_true]
  exact Iff.rfl

/-- **`options_deprecated_immutable`** (legacy.immutable.deprecated), as
    `accessors_deprecated_iff`. -/
theorem immutable_deprecated_iff (u : UInput) (c : Component) (sp : Span) (hs : sp ≠ noSpan) :
    Reported u c .options_deprecated_immutable sp ↔
      modeOf u c = .runes ∧ OptionAttribute c "immutable" sp ∧
        Kept u c .options_deprecated_immutable sp := by
  rw [reported_iff u c _ sp rfl (by decide) (.inr hs), (mem_checkScriptWarnings _ sp).2.1,
    runes_iff]
  simp only [(mem_checkLegacy (u.ctx c) sp).2.2.2, or_false, and_assoc, reduceCtorEq, false_and,
    not_false_eq_true, and_true]
  exact Iff.rfl

end SvelteStatic.Pkg91AnnexBLegacy03
