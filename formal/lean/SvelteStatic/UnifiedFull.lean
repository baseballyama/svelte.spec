/-
  Annex D.5 (SvelteStatic), rows 01, 02 and 03 and Annex C: the parts of the unified check that
  the first version (Unified.lean, UnifiedModule.lean) left out.

  * Row 01: ValidateCompileOptions with the schema of a module compilation
    (sec-validatecompileoptions; the rows marked "Module" of sec-compile-options-list), for
    `check-module-unified`: `validateModule`.
  * Row 03: scope.assign.const and scope.assign.import in a Svelte module (`constant_assignment`),
    over the scope analysis of the module (`analyze`, `Ref.resolved`): `moduleConstSpans`.
  * Row 02: markup.name.invalid (`tag_invalid_name`) for the tag names that the grammar accepts
    (UnifiedNames.lean): `checkUnifiedFull`.

  See spec/93-annex-d-formal/05-static.md (sec-annex-d-static-unified).
-/
import SvelteStatic.Unified
import SvelteStatic.UnifiedNames

namespace SvelteStatic.Unified

open SvelteCore SvelteStatic.Es

/-! ## ValidateCompileOptions for a module compilation (sec-validatecompileoptions) -/

/-- The names of the rows of sec-compile-options-list marked "Module" (the options that are
    validated for a module compilation). -/
def moduleRowNames : List String :=
  ["filename", "rootDir", "dev", "generate", "warningFilter", "experimental"]

/-- The schema of a module compilation at the top level: the rows of `Options.topRows` marked
    "Module", in the order of the table (sec-validatecompileoptions). -/
def moduleRows : List (String × Options.Accept) :=
  Options.topRows.filter (fun r => moduleRowNames.contains r.1)

/-- ValidateCompileOptions(options, the module schema) (sec-validatecompileoptions): step 1;
    step 2 with the names of every row of the table and the removed option names (they are part of
    the schema of a module compilation); step 3 over the rows marked "Module" only (step 3.b skips
    the component-only options, including the removed ones, which are neither validated nor
    used); the nested rows of `experimental` are all marked "Module". The warning
    `options_renamed_ssr_dom` of sec-compile-options-warnings is read from `generate`, an option of
    the module schema. The result is the first error, or the warnings. -/
def validateModule (o : OptValue) : Except XCode (List AnyCode) :=
  match o with
  | .object ps =>
    if ps.any (fun p => !(Options.topRows.any (·.1 == p.key)) &&
        !Options.removedErrors.contains p.key &&
        !(Options.removedWarnings.any (·.1 == p.key)) && !Options.prototypeNames.contains p.key) then
      .error .options_unrecognised
    else do
      let ws ← moduleRows.foldlM (fun acc (k, a) => do
        let w ← Options.checkValue a (o.get k)
        pure (acc ++ w)) []
      pure (ws ++ (if o.get "generate" == .string "dom" || o.get "generate" == .string "ssr" then
        [AnyCode.ext .options_renamed_ssr_dom] else []))
  | _ => .error .options_invalid_value

/-- The options object with the value of every component-only option replaced by `v`
    (sec-validatecompileoptions, step 3.b). -/
def blankComponentOnly (v : OptValue) : List OptProp → List OptProp :=
  List.map (fun p => if moduleRowNames.contains p.key then p else ⟨p.key, v⟩)

theorem find_blank (v : OptValue) (k : String) (hk : moduleRowNames.contains k = true) :
    ∀ ps : List OptProp, ((blankComponentOnly v ps).find? (·.key == k)).elim OptValue.undefined (·.value) =
      (ps.find? (·.key == k)).elim OptValue.undefined (·.value)
  | [] => rfl
  | p :: ps => by
    have ih := find_blank v k hk ps
    unfold blankComponentOnly at ih ⊢
    simp only [List.map_cons, List.find?_cons]
    by_cases hm : moduleRowNames.contains p.key = true
    · simp only [hm, ↓reduceIte]
      split <;> simp_all
    · have hne : (p.key == k) = false := by
        cases h : (p.key == k)
        · rfl
        · rw [beq_iff_eq] at h; subst h; exact absurd hk hm
      simp only [hm, Bool.false_eq_true, ↓reduceIte, hne]
      exact ih

theorem get_blank (v : OptValue) (k : String) (hk : moduleRowNames.contains k = true)
    (ps : List OptProp) : (OptValue.object (blankComponentOnly v ps)).get k = (OptValue.object ps).get k := by
  simp only [OptValue.get]
  exact find_blank v k hk ps

theorem moduleRows_names : ∀ r ∈ moduleRows, moduleRowNames.contains r.1 = true := by
  intro r hr
  simp only [moduleRows, List.mem_filter] at hr
  exact hr.2

theorem foldlM_congr {β : Type} (f g : List AnyCode → β → Except XCode (List AnyCode)) :
    ∀ (l : List β) (acc : List AnyCode), (∀ r ∈ l, ∀ a, f a r = g a r) →
      l.foldlM f acc = l.foldlM g acc
  | [], _, _ => rfl
  | r :: l, acc, h => by
    simp only [List.foldlM_cons]
    rw [h r (by simp) acc]
    cases g acc r with
    | error e => rfl
    | ok w => exact foldlM_congr f g l w (fun r' hr' a => h r' (by simp [hr']) a)

/-- **The component-only options of a module compilation are neither validated nor used**
    (sec-validatecompileoptions, step 3.b, and the definition of the schema of a module
    compilation): replacing the value of every option whose row is not marked "Module" (including
    the removed option names and the unrecognised names) by any value `v` does not change the
    result of ValidateCompileOptions. In particular `compatibility: null`, `runes: 5` or
    `legacy: true` are accepted without an error or a warning, while a component compilation
    rejects or warns about them. -/
theorem validateModule_componentOnly (ps : List OptProp) (v : OptValue) :
    validateModule (.object (blankComponentOnly v ps)) = validateModule (.object ps) := by
  have hkeys : ∀ q : OptProp → Bool, (∀ p p' : OptProp, p.key = p'.key → q p = q p') →
      (blankComponentOnly v ps).any q = ps.any q := by
    intro q hq
    unfold blankComponentOnly
    rw [List.any_map]
    congr 1
    funext p
    simp only [Function.comp]
    split
    · rfl
    · exact hq _ _ rfl
  unfold validateModule
  dsimp only
  rw [hkeys _ (fun p p' h => by rw [h])]
  split
  · rfl
  · have hg := get_blank v "generate" (by decide) ps
    rw [hg]
    congr 1
    exact foldlM_congr _ _ moduleRows []
      (fun r hr acc => by rw [get_blank v r.1 (moduleRows_names r hr) ps])

/-- step 2.a of ValidateCompileOptions for a module compilation (options.compile.unrecognised):
    a name that is neither the name of a row of the table, nor a removed option name, nor a name of
    %Object.prototype% (Annex E) is `options_unrecognised`. -/
theorem validateModule_unrecognised (ps : List OptProp) (p : OptProp) (hp : p ∈ ps)
    (h1 : Options.topRows.all (·.1 != p.key) = true) (h2 : Options.removedErrors.contains p.key = false)
    (h3 : Options.removedWarnings.all (·.1 != p.key) = true)
    (h4 : Options.prototypeNames.contains p.key = false) :
    validateModule (.object ps) = .error .options_unrecognised := by
  have hany : ps.any (fun p => !(Options.topRows.any (·.1 == p.key)) &&
      !Options.removedErrors.contains p.key &&
      !(Options.removedWarnings.any (·.1 == p.key)) && !Options.prototypeNames.contains p.key) = true := by
    rw [List.any_eq_true]
    refine ⟨p, hp, ?_⟩
    simp only [List.all_eq_true, bne_iff_ne, ne_eq] at h1 h3
    have e1 : Options.topRows.any (·.1 == p.key) = false := by
      rw [List.any_eq_false]; intro r hr h; exact h1 r hr (beq_iff_eq.mp h)
    have e3 : Options.removedWarnings.any (·.1 == p.key) = false := by
      rw [List.any_eq_false]; intro r hr h; exact h3 r hr (beq_iff_eq.mp h)
    simp only [e1, e3, h2, h4]; rfl
  simp only [validateModule, hany, ↓reduceIte]

theorem foldlM_ok_all {β : Type} (f : β → Except XCode (List AnyCode)) :
    ∀ (l : List β) (acc ws : List AnyCode),
      l.foldlM (fun acc r => do let w ← f r; pure (acc ++ w)) acc = .ok ws →
      ∀ r ∈ l, ∃ w, f r = .ok w
  | [], _, _, _ => by simp
  | r :: l, acc, ws, h => by
    simp only [List.foldlM_cons] at h
    cases hr : f r with
    | error e => rw [hr] at h; cases h
    | ok w =>
      rw [hr] at h
      intro r' hr'
      rcases List.mem_cons.mp hr' with rfl | hr'
      · exact ⟨w, hr⟩
      · exact foldlM_ok_all f l (acc ++ w) ws h r' hr'

/-- **Every module option of an accepted options object is valid** (sec-validatecompileoptions
    steps 3.e-3.h, options.compile.invalid-value, options.compile.custom-renderer-value,
    options.compile.unrecognised inside `experimental`): when ValidateCompileOptions accepts an
    options object for a module compilation, the value of every option marked "Module" is
    undefined or accepted, and `experimental` is an object of accepted nested options. -/
theorem validateModule_ok (o : OptValue) (ws : List AnyCode) (h : validateModule o = .ok ws) :
    ∀ r ∈ moduleRows, ∃ w, Options.checkValue r.2 (o.get r.1) = .ok w := by
  unfold validateModule at h
  split at h
  · split at h
    · cases h
    · rename_i ps _
      cases hf : moduleRows.foldlM (fun acc (x : String × Options.Accept) => do
          let w ← Options.checkValue x.2 ((OptValue.object ps).get x.1)
          pure (acc ++ w)) [] with
      | error e =>
        simp only [hf] at h
        cases h
      | ok v =>
        exact foldlM_ok_all (fun x => Options.checkValue x.2 ((OptValue.object ps).get x.1))
          moduleRows [] v hf
  · cases h

/-! ## scope.assign.const and scope.assign.import in a module (sec-assignments) -/

mutual

/-- The identifiers that an assignment pattern assigns, with their spans (ECMA-262
    AssignmentTargetNames): not the identifiers of the member expressions, computed keys and default
    values in it. (sec-assignments) -/
def targetIdents : Es → List Span
  | .ident _ sp => [sp]
  | .objectPat ps _ => targetIdentsL ps
  | .arrayPat es _ => targetIdentsL es
  | .property _ v _ => targetIdents v
  | .defaultVal t _ _ => targetIdents t
  | .rest a _ => targetIdents a
  | _ => []

/-- `targetIdents` of the elements of a pattern. (sec-assignments) -/
def targetIdentsL : List Es → List Span
  | [] => []
  | e :: es => targetIdents e ++ targetIdentsL es

end

/-- The assigned names inside a rest element or the target of a destructuring default
    (sec-assignments: for these, rejecting the assignment is implementation-defined, Annex E; the
    model accepts them, as the reference does). -/
def restOrDefaultIdents (roots : List Es) : List Span :=
  (nodesL roots).flatMap fun
    | .rest a _ => targetIdents a
    | .defaultVal t _ _ => targetIdents t
    | _ => []

/-- Whether a reference of the analysis is an assignment target in the sense of sec-assignments
    whose check applies: the identifier operand of an update expression, or an assigned name of an
    assignment expression that is not in the head of a `for`-`in` or `for`-`of` statement (whose
    rejection is implementation-defined, Annex E). -/
def isCheckedAssign (r : Ref) : Bool :=
  decide (r.role = .update) || (decide (r.role = .assign) && !r.head)

/-- Whether a declaration is a binding that scope.assign.const or scope.assign.import describes in
    a module: declared by `const` or by an import declaration. -/
def isConstDecl (d : Decl) : Bool := decide (d.form = .const_) || decide (d.form = .import_)

/-- scope.assign.const and scope.assign.import in a Svelte module: the assignments whose assigned
    name resolves (ResolveBinding over the scopes of the module, `Ref.resolved`) to a binding
    declared by `const` or by an import declaration. -/
def moduleConstSpans (roots : List Es) : List Span :=
  let A := analyze roots
  let ex := restOrDefaultIdents roots
  (refs A).filterMap fun r =>
    if isCheckedAssign r && !ex.contains r.sp && ((r.resolved (decls A)).any isConstDecl) then
      some r.sp else none

/-- **`constant_assignment` in a module** (scope.assign.const, scope.assign.import,
    derived.override.const): a span is reported exactly when it is the span of a reference that
    the scope analysis of the module records as an update operand or an assignment target outside
    the head of a `for`-`in`/`for`-`of` statement and outside a rest element or destructuring
    default, and that resolves to a declaration by `const` or an import declaration. -/
theorem moduleConst_iff (roots : List Es) (sp : Span) :
    sp ∈ moduleConstSpans roots ↔ ∃ r ∈ refs (analyze roots), r.sp = sp ∧
      (r.role = .update ∨ (r.role = .assign ∧ r.head = false)) ∧
      sp ∉ restOrDefaultIdents roots ∧
      ∃ d, r.resolved (decls (analyze roots)) = some d ∧ (d.form = .const_ ∨ d.form = .import_) := by
  unfold moduleConstSpans
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨r, hr, hs⟩
    split at hs
    · rename_i hc
      cases hs
      simp only [isCheckedAssign, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        Bool.not_eq_true'] at hc
      obtain ⟨⟨hrole, hex⟩, hd⟩ := hc
      refine ⟨r, hr, rfl, hrole, fun hm => ?_, ?_⟩
      · rw [List.contains_iff_mem.mpr hm] at hex; cases hex
      cases hres : r.resolved (decls (analyze roots)) with
      | none => rw [hres] at hd; cases hd
      | some d =>
        rw [hres] at hd
        simp only [Option.any_some, isConstDecl, Bool.or_eq_true, decide_eq_true_eq] at hd
        exact ⟨d, rfl, hd⟩
    · cases hs
  · rintro ⟨r, hr, rfl, hrole, hex, d, hd, hf⟩
    refine ⟨r, hr, ?_⟩
    have hc : (isCheckedAssign r && !(restOrDefaultIdents roots).contains r.sp &&
        (r.resolved (decls (analyze roots))).any isConstDecl) = true := by
      have h1 : isCheckedAssign r = true := by
        simp only [isCheckedAssign, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
          Bool.not_eq_true']
        exact hrole
      have h2 : (restOrDefaultIdents roots).contains r.sp = false := by
        cases h : (restOrDefaultIdents roots).contains r.sp
        · rfl
        · exact absurd (List.contains_iff_mem.mp h) hex
      have h3 : (r.resolved (decls (analyze roots))).any isConstDecl = true := by
        rw [hd]; simp only [Option.any_some, isConstDecl, Bool.or_eq_true, decide_eq_true_eq]; exact hf
      simp only [h1, h2, h3, Bool.not_false, Bool.and_self]
    simp only [hc, ↓reduceIte]

/-- **The binding of a reported assignment is the innermost declaration of its name**
    (sec-resolvebinding): the scope of the `const` or import declaration lies on the scope chain of
    the assignment, and no scope nearer to the assignment declares the name. -/
theorem moduleConst_innermost (roots : List Es) (sp : Span) (h : sp ∈ moduleConstSpans roots) :
    ∃ r ∈ refs (analyze roots), r.sp = sp ∧ ∃ d, (d.form = .const_ ∨ d.form = .import_) ∧
      d ∈ decls (analyze roots) ∧ d.name = r.name ∧ ∃ l rest, r.ctx.chain = l ++ d.scope :: rest ∧
      ∀ sc ∈ l, ∀ d' ∈ decls (analyze roots), d'.scope = sc → d'.name ≠ r.name := by
  obtain ⟨r, hr, hs, _, _, d, hd, hf⟩ := (moduleConst_iff roots sp).mp h
  obtain ⟨l, rest, h1, h2, h3, h4⟩ := resolveIn_innermost _ _ _ _ hd
  exact ⟨r, hr, hs, d, hf, h2, h3, l, rest, h1, h4⟩

/-! ## The full check of a module -/

/-- A code of the compile options (sec-compile-options-errors, sec-compile-options-warnings). -/
def ofAny (sp : Span) : AnyCode → UDiag
  | .base c => ⟨.base c, sp⟩
  | .ext c => ⟨.ext c, sp⟩

/-- **The unified check of a Svelte module, with its compile options** (sec-svelte-modules,
    sec-validatecompileoptions, sec-assignments-early-errors, sec-annex-d-static-unified): an
    error of ValidateCompileOptions with the module schema is the only diagnostic (a compile error
    whatever the source text, sec-compile-options-errors); otherwise the warnings of the options,
    the diagnostics of `checkModuleU` and `constant_assignment`, without the warnings that
    `warningFilter` filters (`filtered`, options.compile.warning-filter). -/
def checkModuleFull (m : ModuleInput) (side : SideTable) (co : OptValue) (filtered : List String) :
    List UDiag :=
  match validateModule co with
  | .error e => [⟨.ext e, m.span⟩]
  | .ok ws =>
    let asyncOpt := (co.get "experimental").get "async" == .bool true
    (ws.map (ofAny m.span) ++ checkModuleU m asyncOpt side ++
      (moduleConstSpans m.roots).map (fun s => (⟨.base .constant_assignment, s⟩ : UDiag))).filter
      (fun d => d.code.severity == .error || !filtered.contains d.code.name)

/-- An options error is the only diagnostic of the module (sec-compile-options-errors). -/
theorem checkModuleFull_options_error (m : ModuleInput) (side : SideTable) (co : OptValue)
    (filtered : List String) (e : XCode) (h : validateModule co = .error e) :
    checkModuleFull m side co filtered = [⟨.ext e, m.span⟩] := by
  simp only [checkModuleFull, h]

/-- **The errors of `checkModuleU` and `constant_assignment` are kept** when the options are
    valid: every error that `checkModuleU` reports with the `experimental.async` of the options,
    and every assignment of `moduleConstSpans`, is an error of the full check. -/
theorem checkModuleFull_errors (m : ModuleInput) (side : SideTable) (co : OptValue)
    (filtered : List String) (ws : List AnyCode) (h : validateModule co = .ok ws) :
    (∀ d ∈ checkModuleU m ((co.get "experimental").get "async" == .bool true) side,
      d.code.severity = .error → d ∈ checkModuleFull m side co filtered) ∧
    ∀ sp ∈ moduleConstSpans m.roots,
      (⟨.base .constant_assignment, sp⟩ : UDiag) ∈ checkModuleFull m side co filtered := by
  constructor
  · intro d hd hs
    simp only [checkModuleFull, h, List.mem_filter, List.mem_append, List.mem_map]
    exact ⟨Or.inl (Or.inr hd), by simp [hs]⟩
  · intro sp hsp
    simp only [checkModuleFull, h, List.mem_filter, List.mem_append, List.mem_map]
    refine ⟨Or.inr ⟨sp, hsp, rfl⟩, ?_⟩
    rfl

/-! ## The full check of a component -/

/-- The oracles of IsComponentName from the side table (sec-iscomponentname). -/
def SideTable.uni (side : SideTable) : UniOracle where
  idStart n := (side.names.find? (·.code == n)).any (·.idStart)
  idContinue n := (side.names.find? (·.code == n)).any (·.idContinue)
  upper n := (side.names.find? (·.code == n)).any (·.upper)

/-- **The unified check of a component, with markup.name.invalid**: `checkUnified` and
    `tag_invalid_name` for every element of the template whose name is neither IsValidElementName
    nor IsComponentName (sec-elements-syntax, sec-annex-d-static-unified). -/
def checkUnifiedFull (u : UInput) (c : Component) : List UDiag :=
  checkUnified u c ++
    (tagInvalidSpans u.side.uni (u.ctx c)).map (fun s => (⟨.new .tag_invalid_name, s⟩ : UDiag))

theorem checkUnified_no_tagInvalid (u : UInput) (c : Component) (sp : Span) :
    (⟨.new .tag_invalid_name, sp⟩ : UDiag) ∉ checkUnified u c := by
  unfold checkUnified
  simp only [List.mem_append, List.mem_map, List.mem_filter, not_or]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rintro ⟨d, _, hd⟩
    unfold UDiag.ofX at hd
    split at hd <;> cases hd
  · rintro ⟨⟨d, _, hd⟩ | ⟨s, _, hd⟩, _⟩
    · cases hd
    · cases hd
  · rintro ⟨s, _, hd⟩; cases hd
  · rintro ⟨d, _, hd⟩; cases hd

/-- **`tag_invalid_name` of the full check** (markup.name.invalid, sec-isvalidelementname,
    sec-iscomponentname): the full check reports `tag_invalid_name` at a span exactly when an
    element of a fragment that the walk visits has that span and a tag name that matches none of
    the regular expressions of IsValidElementName and none of the forms of IsComponentName; the other
    diagnostics are those of `checkUnified`. -/
theorem checkUnifiedFull_tagInvalid (u : UInput) (c : Component) (sp : Span) :
    (⟨.new .tag_invalid_name, sp⟩ : UDiag) ∈ checkUnifiedFull u c ↔
      ∃ v ∈ (u.ctx c).visits, ∃ e, Node.element e ∈ v.nodes ∧ e.span = sp ∧
        ¬ ValidName e.name.toList ∧ ¬ ComponentName u.side.uni e.name.toList := by
  rw [← tagInvalid_iff]
  unfold checkUnifiedFull
  rw [List.mem_append]
  constructor
  · rintro (h | h)
    · exact absurd h (checkUnified_no_tagInvalid u c sp)
    · obtain ⟨s, hs, he⟩ := List.mem_map.mp h
      cases he; exact hs
  · intro h; exact Or.inr (List.mem_map.mpr ⟨sp, h, rfl⟩)

/-- Every diagnostic of `checkUnified` is a diagnostic of the full check. -/
theorem checkUnifiedFull_keeps (u : UInput) (c : Component) (d : UDiag) (h : d ∈ checkUnified u c) :
    d ∈ checkUnifiedFull u c := List.mem_append_left _ h

end SvelteStatic.Unified
