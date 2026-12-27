/-
  Annex D.12 (SvelteElements), package 00-front-12: the compile errors of a Svelte module
  (sec-svelte-modules-early-errors, sec-runes-early-errors, sec-scoping-early-errors,
  sec-compile-options-errors, sec-typescript-early-errors), with the conditions of the clauses.
-/
import SvelteStatic.Pkg00Front12Prog
import SvelteStatic.Pkg00Front12Runes
import SvelteStatic.Pkg01SourceText03Module
import SvelteStatic.Pkg03Scoping02Module
import SvelteStatic.Pkg04State01Tree
import SvelteElements.Pkg00Front12Ext

namespace SvelteElements.Pkg00Front12

open SvelteCore SvelteStatic SvelteStatic.Unified SvelteStatic.Es
open SvelteStatic.Pkg00Front12 (runeCallDiags CallErr mem_runeCallDiags progDiags ProgErr prog_iff)
open SvelteStatic.Pkg06Props01 (moduleEnv moduleGroup)
open SvelteStatic.Pkg08Async01 (asyncOption At moduleRunes moduleSrcs derivedAwaits InDerivedArg)
open SvelteStatic.Pkg04State01 (RuneErr runeCode)

/-- A Svelte module that is matched by the grammar of ECMAScript (with TypeScript for `.svelte.ts`):
    its trees, the side table, the compile options, and the TypeScript constructs of its text. `trees` are
    the same statements as `module.roots`, with the nodes of the export declarations and of the TypeScript
    expressions, which `prog` reads (as `CompInput.tree` for a component). -/
structure ModInput where
  module : ModuleInput
  trees : List Es
  side : SideTable
  options : OptValue
  constructs : List TsConstruct

/-- The program of the module, after TypeScript erasure (ts.erase.static). -/
def ModInput.prog (i : ModInput) : Pkg05DerivedEffects01.Prog :=
  (Pkg05DerivedEffects01.moduleProg i.trees).erase

/-- The codes of `moduleDiags` for names and imports. -/
def moduleNameCode : ECode → Bool
  | .dollar_binding_invalid | .dollar_prefix_invalid | .global_reference_invalid
  | .store_invalid_subscription_module | .invalid_arguments_usage
  | .import_svelte_internal_forbidden | .runes_mode_invalid_import => true
  | _ => false

/-- **The codes of the compile errors of a Svelte module.** -/
def moduleVerdict (i : ModInput) : List UCode :=
  (match validateModule i.options with
    | .error e => [.ext e]
    | .ok _ => []) ++
  (((moduleDiags i.module).filter (fun d => moduleNameCode d.code)).map (fun d => .es d.code)) ++
  ((moduleRuneDiags i.module.roots).filter (fun d => runeCode d.code)).map (fun d => .base d.code) ++
  (Pkg03Scoping02.moduleScopeDiags i.module).map (fun d => .base d.code) ++
  (runeCallDiags (moduleEnv i.module.roots i.side) [moduleGroup i.module]).map (fun d => .base d.code) ++
  (progDiags none true [] i.prog i.prog).map (·.code) ++
  (if asyncOption i.options then [] else
    (derivedAwaits (moduleRunes i.module.roots) (moduleSrcs i.module)).map
      (fun _ => .base .experimental_async)) ++
  (if (i.constructs.filter (XCtx.tsInvalid i.constructs)).isEmpty then []
    else [.ext .typescript_invalid_feature])

/-- **The early errors of a Svelte module**, one constructor for each group of clauses. -/
inductive ModErr (i : ModInput) : UCode → Prop
  /-- a fault of the compile options (sec-compile-options-errors) -/
  | options {k : XCode} : Pkg01SourceText11.Fault Pkg01SourceText11.module i.options k → ModErr i (.ext k)
  /-- scope.dollar.binding: a declaration of `$` -/
  | dollarBinding {d : Decl} : d ∈ decls (analyze i.module.roots) → Pkg03Scoping02.ModuleChecked d →
      d.name = "$" → ModErr i (.es .dollar_binding_invalid)
  /-- scope.dollar.runes-declarations: a declaration of another name that starts with `$` -/
  | dollarPrefix {d : Decl} : d ∈ decls (analyze i.module.roots) → Pkg03Scoping02.ModuleChecked d →
      d.name ≠ "$" → d.name.startsWith "$" = true → ModErr i (.es .dollar_prefix_invalid)
  /-- source.module.dollar-dollar, source.module.store-subscription: a reference -/
  | reference {k : ECode} {n : String} {s : Span} {cx : Es.Ctx} :
      k = .global_reference_invalid ∨ k = .store_invalid_subscription_module →
      Pkg03Scoping02.ReferenceError (analyze i.module.roots) k n cx →
      ((∃ r ∈ refs (analyze i.module.roots), r.name = n ∧ r.sp = s ∧ r.ctx = cx) ∨
        Item.classExpr n s cx ∈ analyze i.module.roots) → ModErr i (.es k)
  /-- scope.arguments: `arguments` outside functions -/
  | arguments {r : Ref} : r ∈ refs (analyze i.module.roots) → r.name = "arguments" →
      r.resolved (decls (analyze i.module.roots)) = none →
      ¬ Pkg03Scoping02.InFunction i.module.roots (Pkg03Scoping02.refItem r) → ModErr i (.es .invalid_arguments_usage)
  /-- source.module.internal-import: an import from `svelte/internal…` -/
  | internal {rest specs imported sp} : .importDecl ("svelte/internal" ++ rest) specs imported sp ∈
      i.module.roots → ModErr i (.es .import_svelte_internal_forbidden)
  /-- source.module.internal-import: an import of `beforeUpdate` or `afterUpdate` -/
  | hooks {specs imported sp} : .importDecl "svelte" specs imported sp ∈ i.module.roots →
      "beforeUpdate" ∈ imported ∨ "afterUpdate" ∈ imported → ModErr i (.es .runes_mode_invalid_import)
  /-- scope.duplicate -/
  | duplicate {l₁ d₁ l₂ d₂ l₃} : decls (analyze i.module.roots) = l₁ ++ d₁ :: l₂ ++ d₂ :: l₃ →
      d₁.name = d₂.name → d₁.scope = d₂.scope → d₁.form ≠ .var_ → d₂.form ≠ .var_ →
      d₁.form ≠ .typeImport → d₂.form ≠ .typeImport → ModErr i (.base .declaration_duplicate)
  /-- scope.dollar.class-expression: a class expression with the name of a rune -/
  | classRune {n s cx} : Item.classExpr n s cx ∈ analyze i.module.roots →
      Rune.baseNames.contains n = true → resolveIn (decls (analyze i.module.roots)) cx.chain n = none →
      ModErr i (.base .rune_missing_parentheses)
  /-- runes.name.*: a rune reference with another keypath, or without a call -/
  | runeName {r : SiteRef} {k : Code} : runeCode k = true → r ∈ siteRefs i.module.roots →
      isModRuneRef (decls (analyze i.module.roots)) r = true → RuneErr k r.name r.steps →
      ModErr i (.base k)
  /-- the arguments and the placement of a rune call -/
  | runeCall {k : Code} {s : Span} : CallErr (moduleEnv i.module.roots i.side) [moduleGroup i.module] k s →
      ModErr i (.base k)
  /-- assignments, exports and classes -/
  | prog {k : UCode} : ProgErr none true [] i.prog i.prog k → ModErr i k
  /-- async.enable.required-derived: `await` in the argument of `$derived` without
      `experimental.async` -/
  | await {r p a s} : asyncOption i.options = false → r ∈ i.module.roots → At r p (.await a s) →
      InDerivedArg (moduleRunes i.module.roots) p → ModErr i (.base .experimental_async)
  /-- sec-typescript-early-errors -/
  | typescript : InvalidConstruct i.constructs → ModErr i (.ext .typescript_invalid_feature)

/-- Empty options have no fault (sec-validatecompileoptions). -/
theorem empty_options : ∃ ws, validateModule (.object []) = .ok ws := by
  rw [Pkg01SourceText11.validateModule_ok_iff]
  intro e h
  have hu : ∀ k, (OptValue.object []).get k = .undefined := fun _ => rfl
  cases h with
  | notObject h => exact h _ rfl
  | unrecognised h hp => cases h; cases hp
  | value _ _ hd => exact hd (hu _)
  | nested _ _ hd => exact hd (hu _)
  | removed _ hd => exact hd (hu _)

/-- The codes of `moduleNameCode` in `moduleDiags`, each under its condition. -/
theorem module_name_iff (i : ModInput) (k : ECode) :
    (∃ s, (⟨k, s⟩ : EDiag) ∈ moduleDiags i.module ∧ moduleNameCode k = true) →
      ModErr i (.es k) := by
  obtain ⟨ws, hv⟩ := empty_options
  rintro ⟨s, h, hk⟩
  unfold moduleNameCode at hk
  split at hk
  · obtain ⟨d, h1, h2, _, h3⟩ := (Pkg03Scoping02.module_dollar_binding_iff _ _).mp h
    exact .dollarBinding h1 h2 h3
  · obtain ⟨d, h1, h2, _, h3, h4⟩ := (Pkg03Scoping02.module_dollar_prefix_iff _ _).mp h
    exact .dollarPrefix h1 h2 h3 h4
  · obtain ⟨n, cx, h1, h2⟩ := (Pkg03Scoping02.module_reference_iff _ (.inl rfl) _).mp h
    exact .reference (.inl rfl) h1 h2
  · obtain ⟨n, cx, h1, h2⟩ := (Pkg03Scoping02.module_reference_iff _ (.inr rfl) _).mp h
    exact .reference (.inr rfl) h1 h2
  · obtain ⟨r, h1, _, h2, h3, h4⟩ := (Pkg03Scoping02.module_arguments_tree_iff _ _).mp h
    exact .arguments h1 h2 h3 h4
  · obtain ⟨rest, specs, imported, h1⟩ := (Pkg01SourceText03.module_internal_iff _ i.side _ [] hv _).mp
      ((Pkg01SourceText03.checkModuleFull_ofE _ i.side _ [] hv _ rfl).mpr h)
    exact .internal h1
  · obtain ⟨specs, imported, h1, h2⟩ := (Pkg01SourceText03.module_hooks_iff _ i.side _ [] hv _).mp
      ((Pkg01SourceText03.checkModuleFull_ofE _ i.side _ [] hv _ rfl).mpr h)
    exact .hooks h1 h2
  · cases hk

theorem mem_names {i : ModInput} {k : ECode} (hk : moduleNameCode k = true) {s : Span}
    (h : (⟨k, s⟩ : EDiag) ∈ moduleDiags i.module) :
    UCode.es k ∈ ((moduleDiags i.module).filter (fun d => moduleNameCode d.code)).map
      (fun d => .es d.code) :=
  List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨h, hk⟩, rfl⟩

theorem scope_diags {m : ModuleInput} {d : Diagnostic} (h : d ∈ Pkg03Scoping02.moduleScopeDiags m) :
    d.code = .declaration_duplicate ∨ d.code = .rune_missing_parentheses := by
  unfold Pkg03Scoping02.moduleScopeDiags at h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; exact .inl rfl
  · unfold Pkg03Scoping02.moduleClassRunes at h
    obtain ⟨x, _, h⟩ := List.mem_flatMap.mp h
    split at h
    · dsimp only at h
      split at h
      · simp only [modRuneDiags, modKeypath, modKeypathCodes, List.map_cons, List.map_nil,
          List.mem_singleton] at h
        subst h; exact .inr rfl
      · cases h
    · cases h

/-- The input of a Svelte module: the trees have the shape of parsed trees
    (`Pkg05DerivedEffects01.Prog.ok`). -/
def ModInput.Ok (i : ModInput) : Prop := i.prog.ok = true

/-- Every error of the module is one that the clauses require. -/
theorem module_sound (i : ModInput) (ho : i.Ok) {k : UCode} (h : k ∈ moduleVerdict i) : ModErr i k := by
  unfold moduleVerdict at h
  simp only [List.mem_append, List.mem_map, List.mem_filter] at h
  rcases h with ((((((h | h) | h) | h) | h) | h) | h) | h
  · split at h
    · rename_i e he
      rw [List.mem_singleton] at h; subst h
      have := Pkg01SourceText11.validateModule_spec i.options
      rw [he] at this
      exact .options this
    · cases h
  · obtain ⟨⟨k', s⟩, ⟨h, hk⟩, rfl⟩ := h
    exact module_name_iff i k' ⟨s, h, hk⟩
  · obtain ⟨⟨k', s⟩, ⟨h, hk⟩, rfl⟩ := h
    obtain ⟨r, h1, h2, _, h3⟩ := (Pkg04State01.mem_module_iff hk).mp h
    exact .runeName hk h1 h2 h3
  · obtain ⟨⟨k', s⟩, h, rfl⟩ := h
    rcases scope_diags h with hk | hk <;> dsimp only at hk <;> subst hk
    · obtain ⟨_, _, _, _, _, h1, _, h2, h3, h4, h5, h6, h7⟩ :=
        (Pkg03Scoping02.module_duplicate_iff _ _).mp h
      exact .duplicate h1 h2 h3 h4 h5 h6 h7
    · obtain ⟨n, cx, h1, h2, h3⟩ := (Pkg03Scoping02.module_class_rune_iff _ _).mp h
      exact .classRune h1 h2 h3
  · obtain ⟨⟨k', s⟩, h, rfl⟩ := h
    exact .runeCall ((mem_runeCallDiags _ _ _ _).mp h)
  · obtain ⟨⟨k', s⟩, h, rfl⟩ := h
    exact .prog ((prog_iff ho ho).mp ⟨s, h⟩)
  · split at h
    · cases h
    · rename_i hn
      obtain ⟨s, h', rfl⟩ := List.mem_map.mp h
      obtain ⟨src, hs, p, ⟨a, ha⟩, hd⟩ := (Pkg08Async01.mem_derivedAwaits _ _ _).mp h'
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
      exact .await (by simpa using hn) hr ha hd
  · split at h
    · cases h
    · rename_i hn
      rw [List.mem_singleton] at h; subst h
      exact .typescript ((invalidConstruct_iff _).mp (by simpa using hn))

/-- Every early error of the module is reported, with the code of its clause; for a fault of the
    compile options, one of the faults is reported. -/
theorem module_complete (i : ModInput) (ho : i.Ok) {k : UCode} (h : ModErr i k) :
    k ∈ moduleVerdict i ∨ ∃ e e', k = .ext e ∧
      Pkg01SourceText11.Fault Pkg01SourceText11.module i.options e ∧
      Pkg01SourceText11.Fault Pkg01SourceText11.module i.options e' ∧ .ext e' ∈ moduleVerdict i := by
  unfold moduleVerdict
  have at2 : ∀ {k : ECode} {s : Span}, moduleNameCode k = true → (⟨k, s⟩ : EDiag) ∈ moduleDiags i.module →
      UCode.es k ∈ ((moduleDiags i.module).filter (fun d => moduleNameCode d.code)).map
        (fun d => UCode.es d.code) := fun hk h => mem_names hk h
  obtain ⟨ws, hv⟩ := empty_options
  simp only [List.mem_append]
  cases h with
  | @options k h =>
    refine .inr ⟨k, ?_⟩
    have := Pkg01SourceText11.validateModule_spec i.options
    split at this
    · rename_i e he
      exact ⟨e, rfl, h, this, by simp [he]⟩
    · exact absurd h (this.1 _)
  | dollarBinding h1 h2 h3 =>
    exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr (at2 rfl
      ((Pkg03Scoping02.module_dollar_binding_iff _ _).mpr ⟨_, h1, h2, rfl, h3⟩)))))))))
  | dollarPrefix h1 h2 h3 h4 =>
    exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr (at2 rfl
      ((Pkg03Scoping02.module_dollar_prefix_iff _ _).mpr ⟨_, h1, h2, rfl, h3, h4⟩)))))))))
  | reference h1 h2 h3 =>
    refine .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr (at2 (by rcases h1 with rfl | rfl <;> rfl)
      ((Pkg03Scoping02.module_reference_iff _ h1 _).mpr ⟨_, _, h2, h3⟩)))))))))
  | arguments h1 h2 h3 h4 =>
    exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr (at2 rfl
      ((Pkg03Scoping02.module_arguments_tree_iff _ _).mpr ⟨_, h1, rfl, h2, h3, h4⟩)))))))))
  | internal h1 =>
    exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr (at2 rfl
      ((Pkg01SourceText03.checkModuleFull_ofE _ i.side _ [] hv _ rfl).mp
        ((Pkg01SourceText03.module_internal_iff _ i.side _ [] hv _).mpr ⟨_, _, _, h1⟩))))))))))
  | hooks h1 h2 =>
    exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr (at2 rfl
      ((Pkg01SourceText03.checkModuleFull_ofE _ i.side _ [] hv _ rfl).mp
        ((Pkg01SourceText03.module_hooks_iff _ i.side _ [] hv _).mpr ⟨_, _, h1, h2⟩))))))))))
  | duplicate h1 h2 h3 h4 h5 h6 h7 =>
    exact .inl (.inl (.inl (.inl (.inl (.inr (List.mem_map.mpr ⟨_,
      (Pkg03Scoping02.module_duplicate_iff _ _).mpr ⟨_, _, _, _, _, h1, rfl, h2, h3, h4, h5, h6, h7⟩, rfl⟩))))))
  | classRune h1 h2 h3 =>
    exact .inl (.inl (.inl (.inl (.inl (.inr (List.mem_map.mpr ⟨_,
      (Pkg03Scoping02.module_class_rune_iff _ _).mpr ⟨_, _, h1, h2, h3⟩, rfl⟩))))))
  | runeName h0 h1 h2 h3 =>
    exact .inl (.inl (.inl (.inl (.inl (.inl (.inr (List.mem_map.mpr ⟨_, List.mem_filter.mpr
      ⟨(Pkg04State01.mem_module_iff h0).mpr ⟨_, h1, h2, rfl, h3⟩, h0⟩, rfl⟩)))))))
  | runeCall h =>
    exact .inl (.inl (.inl (.inl (.inr (List.mem_map.mpr ⟨_, (mem_runeCallDiags _ _ _ _).mpr h, rfl⟩)))))
  | prog h =>
    obtain ⟨s, h⟩ := (prog_iff ho ho).mpr h
    exact .inl (.inl (.inl (.inr (List.mem_map.mpr ⟨_, h, rfl⟩))))
  | await h1 h2 h3 h4 =>
    refine .inl (.inl (.inr ?_))
    rw [ite_eq_right (by simp [h1])]
    exact List.mem_map.mpr ⟨_, (Pkg08Async01.mem_derivedAwaits _ _ _).mpr
      ⟨_, List.mem_map.mpr ⟨_, h2, rfl⟩, _, ⟨_, h3⟩, h4⟩, rfl⟩
  | typescript h =>
    refine .inl (.inr ?_)
    have := (invalidConstruct_iff _).mpr h
    rw [ite_eq_right (by simpa using this)]
    exact List.mem_singleton.mpr rfl

end SvelteElements.Pkg00Front12
