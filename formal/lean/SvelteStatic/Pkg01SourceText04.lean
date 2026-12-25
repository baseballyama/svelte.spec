/-
  Annex D.5 (SvelteStatic), package 01-source-text-04: the early phase of a Svelte module
  (sec-svelte-modules), from the source text and the compile options to the diagnostics.

  * `ModuleStatement`, `ModuleSyntax`: the abstract syntax of an ECMAScript *Module*, as an oracle
    gives it, with the forms of the exports kept. `ModuleParser` is the oracle: it answers for a
    source text and [TS] whether the text is a well-formed *Module*, up to the early error for an
    export of an undeclared name, which `exportsDeclared` decides here.
  * `earlyModule`: the validation of the options (sec-validatecompileoptions), the removal of a
    leading U+FEFF (step 1 of sec-preprocesscomponentsource), the parse with [TS] false, and the
    check of the module (`checkModuleFull`). The subcommand `module-source` runs it.
  * the theorems of this file: `parse_iff` (source.module.javascript), `ts_never`
    (source.module.no-typescript), `runes_option`, `component_options`, `rune_names`
    (source.module.runes), `global_reference_iff` (source.module.dollar-dollar), `store_iff`
    (source.module.store-subscription), `dollar_global` (source.module.dollar-global),
    `internal_iff`, `hooks_iff` (source.module.internal-import), `derived_export_iff`
    (source.module.derived-invalid-export), `state_export_iff` (source.module.state-invalid-export),
    `state_export_ok`, `export_neutral` (source.module.state-export-ok), `default_export_neutral`
    (source.module.default-export), `await_accepted` (source.module.top-level-await) and
    `label_ordinary` (source.module.labeled-dollar).

  See spec/93-annex-d-formal/05-static.md (sec-annex-d-static-modules).
-/
import SvelteStatic.Pkg01SourceText04Await
import SvelteStatic.Pkg01SourceText03Targets
import SvelteStatic.ModRunesWalk
import SvelteStatic.Pkg01SourceText02Nested
import SvelteSyntax.Preprocess

namespace SvelteStatic.Pkg01SourceText04

open SvelteCore SvelteStatic SvelteStatic.Es SvelteStatic.Unified
open SvelteStatic.Pkg01SourceText01 (Strip strip stripL stripL_eq)
open SvelteStatic.Pkg01SourceText02 (Whole relabel relabelL)
open SvelteStatic.Pkg01SourceText03 (Writes)
open SvelteStatic.Pkg05DerivedEffects01 (boundIds boundIdsL)
open SvelteStatic.Pkg03Scoping02 (GlobalName TopDeclared RefError ReferenceError)

/-! ## The syntax of a module -/

/-- A statement of a Svelte module (ECMA-262 ModuleItem; sec-svelte-modules-early-errors): a
    statement or an import declaration; an exported declaration; `export { ... }` without a `from`
    clause, with the local names and the spans of the specifiers; an export with a `from` clause;
    `export default` with its declaration or expression. -/
inductive ModuleStatement where
  | plain (e : Es)
  | exported (declaration : Es)
  | exportList (specifiers : List (Ident × Span)) (span : Span)
  | reexport (type : String) (span : Span)
  | exportDefault (value : Es)
deriving Inhabited, Lean.ToJson, Lean.FromJson

/-- The syntax tree of a statement for the scope analysis (sec-annex-d-static-es): that of its
    declaration or expression, the references of an export list, and a leaf for a re-export. -/
def ModuleStatement.tree : ModuleStatement → Es
  | .plain e | .exported e | .exportDefault e => e
  | .exportList ls sp => .exportNamed (ls.map fun (i, _) => .ident i.name i.span) sp
  | .reexport t sp => .leaf t sp

/-- The bindings that a statement exports by their local names, of the three forms of
    source.module.state-invalid-export and source.module.derived-invalid-export. An export with a
    `from` clause has none. -/
def ModuleStatement.exports : ModuleStatement → List Ident
  | .exported (.varDecl _ ds _) => ds.flatMap fun
    | .declarator t _ _ => (boundIds t).map fun x => ⟨x.1, x.2⟩
    | _ => []
  | .exportList ls _ => ls.map fun (i, sp) => ⟨i.name, sp⟩
  | .exportDefault (.ident n sp) => [⟨n, sp⟩]
  | _ => []

/-- The abstract syntax of a Svelte module: its statements, its span, and the syntax facts of
    `SideTable` (sec-svelte-modules-syntax). -/
structure ModuleSyntax where
  statements : List ModuleStatement
  span : Span
  side : SideTable := {}
deriving Inhabited

/-- The syntax trees of a module. **In a Svelte module `$` is a label like any other**
    (source.module.labeled-dollar): `relabel true` takes from every labelled statement the mark of
    the label `$`, which means a reactive statement in the instance script of a component. -/
def ModuleSyntax.roots (s : ModuleSyntax) : List Es := s.statements.map fun st => relabel true st.tree

/-- The input of `checkModuleFull` (sec-svelte-modules-early-errors). -/
def ModuleSyntax.input (s : ModuleSyntax) : ModuleInput :=
  ⟨s.roots, s.span, s.statements.flatMap (·.exports)⟩

/-- The ECMAScript parser as an oracle (ECMA-262 16.2; sec-svelte-modules-syntax): the answer for
    [TS] and a source text, `none` when the text is not a well-formed *Module*. It does not decide the
    early error for `export { x }` of an undeclared `x`. -/
abbrev ModuleParser := Bool → List Nat → Option ModuleSyntax

/-- Every local name of an export list is declared at the top level of the module (ECMA-262 16.2.1.1:
    "It is a Syntax Error if any element of the ExportedBindings of ModuleItemList does not also occur
    in either the VarDeclaredNames of ModuleItemList, or the LexicallyDeclaredNames of
    ModuleItemList"; source.module.javascript). -/
def exportsDeclared (s : ModuleSyntax) : Bool :=
  let ds := decls (analyze s.roots)
  s.statements.all fun
    | .exportList ls _ => ls.all fun x => ds.any fun d => d.name == x.1.name && d.scope.tag == .outer
    | _ => true

/-- The result of the early phase of a Svelte module (sec-diagnostic-codes): the error of the
    options, the error of the parser, or the diagnostics of the check. -/
inductive EarlyModule where
  | optionsError (e : XCode)
  | syntaxError (code : String)
  | checked (ds : List UDiag)
deriving Inhabited

/-- **The early phase of a Svelte module** (sec-svelte-modules): the options are validated for a
    module compilation (sec-validatecompileoptions); a leading U+FEFF is removed; the text is parsed
    as an ECMAScript *Module* with [TS] false, and a text that is not one is rejected with
    `js_parse_error`; a module is checked by `checkModuleFull`, always in runes mode. -/
def earlyModule (parse : ModuleParser) (input : List Nat) (co : OptValue) (filtered : List String) :
    EarlyModule :=
  match validateModule co with
  | .error e => .optionsError e
  | .ok _ =>
    match parse false (SvelteSyntax.preprocess input).text with
    | none => .syntaxError "js_parse_error"
    | some s =>
      if exportsDeclared s then .checked (checkModuleFull s.input s.side co filtered)
      else .syntaxError "js_parse_error"

/-! ## source.module.javascript, source.module.no-typescript -/

/-- The source text is a well-formed ECMAScript *Module* with the syntax `s` (sec-svelte-modules-syntax):
    the text without a leading U+FEFF is one for the parser without TypeScript, and every local name
    of an export list is declared at the top level. -/
def WellFormed (parse : ModuleParser) (input : List Nat) (s : ModuleSyntax) : Prop :=
  parse false (if input.head? = some 0xFEFF then input.tail else input) = some s ∧
    ∀ ls sp, .exportList ls sp ∈ s.statements → ∀ x ∈ ls,
      TopDeclared (decls (analyze s.roots)) x.1.name

theorem exportsDeclared_iff (s : ModuleSyntax) : exportsDeclared s = true ↔
    ∀ ls sp, .exportList ls sp ∈ s.statements → ∀ x ∈ ls,
      TopDeclared (decls (analyze s.roots)) x.1.name := by
  unfold exportsDeclared
  simp only [List.all_eq_true]
  constructor
  · intro h ls sp hm x hx
    have := h _ hm
    simp only [List.all_eq_true] at this
    exact (Pkg03Scoping02.topDeclared_iff _ _).mp (this x hx)
  · intro h st hm
    split
    · simp only [List.all_eq_true]
      exact fun x hx => (Pkg03Scoping02.topDeclared_iff _ _).mpr (h _ _ hm x hx)
    · rfl

variable {parse : ModuleParser} {input : List Nat} {s : ModuleSyntax} {co : OptValue}
  {filtered : List String} {ws : List AnyCode}

/-- A well-formed module is checked. -/
theorem early_checked (hw : WellFormed parse input s) (hv : validateModule co = .ok ws) :
    earlyModule parse input co filtered = .checked (checkModuleFull s.input s.side co filtered) := by
  unfold earlyModule
  rw [hv, SvelteSyntax.preprocess_text, hw.1]
  simp only [(exportsDeclared_iff s).mpr hw.2, ↓reduceIte]

/-- **The source text of a Svelte module is parsed as an ECMAScript *Module***
    (source.module.javascript), for every parser, source text and accepted options object: the text is
    rejected with `js_parse_error` if and only if it is not a well-formed *Module*, the export of an
    undeclared name included; and every other text is checked. -/
theorem parse_iff (hv : validateModule co = .ok ws) :
    (earlyModule parse input co filtered = .syntaxError "js_parse_error" ↔
      ¬ ∃ s, WellFormed parse input s) ∧
    ((∃ ds, earlyModule parse input co filtered = .checked ds) ↔ ∃ s, WellFormed parse input s) := by
  by_cases h : ∃ s, WellFormed parse input s
  · obtain ⟨s, hs⟩ := h
    rw [early_checked hs hv]
    exact ⟨⟨fun h => (by cases h), fun h => absurd ⟨s, hs⟩ h⟩, ⟨fun _ => ⟨s, hs⟩, fun _ => ⟨_, rfl⟩⟩⟩
  · have hr : earlyModule parse input co filtered = .syntaxError "js_parse_error" := by
      unfold earlyModule
      rw [hv, SvelteSyntax.preprocess_text]
      dsimp only
      split
      · rfl
      · rename_i s hp
        split
        · rename_i hd
          exact absurd ⟨s, hp, (exportsDeclared_iff s).mp hd⟩ h
        · rfl
    rw [hr]
    exact ⟨⟨fun _ => h, fun _ => rfl⟩, ⟨fun ⟨_, h⟩ => (by cases h), fun h' => absurd h' h⟩⟩

/-- An export list with a name that the top level does not declare (source.module.javascript). -/
theorem undeclared_export (hv : validateModule co = .ok ws)
    (hp : parse false (if input.head? = some 0xFEFF then input.tail else input) = some s)
    {ls : List (Ident × Span)} {sp : Span} (hm : .exportList ls sp ∈ s.statements) {x : Ident × Span}
    (hx : x ∈ ls) (hn : ¬ TopDeclared (decls (analyze s.roots)) x.1.name) :
    earlyModule parse input co filtered = .syntaxError "js_parse_error" := by
  refine (parse_iff hv).1.mpr ?_
  rintro ⟨s', h1, h2⟩
  rw [hp] at h1; cases h1
  exact hn (h2 _ _ hm x hx)

/-- **TypeScript syntax is not accepted** (source.module.no-typescript): the early phase never asks
    whether the text is a module with [TS] true, for whatever options; so a text that is a
    module only with TypeScript syntax is rejected with `js_parse_error`. -/
theorem ts_never :
    (∀ parse' : ModuleParser, (∀ t, parse' false t = parse false t) →
      earlyModule parse' input co filtered = earlyModule parse input co filtered) ∧
    (validateModule co = .ok ws →
      parse false (if input.head? = some 0xFEFF then input.tail else input) = none →
      earlyModule parse input co filtered = .syntaxError "js_parse_error") := by
  constructor
  · intro parse' h
    unfold earlyModule
    rw [h]
  · intro hv hn
    refine (parse_iff hv).1.mpr ?_
    rintro ⟨s, h, _⟩
    rw [hn] at h; cases h

/-! ## source.module.runes -/

/-- An option name that step 2.a of sec-validatecompileoptions rejects. -/
def unrecognised (p : OptProp) : Bool :=
  !(Options.topRows.any (·.1 == p.key)) && !Options.removedErrors.contains p.key &&
    !(Options.removedWarnings.any (·.1 == p.key)) && !Options.prototypeNames.contains p.key

/-- Two options objects that agree on the module options, and of which both or none have an
    unrecognised name, are validated in the same way. -/
theorem validate_congr {ps ps' : List OptProp} (h1 : ps.any unrecognised = ps'.any unrecognised)
    (h2 : ∀ k, moduleRowNames.contains k = true → (OptValue.object ps).get k = (OptValue.object ps').get k) :
    validateModule (.object ps) = validateModule (.object ps') := by
  unfold validateModule
  dsimp only
  unfold unrecognised at h1
  rw [h1]
  split
  · rfl
  · rw [h2 "generate" (by decide)]
    congr 1
    exact foldlM_congr _ _ moduleRows [] (fun r hr acc => by rw [h2 r.1 (moduleRows_names r hr)])

theorem early_congr {ps ps' : List OptProp} (h1 : ps.any unrecognised = ps'.any unrecognised)
    (h2 : ∀ k, moduleRowNames.contains k = true → (OptValue.object ps).get k = (OptValue.object ps').get k) :
    earlyModule parse input (.object ps) filtered = earlyModule parse input (.object ps') filtered := by
  unfold earlyModule checkModuleFull
  rw [validate_congr h1 h2, h2 "experimental" (by decide)]

/-- **The option `runes` has no effect on a Svelte module** (source.module.runes: "whatever compile
    options are given"), whatever its value is: the result is the one without it. -/
theorem runes_option (v : OptValue) (ps : List OptProp) :
    earlyModule parse input (.object (⟨"runes", v⟩ :: ps)) filtered =
      earlyModule parse input (.object ps) filtered := by
  refine early_congr ?_ fun k hk => ?_
  · rw [List.any_cons]
    have : unrecognised ⟨"runes", v⟩ = false := by
      show (_ && _ && _ && _) = false
      have : (Options.topRows.any fun x => x.1 == "runes") = true := by decide
      simp [this]
    rw [this, Bool.false_or]
  · show ((_ :: ps).find? _).elim _ _ = _
    rw [List.find?_cons]
    have : ("runes" == k) = false := by
      rw [beq_eq_false_iff_ne]; rintro rfl; exact absurd hk (by decide)
    simp only [this]
    rfl

/-- **No option of a component has an effect on a Svelte module** (source.module.runes): an options
    object without an unrecognised name gives the result of the object with only its module
    options (`filename`, `rootDir`, `dev`, `generate`, `warningFilter`, `experimental`). -/
theorem component_options (ps : List OptProp) (hr : ∀ p ∈ ps, unrecognised p = false) :
    earlyModule parse input (.object ps) filtered =
      earlyModule parse input (.object (ps.filter fun p => moduleRowNames.contains p.key)) filtered := by
  refine early_congr ?_ fun k hk => ?_
  · have h1 : ps.any unrecognised = false := by
      rw [List.any_eq_false]; intro p hp; simp [hr p hp]
    have h2 : (ps.filter fun p => moduleRowNames.contains p.key).any unrecognised = false := by
      rw [List.any_eq_false]; intro p hp; simp [hr p (List.mem_filter.mp hp).1]
    rw [h1, h2]
  · show (ps.find? _).elim _ _ = ((ps.filter _).find? _).elim _ _
    rw [List.find?_filter]
    congr 1
    congr 1
    funext p
    by_cases h : (p.key == k) = true
    · rw [beq_iff_eq.mp h, hk]; simp
    · simp [h]

/-- A diagnostic of the early phase (sec-diagnostic-codes). -/
def Reported (parse : ModuleParser) (input : List Nat) (co : OptValue) (filtered : List String)
    (d : UDiag) : Prop :=
  ∃ ds, earlyModule parse input co filtered = .checked ds ∧ d ∈ ds

theorem reported_iff (hw : WellFormed parse input s) (hv : validateModule co = .ok ws) (d : UDiag) :
    Reported parse input co filtered d ↔ d ∈ checkModuleFull s.input s.side co filtered := by
  unfold Reported
  rw [early_checked hw hv]
  exact ⟨fun ⟨_, h, hd⟩ => (by cases h; exact hd), fun h => ⟨_, rfl, h⟩⟩

theorem reported_ofE (hw : WellFormed parse input s) (hv : validateModule co = .ok ws) (d : EDiag)
    (hs : (UDiag.ofE d).code.severity = .error) :
    Reported parse input co filtered (UDiag.ofE d) ↔ d ∈ moduleDiags s.input :=
  (reported_iff hw hv _).trans (Pkg01SourceText03.checkModuleFull_ofE _ _ _ _ hv d hs)

theorem mem_ite {α : Type} {p : Prop} [Decidable p] {a b : List α} {x : α}
    (h : x ∈ if p then a else b) : x ∈ a ∨ x ∈ b := by
  split at h
  · exact .inl h
  · exact .inr h

theorem callCodes_error (p : SParent) (n : String) (spr : List Bool) (st : List RefStep) :
    ∀ c ∈ modCallCodes p n spr st, c.severity = .error := by
  intro c hc
  have hp : ∀ (r : Rune) (p : SParent), ∀ c ∈ (modPlacement r p).toList, c.severity = .error := by
    intro r p c hc
    rw [Option.mem_toList] at hc
    unfold modPlacement at hc
    repeat' split at hc
    all_goals first | (cases hc; rfl) | cases hc
  have h1 : ∀ (q : Prop) [Decidable q] (k : Code), k.severity = .error →
      ∀ c ∈ (if q then [k] else []), c.severity = .error := by
    intro q _ k hk c hc
    rcases mem_ite hc with hc | hc
    · cases List.mem_singleton.mp hc; exact hk
    · cases hc
  unfold modCallCodes at hc
  dsimp only at hc
  split at hc
  · cases hc
  · rcases List.mem_append.mp hc with hc | hc
    · split at hc
      · rcases mem_ite hc with hc | hc
        · cases hc
        · cases List.mem_singleton.mp hc; rfl
      · cases hc
    · rcases mem_ite hc with hc | hc
      · exact h1 _ _ rfl _ hc
      · rcases mem_ite hc with hc | hc
        · rcases List.mem_append.mp hc with hc | hc
          · rcases List.mem_append.mp hc with hc | hc
            · exact h1 _ _ rfl _ hc
            · exact h1 _ _ rfl _ hc
          · exact h1 _ _ rfl _ hc
        · rcases List.mem_append.mp hc with hc | hc
          · rcases List.mem_append.mp hc with hc | hc
            · rcases List.mem_append.mp hc with hc | hc
              · exact h1 _ _ rfl _ hc
              · exact h1 _ _ rfl _ hc
            · exact h1 _ _ rfl _ hc
          · exact hp _ _ _ hc

theorem keypath_error (p : SParent) : ∀ (st : List RefStep) (n : String),
    ∀ c ∈ modKeypathCodes p n st, c.severity = .error
  | [], _, c, h => by cases List.mem_singleton.mp h; rfl
  | .computed :: _, _, c, h => by cases List.mem_singleton.mp h; rfl
  | .callee .. :: st, n, c, h => callCodes_error p n _ st c h
  | .member q :: st, n, c, h => by
    simp only [modKeypathCodes] at h
    split at h
    · exact keypath_error p st _ c h
    · repeat' split at h
      all_goals cases List.mem_singleton.mp h; rfl

/-- **Rune names refer to runes** (source.module.runes), for every module and every accepted options
    object, `runes: false` included: every reference with the name of a rune that no declaration of
    the module has is a rune reference. The rules of the runes apply to it (`modRuneDiags`, for its
    steps and its place), and it is no store subscription, also when the module declares the name
    without its `$` (source.module.store-subscription). -/
theorem rune_names (hw : WellFormed parse input s) (hv : validateModule co = .ok ws) {r : SiteRef}
    (hr : r ∈ siteRefs s.roots) (hb : r.name ∈ Rune.baseNames)
    (hn : resolveIn (decls (analyze s.roots)) r.ctx.chain r.name = none) :
    (∀ d ∈ modRuneDiags r, Reported parse input co filtered (UDiag.ofBase d)) ∧
      ¬ ReferenceError (analyze s.roots) .store_invalid_subscription_module r.name r.ctx := by
  constructor
  · intro d hd
    rw [reported_iff hw hv]
    have hsev : (UDiag.ofBase d).code.severity = .error := by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
      exact keypath_error _ _ _ c hc
    refine (checkModuleFull_errors s.input s.side co filtered ws hv).1 _ ?_ hsev
    refine (Pkg03Scoping02.checkModuleU_ofBase _ _ _ _).mpr (.inl (List.mem_flatMap.mpr ⟨r, hr, ?_⟩))
    have hn' : resolveIn (decls (analyze s.input.roots)) r.ctx.chain r.name = none := hn
    rw [ite_eq_left (by
      simp only [isModRuneRef, List.contains_iff_mem.mpr hb, hn', Option.isNone_none, Bool.and_self])]
    exact hd
  · rintro ⟨_, ⟨h, _⟩ | ⟨_, _, _, _, h, _⟩⟩
    · cases h
    · unfold isRuneRef at h
      rw [List.contains_iff_mem.mpr hb] at h; cases h

/-! ## source.module.dollar-dollar, source.module.store-subscription, source.module.dollar-global -/

/-- `n` is read, or written, or is the name of a class expression, at `sp` in the scope chain `cx`. -/
def NamedAt (s : ModuleSyntax) (n : String) (sp : Span) (cx : Es.Ctx) : Prop :=
  (∃ r ∈ refs (analyze s.roots), r.name = n ∧ r.sp = sp ∧ r.ctx = cx) ∨
    Item.classExpr n sp cx ∈ analyze s.roots

/-- **`global_reference_invalid` in a Svelte module** (source.module.dollar-dollar), for every module
    and every accepted options object: it is reported at `sp` if and only if there is at `sp` a
    reference that no declaration of the module binds and whose name is `$`, or begins with
    `$$` and is none of `$$props`, `$$restProps` and `$$slots`. -/
theorem global_reference_iff (hw : WellFormed parse input s) (hv : validateModule co = .ok ws)
    (sp : Span) : Reported parse input co filtered ⟨.es .global_reference_invalid, sp⟩ ↔
      ∃ n cx, NamedAt s n sp cx ∧ resolveIn (decls (analyze s.roots)) cx.chain n = none ∧
        (n = "$" ∨ (∃ rest, n = "$$" ++ rest) ∧ n ≠ "$$props" ∧ n ≠ "$$restProps" ∧ n ≠ "$$slots") := by
  refine (reported_ofE hw hv ⟨.global_reference_invalid, sp⟩ rfl).trans ?_
  rw [Pkg03Scoping02.module_global_reference_iff]
  refine exists_congr fun n => exists_congr fun cx => ?_
  unfold GlobalName NamedAt
  rw [Pkg01SourceText03.prefix_iff]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h3, h2, h1⟩, fun ⟨h1, h2, h3⟩ => ⟨h3, h2, h1⟩⟩

theorem not_rune_ref {n : String} : isRuneRef n = false ↔ n ∉ Rune.baseNames := by
  unfold isRuneRef
  rw [← Bool.not_eq_true, List.contains_iff_mem]

/-- **`store_invalid_subscription_module`** (source.module.store-subscription), for every module and
    every accepted options object: it is reported at `sp` if and only if there is at `sp` a reference
    `$s` that no declaration binds, that is not the name of a rune, that is not one of the names
    of source.module.dollar-dollar, and whose `s` is declared at the top level of the module. A name
    that only a nested scope declares does not count, and neither does the name of a rune, whatever
    the module declares. -/
theorem store_iff (hw : WellFormed parse input s) (hv : validateModule co = .ok ws)
    (sp : Span) : Reported parse input co filtered ⟨.es .store_invalid_subscription_module, sp⟩ ↔
      ∃ n cx, NamedAt s n sp cx ∧ resolveIn (decls (analyze s.roots)) cx.chain n = none ∧
        n.startsWith "$" = true ∧ 1 < n.length ∧ n ∉ Rune.baseNames ∧ ¬ GlobalName n ∧
        TopDeclared (decls (analyze s.roots)) (dropChars n 1) := by
  refine (reported_ofE hw hv ⟨.store_invalid_subscription_module, sp⟩ rfl).trans ?_
  rw [Pkg03Scoping02.module_reference_iff _ (.inr rfl)]
  refine exists_congr fun n => exists_congr fun cx => ?_
  unfold ReferenceError RefError
  rw [not_rune_ref]
  constructor
  · rintro ⟨⟨h1, ⟨h, _⟩ | ⟨_, h2, h3, h4, h5, h6⟩⟩, h⟩
    · cases h
    · exact ⟨h, h1, h3, h4, h5, h2, h6⟩
  · rintro ⟨h, h1, h3, h4, h5, h2, h6⟩
    exact ⟨⟨h1, .inr ⟨rfl, h2, h3, h4, h5, h6⟩⟩, h⟩

/-- No two references of the module, and no reference and name of a class expression, have the
    same span: so it is for the trees of a parsed text. The command evaluates it. -/
def RefsApart (s : ModuleSyntax) : Prop :=
  ((refs (analyze s.roots)).map (·.sp)).Nodup ∧
    ∀ r ∈ refs (analyze s.roots), ∀ n cx, Item.classExpr n r.sp cx ∉ analyze s.roots

/-- **A reference to another `$`-prefixed name is a reference to a global variable**
    (source.module.dollar-global), for every module and every accepted options object: a reference
    `$s` that no declaration binds, that is not the name of a rune, whose second character is not
    `$` and whose `s` the top level of the module does not declare (a nested scope may declare it)
    is no early error. Neither of the two errors about `$` names is reported for it, nor a rule of the
    runes, nor, for an assignment, the one about constants. -/
theorem dollar_global (hw : WellFormed parse input s) (hv : validateModule co = .ok ws)
    (ha : RefsApart s) {r : Ref} (hr : r ∈ refs (analyze s.roots))
    (hn : r.resolved (decls (analyze s.roots)) = none) (hg : ¬ GlobalName r.name)
    (hb : r.name ∉ Rune.baseNames)
    (ht : ¬ TopDeclared (decls (analyze s.roots)) (dropChars r.name 1)) :
    ¬ Reported parse input co filtered ⟨.es .global_reference_invalid, r.sp⟩ ∧
    ¬ Reported parse input co filtered ⟨.es .store_invalid_subscription_module, r.sp⟩ ∧
    r.sp ∉ moduleConstSpans s.roots ∧ (∀ d ∈ moduleRuneDiags s.roots, d.span ≠ r.sp) := by
  have huniq : ∀ r' ∈ refs (analyze s.roots), r'.sp = r.sp → r' = r :=
    fun r' h' e => Pkg01SourceText03.nodup_map_inj ha.1 r' h' r hr e
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [global_reference_iff hw hv]
    rintro ⟨n, cx, ⟨r', h', rfl, e, _⟩ | h, _, hg'⟩
    · rw [← Pkg01SourceText03.prefix_iff, huniq r' h' e] at hg'; exact hg hg'
    · exact ha.2 r hr n cx h
  · rw [store_iff hw hv]
    rintro ⟨n, cx, ⟨r', h', rfl, e, _⟩ | h, _, _, _, _, _, h6⟩
    · rw [huniq r' h' e] at h6; exact ht h6
    · exact ha.2 r hr n cx h
  · rw [moduleConst_iff]
    rintro ⟨r', h', e, _, _, d, hd, _⟩
    rw [huniq r' h' e, hn] at hd; cases hd
  · intro d hd e
    obtain ⟨x, hx, hs, hb', _⟩ := moduleRuneDiags_walk _ d hd
    rw [huniq x hx (hs.trans e), List.contains_iff_mem] at hb'
    exact hb hb'

/-! ## source.module.internal-import -/

theorem relabel_import {b : Bool} {e : Es} {src : String} {specs : List (Ident × Bool)} {im : List String}
    {sp : Span} : relabel b e = .importDecl src specs im sp ↔ e = .importDecl src specs im sp := by
  cases e <;> simp [relabel]

theorem mem_roots {e : Es} : e ∈ s.roots ↔ ∃ st ∈ s.statements, relabel true st.tree = e := List.mem_map

/-- **`import_svelte_internal_forbidden` applies to Svelte modules** (source.module.internal-import):
    it is reported exactly at the import declarations whose module specifier begins with
    `svelte/internal`. -/
theorem internal_iff (hw : WellFormed parse input s) (hv : validateModule co = .ok ws) (sp : Span) :
    Reported parse input co filtered ⟨.es .import_svelte_internal_forbidden, sp⟩ ↔
      ∃ st ∈ s.statements, ∃ rest specs imported,
        st.tree = .importDecl ("svelte/internal" ++ rest) specs imported sp := by
  refine (reported_iff hw hv _).trans ((Pkg01SourceText03.module_internal_iff _ _ _ _ hv sp).trans ?_)
  constructor
  · rintro ⟨rest, specs, im, h⟩
    obtain ⟨st, hs, h⟩ := mem_roots.mp h
    exact ⟨st, hs, rest, specs, im, relabel_import.mp h⟩
  · rintro ⟨st, hs, rest, specs, im, h⟩
    exact ⟨rest, specs, im, mem_roots.mpr ⟨st, hs, relabel_import.mpr h⟩⟩

/-- **`runes_mode_invalid_import` applies to Svelte modules** (source.module.internal-import): it is
    reported exactly at the import declarations from `svelte` of `beforeUpdate` or `afterUpdate`. -/
theorem hooks_iff (hw : WellFormed parse input s) (hv : validateModule co = .ok ws) (sp : Span) :
    Reported parse input co filtered ⟨.es .runes_mode_invalid_import, sp⟩ ↔
      ∃ st ∈ s.statements, ∃ specs imported, st.tree = .importDecl "svelte" specs imported sp ∧
        ("beforeUpdate" ∈ imported ∨ "afterUpdate" ∈ imported) := by
  refine (reported_iff hw hv _).trans ((Pkg01SourceText03.module_hooks_iff _ _ _ _ hv sp).trans ?_)
  constructor
  · rintro ⟨specs, im, h, hh⟩
    obtain ⟨st, hs, h⟩ := mem_roots.mp h
    exact ⟨st, hs, specs, im, relabel_import.mp h, hh⟩
  · rintro ⟨st, hs, specs, im, h, hh⟩
    exact ⟨specs, im, mem_roots.mpr ⟨st, hs, relabel_import.mpr h⟩, hh⟩

/-! ## The exports (source.module.derived-invalid-export, source.module.state-invalid-export) -/

/-- The statement exports the binding `n` of the module, and an error about it is reported at `sp`:
    an exported variable declaration (`sp` is the span of the name in the declaration), an export
    specifier without a `from` clause (its span), or `export default` of an identifier (its span). -/
inductive Exports : ModuleStatement → String → Span → Prop
  | variable {vk ds dsp t init tsp n sp} (hd : .declarator t init tsp ∈ ds) (hb : (n, sp) ∈ boundIds t) :
      Exports (.exported (.varDecl vk ds dsp)) n sp
  | specifier {ls lsp n nsp sp} (h : (⟨n, nsp⟩, sp) ∈ ls) : Exports (.exportList ls lsp) n sp
  | default {n sp} : Exports (.exportDefault (.ident n sp)) n sp

theorem mem_exports {st : ModuleStatement} {n : String} {sp : Span} :
    ⟨n, sp⟩ ∈ st.exports ↔ Exports st n sp := by
  constructor
  · intro h
    unfold ModuleStatement.exports at h
    split at h
    · obtain ⟨d, hd, h⟩ := List.mem_flatMap.mp h
      split at h
      · obtain ⟨x, hx, h⟩ := List.mem_map.mp h
        cases h
        exact .variable hd hx
      · cases h
    · obtain ⟨⟨i, isp⟩, hx, h⟩ := List.mem_map.mp h
      cases h
      exact .specifier hx
    · cases List.mem_singleton.mp h; exact .default
    · cases h
  · intro h
    cases h with
    | «variable» hd hb => exact List.mem_flatMap.mpr ⟨_, hd, List.mem_map.mpr ⟨_, hb, rfl⟩⟩
    | specifier h => exact List.mem_map.mpr ⟨_, h, rfl⟩
    | default => exact List.mem_singleton.mpr rfl

/-- The top-level binding of a name of the module (sec-resolvebinding, in the outermost scope). -/
def TopBinding (s : ModuleSyntax) (n : String) (d : Decl) : Prop :=
  resolveIn (decls (analyze s.roots)) [outerScope] n = some d

/-- The initializer is a call of `$derived` or `$derived.by` (sec-derived). -/
def DerivedCall (i : List Es) : Prop :=
  ∃ args o sp, (∃ s, i = [.call (.ident "$derived" s) args o sp]) ∨
    ∃ s s', i = [.call (.member (.ident "$derived" s) [] (.name "by") s') args o sp]

/-- The initializer is a call of `$state` or `$state.raw` (sec-state). -/
def StateCall (i : List Es) : Prop :=
  ∃ args o sp, (∃ s, i = [.call (.ident "$state" s) args o sp]) ∨
    ∃ s s', i = [.call (.member (.ident "$state" s) [] (.name "raw") s') args o sp]

theorem calleeRune_cases (f : Es) (r : Rune) (h : calleeRune f = some r) :
    (∃ s, f = .ident "$state" s ∧ r = .state) ∨ (∃ s, f = .ident "$derived" s ∧ r = .derived) ∨
    (∃ s s', f = .member (.ident "$state" s) [] (.name "raw") s' ∧ r = .stateRaw) ∨
    (∃ s s', f = .member (.ident "$derived" s) [] (.name "by") s' ∧ r = .derivedBy) ∨
    (r ≠ .state ∧ r ≠ .derived ∧ r ≠ .stateRaw ∧ r ≠ .derivedBy) := by
  unfold calleeRune at h
  split at h <;> first | cases h | skip
  · exact .inl ⟨_, rfl, rfl⟩
  · exact .inr (.inl ⟨_, rfl, rfl⟩)
  · exact .inr (.inr (.inr (.inr (by decide))))
  · exact .inr (.inr (.inr (.inr (by decide))))
  · exact .inr (.inr (.inr (.inr (by decide))))
  · exact .inr (.inr (.inl ⟨_, _, rfl, rfl⟩))
  · exact .inr (.inr (.inr (.inl ⟨_, _, rfl, rfl⟩)))

theorem initRune_some {i : List Es} {r : Rune} {as : List Es} (h : initRune i = some (r, as)) :
    ∃ f o sp, i = [.call f as o sp] ∧ calleeRune f = some r := by
  unfold initRune at h
  split at h
  · unfold runeCall at h
    split at h
    · rename_i f args o sp
      cases hc : calleeRune f with
      | none => rw [hc] at h; cases h
      | some r' => rw [hc] at h; cases h; exact ⟨f, o, sp, rfl, hc⟩
    · cases h
  · cases h

theorem derivedCall_iff (i : List Es) : DerivedCall i ↔
    ∃ r as, initRune i = some (r, as) ∧ (r = .derived ∨ r = .derivedBy) := by
  constructor
  · rintro ⟨args, o, sp, ⟨s, rfl⟩ | ⟨s, s', rfl⟩⟩
    · exact ⟨_, _, rfl, .inl rfl⟩
    · exact ⟨_, _, rfl, .inr rfl⟩
  · rintro ⟨r, as, h, hr⟩
    obtain ⟨f, o, sp, rfl, hc⟩ := initRune_some h
    rcases calleeRune_cases f r hc with ⟨s, rfl, rfl⟩ | ⟨s, rfl, rfl⟩ | ⟨s, s', rfl, rfl⟩ |
      ⟨s, s', rfl, rfl⟩ | ⟨h1, h2, h3, h4⟩
    · rcases hr with hr | hr <;> cases hr
    · exact ⟨as, o, sp, .inl ⟨s, rfl⟩⟩
    · rcases hr with hr | hr <;> cases hr
    · exact ⟨as, o, sp, .inr ⟨s, s', rfl⟩⟩
    · rcases hr with hr | hr
      · exact absurd hr h2
      · exact absurd hr h4

theorem stateCall_iff (i : List Es) : StateCall i ↔
    ∃ r as, initRune i = some (r, as) ∧ (r = .state ∨ r = .stateRaw) := by
  constructor
  · rintro ⟨args, o, sp, ⟨s, rfl⟩ | ⟨s, s', rfl⟩⟩
    · exact ⟨_, _, rfl, .inl rfl⟩
    · exact ⟨_, _, rfl, .inr rfl⟩
  · rintro ⟨r, as, h, hr⟩
    obtain ⟨f, o, sp, rfl, hc⟩ := initRune_some h
    rcases calleeRune_cases f r hc with ⟨s, rfl, rfl⟩ | ⟨s, rfl, rfl⟩ | ⟨s, s', rfl, rfl⟩ |
      ⟨s, s', rfl, rfl⟩ | ⟨h1, h2, h3, h4⟩
    · exact ⟨as, o, sp, .inl ⟨s, rfl⟩⟩
    · rcases hr with hr | hr <;> cases hr
    · exact ⟨as, o, sp, .inr ⟨s, s', rfl⟩⟩
    · rcases hr with hr | hr <;> cases hr
    · rcases hr with hr | hr
      · exact absurd hr h1
      · exact absurd hr h3

/-- A declaration of the outermost scope is one of the scope `outerScope`. -/
theorem outer_scope {roots : List Es} {d : Decl} (hd : d ∈ decls (analyze roots)) :
    (d.scope.tag == .outer) = decide (d.scope = outerScope) := by
  have ht : ∀ t : ScopeTag, (t == .outer) = true ↔ t = .outer := by intro t; cases t <;> decide
  rw [Bool.eq_iff_iff, ht, decide_eq_true_eq]
  constructor
  · intro h
    obtain ⟨it, hit, hdd⟩ := List.mem_filterMap.mp hd
    split at hdd <;> cases hdd
    rename_i n sp f c i
    obtain ⟨l, hl, hne⟩ := analyze_chain_outer roots _ hit c rfl
    have hall : ∀ x ∈ c.chain, x.tag = .outer → x = outerScope := by
      intro x hx htx
      rw [hl] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact absurd htx (hne x hx)
      · exact List.mem_singleton.mp hx
    show declScopeOf f c = outerScope
    have h : (declScopeOf f c).tag = .outer := h
    unfold declScopeOf at h ⊢
    split at h
    · rw [ite_eq_left (by assumption)]
      unfold varScope at h ⊢
      cases hf : c.chain.find? ScopeId.isVarScope with
      | none => rfl
      | some x => rw [hf] at h; exact hall x (List.mem_of_find?_eq_some hf) h
    · rw [ite_eq_right (by assumption)]
      unfold headScope at h ⊢
      cases hc : c.chain with
      | nil => rfl
      | cons x l' => rw [hc] at h; exact hall x (by rw [hc]; exact List.mem_cons_self) h
  · intro h; rw [h]; rfl

theorem find_top (roots : List Es) (n : String) :
    (decls (analyze roots)).find? (fun d => d.name == n && d.scope.tag == .outer) =
      resolveIn (decls (analyze roots)) [outerScope] n := by
  have : resolveIn (decls (analyze roots)) [outerScope] n =
      (frameOf (decls (analyze roots)) outerScope).find? (fun d => d.name == n) := by
    simp only [resolveIn]; split <;> (rename_i h; exact h.symm)
  rw [this]
  unfold frameOf
  rw [List.find?_filter]
  have key : ∀ l : List Decl, (∀ d ∈ l, d ∈ decls (analyze roots)) →
      l.find? (fun d => d.name == n && d.scope.tag == .outer) =
      l.find? (fun d => decide (d.scope = outerScope) && d.name == n) := by
    intro l hl
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.find?_cons, List.find?_cons, outer_scope (hl a List.mem_cons_self), Bool.and_comm,
        ih (fun d hd => hl d (List.mem_cons_of_mem _ hd))]
  exact key _ fun _ h => h

/-- A reference of the module that assigns to the binding `d` (sec-assignments). -/
def Assigned (s : ModuleSyntax) (d : Decl) : Prop :=
  ∃ r ∈ refs (analyze s.roots), Pkg01SourceText03.written r.role = true ∧
    ∃ d', r.resolved (decls (analyze s.roots)) = some d' ∧ d'.sp = d.sp

/-- The rule of `moduleDiags` for one export. -/
def exportDiag (roots : List Es) (i : Ident) : Option EDiag :=
  match (decls (analyze roots)).find? (fun d => d.name == i.name && d.scope.tag == .outer) with
  | some d => match initRune d.init with
    | some (.state, _) | some (.stateRaw, _) =>
      if (refs (analyze roots)).any (fun r => (r.role == .assign || r.role == .update) &&
          (r.resolved (decls (analyze roots))).any (fun d' => d'.sp == d.sp)) then
        some ⟨.state_invalid_export, i.span⟩ else none
    | some (.derived, _) | some (.derivedBy, _) => some ⟨.derived_invalid_export, i.span⟩
    | _ => none
  | none => none

theorem assigned_iff (s : ModuleSyntax) (d : Decl) :
    ((refs (analyze s.roots)).any fun r => (r.role == .assign || r.role == .update) &&
      (r.resolved (decls (analyze s.roots))).any (fun d' => d'.sp == d.sp)) = true ↔ Assigned s d := by
  have hr : ∀ r : RefRole, (r == .assign || r == .update) = Pkg01SourceText03.written r := by
    intro r; cases r <;> rfl
  rw [List.any_eq_true]
  unfold Assigned
  refine exists_congr fun r => and_congr_right fun _ => ?_
  rw [Bool.and_eq_true, hr]
  refine and_congr_right fun _ => ?_
  cases r.resolved (decls (analyze s.roots)) with
  | none => simp
  | some d' => simp

theorem exportDiag_derived (s : ModuleSyntax) (i : Ident) (sp : Span) :
    exportDiag s.roots i = some ⟨.derived_invalid_export, sp⟩ ↔
      i.span = sp ∧ ∃ d, TopBinding s i.name d ∧ DerivedCall d.init := by
  unfold exportDiag TopBinding
  rw [find_top]
  cases resolveIn (decls (analyze s.roots)) [outerScope] i.name with
  | none => simp
  | some d =>
    simp only [Option.some.injEq, exists_eq_left', derivedCall_iff]
    cases initRune d.init with
    | none => simp
    | some x =>
      obtain ⟨r, as⟩ := x
      cases r <;> simp <;> split <;> simp

theorem exportDiag_state (s : ModuleSyntax) (i : Ident) (sp : Span) :
    exportDiag s.roots i = some ⟨.state_invalid_export, sp⟩ ↔
      i.span = sp ∧ ∃ d, TopBinding s i.name d ∧ StateCall d.init ∧ Assigned s d := by
  unfold exportDiag TopBinding
  rw [find_top]
  cases resolveIn (decls (analyze s.roots)) [outerScope] i.name with
  | none => simp
  | some d =>
    simp only [Option.some.injEq, exists_eq_left', stateCall_iff, ← assigned_iff]
    cases initRune d.init with
    | none => simp
    | some x =>
      obtain ⟨r, as⟩ := x
      cases r <;> simp <;> exact and_comm

/-- The codes of the exports. -/
def exportCode : ECode → Bool
  | .state_invalid_export | .derived_invalid_export => true
  | _ => false

theorem not_nameError {ds : List Decl} {n : String} {sp : Span} {d : EDiag}
    (h : Pkg03Scoping02.nameError ds n sp = some d) : exportCode d.code = false := by
  unfold Pkg03Scoping02.nameError at h
  repeat' split at h
  all_goals first | (cases h; rfl) | cases h

theorem export_not_importDiags {roots : List Es} {d : EDiag} (h : d ∈ importDiags roots) :
    exportCode d.code = false := by
  obtain ⟨e, _, h⟩ := List.mem_flatMap.mp h
  split at h
  · rcases List.mem_append.mp h with h | h <;>
    · split at h
      · cases List.mem_singleton.mp h; rfl
      · cases h
  · cases h

theorem export_not_dollar {b : Decl} {d : EDiag} (h : checkDeclaredName b = some d) :
    exportCode d.code = false := by
  rw [Pkg03Scoping02.checkDeclaredName_eq] at h
  repeat' split at h
  all_goals first | (cases h; rfl) | cases h

theorem export_not_perf {p : Es.Place} {A : List Item} {d : EDiag} (h : d ∈ perfDiags p A) :
    exportCode d.code = false := by
  unfold perfDiags at h
  obtain ⟨it, _, h⟩ := List.mem_filterMap.mp h
  split at h
  · split at h <;> cases h
    rfl
  · dsimp only at h
    generalize (if (p == Es.Place.moduleScript) = true then 0 else 1) = l at h
    split at h <;> cases h
    rfl
  · cases h

theorem export_not_class {A : List Item} {d : EDiag} (h : d ∈ classRules A) :
    exportCode d.code = false := by
  cases hw : exportCode d.code with
  | false => rfl
  | true =>
    exfalso
    simp only [classRules, List.mem_flatMap] at h
    obtain ⟨it, _, h⟩ := h
    have key : ∀ members sp, d ∉ classDiags members sp := by
      intro members sp hd
      simp only [classDiags, List.mem_append] at hd
      revert hd
      repeat' split
      all_goals
        intro hd
        simp only [List.not_mem_nil, List.mem_singleton, or_false, false_or] at hd
        try exact hd
      all_goals first
        | (rcases hd with (hd | hd) | hd <;> (subst hd; cases hw))
        | (rcases hd with hd | hd <;> (subst hd; cases hw))
        | (subst hd; cases hw)
    split at h
    · exact key _ _ h
    · cases h

/-- The two errors about exports come from the rule of the exports only. -/
theorem mem_moduleDiags_export (m : ModuleInput) {d : EDiag} (hd : exportCode d.code = true) :
    d ∈ moduleDiags m ↔ ∃ i ∈ m.exports, exportDiag m.roots i = some d := by
  unfold moduleDiags
  simp only [List.mem_append]
  constructor
  · rintro (((((((h | h) | h) | h) | h) | h) | h) | h)
    · obtain ⟨r, _, h⟩ := List.mem_filterMap.mp h
      repeat' split at h
      all_goals first | (cases h; cases hd) | cases h
    · obtain ⟨r, _, h⟩ := List.mem_filterMap.mp h
      repeat' split at h
      all_goals first | (cases h; cases hd) | cases h
    · exact List.mem_filterMap.mp h
    · rw [export_not_importDiags h] at hd; cases hd
    · obtain ⟨_, _, h⟩ := List.mem_filterMap.mp h
      rw [export_not_dollar h] at hd; cases hd
    · rw [export_not_class h] at hd; cases hd
    · rw [export_not_perf h] at hd; cases hd
    · obtain ⟨_, _, _, rfl⟩ := (referencedLocally_mem _ _ _).mp h
      cases hd
  · intro h
    exact .inl (.inl (.inl (.inl (.inl (.inr (List.mem_filterMap.mpr h))))))

theorem mem_input_exports {i : Ident} : i ∈ s.input.exports ↔ ∃ st ∈ s.statements, Exports st i.name i.span := by
  show i ∈ s.statements.flatMap _ ↔ _
  rw [List.mem_flatMap]
  exact exists_congr fun st => and_congr_right fun _ => mem_exports

/-- **`derived_invalid_export`** (source.module.derived-invalid-export), for every module and every
    accepted options object: it is reported at `sp` if and only if the module exports at `sp`, with
    one of the three forms of `Exports`, a name whose top-level binding is declared with a call of
    `$derived` or `$derived.by` as its initializer (with a destructuring pattern, every name of it).
    An export with a `from` clause is none of the forms (source.export.reexport-not-local). -/
theorem derived_export_iff (hw : WellFormed parse input s) (hv : validateModule co = .ok ws)
    (sp : Span) : Reported parse input co filtered ⟨.es .derived_invalid_export, sp⟩ ↔
      ∃ st ∈ s.statements, ∃ n, Exports st n sp ∧ ∃ d, TopBinding s n d ∧ DerivedCall d.init := by
  refine (reported_ofE hw hv ⟨.derived_invalid_export, sp⟩ rfl).trans ?_
  rw [mem_moduleDiags_export _ rfl]
  constructor
  · rintro ⟨i, hi, h⟩
    obtain ⟨st, hs, he⟩ := mem_input_exports.mp hi
    obtain ⟨rfl, h'⟩ := (exportDiag_derived s i sp).mp h
    exact ⟨st, hs, i.name, he, h'⟩
  · rintro ⟨st, hs, n, he, h⟩
    exact ⟨⟨n, sp⟩, mem_input_exports.mpr ⟨st, hs, he⟩, (exportDiag_derived s ⟨n, sp⟩ sp).mpr ⟨rfl, h⟩⟩

/-- The identifier `i`, a name and its span, denotes the binding `d` in the module. -/
def Denotes (s : ModuleSyntax) (i : String × Span) (d : Decl) : Prop :=
  ∃ r ∈ refs (analyze s.roots), r.name = i.1 ∧ r.sp = i.2 ∧
    r.resolved (decls (analyze s.roots)) = some d

/-- The module reassigns the binding `d` (sec-assignments): an assignment, an update, or the head
    of a `for`-`in` or `for`-`of` statement anywhere in the module, also inside a function, has as a
    target an identifier that denotes `d`. An assignment to a property of `d` is not one
    (`property_not_reassigned`). That the head of a `for` statement counts is a choice of the model:
    it is implementation-defined for this error (sec-annex-e-04-state). -/
def Reassigned (s : ModuleSyntax) (d : Decl) : Prop :=
  ∃ i, (∃ e ∈ s.roots, Writes false e i) ∧ Denotes s i d

/-- The declarations have different spans. The command evaluates it. -/
def DeclsApart (s : ModuleSyntax) : Prop := ((decls (analyze s.roots)).map (·.sp)).Nodup

theorem resolved_mem {ds : List Decl} {ch : List ScopeId} {n : String} {d : Decl}
    (h : resolveIn ds ch n = some d) : d ∈ ds :=
  (resolveIn_innermost _ _ _ _ h).elim fun _ h => h.elim fun _ h => h.2.1

theorem reassigned_iff (ha : RefsApart s) (hd : DeclsApart s) {d : Decl}
    (hm : d ∈ decls (analyze s.roots)) : Assigned s d ↔ Reassigned s d := by
  constructor
  · rintro ⟨r, hr, hw, d', hres, he⟩
    have hd' : d' ∈ decls (analyze s.roots) := resolved_mem hres
    cases Pkg01SourceText03.nodup_map_inj hd d' hd' d hm he
    exact ⟨(r.name, r.sp), (Pkg01SourceText03.analyze_written _ _).mp ⟨r, hr, hw, rfl, rfl⟩,
      r, hr, rfl, rfl, hres⟩
  · rintro ⟨i, hw, r, hr, h1, h2, hres⟩
    obtain ⟨x, hx, hxw, hx1, hx2⟩ := (Pkg01SourceText03.analyze_written _ _).mpr hw
    have e := Pkg01SourceText03.nodup_map_inj ha.1 x hx r hr (hx2.trans h2.symm)
    exact ⟨r, hr, e ▸ hxw, d, hres, rfl⟩

theorem topBinding_mem {n : String} {d : Decl} (h : TopBinding s n d) : d ∈ decls (analyze s.roots) :=
  resolved_mem h

/-- **`state_invalid_export`** (source.module.state-invalid-export, source.module.state-export-ok), for
    every module and every accepted options object: it is reported at `sp` if and only if the module
    exports at `sp`, with one of the three forms of `Exports`, a name whose top-level binding is
    declared with a call of `$state` or `$state.raw` as its initializer and is reassigned anywhere in
    the module. -/
theorem state_export_iff (hw : WellFormed parse input s) (hv : validateModule co = .ok ws)
    (ha : RefsApart s) (hd : DeclsApart s) (sp : Span) :
    Reported parse input co filtered ⟨.es .state_invalid_export, sp⟩ ↔
      ∃ st ∈ s.statements, ∃ n, Exports st n sp ∧
        ∃ d, TopBinding s n d ∧ StateCall d.init ∧ Reassigned s d := by
  refine (reported_ofE hw hv ⟨.state_invalid_export, sp⟩ rfl).trans ?_
  rw [mem_moduleDiags_export _ rfl]
  constructor
  · rintro ⟨i, hi, h⟩
    obtain ⟨st, hs, he⟩ := mem_input_exports.mp hi
    obtain ⟨rfl, d, h1, h2, h3⟩ := (exportDiag_state s i sp).mp h
    exact ⟨st, hs, i.name, he, d, h1, h2, (reassigned_iff ha hd (topBinding_mem h1)).mp h3⟩
  · rintro ⟨st, hs, n, he, d, h1, h2, h3⟩
    exact ⟨⟨n, sp⟩, mem_input_exports.mpr ⟨st, hs, he⟩, (exportDiag_state s ⟨n, sp⟩ sp).mpr
      ⟨rfl, d, h1, h2, (reassigned_iff ha hd (topBinding_mem h1)).mpr h3⟩⟩

/-! ## source.module.state-export-ok, source.module.default-export -/

/-- The diagnostics of a module (`checkModuleFull`). -/
def ModuleSyntax.check (s : ModuleSyntax) (co : OptValue) (filtered : List String) : List UDiag :=
  checkModuleFull s.input s.side co filtered

/-- An export of `n` is an error: its top-level binding is a derived or a reassigned state. -/
def BadExport (s : ModuleSyntax) (n : String) : Prop :=
  ∃ d, TopBinding s n d ∧ (DerivedCall d.init ∨ (StateCall d.init ∧ Assigned s d))

theorem exportDiag_none {i : Ident} (h : ¬ BadExport s i.name) : exportDiag s.roots i = none := by
  cases he : exportDiag s.roots i with
  | none => rfl
  | some x =>
    obtain ⟨c, sp⟩ := x
    have hc : exportCode c = true := by
      unfold exportDiag at he
      repeat' split at he
      all_goals first | (cases he; rfl) | cases he
    cases c <;> first | cases hc | skip
    · exact absurd ((exportDiag_state s i sp).mp he).2 fun ⟨d, h1, h2⟩ => h ⟨d, h1, .inr h2⟩
    · exact absurd ((exportDiag_derived s i sp).mp he).2 fun ⟨d, h1, h2⟩ => h ⟨d, h1, .inl h2⟩

/-- The exports have an effect on the diagnostics by their rule only. -/
theorem moduleDiags_exports {roots : List Es} {sp : Span} {a b : List Ident}
    (h : a.filterMap (exportDiag roots) = b.filterMap (exportDiag roots)) :
    moduleDiags ⟨roots, sp, a⟩ = moduleDiags ⟨roots, sp, b⟩ := by
  unfold moduleDiags
  dsimp only
  congr 5
  exact congrArg _ h

theorem check_exports {roots : List Es} {sp : Span} {a b : List Ident} {side : SideTable}
    (h : a.filterMap (exportDiag roots) = b.filterMap (exportDiag roots)) :
    checkModuleFull ⟨roots, sp, a⟩ side co filtered = checkModuleFull ⟨roots, sp, b⟩ side co filtered := by
  unfold checkModuleFull checkModuleU
  rw [moduleDiags_exports h]
  rfl

/-- The module with the statement `st` between `a` and `b`. -/
def ModuleSyntax.within (s : ModuleSyntax) (a : List ModuleStatement) (st : ModuleStatement)
    (b : List ModuleStatement) : ModuleSyntax := { s with statements := a ++ st :: b }

theorem within_roots (a b : List ModuleStatement) {st st' : ModuleStatement} (h : st.tree = st'.tree) :
    (s.within a st b).roots = (s.within a st' b).roots := by
  simp only [ModuleSyntax.within, ModuleSyntax.roots, List.map_append, List.map_cons, h]

/-- **An export is not an error in itself** (source.module.state-export-ok,
    source.module.default-export), for every module and every options object: if no name that the
    statement `st` exports is a derived or a reassigned state, the module has the same diagnostics
    with the same declaration, or expression, as a plain statement. -/
theorem export_neutral (a b : List ModuleStatement) (st : ModuleStatement)
    (h : ∀ n sp, Exports st n sp → ¬ BadExport (s.within a st b) n) :
    (s.within a st b).check co filtered = (s.within a (.plain st.tree) b).check co filtered := by
  have hr : (s.within a (.plain st.tree) b).roots = (s.within a st b).roots := within_roots a b rfl
  have he : st.exports.filterMap (exportDiag (s.within a st b).roots) = [] := by
    rw [List.filterMap_eq_nil_iff]
    exact fun i hi => exportDiag_none (h i.name i.span (mem_exports.mp hi))
  unfold ModuleSyntax.check ModuleSyntax.input
  rw [hr]
  refine check_exports ?_
  simp only [ModuleSyntax.within, List.flatMap_append, List.flatMap_cons, List.filterMap_append]
  have he' : List.filterMap (exportDiag (s.within a st b).roots) (ModuleStatement.plain st.tree).exports = [] := rfl
  exact congrArg (_ ++ ·) (congrArg (· ++ _) (he.trans he'.symm))

/-- **A state that is never reassigned may be exported** (source.module.state-export-ok), whatever the
    module assigns to its properties: with one of the three forms the module has the same
    diagnostics as without the export, for every options object. -/
theorem state_export_ok (a b : List ModuleStatement) (st : ModuleStatement)
    (ha : RefsApart (s.within a st b)) (hd : DeclsApart (s.within a st b))
    (h : ∀ n sp, Exports st n sp → ∃ d, TopBinding (s.within a st b) n d ∧ StateCall d.init ∧
      ¬ Reassigned (s.within a st b) d) :
    (s.within a st b).check co filtered = (s.within a (.plain st.tree) b).check co filtered := by
  refine export_neutral a b st fun n sp he hb => ?_
  obtain ⟨d, h1, h2, h3⟩ := h n sp he
  obtain ⟨d', h1', h4⟩ := hb
  cases h1.symm.trans h1'
  rcases h4 with h4 | ⟨_, h4⟩
  · obtain ⟨r, as, hi, hr⟩ := (stateCall_iff _).mp h2
    obtain ⟨r', as', hi', hr'⟩ := (derivedCall_iff _).mp h4
    cases hi.symm.trans hi'
    rcases hr with rfl | rfl <;> rcases hr' with hr' | hr' <;> cases hr'
  · exact h3 ((reassigned_iff ha hd (topBinding_mem h1)).mp h4)

/-- **An assignment to a property does not reassign the binding** (source.module.state-export-ok):
    `n.p = v`, `n.p += v` write only what `v` writes, and `n.p++` writes nothing. -/
theorem property_not_reassigned (op : String) (n : String) (v : Es) (k : Key) (sp isp sp' : Span)
    (i : String × Span) :
    (Writes false (.assign op (.member (.ident n isp) [] k sp) v sp') i ↔ Writes false v i) ∧
      ¬ Writes false (.update (.member (.ident n isp) [] k sp) sp') i := by
  obtain ⟨h1, h2⟩ := Pkg01SourceText03.writes_member op (.ident n isp) v [] k sp sp' i
  have hn := Pkg01SourceText03.writes_ident n isp i
  rw [h1, h2]
  simp [hn]

/-- **A Svelte module may have a default export** (source.module.default-export), for every
    expression or declaration and every options object: unless its value is an identifier, the module
    has the same diagnostics as with the plain statement. For an identifier see `export_neutral`,
    `derived_export_iff` and `state_export_iff`. -/
theorem default_export_neutral (a b : List ModuleStatement) (e : Es) (h : ∀ n sp, e ≠ .ident n sp) :
    (s.within a (.exportDefault e) b).check co filtered = (s.within a (.plain e) b).check co filtered :=
  export_neutral a b (.exportDefault e) fun n sp he => by
    cases he; exact absurd rfl (h n sp)

/-! ## source.module.top-level-await -/

mutual

theorem relabel_strip {k : Strip} (hk : Whole k) (b : Bool) : ∀ e : Es,
    relabel b (strip k e) = strip k (relabel b e)
  | .ident .. | .leaf .. | .lit .. | .importDecl .. => rfl
  | .node _ ks _ => by simp only [strip, relabel, relabelL_strip hk b ks]
  | .call f args _ _ => by simp only [strip, relabel, relabel_strip hk b f, relabelL_strip hk b args]
  | .new f args _ => by simp only [strip, relabel, relabel_strip hk b f, relabelL_strip hk b args]
  | .member o p _ _ => by simp only [strip, relabel, relabel_strip hk b o, relabelL_strip hk b p]
  | .assign _ t v _ => by simp only [strip, relabel, relabel_strip hk b t, relabel_strip hk b v]
  | .update t _ => by simp only [strip, relabel, relabel_strip hk b t]
  | .await a _ => by
    cases h : k.drops <;> simp [strip, relabel, relabelL, h, relabel_strip hk b a]
  | .func _ _ ps body _ _ => by
    simp only [strip, relabel, hk.enter, relabelL_strip hk true ps, relabelL_strip hk true body]
  | .cls _ _ sup ms _ => by
    simp only [strip, relabel, relabelL_strip hk true sup, relabelL_strip hk true ms]
  | .field _ _ ke v _ => by
    simp only [strip, relabel, relabelL_strip hk b ke, relabelL_strip hk b v]
  | .method _ _ _ ke f _ => by
    simp only [strip, relabel, relabelL_strip hk b ke, relabel_strip hk b f]
  | .staticBlock body _ => by simp only [strip, relabel, hk.enter, relabelL_strip hk true body]
  | .objectPat ps _ => by simp only [strip, relabel, relabelL_strip hk b ps]
  | .arrayPat ps _ => by simp only [strip, relabel, relabelL_strip hk b ps]
  | .property ke v _ => by simp only [strip, relabel, relabelL_strip hk b ke, relabel_strip hk b v]
  | .defaultVal t v _ => by simp only [strip, relabel, relabel_strip hk b t, relabel_strip hk b v]
  | .rest a _ => by simp only [strip, relabel, relabel_strip hk b a]
  | .varDecl _ ds _ => by simp only [strip, relabel, relabelL_strip hk b ds]
  | .declarator t i _ => by simp only [strip, relabel, relabel_strip hk b t, relabelL_strip hk b i]
  | .block body _ => by simp only [strip, relabel, relabelL_strip hk true body]
  | .forStmt head body _ => by
    simp only [strip, relabel, relabelL_strip hk true head, relabel_strip hk true body]
  | .forInOf _ l r body _ => by
    simp only [strip, relabel, relabel_strip hk true l, relabel_strip hk true r, relabel_strip hk true body]
  | .catchClause ps body _ => by
    simp only [strip, relabel, relabelL_strip hk true ps, relabelL_strip hk true body]
  | .switchStmt d cs _ => by simp only [strip, relabel, relabel_strip hk b d, relabelL_strip hk true cs]
  | .labeled d body _ => by simp only [strip, relabel, relabel_strip hk (b || d) body]
  | .exportNamed ls _ => by simp only [strip, relabel, relabelL_strip hk b ls]

theorem relabelL_strip {k : Strip} (hk : Whole k) (b : Bool) : ∀ l : List Es,
    relabelL b (stripL k l) = stripL k (relabelL b l)
  | [] => rfl
  | e :: es => by simp only [stripL, relabelL, relabel_strip hk b e, relabelL_strip hk b es]

end

mutual

theorem boundIds_strip (k : Strip) : ∀ e : Es, boundIds (strip k e) = boundIds e
  | .ident .. | .leaf .. | .lit .. | .importDecl .. | .node .. | .call .. | .new .. | .member ..
  | .assign .. | .update .. | .func .. | .cls .. | .field .. | .method .. | .staticBlock ..
  | .varDecl .. | .declarator .. | .block .. | .forStmt .. | .forInOf .. | .catchClause ..
  | .switchStmt .. | .labeled .. | .exportNamed .. => rfl
  | .await .. => by cases h : k.drops <;> simp [strip, h, boundIds]
  | .objectPat ps _ => by simp only [strip, boundIds, boundIdsL_strip k ps]
  | .arrayPat ps _ => by simp only [strip, boundIds, boundIdsL_strip k ps]
  | .property _ v _ => by simp only [strip, boundIds, boundIds_strip k v]
  | .defaultVal t _ _ => by simp only [strip, boundIds, boundIds_strip k t]
  | .rest a _ => by simp only [strip, boundIds, boundIds_strip k a]

theorem boundIdsL_strip (k : Strip) : ∀ l : List Es, boundIdsL (stripL k l) = boundIdsL l
  | [] => rfl
  | e :: es => by simp only [stripL, boundIdsL, boundIds_strip k e, boundIdsL_strip k es]

end

/-- The statement with its `await`s rewritten by `strip` (sec-source-static-semantics): for `.all`,
    every `await e` becomes the application of an ordinary operator to `e`; for `.forAwait`, every
    `for await` statement becomes a `for`-`of` statement. -/
def ModuleStatement.strip (k : Strip) : ModuleStatement → ModuleStatement
  | .plain e => .plain (Pkg01SourceText01.strip k e)
  | .exported e => .exported (Pkg01SourceText01.strip k e)
  | .exportDefault e => .exportDefault (Pkg01SourceText01.strip k e)
  | .exportList ls sp => .exportList ls sp
  | .reexport t sp => .reexport t sp

/-- The module with its `await`s rewritten by `strip`. -/
def ModuleSyntax.strip (k : Strip) (s : ModuleSyntax) : ModuleSyntax :=
  { s with statements := s.statements.map (·.strip k) }

theorem strip_exports (k : Strip) (st : ModuleStatement) : (st.strip k).exports = st.exports := by
  cases st with
  | plain | exportList | reexport => rfl
  | exportDefault e =>
    cases e
    case await => cases h : k.drops <;> simp [ModuleStatement.strip, Pkg01SourceText01.strip, h, ModuleStatement.exports]
    all_goals rfl
  | exported e =>
    cases e
    case await => cases h : k.drops <;> simp [ModuleStatement.strip, Pkg01SourceText01.strip, h, ModuleStatement.exports]
    case varDecl vk ds sp =>
      show (stripL k ds).flatMap _ = ds.flatMap _
      rw [stripL_eq, List.flatMap_map]
      congr 1
      funext d
      cases d
      case await => cases h : k.drops <;> simp [Pkg01SourceText01.strip, h]
      case declarator t i sp => simp only [Pkg01SourceText01.strip, boundIds_strip]
      all_goals rfl
    all_goals rfl

theorem strip_tree (k : Strip) (st : ModuleStatement) :
    (st.strip k).tree = Pkg01SourceText01.strip k st.tree := by
  cases st with
  | plain | exported | exportDefault | reexport => rfl
  | exportList ls sp =>
    show Es.exportNamed _ sp = Es.exportNamed (stripL k _) sp
    rw [stripL_eq, List.map_map]; rfl

theorem strip_roots {k : Strip} (hk : Whole k) (s : ModuleSyntax) : (s.strip k).roots = stripL k s.roots := by
  unfold ModuleSyntax.roots ModuleSyntax.strip
  rw [stripL_eq, List.map_map, List.map_map]
  refine List.map_congr_left fun st _ => ?_
  simp only [Function.comp_apply, strip_tree, relabel_strip hk]

/-- **The `await`s of a Svelte module are accepted** (source.module.top-level-await), for every
    module and every options object, with `experimental.async` or without: if no call of `$derived`
    has a suspending `await` in its argument, the module has the same diagnostics as the module
    in which every `await e` (`k = .all`) is the application of an ordinary operator, or every
    `for await` (`k = .forAwait`) is a `for`-`of` statement. So no `await` at the top level, in
    a block, in an initializer or in an exported value is an error. With `experimental.async`, the
    condition is not needed. -/
theorem await_accepted {k : Strip} (hk : Whole k) (s : ModuleSyntax)
    (h : ((co.get "experimental").get "async" == .bool true) = true ∨
      ∀ e ∈ s.roots, ∀ isp args o sp, Sub (.call (.ident "$derived" isp) args o sp) e →
        ∀ a ∈ args, ∀ w, ¬ AwaitIn a w) :
    (s.strip k).check co filtered = s.check co filtered := by
  unfold ModuleSyntax.check ModuleSyntax.input
  rw [strip_roots hk]
  have he : (s.strip k).statements.flatMap (·.exports) = s.statements.flatMap (·.exports) := by
    show (s.statements.map _).flatMap _ = _
    rw [List.flatMap_map]
    exact congrArg (fun g => s.statements.flatMap g) (funext fun st => strip_exports k st)
  rw [he]
  refine checkModuleFull_strip hk _ _ _ _ _ _ (h.imp id fun h => ?_)
  rw [List.eq_nil_iff_forall_not_mem]
  intro sp hsp
  obtain ⟨r, hr, isp, args, o, hsub, _, a, ha, w, hw⟩ := (derivedAwait_iff _ _).mp hsp
  exact h r hr isp args o sp hsub a ha w hw

/-- **The only error about an `await` of a module** is the one of a derived
    (source.module.top-level-await, async.enable.option): `experimental_async` is reported at `sp` if
    and only if `experimental.async` is not set and `sp` is a call of `$derived` with a suspending
    `await` in its argument. -/
theorem await_error_iff (hw : WellFormed parse input s) (hv : validateModule co = .ok ws) (sp : Span) :
    Reported parse input co filtered ⟨.new .experimental_async, sp⟩ ↔
      ((co.get "experimental").get "async" == .bool true) = false ∧
      ∃ e ∈ s.roots, ∃ isp args o, Sub (.call (.ident "$derived" isp) args o sp) e ∧
        derivedFree (analyze s.roots) isp = true ∧ ∃ a ∈ args, ∃ w, AwaitIn a w := by
  refine Iff.trans ?_ (checkModuleU_derivedAwait s.input _ s.side sp)
  rw [reported_iff hw hv]
  unfold checkModuleFull
  rw [hv]
  dsimp only
  rw [List.mem_filter]
  constructor
  · rintro ⟨h, _⟩
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨c, _, h⟩ := List.mem_map.mp h
        cases c <;> cases h
      · exact h
    · obtain ⟨_, _, h⟩ := List.mem_map.mp h
      cases h
  · exact fun h => ⟨List.mem_append_left _ (List.mem_append_right _ h), rfl⟩

/-! ## source.module.labeled-dollar -/

mutual

theorem relabel_idem (b : Bool) : ∀ e : Es, relabel true (relabel b e) = relabel true e
  | .ident .. | .leaf .. | .lit .. | .importDecl .. => rfl
  | .node _ ks _ => by simp only [relabel, relabelL_idem b ks]
  | .call f args _ _ => by simp only [relabel, relabel_idem b f, relabelL_idem b args]
  | .new f args _ => by simp only [relabel, relabel_idem b f, relabelL_idem b args]
  | .member o p _ _ => by simp only [relabel, relabel_idem b o, relabelL_idem b p]
  | .assign _ t v _ => by simp only [relabel, relabel_idem b t, relabel_idem b v]
  | .update t _ => by simp only [relabel, relabel_idem b t]
  | .await a _ => by simp only [relabel, relabel_idem b a]
  | .func _ _ ps body _ _ => by simp only [relabel, relabelL_idem true ps, relabelL_idem true body]
  | .cls _ _ sup ms _ => by simp only [relabel, relabelL_idem true sup, relabelL_idem true ms]
  | .field _ _ ke v _ => by simp only [relabel, relabelL_idem b ke, relabelL_idem b v]
  | .method _ _ _ ke f _ => by simp only [relabel, relabelL_idem b ke, relabel_idem b f]
  | .staticBlock body _ => by simp only [relabel, relabelL_idem true body]
  | .objectPat ps _ => by simp only [relabel, relabelL_idem b ps]
  | .arrayPat ps _ => by simp only [relabel, relabelL_idem b ps]
  | .property ke v _ => by simp only [relabel, relabelL_idem b ke, relabel_idem b v]
  | .defaultVal t v _ => by simp only [relabel, relabel_idem b t, relabel_idem b v]
  | .rest a _ => by simp only [relabel, relabel_idem b a]
  | .varDecl _ ds _ => by simp only [relabel, relabelL_idem b ds]
  | .declarator t i _ => by simp only [relabel, relabel_idem b t, relabelL_idem b i]
  | .block body _ => by simp only [relabel, relabelL_idem true body]
  | .forStmt head body _ => by simp only [relabel, relabelL_idem true head, relabel_idem true body]
  | .forInOf _ l r body _ => by
    simp only [relabel, relabel_idem true l, relabel_idem true r, relabel_idem true body]
  | .catchClause ps body _ => by simp only [relabel, relabelL_idem true ps, relabelL_idem true body]
  | .switchStmt d cs _ => by simp only [relabel, relabel_idem b d, relabelL_idem true cs]
  | .labeled d body _ => by simp [relabel, relabel_idem (b || d) body]
  | .exportNamed ls _ => by simp only [relabel, relabelL_idem b ls]

theorem relabelL_idem (b : Bool) : ∀ l : List Es, relabelL true (relabelL b l) = relabelL true l
  | [] => rfl
  | e :: es => by simp only [relabelL, relabel_idem b e, relabelL_idem b es]

end

mutual

theorem boundIds_relabel (b : Bool) : ∀ e : Es, boundIds (relabel b e) = boundIds e
  | .ident .. | .leaf .. | .lit .. | .importDecl .. | .node .. | .call .. | .new .. | .member ..
  | .assign .. | .update .. | .func .. | .cls .. | .field .. | .method .. | .staticBlock ..
  | .varDecl .. | .declarator .. | .block .. | .forStmt .. | .forInOf .. | .catchClause ..
  | .switchStmt .. | .labeled .. | .exportNamed .. | .await .. => rfl
  | .objectPat ps _ => by simp only [relabel, boundIds, boundIdsL_relabel b ps]
  | .arrayPat ps _ => by simp only [relabel, boundIds, boundIdsL_relabel b ps]
  | .property _ v _ => by simp only [relabel, boundIds, boundIds_relabel b v]
  | .defaultVal t _ _ => by simp only [relabel, boundIds, boundIds_relabel b t]
  | .rest a _ => by simp only [relabel, boundIds, boundIds_relabel b a]

theorem boundIdsL_relabel (b : Bool) : ∀ l : List Es, boundIdsL (relabelL b l) = boundIdsL l
  | [] => rfl
  | e :: es => by simp only [relabelL, boundIdsL, boundIds_relabel b e, boundIdsL_relabel b es]

end

/-- The statement with another label in the place of every label `$` in it
    (source.module.labeled-dollar). -/
def ModuleStatement.unlabel : ModuleStatement → ModuleStatement
  | .plain e => .plain (relabel true e)
  | .exported e => .exported (relabel true e)
  | .exportDefault e => .exportDefault (relabel true e)
  | st => st

theorem unlabel_exports (st : ModuleStatement) : st.unlabel.exports = st.exports := by
  cases st with
  | plain | exportList | reexport => rfl
  | exportDefault e => cases e <;> rfl
  | exported e =>
    cases e
    case varDecl vk ds sp =>
      have : ∀ l : List Es, relabelL true l = l.map (relabel true) := by
        intro l; induction l with
        | nil => rfl
        | cons e l ih => simp only [relabelL, List.map_cons, ih]
      show (relabelL true ds).flatMap _ = ds.flatMap _
      rw [this, List.flatMap_map]
      congr 1
      funext d
      cases d
      case declarator t i sp => simp only [relabel, boundIds_relabel]
      all_goals rfl
    all_goals rfl

/-- **The label `$` has no meaning in a Svelte module** (source.module.labeled-dollar), for every
    module and every options object: with another label for each of its labels `$`, wherever they
    are, the module has the same diagnostics; and the scope analysis records of a statement `$: body`
    of the top level what it records of `body`: no scope, no declaration and no reference of its own,
    so an assignment in it declares nothing. -/
theorem label_ordinary (a b : List ModuleStatement) (body : Es) (sp : Span) :
    ({ s with statements := s.statements.map (·.unlabel) } : ModuleSyntax).check co filtered =
      s.check co filtered ∧
    analyze (s.within a (.plain (.labeled true body sp)) b).roots =
      analyze (s.within a (.plain body) b).roots := by
  constructor
  · unfold ModuleSyntax.check ModuleSyntax.input
    have hr : ({ s with statements := s.statements.map (·.unlabel) } : ModuleSyntax).roots = s.roots := by
      unfold ModuleSyntax.roots
      rw [List.map_map]
      refine List.map_congr_left fun st _ => ?_
      cases st <;> first | rfl | exact relabel_idem true _
    have he : (s.statements.map (·.unlabel)).flatMap (·.exports) = s.statements.flatMap (·.exports) := by
      rw [List.flatMap_map]
      exact congrArg (fun g => s.statements.flatMap g) (funext unlabel_exports)
    rw [hr, he]
  · unfold analyze
    simp only [ModuleSyntax.roots, ModuleSyntax.within, List.map_append, List.map_cons,
      Pkg01SourceText03.walkList_append, walkList]
    rfl

end SvelteStatic.Pkg01SourceText04
