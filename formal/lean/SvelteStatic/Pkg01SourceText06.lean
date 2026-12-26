/-
  Annex D.3 (SvelteStatic), package 01-source-text-06: the diagnostics of the start tags of `script` and
  `style` elements in the check of a component (sec-component-structure-early-errors,
  sec-component-structure-warnings).

  The theorems are about `checkIgnores` (Pkg02Markup05Check.lean): every rule of the unified check, then
  the `svelte-ignore` comments and the `warningFilter` option. `only_ext` and `only_base` give the list
  of the diagnostics of `checkIgnores` with one code of this package: it is computed by
  `XCtx.checkStructure` or `Ctx.checkScriptWarnings` alone. `Pkg01SourceText06Reqs.lean` states the
  requirements from it.
-/
import SvelteStatic.Pkg01SourceText06Clean
import SvelteStatic.Pkg02Markup05Reqs
import SvelteStatic.Pkg14ElementDirectives01

namespace SvelteStatic.Pkg01SourceText06

open SvelteCore SvelteStatic.Unified SvelteStatic.Pkg02Markup05

theorem append_of_nil {α : Type} {a b : List α} (h : b = []) : a ++ b = a := by rw [h, List.append_nil]

theorem sheets (l : List Style) : X.XClean (l.flatMap (fun s => Css.sheetDiags s.sheet)) :=
  X.flatMap (fun _ => X.nodesDiags_clean _ _ _)

/-! ## The diagnostics with one code -/

/-- The diagnostics of `l` with the code `k`, in order. -/
def only (k : UCode) (l : List UDiag) : List UDiag := l.filter (fun d => decide (d.code = k))

theorem mem_only {k : UCode} {l : List UDiag} {d : UDiag} : d ∈ only k l ↔ d ∈ l ∧ d.code = k := by
  simp [only]

theorem only_append (k : UCode) (l l' : List UDiag) : only k (l ++ l') = only k l ++ only k l' :=
  List.filter_append ..

theorem only_nil {k : UCode} {l : List UDiag} (h : ∀ d ∈ l, d.code ≠ k) : only k l = [] :=
  List.filter_eq_nil_iff.mpr (fun d hd => by simpa using h d hd)

theorem only_filter (k : UCode) (p : UDiag → Bool) (l : List UDiag) :
    only k (l.filter p) = (only k l).filter p := by
  unfold only; rw [List.filter_filter, List.filter_filter]
  exact congrArg (List.filter · l) (funext fun d => Bool.and_comm _ _)

theorem only_keep {k : UCode} {p : UDiag → Bool} (l : List UDiag) (h : ∀ d, d.code = k → p d = true) :
    only k (l.filter p) = only k l := by
  rw [only_filter]
  exact List.filter_eq_self.mpr (fun d hd => h d (mem_only.mp hd).2)

/-- The input of the rules in `rulesRaw`, with the component without its comments. -/
def rulesCtx (u : UInput) (c : Component) : Ctx := (mutedInput u).ctx (mute c)

variable (u : UInput) (js : JsFacts) (c : Component)

/-- The diagnostics of `l` with a code that `p` selects, in order. -/
def pick (p : UCode → Bool) (l : List UDiag) : List UDiag := l.filter (fun d => p d.code)

theorem pick_filter (q : UCode → Bool) (p : UDiag → Bool) (l : List UDiag) :
    pick q (l.filter p) = (pick q l).filter p := by
  unfold pick; rw [List.filter_filter, List.filter_filter]
  exact congrArg (List.filter · l) (funext fun d => Bool.and_comm _ _)

theorem pick_keep {q : UCode → Bool} {p : UDiag → Bool} (l : List UDiag) (h : ∀ d, q d.code = true → p d = true) :
    pick q (l.filter p) = pick q l := by
  rw [pick_filter]
  exact List.filter_eq_self.mpr (fun d hd => h d (List.mem_filter.mp hd).2)

theorem pick_nil {q : UCode → Bool} {l : List UDiag} (h : ∀ d ∈ l, q d.code ≠ true) : pick q l = [] :=
  List.filter_eq_nil_iff.mpr h

/-- For codes that this check takes from the rules, `checkIgnores` gives the diagnostics of `checkAll`
    for the component without its comments, except for the suppressed ones. -/
theorem pick_checkIgnores {q : UCode → Bool} (h1 : ∀ k, q k = true → ownCode k = false)
    (h2 : ∀ k, q k = true → uLateCode k = false)
    (h3 : ∀ k, q k = true → (∃ e, k = .base e) ∨ ∃ e, k = .ext e) :
    pick q (checkIgnores u js c) =
      (((checkAll (uSyn u.groups u.syntax) (uSt u.groups u.syntax (mutedInput u).static)
        (mutedInput u).codes u.compileOptions u.filtered (mute c)).filter
          (fun d => q (UDiag.ofX d).code)).map UDiag.ofX).filter (keptB u js c) := by
  have hK : ∀ k, (k = .ext .bidirectional_control_characters ∨ k = .ext .unknown_code ∨ k = .ext .legacy_code) →
      q k ≠ true := by
    intro k h he; rw [← ownCode_iff, h1 k he] at h; cases h
  unfold checkIgnores rawCheck
  have happ : ∀ l l' : List UDiag, pick q (l ++ l') = pick q l ++ pick q l' := fun l l' => List.filter_append ..
  rw [pick_filter, happ, pick_filter, happ]
  rw [pick_nil (l := bidiDiags (stOf u) js c) (fun d hd => hK _ (.inl (bidiDiags_code js c hd))),
    pick_nil (l := wordWarnings u js c) (fun d hd => hK _ (.inr (wordWarnings_code u js c hd)))]
  unfold rulesRaw
  rw [pick_keep _ (fun d hd => by rw [h1 _ hd]; rfl)]
  unfold unifiedLate
  rw [happ, pick_keep _ (fun d hd => by rw [h2 _ hd]; rfl)]
  have hl : ∀ l : List Diagnostic, (∀ d ∈ l, uLateCode (.base d.code) = true) → ∀ p : Diagnostic → Bool,
      pick q ((l.filter p).map (fun d => (⟨.base d.code, d.span⟩ : UDiag))) = [] := by
    intro l h p
    refine pick_nil (fun d hd he => ?_)
    obtain ⟨e, he', rfl⟩ := List.mem_map.mp hd
    have := h e (List.mem_filter.mp he').1
    rw [h2 _ he] at this; cases this
  rw [hl _ (fun d hd => by
    rcases List.mem_append.mp hd with h | h
    · simp [uLateCode, late_of_mem h]
    · rcases List.mem_append.mp h with h | h
      · simp [uLateCode, (List.mem_filter.mp h).2]
      · unfold localConstDiags at h
        obtain ⟨s, _, rfl⟩ := List.mem_map.mp h
        rfl)]
  unfold checkUnifiedFull checkUnified
  simp only [happ]
  have hx : ∀ l : List XDiagnostic, pick q (l.map UDiag.ofX) =
      (l.filter (fun d => q (UDiag.ofX d).code)).map UDiag.ofX := by
    intro l
    unfold pick
    rw [List.filter_map]
    rfl
  have hes : ∀ e, q (.es e) ≠ true := fun e h => by rcases h3 _ h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  have hnew : ∀ e, q (.new e) ≠ true := fun e h => by rcases h3 _ h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  have hay : ∀ e, q (.a11y e) ≠ true := fun e h => by rcases h3 _ h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  rw [hx, pick_nil (l := List.filter _ _) (fun d hd => ?_), pick_nil (l := List.map _ (Rows.constRefSpans ..)) (fun d hd => ?_),
    pick_nil (l := List.map _ (A11y.a11yReported ..)) (fun d hd => ?_),
    pick_nil (l := List.map _ (tagInvalidSpans ..)) (fun d hd => ?_)]
  · simp only [List.append_nil, List.filter_nil]
    rfl
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hd; exact hnew _
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hd; exact hay _
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hd; exact hnew _
  · rcases List.mem_append.mp (List.mem_filter.mp hd).1 with h | h <;> obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
    · exact hes _
    · exact hnew _

theorem ofX_code (d : XDiagnostic) (k : AnyCode) :
    ((UDiag.ofX d).code = (UDiag.ofX ⟨k, noSpan⟩).code) ↔ d.code = k := by
  obtain ⟨dc, ds⟩ := d
  cases dc <;> cases k <;> simp [UDiag.ofX]

/-- `pick_checkIgnores` for one code. -/
theorem only_checkIgnores {k : AnyCode} (h1 : ownCode (UDiag.ofX ⟨k, noSpan⟩).code = false)
    (h2 : uLateCode (UDiag.ofX ⟨k, noSpan⟩).code = false) :
    only (UDiag.ofX ⟨k, noSpan⟩).code (checkIgnores u js c) =
      (((checkAll (uSyn u.groups u.syntax) (uSt u.groups u.syntax (mutedInput u).static)
        (mutedInput u).codes u.compileOptions u.filtered (mute c)).filter
          (fun d => decide (d.code = k))).map UDiag.ofX).filter (keptB u js c) := by
  refine (pick_checkIgnores u js c (q := fun x => decide (x = (UDiag.ofX ⟨k, noSpan⟩).code))
    (fun x hx => by rw [of_decide_eq_true hx]; exact h1) (fun x hx => by rw [of_decide_eq_true hx]; exact h2)
    (fun x hx => by rw [of_decide_eq_true hx]; cases k <;> simp [UDiag.ofX])).trans ?_
  refine congrArg (fun l => List.filter _ (List.map _ l)) (congrArg (List.filter · _) (funext fun d => ?_))
  exact decide_eq_decide.mpr (ofX_code d k)

/-- The codes of the early errors of sec-component-structure-early-errors. -/
def structureCodes : List XCode := [.script_duplicate, .script_invalid_attribute_value,
  .script_invalid_context, .script_reserved_attribute, .style_duplicate]

/-- The errors of `XCtx.checkStructure`, as a function of the scripts and the styles only. -/
def structureErrors (c : Component) : List XDiagnostic :=
  ((c.scripts.filter (!scriptIsModule ·)).drop 1 ++ (c.scripts.filter scriptIsModule).drop 1).map
    (fun s => xdiag .script_duplicate s.span) ++
  c.scripts.flatMap (fun s => s.attributes.flatMap (fun a =>
    (if a.name == "module" && a.value.isSome then [xdiag .script_invalid_attribute_value a.span] else []) ++
    (if a.name == "context" && a.value != some "module" then [xdiag .script_invalid_context a.span] else []) ++
    (if ["server", "client", "worker", "test", "default"].contains a.name then
      [xdiag .script_reserved_attribute a.span] else []))) ++
  (c.styles.drop 1).map (fun s => xdiag .style_duplicate s.span)

theorem checkStructure_eq (y : XCtx) : y.checkStructure = structureErrors y.x.c := rfl

/-- The codes of `structureCodes`. -/
def isS : AnyCode → Bool
  | .ext k => decide (k ∈ structureCodes)
  | _ => false

/-- The codes of `structureCodes`, as codes of the unified check. -/
def isStructure : UCode → Bool
  | .ext k => decide (k ∈ structureCodes)
  | _ => false

theorem structureErrors_code : ∀ d ∈ structureErrors c, isS d.code = true := by
  intro d hd
  unfold structureErrors at hd
  simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hd
  rcases hd with (⟨_, _, rfl⟩ | ⟨_, _, _, _, (h | h) | h⟩) | ⟨_, _, rfl⟩
  · exact rfl
  all_goals first
    | exact rfl
    | (split at h
       · rw [List.mem_singleton.mp h]; exact rfl
       · cases h)

/-- **The early errors of the structure of the component in the whole check**: the diagnostics of
    `checkIgnores` with one of the five codes are `structureErrors`, in order. No other rule
    reports them, and no comment, option or mode changes them. -/
theorem structure_checkIgnores : pick isStructure (checkIgnores u js c) = (structureErrors c).map UDiag.ofX := by
  have facts : ∀ x : AnyCode, isS x = true → ∃ k, x = .ext k ∧ ownCode (.ext k) = false ∧
      (AnyCode.ext k).severity = .error ∧ XCtx.rendererExempt (.ext k) = false ∧ X.ok (.ext k) = false := by
    intro x hx
    cases x with
    | base => cases hx
    | ext k =>
      refine ⟨k, rfl, ?_⟩
      have hk : k ∈ structureCodes := of_decide_eq_true hx
      simp only [structureCodes, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have factsU : ∀ x : UCode, isStructure x = true → ∃ k, x = .ext k ∧ isS (.ext k) = true := by
    intro x hx; cases x <;> first | exact ⟨_, rfl, hx⟩ | cases hx
  rw [pick_checkIgnores u js c
    (fun x hx => by obtain ⟨k, rfl, h⟩ := factsU x hx; obtain ⟨_, he, f, _⟩ := facts _ h; cases he; exact f)
    (fun x hx => by obtain ⟨k, rfl, h⟩ := factsU x hx; rfl)
    (fun x hx => by obtain ⟨k, rfl, h⟩ := factsU x hx; exact .inr ⟨_, rfl⟩),
    show (fun d => isStructure (UDiag.ofX d).code) = fun d : XDiagnostic => isS d.code from
      funext fun d => by obtain ⟨dc, _⟩ := d; cases dc <;> rfl]
  have hkeep : ∀ l : List XDiagnostic, ((l.filter (fun d => isS d.code)).map UDiag.ofX).filter
      (keptB u js c) = (l.filter (fun d => isS d.code)).map UDiag.ofX := by
    intro l
    refine List.filter_eq_self.mpr (fun d hd => ?_)
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
    obtain ⟨k, hk, f1, f2, f3, f4⟩ := facts _ (List.mem_filter.mp he).2
    unfold keptB
    rw [UDiag.severity_ofX, show e.severity = e.code.severity from rfl, hk, f2]; rfl
  rw [hkeep]
  refine congrArg (List.map _) ?_
  have keep : ∀ (p : XDiagnostic → Bool) (l : List XDiagnostic), (∀ d, isS d.code = true → p d = true) →
      (l.filter p).filter (fun d => isS d.code) = l.filter (fun d => isS d.code) := by
    intro p l h
    rw [List.filter_filter]
    refine congrArg (List.filter · l) (funext fun d => ?_)
    cases hd : isS d.code <;> simp [h, hd]
  have none : ∀ {l : List XDiagnostic}, X.XClean l → l.filter (fun d => isS d.code) = [] := by
    intro l h
    refine List.filter_eq_nil_iff.mpr (fun d hd => ?_)
    have := h d hd
    rintro he
    obtain ⟨k, hk, f1, f2, f3, f4⟩ := facts _ he
    rw [hk, f4] at this; cases this
  have hb : ∀ l : List Diagnostic, (l.map XDiagnostic.ofBase).filter (fun d => isS d.code) = [] := by
    intro l
    refine List.filter_eq_nil_iff.mpr (fun d hd => ?_)
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hd
    exact Bool.false_ne_true
  have hsev : ∀ d : XDiagnostic, isS d.code = true → (d.severity == .warning) = false := by
    intro d hd
    obtain ⟨k, hk, f1, f2, f3, f4⟩ := facts _ hd
    rw [show d.severity = d.code.severity from rfl, hk, f2]; rfl
  unfold checkAll
  dsimp only
  rw [keep _ _ (fun d hd => by rw [hsev d hd]; rfl)]
  have hr : ∀ (b : Bool) (l : List XDiagnostic),
      (if b = true then l.filter (fun d => !XCtx.rendererExempt d.code) else l).filter
        (fun d => isS d.code) = l.filter (fun d => isS d.code) := by
    intro b l
    cases b
    · rfl
    · exact keep _ _ (fun d hd => by
        obtain ⟨k, hk, f1, f2, f3, f4⟩ := facts _ hd
        rw [hk, f3]; rfl)
  rw [hr, List.filter_append, hb, List.nil_append, keep _ _ (fun d hd => by rw [hsev d hd]; rfl)]
  unfold XCtx.rules
  simp only [List.filter_append]
  rw [none (X.checkCompileOptions_clean _), none (X.checkOptionsAttributes_clean _),
    none (X.checkCustomElementProps_clean _), none (X.checkPlacement_clean _), none (X.checkAutoClosed_clean _),
    none (X.checkElements_clean _), none (X.checkBindings_clean _), none (X.checkTags_clean _),
    none (X.checkCustomRenderer_clean _), none (X.checkRuneUsage_clean _), none (X.checkTypeScript_clean _),
    none (X.checkBidi_clean _), none (X.checkIgnoreWords_clean _),
    none (sheets _)]
  simp only [List.nil_append, List.append_nil]
  exact List.filter_eq_self.mpr (structureErrors_code (mute c))

/-- The errors with one of the five codes. -/
theorem only_ext {k : XCode} (hk : k ∈ structureCodes) : only (.ext k) (checkIgnores u js c) =
    ((structureErrors c).filter (fun d => decide (d.code = .ext k))).map UDiag.ofX := by
  have h : only (.ext k) (checkIgnores u js c) = only (.ext k) (pick isStructure (checkIgnores u js c)) := by
    unfold only pick
    rw [List.filter_filter]
    refine congrArg (List.filter · _) (funext fun d => ?_)
    by_cases hd : d.code = .ext k <;> simp [hd, isStructure, hk]
  rw [h, structure_checkIgnores]
  unfold only
  rw [List.filter_map]
  refine congrArg (List.map _) (congrArg (List.filter · _) (funext fun d => ?_))
  exact decide_eq_decide.mpr (ofX_code d (.ext k))

/-! ## The warnings -/

/-- The warnings of `Ctx.checkScriptWarnings` about the start tags of the scripts, as a function of the
    scripts and the mode only. -/
def tagWarnings (runes : Bool) (c : Component) : List Diagnostic :=
  c.scripts.flatMap (fun s => s.attributes.filterMap (fun a =>
    if ["context", "generics", "lang", "module", "server", "client", "worker", "test",
        "default"].contains a.name then none
    else some (diag .script_unknown_attribute a.span))) ++
  (if runes then (moduleScript c).toList.flatMap (fun s => s.attributes.filterMap (fun a =>
      if a.name == "context" then some (diag .script_context_deprecated a.span) else none))
   else [])

theorem watched_iff (k : Code) : watched k = true ↔ k = .script_unknown_attribute ∨ k = .script_context_deprecated := by
  cases k <;> simp [watched]

/-- **The two warnings in the whole check**: for each of the two codes, the diagnostics of `checkIgnores`
    are those of `tagWarnings`, in order, unless the `warningFilter` option leaves the code out, and
    without the ones that a `svelte-ignore` comment suppresses. No other rule reports them. -/
theorem only_base {k : Code} (hk : watched k = true) : only (.base k) (checkIgnores u js c) =
    if u.filtered.contains k.name then [] else
      (((tagWarnings (rulesCtx u c).runes c).filter (fun d => decide (d.code = k))).map UDiag.ofBase).filter
        (keptB u js c) := by
  have facts : ownCode (.base k) = false ∧ uLateCode (.base k) = false ∧ k.severity = .warning ∧
      XCtx.rendererExempt (.base k) = false ∧ X.ok (.base k) = false ∧ k ≠ .dollar_prefix_invalid := by
    rcases (watched_iff k).mp hk with rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl, rfl, by decide⟩
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := facts
  rw [show UCode.base k = (UDiag.ofX ⟨.base k, noSpan⟩).code from rfl,
    only_checkIgnores u js c (k := .base k) f1 f2]
  have keep : ∀ (p : XDiagnostic → Bool) (l : List XDiagnostic), (∀ d, d.code = .base k → p d = true) →
      (l.filter p).filter (fun d => decide (d.code = .base k)) = l.filter (fun d => decide (d.code = .base k)) := by
    intro p l h
    rw [List.filter_filter]
    refine congrArg (List.filter · l) (funext fun d => ?_)
    by_cases hd : d.code = .base k <;> simp [hd, h]
  have none : ∀ {l : List XDiagnostic}, X.XClean l → l.filter (fun d => decide (d.code = .base k)) = [] := by
    intro l h
    refine List.filter_eq_nil_iff.mpr (fun d hd => ?_)
    have := h d hd
    simp only [decide_eq_true_eq]
    rintro he; rw [he, f5] at this; cases this
  have noneS : ∀ y : XCtx, y.checkStructure.filter (fun d => decide (d.code = .base k)) = [] := by
    intro y
    refine List.filter_eq_nil_iff.mpr (fun d hd => ?_)
    simp only [decide_eq_true_eq]
    intro he
    have : ∀ d ∈ y.checkStructure, ∃ e, d.code = .ext e := by
      intro d hd
      rw [checkStructure_eq] at hd
      unfold structureErrors at hd
      simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hd
      rcases hd with (⟨_, _, rfl⟩ | ⟨_, _, _, _, (h | h) | h⟩) | ⟨_, _, rfl⟩
      · exact ⟨_, rfl⟩
      all_goals first
        | exact ⟨_, rfl⟩
        | (split at h
           · rw [List.mem_singleton.mp h]; exact ⟨_, rfl⟩
           · cases h)
    obtain ⟨e, h⟩ := this d hd
    rw [he] at h; cases h
  have base1 : ∀ x : Ctx, x.base.filter (fun d => decide (d.code = k)) =
      x.checkScriptWarnings.filter (fun d => decide (d.code = k)) := by
    intro x
    have no : ∀ {l : List Diagnostic}, Clean l → l.filter (fun d => decide (d.code = k)) = [] := by
      intro l h
      refine List.filter_eq_nil_iff.mpr (fun d hd => ?_)
      have := h d hd
      simp only [decide_eq_true_eq]
      rintro he; rw [he, hk] at this; cases this
    unfold Ctx.base
    simp only [List.filter_append]
    rw [no (clean_checkDuplicates x), no (clean_checkDollarNames x), no (clean_checkGlobalRefs x),
      no (clean_checkArguments x), no (clean_checkStores x), no (clean_checkDollarSnippets x),
      no (clean_checkImportsExports x), no (clean_checkMode x), no (clean_checkBinds x),
      no (clean_checkAwait x), no (clean_checkRunes x), no (clean_checkProps x),
      no (clean_checkAssignments x), no (clean_checkTemplate x), no (clean_checkNonReactive x),
      no (clean_checkLegacy x), no (clean_checkAttributeDuplicates x), no (clean_checkOptionsElement x)]
    simp only [List.nil_append, List.append_nil]
  have names : ∀ x : Ctx, x.checkClassNames.filter (fun d => decide (d.code = k)) = [] := by
    intro x
    refine List.filter_eq_nil_iff.mpr (fun d hd => ?_)
    simp only [decide_eq_true_eq]
    intro he
    unfold Ctx.checkClassNames at hd
    obtain ⟨r, _, hd⟩ := List.mem_flatMap.mp hd
    unfold Ctx.classNameDiags at hd
    dsimp only at hd
    split at hd
    · rw [List.mem_singleton.mp hd] at he; exact f6 he.symm
    · have := (List.mem_filter.mp hd).2
      rw [show d.severity = d.code.severity from rfl, he, f3] at this; cases this
  have warns : ∀ x : Ctx, x.checkScriptWarnings.filter (fun d => decide (d.code = k)) =
      (tagWarnings x.runes x.c).filter (fun d => decide (d.code = k)) := by
    intro x
    unfold Ctx.checkScriptWarnings tagWarnings
    rw [List.filter_append]
    refine append_of_nil ?_
    refine List.filter_eq_nil_iff.mpr (fun d hd => ?_)
    simp only [decide_eq_true_eq]
    intro he
    split at hd
    · obtain ⟨e, _, hd⟩ := List.mem_flatMap.mp hd
      obtain ⟨i, _, hd⟩ := List.mem_filterMap.mp hd
      have : watched d.code = false := by
        repeat' split at hd
        all_goals first | (cases hd; done) | (cases hd; rfl)
      rw [he, hk] at this; cases this
    · cases hd
  -- the check of the component without its comments
  have hcheck : (checkAll (uSyn u.groups u.syntax) (uSt u.groups u.syntax (mutedInput u).static)
      (mutedInput u).codes u.compileOptions u.filtered (mute c)).filter (fun d => decide (d.code = .base k)) =
      if u.filtered.contains k.name then [] else
        ((tagWarnings (rulesCtx u c).runes c).filter (fun d => decide (d.code = k))).map XDiagnostic.ofBase := by
    have hcomm : ∀ (p : XDiagnostic → Bool) (l : List XDiagnostic),
        (l.filter p).filter (fun d => decide (d.code = .base k)) =
          (l.filter (fun d => decide (d.code = .base k))).filter p := by
      intro p l
      rw [List.filter_filter, List.filter_filter]
      exact congrArg (List.filter · l) (funext fun d => Bool.and_comm _ _)
    have hr : ∀ (b : Bool) (l : List XDiagnostic),
        (if b = true then l.filter (fun d => !XCtx.rendererExempt d.code) else l).filter
          (fun d => decide (d.code = .base k)) = l.filter (fun d => decide (d.code = .base k)) := by
      intro b l
      cases b
      · rfl
      · exact keep _ _ (fun d hd => by rw [hd, f4]; rfl)
    have rules : ∀ y : XCtx, y.rules.filter (fun d => decide (d.code = .base k)) = [] := by
      intro y
      unfold XCtx.rules
      simp only [List.filter_append]
      rw [none (X.checkCompileOptions_clean _), none (X.checkOptionsAttributes_clean _),
        none (X.checkCustomElementProps_clean _), noneS, none (X.checkPlacement_clean _),
        none (X.checkAutoClosed_clean _),
        none (X.checkElements_clean _), none (X.checkBindings_clean _), none (X.checkTags_clean _),
        none (X.checkCustomRenderer_clean _), none (X.checkRuneUsage_clean _), none (X.checkTypeScript_clean _),
        none (X.checkBidi_clean _), none (X.checkIgnoreWords_clean _),
        none (sheets _)]
      rfl
    have hsup : ∀ d, (rulesCtx u c).suppressed d = false := by
      intro d
      unfold Ctx.suppressed
      rw [show (rulesCtx u c).scriptIgnoreCodes d.span = [] from (rulesRaw_no_ignores u c).2 d.span]
      simp
    have hc : check (uSyn u.groups u.syntax) (uSt u.groups u.syntax (mutedInput u).static)
        (CheckOptions.ofCompile u.compileOptions) (mute c) =
        (rulesCtx u c).base ++ (rulesCtx u c).checkClassNames := by
      show List.filter (fun d => !(rulesCtx u c).suppressed d) _ = _
      simp only [hsup, Bool.not_false]
      exact List.filter_eq_self.mpr (fun _ _ => rfl)
    unfold checkAll
    dsimp only
    rw [hcomm, hr, List.filter_append, hcomm _ (XCtx.rules _), rules, List.filter_nil, List.append_nil, hc]
    have hm : ∀ l : List Diagnostic, (l.map XDiagnostic.ofBase).filter (fun d => decide (d.code = .base k)) =
        (l.filter (fun d => decide (d.code = k))).map XDiagnostic.ofBase := by
      intro l
      rw [List.filter_map]
      refine congrArg (List.map _) (congrArg (List.filter · l) (funext fun d => ?_))
      simp [XDiagnostic.ofBase, Function.comp]
    rw [hm, List.filter_append, names, List.append_nil, base1, warns,
      show tagWarnings (rulesCtx u c).runes (rulesCtx u c).c = tagWarnings (rulesCtx u c).runes c from rfl]
    have hf : ∀ d ∈ ((tagWarnings (rulesCtx u c).runes c).filter (fun d => decide (d.code = k))).map
        XDiagnostic.ofBase, (!(d.severity == .warning && u.filtered.contains d.code.name)) =
          !u.filtered.contains k.name := by
      intro d hd
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
      have he : e.code = k := by simpa using (List.mem_filter.mp he).2
      rw [show (XDiagnostic.ofBase e).severity = e.code.severity from rfl,
        show (XDiagnostic.ofBase e).code.name = e.code.name from rfl, he, f3]
      rfl
    rw [List.filter_congr hf]
    cases u.filtered.contains k.name
    · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]; exact List.filter_eq_self.mpr (fun _ _ => rfl)
    · simp
  rw [hcheck]
  split
  · rfl
  · rw [List.map_map]; rfl

end SvelteStatic.Pkg01SourceText06
