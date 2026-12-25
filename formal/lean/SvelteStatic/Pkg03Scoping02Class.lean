/-
  Annex D.3 (SvelteStatic), package 03-scoping-02: the names of class expressions in a component
  (scope.dollar.class-expression). `mkCtx` lists them as references (`classRefOccs`); `check` runs
  all the groups of rules for the component with each of them as one more reference
  (`Ctx.withRef`).

  * `mem_classRefOccs_iff`: which names these are;
  * `withRef_mode_iff`: the mode with the additional reference is DetermineComponentMode for the
    list of references with that one added;
  * `class_expression_iff`: the errors of `check` at the name are those of the rules for the
    component with the additional reference, or `dollar_prefix_invalid` when there are none;
  * `class_expression_rejected`, `class_global_name`, `class_rune_name`, `class_otherwise`: the consequences that the requirement names.
-/
import SvelteStatic.Pkg03Scoping02Names

namespace SvelteStatic.Pkg03Scoping02

open SvelteCore

variable {syn : JsSyntax} {st : JsStatic} {o : CheckOptions} {c : Component}

/-- The scope chain from which the names of the fragment `f` are resolved (sec-resolvebinding): for
    a statement of the module script, the module scope with the module-visible snippets. -/
def nameEnv (syn : JsSyntax) (st : JsStatic) (c : Component) (f : FragOcc) : Env :=
  if f.place = .moduleScript then f.env ++ [moduleSnippetFrame syn st c] else f.env

/-- **The names that scope.dollar.class-expression restricts**: the name of a class expression of
    a fragment of the component (`JsStatic.classNames`: the names that no declaration inside the
    fragment declares) that starts with `$` and does not resolve to a binding from the scope of
    the fragment. -/
theorem mem_classRefOccs_iff (r : RefOcc) :
    r ∈ classRefOccs syn st c ↔ ∃ f ∈ fragOccs st c, ∃ i ∈ st.classNames f.js,
      i.name.startsWith "$" = true ∧ resolve (nameEnv syn st c f) i.name = none ∧
        r = ⟨⟨i.name, i.span, .read, 0, false⟩, { f with env := nameEnv syn st c f }⟩ := by
  have hf : ∀ f : FragOcc, (if f.place == .moduleScript then
      { f with env := f.env ++ [moduleSnippetFrame syn st c] } else f) =
      { f with env := nameEnv syn st c f } := by
    intro f
    unfold nameEnv
    obtain ⟨js, env, place, role, anc⟩ := f
    cases place <;> simp
  unfold classRefOccs
  simp only [List.mem_flatMap, hf, List.mem_map, List.mem_filter, Bool.and_eq_true,
    Option.isNone_iff_eq_none]
  constructor
  · rintro ⟨f, hfm, i, ⟨hi, hd, hn⟩, rfl⟩; exact ⟨f, hfm, i, hi, hd, hn, rfl⟩
  · rintro ⟨f, hfm, i, hi, hd, hn, rfl⟩; exact ⟨f, hfm, i, ⟨hi, hd, hn⟩, rfl⟩

/-- **The mode with the additional reference** (scope.dollar.class-expression: "including for the
    determination of its mode"): DetermineComponentMode (`determineMode_runes_iff`) for the
    references of the component with `r` added. -/
theorem withRef_mode_iff (r : RefOcc) :
    ((mkCtx syn st o c).withRef r).mode = .runes ↔
      effectiveRunes syn o c = some true ∨
      (effectiveRunes syn o c = none ∧ (hasTopLevelAwait syn st c = true ∨
        ∃ r' ∈ ((mkCtx syn st o c).withRef r).refs, r'.isFreeRune syn st c = true)) := by
  have hm := determineMode_runes_iff syn st o c
  show (mkCtx syn st o c).modeWith r = .runes ↔ _
  unfold Ctx.modeWith
  simp only [mkCtx, Ctx.withRef, List.mem_append, List.mem_singleton]
  cases h : effectiveRunes syn o c with
  | some v => cases v <;> simp
  | none =>
    rw [h] at hm
    simp only [reduceCtorEq, false_or, true_and] at hm ⊢
    simp only [Bool.or_eq_true, mode_beq, hm]
    constructor
    · intro h
      split at h
      · rename_i h'
        rcases h' with (h' | ⟨r', hr', hf⟩) | h'
        · exact .inl h'
        · exact .inr ⟨r', .inl hr', hf⟩
        · exact .inr ⟨r, .inr rfl, h'⟩
      · cases h
    · intro h
      rw [ite_eq_left]
      rcases h with h | ⟨r', hr' | rfl, hf⟩
      · exact .inl (.inl h)
      · exact .inl (.inr ⟨r', hr', hf⟩)
      · exact .inr hf

/-- No rule reports an error at the name `r` for the component itself, and no other class
    expression has its name at the same position (sec-annex-d-core: one token is one occurrence).
    The subcommand `scope-errors` evaluates it for every name of a class expression. -/
def ClassNameApart (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (r : RefOcc) : Prop :=
  (∀ d ∈ (mkCtx syn st o c).base, d.severity = .error → d.span ≠ r.ref.span) ∧
    ∀ r' ∈ classRefOccs syn st c, r'.ref.span = r.ref.span →
      (mkCtx syn st o c).withRef r' = (mkCtx syn st o c).withRef r

theorem classNameDiags_errors (x : Ctx) (r : RefOcc) (d : Diagnostic) :
    d ∈ Ctx.classNameDiags (x.withRef r).base r ↔ d.span = r.ref.span ∧ d.severity = .error ∧
      (d ∈ (x.withRef r).base ∨ (d.code = .dollar_prefix_invalid ∧
        ∀ e ∈ (x.withRef r).base, e.severity = .error → e.span ≠ r.ref.span)) := by
  have hsev : ∀ s : Severity, (s == .error) = true ↔ s = .error := by intro s; cases s <;> decide
  unfold Ctx.classNameDiags
  dsimp only
  split
  · rename_i he
    have hno : ∀ e ∈ (x.withRef r).base, e.severity = .error → e.span ≠ r.ref.span := by
      intro e hm hs hsp
      have : e ∈ (x.withRef r).base.filter
          (fun d => d.severity == .error && decide (d.span = r.ref.span)) := by
        rw [List.mem_filter, Bool.and_eq_true, hsev, decide_eq_true_eq]; exact ⟨hm, hs, hsp⟩
      rw [List.isEmpty_iff.mp he] at this; cases this
    rw [List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨rfl, rfl, .inr ⟨rfl, hno⟩⟩
    · rintro ⟨hsp, hs, h | ⟨hc, _⟩⟩
      · exact absurd hsp (hno d h hs)
      · obtain ⟨c', s'⟩ := d; simp only at hc hsp; subst hc; subst hsp; rfl
  · rename_i he
    rw [List.mem_filter, Bool.and_eq_true, hsev, decide_eq_true_eq]
    constructor
    · rintro ⟨h, hs, hsp⟩; exact ⟨hsp, hs, .inl h⟩
    · rintro ⟨hsp, hs, h | ⟨_, hno⟩⟩
      · exact ⟨h, hs, hsp⟩
      · exfalso; apply he
        rw [List.isEmpty_iff, List.filter_eq_nil_iff]
        intro e hm hp
        rw [Bool.and_eq_true, hsev, decide_eq_true_eq] at hp
        exact hno e hm hp.1 hp.2

/-- **The error code is the one of a reference with that name at that position**
    (scope.dollar.class-expression), for every error code and in both directions: at the name `r`
    of a class expression that starts with `$` and does not resolve, `check` reports the error `d`
    exactly when the rules report `d` for the component with that one additional reference
    (`Ctx.withRef`: the references with `r` added and the mode of `withRef_mode_iff`), or `d` is
    `dollar_prefix_invalid` and the rules report no error there. -/
theorem class_expression_iff {r : RefOcc} (hr : r ∈ classRefOccs syn st c)
    (hap : ClassNameApart syn st o c r) {d : Diagnostic} (hs : d.severity = .error)
    (hsp : d.span = r.ref.span) :
    d ∈ check syn st o c ↔ d ∈ ((mkCtx syn st o c).withRef r).base ∨
      (d.code = .dollar_prefix_invalid ∧ ∀ e ∈ ((mkCtx syn st o c).withRef r).base,
        e.severity = .error → e.span ≠ r.ref.span) := by
  unfold check
  dsimp only
  rw [List.mem_filter, suppressed_error _ _ hs]
  simp only [Bool.not_false, and_true, List.mem_append, Ctx.checkClassNames, List.mem_flatMap,
    classNameDiags_errors]
  constructor
  · rintro (h | ⟨r', hr', hsp', _, h⟩)
    · exact absurd hsp (hap.1 d h hs)
    · rw [hap.2 r' hr' (hsp'.symm.trans hsp), ← hsp', hsp] at h; exact h
  · intro h; exact .inr ⟨r, hr, hsp, hs, h⟩

/-- The error direction without a hypothesis: an error of the rules at the name, for the component
    with the additional reference, is an error of `check` (scope.dollar.class-expression). -/
theorem class_expression_reported {r : RefOcc} (hr : r ∈ classRefOccs syn st c) {d : Diagnostic}
    (hs : d.severity = .error) (hsp : d.span = r.ref.span)
    (hd : d ∈ ((mkCtx syn st o c).withRef r).base) : d ∈ check syn st o c := by
  unfold check
  dsimp only
  rw [List.mem_filter, suppressed_error _ _ hs]
  simp only [Bool.not_false, and_true, List.mem_append, Ctx.checkClassNames, List.mem_flatMap,
    classNameDiags_errors]
  exact .inr ⟨r, hr, hsp, hs, .inl hd⟩

/-- **It is an early error** (scope.dollar.class-expression): every name of a class expression that
    starts with `$` and does not resolve gives an error at the name. -/
theorem class_expression_rejected {r : RefOcc} (hr : r ∈ classRefOccs syn st c) :
    ∃ d ∈ check syn st o c, d.severity = .error ∧ d.span = r.ref.span := by
  by_cases h : ∃ d ∈ ((mkCtx syn st o c).withRef r).base, d.severity = .error ∧ d.span = r.ref.span
  · obtain ⟨d, hd, hs, hsp⟩ := h
    exact ⟨d, class_expression_reported hr hs hsp hd, hs, hsp⟩
  · refine ⟨diag .dollar_prefix_invalid r.ref.span, ?_, rfl, rfl⟩
    exact (mem_check_iff syn st o c rfl).mpr (.inr ⟨r, hr, rfl, .inr ⟨rfl, fun e he hs hsp =>
      h ⟨e, he, hs, hsp⟩⟩⟩)

/-- A name `$`, or one that starts with `$$` and is not `$$props`, `$$restProps` or `$$slots`: the
    code is that of scope.dollar.global-reference, in either mode. -/
theorem class_global_name {r : RefOcc} (hr : r ∈ classRefOccs syn st c) (hn : GlobalName r.name) :
    diag .global_reference_invalid r.ref.span ∈ check syn st o c := by
  refine class_expression_reported hr rfl rfl ((mem_base_iff _ rfl).mpr ?_)
  simp only [scopeGroups, List.mem_append]
  refine .inl (.inl (.inl (.inr ((checkGlobalRefs_iff _ _).mpr
    ⟨r, List.mem_append_right _ List.mem_cons_self, (classRef_dollar hr).2, hn, rfl⟩))))

/-- A rune name that is not a store subscription candidate, when the `runes` option is not false:
    the additional reference puts the component in runes mode (mode.rune-reference), and as it is
    not called the code is that of sec-runes, `rune_missing_parentheses` (the example of
    scope.dollar.class-expression: `const c = class $state {}`). `hsite` says that the parser gives
    no member access or call around the name of a class, which is not an expression. -/
theorem class_rune_name {r : RefOcc} (hr : r ∈ classRefOccs syn st c)
    (hf : r.isFreeRune syn st c = true) (he : effectiveRunes syn o c ≠ some false)
    (hsite : (st.site r.ref.span).steps = []) :
    ((mkCtx syn st o c).withRef r).mode = .runes ∧
      diag .rune_missing_parentheses r.ref.span ∈ check syn st o c := by
  have hmem : r ∈ ((mkCtx syn st o c).withRef r).refs :=
    List.mem_append_right _ List.mem_cons_self
  have hmode : ((mkCtx syn st o c).withRef r).mode = .runes := by
    rw [withRef_mode_iff]
    cases h : effectiveRunes syn o c with
    | none => exact .inr ⟨rfl, .inr ⟨r, hmem, hf⟩⟩
    | some v =>
      cases v with
      | true => exact .inl rfl
      | false => exact absurd h he
  refine ⟨hmode, class_expression_reported hr rfl rfl ?_⟩
  have hrune : r.isRune syn st o c = true := by
    unfold RefOcc.isFreeRune at hf
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hf
    unfold RefOcc.isRune RefOcc.isStoreSub
    rw [isStoreSubscription_eq_candidate syn st o c r.name he hf.1.1, hf.2, hf.1.1, hf.1.2]
    simp
  have hrd : diag .rune_missing_parentheses r.ref.span ∈
      ((mkCtx syn st o c).withRef r).checkRunes := by
    unfold Ctx.checkRunes
    dsimp only
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨r, ?_, ?_⟩)))
    · unfold Ctx.runeRefs Ctx.runes
      rw [ite_eq_left (mode_beq.mpr hmode)]
      exact List.mem_filter.mpr ⟨hmem, hrune⟩
    · unfold Ctx.runeDiags
      dsimp only
      have : (((mkCtx syn st o c).withRef r).st.site r.ref.span).steps = [] := hsite
      rw [this]
      unfold Ctx.runeDiags.walk
      exact List.mem_cons_self
  simp only [Ctx.base, List.mem_append, hrd, true_or, or_true]

/-- No declaration of a fragment is at `sp`, other than the name of the class expression itself
    (sec-annex-d-core: one token is one occurrence). -/
def OnlyClassNameAt (syn : JsSyntax) (st : JsStatic) (c : Component) (sp : Span) : Prop :=
  ∀ f ∈ fragOccs st c, ∀ b ∈ syn.declarations f.js, b.span = sp → b.form = .className

/-- **Otherwise the code is `dollar_prefix_invalid`** (scope.dollar.class-expression), in both
    directions: the code is reported at the name exactly when no rule reports an error there for
    the component with the additional reference (for example for `class $x {}` when `x` is declared
    in the instance script, where the reference is a store subscription). -/
theorem class_otherwise {r : RefOcc} (hr : r ∈ classRefOccs syn st c)
    (hap : ClassNameApart syn st o c r)
    (hnd : OnlyClassNameAt syn st c r.ref.span) :
    diag .dollar_prefix_invalid r.ref.span ∈ check syn st o c ↔
      ∀ e ∈ ((mkCtx syn st o c).withRef r).base, e.severity = .error → e.span ≠ r.ref.span := by
  rw [class_expression_iff hr hap rfl rfl]
  constructor
  · rintro (h | ⟨_, h⟩)
    · exfalso
      have := (mem_base_iff _ rfl).mp h
      simp only [scopeGroups, List.mem_append] at this
      rcases this with (((((h | h) | h) | h) | h) | h)
      · rcases code_checkDuplicates (o := o) h with h | h <;> cases h
      · obtain ⟨f, hf, b, hb, hk, _, hs⟩ := (mem_checkDollarNames _ _ _).mp h
        exact hk.1 (hnd f hf b hb hs)
      · cases code_checkGlobalRefs h
      · cases code_checkArguments h
      · cases code_checkStores h rfl
      · cases ((mem_checkDollarSnippets _ _).mp h).1
    · exact h
  · intro h; exact .inr ⟨rfl, h⟩

end SvelteStatic.Pkg03Scoping02
