/-
  Annex D.3 (SvelteStatic), package 01-source-text-02: the early errors of the mode
  (sec-mode-early-errors), declaration tags in legacy mode (sec-unmarked-legacy) and `await` at the
  top level of the scripts (sec-script-content), as statements about the full check that the
  executable runs (`checkUnifiedFull`).

  * `props_invalid_iff`, `rest_props_invalid_iff` (mode.runes.props-invalid,
    mode.runes.rest-props-invalid), `reactive_iff`, `reactive_tree_iff`
    (mode.runes.reactive-statement) and `declaration_tag_iff` (mode.unmarked.declaration-tag) say
    exactly when each code is reported.
  * `experimental_only`, `instance_experimental`, `legacy_await_iff` and `tla_allowed`
    (source.tla.instance-experimental, source.tla.instance-legacy, source.tla.instance-allowed,
    source.tla.for-await, source.tla.module-script) do so for `await`.

  See spec/93-annex-d-formal/05-static.md (sec-annex-d-static-mode-errors).
-/
import SvelteStatic.Pkg01SourceText02Clean
import SvelteStatic.Pkg01SourceText02ForAwait

namespace SvelteStatic.Pkg01SourceText02

open SvelteCore SvelteStatic SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Pkg01SourceText01

/-! ## Reported codes -/

/-- The full check reports the code `k` for the component, at some span (sec-diagnostic-codes). -/
def Reported (u : UInput) (c : Component) (k : Code) : Prop :=
  ∃ sp, (⟨.base k, sp⟩ : UDiag) ∈ checkUnifiedFull u c

/-- The mode in which the rules of the check see the component (sec-determinecomponentmode). It is
    the mode of the component, except when only the name of a class expression is a free rune
    reference, and then the component is rejected for that name
    (`Pkg01SourceText01.componentMode_eq`, `Pkg01SourceText01.mode_differs_rejected`). -/
def modeOf (u : UInput) (c : Component) : SvelteStatic.Mode := (u.ctx c).mode

/-- Whether the compile option `experimental.async` is `true`, as the check reads it
    (source.tla.instance-experimental, async.enable.option). `asyncOn_iff` states it on the options
    object. -/
def asyncOn (u : UInput) : Bool := (CheckOptions.ofCompile u.compileOptions).experimentalAsync

/-- **The option** (source.tla.instance-experimental, source.tla.instance-legacy,
    source.tla.instance-allowed): `asyncOn` holds exactly when the value of `experimental.async` in
    the compile options is `true`; any other value, and no value, count as off. -/
theorem asyncOn_iff (u : UInput) :
    asyncOn u = true ↔ (u.compileOptions.get "experimental").get "async" = .bool true := by
  unfold asyncOn CheckOptions.ofCompile
  dsimp only
  split
  · rename_i b h; rw [h]; cases b <;> simp
  · rename_i h
    constructor
    · intro h2; cases h2
    · intro h2; exact absurd h2 (h true)

theorem reported_iff (u : UInput) (c : Component) {k : Code} (hw : watched k = true) :
    Reported u c k ↔ ∃ sp, diag k sp ∈ (u.ctx c).base ∨
      ∃ r ∈ (u.ctx c).classRefs, diag k sp ∈ ((u.ctx c).withRef r).base ∧ sp = r.ref.span := by
  unfold Reported
  refine exists_congr fun sp => ?_
  rw [mem_unified_iff u c k sp hw, mem_check_iff _ _ _ _ _ hw]
  rfl

/-- The mode with the name of a class expression as an additional reference, for a component in
    runes mode (sec-freerunereference). -/
theorem withRef_mode_runes {u : UInput} {c : Component} (hm : modeOf u c = .runes) (r : RefOcc) :
    ((u.ctx c).withRef r).mode = .runes := by
  have hx : (u.ctx c).mode = .runes := hm
  have hd : determineMode (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static)
      (CheckOptions.ofCompile u.compileOptions) c = .runes := hm
  unfold Ctx.withRef
  simp only
  unfold Ctx.modeWith
  rw [hx]
  have h2 : effectiveRunes (u.ctx c).syn (u.ctx c).opts (u.ctx c).c =
      effectiveRunes (uSyn u.groups u.syntax) (CheckOptions.ofCompile u.compileOptions) c := rfl
  rw [h2]
  unfold determineMode at hd
  cases he : effectiveRunes (uSyn u.groups u.syntax) (CheckOptions.ofCompile u.compileOptions) c with
  | none => rfl
  | some b =>
    cases b
    · rw [he] at hd; cases hd
    · rfl

/-! ## The rules of `await` for the arguments of `$derived` -/

section Runes
variable (x : Ctx)

theorem callDiags_watched {r : RefOcc} {site : RefSite} {n : String} {sp : List Bool} {aw : Bool}
    {rest : List RefStep} {d : Diagnostic} (hd : d ∈ x.callDiags r site n sp aw rest)
    (hw : watched d.code = true) :
    d = diag .experimental_async r.ref.span ∧ aw = true ∧ x.opts.experimentalAsync = false := by
  have hc := cleanC_placementCode x
  unfold Ctx.callDiags at hd
  dsimp only at hd
  split at hd
  · cases hd
  · rcases List.mem_append.mp hd with hd | hd
    · exfalso
      have hcl : ∀ {l : List Diagnostic}, d ∈ l → Clean l → False := by
        intro l h1 h2; have := h2 d h1; rw [hw] at this; cases this
      refine hcl hd ?_
      clean
      all_goals exact hc _ _ _
    · split at hd
      · rename_i h
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
        exact ⟨List.mem_singleton.mp hd, h.1.2, h.2⟩
      · cases hd

theorem runeWalk_watched {r : RefOcc} {site : RefSite} {sp : Span} {d : Diagnostic}
    (hw : watched d.code = true) : ∀ (steps : List RefStep) (n : String),
    d ∈ Ctx.runeDiags.walk x r site sp n steps →
      d = diag .experimental_async r.ref.span ∧ x.opts.experimentalAsync = false ∧
        ∃ spread opt, RefStep.callee spread opt true ∈ steps
  | [], n, hd => by
    simp only [Ctx.runeDiags.walk, List.mem_singleton] at hd; subst hd; cases hw
  | .computed :: _, n, hd => by
    simp only [Ctx.runeDiags.walk, List.mem_singleton] at hd; subst hd; cases hw
  | .member p :: rest, n, hd => by
    simp only [Ctx.runeDiags.walk] at hd
    split at hd
    · obtain ⟨h1, h2, sd, opt, h3⟩ := runeWalk_watched hw rest _ hd
      exact ⟨h1, h2, sd, opt, List.mem_cons_of_mem _ h3⟩
    · split at hd
      · simp only [List.mem_singleton] at hd; subst hd; cases hw
      · split at hd <;> (simp only [List.mem_singleton] at hd; subst hd; cases hw)
  | .callee spread opt aw :: rest, n, hd => by
    simp only [Ctx.runeDiags.walk] at hd
    obtain ⟨h1, h2, h3⟩ := callDiags_watched x hd hw
    subst h2
    exact ⟨h1, h3, spread, opt, List.mem_cons_self⟩

/-- A reference of the component that is a rune reference in runes mode and that is called with an
    argument that contains an `await` outside functions (async.enable.required-derived), at the
    span `sp`. -/
def RuneArgAwait (sp : Span) : Prop :=
  x.runes = true ∧ ∃ r ∈ x.refs, r.isRune x.syn x.st x.opts x.c = true ∧ r.ref.span = sp ∧
    ∃ spread opt, RefStep.callee spread opt true ∈ (x.st.site r.ref.span).steps

theorem checkRunes_watched {d : Diagnostic} (hd : d ∈ x.checkRunes) (hw : watched d.code = true) :
    d.code = .experimental_async ∧ x.opts.experimentalAsync = false ∧ RuneArgAwait x d.span := by
  have hcl : ∀ {l : List Diagnostic}, d ∈ l → Clean l → False := by
    intro l h1 h2; have := h2 d h1; rw [hw] at this; cases this
  unfold Ctx.checkRunes at hd
  simp only [List.append_assoc] at hd
  rcases List.mem_append.mp hd with hd | hd
  · obtain ⟨r, hr, hd⟩ := List.mem_flatMap.mp hd
    unfold Ctx.runeRefs at hr
    split at hr
    · rename_i hx
      obtain ⟨hr1, hr2⟩ := List.mem_filter.mp hr
      obtain ⟨rfl, h2, h3⟩ := runeWalk_watched x hw _ _ hd
      exact ⟨rfl, h2, hx, r, hr1, hr2, rfl, h3⟩
    · cases hr
  · exact (hcl hd (by clean)).elim

end Runes

/-! ## `$$props` and `$$restProps` -/

/-- A free reference to the name `n` (mode.runes.props-invalid, sec-freerunereference): in a
    script or in the template, an identifier `n` (or, with `cls`, a class expression named `n`)
    that is free in the syntax trees of a fragment (`FreeIn`) and that no scope of the component
    declares; or a name `n` that the template refers to outside JavaScript (`nameRefs`: a
    component tag or a directive). -/
def FreeRef (u : UInput) (c : Component) (cls : Bool) (n : String) : Prop :=
  (∃ f ∈ fragOccs (uSt u.groups u.syntax u.static) c, FreeIn u.groups f.js cls n ∧
    ¬∃ b, Resolves (refEnv (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static) c f) n b) ∨
  (cls = false ∧ ∃ v ∈ fragVisits (uSt u.groups u.syntax u.static) c, ∃ r ∈ nameRefs v,
    r.ref.name = n ∧ ¬∃ b, Resolves v.env n b)

theorem binding_none {r : RefOcc} :
    r.binding.isNone = true ↔ ¬∃ b, Resolves r.occ.env r.ref.name b := by
  unfold RefOcc.binding
  cases h : resolve r.occ.env r.ref.name with
  | none =>
    simp only [Option.isNone_none, true_iff]
    rintro ⟨b, hb⟩
    rw [← resolve_iff, h] at hb; cases hb
  | some b =>
    simp only [Option.isNone_some, Bool.false_eq_true, false_iff, Classical.not_not]
    exact ⟨b, resolve_iff.mp h⟩

theorem refs_free {u : UInput} {c : Component} (h : Ready u.groups u.syntax u.static c)
    (n : String) :
    (∃ r ∈ refOccs (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static) c,
      r.binding.isNone = true ∧ r.name = n) ↔ FreeRef u c false n := by
  unfold FreeRef
  constructor
  · rintro ⟨r, hr, hb, hn⟩
    subst hn
    rw [binding_none] at hb
    rcases mem_refOccs.mp hr with ⟨f, hm, hx, ho⟩ | ⟨v, hv, hx⟩
    · refine .inl ⟨f, hm, (references_iff h.legal (h.frag hm) _).mp ⟨_, hx, rfl⟩, ?_⟩
      rw [ho] at hb; exact hb
    · exact .inr ⟨rfl, v, hv, r, hx, rfl, nameRefs_env hx ▸ hb⟩
  · rintro (⟨f, hm, hf, hb⟩ | ⟨_, v, hv, r, hr, rfl, hb⟩)
    · obtain ⟨r, hr, rfl⟩ := (references_iff h.legal (h.frag hm) _).mpr hf
      refine ⟨⟨r, { f with env := refEnv _ _ c f }⟩, mem_refOccs.mpr (.inl ⟨f, hm, hr, rfl⟩), ?_, rfl⟩
      rw [binding_none]; exact hb
    · refine ⟨r, mem_refOccs.mpr (.inr ⟨v, hv, hr⟩), ?_, rfl⟩
      rw [binding_none, nameRefs_env hr]; exact hb

theorem classRefs_free {u : UInput} {c : Component} (h : Ready u.groups u.syntax u.static c)
    {n : String} (hd : n.startsWith "$" = true) :
    (∃ r ∈ classRefOccs (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static) c,
      r.binding.isNone = true ∧ r.name = n) ↔ FreeRef u c true n := by
  unfold FreeRef
  simp only [Bool.true_eq_false, false_and, or_false]
  constructor
  · rintro ⟨r, hr, hb, hn⟩
    subst hn
    rw [binding_none] at hb
    obtain ⟨f, hm, i, hi, _, _, rfl⟩ := mem_classRefOccs.mp hr
    exact ⟨f, hm, (classNames_iff h.legal (h.frag hm) _).mp ⟨i, hi, rfl⟩, hb⟩
  · rintro ⟨f, hm, hf, hb⟩
    obtain ⟨i, hi, rfl⟩ := (classNames_iff h.legal (h.frag hm) _).mpr hf
    refine ⟨_, mem_classRefOccs.mpr ⟨f, hm, i, hi, hd,
      Option.eq_none_iff_forall_ne_some.mpr fun b h' => hb ⟨b, resolve_iff.mp h'⟩, rfl⟩, ?_, rfl⟩
    rw [binding_none]; exact hb

/-! ## The rules of the mode -/

/-- Which code of `checkMode` belongs to which name (mode.runes.props-invalid,
    mode.runes.rest-props-invalid). -/
theorem checkMode_props (x : Ctx) (hm : x.mode = .runes) (sp : Span) :
    (diag .legacy_props_invalid sp ∈ x.checkMode ↔
      ∃ r ∈ x.refs, r.binding.isNone = true ∧ r.name = "$$props" ∧ r.ref.span = sp) ∧
    (diag .legacy_rest_props_invalid sp ∈ x.checkMode ↔
      ∃ r ∈ x.refs, r.binding.isNone = true ∧ r.name = "$$restProps" ∧ r.ref.span = sp) ∧
    (diag .legacy_reactive_statement_invalid sp ∈ x.checkMode ↔
      ∃ b code, TopLevelItem.labeled "$" b code ∈ x.instItems ∧ code.span = sp) ∧
    (diag .declaration_tag_no_legacy_mode sp ∉ x.checkMode) := by
  have hr : x.runes = true := by unfold Ctx.runes; rw [hm]; rfl
  unfold Ctx.checkMode
  simp only [hr, ↓reduceIte, List.mem_append, List.mem_filterMap]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rintro (⟨r, hr, h⟩ | ⟨it, _, h⟩)
    · split at h
      · rename_i hc
        cases h
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        exact ⟨r, hr, hc.1, hc.2, rfl⟩
      · split at h <;> cases h
    · split at h <;> cases h
  · rintro ⟨r, hr, hb, hn, rfl⟩
    exact .inl ⟨r, hr, by simp [hb, hn]⟩
  · rintro (⟨r, hr, h⟩ | ⟨it, _, h⟩)
    · split at h
      · cases h
      · split at h
        · rename_i hc
          cases h
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          exact ⟨r, hr, hc.1, hc.2, rfl⟩
        · cases h
    · split at h <;> cases h
  · rintro ⟨r, hr, hb, hn, rfl⟩
    exact .inl ⟨r, hr, by simp [hb, hn]⟩
  · rintro (⟨r, _, h⟩ | ⟨it, hit, h⟩)
    · split at h
      · cases h
      · split at h <;> cases h
    · split at h
      · cases h; exact ⟨_, _, hit, rfl⟩
      · cases h
      · cases h
  · rintro ⟨b, code, hit, rfl⟩
    exact .inr ⟨_, hit, rfl⟩
  · rintro (⟨r, _, h⟩ | ⟨it, _, h⟩)
    · split at h
      · cases h
      · split at h <;> cases h
    · split at h <;> cases h

theorem role_declaration (r : Role) : (r == .declaration) = true ↔ r = .declaration := by
  cases r <;> first | exact ⟨fun _ => rfl, fun _ => rfl⟩ | exact ⟨(fun h => by cases h), (fun h => by cases h)⟩

/-- In legacy mode `checkMode` reports only declaration tags (mode.unmarked.declaration-tag). -/
theorem checkMode_legacy (x : Ctx) (hm : x.mode = .legacy) (d : Diagnostic) :
    d ∈ x.checkMode ↔ isUnmarked x.syn x.st x.opts x.c = false ∧
      ∃ f ∈ x.frags, f.role = .declaration ∧ d = diag .declaration_tag_no_legacy_mode f.js.span := by
  have hr : x.runes = false := by unfold Ctx.runes; rw [hm]; rfl
  unfold Ctx.checkMode
  simp only [hr, Bool.false_eq_true, ↓reduceIte]
  cases hu : isUnmarked x.syn x.st x.opts x.c with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, List.mem_filterMap, true_and,
      Option.ite_none_right_eq_some, Option.some.injEq, role_declaration]
    exact ⟨fun ⟨f, h1, h2, h3⟩ => ⟨f, h1, h2, h3.symm⟩, fun ⟨f, h1, h2, h3⟩ => ⟨f, h1, h2, h3.symm⟩⟩

/-- `checkAwait` reports only the two codes of `await` and `illegal_await_expression`
    (sec-async-enabling-early-errors). -/
theorem checkAwait_codes (x : Ctx) {d : Diagnostic} (hd : d ∈ x.checkAwait) :
    d.code = .experimental_async ∨ d.code = .legacy_await_invalid ∨
      d.code = .illegal_await_expression := by
  unfold Ctx.checkAwait at hd
  dsimp only at hd
  split at hd
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hd; exact .inl rfl
  · rcases List.mem_append.mp hd with hd | hd
    · rcases List.mem_append.mp hd with hd | hd
      · split at hd
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hd; exact .inr (.inl rfl)
        · cases hd
      · obtain ⟨f, _, h⟩ := List.mem_filterMap.mp hd
        split at h <;> cases h <;> exact .inr (.inr rfl)
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hd; exact .inr (.inr rfl)

/-- A code of `checkMode` is reported by the groups of rules exactly when `checkMode` reports it. -/
theorem base_mode (x : Ctx) {k : Code} {sp : Span} (hw : watched k = true)
    (hk : k ≠ .experimental_async) (hk2 : k ≠ .legacy_await_invalid) :
    diag k sp ∈ x.base ↔ diag k sp ∈ x.checkMode := by
  rw [mem_base_iff x _ hw]
  constructor
  · rintro (h | h | h)
    · exact h
    · rcases checkAwait_codes x h with h | h | h
      · exact absurd h hk
      · exact absurd h hk2
      · have : k = .illegal_await_expression := h
        subst this; cases hw
    · exact absurd (checkRunes_watched x h hw).1 hk
  · exact .inl

/-- Which references give a code of `checkMode` for a name (mode.runes.props-invalid). -/
theorem name_reported {u : UInput} {c : Component} (h : Ready u.groups u.syntax u.static c)
    (hm : modeOf u c = .runes) {k : Code} {n : String} (hd : n.startsWith "$" = true)
    (hw : watched k = true) (hk : k ≠ .experimental_async) (hk2 : k ≠ .legacy_await_invalid)
    (hx : ∀ (x : Ctx) sp, x.mode = .runes → (diag k sp ∈ x.checkMode ↔
      ∃ r ∈ x.refs, r.binding.isNone = true ∧ r.name = n ∧ r.ref.span = sp)) :
    Reported u c k ↔ FreeRef u c false n ∨ FreeRef u c true n := by
  rw [reported_iff u c hw, ← refs_free h, ← classRefs_free h hd]
  constructor
  · rintro ⟨sp, h1 | ⟨r, hr, h1, rfl⟩⟩
    · rw [base_mode _ hw hk hk2, hx _ _ hm] at h1
      obtain ⟨r, hr, hb, hn, _⟩ := h1
      exact .inl ⟨r, hr, hb, hn⟩
    · rw [base_mode _ hw hk hk2, hx _ _ (withRef_mode_runes hm r)] at h1
      obtain ⟨r2, hr2, hb, hn, _⟩ := h1
      rcases List.mem_append.mp hr2 with hr2 | hr2
      · exact .inl ⟨r2, hr2, hb, hn⟩
      · cases List.mem_singleton.mp hr2; exact .inr ⟨_, hr, hb, hn⟩
  · rintro (⟨r, hr, hb, hn⟩ | ⟨r, hr, hb, hn⟩)
    · refine ⟨r.ref.span, .inl ?_⟩
      rw [base_mode _ hw hk hk2, hx _ _ hm]
      exact ⟨r, hr, hb, hn, rfl⟩
    · refine ⟨r.ref.span, .inr ⟨r, hr, ?_, rfl⟩⟩
      rw [base_mode _ hw hk hk2, hx _ _ (withRef_mode_runes hm r)]
      exact ⟨r, List.mem_append_right _ (List.mem_singleton.mpr rfl), hb, hn, rfl⟩

theorem dollar_props : "$$props".startsWith "$" = true := by
  simp only [String.startsWith_string_iff]; decide

theorem dollar_restProps : "$$restProps".startsWith "$" = true := by
  simp only [String.startsWith_string_iff]; decide

/-- **`$$props` in runes mode** (mode.runes.props-invalid): the full check reports
    `legacy_props_invalid` for a component in runes mode exactly when the component contains a
    free reference to `$$props`, in a script or in the template, inside a function or not. -/
theorem props_invalid_iff {u : UInput} {c : Component} (h : Ready u.groups u.syntax u.static c)
    (hm : modeOf u c = .runes) :
    Reported u c .legacy_props_invalid ↔ FreeRef u c false "$$props" ∨ FreeRef u c true "$$props" :=
  name_reported h hm dollar_props rfl (by decide) (by decide)
    (fun x sp hx => (checkMode_props x hx sp).1)

/-- **`$$restProps` in runes mode** (mode.runes.rest-props-invalid): the full check reports
    `legacy_rest_props_invalid` for a component in runes mode exactly when the component contains
    a free reference to `$$restProps`. -/
theorem rest_props_invalid_iff {u : UInput} {c : Component}
    (h : Ready u.groups u.syntax u.static c) (hm : modeOf u c = .runes) :
    Reported u c .legacy_rest_props_invalid ↔
      FreeRef u c false "$$restProps" ∨ FreeRef u c true "$$restProps" :=
  name_reported h hm dollar_restProps rfl (by decide) (by decide)
    (fun x sp hx => (checkMode_props x hx sp).2.1)

/-! ## Statements labelled `$` -/

/-- **A reactive statement in runes mode** (mode.runes.reactive-statement): the full check reports
    `legacy_reactive_statement_invalid` for a component in runes mode exactly when a statement at
    the top level of the instance script has the label `$`. A statement with another label
    (mode.runes.other-labels), and a label `$` that is not at the top level of the instance script
    (mode.runes.nested-dollar-label), never give it. -/
theorem reactive_iff {u : UInput} {c : Component} (hm : modeOf u c = .runes) :
    Reported u c .legacy_reactive_statement_invalid ↔
      ∃ b code, TopLevelItem.labeled "$" b code ∈ itemsOf (instanceScript c) := by
  rw [reported_iff u c rfl]
  constructor
  · rintro ⟨sp, h1 | ⟨r, _, h1, _⟩⟩
    · rw [base_mode _ rfl (by decide) (by decide), (checkMode_props _ hm sp).2.2.1] at h1
      obtain ⟨b, code, h, _⟩ := h1
      exact ⟨b, code, h⟩
    · rw [base_mode _ rfl (by decide) (by decide),
        (checkMode_props _ (withRef_mode_runes hm r) sp).2.2.1] at h1
      obtain ⟨b, code, h, _⟩ := h1
      exact ⟨b, code, h⟩
  · rintro ⟨b, code, h⟩
    refine ⟨code.span, .inl ?_⟩
    rw [base_mode _ rfl (by decide) (by decide), (checkMode_props _ hm _).2.2.1]
    exact ⟨b, code, h, rfl⟩

/-- Whether a tree is a statement labelled `$` (mode.runes.reactive-statement). -/
def isDollarTree : Es → Bool
  | .labeled true _ _ => true
  | _ => false

/-- Whether a recorded statement is labelled `$` (mode.runes.reactive-statement). -/
def isDollarItem : TopLevelItem → Bool
  | .labeled l _ _ => l == "$"
  | _ => false

/-- The recorded statements of the instance script and its syntax trees agree about the label `$`,
    statement by statement (sec-annex-d-static-es). Decidable; the command of this package
    evaluates it. -/
def LabelsAgree (gs : List PlacedGroup) (c : Component) : Prop :=
  ∀ sc, instanceScript c = some sc →
    (treesAt gs sc.content).map isDollarTree = sc.body.map isDollarItem

/-- **A reactive statement in runes mode, on the syntax trees** (mode.runes.reactive-statement,
    mode.runes.nested-dollar-label): the error is reported exactly when one of the syntax trees of the
    instance script, that is, a statement at its top level, is itself a statement labelled `$`.
    What such statements are nested in blocks, functions or other statements has no effect. -/
theorem reactive_tree_iff {u : UInput} {c : Component} (hm : modeOf u c = .runes)
    (hl : LabelsAgree u.groups c) :
    Reported u c .legacy_reactive_statement_invalid ↔
      ∃ sc, instanceScript c = some sc ∧
        ∃ body sp, Es.labeled true body sp ∈ treesAt u.groups sc.content := by
  rw [reactive_iff hm]
  cases hs : instanceScript c with
  | none => simp [itemsOf]
  | some sc =>
    have ha := hl sc hs
    simp only [itemsOf, Option.some.injEq, exists_eq_left']
    constructor
    · rintro ⟨b, code, h⟩
      have : true ∈ sc.body.map isDollarItem := List.mem_map.mpr ⟨_, h, by simp [isDollarItem]⟩
      rw [← ha] at this
      obtain ⟨e, he, hd⟩ := List.mem_map.mp this
      unfold isDollarTree at hd
      split at hd
      · exact ⟨_, _, he⟩
      · cases hd
    · rintro ⟨body, sp, h⟩
      have : true ∈ (treesAt u.groups sc.content).map isDollarTree := List.mem_map.mpr ⟨_, h, rfl⟩
      rw [ha] at this
      obtain ⟨it, hit, hd⟩ := List.mem_map.mp this
      unfold isDollarItem at hd
      split at hd
      · rw [beq_iff_eq] at hd; subst hd; exact ⟨_, _, hit⟩
      · cases hd

/-- A component in legacy mode (sec-determinecomponentmode) is in legacy mode for the rules of the
    check, with the name of each class expression as an additional reference too
    (sec-freerunereference). -/
theorem legacy_modes {u : UInput} {c : Component}
    (hm : componentMode (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static)
      (CheckOptions.ofCompile u.compileOptions) c = .legacy) :
    modeOf u c = .legacy ∧ ∀ r ∈ (u.ctx c).classRefs, ((u.ctx c).withRef r).mode = .legacy := by
  have hd : determineMode (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static)
      (CheckOptions.ofCompile u.compileOptions) c = .legacy := by
    unfold componentMode modeFrom modeRefs at hm
    unfold determineMode
    split at hm
    · cases hm
    · rename_i he; rw [he]
    · rename_i he
      rw [he]
      rw [List.any_append, ← Bool.or_assoc] at hm
      split at hm
      · cases hm
      · rename_i hn
        simp only [Bool.or_eq_true, not_or] at hn
        simp only
        rw [ite_eq_right (by rw [Bool.or_eq_true, not_or]; exact hn.1)]
  refine ⟨hd, fun r hr => ?_⟩
  have hx : (u.ctx c).mode = .legacy := hd
  unfold Ctx.withRef
  simp only
  unfold Ctx.modeWith
  rw [hx]
  have h2 : effectiveRunes (u.ctx c).syn (u.ctx c).opts (u.ctx c).c =
      effectiveRunes (uSyn u.groups u.syntax) (CheckOptions.ofCompile u.compileOptions) c := rfl
  rw [h2]
  unfold componentMode modeFrom modeRefs at hm
  split at hm
  · cases hm
  · rename_i he; rw [he]
  · rename_i he
    rw [he]
    split at hm
    · cases hm
    · rename_i hn
      simp only [Bool.or_eq_true, not_or, List.any_append] at hn
      have hf : r.isFreeRune (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static) c = false := by
        have := hn.2.2
        rw [Bool.not_eq_true, List.any_eq_false] at this
        simpa using this r hr
      have hf' : r.isFreeRune (u.ctx c).syn (u.ctx c).st (u.ctx c).c = false := hf
      simp only [hf', Bool.or_false]
      rfl

/-- **The codes of runes mode are not reported in legacy mode** (mode.runes.props-invalid,
    mode.runes.rest-props-invalid, mode.runes.reactive-statement: "in runes mode"). -/
theorem runes_codes_legacy {u : UInput} {c : Component}
    (hm : componentMode (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static)
      (CheckOptions.ofCompile u.compileOptions) c = .legacy) :
    ¬Reported u c .legacy_props_invalid ∧ ¬Reported u c .legacy_rest_props_invalid ∧
      ¬Reported u c .legacy_reactive_statement_invalid := by
  obtain ⟨hl, hc⟩ := legacy_modes hm
  have key : ∀ k, watched k = true → k ≠ .experimental_async → k ≠ .legacy_await_invalid →
      k ≠ .declaration_tag_no_legacy_mode → ¬Reported u c k := by
    intro k hw h1 h2 h3
    rw [reported_iff u c hw]
    rintro ⟨sp, h | ⟨r, hr, h, _⟩⟩
    · rw [base_mode _ hw h1 h2, checkMode_legacy _ hl] at h
      obtain ⟨_, _, _, _, h⟩ := h
      exact h3 (congrArg Diagnostic.code h)
    · rw [base_mode _ hw h1 h2, checkMode_legacy _ (hc r hr)] at h
      obtain ⟨_, _, _, _, h⟩ := h
      exact h3 (congrArg Diagnostic.code h)
  exact ⟨key _ rfl (by decide) (by decide) (by decide), key _ rfl (by decide) (by decide) (by decide),
    key _ rfl (by decide) (by decide) (by decide)⟩

/-! ## Declaration tags (sec-unmarked-legacy) -/

/-- A legacy component is marked (sec-unmarked-legacy), one constructor for each condition: the
    effective `runes` option is defined; the component contains a free reference to `$$props` or
    `$$restProps`; a statement at the top level of the instance script has a label, any label; or
    the top level of the instance script exports a `let` binding, with an exported `let`
    declaration or with an export specifier that names a `let` binding of either script. -/
inductive Marked (u : UInput) (c : Component) : Prop
  | option {b : Bool} : effectiveRunes (uSyn u.groups u.syntax)
      (CheckOptions.ofCompile u.compileOptions) c = some b → Marked u c
  | props : FreeRef u c false "$$props" → Marked u c
  | restProps : FreeRef u c false "$$restProps" → Marked u c
  | label {l : String} {b code : Js} :
      TopLevelItem.labeled l b code ∈ itemsOf (instanceScript c) → Marked u c
  | exportLet {ds : List Declarator} {code : Js} :
      TopLevelItem.variableDecl .let_ ds true code ∈ itemsOf (instanceScript c) → Marked u c
  | exportSpecifier {specs : List ExportSpecifier} {code : Js} {sp : ExportSpecifier} {b : Binding} :
      TopLevelItem.exportNamed specs none code ∈ itemsOf (instanceScript c) → sp ∈ specs →
      (b ∈ declaredInstanceBindings c ∨ b ∈ (moduleFrame c).bindings) → b.form = .let_ →
      b.name = sp.localName → Marked u c

theorem form_let (f : BindingForm) : (f == .let_) = true ↔ f = .let_ := by
  cases f <;> decide

/-- `Marked` is what the check computes (sec-unmarked-legacy). -/
theorem marked_iff {u : UInput} {c : Component} (h : Ready u.groups u.syntax u.static c) :
    isUnmarked (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static)
      (CheckOptions.ofCompile u.compileOptions) c = false ↔ Marked u c := by
  have hp : (refOccs (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static) c).any
      (fun r => (r.name == "$$props" || r.name == "$$restProps") && r.binding.isNone) = true ↔
      FreeRef u c false "$$props" ∨ FreeRef u c false "$$restProps" := by
    rw [← refs_free h, ← refs_free h, List.any_eq_true]
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨r, hr, hn | hn, hb⟩
      · exact .inl ⟨r, hr, hb, hn⟩
      · exact .inr ⟨r, hr, hb, hn⟩
    · rintro (⟨r, hr, hb, hn⟩ | ⟨r, hr, hb, hn⟩)
      · exact ⟨r, hr, .inl hn, hb⟩
      · exact ⟨r, hr, .inr hn, hb⟩
  have ho : (effectiveRunes (uSyn u.groups u.syntax) (CheckOptions.ofCompile u.compileOptions) c ==
      none) = false ↔ ∃ b, effectiveRunes (uSyn u.groups u.syntax)
        (CheckOptions.ofCompile u.compileOptions) c = some b := by
    cases effectiveRunes (uSyn u.groups u.syntax) (CheckOptions.ofCompile u.compileOptions) c with
    | none => simp
    | some b => simp
  unfold isUnmarked
  simp only [Bool.and_eq_false_iff, Bool.not_eq_false', hp, ho]
  constructor
  · rintro (((⟨b, hb⟩ | hb | hb) | hl) | he)
    · exact .option hb
    · exact .props hb
    · exact .restProps hb
    · obtain ⟨it, hit, h⟩ := List.any_eq_true.mp hl
      split at h
      · exact .label hit
      · cases h
    · obtain ⟨it, hit, h⟩ := List.any_eq_true.mp he
      split at h
      · exact .exportLet hit
      · obtain ⟨sp, hsp, h⟩ := List.any_eq_true.mp h
        obtain ⟨b, hb, hn⟩ := List.any_eq_true.mp h
        obtain ⟨hb, hf⟩ := List.mem_filter.mp hb
        exact .exportSpecifier hit hsp (List.mem_append.mp hb) ((form_let _).mp hf)
          (by simpa using hn)
      · cases h
  · intro hm
    cases hm with
    | option hb => exact .inl (.inl (.inl ⟨_, hb⟩))
    | props hb => exact .inl (.inl (.inr (.inl hb)))
    | restProps hb => exact .inl (.inl (.inr (.inr hb)))
    | label hit => exact .inl (.inr (List.any_eq_true.mpr ⟨_, hit, rfl⟩))
    | exportLet hit => exact .inr (List.any_eq_true.mpr ⟨_, hit, rfl⟩)
    | exportSpecifier hit hsp hb hf hn =>
      refine .inr (List.any_eq_true.mpr ⟨_, hit, ?_⟩)
      refine List.any_eq_true.mpr ⟨_, hsp, List.any_eq_true.mpr ⟨_, ?_, beq_iff_eq.mpr hn⟩⟩
      exact List.mem_filter.mpr ⟨List.mem_append.mpr hb, (form_let _).mpr hf⟩

/-- The declaration tags of the template (sec-declaration-tag-syntax): those of every fragment that
    the walk of the template visits. -/
def DeclarationTagIn (u : UInput) (c : Component) (t : DeclarationTag) : Prop :=
  ∃ v ∈ fragVisits (uSt u.groups u.syntax u.static) c, Node.declarationTag t ∈ v.nodes

theorem attrFrags_role {env : Env} {anc : List Anc} {a : AttrItem} {f : FragOcc}
    (h : f ∈ attrFrags env anc a) : f.role ≠ .declaration := by
  cases a with
  | «attribute» a =>
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; intro h; cases h
  | spread e sp => rw [List.mem_singleton.mp h]; intro h; cases h
  | attach e sp => rw [List.mem_singleton.mp h]; intro h; cases h
  | directive d =>
    simp only [attrFrags] at h
    split at h
    · cases h
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; intro h; cases h

/-- The fragments with the role of a declaration are the declarations of the declaration tags. -/
theorem declaration_frags (st : JsStatic) (c : Component) (f : FragOcc) (hr : f.role = .declaration) :
    f ∈ fragOccs st c → ∃ v ∈ fragVisits st c, ∃ t, Node.declarationTag t ∈ v.nodes ∧
      f.js = t.declaration := by
  intro h
  unfold fragOccs at h
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h <;>
      (obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; cases hr)
  · obtain ⟨v, hv, h⟩ := List.mem_flatMap.mp h
    obtain ⟨n, hn, h⟩ := List.mem_flatMap.mp h
    cases n with
    | declarationTag t =>
      rw [List.mem_singleton.mp h]; exact ⟨v, hv, t, hn, rfl⟩
    | element e =>
      obtain ⟨a, _, h⟩ := List.mem_flatMap.mp h
      exact absurd hr (attrFrags_role h)
    | awaitBlock b =>
      exfalso
      simp only [nodeFrags, List.mem_append, List.mem_singleton] at h
      rcases h with (rfl | h) | h
      · cases hr
      · cases hc : b.thenClause with
        | none => rw [hc] at h; cases h
        | some cl => rw [hc] at h; obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; cases hr
      · cases hc : b.catchClause with
        | none => rw [hc] at h; cases h
        | some cl => rw [hc] at h; obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; cases hr
    | _ =>
      exfalso
      simp only [nodeFrags, List.mem_append, List.mem_map, List.mem_cons,
        List.not_mem_nil, or_false] at h <;> first
      | (obtain ⟨_, _, rfl⟩ := h; cases hr; done)
      | (rcases h with (rfl | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> cases hr; done)
      | (rcases h with rfl | rfl <;> cases hr; done)
      | (subst h; cases hr; done)

/-- **Declaration tags in legacy mode** (mode.unmarked.declaration-tag): for a component in legacy
    mode, the full check reports `declaration_tag_no_legacy_mode` exactly when the component is
    marked and its template contains a declaration tag. In an unmarked legacy component a
    declaration tag is therefore accepted. -/
theorem declaration_tag_iff {u : UInput} {c : Component} (h : Ready u.groups u.syntax u.static c)
    (hm : modeOf u c = .legacy) :
    Reported u c .declaration_tag_no_legacy_mode ↔ Marked u c ∧ ∃ t, DeclarationTagIn u c t := by
  rw [reported_iff u c rfl, ← marked_iff h]
  have fwd : ∀ x : Ctx, x.syn = uSyn u.groups u.syntax → x.st = uSt u.groups u.syntax u.static →
      x.opts = CheckOptions.ofCompile u.compileOptions → x.c = c →
      x.frags = fragOccs (uSt u.groups u.syntax u.static) c → ∀ sp,
      diag .declaration_tag_no_legacy_mode sp ∈ x.base →
      isUnmarked (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static)
        (CheckOptions.ofCompile u.compileOptions) c = false ∧ ∃ t, DeclarationTagIn u c t := by
    intro x h1 h2 h3 h4 h5 sp hd
    rw [base_mode _ rfl (by decide) (by decide)] at hd
    cases hx : x.mode with
    | runes => exact absurd hd (checkMode_props x hx sp).2.2.2
    | legacy =>
      rw [checkMode_legacy _ hx, h1, h2, h3, h4, h5] at hd
      obtain ⟨hu, f, hf, hr, _⟩ := hd
      obtain ⟨v, hv, t, ht, _⟩ := declaration_frags _ _ f hr hf
      exact ⟨hu, t, v, hv, ht⟩
  constructor
  · rintro ⟨sp, h1 | ⟨r, _, h1, _⟩⟩
    · exact fwd (u.ctx c) rfl rfl rfl rfl rfl sp h1
    · exact fwd ((u.ctx c).withRef r) rfl rfl rfl rfl rfl sp h1
  · rintro ⟨hu, t, v, hv, ht⟩
    refine ⟨t.declaration.span, .inl ?_⟩
    rw [base_mode _ rfl (by decide) (by decide), checkMode_legacy _ hm]
    refine ⟨hu, ⟨t.declaration, v.env, .template, .declaration, v.ancestors⟩, ?_, rfl, rfl⟩
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨v, hv,
      List.mem_flatMap.mpr ⟨_, ht, List.mem_singleton.mpr rfl⟩⟩)

/-- In runes mode the code is not reported (mode.unmarked.declaration-tag). -/
theorem declaration_tag_runes {u : UInput} {c : Component} (hm : modeOf u c = .runes) :
    ¬Reported u c .declaration_tag_no_legacy_mode := by
  rw [reported_iff u c rfl]
  rintro ⟨sp, h | ⟨r, _, h, _⟩⟩
  · rw [base_mode _ rfl (by decide) (by decide)] at h
    exact (checkMode_props _ hm sp).2.2.2 h
  · rw [base_mode _ rfl (by decide) (by decide)] at h
    exact (checkMode_props _ (withRef_mode_runes hm r) sp).2.2.2 h

/-! ## `await` at the top level of the scripts (sec-script-content) -/

/-- The statement `it` of the instance script contains an `await` expression or a `for await`
    statement outside every function (source.tla.instance-experimental, source.tla.for-await), in
    one of its syntax trees. -/
def TopAwait (gs : List PlacedGroup) (it : TopLevelItem) : Prop :=
  ∃ r ∈ treesAt gs (fragOccs.itemCode it), ∃ sp, AwaitIn r sp ∨ ForAwaitIn r sp

/-- A statement at the top level of the instance script contains an `await` expression or a
    `for await` statement outside every function (source.tla.instance-experimental,
    source.tla.for-await). -/
def InstanceAwait (u : UInput) (c : Component) : Prop :=
  ∃ it ∈ itemsOf (instanceScript c), TopAwait u.groups it

/-- A function binding (`bind:x={get, set}`) has an arrow function whose body contains an `await`
    outside nested functions (async.enable.runes-only, bind.early.await). -/
def BindAwait (x : Ctx) : Prop :=
  ∃ b ∈ x.binds, ∃ e, (b.d.value.bind (·.singleExpression?)) = some e ∧
    ∃ ops, x.syn.shape (eraseTs x.syn e) = .sequence ops ∧
      ∃ o ∈ ops, x.st.arrowBodyAwait (x.arrowOperand o) = true

/-- An expression of the template contains an `await` outside nested functions. The patterns of the
    template (each, then, catch and const patterns, snippet parameters) are left out: an await in one
    is not suspending (sec-issuspendingawait step 2.a, async.enable.required-template). -/
def TemplateAwait (gs : List PlacedGroup) (st : JsStatic) (c : Component) : Prop :=
  ∃ f ∈ fragOccs st c, f.place = .template ∧ (f.role != .pattern) = true ∧
    ∃ r ∈ treesAt gs f.js, ∃ sp, AwaitIn r sp

/-- The places of an `await` that the two codes are about (sec-async-enabling-early-errors): the top
    level of the instance script, an expression of the template, a function binding. The module
    script is none of them (source.tla.module-script), and neither is the body of a function
    (source.tla.for-await). -/
def AwaitPlaces (u : UInput) (c : Component) : Prop :=
  InstanceAwait u c ∨ TemplateAwait u.groups (uSt u.groups u.syntax u.static) c ∨ BindAwait (u.ctx c)

theorem item_frag (st : JsStatic) {c : Component} {it : TopLevelItem}
    (h : it ∈ itemsOf (instanceScript c)) :
    (⟨fragOccs.itemCode it, instanceEnv st c, .instanceScript, .statement, []⟩ : FragOcc) ∈
      fragOccs st c :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨it, h, rfl⟩))

theorem topAwait_iff {u : UInput} {c : Component} (h : Ready u.groups u.syntax u.static c)
    (h2 : ForReady u.groups u.syntax u.static c) {it : TopLevelItem}
    (hit : it ∈ itemsOf (instanceScript c)) :
    ((uSyn u.groups u.syntax).topLevelAwait (fragOccs.itemCode it) ||
      (uSt u.groups u.syntax u.static).forAwait (fragOccs.itemCode it)) = true ↔
        TopAwait u.groups it := by
  have hf := item_frag (uSt u.groups u.syntax u.static) hit
  rw [Bool.or_eq_true, topLevelAwait_iff h.legal (h.frag hf), forAwait_iff h h2 hf]
  unfold TopAwait
  constructor
  · rintro (⟨r, hr, sp, ha⟩ | ⟨r, hr, sp, ha⟩)
    · exact ⟨r, hr, sp, .inl ha⟩
    · exact ⟨r, hr, sp, .inr ha⟩
  · rintro ⟨r, hr, sp, ha | ha⟩
    · exact .inl ⟨r, hr, sp, ha⟩
    · exact .inr ⟨r, hr, sp, ha⟩

/-- The spans that `checkAwait` collects: those of the statements of the instance script, of the
    template expressions, and of the function bindings with an `await`. -/
def awaitSpans (x : Ctx) : List Span :=
  x.instItems.filterMap (fun it =>
    let code := fragOccs.itemCode it
    if x.syn.topLevelAwait code || x.st.forAwait code then some code.span else none) ++
  (x.frags.filter (fun f => f.place == .template && f.role != .pattern &&
    x.syn.topLevelAwait f.js)).map (·.js.span) ++
  x.binds.filterMap (fun b =>
    (b.d.value.bind (·.singleExpression?)).bind (fun e =>
      match x.syn.shape (eraseTs x.syn e) with
      | .sequence ops =>
        if ops.any (fun o => x.st.arrowBodyAwait (x.arrowOperand o)) then some e.span else none
      | _ => none))

theorem checkAwait_off {x : Ctx} (h : x.opts.experimentalAsync = false) :
    x.checkAwait = (awaitSpans x).map (diag .experimental_async) := by
  unfold Ctx.checkAwait awaitSpans
  simp only [h, Bool.not_false, ↓reduceIte]
  rfl

theorem checkAwait_legacy {x : Ctx} (h : x.opts.experimentalAsync = true) (sp : Span) :
    diag .legacy_await_invalid sp ∈ x.checkAwait ↔
      x.mode = .legacy ∧ sp ∈ (awaitSpans x).take 1 := by
  unfold Ctx.checkAwait
  simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [List.append_assoc, List.mem_append]
  constructor
  · rintro (h | h)
    · split at h
      · rename_i hm
        obtain ⟨s, hs, he⟩ := List.mem_map.mp h
        cases he
        refine ⟨?_, hs⟩
        cases hx : x.mode with
        | legacy => rfl
        | runes => rw [hx] at hm; cases hm
      · cases h
    · exfalso
      rcases List.mem_append.mp h with h | h
      · obtain ⟨f, _, h⟩ := List.mem_filterMap.mp h
        split at h <;> cases h
      · obtain ⟨_, _, h⟩ := List.mem_map.mp h; cases h
  · rintro ⟨hm, hs⟩
    left
    rw [hm]
    exact List.mem_map.mpr ⟨sp, hs, rfl⟩

/-- The spans exist exactly for the places of `AwaitPlaces` (source.tla.instance-experimental,
    source.tla.for-await, source.tla.module-script). -/
theorem awaitSpans_iff {u : UInput} {c : Component} (h : Ready u.groups u.syntax u.static c)
    (h2 : ForReady u.groups u.syntax u.static c) :
    (∃ sp, sp ∈ awaitSpans (u.ctx c)) ↔ AwaitPlaces u c := by
  unfold awaitSpans AwaitPlaces
  constructor
  · rintro ⟨sp, hs⟩
    rcases List.mem_append.mp hs with hs | hs
    · rcases List.mem_append.mp hs with hs | hs
      · obtain ⟨it, hit, hi⟩ := List.mem_filterMap.mp hs
        dsimp only at hi
        split at hi
        · rename_i ha
          exact .inl ⟨it, hit, (topAwait_iff h h2 hit).mp ha⟩
        · cases hi
      · obtain ⟨f, hf, _⟩ := List.mem_map.mp hs
        obtain ⟨hf, hp⟩ := List.mem_filter.mp hf
        simp only [Bool.and_eq_true, beq_iff_eq] at hp
        exact .inr (.inl ⟨f, hf, hp.1.1, hp.1.2, (topLevelAwait_iff h.legal (h.frag hf)).mp hp.2⟩)
    · obtain ⟨b, hb, he⟩ := List.mem_filterMap.mp hs
      cases hv : b.d.value.bind (·.singleExpression?) with
      | none => rw [hv] at he; cases he
      | some e =>
        rw [hv] at he
        simp only [Option.bind_some] at he
        split at he
        · rename_i ops hsh
          split at he
          · rename_i ha
            obtain ⟨o, ho, ha⟩ := List.any_eq_true.mp ha
            exact .inr (.inr ⟨b, hb, e, hv, ops, hsh, o, ho, ha⟩)
          · cases he
        · cases he
  · rintro (⟨it, hit, ha⟩ | ⟨f, hf, hp, hr, ha⟩ | ⟨b, hb, e, hv, ops, hsh, o, ho, ha⟩)
    · refine ⟨(fragOccs.itemCode it).span, List.mem_append_left _ (List.mem_append_left _
        (List.mem_filterMap.mpr ⟨it, hit, ?_⟩))⟩
      exact ite_eq_left ((topAwait_iff h h2 hit).mpr ha)
    · refine ⟨f.js.span, List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hf, ?_⟩, rfl⟩))⟩
      simp only [Bool.and_eq_true, beq_iff_eq]
      exact ⟨⟨hp, hr⟩, (topLevelAwait_iff h.legal (h.frag hf)).mpr ha⟩
    · refine ⟨e.span, List.mem_append_right _ (List.mem_filterMap.mpr ⟨b, hb, ?_⟩)⟩
      rw [hv]
      simp only [Option.bind_some, hsh]
      exact ite_eq_left (List.any_eq_true.mpr ⟨o, ho, ha⟩)

/-- What `legacy_await_invalid` and `checkMode` have in common: the code comes from `checkAwait`. -/
theorem base_legacyAwait (x : Ctx) (sp : Span) :
    diag .legacy_await_invalid sp ∈ x.base ↔ diag .legacy_await_invalid sp ∈ x.checkAwait := by
  rw [mem_base_iff x _ rfl]
  constructor
  · rintro (h | h | h)
    · exfalso
      cases hm : x.mode with
      | legacy =>
        obtain ⟨_, _, _, _, h⟩ := (checkMode_legacy x hm _).mp h
        cases congrArg Diagnostic.code h
      | runes =>
        have hr : x.runes = true := by unfold Ctx.runes; rw [hm]; rfl
        unfold Ctx.checkMode at h
        simp only [hr, ↓reduceIte, List.mem_append, List.mem_filterMap] at h
        rcases h with ⟨r, _, h⟩ | ⟨it, _, h⟩
        · split at h
          · cases h
          · split at h <;> cases h
        · split at h <;> cases h
    · exact h
    · cases (checkRunes_watched x h rfl).1
  · exact fun h => .inr (.inl h)

/-- **`await` in legacy mode** (source.tla.instance-legacy, source.tla.instance-allowed,
    source.tla.for-await, source.tla.module-script): with `experimental.async` the full check
    reports `legacy_await_invalid` exactly when the component is in legacy mode and there is an
    `await` in one of the places of `AwaitPlaces`. -/
theorem legacy_await_iff {u : UInput} {c : Component} (h : Ready u.groups u.syntax u.static c)
    (h2 : ForReady u.groups u.syntax u.static c) (ha : asyncOn u = true) :
    Reported u c .legacy_await_invalid ↔ modeOf u c = .legacy ∧ AwaitPlaces u c := by
  rw [reported_iff u c rfl, ← awaitSpans_iff h h2]
  constructor
  · rintro ⟨sp, h1 | ⟨r, _, h1, _⟩⟩
    · rw [base_legacyAwait, checkAwait_legacy ha] at h1
      exact ⟨h1.1, sp, List.mem_of_mem_take h1.2⟩
    · rw [base_legacyAwait, checkAwait_legacy (x := (u.ctx c).withRef r) ha] at h1
      refine ⟨?_, sp, List.mem_of_mem_take h1.2⟩
      cases hm : modeOf u c with
      | legacy => rfl
      | runes => rw [withRef_mode_runes hm r] at h1; cases h1.1
  · rintro ⟨hm, sp, hs⟩
    cases hl : awaitSpans (u.ctx c) with
    | nil => rw [hl] at hs; cases hs
    | cons a l =>
      refine ⟨a, .inl ?_⟩
      rw [base_legacyAwait, checkAwait_legacy ha, hl]
      exact ⟨hm, List.mem_cons_self⟩

/-- **`await` without `experimental.async`** (source.tla.instance-experimental, source.tla.for-await):
    when the option is not `true`, an `await` in one of the places of `AwaitPlaces`, a `for await`
    statement included, is reported with `experimental_async`, in either mode. -/
theorem await_experimental {u : UInput} {c : Component} (h : Ready u.groups u.syntax u.static c)
    (h2 : ForReady u.groups u.syntax u.static c) (ha : asyncOn u = false) (hp : AwaitPlaces u c) :
    Reported u c .experimental_async := by
  obtain ⟨sp, hs⟩ := (awaitSpans_iff h h2).mpr hp
  rw [reported_iff u c rfl]
  refine ⟨sp, .inl ?_⟩
  rw [mem_base_iff _ _ rfl, checkAwait_off ha]
  exact .inr (.inl (List.mem_map.mpr ⟨sp, hs, rfl⟩))

/-- **`await` at the top level of the instance script, without the option**
    (source.tla.instance-experimental): an `await` expression or a `for await` statement that no
    function contains, anywhere in a syntax tree of a statement `it` of the instance script, gives
    `experimental_async` at the span of that statement, in either mode. -/
theorem instance_experimental {u : UInput} {c : Component}
    (h : Ready u.groups u.syntax u.static c) (h2 : ForReady u.groups u.syntax u.static c)
    (ha : asyncOn u = false) {it : TopLevelItem} (hit : it ∈ itemsOf (instanceScript c))
    (ht : TopAwait u.groups it) :
    (⟨.base .experimental_async, (fragOccs.itemCode it).span⟩ : UDiag) ∈ checkUnifiedFull u c := by
  rw [mem_unified_iff u c _ _ rfl, mem_check_iff _ _ _ _ _ rfl]
  refine .inl ((mem_base_iff _ _ rfl).mpr (.inr (.inl ?_)))
  change _ ∈ (u.ctx c).checkAwait
  rw [checkAwait_off ha]
  refine List.mem_map.mpr ⟨_, List.mem_append_left _ (List.mem_append_left _
    (List.mem_filterMap.mpr ⟨it, hit, ?_⟩)), rfl⟩
  exact ite_eq_left ((topAwait_iff h h2 hit).mpr ht)

/-- **When `experimental_async` is reported** (source.tla.instance-allowed, source.tla.for-await,
    source.tla.module-script): only when the option is not `true` and there is an `await` in one of
    the places of `AwaitPlaces` or in an argument of a rune call (`$derived(await e)`, which is an
    error in the module script too, async.enable.required-derived). -/
theorem experimental_only {u : UInput} {c : Component} (h : Ready u.groups u.syntax u.static c)
    (h2 : ForReady u.groups u.syntax u.static c) (hr : Reported u c .experimental_async) :
    asyncOn u = false ∧ (AwaitPlaces u c ∨
      (∃ sp, RuneArgAwait (u.ctx c) sp) ∨ ∃ r ∈ (u.ctx c).classRefs, ∃ sp,
        RuneArgAwait ((u.ctx c).withRef r) sp) := by
  rw [reported_iff u c rfl] at hr
  have key : ∀ (x : Ctx) (sp : Span), awaitSpans x = awaitSpans (u.ctx c) →
      x.opts = (u.ctx c).opts → diag .experimental_async sp ∈ x.base →
      asyncOn u = false ∧ (AwaitPlaces u c ∨ RuneArgAwait x sp) := by
    intro x sp hx ho hd
    rw [mem_base_iff x _ rfl] at hd
    rcases hd with hd | hd | hd
    · exfalso
      cases hm : x.mode with
      | legacy =>
        obtain ⟨_, _, _, _, h⟩ := (checkMode_legacy x hm _).mp hd
        cases congrArg Diagnostic.code h
      | runes =>
        have hr : x.runes = true := by unfold Ctx.runes; rw [hm]; rfl
        unfold Ctx.checkMode at hd
        simp only [hr, ↓reduceIte, List.mem_append, List.mem_filterMap] at hd
        rcases hd with ⟨r, _, h⟩ | ⟨it, _, h⟩
        · split at h
          · cases h
          · split at h <;> cases h
        · split at h <;> cases h
    · cases ha : x.opts.experimentalAsync with
      | false =>
        rw [checkAwait_off ha] at hd
        obtain ⟨s, hs, _⟩ := List.mem_map.mp hd
        rw [hx] at hs
        exact ⟨by rw [ho] at ha; exact ha, .inl ((awaitSpans_iff h h2).mp ⟨s, hs⟩)⟩
      | true =>
        exfalso
        unfold Ctx.checkAwait at hd
        simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hd
        rcases List.mem_append.mp hd with hd | hd
        · rcases List.mem_append.mp hd with hd | hd
          · split at hd
            · obtain ⟨_, _, h⟩ := List.mem_map.mp hd; cases h
            · cases hd
          · obtain ⟨f, _, h⟩ := List.mem_filterMap.mp hd
            split at h <;> cases h
        · obtain ⟨_, _, h⟩ := List.mem_map.mp hd; cases h
    · obtain ⟨_, ha, hd⟩ := checkRunes_watched x hd rfl
      exact ⟨by rw [ho] at ha; exact ha, .inr hd⟩
  obtain ⟨sp, h1 | ⟨r, hr, h1, _⟩⟩ := hr
  · obtain ⟨ha, hp | hp⟩ := key _ sp rfl rfl h1
    · exact ⟨ha, .inl hp⟩
    · exact ⟨ha, .inr (.inl ⟨sp, hp⟩)⟩
  · obtain ⟨ha, hp | hp⟩ := key ((u.ctx c).withRef r) sp rfl rfl h1
    · exact ⟨ha, .inl hp⟩
    · exact ⟨ha, .inr (.inr ⟨r, hr, sp, hp⟩)⟩

/-- **`await` in the instance script of a component in runes mode** (source.tla.instance-allowed): with
    `experimental.async`, neither code of `await` is reported for a component in runes mode,
    whatever `await`s it contains. -/
theorem tla_allowed {u : UInput} {c : Component} (h : Ready u.groups u.syntax u.static c)
    (h2 : ForReady u.groups u.syntax u.static c) (ha : asyncOn u = true)
    (hm : modeOf u c = .runes) :
    ¬Reported u c .experimental_async ∧ ¬Reported u c .legacy_await_invalid := by
  constructor
  · intro hr
    rw [(experimental_only h h2 hr).1] at ha; cases ha
  · intro hr
    rw [((legacy_await_iff h h2 ha).mp hr).1] at hm; cases hm

/-- **`await` in legacy mode is an error with the option too** (source.tla.instance-legacy), on a
    statement of the instance script. -/
theorem instance_legacy {u : UInput} {c : Component} (h : Ready u.groups u.syntax u.static c)
    (h2 : ForReady u.groups u.syntax u.static c) (ha : asyncOn u = true)
    (hm : modeOf u c = .legacy) (hi : InstanceAwait u c) : Reported u c .legacy_await_invalid :=
  (legacy_await_iff h h2 ha).mpr ⟨hm, .inl hi⟩

/-- **`await` in the module script and in functions** (source.tla.module-script, source.tla.for-await):
    when no statement of the instance script, no expression of the template, no function binding
    and no argument of a rune has an `await` outside functions, neither code is reported, in
    either mode and with or without the option. The hypotheses do not mention the module script:
    whatever `await` expressions and `for await` statements are in it, at its top level or not,
    they are accepted. -/
theorem module_await_accepted {u : UInput} {c : Component}
    (h : Ready u.groups u.syntax u.static c) (h2 : ForReady u.groups u.syntax u.static c)
    (hp : ¬AwaitPlaces u c) (hr : ∀ sp, ¬RuneArgAwait (u.ctx c) sp)
    (hc : ∀ r ∈ (u.ctx c).classRefs, ∀ sp, ¬RuneArgAwait ((u.ctx c).withRef r) sp) :
    ¬Reported u c .experimental_async ∧ ¬Reported u c .legacy_await_invalid := by
  constructor
  · intro he
    rcases (experimental_only h h2 he).2 with h3 | ⟨sp, h3⟩ | ⟨r, hr', sp, h3⟩
    · exact hp h3
    · exact hr sp h3
    · exact hc r hr' sp h3
  · intro he
    cases ha : asyncOn u with
    | true => exact hp ((legacy_await_iff h h2 ha).mp he).2
    | false =>
      rw [reported_iff u c rfl] at he
      obtain ⟨sp, h1 | ⟨r, _, h1, _⟩⟩ := he
      · rw [base_legacyAwait, checkAwait_off ha] at h1
        obtain ⟨_, _, h1⟩ := List.mem_map.mp h1; cases h1
      · rw [base_legacyAwait, checkAwait_off (x := (u.ctx c).withRef r) ha] at h1
        obtain ⟨_, _, h1⟩ := List.mem_map.mp h1; cases h1

/-- A `for await` statement inside a function is not one of a tree (source.tla.for-await). -/
theorem forAwaitIn_func (k : FnKind) (n : List Ident) (ps body : List Es) (b : Bool) (s sp : Span) :
    ¬ForAwaitIn (.func k n ps body b s) sp := by
  intro h
  cases h with
  | child hf _ _ => cases hf

/-- An `await` expression inside a function is not one of a tree (source.tla.for-await,
    sec-containstoplevelawait). -/
theorem awaitIn_func (k : FnKind) (n : List Ident) (ps body : List Es) (b : Bool) (s sp : Span) :
    ¬AwaitIn (.func k n ps body b s) sp := by
  intro h
  cases h with
  | child hf _ _ => cases hf

end SvelteStatic.Pkg01SourceText02
