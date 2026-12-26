/-
  Annex D.3 (SvelteStatic), package 01-source-text-06: the order of the checks of one `script` element
  (source.script.attribute-check-order), its warnings (sec-component-structure-warnings) and the
  `svelte-ignore` comment before it (sec-script-svelte-ignore).
-/
import SvelteStatic.Pkg01SourceText06Reqs

namespace SvelteStatic.Pkg01SourceText06

open SvelteCore SvelteStatic.Unified SvelteStatic.Pkg02Markup05
open SvelteStatic.Pkg91AnnexBLegacy02 (FragAt Trivia)
open SvelteStatic.Pkg16SpecialElements01 (subFragments)

variable (u : UInput) (js : JsFacts) (c : Component)

/-! ## The order of the checks (source.script.attribute-check-order) -/

/-- An attribute of a top-level `script` start tag fails the check with the code (the three clauses
    source.script.reserved-attribute, source.script.module-value and source.script.context-value). -/
inductive Fails (a : StaticAttribute) : XCode → Prop
  | reserved : a.name ∈ ["server", "client", "worker", "test", "default"] → Fails a .script_reserved_attribute
  | moduleValue : a.name = "module" → a.value ≠ none → Fails a .script_invalid_attribute_value
  | contextValue : a.name = "context" → a.value ≠ some "module" → Fails a .script_invalid_context

/-- An attribute fails at most one of the three checks: each is about other names. So the order of the
    three checks of one attribute cannot be observed, and only the order of the attributes counts. -/
theorem Fails.unique {a : StaticAttribute} {k k' : XCode} (h : Fails a k) (h' : Fails a k') : k = k' := by
  cases h with
  | reserved hn => cases h' with
    | reserved => rfl
    | moduleValue h1 => rw [h1] at hn; exact absurd hn (by decide)
    | contextValue h1 => rw [h1] at hn; exact absurd hn (by decide)
  | moduleValue h1 => cases h' with
    | reserved hn => rw [h1] at hn; exact absurd hn (by decide)
    | moduleValue => rfl
    | contextValue h2 => rw [h1] at h2; exact absurd h2 (by decide)
  | contextValue h1 => cases h' with
    | reserved hn => rw [h1] at hn; exact absurd hn (by decide)
    | moduleValue h2 => rw [h1] at h2; exact absurd h2 (by decide)
    | contextValue => rfl

/-- The error of a `script` start tag with the attributes `as`: the attribute `a` fails the check `k`,
    and no attribute before it fails any check. -/
def FirstError (as : List StaticAttribute) (k : XCode) (sp : Span) : Prop :=
  ∃ l a r, as = l ++ a :: r ∧ a.span = sp ∧ Fails a k ∧ ∀ b ∈ l, ∀ k', ¬ Fails b k'

/-- The three codes of the attributes of a `script` start tag. -/
def isTagCode : UCode → Bool
  | .ext .script_reserved_attribute | .ext .script_invalid_attribute_value | .ext .script_invalid_context => true
  | _ => false

/-- The error of the attributes of the scripts that the compiler reports: the first one of the check.
    `check-scripts` runs it. -/
def tagError (l : List UDiag) : Option UDiag := l.find? (fun d => isTagCode d.code)

/-- The errors of one attribute in `structureErrors`. -/
def attrErrors (a : StaticAttribute) : List XDiagnostic :=
  (if a.name == "module" && a.value.isSome then [xdiag .script_invalid_attribute_value a.span] else []) ++
    (if a.name == "context" && a.value != some "module" then [xdiag .script_invalid_context a.span] else []) ++
    (if ["server", "client", "worker", "test", "default"].contains a.name then
      [xdiag .script_reserved_attribute a.span] else [])

theorem mem_attrErrors (a : StaticAttribute) (d : XDiagnostic) :
    d ∈ attrErrors a ↔ ∃ k, Fails a k ∧ d = xdiag k a.span := by
  have ite1 : ∀ (b : Bool) (x : XDiagnostic), d ∈ (if b = true then [x] else []) ↔ b = true ∧ d = x := by
    intro b x; cases b <;> simp
  unfold attrErrors
  rw [List.mem_append, List.mem_append, ite1, ite1, ite1]
  constructor
  · rintro ((⟨h, rfl⟩ | ⟨h, rfl⟩) | ⟨h, rfl⟩)
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨_, .moduleValue h.1 (by intro h0; rw [h0] at h; cases h.2), rfl⟩
    · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
      exact ⟨_, .contextValue h.1 h.2, rfl⟩
    · exact ⟨_, .reserved (List.contains_iff_mem.mp h), rfl⟩
  · rintro ⟨k, h, rfl⟩
    cases h with
    | reserved h => exact .inr ⟨List.contains_iff_mem.mpr h, rfl⟩
    | moduleValue h h' =>
      refine .inl (.inl ⟨?_, rfl⟩)
      rw [Bool.and_eq_true, beq_iff_eq]
      exact ⟨h, by cases hv : a.value with | none => exact absurd hv h' | some => rfl⟩
    | contextValue h h' =>
      refine .inl (.inr ⟨?_, rfl⟩)
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne]; exact ⟨h, h'⟩

theorem fails_code {a : StaticAttribute} {k : XCode} (h : Fails a k) : isTagCode (.ext k) = true := by
  cases h <;> rfl

/-- The first of the errors of a list of attributes. -/
theorem find_attrs (rest : List XDiagnostic) (k : XCode) (sp : Span) : ∀ as : List StaticAttribute,
    (∃ a ∈ as, ∃ k, Fails a k) →
    ((((as.flatMap attrErrors) ++ rest).map UDiag.ofX).find? (fun d => isTagCode d.code) = some (at_ k sp) ↔
      FirstError as k sp)
  | [], h => by obtain ⟨_, h, _⟩ := h; cases h
  | a :: as, h => by
    rw [List.flatMap_cons, List.append_assoc]
    by_cases ha : ∃ k, Fails a k
    · obtain ⟨k', hk⟩ := ha
      have hm := (mem_attrErrors a _).mpr ⟨k', hk, rfl⟩
      cases hl : attrErrors a with
      | nil => rw [hl] at hm; cases hm
      | cons d ds =>
        obtain ⟨k'', hk'', hd⟩ := (mem_attrErrors a d).mp (hl ▸ List.mem_cons_self)
        cases hk.unique hk''
        subst hd
        rw [List.cons_append, List.map_cons, List.find?_cons_of_pos (by exact fails_code hk)]
        constructor
        · intro h
          have h1 : k' = k := by injection congrArg UDiag.code (Option.some.inj h)
          have h2 : a.span = sp := congrArg UDiag.span (Option.some.inj h)
          subst h1; subst h2
          exact ⟨[], a, as, rfl, rfl, hk, by simp⟩
        · rintro ⟨l, b, r, he, hs, hb, hl⟩
          cases l with
          | nil =>
            obtain ⟨rfl, rfl⟩ := List.cons.inj he
            cases hk.unique hb; subst hs; rfl
          | cons x l =>
            obtain ⟨rfl, _⟩ := List.cons.inj he
            exact absurd hk (hl a List.mem_cons_self k')
    · have hnil : attrErrors a = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro d hd
        obtain ⟨k, hk, _⟩ := (mem_attrErrors a d).mp hd
        exact ha ⟨k, hk⟩
      have h' : ∃ a ∈ as, ∃ k, Fails a k := by
        obtain ⟨b, hb, hf⟩ := h
        rcases List.mem_cons.mp hb with rfl | hb
        · exact absurd hf ha
        · exact ⟨b, hb, hf⟩
      rw [hnil, List.nil_append, find_attrs rest k sp as h']
      constructor
      · rintro ⟨l, b, r, rfl, hs, hb, hl⟩
        refine ⟨a :: l, b, r, rfl, hs, hb, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact fun k hk => ha ⟨k, hk⟩
        · exact hl x hx
      · rintro ⟨l, b, r, he, hs, hb, hl⟩
        cases l with
        | nil => obtain ⟨rfl, _⟩ := List.cons.inj he; exact absurd ⟨k, hb⟩ ha
        | cons x l =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj he
          exact ⟨l, b, r, rfl, hs, hb, fun x hx => hl x (List.mem_cons_of_mem _ hx)⟩

/-- **source.script.attribute-check-order**: for a `script` element `s` with an attribute that fails a
    check, and no failing attribute in an earlier script, the reported error is `k` at `sp` exactly when
    `k` is the check that the first failing attribute of `s` fails (in attribute order, `FirstError`),
    whatever the attributes after it are. -/
theorem attribute_check_order {l r : List Script} {s : Script} (hs : c.scripts = l ++ s :: r)
    (hl : ∀ s' ∈ l, ∀ a ∈ s'.attributes, ∀ k, ¬ Fails a k) (hf : ∃ a ∈ s.attributes, ∃ k, Fails a k)
    (k : XCode) (sp : Span) :
    tagError (checkIgnores u js c) = some (at_ k sp) ↔ FirstError s.attributes k sp := by
  have h1 : tagError (checkIgnores u js c) = tagError ((structureErrors c).map UDiag.ofX) := by
    rw [← structure_checkIgnores u js c]
    unfold tagError pick
    rw [List.find?_filter]
    refine congrArg (List.find? · _) (funext fun d => ?_)
    obtain ⟨dc, ds⟩ := d
    cases dc <;> first
      | rfl
      | (rename_i x; cases hx : isTagCode (.ext x)
         · simp
         · have : x = .script_reserved_attribute ∨ x = .script_invalid_attribute_value ∨ x = .script_invalid_context := by
             unfold isTagCode at hx; split at hx <;> simp_all
           rcases this with rfl | rfl | rfl <;> simp [isStructure, structureCodes])
  have h2 : ∀ (l : List XDiagnostic) (l' : List UDiag), (∀ d ∈ l, isTagCode (UDiag.ofX d).code = false) →
      tagError (l.map UDiag.ofX ++ l') = tagError l' := by
    intro l l' h
    unfold tagError
    rw [List.find?_append, List.find?_eq_none.mpr, Option.none_or]
    intro d hd
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
    rw [h e he]; exact Bool.false_ne_true
  have h3 : l.flatMap (fun s' => s'.attributes.flatMap attrErrors) = [] := by
    refine List.flatMap_eq_nil_iff.mpr (fun s' hs' => List.flatMap_eq_nil_iff.mpr (fun a ha => ?_))
    rw [List.eq_nil_iff_forall_not_mem]
    intro d hd
    obtain ⟨k, hk, _⟩ := (mem_attrErrors a d).mp hd
    exact hl s' hs' a ha k hk
  have h4 : structureErrors c = ((c.scripts.filter (!scriptIsModule ·)).drop 1 ++
      (c.scripts.filter scriptIsModule).drop 1).map (fun s => xdiag .script_duplicate s.span) ++
      (s.attributes.flatMap attrErrors ++ (r.flatMap (fun s' => s'.attributes.flatMap attrErrors) ++
        (c.styles.drop 1).map (fun s => xdiag .style_duplicate s.span))) := by
    show _ ++ c.scripts.flatMap (fun s' => s'.attributes.flatMap attrErrors) ++ _ = _
    rw [List.append_assoc, hs, List.flatMap_append, h3, List.nil_append, List.flatMap_cons, List.append_assoc]
  rw [h1, h4, List.map_append, h2 _ _ (by
    intro d hd; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hd; rfl)]
  exact find_attrs _ k sp s.attributes hf

/-! ## The warnings of the start tag -/

/-- **source.script.unknown-attribute**: the `script_unknown_attribute` warnings are, one for one and in
    order, the attributes of the top-level `script` elements whose name is not `context`, `generics`,
    `lang` or `module` and is not reserved, unless the `warningFilter` option leaves the code out. -/
theorem script_unknown_attribute : only (.base .script_unknown_attribute) (checkIgnores u js c) =
    if "script_unknown_attribute" ∈ u.filtered then [] else
      ((c.scripts.flatMap (·.attributes)).filter (fun a => a.name ∉ ["context", "generics", "lang", "module"] ∧
        a.name ∉ ["server", "client", "worker", "test", "default"])).map
          (fun a => ⟨.base .script_unknown_attribute, a.span⟩) := by
  rw [only_base u js c rfl]
  by_cases hf : "script_unknown_attribute" ∈ u.filtered
  · rw [ite_eq_left hf]; exact ite_eq_left (List.contains_iff_mem.mpr hf)
  rw [ite_eq_right hf, ite_eq_right (show ¬ u.filtered.contains (Code.script_unknown_attribute).name = true from
    fun h => hf (List.contains_iff_mem.mp h)), List.filter_eq_self.mpr]
  · unfold tagWarnings
    rw [List.filter_append, append_of_nil (List.filter_eq_nil_iff.mpr ?_), List.filter_eq_self.mpr]
    · rw [List.filter_flatMap, List.map_flatMap, List.map_flatMap]
      refine congrArg (List.flatMap · _) (funext fun s => ?_)
      induction s.attributes with
      | nil => rfl
      | cons a as ih =>
        rw [List.filterMap_cons, List.filter_cons]
        by_cases ha : a.name ∈ ["context", "generics", "lang", "module", "server", "client", "worker", "test", "default"]
        · rw [ite_eq_left (List.contains_iff_mem.mpr ha)]
          rw [ite_eq_right (by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢; simp; grind)]
          exact ih
        · rw [ite_eq_right (fun h => ha (List.contains_iff_mem.mp h))]
          rw [ite_eq_left (by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢; simp; grind)]
          simp only [List.map_cons, ih]; rfl
    · intro d hd
      obtain ⟨_, _, hd⟩ := List.mem_flatMap.mp hd
      obtain ⟨_, _, hd⟩ := List.mem_filterMap.mp hd
      split at hd
      · cases hd
      · cases hd; rfl
    · intro d hd
      split at hd
      · obtain ⟨_, _, hd⟩ := List.mem_flatMap.mp hd
        obtain ⟨_, _, hd⟩ := List.mem_filterMap.mp hd
        split at hd
        · cases hd; simp [diag]
        · cases hd
      · cases hd
  · intro d hd
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
    have he : e.code = .script_unknown_attribute := by simpa using (List.mem_filter.mp he).2
    unfold keptB
    rw [show (UDiag.ofBase e).code = .base e.code from rfl, he]
    simp [parseCode]

/-- **source.script.svelte-ignore-parse**: the warnings for the start tags of the scripts depend on the
    `script` elements only: with any other comments (or any other template, before or after the script)
    and any JavaScript comments, the same ones are reported. So no comment suppresses them. -/
theorem svelte_ignore_parse (js' : JsFacts) (c' : Component) (h : c'.scripts = c.scripts) :
    only (.base .script_unknown_attribute) (checkIgnores u js' c') =
      only (.base .script_unknown_attribute) (checkIgnores u js c) := by
  rw [script_unknown_attribute, script_unknown_attribute, h]

/-- `sp` lies in no top-level node of the template, and in no node of the JavaScript. The attributes of
    the `script` start tags of a component that comes from a source text lie there; `check-scripts`
    evaluates it (`outsideB`). -/
def Outside (js : JsFacts) (c : Component) (sp : Span) : Prop :=
  (∀ n ∈ c.fragment, ¬ Within sp (nodeSpan n)) ∧ (∀ n ∈ js.targets, ¬ Within sp n) ∧
    ∀ s ∈ c.scripts, ¬ Within sp s.content.span

/-- `Outside`, decided. -/
def outsideB (js : JsFacts) (c : Component) (sp : Span) : Bool :=
  c.fragment.all (fun n => !(nodeSpan n).contains sp) && js.targets.all (fun n => !n.contains sp) &&
    c.scripts.all (fun s => !s.content.span.contains sp)

theorem outsideB_iff (sp : Span) : outsideB js c sp = true ↔ Outside js c sp := by
  have h : ∀ a b : Span, (!a.contains b) = true ↔ ¬ Within b a := by
    intro a b; rw [← contains_iff]; cases a.contains b <;> simp
  simp only [outsideB, Outside, Bool.and_eq_true, List.all_eq_true, h, and_assoc]

/-- A position in no top-level node of the template is in no node of the template. -/
theorem no_template {sp : Span} (hn : SpansNested c) (h : ∀ n ∈ c.fragment, ¬ Within sp (nodeSpan n))
    (runes : Bool) (code : String) : ¬ NodeIgnored c runes code sp ∧ ¬ TextIgnored c runes code sp := by
  have key : ∀ up ns, FragAt c up ns → ∀ n ∈ ns, ¬ Within sp (nodeSpan n) := by
    intro up ns hf
    induction hf with
    | root => exact h
    | @nested up l r ms n hf hm ih =>
      intro m hm' hw
      exact ih n (by simp) (hw.trans (hn _ _ hf n (by simp) ms hm m hm'))
  constructor
  · rintro ⟨up, l, n, r, hf, _, hw, _⟩; exact key _ _ hf n (by simp) hw
  · rintro ⟨_, up, l, t, r, _, hf, rfl, _⟩; exact key _ _ hf (.text t) (by simp) ⟨Nat.le_refl _, Nat.le_refl _⟩

theorem outside_not_suppressed {sp : Span} (hn : SpansNested c) (h : Outside js c sp) (code : String) :
    ¬ Suppressed u js c code sp := by
  obtain ⟨h1, h2, h3⟩ := h
  rintro (h | h | ⟨s, hs, hw, _⟩ | ⟨_, _, n, hn, _, hw, _⟩)
  · exact (no_template c hn h1 _ _).1 h
  · exact (no_template c hn h1 _ _).2 h
  · exact h3 s hs hw
  · exact h2 n hn hw

/-- **source.script.context-deprecated**: `script_context_deprecated` is reported at an attribute exactly
    when the component is in runes mode and the attribute is a `context` attribute of its module script.
    (`warningFilter` can leave the code out; `sp` is outside the template and the JavaScript, as every
    attribute of a `script` start tag is.) -/
theorem script_context_deprecated {sp : Span} (hn : SpansNested c) (ho : Outside js c sp) :
    (⟨.base .script_context_deprecated, sp⟩ : UDiag) ∈ checkIgnores u js c ↔
      "script_context_deprecated" ∉ u.filtered ∧ (u.ctx c).mode = .runes ∧
        ∃ s, moduleScript c = some s ∧ ∃ a ∈ s.attributes, a.span = sp ∧ a.name = "context" := by
  have h1 : (⟨.base .script_context_deprecated, sp⟩ : UDiag) ∈ checkIgnores u js c ↔
      (⟨.base .script_context_deprecated, sp⟩ : UDiag) ∈ only (.base .script_context_deprecated) (checkIgnores u js c) := by
    rw [mem_only]; exact (and_iff_left rfl).symm
  have hk : keptB u js c ⟨.base .script_context_deprecated, sp⟩ = true := by
    unfold keptB
    rw [Bool.or_eq_true]
    refine .inr ?_
    rw [Bool.not_eq_true', Bool.eq_false_iff]
    intro h
    exact outside_not_suppressed u js c hn ho _
      ((suppressedB_iff u js c (warning_listed (.base .script_context_deprecated) rfl) sp).mp h)
  rw [h1, only_base u js c rfl]
  by_cases hf : "script_context_deprecated" ∈ u.filtered
  · rw [ite_eq_left (show u.filtered.contains (Code.script_context_deprecated).name = true from List.contains_iff_mem.mpr hf)]
    simp [hf]
  rw [ite_eq_right (show ¬ u.filtered.contains (Code.script_context_deprecated).name = true from fun h => hf (List.contains_iff_mem.mp h)),
    List.mem_filter, and_iff_left hk, List.mem_map, and_iff_right hf, rulesCtx_runes]
  have hr : (u.ctx c).runes = true ↔ (u.ctx c).mode = .runes := by
    unfold Ctx.runes; cases (u.ctx c).mode <;> decide
  constructor
  · rintro ⟨d, hd, he⟩
    obtain ⟨hd, hc⟩ := List.mem_filter.mp hd
    have hc : d.code = .script_context_deprecated := by simpa using hc
    unfold tagWarnings at hd
    rcases List.mem_append.mp hd with hd | hd
    · obtain ⟨_, _, hd⟩ := List.mem_flatMap.mp hd
      obtain ⟨_, _, hd⟩ := List.mem_filterMap.mp hd
      split at hd
      · cases hd
      · cases hd; cases hc
    · split at hd
      · rename_i hrun
        obtain ⟨s, hs, hd⟩ := List.mem_flatMap.mp hd
        obtain ⟨a, ha, hd⟩ := List.mem_filterMap.mp hd
        split at hd
        · rename_i hname
          cases hd
          exact ⟨hr.mp hrun, s, by simpa using hs, a, ha, congrArg UDiag.span he, by simpa using hname⟩
        · cases hd
      · cases hd
  · rintro ⟨hm, s, hs, a, ha, rfl, hname⟩
    refine ⟨diag .script_context_deprecated a.span, List.mem_filter.mpr ⟨?_, by rfl⟩, rfl⟩
    unfold tagWarnings
    refine List.mem_append_right _ ?_
    rw [ite_eq_left (hr.mpr hm)]
    refine List.mem_flatMap.mpr ⟨s, by simpa using hs, List.mem_filterMap.mpr ⟨a, ha, by simp [hname]⟩⟩

/-- **source.script.context-deprecated, legacy mode**: no `script_context_deprecated` warning is reported,
    without any condition on positions. -/
theorem script_context_legacy (h : (u.ctx c).mode = .legacy) :
    ∀ d ∈ checkIgnores u js c, d.code ≠ .base .script_context_deprecated := by
  intro d hd he
  have := mem_only.mpr ⟨hd, he⟩
  rw [only_base u js c rfl] at this
  split at this
  · cases this
  obtain ⟨e, hm, rfl⟩ := List.mem_map.mp (List.mem_filter.mp this).1
  obtain ⟨he, hc⟩ := List.mem_filter.mp hm
  have hc : e.code = .script_context_deprecated := by simpa using hc
  have hr : (u.ctx c).runes = false := by unfold Ctx.runes; rw [h]; rfl
  unfold tagWarnings at he
  rw [rulesCtx_runes, hr] at he
  rcases List.mem_append.mp he with hd | hd
  · obtain ⟨_, _, hd⟩ := List.mem_flatMap.mp hd
    obtain ⟨_, _, hd⟩ := List.mem_filterMap.mp hd
    split at hd
    · cases hd
    · cases hd; cases hc
  · cases hd

/-! ## The comment before a script -/

/-- `sp` is a position in the code of the script `s`: within its content, in no other script and in no
    top-level node of the template. `check-scripts` evaluates it (`inCodeB`). -/
def InCode (c : Component) (s : Script) (sp : Span) : Prop :=
  s ∈ c.scripts ∧ Within sp s.content.span ∧ (∀ s' ∈ c.scripts, Within sp s'.content.span → s' = s) ∧
    ∀ n ∈ c.fragment, ¬ Within sp (nodeSpan n)

/-- `InCode`, decided. -/
def inCodeB (c : Component) (s : Script) (sp : Span) : Bool :=
  c.scripts.any (fun x => decide (x = s)) && s.content.span.contains sp &&
    c.scripts.all (fun s' => !s'.content.span.contains sp || decide (s' = s)) &&
    c.fragment.all (fun n => !(nodeSpan n).contains sp)

theorem inCodeB_iff (s : Script) (sp : Span) : inCodeB c s sp = true ↔ InCode c s sp := by
  have h : ∀ a b : Span, (!a.contains b) = true ↔ ¬ Within b a := by
    intro a b; rw [← contains_iff]; cases a.contains b <;> simp
  simp only [inCodeB, InCode, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, h, contains_iff,
    decide_eq_true_eq, and_assoc, List.any_eq_true, exists_eq_right]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr (forall_congr' fun s' => forall_congr' fun _ => ?_) Iff.rfl
  by_cases hw : Within sp s'.content.span <;> simp [hw]

/-- **source.script.svelte-ignore, both directions**: a warning `d` of static analysis in the code of the
    script `s` is reported exactly when the comment that ScriptIgnoreComment finds for `s` does not name
    its code (`Ignoring`: SvelteIgnoreCodes of the code list text), and no comment in the JavaScript
    itself suppresses it (markup.ignore.script). The position of `d` in the script has no influence on
    the first condition: the comment applies to the whole script. -/
theorem script_svelte_ignore (hn : SpansNested c) {s : Script} {d : UDiag} (hp : InCode c s d.span)
    (hd : d ∈ rawCheck u js c) (hw : d.severity = .warning) (hc : parseCode d.code = false) :
    d ∈ checkIgnores u js c ↔
      (∀ data, scriptIgnoreComment c s = some data → ¬ Ignoring (u.ctx c).runes data (codeName d.code)) ∧
        ¬ JsIgnored (srcOf c) js (u.ctx c).runes (codeName d.code) d.span := by
  obtain ⟨hs, hin, hu, hf⟩ := hp
  obtain ⟨n1, n2⟩ := no_template c hn hf (u.ctx c).runes (codeName d.code)
  rw [mem_checkIgnores, hw, hc, and_iff_right hd]
  simp only [reduceCtorEq, false_or, Suppressed, n1, n2, not_or, Bool.false_eq_true]
  refine and_congr_left fun _ => ?_
  constructor
  · intro h data hdata hi; exact h ⟨s, hs, hin, data, hdata, hi⟩
  · rintro h ⟨s', hs', hin', data, hdata, hi⟩
    cases hu s' hs' hin'
    exact h data hdata hi

/-- **source.script.svelte-ignore**: when the comment names the code, no warning with this code is
    reported in the content of the script, wherever it is (no condition on positions is needed). -/
theorem script_svelte_ignore_all {s : Script} (hs : s ∈ c.scripts) {data : String}
    (hdata : scriptIgnoreComment c s = some data) {code : UCode} (hc : parseCode code = false)
    (hw : (⟨code, noSpan⟩ : UDiag).severity = .warning) (hi : Ignoring (u.ctx c).runes data (codeName code)) :
    ∀ d ∈ checkIgnores u js c, d.code = code → ¬ Within d.span s.content.span := by
  rintro ⟨code', sp⟩ hd rfl hin
  dsimp only at hc hw hi hin
  obtain ⟨_, h | h | h⟩ := (mem_checkIgnores u js c _).mp hd
  · have : (⟨code', noSpan⟩ : UDiag).severity = .error := h
    rw [hw] at this; cases this
  · rw [hc] at h; cases h
  · exact h (.inr (.inr (.inl ⟨s, hs, hin, data, hdata, hi⟩)))

/-- What stands between a comment of the template and a script and separates them: the last top-level node
    before the script that is not white-space text is `n`, which is no comment (an element, a block, a
    tag, or text that is not white space); or the last of the nodes does not end where the start tag of
    the script begins, which happens when a top-level `style` or `script` element stands between them
    without text after it (ScriptIgnoreComment, steps 3 and 4). -/
inductive Separated (c : Component) (s : Script) : Prop
  | node {a b : List Node} {n : Node} : nodesBefore c s = a ++ n :: b → (∀ m ∈ b, WhiteText m) →
      ¬ WhiteText n → (∀ cm, n ≠ .comment cm) → Separated c s
  | gap {last : Node} : (nodesBefore c s).getLast? = some last → (nodeSpan last).stop ≠ s.span.start →
      Separated c s

theorem Separated.none {s : Script} (h : Separated c s) : scriptIgnoreComment c s = none := by
  rw [Option.eq_none_iff_forall_ne_some]
  intro d hd
  cases h with
  | node hl hb hn hc =>
    obtain ⟨cm, rfl, _⟩ := script_element_last c hl hb hn d hd
    exact hc cm rfl
  | gap hl hne =>
    obtain ⟨_, _, _, _, _, _, last, h, h'⟩ := (scriptComment_iff c s d).mp hd
    rw [hl] at h; cases h; exact hne h'

/-- ScriptIgnoreComment finds nothing exactly when there is no node before the script, when the script is
    separated (`Separated`), or when there is only white-space text before it. -/
theorem separated_iff (s : Script) : scriptIgnoreComment c s = none ↔
    Separated c s ∨ ∀ m ∈ nodesBefore c s, WhiteText m := by
  constructor
  · intro h
    by_cases hall : ∀ m ∈ nodesBefore c s, WhiteText m
    · exact .inr hall
    left
    -- the last node that is not white-space text
    have split : ∀ l : List Node, (¬ ∀ m ∈ l, WhiteText m) →
        ∃ a n b, l = a ++ n :: b ∧ (∀ m ∈ b, WhiteText m) ∧ ¬ WhiteText n := by
      intro l
      induction l with
      | nil => intro h; exact absurd (by simp) h
      | cons x l ih =>
        intro h
        by_cases hl : ∀ m ∈ l, WhiteText m
        · refine ⟨[], x, l, rfl, hl, fun hx => h fun m hm => ?_⟩
          rcases List.mem_cons.mp hm with rfl | hm
          · exact hx
          · exact hl m hm
        · obtain ⟨a, n, b, rfl, hb, hn⟩ := ih hl; exact ⟨x :: a, n, b, rfl, hb, hn⟩
    obtain ⟨a, n, b, hl, hb, hn⟩ := split _ hall
    by_cases hc : ∃ cm, n = .comment cm
    · obtain ⟨cm, rfl⟩ := hc
      obtain ⟨last, hlast⟩ : ∃ last, (nodesBefore c s).getLast? = some last := by
        rw [hl, List.getLast?_append]; cases h : (Node.comment cm :: b).getLast? with
        | none => simp at h
        | some x => exact ⟨x, rfl⟩
      refine .gap hlast (fun he => ?_)
      rw [(scriptComment_iff c s cm.data).mpr ⟨a, cm, b, hl, hb, rfl, last, hlast, he⟩] at h
      cases h
    · exact .node hl hb hn (fun cm he => hc ⟨cm, he⟩)
  · rintro (h | h)
    · exact h.none
    · rw [Option.eq_none_iff_forall_ne_some]
      intro d hd
      obtain ⟨a, cm, b, hl, _⟩ := (scriptComment_iff c s d).mp hd
      obtain ⟨_, h, _⟩ := h (.comment cm) (by rw [hl]; simp)
      cases h

/-- **source.script.svelte-ignore-scope**: when the script is separated from the comments before it, none
    of them suppresses a warning in the script: the warning is reported (unless a comment in the
    JavaScript itself suppresses it, markup.ignore.script). -/
theorem svelte_ignore_scope (hn : SpansNested c) {s : Script} (hsep : Separated c s) {d : UDiag}
    (hp : InCode c s d.span) (hd : d ∈ rawCheck u js c)
    (hj : ¬ JsIgnored (srcOf c) js (u.ctx c).runes (codeName d.code) d.span) : d ∈ checkIgnores u js c := by
  cases hw : d.severity with
  | error => exact (mem_checkIgnores u js c d).mpr ⟨hd, .inl hw⟩
  | warning =>
    cases hc : parseCode d.code with
    | true => exact (mem_checkIgnores u js c d).mpr ⟨hd, .inr (.inl hc)⟩
    | false =>
      refine (script_svelte_ignore u js c hn hp hd hw hc).mpr ⟨fun data h => ?_, hj⟩
      rw [hsep.none] at h; cases h

/-- **source.script.svelte-ignore-scope, another comment**: with several comments before the script, only
    the nearest one `cm` counts: a warning that it does not name is reported, whatever the comments
    before `cm` (in `a`) name. -/
theorem svelte_ignore_nearest (hn : SpansNested c) {s : Script} {a b : List Node} {cm : Comment}
    (hl : nodesBefore c s = a ++ .comment cm :: b) (hb : ∀ m ∈ b, WhiteText m) {d : UDiag}
    (hp : InCode c s d.span) (hd : d ∈ rawCheck u js c) (hw : d.severity = .warning)
    (hi : ¬ Ignoring (u.ctx c).runes cm.data (codeName d.code))
    (hj : ¬ JsIgnored (srcOf c) js (u.ctx c).runes (codeName d.code) d.span) : d ∈ checkIgnores u js c := by
  cases hc : parseCode d.code with
  | true => exact (mem_checkIgnores u js c d).mpr ⟨hd, .inr (.inl hc)⟩
  | false =>
    refine (script_svelte_ignore u js c hn hp hd hw hc).mpr ⟨fun data h => ?_, hj⟩
    obtain ⟨cm', he, hdata⟩ := script_element_last c hl hb (by rintro ⟨_, h, _⟩; cases h) data h
    cases he; rw [← hdata]; exact hi

end SvelteStatic.Pkg01SourceText06
