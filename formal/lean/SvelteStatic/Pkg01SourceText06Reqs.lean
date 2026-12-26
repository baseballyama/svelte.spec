/-
  Annex D.3 (SvelteStatic), package 01-source-text-06: the requirements about the start tags of the
  top-level `script` and `style` elements (sec-component-structure-early-errors,
  sec-component-structure-warnings), and about the `svelte-ignore` comment before a script
  (sec-script-svelte-ignore).

  Every theorem is about `checkIgnores` (Pkg02Markup05Check.lean): all rules of the unified check, for
  every component, all compile options and all answers of the oracles, after the `svelte-ignore`
  comments and the `warningFilter` option. `Pkg01SourceText06Command.lean` runs it.
-/
import SvelteStatic.Pkg01SourceText06Mode

namespace SvelteStatic.Pkg01SourceText06

open SvelteCore SvelteStatic.Unified SvelteStatic.Pkg02Markup05
open SvelteStatic.Pkg91AnnexBLegacy02 (FragAt Trivia)
open SvelteStatic.Pkg14ElementDirectives01 (StaticRepeats Repeats Rejected)
open SvelteStatic.Pkg15Components02 (InTemplate itemSpan)

variable (u : UInput) (js : JsFacts) (c : Component)

/-! ## Lists -/

theorem mem_drop_one {α : Type} {l : List α} {x : α} : x ∈ l.drop 1 ↔ ∃ a b, l = a ++ x :: b ∧ a ≠ [] := by
  cases l with
  | nil => simp
  | cons y l =>
    rw [List.drop_succ_cons, List.drop_zero, List.mem_iff_append]
    constructor
    · rintro ⟨a, b, rfl⟩; exact ⟨y :: a, b, rfl, by simp⟩
    · rintro ⟨a, b, h, ha⟩
      cases a with
      | nil => exact absurd rfl ha
      | cons z a => exact ⟨a, b, (List.cons.inj h).2⟩

/-- The elements of a list from the second one on that have a property: those with an earlier one. -/
theorem mem_drop_filter {α : Type} {p : α → Bool} {l : List α} {x : α} :
    x ∈ (l.filter p).drop 1 ↔ ∃ a b, l = a ++ x :: b ∧ p x = true ∧ ∃ y ∈ a, p y = true := by
  induction l with
  | nil => simp
  | cons z l ih =>
    have shift : (∃ a b, z :: l = a ++ x :: b ∧ p x = true ∧ ∃ y ∈ a, p y = true) ↔
        (∃ a b, l = a ++ x :: b ∧ p x = true ∧ (p z = true ∨ ∃ y ∈ a, p y = true)) := by
      constructor
      · rintro ⟨a, b, h, hx, y, hy, hp⟩
        cases a with
        | nil => cases hy
        | cons w a =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj h
          rcases List.mem_cons.mp hy with rfl | hy
          · exact ⟨a, b, rfl, hx, .inl hp⟩
          · exact ⟨a, b, rfl, hx, .inr ⟨y, hy, hp⟩⟩
      · rintro ⟨a, b, rfl, hx, h | ⟨y, hy, hp⟩⟩
        · exact ⟨z :: a, b, rfl, hx, z, List.mem_cons_self, h⟩
        · exact ⟨z :: a, b, rfl, hx, y, List.mem_cons_of_mem _ hy, hp⟩
    rw [shift]
    cases hz : p z with
    | false => rw [List.filter_cons_of_neg (by simp [hz]), ih]; simp
    | true =>
      rw [List.filter_cons_of_pos hz, List.drop_succ_cons, List.drop_zero, List.mem_filter, List.mem_iff_append]
      constructor
      · rintro ⟨⟨a, b, h⟩, hx⟩; exact ⟨a, b, h, hx, .inl rfl⟩
      · rintro ⟨a, b, h, hx, _⟩; exact ⟨⟨a, b, h⟩, hx⟩

/-! ## The early errors -/

/-- The diagnostic `code` at `sp`. -/
def at_ (k : XCode) (sp : Span) : UDiag := ⟨.ext k, sp⟩

theorem mem_ext {k : XCode} (hk : k ∈ structureCodes) (sp : Span) :
    at_ k sp ∈ checkIgnores u js c ↔ xdiag k sp ∈ structureErrors c := by
  have h1 : at_ k sp ∈ checkIgnores u js c ↔ at_ k sp ∈ only (.ext k) (checkIgnores u js c) := by
    rw [mem_only]; exact (and_iff_left rfl).symm
  rw [h1, only_ext u js c hk, List.mem_map]
  constructor
  · rintro ⟨d, hd, h⟩
    obtain ⟨dc, ds⟩ := d
    have hc : dc = .ext k := by simpa using (List.mem_filter.mp hd).2
    subst hc
    have : ds = sp := congrArg UDiag.span h
    subst this
    exact (List.mem_filter.mp hd).1
  · intro h; exact ⟨_, List.mem_filter.mpr ⟨h, by simp [xdiag]⟩, rfl⟩

theorem mem_errors (d : XDiagnostic) : d ∈ structureErrors c ↔
    (∃ s, (s ∈ (c.scripts.filter (!scriptIsModule ·)).drop 1 ∨ s ∈ (c.scripts.filter scriptIsModule).drop 1) ∧
      xdiag .script_duplicate s.span = d) ∨
    (∃ s ∈ c.scripts, ∃ a ∈ s.attributes,
      (a.name = "module" ∧ a.value ≠ none ∧ d = xdiag .script_invalid_attribute_value a.span) ∨
      (a.name = "context" ∧ a.value ≠ some "module" ∧ d = xdiag .script_invalid_context a.span) ∨
      (a.name ∈ ["server", "client", "worker", "test", "default"] ∧ d = xdiag .script_reserved_attribute a.span)) ∨
    ∃ s ∈ c.styles.drop 1, xdiag .style_duplicate s.span = d := by
  unfold structureErrors
  rw [List.mem_append, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_map, or_assoc]
  refine or_congr (exists_congr fun s => and_congr_left fun _ => List.mem_append)
    (or_congr (exists_congr fun s => and_congr_right fun _ => ?_) Iff.rfl)
  rw [List.mem_flatMap]
  refine exists_congr fun a => and_congr_right fun _ => ?_
  have ite1 : ∀ (b : Bool) (x : XDiagnostic), d ∈ (if b = true then [x] else []) ↔ b = true ∧ d = x := by
    intro b x; cases b <;> simp
  rw [List.mem_append, List.mem_append, ite1, ite1, ite1, or_assoc]
  refine or_congr ?_ (or_congr ?_ ?_)
  · rw [Bool.and_eq_true, beq_iff_eq, and_assoc]
    cases a.value <;> simp
  · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, and_assoc]
  · rw [List.contains_iff_mem]

/-- ScriptElementContext gives ~module~ exactly when the start tag has an attribute `module`, or an
    attribute `context` with the value `module` (sec-scriptelementcontext). -/
theorem isModule_iff (s : Script) : scriptIsModule s = true ↔
    ∃ a ∈ s.attributes, a.name = "module" ∨ (a.name = "context" ∧ a.value = some "module") := by
  simp [scriptIsModule]

/-- **source.script.duplicate**: `script_duplicate` is reported at the span of a top-level `script`
    element exactly when an earlier one has the same context: both are instance scripts, or both are
    module scripts, whether `module` or `context="module"` makes them so (`isModule_iff`). -/
theorem script_duplicate (sp : Span) : at_ .script_duplicate sp ∈ checkIgnores u js c ↔
    ∃ l s r, c.scripts = l ++ s :: r ∧ s.span = sp ∧ ∃ s' ∈ l, scriptIsModule s' = scriptIsModule s := by
  rw [mem_ext u js c (by decide), mem_errors]
  constructor
  · rintro (⟨s, h | h, he⟩ | ⟨_, _, _, _, ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩⟩ | ⟨_, _, h⟩)
    · obtain ⟨l, r, hl, hx, y, hy, hp⟩ := mem_drop_filter.mp h
      refine ⟨l, s, r, hl, congrArg XDiagnostic.span he, y, hy, ?_⟩
      simp only [Bool.not_eq_true'] at hx hp; rw [hx, hp]
    · obtain ⟨l, r, hl, hx, y, hy, hp⟩ := mem_drop_filter.mp h
      exact ⟨l, s, r, hl, congrArg XDiagnostic.span he, y, hy, by rw [hx, hp]⟩
    all_goals cases h
  · rintro ⟨l, s, r, hl, rfl, y, hy, he⟩
    refine .inl ⟨s, ?_, rfl⟩
    cases hs : scriptIsModule s with
    | false => exact .inl (mem_drop_filter.mpr ⟨l, r, hl, by rw [hs]; rfl, y, hy, by rw [he, hs]; rfl⟩)
    | true => exact .inr (mem_drop_filter.mpr ⟨l, r, hl, hs, y, hy, by rw [he, hs]⟩)

/-- **source.script.duplicate, counted**: the error is reported exactly when more than one top-level
    `script` element has the same context, whatever else the component contains. -/
theorem script_duplicate_count : (∃ d ∈ checkIgnores u js c, d.code = .ext .script_duplicate) ↔
    ∃ m : Bool, 1 < (c.scripts.filter (fun s => scriptIsModule s == m)).length := by
  have h : (∃ d ∈ checkIgnores u js c, d.code = .ext .script_duplicate) ↔
      ∃ sp, at_ .script_duplicate sp ∈ checkIgnores u js c :=
    ⟨fun ⟨⟨_, sp⟩, hd, he⟩ => ⟨sp, by subst he; exact hd⟩, fun ⟨_, h⟩ => ⟨_, h, rfl⟩⟩
  rw [h]
  simp only [script_duplicate]
  have len : ∀ {α : Type} {l : List α}, 1 < l.length ↔ ∃ x, x ∈ l.drop 1 := by
    intro α l
    rcases l with _ | ⟨_, _ | ⟨x, l⟩⟩ <;> simp
  simp only [len, mem_drop_filter]
  constructor
  · rintro ⟨_, l, s, r, hl, _, y, hy, he⟩
    exact ⟨scriptIsModule s, s, l, r, hl, by simp, y, hy, by simp [he]⟩
  · rintro ⟨m, s, l, r, hl, hs, y, hy, hp⟩
    simp only [beq_iff_eq] at hs hp
    exact ⟨_, l, s, r, hl, rfl, y, hy, by rw [hs, hp]⟩

/-- **source.style.duplicate**: `style_duplicate` is reported at the span of a top-level `style` element
    exactly when it is not the first one. -/
theorem style_duplicate (sp : Span) : at_ .style_duplicate sp ∈ checkIgnores u js c ↔
    ∃ l s r, c.styles = l ++ s :: r ∧ s.span = sp ∧ l ≠ [] := by
  rw [mem_ext u js c (by decide), mem_errors]
  constructor
  · rintro (⟨_, _, h⟩ | ⟨_, _, _, _, ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩⟩ | ⟨s, hs, h⟩)
    iterate 4 cases h
    obtain ⟨l, r, hl, hne⟩ := mem_drop_one.mp hs
    exact ⟨l, s, r, hl, congrArg XDiagnostic.span h, hne⟩
  · rintro ⟨l, s, r, hl, rfl, hne⟩
    exact .inr (.inr ⟨s, mem_drop_one.mpr ⟨l, r, hl, hne⟩, rfl⟩)

/-- **source.style.duplicate, counted**: the error is reported exactly when the component has more than one
    top-level `style` element. -/
theorem style_duplicate_count : (∃ d ∈ checkIgnores u js c, d.code = .ext .style_duplicate) ↔
    1 < c.styles.length := by
  constructor
  · rintro ⟨⟨_, sp⟩, hd, rfl⟩
    obtain ⟨l, s, r, hl, _, hne⟩ := (style_duplicate u js c sp).mp hd
    rw [hl]
    cases l with
    | nil => exact absurd rfl hne
    | cons => simp; omega
  · intro h
    match hs : c.styles, h with
    | a :: b :: r, _ => exact ⟨_, (style_duplicate u js c b.span).mpr ⟨[a], b, r, hs, rfl, by simp⟩, rfl⟩

/-- **source.structure.nested-style, the limit**: the `style_duplicate` errors depend on the top-level
    `style` elements only. Components with the same ones, for example `c` and `c` with any template (and
    any `style` elements in it), have the same errors. -/
theorem nested_style_no_count (c' : Component) (h : c'.styles = c.styles) :
    only (.ext .style_duplicate) (checkIgnores u js c') = only (.ext .style_duplicate) (checkIgnores u js c) := by
  rw [only_ext u js c (by decide), only_ext u js c' (by decide)]
  refine congrArg _ ?_
  have e : ∀ x : Component, (structureErrors x).filter (fun d => decide (d.code = .ext .style_duplicate)) =
      (x.styles.drop 1).map (fun s => xdiag .style_duplicate s.span) := by
    intro x
    unfold structureErrors
    rw [List.filter_append, List.filter_append, List.filter_eq_nil_iff.mpr, List.filter_eq_nil_iff.mpr,
      List.filter_eq_self.mpr]
    · rfl
    · intro d hd; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hd; rfl
    · intro d hd
      obtain ⟨_, _, hd⟩ := List.mem_flatMap.mp hd
      obtain ⟨_, _, hd⟩ := List.mem_flatMap.mp hd
      simp only [List.mem_append] at hd
      rcases hd with (h | h) | h
      all_goals
        split at h
        · rw [List.mem_singleton.mp h]; simp [xdiag]
        · cases h
    · intro d hd; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hd; simp [xdiag]
  rw [e, e, h]

/-- **source.script.reserved-attribute**: `script_reserved_attribute` is reported at an attribute of a
    top-level `script` element exactly when its name is `server`, `client`, `worker`, `test` or
    `default`, with any value or none. -/
theorem script_reserved_attribute (sp : Span) : at_ .script_reserved_attribute sp ∈ checkIgnores u js c ↔
    ∃ s ∈ c.scripts, ∃ a ∈ s.attributes, a.span = sp ∧ (a.name = "server" ∨ a.name = "client" ∨
      a.name = "worker" ∨ a.name = "test" ∨ a.name = "default") := by
  rw [mem_ext u js c (by decide), mem_errors]
  constructor
  · rintro (⟨_, _, h⟩ | ⟨s, hs, a, ha, ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨hn, h⟩⟩ | ⟨_, _, h⟩)
    iterate 3 cases h
    · cases h; exact ⟨s, hs, a, ha, rfl, by simpa using hn⟩
    · cases h
  · rintro ⟨s, hs, a, ha, rfl, hn⟩
    exact .inr (.inl ⟨s, hs, a, ha, .inr (.inr ⟨by simpa using hn, rfl⟩)⟩)

/-- **source.script.module-value**: `script_invalid_attribute_value` is reported at an attribute of a
    top-level `script` element exactly when it is a `module` attribute with a value, whatever the value
    is (also the empty one and `true`). -/
theorem script_module_value (sp : Span) : at_ .script_invalid_attribute_value sp ∈ checkIgnores u js c ↔
    ∃ s ∈ c.scripts, ∃ a ∈ s.attributes, a.span = sp ∧ a.name = "module" ∧ ∃ v, a.value = some v := by
  rw [mem_ext u js c (by decide), mem_errors]
  constructor
  · rintro (⟨_, _, h⟩ | ⟨s, hs, a, ha, ⟨hn, hv, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩⟩ | ⟨_, _, h⟩)
    · cases h
    · cases h; exact ⟨s, hs, a, ha, rfl, hn, Option.ne_none_iff_exists'.mp hv⟩
    all_goals cases h
  · rintro ⟨s, hs, a, ha, rfl, hn, hv⟩
    exact .inr (.inl ⟨s, hs, a, ha, .inl ⟨hn, Option.ne_none_iff_exists'.mpr hv, rfl⟩⟩)

/-- **source.script.context-value**: `script_invalid_context` is reported at an attribute of a top-level
    `script` element exactly when it is a `context` attribute without a value, or with a value that is
    not exactly `module`. The value of the tree has its character references decoded
    (sec-script-element). -/
theorem script_context_value (sp : Span) : at_ .script_invalid_context sp ∈ checkIgnores u js c ↔
    ∃ s ∈ c.scripts, ∃ a ∈ s.attributes, a.span = sp ∧ a.name = "context" ∧
      (a.value = none ∨ ∃ v, a.value = some v ∧ v ≠ "module") := by
  have hv : ∀ v : Option String, v ≠ some "module" ↔ (v = none ∨ ∃ w, v = some w ∧ w ≠ "module") := by
    intro v; cases v <;> simp
  rw [mem_ext u js c (by decide), mem_errors]
  constructor
  · rintro (⟨_, _, h⟩ | ⟨s, hs, a, ha, ⟨_, _, h⟩ | ⟨hn, hw, h⟩ | ⟨_, h⟩⟩ | ⟨_, _, h⟩)
    · cases h
    · cases h
    · cases h; exact ⟨s, hs, a, ha, rfl, hn, (hv _).mp hw⟩
    all_goals cases h
  · rintro ⟨s, hs, a, ha, rfl, hn, hw⟩
    exact .inr (.inl ⟨s, hs, a, ha, .inr (.inl ⟨hn, (hv _).mpr hw, rfl⟩)⟩)

/-! ## Duplicate attributes -/

include u in
theorem inTemplate_mute (e : Element) : InTemplate (mute c) e ↔ ∃ e', InTemplate c e' ∧ e = muteElement e' := by
  let st : JsStatic := stOf u
  have hm := fragVisits_mute st (fun _ => []) c
  rw [← Pkg15Components02.mem_fragVisits_iff (noIgn st (fun _ => [])) (mute c) e]
  constructor
  · rintro ⟨v, hv, he⟩
    have : seen v ∈ (fragVisits (noIgn st (fun _ => [])) (mute c)).map seen := List.mem_map_of_mem hv
    rw [hm] at this
    obtain ⟨w, hw, h⟩ := List.mem_map.mp this
    have hn : muteNodes w.nodes = v.nodes := congrArg Prod.fst h
    rw [← hn, muteNodes_eq] at he
    obtain ⟨n, hn, h⟩ := List.mem_map.mp he
    cases n <;> simp only [muteNode, Node.element.injEq, reduceCtorEq] at h
    exact ⟨_, (Pkg15Components02.mem_fragVisits_iff st c _).mp ⟨w, hw, hn⟩, h.symm⟩
  · rintro ⟨e', he, rfl⟩
    obtain ⟨w, hw, hn⟩ := (Pkg15Components02.mem_fragVisits_iff st c e').mpr he
    have : seenMute w ∈ (fragVisits st c).map seenMute := List.mem_map_of_mem hw
    rw [← hm] at this
    obtain ⟨v, hv, h⟩ := List.mem_map.mp this
    have h : v.nodes = muteNodes w.nodes := congrArg Prod.fst h
    refine ⟨v, hv, ?_⟩
    rw [h, muteNodes_eq]
    have := List.mem_map_of_mem (f := muteNode) hn
    rwa [muteNode] at this

/-- **source.static-attribute.duplicate**: `attribute_duplicate` is reported at an attribute of a
    top-level `script` or `style` element whenever an earlier attribute of the same start tag has the same
    name (`StaticRepeats`). It is reported nowhere else, except at an attribute of an element of the
    template or of `<svelte:options>` that repeats a name there (`Repeats`, attr.duplicate). -/
theorem attribute_duplicate (sp : Span) :
    (⟨.base .attribute_duplicate, sp⟩ : UDiag) ∈ checkIgnores u js c ↔ StaticRepeats c sp ∨
      ∃ e i, (InTemplate c e ∨ e ∈ c.options) ∧ Repeats e i ∧ itemSpan i = sp := by
  have h1 : (⟨.base .attribute_duplicate, sp⟩ : UDiag) ∈ checkIgnores u js c ↔
      (⟨.base .attribute_duplicate, sp⟩ : UDiag) ∈ only (.base .attribute_duplicate) (checkIgnores u js c) := by
    rw [mem_only]; exact (and_iff_left rfl).symm
  rw [h1, show only (.base .attribute_duplicate) (checkIgnores u js c) = _ from
    only_checkIgnores u js c (k := .base .attribute_duplicate) rfl rfl, List.mem_filter, List.mem_map,
    and_iff_left (show keptB u js c (⟨.base .attribute_duplicate, sp⟩ : UDiag) = true from rfl)]
  have h2 : (∃ a ∈ (checkAll (uSyn u.groups u.syntax) (uSt u.groups u.syntax (mutedInput u).static)
        (mutedInput u).codes u.compileOptions u.filtered (mute c)).filter
          (fun d => decide (d.code = .base .attribute_duplicate)), UDiag.ofX a = ⟨.base .attribute_duplicate, sp⟩) ↔
      diag .attribute_duplicate sp ∈ check (uSyn u.groups u.syntax) (uSt u.groups u.syntax (mutedInput u).static)
        (CheckOptions.ofCompile u.compileOptions) (mute c) := by
    generalize hy : XCtx.mk (mkCtx (uSyn u.groups u.syntax) (uSt u.groups u.syntax (mutedInput u).static)
        (CheckOptions.ofCompile u.compileOptions) (mute c)) (mutedInput u).codes u.compileOptions = y
    have hr : ∀ d ∈ y.rules, d.code ≠ .base .attribute_duplicate := by
      intro d hd he
      by_cases hs : d ∈ y.checkStructure
      · rw [checkStructure_eq] at hs
        have := structureErrors_code _ d hs
        rw [he] at this; cases this
      · have hok : X.ok d.code = true := by
          unfold XCtx.rules at hd
          simp only [List.mem_append, or_assoc] at hd
          rcases hd with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
          · exact X.checkCompileOptions_clean _ d h
          · exact X.checkOptionsAttributes_clean _ d h
          · exact X.checkCustomElementProps_clean _ d h
          · exact absurd h hs
          · exact X.checkPlacement_clean _ d h
          · exact X.checkAutoClosed_clean _ d h
          · exact X.checkElements_clean _ d h
          · exact X.checkBindings_clean _ d h
          · exact X.checkTags_clean _ d h
          · exact X.checkCustomRenderer_clean _ d h
          · exact X.checkRuneUsage_clean _ d h
          · exact X.checkTypeScript_clean _ d h
          · exact X.checkBidi_clean _ d h
          · exact X.checkIgnoreWords_clean _ d h
          · exact sheets _ d h
        rw [he] at hok; cases hok
    unfold checkAll
    dsimp only
    rw [hy]
    constructor
    · rintro ⟨a, ha, he⟩
      obtain ⟨ha, hc⟩ := List.mem_filter.mp ha
      have hc : a.code = .base .attribute_duplicate := by simpa using hc
      have ha := (List.mem_filter.mp ha).1
      have drop : ∀ (b : Bool) (p : XDiagnostic → Bool) (l : List XDiagnostic),
          a ∈ (if b = true then l.filter p else l) → a ∈ l := by
        intro b p l h; cases b
        · exact h
        · exact (List.mem_filter.mp h).1
      have ha := drop _ _ _ ha
      rcases List.mem_append.mp ha with h | h
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
        obtain ⟨bc, bs⟩ := b
        cases he; exact hb
      · exact absurd hc (hr a (List.mem_filter.mp h).1)
    · intro h
      refine ⟨XDiagnostic.ofBase (diag .attribute_duplicate sp), List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨?_, rfl⟩, rfl⟩, rfl⟩
      split
      · exact List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_map_of_mem (f := XDiagnostic.ofBase) h), rfl⟩
      · exact List.mem_append_left _ (List.mem_map_of_mem (f := XDiagnostic.ofBase) h)
  rw [h2, Pkg14ElementDirectives01.mem_check_iff _ _ _ _ _ rfl]
  constructor
  · intro h
    generalize hd : diag .attribute_duplicate sp = d at h
    cases h with
    | item _ hr => cases hr <;> cases hd
    | await => cases hd
    | arrow => cases hd
    | optionName => cases hd
    | optionValue => cases hd
    | duplicate he hr =>
      cases hd
      rcases he with he | he
      · obtain ⟨e', he', rfl⟩ := (inTemplate_mute u c _).mp he
        exact .inr ⟨e', _, .inl he', by cases e'; exact hr, rfl⟩
      · exact .inr ⟨_, _, .inr he, hr, rfl⟩
    | static hr => cases hd; exact .inl hr
  · rintro (h | ⟨e, i, he | he, hr, rfl⟩)
    · exact .static h
    · exact .duplicate (.inl ((inTemplate_mute u c _).mpr ⟨e, he, rfl⟩)) (by cases e; exact hr)
    · exact .duplicate (.inr he) hr

end SvelteStatic.Pkg01SourceText06
