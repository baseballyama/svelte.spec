/-
  Annex D.12 (SvelteElements), package "19-custom-elements-02": slot elements in custom element
  components (ce.compile.slot-no-deprecation, ce.compile.slot-and-render-tag), for `check` as a whole.
-/
import SvelteElements.Pkg19CustomElements02Clean

namespace SvelteElements.Pkg19CustomElements02

open SvelteCore SvelteStatic
open Clean

variable (x : Ctx)

/-! ## The rules for slot elements -/

theorem not_mem_clean {l : List Diagnostic} (h : Clean l) {d : Diagnostic}
    (hd : watched d.code = true) : d ∉ l := by
  intro hm; rw [h d hm] at hd; cases hd

/-- The rules of Annex B for one element: the warning for a slot element, among diagnostics with other
    codes. -/
theorem legacyElementDiags_split (v : FragVisit) (ign : List String) (e : Element) :
    ∃ a b, Clean a ∧ Clean b ∧ x.legacyElementDiags v ign e =
      a ++ (if Ctx.isSlotElement v.ancestors e && (x.runes && !x.isCustomElement) then
        Ctx.warn ign .slot_element_deprecated e.span else []) ++ b := by
  have hd := clean_dups
  unfold Ctx.legacyElementDiags
  dsimp only
  cases hs : Ctx.isSlotElement v.ancestors e
  · refine ⟨[], _, clean_nil, ?_, by simp only [Bool.not_false, ↓reduceIte, Bool.false_and, Bool.false_eq_true, List.nil_append]; rfl⟩
    clean_slots
    all_goals exact hd _ _
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
    simp only [List.append_assoc]
    rw [← List.append_assoc]
    refine ⟨_, _, ?_, ?_, rfl⟩
    · clean_slots
    · clean_slots
      all_goals exact hd _ _

/-- The rules for one element of the template: those for slot elements come last. -/
theorem elementDiags_split (v : FragVisit) (ign : List String) (e : Element) :
    ∃ a, Clean a ∧ x.elementDiags v ign e = a ++ x.legacyElementDiags v ign e := by
  have hd := clean_directiveDiags e
  unfold Ctx.elementDiags
  dsimp only
  refine ⟨_, ?_, rfl⟩
  clean_slots

theorem mem_elementDiags {v : FragVisit} {ign : List String} {e : Element} {s : Span} {c : Code}
    (hw : watched c = true) :
    diag c s ∈ x.elementDiags v ign e ↔ c = .slot_element_deprecated ∧
      Ctx.isSlotElement v.ancestors e = true ∧ x.runes = true ∧ x.isCustomElement = false ∧
      ign.contains "slot_element_deprecated" = false ∧ e.span = s := by
  obtain ⟨a, ha, h1⟩ := elementDiags_split x v ign e
  obtain ⟨b, b', hb, hb', h2⟩ := legacyElementDiags_split x v ign e
  rw [h1, h2]
  simp only [List.mem_append, not_mem_clean ha (d := diag c s) hw, not_mem_clean hb (d := diag c s) hw,
    not_mem_clean hb' (d := diag c s) hw, false_or, or_false]
  unfold Ctx.warn
  have hn : Code.slot_element_deprecated.name = "slot_element_deprecated" := by decide +kernel
  rw [hn]
  cases Ctx.isSlotElement v.ancestors e <;> cases x.runes <;> cases x.isCustomElement <;>
    cases ign.contains "slot_element_deprecated" <;>
    simp [diag, eq_comm]

/-- The rules for the nodes of the template (`Ctx.checkTemplate`). -/
theorem mem_checkTemplate {s : Span} {c : Code} (hw : watched c = true) :
    diag c s ∈ x.checkTemplate ↔ c = .slot_element_deprecated ∧ x.runes = true ∧
      x.isCustomElement = false ∧ ∃ v ∈ x.visits, ∃ i e, v.nodes[i]? = some (.element e) ∧
        Ctx.isSlotElement v.ancestors e = true ∧ e.span = s ∧
        (x.nodeIgnores v i).contains "slot_element_deprecated" = false := by
  unfold Ctx.checkTemplate
  simp only [List.mem_append, not_mem_clean (clean_checkComponentWide x) (d := diag c s) hw, or_false,
    List.mem_flatMap]
  have frag : ∀ v, diag c s ∈ x.fragmentDiags v ↔ ∃ i e, v.nodes[i]? = some (.element e) ∧
      diag c s ∈ x.elementDiags v (x.nodeIgnores v i) e := by
    intro v
    unfold Ctx.fragmentDiags
    dsimp only
    rw [List.mem_append]
    have hempty : ∀ {p : Prop} {l : List Diagnostic}, Clean l → (p ∨ diag c s ∈ l ↔ p) :=
      fun h => ⟨fun h' => h'.resolve_right (not_mem_clean h hw), .inl⟩
    refine (hempty (by clean_slots)).trans ?_
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨⟨n, i⟩, hn, hd⟩
      have hi := List.mem_zipIdx_iff_getElem?.mp hn
      dsimp only at hd
      split at hd
      · exact ⟨i, _, hi, hd⟩
      all_goals exact absurd hd (not_mem_clean (by clean_slots) hw)
    · rintro ⟨i, e, hi, hd⟩
      exact ⟨(_, i), List.mem_zipIdx_iff_getElem?.mpr hi, hd⟩
  simp only [frag, mem_elementDiags x hw]
  constructor
  · rintro ⟨v, hv, i, e, h1, rfl, h2, h3, h4, h5, h6⟩
    exact ⟨rfl, h3, h4, v, hv, i, e, h1, h2, h6, h5⟩
  · rintro ⟨rfl, h3, h4, v, hv, i, e, h1, h2, h6, h5⟩
    exact ⟨v, hv, i, e, h1, rfl, h2, h3, h4, h5, h6⟩

/-! ## The conflict of slots and render tags -/

/-- The spans of the render tags of the template, in the order of `Ctx.visits` (sec-render-tag). -/
def renderTags : List Span := x.visits.flatMap fun v => v.nodes.filterMap fun
  | .renderTag t => some t.span
  | _ => none

/-- The component refers to `$$slots` (legacy.slots.object): an occurrence that resolves to no
    binding. -/
def UsesSlots : Prop := ∃ r ∈ x.refs, r.name = "$$slots" ∧ r.binding = none

/-- The template has a slot element (sec-slot-element). -/
def HasSlot : Prop := ∃ v ∈ x.visits, ∃ e, .element e ∈ v.nodes ∧ Ctx.isSlotElement v.ancestors e = true

/-- `checkLegacy` is the conflict of slots and render tags, and diagnostics with other codes. -/
theorem mem_checkLegacy {s : Span} {c : Code} (hw : watched c = true) :
    diag c s ∈ x.checkLegacy ↔ c = .slot_snippet_conflict ∧ (renderTags x).head? = some s ∧
      (UsesSlots x ∨ (HasSlot x ∧ x.isCustomElement = false)) := by
  have key : ∃ b, Clean b ∧ x.checkLegacy =
      (if !(renderTags x).isEmpty && (x.refs.any (fun r => r.name == "$$slots" && r.binding.isNone) ||
          (!x.isCustomElement && x.visits.any (fun v => v.nodes.any (fun
            | .element e => Ctx.isSlotElement v.ancestors e | _ => false)))) then
        ((renderTags x).take 1).map (diag .slot_snippet_conflict) else []) ++ b := by
    unfold Ctx.checkLegacy
    dsimp only
    cases x.runes
    · simp only [Bool.false_eq_true, ↓reduceIte, List.append_assoc]
      refine ⟨_, ?_, rfl⟩
      clean_slots
    · simp only [↓reduceIte]
      exact ⟨[], clean_nil, (List.append_nil _).symm⟩
  obtain ⟨b, hb, h⟩ := key
  rw [h, List.mem_append]
  simp only [not_mem_clean hb (d := diag c s) hw, or_false]
  have h1 : x.refs.any (fun r => r.name == "$$slots" && r.binding.isNone) = true ↔ UsesSlots x := by
    simp [UsesSlots]
  have h2 : x.visits.any (fun v => v.nodes.any (fun
      | .element e => Ctx.isSlotElement v.ancestors e | _ => false)) = true ↔ HasSlot x := by
    simp only [HasSlot, List.any_eq_true]
    refine exists_congr fun v => and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨n, hn, h⟩
      split at h
      · exact ⟨_, hn, h⟩
      · cases h
    · rintro ⟨e, he, h⟩; exact ⟨_, he, h⟩
  rw [← h1, ← h2]
  cases renderTags x with
  | nil => simp
  | cons t ts =>
    simp only [List.isEmpty_cons, Bool.not_false, Bool.true_and, List.head?_cons, Option.some.injEq,
      List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil]
    cases x.refs.any _ <;> cases x.isCustomElement <;> cases x.visits.any _ <;>
      simp [diag, eq_comm]

/-- The diagnostics of `Ctx.base` with the two codes: those of the two rules. -/
theorem mem_base {s : Span} {c : Code} (hw : watched c = true) :
    diag c s ∈ x.base ↔ diag c s ∈ x.checkTemplate ∨ diag c s ∈ x.checkLegacy := by
  have no : ∀ {l : List Diagnostic}, Clean l → (diag c s ∈ l) = False :=
    fun h => eq_false (not_mem_clean h hw)
  unfold Ctx.base
  simp only [List.mem_append, no (clean_checkDuplicates x), no (clean_checkDollarNames x),
    no (clean_checkGlobalRefs x), no (clean_checkArguments x), no (clean_checkStores x),
    no (clean_checkDollarSnippets x), no (clean_checkImportsExports x), no (clean_checkMode x),
    no (clean_checkBinds x), no (clean_checkAwait x), no (clean_checkRunes x), no (clean_checkProps x),
    no (clean_checkAssignments x), no (clean_checkScriptWarnings x), no (clean_checkNonReactive x),
    no (clean_checkAttributeDuplicates x), no (clean_checkOptionsElement x), false_or, or_false]

/-! ## The requirements on `check` and `checkAll` -/

variable (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)

/-- **ce.compile.slot-no-deprecation**, for `check` as a whole: `slot_element_deprecated` is reported at
    `s` if and only if the component is in runes mode, it is **not** a custom element component, and
    `s` is the span of a slot element of the template, at any depth, to which no `svelte-ignore`
    comment with the code applies. So the same slot element causes the warning in the other
    runes-mode components and never in a custom element component (`slot_no_deprecation`). -/
theorem slot_deprecated_iff (s : Span) :
    diag .slot_element_deprecated s ∈ check syn st o c ↔
      (mkCtx syn st o c).runes = true ∧ (mkCtx syn st o c).isCustomElement = false ∧
      (∃ v ∈ fragVisits st c, ∃ i e, v.nodes[i]? = some (.element e) ∧
        Ctx.isSlotElement v.ancestors e = true ∧ e.span = s ∧
        ((mkCtx syn st o c).nodeIgnores v i).contains "slot_element_deprecated" = false) ∧
      (mkCtx syn st o c).suppressed (diag .slot_element_deprecated s) = false := by
  have hcls : diag .slot_element_deprecated s ∉ (mkCtx syn st o c).checkClassNames := by
    intro h
    obtain ⟨r, _, h⟩ := List.mem_flatMap.mp h
    unfold Ctx.classNameDiags at h
    dsimp only at h
    split at h
    · simp [diag] at h
    · have := (List.mem_filter.mp h).2
      rw [Bool.and_eq_true] at this
      exact nomatch (show false = true from this.1)
  unfold check
  dsimp only
  rw [List.mem_filter, List.mem_append, mem_base _ rfl, mem_checkTemplate _ rfl, mem_checkLegacy _ rfl]
  simp only [hcls, or_false, reduceCtorEq, false_and, true_and, Bool.not_eq_eq_eq_not, Bool.not_true,
    and_assoc]
  rfl

/-- A diagnostic of the rules for slots in `checkAll`: it comes from `check`, and only
    `warningFilter` can remove it. -/
theorem mem_checkAll (jc : JsCodes) (co : OptValue) (filtered : List String) {s : Span} {k : Code}
    (hw : watched k = true) :
    (⟨.base k, s⟩ : XDiagnostic) ∈ checkAll syn st jc co filtered c ↔
      diag k s ∈ check syn st (CheckOptions.ofCompile co) c ∧
      ¬(k = .slot_element_deprecated ∧ "slot_element_deprecated" ∈ filtered) := by
  have hrules : (⟨.base k, s⟩ : XDiagnostic) ∉ (xctx syn st jc co c).rules := by
    intro h
    rw [XClean.rules_base (xctx syn st jc co c) _ h k rfl] at hw; cases hw
  have hbase : (⟨.base k, s⟩ : XDiagnostic) ∈
      (check syn st (CheckOptions.ofCompile co) c).map XDiagnostic.ofBase ↔
      diag k s ∈ check syn st (CheckOptions.ofCompile co) c := by
    rw [List.mem_map]
    constructor
    · rintro ⟨⟨k', s'⟩, h, e⟩; cases e; exact h
    · intro h; exact ⟨_, h, rfl⟩
  have hex : XCtx.rendererExempt (.base k) = false := by
    cases k <;> first | (cases hw; done) | rfl
  have hf : ((⟨.base k, s⟩ : XDiagnostic).severity == .warning &&
      filtered.contains (AnyCode.base k).name) = true ↔
      k = .slot_element_deprecated ∧ "slot_element_deprecated" ∈ filtered := by
    cases k <;> first | (cases hw; done) | skip
    · have : (AnyCode.base .slot_snippet_conflict).name = "slot_snippet_conflict" := by decide +kernel
      simp [XDiagnostic.severity, AnyCode.severity, Code.severity]
    · have : (AnyCode.base .slot_element_deprecated).name = "slot_element_deprecated" := by
        decide +kernel
      simp [XDiagnostic.severity, AnyCode.severity, Code.severity, this]
  have key : ∀ l : List XDiagnostic, ((⟨.base k, s⟩ : XDiagnostic) ∈
      (if (xctx syn st jc co c).isCustomRenderer then
        l.filter (fun d => !XCtx.rendererExempt d.code) else l)) ↔ ⟨.base k, s⟩ ∈ l := by
    intro l; split <;> simp [List.mem_filter, hex]
  unfold checkAll
  dsimp only
  rw [List.mem_filter]
  refine and_congr ((key _).trans ?_) ?_
  · rw [List.mem_append, hbase]
    exact ⟨fun h => h.resolve_right fun h => hrules (List.mem_filter.mp h).1, .inl⟩
  · rw [← hf]; simp only [Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_eq_true]

/-- **ce.compile.slot-no-deprecation**: a custom element component has no `slot_element_deprecated`,
    whatever its template. -/
theorem slot_no_deprecation (hce : (mkCtx syn st o c).isCustomElement = true) :
    ∀ d ∈ check syn st o c, d.code ≠ .slot_element_deprecated := by
  rintro ⟨code, s⟩ hd rfl
  have := ((slot_deprecated_iff syn st o c s).mp hd).2.1
  rw [hce] at this; cases this

/-- **ce.compile.slot-and-render-tag**, for `check` as a whole: `slot_snippet_conflict` is reported if
    and only if the template has a render tag and either the component refers to `$$slots`, or it has a
    slot element and is **not** a custom element component. `hspan`: no name of a class expression has
    the position of a render tag, which holds for every source text. -/
theorem slot_conflict_iff (hspan : ∀ r ∈ classRefOccs syn st c, r.ref.span ∉ renderTags (mkCtx syn st o c)) :
    (∃ d ∈ check syn st o c, d.code = .slot_snippet_conflict) ↔
      renderTags (mkCtx syn st o c) ≠ [] ∧ (UsesSlots (mkCtx syn st o c) ∨
        (HasSlot (mkCtx syn st o c) ∧ (mkCtx syn st o c).isCustomElement = false)) := by
  have hhead : ∀ {l : List Span}, l ≠ [] ↔ ∃ s, l.head? = some s := by
    intro l; cases l <;> simp
  have hsup : ∀ s, (mkCtx syn st o c).suppressed (diag .slot_snippet_conflict s) = false := by
    intro s; rfl
  have hcls : ∀ s, diag .slot_snippet_conflict s ∉ (mkCtx syn st o c).checkClassNames := by
    intro s h
    obtain ⟨r, hr, h⟩ := List.mem_flatMap.mp h
    unfold Ctx.classNameDiags at h
    dsimp only at h
    split at h
    · simp [diag] at h
    · obtain ⟨h, hs⟩ := List.mem_filter.mp h
      rw [Bool.and_eq_true, decide_eq_true_eq] at hs
      rw [mem_base _ rfl, mem_checkTemplate _ rfl, mem_checkLegacy _ rfl] at h
      rcases h with ⟨h, _⟩ | ⟨_, h, _⟩
      · cases h
      · have : s = r.ref.span := hs.2
        subst this
        exact hspan r hr (List.mem_of_mem_head? h)
  rw [hhead]
  constructor
  · rintro ⟨⟨code, s⟩, hd, rfl⟩
    unfold check at hd
    dsimp only at hd
    obtain ⟨hd, _⟩ := List.mem_filter.mp hd
    rcases List.mem_append.mp hd with hd | hd
    · have hd' : diag .slot_snippet_conflict s ∈ (mkCtx syn st o c).base := hd
      rw [mem_base _ rfl, mem_checkTemplate _ rfl, mem_checkLegacy _ rfl] at hd'
      rcases hd' with ⟨h, _⟩ | ⟨_, h1, h2⟩
      · cases h
      · exact ⟨⟨s, h1⟩, h2⟩
    · exact absurd hd (hcls s)
  · rintro ⟨⟨s, h1⟩, h2⟩
    refine ⟨diag .slot_snippet_conflict s, ?_, rfl⟩
    unfold check
    dsimp only
    rw [List.mem_filter, List.mem_append, mem_base _ rfl, mem_checkLegacy _ rfl]
    exact ⟨.inl (.inr ⟨rfl, h1, h2⟩), by rw [hsup]; rfl⟩

/-- **ce.compile.slot-and-render-tag**: a custom element component that does not refer to `$$slots` has
    no `slot_snippet_conflict`, whatever its slot elements and render tags. -/
theorem slot_and_render_tag (hspan : ∀ r ∈ classRefOccs syn st c, r.ref.span ∉ renderTags (mkCtx syn st o c))
    (hce : (mkCtx syn st o c).isCustomElement = true) (hs : ¬UsesSlots (mkCtx syn st o c)) :
    ∀ d ∈ check syn st o c, d.code ≠ .slot_snippet_conflict := by
  intro d hd hc
  rcases ((slot_conflict_iff syn st o c hspan).mp ⟨d, hd, hc⟩).2 with h | h
  · exact hs h
  · rw [hce] at h; cases h.2

end SvelteElements.Pkg19CustomElements02
