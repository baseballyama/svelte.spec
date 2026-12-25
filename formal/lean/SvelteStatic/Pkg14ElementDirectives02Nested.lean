/-
  Annex D.3 (SvelteStatic), work package 14-element-directives-02: acceptance of `use:`, `class:`
  and `style:` directives and of attach tags on elements anywhere in a template (use.syntax,
  class.syntax, style.syntax, attach.syntax).

  `items_accepted` is about one element without content. Here the elements stand in any nesting of
  elements and blocks, with any content and any other items. `item_reported` proves that the early
  errors of an item are errors of `check` in every component; `error_sources` that an error of
  `check` comes from an early error of an item, from the rules of an element without these items,
  or from a rule that is not about elements; and `nested_accepted` that a template is accepted
  exactly when no early error applies to an item, if nothing else of the component is an error.
  See spec/93-annex-d-formal/05-static.md.
-/
import SvelteStatic.Pkg14ElementDirectives02Accept

namespace SvelteStatic.Pkg14ElementDirectives02

open SvelteCore
open SvelteStatic.Pkg91AnnexBLegacy01 (withItems Quiet quiet_template)

/-- Whether an item is a `use:`, `class:` or `style:` directive or an attach tag. -/
def isItem : AttrItem → Bool
  | .directive d => decide (d.kind = .use ∨ d.kind = .class_ ∨ d.kind = .style)
  | .attach _ _ => true
  | _ => false

theorem isItem_iff (i : AttrItem) : isItem i = true ↔ ElementItem i := by
  constructor
  · intro h
    cases i with
    | directive d => exact .directive (of_decide_eq_true h)
    | attach => exact .attach
    | _ => cases h
  · intro h
    cases h with
    | directive h => exact decide_eq_true h
    | attach => rfl

/-- The element without its `use:`, `class:` and `style:` directives and attach tags. -/
def without (e : Element) : Element := withItems e (e.attributes.filter (fun i => !isItem i))

/-- The rules of an element with any items in any order (`adds`): those of the element without its
    directives and attach tags, and the early errors of each of these. -/
theorem adds_every (x : Ctx) (v : FragVisit) (ign : List String) (e : Element)
    (hh : Hosts v.ancestors e) (D : Diagnostic) :
    D ∈ x.elementDiags v ign e ↔ D ∈ x.elementDiags v ign (without e) ∨
      ∃ i ∈ e.attributes, ElementItem i ∧ ItemError x.syn e i D := by
  have key : ∀ r l : List AttrItem, D ∈ x.elementDiags v ign (withItems e (l ++ r)) ↔
      D ∈ x.elementDiags v ign (withItems e (l ++ r.filter (fun i => !isItem i))) ∨
        ∃ i ∈ r, ElementItem i ∧ ItemError x.syn e i D := by
    intro r
    induction r with
    | nil => intro l; simp
    | cons i r ih =>
      intro l
      by_cases hi : isItem i = true
      · have hi' := (isItem_iff i).mp hi
        rw [adds x v ign e l r hi' hh D, ih l, List.filter_cons_of_neg (by simp [hi])]
        simp only [List.mem_cons, exists_eq_or_imp, hi', true_and]
        rw [or_assoc]
        exact or_congr Iff.rfl or_comm
      · have hi' : ¬ ElementItem i := fun h => hi ((isItem_iff i).mpr h)
        have := ih (l ++ [i])
        rw [List.append_assoc, List.append_assoc] at this
        rw [List.filter_cons_of_pos (by simp [hi])]
        simp only [List.mem_cons, exists_eq_or_imp, hi', false_and, false_or]
        exact this
  exact key e.attributes []

variable (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)

/-- **"subject to the early errors below", for every component**: an early error of a `use:`,
    `class:` or `style:` directive or of an attach tag, on an element (`Hosts`) anywhere in the
    template, is an error of `check`. -/
theorem item_reported {v : FragVisit} (hv : v ∈ fragVisits st c) {e : Element}
    (he : Node.element e ∈ v.nodes) (hh : Hosts v.ancestors e) {i : AttrItem}
    (hi : i ∈ e.attributes) (hk : ElementItem i) {D : Diagnostic} (h : ItemError syn e i D) :
    D ∈ check syn st o c := by
  obtain ⟨k, hk'⟩ := List.mem_iff_getElem?.mp he
  have h1 := (adds_every (mkCtx syn st o c) v (Ctx.nodeIgnores (mkCtx syn st o c) v k) e hh D).mpr
    (.inr ⟨i, hi, hk, h⟩)
  have hf : D ∈ (mkCtx syn st o c).fragmentDiags v := by
    unfold Ctx.fragmentDiags
    exact List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨(.element e, k), List.mem_zipIdx_iff_getElem?.mpr hk', h1⟩)
  have ht : D ∈ (mkCtx syn st o c).checkTemplate :=
    List.mem_append_left _ (List.mem_flatMap.mpr ⟨v, hv, hf⟩)
  have hb : D ∈ (mkCtx syn st o c).base := by
    simp only [Ctx.base, List.mem_append, ht, true_or, or_true]
  unfold check
  exact List.mem_filter.mpr ⟨List.mem_append_left _ hb, by simp [suppressed_error _ D h.severity]⟩

/-- The codes of the rules of a template that are not rules of one element: those of the block and
    tag nodes, of repeated special elements, of the content of `<svelte:options>`, and of `on:`
    directives next to event attributes. No clause about the items of this file has one of them. -/
def otherCodes : List Code := [.block_unexpected_character, .each_key_without_as,
  .const_tag_invalid_placement, .svelte_meta_duplicate, .svelte_meta_invalid_content,
  .mixed_event_handler_syntaxes]

theorem code_of {D : Diagnostic} {k : Code} {sp : Span} (h : D ∈ [diag k sp]) (hk : k ∈ otherCodes) :
    D.code ∈ otherCodes := by
  cases List.mem_singleton.mp h; exact hk

/-- The fragment without its element nodes: the blocks, tags, comments and texts. -/
def others (v : FragVisit) : FragVisit :=
  { v with nodes := v.nodes.filter fun n => match n with | .element _ => false | _ => true }

/-- The rules of a fragment: an error is one of the rules of an element node, or one of the rules of
    the other nodes, with one of `otherCodes`. -/
theorem fragment_error {x : Ctx} {v : FragVisit} {D : Diagnostic} (h : D ∈ x.fragmentDiags v)
    (hs : D.severity = .error) :
    (∃ e ign, Node.element e ∈ v.nodes ∧ D ∈ x.elementDiags v ign e) ∨
      (D ∈ x.fragmentDiags (others v) ∧ D.code ∈ otherCodes) := by
  unfold Ctx.fragmentDiags at h
  dsimp only at h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨⟨n, k⟩, hn, h⟩ := List.mem_flatMap.mp h
    have hn := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hn)
    dsimp only at h
    cases n with
    | element e => exact .inl ⟨e, _, hn, h⟩
    | _ =>
      right
      obtain ⟨k', hk'⟩ := List.mem_iff_getElem?.mp
        (show _ ∈ (others v).nodes from List.mem_filter.mpr ⟨hn, rfl⟩)
      refine ⟨List.mem_append_left _ (List.mem_flatMap.mpr
        ⟨(_, k'), List.mem_zipIdx_iff_getElem?.mpr hk', h⟩), ?_⟩
      clear hk'
      dsimp only at h
      repeat' first
        | (cases h; done)
        | (rcases List.mem_append.mp h with h | h)
        | exact code_of h (by decide)
        | split at h
  · split at h
    · split at h
      · unfold Ctx.warn at h
        split at h
        · cases h
        · cases List.mem_singleton.mp h; cases hs
      · cases h
    · cases h

theorem wide_error {x : Ctx} {D : Diagnostic} (h : D ∈ x.checkComponentWide) : D.code ∈ otherCodes := by
  unfold Ctx.checkComponentWide at h
  dsimp only at h
  simp only [List.mem_append, List.mem_map, List.mem_filterMap] at h
  rcases h with (((((h | h) | h) | h) | h) | h) | h
  · obtain ⟨_, _, rfl⟩ := h; exact code_of (List.mem_singleton.mpr rfl) (by decide)
  · obtain ⟨_, _, rfl⟩ := h; exact code_of (List.mem_singleton.mpr rfl) (by decide)
  · obtain ⟨_, _, rfl⟩ := h; exact code_of (List.mem_singleton.mpr rfl) (by decide)
  · obtain ⟨_, _, rfl⟩ := h; exact code_of (List.mem_singleton.mpr rfl) (by decide)
  · obtain ⟨_, _, rfl⟩ := h; exact code_of (List.mem_singleton.mpr rfl) (by decide)
  · obtain ⟨_, _, h⟩ := h
    split at h <;> cases h
    exact code_of (List.mem_singleton.mpr rfl) (by decide)
  · split at h
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; exact code_of (List.mem_singleton.mpr rfl) (by decide)
    · cases h

/-- The groups of rules of `check` that are not the rules of the template: scopes, stores, mode,
    imports and exports, `bind:`, `await`, runes, properties, assignments, warnings, Annex B,
    duplicate names in a start tag, `<svelte:options>` and the names of class expressions. The clauses
    of chapter 14 about an item have two rules here: `await` in its expression (use.await,
    attach.await) and repeated names (attr.duplicate, style.duplicate). -/
def otherGroups (x : Ctx) : List Diagnostic :=
  x.checkDuplicates ++ x.checkDollarNames ++ x.checkGlobalRefs ++ x.checkArguments ++
  x.checkStores ++ x.checkDollarSnippets ++ x.checkImportsExports ++ x.checkMode ++ x.checkBinds ++
  x.checkAwait ++ x.checkRunes ++ x.checkProps ++ x.checkAssignments ++
  x.checkScriptWarnings ++ x.checkNonReactive ++ x.checkLegacy ++ x.checkAttributeDuplicates ++
  x.checkOptionsElement ++ x.checkClassNames

/-- What an error of the template can be: an early error of an item on an element of the
    requirements (`Hosts`), an error of the rules of an element without its items, an error of an
    element that is not one of these, or an error of the rules about blocks, tags and the whole
    template, with one of `otherCodes`. -/
def TemplateError (D : Diagnostic) : Prop :=
  (∃ v ∈ fragVisits st c, ∃ e, Node.element e ∈ v.nodes ∧ Hosts v.ancestors e ∧
      ∃ i ∈ e.attributes, ElementItem i ∧ ItemError syn e i D) ∨
    (∃ v ∈ fragVisits st c, ∃ e ign, Node.element e ∈ v.nodes ∧
      ((Hosts v.ancestors e ∧ D ∈ (mkCtx syn st o c).elementDiags v ign (without e)) ∨
        (¬ Hosts v.ancestors e ∧ D ∈ (mkCtx syn st o c).elementDiags v ign e))) ∨
    (((∃ v ∈ fragVisits st c, D ∈ (mkCtx syn st o c).fragmentDiags (others v)) ∨
      D ∈ (mkCtx syn st o c).checkComponentWide) ∧ D.code ∈ otherCodes)

theorem template_error {D : Diagnostic} (hs : D.severity = .error)
    (h : (∃ v ∈ fragVisits st c, D ∈ (mkCtx syn st o c).fragmentDiags v) ∨
      D ∈ (mkCtx syn st o c).checkComponentWide) : TemplateError syn st o c D := by
  rcases h with ⟨v, hv, h⟩ | h
  · rcases fragment_error h hs with ⟨e, ign, he, h⟩ | ⟨h, hc⟩
    · by_cases hh : Hosts v.ancestors e
      · rcases (adds_every _ v ign e hh D).mp h with h | ⟨i, hi, hk, h⟩
        · exact .inr (.inl ⟨v, hv, e, ign, he, .inl ⟨hh, h⟩⟩)
        · exact .inl ⟨v, hv, e, he, hh, i, hi, hk, h⟩
      · exact .inr (.inl ⟨v, hv, e, ign, he, .inr ⟨hh, h⟩⟩)
    · exact .inr (.inr ⟨.inl ⟨v, hv, h⟩, hc⟩)
  · exact .inr (.inr ⟨.inr h, wide_error h⟩)

/-- **use.syntax, class.syntax, style.syntax, attach.syntax, where the errors of a component come
    from**: for every component, with scripts and any template, an error of `check` is an early
    error of a directive or attach tag (`ItemError`), an error that the element has without these
    items, an error about blocks, tags or the whole
    template (`otherCodes`), or an error of the rules about expressions, references and
    repeated names (`otherGroups`). -/
theorem error_sources {D : Diagnostic} (h : D ∈ check syn st o c) (hs : D.severity = .error) :
    TemplateError syn st o c D ∨ D ∈ otherGroups (mkCtx syn st o c) := by
  unfold check at h
  have h := (List.mem_filter.mp h).1
  by_cases ht : D ∈ (mkCtx syn st o c).checkTemplate
  · left
    rcases List.mem_append.mp ht with ht | ht
    · exact template_error syn st o c hs (.inl (List.mem_flatMap.mp ht))
    · exact template_error syn st o c hs (.inr ht)
  · right
    simp only [Ctx.base, List.mem_append, ht, or_false] at h
    simp only [otherGroups, List.mem_append]
    exact h

/-- **use.syntax, class.syntax, style.syntax, attach.syntax, for elements in any nesting**: let the
    component have no scripts, and nothing in it that the rules of other chapters reject: its
    expressions, references and names are `Quiet`; every element with one of these items is one of
    `Hosts`; no element without these items is an error; and no rule about the blocks and tags or
    about the whole template reports an error. Then `check` reports no error, in either mode, exactly when no early
    error of the clauses applies to a directive or attach tag, on elements with any content, any
    other attributes and directives, at any depth of elements and blocks. -/
theorem nested_accepted (q : Quiet syn st c)
    (hh : ∀ v ∈ fragVisits st c, ∀ e, Node.element e ∈ v.nodes → (∃ i ∈ e.attributes, ElementItem i) →
      Hosts v.ancestors e)
    (he : ∀ v ∈ fragVisits st c, ∀ e ign, Node.element e ∈ v.nodes →
      ∀ D ∈ (mkCtx syn st o c).elementDiags v ign (without e), D.severity ≠ .error)
    (hn : ∀ v ∈ fragVisits st c, ∀ D ∈ (mkCtx syn st o c).fragmentDiags (others v), D.severity ≠ .error)
    (hw : ∀ D ∈ (mkCtx syn st o c).checkComponentWide, D.severity ≠ .error) :
    errors (check syn st o c) = [] ↔
      ∀ v ∈ fragVisits st c, ∀ e, Node.element e ∈ v.nodes → ∀ i ∈ e.attributes, ElementItem i →
        ∀ D, ¬ ItemError syn e i D := by
  constructor
  · intro h v hv e hev i hi hk D hD
    have := List.filter_eq_nil_iff.mp h D
      (item_reported syn st o c hv hev (hh v hv e hev ⟨i, hi, hk⟩) hi hk hD)
    simp [hD.severity] at this
  · intro h
    refine List.filter_eq_nil_iff.mpr fun D hD hs => ?_
    have hs : D.severity = .error := by simpa using hs
    rcases template_error syn st o c hs (quiet_template o q hD) with
      ⟨v, hv, e, hev, -, i, hi, hk, h'⟩ | ⟨v, hv, e, ign, hev, ⟨-, h'⟩ | ⟨hno, h'⟩⟩ | ⟨⟨v, hv, h'⟩ | h', -⟩
    · exact h v hv e hev i hi hk D h'
    · exact he v hv e ign hev D h' hs
    · have hsame : without e = e := by
        have : e.attributes.filter (fun i => !isItem i) = e.attributes := by
          refine List.filter_eq_self.mpr fun i hi => ?_
          cases hb : isItem i with
          | false => rfl
          | true => exact absurd (hh v hv e hev ⟨i, hi, (isItem_iff i).mp hb⟩) hno
        unfold without
        rw [this]
        cases e; rfl
      exact he v hv e ign hev D (hsame.symm ▸ h') hs
    · exact hn v hv D h' hs
    · exact hw D h' hs

end SvelteStatic.Pkg14ElementDirectives02
