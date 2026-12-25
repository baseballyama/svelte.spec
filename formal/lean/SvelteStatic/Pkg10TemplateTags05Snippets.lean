/-
  Annex D.3 (SvelteStatic), package 10-template-tags-05: the early errors of snippet props
  (sec-snippets-children-early-errors).

  * snippet.props.conflict: `snippet_conflict_iff`, with `conflictContent_text`,
    `conflictContent_element` and `conflictContent_tag` for the clauses about text, elements
    (with or without a `slot` attribute) and const and declaration tags
  * snippet.props.shadowing: `snippet_shadowing_iff`, with `namesProp_filter`
  * snippet.props.let-conflict: `let_conflict_iff`

  The theorems are about `checkAsync`, the check that the subcommand `pkg-10-template-tags-05`
  runs. They hold for every component, all compile options (so also `preserveWhitespace` and both
  modes) and all answers of the oracles, and say at which spans the code is reported.
-/
import SvelteStatic.Pkg10TemplateTags05Clean
import SvelteStatic.Pkg91AnnexBLegacy02Check
import SvelteStatic.Pkg08Async01

namespace SvelteStatic.Pkg10TemplateTags05

open SvelteCore SvelteStatic.Unified
open SvelteStatic.Pkg91AnnexBLegacy02 (FragAt InTree HasAttr fragVisits_place place_fragVisits
  attrValueOf_eq_none componentForm_iff mem_ite_nil)
open SvelteStatic.Pkg15Components02 (ComponentLike isComponentLike_iff form_beq mem_attrs mem_dirs
  mem_ite)
open SvelteStatic.Pkg08Async01 (checkAsync checkAsync_other)

/-! ## The conditions of the requirements -/

/-- `b` is a snippet block with the name `name` that is a direct child of the content of `e`
    (snippet.props.named). -/
def SnippetChild (e : Element) (name : String) (b : SnippetBlock) : Prop :=
  .snippetBlock b ∈ e.children ∧ b.name.name = name

/-- The text consists only of the white space of snippet.props.conflict: U+0020, U+0009, U+000D and
    U+000A, after character references are decoded (`Text.data`). -/
def OnlyWhiteSpace (t : Text) : Prop :=
  ∀ ch ∈ t.data.toList, ch = '\u0020' ∨ ch = '\u0009' ∨ ch = '\u000D' ∨ ch = '\u000A'

/-- A node that counts as content for snippet.props.conflict: every node that is not a snippet
    block, a comment or a text node that consists only of white space. -/
def ConflictContent (n : Node) : Prop :=
  (∀ b, n ≠ .snippetBlock b) ∧ (∀ c, n ≠ .comment c) ∧ ∀ t, n = .text t → ¬ OnlyWhiteSpace t

/-- The element has an attribute of the name `name` in one of the forms `name={...}`, `name="..."`,
    `{name}` (all of them attributes) or `bind:name` (snippet.props.shadowing). -/
def NamesProp (e : Element) (name : String) : Prop :=
  (∃ a, .attribute a ∈ e.attributes ∧ a.name = name) ∨
    ∃ d, .directive d ∈ e.attributes ∧ d.kind = .bind ∧ d.name = name

/-- The element has a `let:` directive (snippet.props.let-conflict). -/
def HasLet (e : Element) : Prop := ∃ d, .directive d ∈ e.attributes ∧ d.kind = .let_

/-- The three conditions about one element, with the diagnostic that each requires. -/
inductive Violation (e : Element) : Diagnostic → Prop where
  /-- snippet.props.conflict -/
  | conflict {b : SnippetBlock} {n : Node} : ComponentLike e → SnippetChild e "children" b →
      n ∈ e.children → ConflictContent n → Violation e (diag .snippet_conflict b.span)
  /-- snippet.props.shadowing -/
  | shadowing {b : SnippetBlock} {name : String} : e.form = .component → SnippetChild e name b →
      NamesProp e name → Violation e (diag .snippet_shadowing_prop b.span)
  /-- snippet.props.let-conflict -/
  | letConflict {b : SnippetBlock} : ComponentLike e → ¬ HasAttr e "slot" → HasLet e →
      SnippetChild e "children" b → Violation e (diag .let_directive_snippet_conflict e.span)

/-! ## The rules of one element -/

theorem kind_beq (a b : DirectiveKind) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> first | exact ⟨fun _ => rfl, fun _ => rfl⟩ |
    exact ⟨(nomatch ·), (nomatch ·)⟩

theorem onlyWhiteSpace_iff (t : Text) :
    t.data.toList.all (fun c => c == ' ' || c == '\t' || c == '\r' || c == '\n') = true ↔
      OnlyWhiteSpace t := by
  simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq, OnlyWhiteSpace, or_assoc]

theorem conflictContent_iff (n : Node) : (match n with
      | .snippetBlock _ | .comment _ => false
      | .text t => !t.data.toList.all (fun c => c == ' ' || c == '\t' || c == '\r' || c == '\n')
      | _ => true) = true ↔ ConflictContent n := by
  unfold ConflictContent
  cases n with
  | text t =>
    dsimp only
    rw [Bool.not_eq_true', ← Bool.not_eq_true, onlyWhiteSpace_iff]
    exact ⟨fun h => ⟨fun _ e => (nomatch e), fun _ e => (nomatch e), fun _ e => (by cases e; exact h)⟩,
      fun h => h.2.2 t rfl⟩
  | snippetBlock b => exact ⟨fun h => (nomatch h), fun h => absurd rfl (h.1 b)⟩
  | comment c => exact ⟨fun h => (nomatch h), fun h => absurd rfl (h.2.1 c)⟩
  | _ => exact ⟨fun _ => ⟨fun _ e => (nomatch e), fun _ e => (nomatch e), fun _ e => (nomatch e)⟩,
      fun _ => rfl⟩

theorem mem_snippets {e : Element} {b : SnippetBlock} :
    b ∈ e.children.filterMap (fun | .snippetBlock b => some b | _ => none) ↔
      .snippetBlock b ∈ e.children := by
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨i, hi, h⟩
    split at h
    · cases h; exact hi
    · cases h
  · intro h; exact ⟨_, h, rfl⟩

theorem namesProp_iff (e : Element) (name : String) :
    ((e.attributes.filterMap (fun | .attribute a => some a | _ => none)).any (·.name == name) ||
      (e.attributes.filterMap (fun | .directive d => some d | _ => none)).any
        (fun d => d.kind == .bind && d.name == name)) = true ↔ NamesProp e name := by
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, kind_beq, NamesProp]
  exact or_congr (exists_congr fun a => and_congr mem_attrs Iff.rfl)
    (exists_congr fun d => and_congr mem_dirs Iff.rfl)

theorem hasLet_iff (e : Element) :
    e.attributes.any (fun | .directive d => d.kind == .let_ | _ => false) = true ↔ HasLet e := by
  simp only [List.any_eq_true, HasLet]
  constructor
  · rintro ⟨i, hi, h⟩
    split at h
    · exact ⟨_, hi, (kind_beq _ _).mp h⟩
    · cases h
  · rintro ⟨d, hd, h⟩; exact ⟨_, hd, (kind_beq _ _).mpr h⟩

theorem hasChildren_iff (e : Element) :
    e.children.any (fun | .snippetBlock b => b.name.name == "children" | _ => false) = true ↔
      ∃ b, SnippetChild e "children" b := by
  simp only [List.any_eq_true, SnippetChild]
  constructor
  · rintro ⟨i, hi, h⟩
    split at h
    · exact ⟨_, hi, beq_iff_eq.mp h⟩
    · cases h
  · rintro ⟨d, hd, h⟩; exact ⟨_, hd, beq_iff_eq.mpr h⟩

/-- The rules of `Ctx.legacyElementDiags` give a watched code only for snippet.props.let-conflict. -/
theorem mem_legacy_iff (x : Ctx) (v : FragVisit) (ign : List String) (e : Element)
    (d : Diagnostic) (hw : watched d.code = true) :
    d ∈ x.legacyElementDiags v ign e ↔ (ComponentLike e ∧ ¬ HasAttr e "slot" ∧ HasLet e ∧
      ∃ b, SnippetChild e "children" b) ∧ d = diag .let_directive_snippet_conflict e.span := by
  have no : ∀ {l : List Diagnostic}, Clean l → d ∈ l → False := fun h hd => by
    have := h d hd; rw [hw] at this; cases this
  have hdups := clean_dups
  unfold Ctx.legacyElementDiags
  dsimp only
  constructor
  · intro hd
    rcases List.mem_append.mp hd with hd | hd
    rotate_left
    · exact (no (by snipclean) hd).elim
    rcases List.mem_append.mp hd with hd | hd
    rotate_left
    · exact (no (by snipclean) hd).elim
    rcases List.mem_append.mp hd with hd | hd
    rotate_left
    · obtain ⟨hc, rfl⟩ := mem_ite.mp hd
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, componentForm_iff,
        Option.isNone_iff_eq_none, attrValueOf_eq_none] at hc
      exact ⟨⟨hc.1.1.1, hc.1.2, (hasLet_iff e).mp hc.1.1.2, (hasChildren_iff e).mp hc.2⟩, rfl⟩
    refine (no ?_ hd).elim
    clear hd
    snipclean
    all_goals exact hdups _ _
  · rintro ⟨⟨h1, h2, h3, h4⟩, rfl⟩
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (mem_ite.mpr ⟨?_, rfl⟩)))
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, componentForm_iff,
      Option.isNone_iff_eq_none, attrValueOf_eq_none]
    exact ⟨⟨⟨h1, (hasLet_iff e).mpr h3⟩, h2⟩, (hasChildren_iff e).mpr h4⟩

/-- **The rules of one element, both directions**: a diagnostic with one of the three codes is among
    those of `Ctx.elementDiags` exactly when `Violation` requires it. -/
theorem mem_elementDiags_iff (x : Ctx) (v : FragVisit) (ign : List String) (e : Element)
    (d : Diagnostic) (hw : watched d.code = true) :
    d ∈ x.elementDiags v ign e ↔ Violation e d := by
  have no : ∀ {l : List Diagnostic}, Clean l → d ∈ l → False := fun h hd => by
    have := h d hd; rw [hw] at this; cases this
  unfold Ctx.elementDiags
  dsimp only
  rw [List.mem_append, mem_legacy_iff x v ign e d hw]
  constructor
  · rintro (hd | ⟨⟨h1, h2, h3, b, h4⟩, rfl⟩)
    rotate_left
    · exact .letConflict h1 h2 h3 h4
    rcases List.mem_append.mp hd with hd | hd
    rotate_left
    · exact (no (clean_directiveDiags e) hd).elim
    rcases List.mem_append.mp hd with hd | hd
    · exact (no (by snipclean) hd).elim
    split at hd
    rotate_left
    · cases hd
    rename_i hc
    rw [isComponentLike_iff] at hc
    rcases List.mem_append.mp hd with hd | hd
    · split at hd
      rotate_left
      · cases hd
      rename_i hf
      obtain ⟨b, hb, h⟩ := List.mem_filterMap.mp hd
      split at h
      · rename_i hn
        cases h
        exact .shadowing ((form_beq _ _).mp hf) ⟨mem_snippets.mp hb, rfl⟩ ((namesProp_iff _ _).mp hn)
      · cases h
    · split at hd
      rotate_left
      · cases hd
      rename_i hn
      obtain ⟨n, hn, hcn⟩ := List.any_eq_true.mp (Bool.and_eq_true _ _ ▸ hn).2
      obtain ⟨b, hb, h⟩ := List.mem_filterMap.mp hd
      split at h
      · rename_i hbn
        cases h
        exact .conflict hc ⟨mem_snippets.mp hb, beq_iff_eq.mp hbn⟩ hn ((conflictContent_iff n).mp hcn)
      · cases h
  · intro h
    cases h with
    | letConflict h1 h2 h3 h4 => exact .inr ⟨⟨h1, h2, h3, _, h4⟩, rfl⟩
    | @conflict b n hc hs hn hcn =>
      refine .inl (List.mem_append_left _ (List.mem_append_right _ ?_))
      rw [ite_eq_left ((isComponentLike_iff e).mpr hc)]
      refine List.mem_append_right _ ?_
      rw [ite_eq_left]
      · exact List.mem_filterMap.mpr ⟨b, mem_snippets.mpr hs.1, by rw [hs.2]; rfl⟩
      · rw [Bool.and_eq_true]
        exact ⟨List.any_eq_true.mpr ⟨b, mem_snippets.mpr hs.1, beq_iff_eq.mpr hs.2⟩,
          List.any_eq_true.mpr ⟨n, hn, (conflictContent_iff n).mpr hcn⟩⟩
    | @shadowing b name hf hs hn =>
      refine .inl (List.mem_append_left _ (List.mem_append_right _ ?_))
      rw [ite_eq_left ((isComponentLike_iff e).mpr (.inl hf))]
      refine List.mem_append_left _ ?_
      rw [ite_eq_left ((form_beq _ _).mpr hf)]
      refine List.mem_filterMap.mpr ⟨b, mem_snippets.mpr hs.1, ?_⟩
      exact ite_eq_left ((namesProp_iff _ _).mpr (hs.2.symm ▸ hn))

/-! ## From the rules of one element to the whole check -/

theorem mem_base_violation (x : Ctx) (st : JsStatic) (c : Component)
    (hv : x.visits = fragVisits st c) (d : Diagnostic) (hw : watched d.code = true) :
    d ∈ x.base ↔ ∃ e, InTree c (.element e) ∧ Violation e d := by
  have no : ∀ {l : List Diagnostic}, Clean l → d ∈ l → False := fun h hd => by
    have := h d hd; rw [hw] at this; cases this
  rw [mem_base_iff x d hw, hv]
  constructor
  · rintro ⟨v, hv, h⟩
    obtain ⟨up, hf, -⟩ := fragVisits_place hv
    unfold Ctx.fragmentDiags at h
    dsimp only at h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨⟨n, i⟩, hn, h⟩ := List.mem_flatMap.mp h
      cases n with
      | element e =>
        exact ⟨e, ⟨up, _, hf, (List.mem_zipIdx' hn).2 ▸ List.getElem_mem _⟩,
          (mem_elementDiags_iff x v _ e d hw).mp h⟩
      | _ => exact (no (by dsimp only; snipclean) h).elim
    · exact (no (by snipclean) h).elim
  · rintro ⟨e, ⟨up, ns, hf, he⟩, h⟩
    obtain ⟨v, hv, rfl, -⟩ := place_fragVisits st hf
    refine ⟨v, hv, ?_⟩
    obtain ⟨i, hi, hg⟩ := List.getElem_of_mem he
    unfold Ctx.fragmentDiags
    refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨(.element e, i), ?_, ?_⟩)
    · rw [List.mem_zipIdx_iff_getElem?]; simp only [List.getElem?_eq_getElem hi, hg]
    · exact (mem_elementDiags_iff x v _ e d hw).mpr h

/-- **`check` reports one of the three codes at a span exactly when an element of the template, at
    any depth, requires it** (snippet.props.conflict, snippet.props.shadowing,
    snippet.props.let-conflict). -/
theorem check_violation_iff (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (d : Diagnostic) (hw : watched d.code = true) :
    d ∈ check syn st o c ↔ ∃ e, InTree c (.element e) ∧ Violation e d := by
  rw [mem_check_iff syn st o c d hw, mem_base_violation _ st c rfl d hw]
  constructor
  · rintro (h | ⟨r, _, h, _⟩)
    · exact h
    · exact (mem_base_violation _ st c rfl d hw).mp h
  · exact .inl

theorem notAwait (k : Code) (sp : Span) (h : Pkg08Async01.awaitCodes.contains k.name = false) :
    Pkg08Async01.isAwaitDiag ⟨.base k, sp⟩ = false := h

section
variable (u : UInput) (c : Component) (sp : Span)

/-- The same for the check that the executable runs. -/
theorem violation_iff (k : Code) (hw : watched k = true) :
    (⟨.base k, sp⟩ : UDiag) ∈ checkAsync u c ↔
      ∃ e, InTree c (.element e) ∧ Violation e (diag k sp) := by
  rw [checkAsync_other u c _ (by cases k <;> first | (cases hw; done) | exact notAwait _ sp (by decide +kernel)),
    mem_unified_iff u c k sp hw, check_violation_iff _ _ _ _ _ hw]

/-- **snippet.props.conflict**: `snippet_conflict` is reported exactly at the snippet blocks named
    `children` that are direct children of the content of a component, `svelte:component` or
    `svelte:self` element that also has a content node (`ConflictContent`). -/
theorem snippet_conflict_iff : (⟨.base .snippet_conflict, sp⟩ : UDiag) ∈ checkAsync u c ↔
    ∃ e b, InTree c (.element e) ∧ ComponentLike e ∧ SnippetChild e "children" b ∧ b.span = sp ∧
      ∃ n ∈ e.children, ConflictContent n := by
  rw [violation_iff u c sp _ rfl]
  constructor
  · rintro ⟨e, he, h⟩
    generalize hd : diag .snippet_conflict sp = d at h
    cases h with
    | @conflict b n h1 h2 h3 h4 =>
      cases hd; exact ⟨e, b, he, h1, h2, rfl, n, h3, h4⟩
    | _ => cases hd
  · rintro ⟨e, b, he, h1, h2, rfl, n, h3, h4⟩; exact ⟨e, he, .conflict h1 h2 h3 h4⟩

/-- **snippet.props.shadowing**: `snippet_shadowing_prop` is reported exactly at the snippet blocks
    that are direct children of the content of a component element, neither `svelte:component` nor
    `svelte:self`, that has an attribute or `bind:` directive of the same name. -/
theorem snippet_shadowing_iff : (⟨.base .snippet_shadowing_prop, sp⟩ : UDiag) ∈ checkAsync u c ↔
    ∃ e b, InTree c (.element e) ∧ e.form = .component ∧ .snippetBlock b ∈ e.children ∧
      b.span = sp ∧ NamesProp e b.name.name := by
  rw [violation_iff u c sp _ rfl]
  constructor
  · rintro ⟨e, he, h⟩
    generalize hd : diag .snippet_shadowing_prop sp = d at h
    cases h with
    | @shadowing b name h1 h2 h3 =>
      cases hd; exact ⟨e, b, he, h1, h2.1, rfl, h2.2 ▸ h3⟩
    | _ => cases hd
  · rintro ⟨e, b, he, h1, h2, rfl, h3⟩; exact ⟨e, he, .shadowing h1 ⟨h2, rfl⟩ h3⟩

/-- **snippet.props.let-conflict**: `let_directive_snippet_conflict` is reported exactly at the
    component, `svelte:component` and `svelte:self` elements without a `slot` attribute that have a
    `let:` directive and a snippet block named `children` as a direct child. -/
theorem let_conflict_iff :
    (⟨.base .let_directive_snippet_conflict, sp⟩ : UDiag) ∈ checkAsync u c ↔
      ∃ e b, InTree c (.element e) ∧ e.span = sp ∧ ComponentLike e ∧ ¬ HasAttr e "slot" ∧
        HasLet e ∧ SnippetChild e "children" b := by
  rw [violation_iff u c sp _ rfl]
  constructor
  · rintro ⟨e, he, h⟩
    generalize hd : diag .let_directive_snippet_conflict sp = d at h
    cases h with
    | @letConflict b h1 h2 h3 h4 =>
      cases hd; exact ⟨e, b, he, rfl, h1, h2, h3, h4⟩
    | _ => cases hd
  · rintro ⟨e, b, he, rfl, h1, h2, h3, h4⟩; exact ⟨e, he, .letConflict h1 h2 h3 h4⟩

end

/-! ## The clauses of the requirements about the kinds of nodes and attributes -/

/-- Text counts as content exactly when it has a code point other than the four of
    snippet.props.conflict, so `&nbsp;` (U+00A0) counts. -/
theorem conflictContent_text (t : Text) : ConflictContent (.text t) ↔
    ∃ ch ∈ t.data.toList, ch ≠ '\u0020' ∧ ch ≠ '\u0009' ∧ ch ≠ '\u000D' ∧ ch ≠ '\u000A' := by
  unfold ConflictContent OnlyWhiteSpace
  constructor
  · intro h
    have := h.2.2 t rfl
    simpa only [Classical.not_forall, not_or, exists_prop] using this
  · rintro ⟨ch, h, h1, h2, h3, h4⟩
    refine ⟨fun _ e => (nomatch e), fun _ e => (nomatch e), fun _ e ho => ?_⟩
    cases e
    rcases ho ch h with h | h | h | h <;> contradiction

/-- Every element counts, with a `slot` attribute or without. -/
theorem conflictContent_element (e : Element) : ConflictContent (.element e) :=
  ⟨fun _ e => (nomatch e), fun _ e => (nomatch e), fun _ e => (nomatch e)⟩

/-- Const tags and declaration tags count. -/
theorem conflictContent_tag (n : Node)
    (h : (∃ t, n = .constTag t) ∨ ∃ t, n = .declarationTag t) : ConflictContent n := by
  rcases h with ⟨t, rfl⟩ | ⟨t, rfl⟩ <;>
    exact ⟨fun _ e => (nomatch e), fun _ e => (nomatch e), fun _ e => (nomatch e)⟩

/-- Only the attributes and the `bind:` directives matter for snippet.props.shadowing: spread
    attributes, attachments and the other directives (`on:` and `let:` among them) can be removed. -/
theorem namesProp_filter (e : Element) (name : String) : NamesProp e name ↔
    NamesProp { e with attributes := e.attributes.filter (fun
      | .attribute _ => true | .directive d => d.kind == .bind | _ => false) } name := by
  unfold NamesProp
  simp only [List.mem_filter, and_true]
  refine or_congr Iff.rfl (exists_congr fun d => ?_)
  constructor
  · rintro ⟨h, hk, hn⟩; exact ⟨⟨h, (kind_beq _ _).mpr hk⟩, hk, hn⟩
  · rintro ⟨h, hk, hn⟩; exact ⟨h.1, hk, hn⟩

end SvelteStatic.Pkg10TemplateTags05
