/-
  Annex D.3 (SvelteStatic), package 91-annex-b-legacy-02: `slot_default_duplicate`,
  `slot_attribute_invalid_placement`, the `slot` attribute of slot elements, and the subcommand `check-slots` of `svelte-model`.

  * legacy.slot-attr.early.default-duplicate: `slot_default_duplicate_iff`
  * legacy.slot-attr.early.placement: `slot_placement_iff`
  * legacy.slot-attr.slot-element: `slot_element_free`, `slot_attr_cause`
  * legacy.slot.early.name, legacy.slot.early.name-default: `slot_name_valid`
  * `checkSlots_other`: the theorems of `Pkg91AnnexBLegacy02Check.lean` hold for `checkSlots`

  `check` reports `slot_default_duplicate` also when the only offending child is the child with
  `slot="default"` itself (`<C><D slot="default" /></C>`), and it takes text that consists of, for
  example, U+00A0 for white space. The requirement speaks about **another** direct child, and such
  text is content. `check` also reports `slot_attribute_invalid_placement` for `svelte:component` and
  `svelte:self` elements; their `slot` attribute is a prop, as for a component. `checkSlots` is `check`
  with these two codes computed again (`defaultDuplicates`, `placements`).
-/
import SvelteStatic.Pkg91AnnexBLegacy02Check
import SvelteStatic.Command

namespace SvelteStatic.Pkg91AnnexBLegacy02

open SvelteCore
open SvelteStatic.Pkg15Components02 (ComponentLike form_beq mem_ite)

/-! ## The definitions that `check-slots` runs -/

/-- The white space of a white space text: U+0009, U+000A, U+000C, U+000D and U+0020. Other code
    points, for example U+00A0, are content (sec-whitespace, markup.whitespace.nbsp). -/
def textSpace (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r' || c.toNat == 0x0C

/-- Whether a direct child `n` of a component element is default slot content next to a child with
    `slot="default"`: every node but a white space text and a regular element or `svelte:fragment`
    with a `slot` attribute. `anc` are the ancestors of the child
    (legacy.slot-attr.early.default-duplicate). -/
def isDefaultContent (anc : List Anc) : Node → Bool
  | .text t => !t.data.toList.all textSpace
  | .element ch =>
    !((ch.form == .regular && !Ctx.isSlotElement anc ch || ch.form == .special .fragment) &&
      (Ctx.attrValueOf ch.attributes "slot").isSome)
  | _ => true

/-- `slot_default_duplicate` for one element `e` in the ancestors `anc`: a child has
    `slot="default"` (and is not a slot element), and among the other children one is default slot
    content (legacy.slot-attr.early.default-duplicate). -/
def defaultDuplicates (anc : List Anc) (e : Element) : List Diagnostic :=
  let childAnc := Anc.element e.form e.name (attrNames e.attributes) :: anc
  if Ctx.isComponentForm e.form && e.children.zipIdx.any (fun (n, i) =>
      (Ctx.childSlotText childAnc n).any (·.1 == "default") &&
        (e.children.eraseIdx i).any (isDefaultContent childAnc)) then
    [diag .slot_default_duplicate e.span]
  else []

/-- `slot_attribute_invalid_placement` for one element `e` of the fragment `v`: a regular element,
    `svelte:element` or `svelte:fragment` with a `slot` attribute that is not directly in a snippet
    block, without an owner or with a component element as its owner that is not its parent
    (legacy.slot-attr.early.placement). -/
def placements (v : FragVisit) (e : Element) : List Diagnostic :=
  if (e.form == .regular && !Ctx.isSlotElement v.ancestors e || e.form == .special .element ||
      e.form == .special .fragment) && !(v.kind == .snippetBody) &&
      (Ctx.attrValueOf e.attributes "slot").isSome then
    match v.ancestors.find? ownerAnc with
    | none => [diag .slot_attribute_invalid_placement e.span]
    | some (.element f _ _) =>
      if Ctx.isComponentForm f &&
        !((match v.kind with | .children f _ _ => some f | _ => none).isSome &&
          v.ancestors.head?.any ownerAnc) then
        [diag .slot_attribute_invalid_placement e.span] else []
    | some _ => []
  else []

/-- The diagnostics of a component: those of `check`, with `slot_default_duplicate` computed by
    `defaultDuplicates` and `slot_attribute_invalid_placement` by `placements` for every element of the
    template. The subcommand `check-slots` runs this function. -/
def checkSlots (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component) :
    List Diagnostic :=
  (check syn st o c).filter (fun d =>
      d.code != .slot_default_duplicate && d.code != .slot_attribute_invalid_placement) ++
    (fragVisits st c).flatMap (fun v => v.nodes.flatMap (fun
      | .element e => defaultDuplicates v.ancestors e ++ placements v e
      | _ => []))

/-- The output of `check-slots` for one input, as for `check` (sec-annex-d-static-executable). -/
def runSlots (j : Lean.Json) : Except String Lean.Json := do
  let i : CheckInput ← Lean.fromJson? j
  let syn := i.«syntax».toJsSyntax
  let st := i.«static».toJsStatic
  let ds := checkSlots syn st i.options i.component ++ localConstDiags (i.localConst.getD [])
  return Lean.Json.mkObj
    [("mode", Lean.toJson (determineMode syn st i.options i.component)),
     ("diagnostics", Lean.Json.arr (ds.map Diagnostic.toJson).toArray)]

/-- The subcommand `check-slots` (sec-annex-d-core-executable). -/
def checkSlotsCommand : Command where
  name := "check-slots"
  summary := "static semantics: check, with slot_default_duplicate and " ++
    "slot_attribute_invalid_placement as sec-slot-attribute-early-errors defines them " ++
    "(input and output of check)"
  run j := match j with
    | .arr xs => do
      let outs ← xs.toList.mapM (fun x => match runSlots x with
        | .ok o => pure o
        | .error e => pure (Lean.Json.mkObj [("error", Lean.Json.str e)]))
      return Lean.Json.arr outs.toArray
    | _ => runSlots j

/-! ## legacy.slot-attr.early.default-duplicate -/

/-- "white space text": a text node whose value consists of white space
    (legacy.slot-attr.early.default-duplicate, `textSpace`). -/
def BlankText (n : Node) : Prop :=
  ∃ t, n = .text t ∧ ∀ ch ∈ t.data.toList,
    ch = ' ' ∨ ch = '\t' ∨ ch = '\n' ∨ ch = '\r' ∨ ch.toNat = 0x0C

/-- "a regular element or `svelte:fragment` that has a `slot` attribute"; a slot element is not a
    regular element (sec-classifyelement). -/
def SlottedChild (around : List Node) (n : Node) : Prop :=
  ∃ ch, n = .element ch ∧ (ch.form = .regular ∧ ¬ SlotElement around ch ∨
    ch.form = .special .fragment) ∧ HasAttr ch "slot"

theorem isDefaultContent_iff {around : List Node} {n : Node} :
    isDefaultContent (around.map ancOf) n = true ↔ ¬ BlankText n ∧ ¬ SlottedChild around n := by
  cases n with
  | text t =>
    have h1 : ¬ SlottedChild around (.text t) := by rintro ⟨_, h, _⟩; cases h
    have h2 : t.data.toList.all textSpace = true ↔ BlankText (.text t) := by
      rw [List.all_eq_true]
      constructor
      · intro h
        exact ⟨t, rfl, fun ch hc => by simpa [textSpace, or_assoc] using h ch hc⟩
      · rintro ⟨_, h, h'⟩ ch hc
        cases h; simpa [textSpace, or_assoc] using h' ch hc
    simp only [isDefaultContent, h1, not_false_eq_true, and_true]
    rw [Bool.not_eq_true', ← Bool.not_eq_true, h2]
  | element ch =>
    have h1 : ¬ BlankText (.element ch) := by rintro ⟨_, h, _⟩; cases h
    simp only [isDefaultContent, h1, not_false_eq_true, true_and]
    rw [Bool.not_eq_true', ← Bool.not_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true,
      Bool.not_eq_true', ← Bool.not_eq_true, slotElement_iff, form_beq, form_beq,
      Option.isSome_iff_exists]
    refine not_congr ?_
    constructor
    · rintro ⟨h, v, hv⟩
      exact ⟨ch, rfl, h, hasAttr_iff_exists.mpr ⟨v, attrValueOf_eq_some.mp hv⟩⟩
    · rintro ⟨_, h, h', ha⟩
      cases h
      obtain ⟨v, hv⟩ := hasAttr_iff_exists.mp ha
      exact ⟨h', v, attrValueOf_eq_some.mpr hv⟩
  | _ =>
    simp only [isDefaultContent, true_iff]
    exact ⟨(by rintro ⟨_, h, _⟩; cases h), (by rintro ⟨_, h, _⟩; cases h)⟩

/-- The other nodes of a list. -/
theorem split_erase {α : Type} {l : List α} {a : α} {i : Nat} (h : l[i]? = some a) :
    ∃ p r, l = p ++ a :: r ∧ l.eraseIdx i = p ++ r := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp h
  refine ⟨l.take i, l.drop (i + 1), ?_, List.eraseIdx_eq_take_drop_succ _ _⟩
  rw [← he, List.getElem_cons_drop, List.take_append_drop]

theorem mem_defaultDuplicates {around : List Node} {e : Element} {d : Diagnostic} :
    d ∈ defaultDuplicates (around.map ancOf) e ↔ ComponentLike e ∧
      (∃ a n b n' sp', e.children = a ++ n :: b ∧
        SlotText (.element e :: around) n "default" sp' ∧ n' ∈ a ++ b ∧ ¬ BlankText n' ∧
        ¬ SlottedChild (.element e :: around) n') ∧ d = diag .slot_default_duplicate e.span := by
  have ha : Anc.element e.form e.name (attrNames e.attributes) :: around.map ancOf =
      (Node.element e :: around).map ancOf := rfl
  unfold defaultDuplicates
  dsimp only
  rw [mem_ite, Bool.and_eq_true, componentForm_iff, ha, and_assoc]
  refine and_congr_right fun _ => and_congr_left' ?_
  rw [List.any_eq_true]
  constructor
  · rintro ⟨⟨n, i⟩, hn, h⟩
    rw [List.mem_zipIdx_iff_getElem?] at hn
    rw [Bool.and_eq_true] at h
    obtain ⟨p, r, hc, he⟩ := split_erase hn
    simp only at hc he h
    rw [he, List.any_eq_true] at h
    obtain ⟨h1, n', hn', h2⟩ := h
    cases ht : Ctx.childSlotText ((Node.element e :: around).map ancOf) n with
    | none => rw [ht] at h1; cases h1
    | some x =>
      obtain ⟨t, sp'⟩ := x
      rw [ht] at h1
      obtain rfl : t = "default" := by simpa using h1
      have h3 := isDefaultContent_iff.mp h2
      exact ⟨p, n, r, n', sp', hc, childSlotText_iff.mp ht, hn', h3.1, h3.2⟩
  · rintro ⟨p, n, r, n', sp', hc, h1, hn', h2, h3⟩
    refine ⟨(n, p.length), ?_, ?_⟩
    · rw [List.mem_zipIdx_iff_getElem?, hc]; simp
    · rw [Bool.and_eq_true, childSlotText_iff.mpr h1]
      refine ⟨by simp, List.any_eq_true.mpr ⟨n', ?_, isDefaultContent_iff.mpr ⟨h2, h3⟩⟩⟩
      have : e.children.eraseIdx p.length = p ++ r := by
        rw [hc, List.eraseIdx_append_of_length_le (Nat.le_refl _)]; simp
      simp only [this]; exact hn'

theorem mem_placements {up : List Step} {v : FragVisit} (hk : Knows up v) {e : Element}
    {d : Diagnostic} : d ∈ placements v e ↔
      (TakesSlot e ∧ ¬ SlotElement (nodesOf up) e ∧ ¬ ComponentLike e ∧
        ¬ ParentIs (nodesOf up) SnippetNode ∧ HasAttr e "slot" ∧ Misplaced (nodesOf up)) ∧
      d = diag .slot_attribute_invalid_placement e.span := by
  have hsl : Ctx.isSlotElement v.ancestors e = true ↔ SlotElement (nodesOf up) e := by
    rw [hk.ancestors]; exact slotElement_iff
  have hattr : (Ctx.attrValueOf e.attributes "slot").isSome = true ↔ HasAttr e "slot" := by
    rw [hasAttr_iff_exists, Option.isSome_iff_exists]; simp only [attrValueOf_eq_some]
  have hform : (e.form = .regular ∧ ¬ SlotElement (nodesOf up) e ∨ e.form = .special .element ∨
      e.form = .special .fragment) ↔
      TakesSlot e ∧ ¬ SlotElement (nodesOf up) e ∧ ¬ ComponentLike e := by
    constructor
    · rintro (⟨h, h'⟩ | h | h)
      · exact ⟨.inl h, h', by rintro (h1 | h1 | h1) <;> rw [h] at h1 <;> cases h1⟩
      · exact ⟨.inr (.inl h), fragment_not_slot h,
          by rintro (h1 | h1 | h1) <;> rw [h] at h1 <;> cases h1⟩
      · exact ⟨.inr (.inr (.inr h)), fragment_not_slot h,
          by rintro (h1 | h1 | h1) <;> rw [h] at h1 <;> cases h1⟩
    · rintro ⟨h | h | h | h, h1, h2⟩
      · exact .inl ⟨h, h1⟩
      · exact .inr (.inl h)
      · exact absurd h h2
      · exact .inr (.inr h)
  have hcond : ((e.form == .regular && !Ctx.isSlotElement v.ancestors e ||
      e.form == .special .element || e.form == .special .fragment) && !(v.kind == .snippetBody) &&
      (Ctx.attrValueOf e.attributes "slot").isSome) = true ↔
      (TakesSlot e ∧ ¬ SlotElement (nodesOf up) e ∧ ¬ ComponentLike e) ∧
        ¬ ParentIs (nodesOf up) SnippetNode ∧ HasAttr e "slot" := by
    rw [Bool.and_eq_true, Bool.and_eq_true, hattr, Bool.or_eq_true, Bool.or_eq_true,
      Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, hsl, form_beq, form_beq, form_beq,
      Bool.not_eq_true', ← Bool.not_eq_true, parent_snippet hk, or_assoc, hform, and_assoc]
  unfold placements
  constructor
  · intro h
    split at h
    · rename_i hc
      obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := hcond.mp hc
      obtain ⟨h6, h7⟩ := (misplaced_iff hk _ d).mp h
      exact ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7⟩
    · cases h
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7⟩
    rw [ite_eq_left (hcond.mpr ⟨⟨h1, h2, h3⟩, h4, h5⟩)]
    exact (misplaced_iff hk _ d).mpr ⟨h6, h7⟩

section
variable (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)

/-- What `checkSlots` reports: the other codes of `check`, and the two rules at every element. -/
theorem mem_checkSlots (d : Diagnostic) : d ∈ checkSlots syn st o c ↔
    (d ∈ check syn st o c ∧ d.code ≠ .slot_default_duplicate ∧
      d.code ≠ .slot_attribute_invalid_placement) ∨
    ∃ up l e, Occurs c up l e ∧ (d ∈ defaultDuplicates ((nodesOf up).map ancOf) e ∨
      (TakesSlot e ∧ ¬ SlotElement (nodesOf up) e ∧ ¬ ComponentLike e ∧
        ¬ ParentIs (nodesOf up) SnippetNode ∧ HasAttr e "slot" ∧ Misplaced (nodesOf up)) ∧
      d = diag .slot_attribute_invalid_placement e.span) := by
  unfold checkSlots
  rw [List.mem_append, List.mem_filter]
  refine or_congr (by simp) ?_
  constructor
  · intro h1
    obtain ⟨v, hv, h1⟩ := List.mem_flatMap.mp h1
    obtain ⟨n, hn, h1⟩ := List.mem_flatMap.mp h1
    cases n with
    | element e =>
      obtain ⟨up, hf, hk⟩ := fragVisits_place hv
      obtain ⟨l, r, hs⟩ := List.append_of_mem hn
      simp only [List.mem_append, mem_placements hk, hk.ancestors] at h1
      exact ⟨up, l, e, ⟨r, hs ▸ hf⟩, h1⟩
    | _ => cases h1
  · rintro ⟨up, l, e, ⟨r, hf⟩, h⟩
    obtain ⟨v, hv, hn, hk⟩ := place_fragVisits st hf
    refine List.mem_flatMap.mpr ⟨v, hv, List.mem_flatMap.mpr ⟨.element e, by rw [hn]; simp, ?_⟩⟩
    simp only [List.mem_append, mem_placements hk, hk.ancestors]
    exact h

/-- `checkSlots` differs from `check` only in `slot_default_duplicate` and
    `slot_attribute_invalid_placement`: every theorem about another code in `check` holds for
    `checkSlots`. -/
theorem checkSlots_other (d : Diagnostic) (h : d.code ≠ .slot_default_duplicate ∧
    d.code ≠ .slot_attribute_invalid_placement) :
    d ∈ checkSlots syn st o c ↔ d ∈ check syn st o c := by
  rw [mem_checkSlots]
  constructor
  · rintro (h1 | ⟨_, _, _, _, h1 | ⟨_, rfl⟩⟩)
    · exact h1.1
    · obtain ⟨_, _, rfl⟩ := mem_defaultDuplicates.mp h1
      exact absurd rfl h.1
    · exact absurd rfl h.2
  · exact fun h1 => .inl ⟨h1, h⟩

/-- **legacy.slot-attr.early.placement**: `checkSlots` reports `slot_attribute_invalid_placement`
    exactly for the regular elements, `svelte:element` and `svelte:fragment` elements (not slot
    elements, not component elements) with a `slot` attribute whose parent is not a snippet block and
    whose owner does not exist or is a component, `svelte:component` or `svelte:self` that is not the
    parent. -/
theorem slot_placement_iff (sp : Span) :
    diag .slot_attribute_invalid_placement sp ∈ checkSlots syn st o c ↔
    ∃ up l e, Occurs c up l e ∧ e.span = sp ∧ TakesSlot e ∧ ¬ SlotElement (nodesOf up) e ∧
      ¬ ComponentLike e ∧ ¬ ParentIs (nodesOf up) SnippetNode ∧ HasAttr e "slot" ∧
      Misplaced (nodesOf up) := by
  rw [mem_checkSlots]
  constructor
  · rintro (⟨_, _, h⟩ | ⟨up, l, e, ho, h1 | ⟨h, hd⟩⟩)
    · exact absurd rfl h
    · obtain ⟨_, _, hd⟩ := mem_defaultDuplicates.mp h1; cases hd
    · cases hd; exact ⟨up, l, e, ho, rfl, h⟩
  · rintro ⟨up, l, e, ho, rfl, h⟩
    exact .inr ⟨up, l, e, ho, .inr ⟨h, rfl⟩⟩

/-- **legacy.slot-attr.early.default-duplicate**: `checkSlots` reports `slot_default_duplicate`
    exactly for the component elements that have a direct child with `slot="default"` and another
    direct child that is not white space text and is not a regular element or `svelte:fragment` with
    a `slot` attribute. Any other node counts: `defaultContent_forms`. -/
theorem slot_default_duplicate_iff (sp : Span) :
    diag .slot_default_duplicate sp ∈ checkSlots syn st o c ↔
      ∃ up l e, Occurs c up l e ∧ e.span = sp ∧ ComponentLike e ∧
        ∃ a n b n' sp', e.children = a ++ n :: b ∧
          SlotText (.element e :: nodesOf up) n "default" sp' ∧ n' ∈ a ++ b ∧ ¬ BlankText n' ∧
          ¬ SlottedChild (.element e :: nodesOf up) n' := by
  rw [mem_checkSlots]
  constructor
  · rintro (⟨_, h, _⟩ | ⟨up, l, e, ho, h1 | ⟨_, hd⟩⟩)
    · exact absurd rfl h
    · obtain ⟨h2, h3, hd⟩ := mem_defaultDuplicates.mp h1
      cases hd
      exact ⟨up, l, e, ho, rfl, h2, h3⟩
    · cases hd
  · rintro ⟨up, l, e, ho, rfl, h2, h3⟩
    exact .inr ⟨up, l, e, ho, .inl (mem_defaultDuplicates.mpr ⟨h2, h3, rfl⟩)⟩

/-- "Any other node, including a component, `svelte:element` or slot element with a `slot` attribute,
    or a comment, causes the error" (legacy.slot-attr.early.default-duplicate). A comment is a node
    of the fragment whatever `preserveComments` says; that option is not read. -/
theorem defaultContent_forms (around : List Node) (n : Node)
    (h : (∃ cm, n = .comment cm) ∨ (∃ t, n = .expressionTag t) ∨ (∃ b, n = .snippetBlock b) ∨
      (∃ b, n = .ifBlock b) ∨ (∃ b, n = .eachBlock b) ∨ (∃ t, n = .renderTag t) ∨
      ∃ e, n = .element e ∧ (ComponentLike e ∨ e.form = .special .element ∨ SlotElement around e ∨
        ¬ HasAttr e "slot")) :
    ¬ BlankText n ∧ ¬ SlottedChild around n := by
  rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨e, rfl, h⟩
  iterate 6
    exact ⟨(by rintro ⟨_, h, _⟩; cases h), (by rintro ⟨_, h, _⟩; cases h)⟩
  refine ⟨(by rintro ⟨_, h, _⟩; cases h), ?_⟩
  rintro ⟨_, h', h2, h3⟩
  cases h'
  rcases h with (h | h | h) | h | h | h
  any_goals (rcases h2 with ⟨h2, _⟩ | h2 <;> rw [h] at h2 <;> cases h2)
  · rcases h2 with ⟨_, h2⟩ | h2
    · exact h2 h
    · exact fragment_not_slot h2 h
  · exact h h3

/-! ## One element -/

/-- No two elements of the template have the same span. This holds for the abstract syntax of a source
    text, whose elements stand at different places; the generator of the tests checks it for every
    test. -/
def DistinctElements (c : Component) : Prop :=
  ∀ up l e up' l' e', Occurs c up l e → Occurs c up' l' e' → e.span = e'.span →
    up = up' ∧ l = l' ∧ e = e'

/-- A child element of an element of the template is an element of the template. -/
theorem Occurs.child {c : Component} {up : List Step} {l a b : List Node} {e x : Element}
    (h : Occurs c up l e) (hc : e.children = a ++ .element x :: b) :
    Occurs c (⟨l, .element e⟩ :: up) a x := by
  obtain ⟨r, hf⟩ := h
  refine ⟨b, ?_⟩
  rw [← hc]
  exact .nested hf (List.mem_singleton.mpr rfl)

/-- **"Any other text, including `Default`, is a valid name"** (legacy.slot.early.name-default,
    legacy.slot.early.name): a slot element whose `name` attribute is a text other than `default` has
    neither error, and neither has a slot element without a `name` attribute. -/
theorem slot_name_valid (hd : DistinctElements c) {up : List Step} {l : List Node} {e : Element}
    (ho : Occurs c up l e) (h : ∀ v, AttrIs e "name" v → ∃ t, IsText v t ∧ t ≠ "default") :
    diag .slot_element_invalid_name e.span ∉ checkSlots syn st o c ∧
      diag .slot_element_invalid_name_default e.span ∉ checkSlots syn st o c := by
  constructor <;> rw [checkSlots_other _ _ _ _ _ (by simp [diag])]
  · rw [slot_name_iff]
    rintro ⟨up', l', e', v, ho', hs, _, h1, h2⟩
    obtain ⟨rfl, rfl, rfl⟩ := hd _ _ _ _ _ _ ho' ho hs
    obtain ⟨t, ht, _⟩ := h v h1; exact h2 ⟨t, ht⟩
  · rw [slot_name_default_iff]
    rintro ⟨up', l', e', v, ho', hs, _, h1, h2⟩
    obtain ⟨rfl, rfl, rfl⟩ := hd _ _ _ _ _ _ ho' ho hs
    obtain ⟨t, ht, hn⟩ := h v h1; exact hn (isText_unique ht h2)

/-- **legacy.slot-attr.slot-element**, the errors at the element: whatever its `slot` attribute is and
    wherever it stands, a slot element has none of the errors of the clause. -/
theorem slot_element_free (hd : DistinctElements c) {up : List Step} {l : List Node} {e : Element}
    (ho : Occurs c up l e) (hs : SlotElement (nodesOf up) e) :
    diag .slot_attribute_invalid e.span ∉ checkSlots syn st o c ∧
      diag .slot_attribute_invalid_placement e.span ∉ checkSlots syn st o c ∧
      diag .slot_attribute_duplicate e.span ∉ checkSlots syn st o c ∧
      diag .slot_default_duplicate e.span ∉ checkSlots syn st o c := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [checkSlots_other _ _ _ _ _ (by simp [diag]), slot_static_iff]
    rintro ⟨up', l', e', v, ho', hsp, _, h1, _⟩
    obtain ⟨rfl, rfl, rfl⟩ := hd _ _ _ _ _ _ ho' ho hsp
    exact h1 hs
  · rw [slot_placement_iff]
    rintro ⟨up', l', e', ho', hsp, _, h1, _⟩
    obtain ⟨rfl, rfl, rfl⟩ := hd _ _ _ _ _ _ ho' ho hsp
    exact h1 hs
  · rw [checkSlots_other _ _ _ _ _ (by simp [diag]), slot_duplicate_iff]
    rintro ⟨up', l', p, a, n, m, n', r, t, sp', ho', _, hc, _, x, v, rfl, h1, _, _, hsp⟩
    have hx := ho'.child (a := a ++ n :: m) (x := x) (b := r) (by rw [hc]; simp)
    obtain ⟨rfl, rfl, rfl⟩ := hd _ _ _ _ _ _ hx ho hsp
    exact h1 hs
  · rw [slot_default_duplicate_iff]
    rintro ⟨up', l', p, ho', hsp, hp, _⟩
    obtain ⟨rfl, rfl, rfl⟩ := hd _ _ _ _ _ _ ho' ho hsp
    obtain ⟨hf, _⟩ := hs
    rcases hp with h | h | h <;> rw [hf] at h <;> cases h

/-- **legacy.slot-attr.slot-element**, the causes: every error of the clause is caused by the `slot`
    attribute of an element that is not a slot element. The error is at that element, or that element
    is a direct child, with a text as its `slot` attribute, of the component element at which the
    error is. So a slot element with the same value as a sibling, with an expression value, or
    outside a component is never the reason. -/
theorem slot_attr_cause {code : Code} {sp : Span}
    (hc : code = .slot_attribute_invalid ∨ code = .slot_attribute_invalid_placement ∨
      code = .slot_attribute_duplicate ∨ code = .slot_default_duplicate)
    (h : diag code sp ∈ checkSlots syn st o c) :
    ∃ up l e, Occurs c up l e ∧ ¬ SlotElement (nodesOf up) e ∧ HasAttr e "slot" ∧
      (e.span = sp ∨ ∃ p rest, nodesOf up = .element p :: rest ∧ ComponentLike p ∧ p.span = sp ∧
        ∃ v, AttrIs e "slot" v ∧ IsText v "default") := by
  rcases hc with rfl | rfl | rfl | rfl
  · rw [checkSlots_other _ _ _ _ _ (by simp [diag]), slot_static_iff] at h
    obtain ⟨up, l, e, v, ho, hsp, _, h1, _, h2, _⟩ := h
    exact ⟨up, l, e, ho, h1, hasAttr_iff_exists.mpr ⟨v, h2⟩, .inl hsp⟩
  · rw [slot_placement_iff] at h
    obtain ⟨up, l, e, ho, hsp, _, h1, _, _, h2, _⟩ := h
    exact ⟨up, l, e, ho, h1, h2, .inl hsp⟩
  · rw [checkSlots_other _ _ _ _ _ (by simp [diag]), slot_duplicate_iff] at h
    obtain ⟨up, l, p, a, n, m, n', r, t, sp', ho, _, hch, _, x, v, rfl, h1, h2, _, hsp⟩ := h
    exact ⟨_, _, x, ho.child (a := a ++ n :: m) (b := r) (by rw [hch]; simp), h1,
      hasAttr_iff_exists.mpr ⟨v, h2⟩, .inl hsp⟩
  · rw [slot_default_duplicate_iff] at h
    obtain ⟨up, l, p, ho, hsp, hp, a, n, b, n', sp', hch, ⟨x, v, rfl, h1, h2, h3, _⟩, _⟩ := h
    exact ⟨_, a, x, ho.child hch, h1, hasAttr_iff_exists.mpr ⟨v, h2⟩,
      .inr ⟨p, nodesOf up, rfl, hp, hsp, v, h2, h3⟩⟩

end

end SvelteStatic.Pkg91AnnexBLegacy02
