/-
  Annex D.3 (SvelteStatic): dynamic values in the accessibility diagnostics (a11y.attr.dynamic,
  sec-a11y-staticvalue; package 92-annex-c-diagnostics-01).

  - `staticValue_dynamic`: StaticValue is null for every value that contains an expression.
  - `elementWarnings_static`: the checks of an element read the values of attributes (its own, and
    those of the elements inside it) only through StaticValue: two elements that agree on names
    and static values have the same warnings. `elementWarnings_dynamic` is the case where dynamic
    values are replaced by other dynamic values.
  - `a11yRaw_static`, `a11yWarnings_static`: the same for all the checked elements of a component.
  - `dynamic_no_value_warning`: no value-validation warning for a dynamic value.
-/
import SvelteStatic.Pkg92AnnexCDiagnostics01

namespace SvelteStatic.Pkg92AnnexCDiagnostics01

open SvelteCore SvelteStatic.A11y

/-! ## StaticValue of a dynamic value -/

/-- a11y.attr.dynamic, sec-a11y-staticvalue: "a value that contains an expression [...] is dynamic:
    its static value is null". -/
theorem staticValue_dynamic (a : Attribute) (h : Dynamic a) : staticValue (some a) = .null := by
  obtain ⟨e, sp, h⟩ := h
  rw [staticValue_null]
  refine ⟨fun hn => ?_, ?_⟩
  · rw [hn] at h; simp [AttrValue.chunkList] at h
  · rintro s ⟨q, raw, sp', hv⟩
    rw [hv] at h; simp [AttrValue.chunkList] at h

/-- The converse, for the values that a source text gives (a value has a chunk, and two texts are
    never adjacent, so a value without an expression is one text chunk): the static value is null
    only when the value is dynamic. -/
theorem dynamic_of_null (a : Attribute) (h : staticValue (some a) = .null)
    (hne : ∀ q, a.value ≠ .chunks q [])
    (hadj : ∀ pre t1 d1 s1 t2 d2 s2 post,
      a.value.chunkList ≠ pre ++ Chunk.text t1 d1 s1 :: Chunk.text t2 d2 s2 :: post) :
    Dynamic a := by
  rw [staticValue_null] at h
  obtain ⟨h1, h2⟩ := h
  unfold Dynamic
  cases hv : a.value with
  | boolean => exact absurd hv h1
  | expression e b sp => exact ⟨e, sp, by simp [AttrValue.chunkList]⟩
  | chunks q cs =>
    simp only [hv, AttrValue.chunkList] at hadj ⊢
    match cs, hv, hadj with
    | [], hv, _ => exact absurd hv (hne q)
    | .expression e sp :: _, _, _ => exact ⟨e, sp, by simp⟩
    | [.text raw d sp], hv, _ => exact absurd ⟨q, raw, sp, hv⟩ (h2 d)
    | .text _ _ _ :: .expression e sp :: _, _, _ => exact ⟨e, sp, by simp⟩
    | .text t1 d1 s1 :: .text t2 d2 s2 :: post, _, hadj =>
      exact absurd rfl (hadj [] t1 d1 s1 t2 d2 s2 post)

/-! ## The checks read a value only through StaticValue -/

/-- Two attributes with the same name and the same StaticValue, both event attributes or both
    plain (sec-a11y-attribute-model). -/
structure AttrSim (a a' : Attribute) : Prop where
  name : a.name = a'.name
  value : staticValue (some a) = staticValue (some a')
  event : Ctx.isEventAttribute a = Ctx.isEventAttribute a'

/-- Two attributes whose names agree and whose values are both dynamic are similar, unless one is
    an event attribute and the other is not (`onclick={f}` and `onclick="a{f}"`). -/
theorem AttrSim.of_dynamic {a a' : Attribute} (hn : a.name = a'.name) (h : Dynamic a)
    (h' : Dynamic a') (he : Ctx.isEventAttribute a = Ctx.isEventAttribute a') : AttrSim a a' :=
  ⟨hn, by rw [staticValue_dynamic a h, staticValue_dynamic a' h'], he⟩

/-- Similar items of a start tag: the same item, or similar attributes. -/
inductive ItemSim : AttrItem → AttrItem → Prop where
  | refl (i : AttrItem) : ItemSim i i
  | attr {a a' : Attribute} : AttrSim a a' → ItemSim (.attribute a) (.attribute a')

/-- Lists that are related element by element. -/
inductive ListSim {α : Type} (R : α → α → Prop) : List α → List α → Prop where
  | nil : ListSim R [] []
  | cons {x y : α} {xs ys : List α} : R x y → ListSim R xs ys → ListSim R (x :: xs) (y :: ys)

mutual

/-- Similar nodes: the same node, or two nodes that differ only in the values of similar
    attributes, on themselves and on the elements inside them at any depth, inside blocks and
    snippets too. -/
inductive NodeSim : Node → Node → Prop where
  | refl (n : Node) : NodeSim n n
  | element {form : ElementForm} {name : String} {nsp sp : Span} {attrs attrs' : List AttrItem}
      {ch ch' : List Node} {ending : ElementEnd} :
      ListSim ItemSim attrs attrs' → NodesSim ch ch' →
      NodeSim (.element ⟨form, name, nsp, attrs, ch, ending, sp⟩)
        (.element ⟨form, name, nsp, attrs', ch', ending, sp⟩)
  | ifBlock {bs bs' : List IfBranch} {alt alt' : Option (List Node)} {sp : Span} :
      BranchesSim bs bs' → OptSim alt alt' →
      NodeSim (.ifBlock ⟨bs, alt, sp⟩) (.ifBlock ⟨bs', alt', sp⟩)
  | eachBlock {x : Js} {ctx : Option Js} {ix : Option Ident} {key : Option Js}
      {body body' : List Node} {alt alt' : Option (List Node)} {sp : Span} :
      NodesSim body body' → OptSim alt alt' →
      NodeSim (.eachBlock ⟨x, ctx, ix, key, body, alt, sp⟩) (.eachBlock ⟨x, ctx, ix, key, body', alt', sp⟩)
  | awaitBlock {x : Js} {p p' : Option (List Node)} {t t' c c' : Option AwaitClause} {sp : Span} :
      OptSim p p' → ClauseSim t t' → ClauseSim c c' →
      NodeSim (.awaitBlock ⟨x, p, t, c, sp⟩) (.awaitBlock ⟨x, p', t', c', sp⟩)
  | keyBlock {x : Js} {body body' : List Node} {sp : Span} : NodesSim body body' →
      NodeSim (.keyBlock ⟨x, body, sp⟩) (.keyBlock ⟨x, body', sp⟩)
  | snippetBlock {name : Ident} {tp : Option String} {ps : Js} {body body' : List Node}
      {sp : Span} : NodesSim body body' →
      NodeSim (.snippetBlock ⟨name, tp, ps, body, sp⟩) (.snippetBlock ⟨name, tp, ps, body', sp⟩)

/-- Similar child nodes. -/
inductive NodesSim : List Node → List Node → Prop where
  | nil : NodesSim [] []
  | cons {n n' : Node} {ns ns' : List Node} : NodeSim n n' → NodesSim ns ns' →
      NodesSim (n :: ns) (n' :: ns')

/-- Similar optional fragments. -/
inductive OptSim : Option (List Node) → Option (List Node) → Prop where
  | none : OptSim none none
  | some {l l' : List Node} : NodesSim l l' → OptSim (some l) (some l')

/-- Similar branches of an if block. -/
inductive BranchesSim : List IfBranch → List IfBranch → Prop where
  | nil : BranchesSim [] []
  | cons {t : Js} {b b' : List Node} {sp : Span} {bs bs' : List IfBranch} : NodesSim b b' →
      BranchesSim bs bs' → BranchesSim (⟨t, b, sp⟩ :: bs) (⟨t, b', sp⟩ :: bs')

/-- Similar optional clauses of an await block. -/
inductive ClauseSim : Option AwaitClause → Option AwaitClause → Prop where
  | none : ClauseSim none none
  | some {p : Option Js} {b b' : List Node} {o : Bool} {sp : Span} : NodesSim b b' →
      ClauseSim (some ⟨p, b, o, sp⟩) (some ⟨p, b', o, sp⟩)

end

/-- Similar checked elements: the same element with the same ancestors, but for the values of
    similar attributes. -/
structure ElemSim (E E' : Elem) : Prop where
  node : NodeSim (.element E.e) (.element E'.e)
  anc : E.anc = E'.anc

theorem ListSim.of_refl {α : Type} {R : α → α → Prop} (h : ∀ x, R x x) : ∀ l, ListSim R l l
  | [] => .nil
  | x :: l => .cons (h x) (ListSim.of_refl h l)

theorem NodesSim.of_refl : ∀ l, NodesSim l l
  | [] => .nil
  | x :: l => .cons (.refl x) (NodesSim.of_refl l)

/-- What similar elements have in common. -/
theorem elementSim_parts {e e' : Element} (h : NodeSim (.element e) (.element e')) :
    e.form = e'.form ∧ e.name = e'.name ∧ e.span = e'.span ∧
      ListSim ItemSim e.attributes e'.attributes ∧ NodesSim e.children e'.children := by
  cases h with
  | refl => exact ⟨rfl, rfl, rfl, ListSim.of_refl .refl _, NodesSim.of_refl _⟩
  | element h1 h2 => exact ⟨rfl, rfl, rfl, h1, h2⟩

/-- Similar attributes both have the value `default` or neither has it. -/
theorem isDefaultText_sim {a a' : Attribute} (h : AttrSim a a') :
    isDefaultText a.value = isDefaultText a'.value := by
  have key : ∀ a : Attribute, isDefaultText a.value = (staticValue (some a) == .str "default") := by
    intro a
    unfold staticValue
    dsimp only
    split
    · rename_i hv; rw [hv]; rfl
    · rename_i d _ hv
      rw [hv]
      by_cases hd : d = "default"
      · subst hd; rw [beq_self_eq_true]; exact beq_self_eq_true ("default" : String)
      · have h1 : (d == "default") = false := by simpa using hd
        have h2 : (SValue.str d == .str "default") = false := by
          rw [beq_eq_false_iff_ne]; intro h; cases h; exact hd rfl
        exact h1.trans h2.symm
    · rename_i hn
      unfold isDefaultText
      split
      · rename_i hv; exact absurd hv (hn _ _ _ _)
      · rfl
  rw [key, key, h.value]

theorem attrNames_sim {l l' : List AttrItem} (h : ListSim ItemSim l l') : attrNames l = attrNames l' := by
  unfold attrNames
  congr 1
  · induction h with
    | nil => rfl
    | cons hx _ ih =>
      cases hx with
      | refl => simp only [List.filterMap_cons, ih]
      | attr ha => simp only [List.filterMap_cons, ih, ha.name]
  · induction h with
    | nil => rfl
    | cons hx _ ih =>
      cases hx with
      | refl => simp only [List.filterMap_cons, ih]
      | attr ha => simp only [List.filterMap_cons, ih, ha.name, isDefaultText_sim ha]

theorem itemsHave_sim {l l' : List AttrItem} (h : ListSim ItemSim l l') (n : String) :
    itemsHave l n = itemsHave l' n := by
  induction h with
  | nil => rfl
  | cons hx _ ih =>
    unfold itemsHave at ih ⊢
    cases hx with
    | refl => simp only [List.any_cons, ih]
    | attr ha => simp only [List.any_cons, ih, ha.name]

/-- A Boolean of an item that is the same for similar attributes. -/
theorem any_sim {l l' : List AttrItem} (h : ListSim ItemSim l l') (f : AttrItem → Bool)
    (hf : ∀ a a', AttrSim a a' → f (.attribute a) = f (.attribute a')) : l.any f = l'.any f := by
  induction h with
  | nil => rfl
  | cons hx _ ih =>
    cases hx with
    | refl => simp only [List.any_cons, ih]
    | attr ha => simp only [List.any_cons, ih, hf _ _ ha]

section
variable {E E' : Elem} (h : ElemSim E E')
include h

theorem sim_dynamic : E.dynamic = E'.dynamic := by
  simp only [Elem.dynamic, (elementSim_parts h.node).1]

theorem sim_tag : E.tag = E'.tag := by
  simp only [Elem.tag, sim_dynamic h, (elementSim_parts h.node).2.1]

theorem sim_hasSpread : E.hasSpread = E'.hasSpread :=
  any_sim (elementSim_parts h.node).2.2.2.1 _ (fun _ _ _ => rfl)

theorem sim_contentEditable : E.contentEditableBinding = E'.contentEditableBinding :=
  any_sim (elementSim_parts h.node).2.2.2.1 _ (fun _ _ _ => rfl)

theorem sim_plain : ListSim AttrSim E.plain E'.plain := by
  have hl := (elementSim_parts h.node).2.2.2.1
  unfold Elem.plain
  revert hl
  generalize E.e.attributes = l
  generalize E'.e.attributes = l'
  intro hl
  induction hl with
  | nil => exact .nil
  | @cons x y xs ys hx _ ih =>
    cases hx with
    | refl =>
      simp only [List.filterMap_cons]
      split
      · exact ih
      · exact .cons ⟨rfl, rfl, rfl⟩ ih
    | @attr a a' ha =>
      simp only [List.filterMap_cons, ← ha.event]
      cases Ctx.isEventAttribute a
      · exact .cons ha ih
      · exact ih

theorem sim_handlers : E.handlers = E'.handlers := by
  have hl := (elementSim_parts h.node).2.2.2.1
  unfold Elem.handlers
  revert hl
  generalize E.e.attributes = l
  generalize E'.e.attributes = l'
  intro hl
  induction hl with
  | nil => rfl
  | cons hx _ ih =>
    cases hx with
    | refl => simp only [List.filterMap_cons, ih]
    | attr ha => simp only [List.filterMap_cons, ← ha.event, ← ha.name, ih]

theorem sim_has (n : String) : E.has n = E'.has n := by
  apply has_congr
  have hp := sim_plain h
  revert hp
  generalize E.plain = l
  generalize E'.plain = l'
  intro hp
  induction hp with
  | nil => rfl
  | cons hx _ ih => simp only [List.map_cons, hx.name, ih]

theorem sim_sv (n : String) : E.sv n = E'.sv n := by
  have hp := sim_plain h
  unfold Elem.sv Elem.attr
  revert hp
  generalize E.plain = l
  generalize E'.plain = l'
  intro hp
  induction hp with
  | nil => rfl
  | cons hx _ ih =>
    simp only [List.find?_cons, ← hx.name]
    split
    · exact hx.value
    · exact ih

theorem sim_stv (n : String) : E.stv n = E'.stv n := by
  have := sim_sv h n
  unfold Elem.sv at this
  simp only [Elem.stv, staticTextValue, this]

theorem sim_closest (names : List String) : closestAncestorIn E names = closestAncestorIn E' names := by
  simp only [closestAncestorIn, h.anc]

theorem sim_interactivity : interactivity E = interactivity E' := by
  simp only [interactivity, sim_tag h, sim_has h]

theorem sim_implicitRole : implicitRole E = implicitRole E' := by
  simp only [implicitRole, sim_tag h, sim_has h, sim_stv h]

theorem sim_effectiveRole : effectiveRole E = effectiveRole E' := by
  simp only [effectiveRole, sim_stv h]

theorem sim_isHidden : isHidden E = isHidden E' := by
  simp only [isHidden, sim_has h, sim_sv h]

theorem sim_hasDisabled : hasDisabled E = hasDisabled E' := by
  simp only [hasDisabled, sim_sv h]

theorem sim_labelled : labelled E = labelled E' := by
  simp only [labelled, sim_has h]

theorem sim_handles (hs : List String) : E.handles hs = E'.handles hs := by
  simp only [Elem.handles, sim_handlers h]

theorem sim_isSemantic (t : String) : isSemanticRoleElement t E = isSemanticRoleElement t E' := by
  simp only [isSemanticRoleElement, sim_dynamic h, sim_tag h, sim_sv h]

end

mutual

/-- HasAccessibleContent reads only the names of the attributes of descendants
    (sec-a11y-hascontent). -/
theorem contentNode_sim (orc : JsText) (anc : List Anc) {n n' : Node} (h : NodeSim n n') :
    contentNode orc anc n = contentNode orc anc n' := by
  match h with
  | .refl _ => rfl
  | .element (form := form) (name := name) ha hc =>
    simp only [contentNode, contentElement, isRegular, Ctx.isSlotElement, Ctx.isTitleElement,
      itemsHave_sim ha, attrNames_sim ha]
    rw [contentNodes_sim orc _ hc]
    rfl
  | .ifBlock .. | .eachBlock .. | .awaitBlock .. | .keyBlock .. | .snippetBlock .. =>
    simp only [contentNode]

theorem contentNodes_sim (orc : JsText) (anc : List Anc) {l l' : List Node} (h : NodesSim l l') :
    contentNodes orc anc l = contentNodes orc anc l' := by
  match h with
  | .nil => rfl
  | .cons hn hl =>
    simp only [contentNodes]
    rw [contentNode_sim orc anc hn, contentNodes_sim orc anc hl]

end

mutual

/-- HasLabelableDescendant reads only names (sec-a11y-haslabelable). -/
theorem anyIn_sim {n n' : Node} (h : NodeSim n n') :
    labelableNode n = labelableNode n' ∧ anyIn labelableNode n = anyIn labelableNode n' := by
  match h with
  | .refl _ => exact ⟨rfl, rfl⟩
  | .element ha hc =>
    refine ⟨rfl, ?_⟩
    simp only [anyIn, anyInElement]
    exact anyDesc_sim hc
  | .ifBlock hb ha =>
    refine ⟨rfl, ?_⟩
    simp only [anyIn, anyInIf]
    rw [anyInBranches_sim hb, anyInOpt_sim ha]
  | .eachBlock hb ha =>
    refine ⟨rfl, ?_⟩
    simp only [anyIn, anyInEach]
    rw [anyDesc_sim hb, anyInOpt_sim ha]
  | .awaitBlock hp ht hc =>
    refine ⟨rfl, ?_⟩
    simp only [anyIn, anyInAwait]
    rw [anyInOpt_sim hp, anyInClause_sim ht, anyInClause_sim hc]
  | .keyBlock hb =>
    refine ⟨rfl, ?_⟩
    simp only [anyIn, anyInKey]
    exact anyDesc_sim hb
  | .snippetBlock hb =>
    refine ⟨rfl, ?_⟩
    simp only [anyIn, anyInSnippet]
    exact anyDesc_sim hb

theorem anyDesc_sim {l l' : List Node} (h : NodesSim l l') :
    anyDesc labelableNode l = anyDesc labelableNode l' := by
  match h with
  | .nil => rfl
  | .cons hn hl =>
    simp only [anyDesc]
    rw [(anyIn_sim hn).1, (anyIn_sim hn).2, anyDesc_sim hl]

theorem anyInOpt_sim {l l' : Option (List Node)} (h : OptSim l l') :
    anyInOpt labelableNode l = anyInOpt labelableNode l' := by
  match h with
  | .none => rfl
  | .some hl => simp only [anyInOpt]; exact anyDesc_sim hl

theorem anyInBranches_sim {l l' : List IfBranch} (h : BranchesSim l l') :
    anyInBranches labelableNode l = anyInBranches labelableNode l' := by
  match h with
  | .nil => rfl
  | .cons hb hl =>
    simp only [anyInBranches, anyInBranch]
    rw [anyDesc_sim hb, anyInBranches_sim hl]

theorem anyInClause_sim {l l' : Option AwaitClause} (h : ClauseSim l l') :
    anyInClause labelableNode l = anyInClause labelableNode l' := by
  match h with
  | .none => rfl
  | .some hl => simp only [anyInClause]; exact anyDesc_sim hl

end

/-- The children that a11y.figcaption-index counts are the same but for the values of
    attributes. -/
theorem figure_sim {l l' : List Node} (h : NodesSim l l') (p : Node → Bool)
    (hp : ∀ n n', NodeSim n n' → p n = p n') :
    ((l.filter p).findIdx? isFigcaption = (l'.filter p).findIdx? isFigcaption) ∧
      (l.filter p).length = (l'.filter p).length := by
  induction l generalizing l' with
  | nil => cases h; exact ⟨rfl, rfl⟩
  | cons n ns ih =>
    cases h with
    | cons hn hl =>
      obtain ⟨h1, h2⟩ := ih hl
      rw [List.filter_cons, List.filter_cons, ← hp _ _ hn]
      have hf : ∀ {n n' : Node}, NodeSim n n' → isFigcaption n = isFigcaption n' := by
        intro n n' h; cases h <;> rfl
      split
      · exact ⟨by rw [List.findIdx?_cons, List.findIdx?_cons, hf hn, h1], by simp [h2]⟩
      · exact ⟨h1, h2⟩

/-- The first `track` child is the same but for the values of attributes (a11y.media-caption). -/
theorem track_sim {l l' : List Node} (h : NodesSim l l') (f : Node → Option Element)
    (hf : ∀ n n', NodeSim n n' → (f n = none ∧ f n' = none) ∨
      ∃ e e', f n = some e ∧ f n' = some e' ∧ NodeSim (.element e) (.element e')) :
    (l.findSome? f = none ∧ l'.findSome? f = none) ∨
      ∃ e e', l.findSome? f = some e ∧ l'.findSome? f = some e' ∧
        NodeSim (.element e) (.element e') := by
  induction l generalizing l' with
  | nil => cases h; exact Or.inl ⟨rfl, rfl⟩
  | cons n ns ih =>
    cases h with
    | cons hn hl =>
      simp only [List.findSome?_cons]
      rcases hf _ _ hn with ⟨h1, h2⟩ | ⟨e, e', h1, h2, h3⟩
      · rw [h1, h2]; exact ih hl
      · rw [h1, h2]; exact Or.inr ⟨e, e', rfl, rfl, h3⟩

theorem childAnc_sim {E E' : Elem} (h : ElemSim E E') : childAnc E.e E.anc = childAnc E'.e E'.anc := by
  obtain ⟨h1, h2, _, h4, _⟩ := elementSim_parts h.node
  simp only [childAnc, h1, h2, h.anc, attrNames_sim h4]

theorem sim_hasContent (orc : JsText) {E E' : Elem} (h : ElemSim E E') :
    hasContent orc E = hasContent orc E' := by
  unfold hasContent
  rw [childAnc_sim h, contentNodes_sim orc _ (elementSim_parts h.node).2.2.2.2]

theorem sim_labelable {E E' : Elem} (h : ElemSim E E') :
    hasLabelableDescendant E = hasLabelableDescendant E' :=
  anyDesc_sim (elementSim_parts h.node).2.2.2.2

theorem sim_figure {E E' : Elem} (h : ElemSim E E') :
    ((figureChildren E.e).findIdx? isFigcaption = (figureChildren E'.e).findIdx? isFigcaption) ∧
      (figureChildren E.e).length = (figureChildren E'.e).length := by
  refine figure_sim (elementSim_parts h.node).2.2.2.2 _ ?_
  intro n n' h; cases h <;> rfl

theorem sim_track {E E' : Elem} (h : ElemSim E E') :
    (match firstTrack E.e with
      | some tr => (⟨tr, childAnc E.e E.anc⟩ : Elem).hasSpread ||
          (⟨tr, childAnc E.e E.anc⟩ : Elem).sv "kind" == SValue.str "captions"
      | none => false) =
    (match firstTrack E'.e with
      | some tr => (⟨tr, childAnc E'.e E'.anc⟩ : Elem).hasSpread ||
          (⟨tr, childAnc E'.e E'.anc⟩ : Elem).sv "kind" == SValue.str "captions"
      | none => false) := by
  have := track_sim (elementSim_parts h.node).2.2.2.2
    (fun | .element c => if c.form == .regular && c.name == "track" then some c else none
         | _ => none) ?_
  · rcases this with ⟨h1, h2⟩ | ⟨e, e', h1, h2, h3⟩
    · rw [show firstTrack E.e = none from h1, show firstTrack E'.e = none from h2]
    · rw [show firstTrack E.e = some e from h1, show firstTrack E'.e = some e' from h2]
      dsimp only
      have hs : ElemSim ⟨e, childAnc E.e E.anc⟩ ⟨e', childAnc E'.e E'.anc⟩ := ⟨h3, childAnc_sim h⟩
      rw [sim_hasSpread hs, sim_sv hs]
  · intro n n' hn
    cases hn with
    | refl =>
      split
      · split
        · exact Or.inr ⟨_, _, rfl, rfl, .refl _⟩
        · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
    | element h1 h2 =>
      dsimp only
      split
      · exact Or.inr ⟨_, _, rfl, rfl, .element h1 h2⟩
      · exact Or.inl ⟨rfl, rfl⟩
    | _ => exact Or.inl ⟨rfl, rfl⟩

/-- A per-attribute rule gives the same answer for similar elements and attributes. -/
theorem attrHolds_sim (orc : JsText) {E E' : Elem} (h : ElemSim E E') {a a' : Attribute}
    (ha : AttrSim a a') (r : Rule) : attrHolds orc E r a = attrHolds orc E' r a' := by
  have hv : ariaValue a = ariaValue a' := by simp only [ariaValue, ha.value]
  simp only [attrHolds, ha.name, ha.value, hv, sim_tag h, sim_dynamic h, sim_interactivity h,
    sim_has h, sim_hasSpread h, sim_closest h, roleName, sim_effectiveRole h, sim_implicitRole h]

/-- The per-token rules. -/
theorem tokenHolds_sim {E E' : Elem} (h : ElemSim E E') (r : Rule) (t : String) :
    tokenHolds E r t = tokenHolds E' r t := by
  simp only [tokenHolds, sim_tag h, sim_dynamic h, sim_interactivity h, sim_has h, sim_hasSpread h,
    sim_closest h, sim_implicitRole h, sim_isSemantic h, sim_hasDisabled h, sim_isHidden h,
    sim_handles h]

/-- The attributes named `n` of similar elements are both absent, or similar. -/
theorem attr_sim {E E' : Elem} (h : ElemSim E E') (n : String) :
    (E.attr n = none ∧ E'.attr n = none) ∨
      ∃ a a', E.attr n = some a ∧ E'.attr n = some a' ∧ AttrSim a a' := by
  have hp := sim_plain h
  unfold Elem.attr
  revert hp
  generalize E.plain = l
  generalize E'.plain = l'
  intro hp
  induction hp with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons hx _ ih =>
    simp only [List.find?_cons, ← hx.name]
    split
    · exact Or.inr ⟨_, _, rfl, rfl, hx⟩
    · exact ih

/-- The element rules. -/
theorem elementHolds_sim (orc : JsText) {E E' : Elem} (h : ElemSim E E') (r : Rule) :
    elementHolds orc E r = elementHolds orc E' r := by
  cases r
  case invalidAttribute =>
    simp only [elementHolds, sim_tag h, sim_has h]
    have key : ∀ n, (E.attr n = none ∧ E'.attr n = none) ∨ ∃ a a', E.attr n = some a ∧
        E'.attr n = some a' ∧ staticTextValue (some a) = staticTextValue (some a') := by
      intro n
      rcases attr_sim h n with h | ⟨a, a', h1, h2, h3⟩
      · exact Or.inl h
      · exact Or.inr ⟨a, a', h1, h2, by simp only [staticTextValue, h3.value]⟩
    cases E'.has "href"
    · simp only [Bool.false_eq_true, ite_false]
      rcases key "xlink:href" with ⟨h1, h2⟩ | ⟨a, a', h1, h2, h3⟩
      · simp only [h1, h2]
      · simp only [h1, h2, h3]
    · simp only [ite_true]
      rcases key "href" with ⟨h1, h2⟩ | ⟨a, a', h1, h2, h3⟩
      · simp only [h1, h2]
      · simp only [h1, h2, h3]
  case mediaCaption =>
    simp only [elementHolds, sim_tag h, sim_has h, sim_hasSpread h, sim_sv h]
    exact congrArg (fun b => _ && !b) (sim_track h)
  all_goals
    simp only [elementHolds, sim_tag h, sim_dynamic h, sim_interactivity h, sim_has h,
      sim_hasSpread h, sim_closest h, sim_effectiveRole h, sim_isHidden h, sim_handles h,
      sim_handlers h, sim_stv h, sim_sv h, sim_labelled h, sim_hasContent orc h,
      sim_labelable h, sim_contentEditable h, (sim_figure h).1, (sim_figure h).2]

theorem flatMap_sim {β : Type} (f g : Attribute × Nat → List β) {l l' : List Attribute}
    (h : ListSim AttrSim l l') (hf : ∀ a a' i, AttrSim a a' → f (a, i) = g (a', i)) :
    ∀ k, (l.zipIdx k).flatMap f = (l'.zipIdx k).flatMap g := by
  induction h with
  | nil => intro k; rfl
  | cons hx _ ih =>
    intro k
    simp only [List.zipIdx_cons, List.flatMap_cons, ih, hf _ _ k hx]

/-- a11y.attr.dynamic, the general statement: the checks of an element depend on the value of an
    attribute only through its StaticValue. Two elements that differ only in the values of
    attributes with the same StaticValue (on themselves and on the elements inside them at any
    depth, inside blocks and snippets too) have the same warnings, at the same places. -/
theorem elementWarnings_static (orc : JsText) (E E' : Elem) (h : ElemSim E E') :
    elementWarnings orc E = elementWarnings orc E' := by
  unfold elementWarnings
  congr 1
  · refine flatMap_sim _ _ (sim_plain h) ?_ 0
    intro a a' i ha
    have ht : tokensOf orc a = tokensOf orc a' := by simp only [tokensOf, ha.name, ha.value]
    simp only [attrHolds_sim orc h ha, ht, tokenHolds_sim h]
  · simp only [elementHolds_sim orc h]

/-- **a11y.attr.dynamic**, first half: "a dynamic value MUST be treated as described by the rule for
    the static value null". Replace the dynamic value of the attribute `a` of an element, wherever
    it is in the start tag, by any other value `v` for which StaticValue is null (every dynamic
    value is one, `staticValue_dynamic`): the element has the same warnings. The replacement must
    not turn an event attribute into a plain one or conversely, which only concerns names that
    start with `on` (`isEvent_of_name`). -/
theorem elementWarnings_dynamic (orc : JsText) (E : Elem) (pre post : List AttrItem)
    (a : Attribute) (v : AttrValue) (hE : E.e.attributes = pre ++ .attribute a :: post)
    (ha : Dynamic a) (hv : staticValue (some { a with value := v }) = .null)
    (he : Ctx.isEventAttribute a = Ctx.isEventAttribute { a with value := v }) :
    elementWarnings orc E = elementWarnings orc
      ⟨{ E.e with attributes := pre ++ .attribute { a with value := v } :: post }, E.anc⟩ := by
  apply elementWarnings_static
  refine ⟨?_, rfl⟩
  obtain ⟨⟨form, name, nsp, attrs, ch, ending, sp⟩, anc⟩ := E
  dsimp only at hE
  subst hE
  refine .element ?_ (NodesSim.of_refl _)
  have hsim : ItemSim (.attribute a) (.attribute { a with value := v }) :=
    .attr ⟨rfl, by rw [staticValue_dynamic a ha, hv], he⟩
  induction pre with
  | nil => exact .cons hsim (ListSim.of_refl .refl _)
  | cons x pre ih => exact .cons (.refl x) ih

/-! ## The same for a whole component -/

/-- Similar checked elements to which the same `svelte-ignore` comments apply. -/
structure OccSim (o o' : Occ) : Prop where
  elem : ElemSim o.elem o'.elem
  ignores : o.ignores = o'.ignores

theorem ListSim.append {α : Type} {R : α → α → Prop} {l1 l1' l2 l2' : List α}
    (h1 : ListSim R l1 l1') (h2 : ListSim R l2 l2') : ListSim R (l1 ++ l2) (l1' ++ l2') := by
  induction h1 with
  | nil => exact h2
  | cons hx _ ih => exact .cons hx ih

/-- An occurrence is similar to itself. -/
theorem OccSim.refl (o : Occ) : OccSim o o := ⟨⟨.refl _, rfl⟩, rfl⟩

mutual

theorem occNode_sim (anc : List Anc) (ign : List String) {n n' : Node} (h : NodeSim n n') :
    ListSim OccSim (occNode anc ign n) (occNode anc ign n') := by
  match h with
  | .refl _ => exact ListSim.of_refl OccSim.refl _
  | .element (form := form) (name := name) (nsp := nsp) (sp := sp) (attrs := attrs)
      (attrs' := attrs') (ch := ch) (ch' := ch') (ending := ending) ha hc =>
    have hk : isChecked anc ⟨form, name, nsp, attrs, ch, ending, sp⟩ =
        isChecked anc ⟨form, name, nsp, attrs', ch', ending, sp⟩ := rfl
    simp only [occNode, occElement, ← hk, attrNames_sim ha]
    refine ListSim.append ?_ (occNodes_sim _ _ _ hc)
    split
    · exact .cons ⟨⟨.element ha hc, rfl⟩, rfl⟩ .nil
    · exact .nil
  | .ifBlock hb ha =>
    simp only [occNode, occIf]
    exact (occBranches_sim _ _ hb).append (occOpt_sim _ _ ha)
  | .eachBlock hb ha =>
    simp only [occNode, occEach]
    exact (occNodes_sim _ _ _ hb).append (occOpt_sim _ _ ha)
  | .awaitBlock hp ht hc =>
    simp only [occNode, occAwait]
    exact ((occOpt_sim _ _ hp).append (occClause_sim _ _ ht)).append (occClause_sim _ _ hc)
  | .keyBlock hb => simp only [occNode, occKey]; exact occNodes_sim _ _ _ hb
  | .snippetBlock hb => simp only [occNode, occSnippet]; exact occNodes_sim _ _ _ hb

theorem occNodes_sim (anc : List Anc) (ign pend : List String) {l l' : List Node}
    (h : NodesSim l l') : ListSim OccSim (occNodes anc ign pend l) (occNodes anc ign pend l') := by
  match h with
  | .nil => exact ListSim.of_refl OccSim.refl _
  | .cons (n := n) (n' := n') hn hl =>
    have hstep := fun i => occNode_sim anc i hn
    cases hn with
    | refl =>
      unfold occNodes
      split
      · exact occNodes_sim _ _ _ hl
      · exact occNodes_sim _ _ _ hl
      · exact (hstep _).append (occNodes_sim _ _ _ hl)
    | _ => simp only [occNodes]; exact (hstep _).append (occNodes_sim _ _ _ hl)

theorem occOpt_sim (anc : List Anc) (ign : List String) {l l' : Option (List Node)}
    (h : OptSim l l') : ListSim OccSim (occOpt anc ign l) (occOpt anc ign l') := by
  match h with
  | .none => exact ListSim.of_refl OccSim.refl _
  | .some hl => simp only [occOpt]; exact occNodes_sim _ _ _ hl

theorem occBranches_sim (anc : List Anc) (ign : List String) {l l' : List IfBranch}
    (h : BranchesSim l l') : ListSim OccSim (occBranches anc ign l) (occBranches anc ign l') := by
  match h with
  | .nil => exact ListSim.of_refl OccSim.refl _
  | .cons hb hl =>
    simp only [occBranches, occBranch]
    exact (occNodes_sim _ _ _ hb).append (occBranches_sim _ _ hl)

theorem occClause_sim (anc : List Anc) (ign : List String) {l l' : Option AwaitClause}
    (h : ClauseSim l l') : ListSim OccSim (occClause anc ign l) (occClause anc ign l') := by
  match h with
  | .none => exact ListSim.of_refl OccSim.refl _
  | .some hl => simp only [occClause]; exact occNodes_sim _ _ _ hl

end

/-- **a11y.attr.dynamic** for a component: the warnings of all its checked elements, before
    `svelte-ignore` comments are applied, are the same for two components whose templates differ
    only in the values of attributes with the same StaticValue, wherever the elements are (in
    elements, blocks, snippets and the children of components). In particular every dynamic value
    can be replaced by any other dynamic value (`AttrSim.of_dynamic`). -/
theorem a11yRaw_static (orc : JsText) (c c' : Component) (h : NodesSim c.fragment c'.fragment) :
    a11yRaw orc c = a11yRaw orc c' := by
  unfold a11yRaw checkedElements
  have hs := occNodes_sim [] [] [] h
  revert hs
  generalize occNodes [] [] [] c.fragment = l
  generalize occNodes [] [] [] c'.fragment = l'
  intro hs
  induction hs with
  | nil => rfl
  | cons hx _ ih =>
    simp only [List.flatMap_cons, ih, elementWarnings_static orc _ _ hx.elem, hx.ignores,
      (elementSim_parts hx.elem.node).2.2.1]

/-- The reported warnings of such components are the same in the same mode and for the same
    renderer (sec-a11y-diagnostics). -/
theorem a11yWarnings_static (runes : Bool) (orc : JsText) (ren : RendererModule) (c c' : Component)
    (h : NodesSim c.fragment c'.fragment) :
    a11yWarnings runes orc ren c = a11yWarnings runes orc ren c' := by
  unfold a11yWarnings
  rw [a11yRaw_static orc c c' h]

/-- An attribute whose name does not start with `on` is plain whatever its value
    (sec-iseventattribute). -/
theorem isEvent_of_name (a : Attribute) (h : ¬"on".toList <+: a.name.toList) :
    Ctx.isEventAttribute a = false := by
  have : a.name.startsWith "on" = false := by
    rw [← Bool.not_eq_true, String.startsWith_string_iff]; exact h
  simp [Ctx.isEventAttribute, this]

/-- The codes of the value-validation warnings of sec-a11y-aria-value and
    `a11y_positive_tabindex`, which are emitted per attribute (a11y.attr.dynamic). -/
def valueCodes : List A11yCode :=
  [.a11y_incorrect_aria_attribute_type, .a11y_incorrect_aria_attribute_type_boolean,
   .a11y_incorrect_aria_attribute_type_id, .a11y_incorrect_aria_attribute_type_idlist,
   .a11y_incorrect_aria_attribute_type_integer, .a11y_incorrect_aria_attribute_type_token,
   .a11y_incorrect_aria_attribute_type_tokenlist, .a11y_incorrect_aria_attribute_type_tristate,
   .a11y_positive_tabindex]

/-- **a11y.attr.dynamic**, second half ("in particular"): for every checked element,
    1. no value-validation warning of sec-a11y-aria-value and no `a11y_positive_tabindex` is
       emitted at an attribute with a dynamic value;
    2. no token of a dynamic `role` is checked;
    3. to 5. `a11y_autocomplete_valid`, `a11y_invalid_attribute` and `a11y_img_redundant_alt` are
       not emitted when `autocomplete`, `href` (or, without `href`, `xlink:href`) and `alt` are
       dynamic. -/
theorem dynamic_no_value_warning (orc : JsText) (E : Elem) :
    (∀ i a, E.plain[i]? = some a → Dynamic a → ∀ r, r.code ∈ valueCodes → ∀ s,
        (r, s) ∈ elementWarnings orc E → s ≠ .attr i) ∧
    (∀ i a, E.plain[i]? = some a → Dynamic a → ∀ r j, (r, .token i j) ∉ elementWarnings orc E) ∧
    (∀ a, E.attr "autocomplete" = some a → Dynamic a →
        ∀ w ∈ elementWarnings orc E, w.1.code ≠ .a11y_autocomplete_valid) ∧
    (∀ a, (E.attr "href" = some a ∨ (¬HasAttr E "href" ∧ E.attr "xlink:href" = some a)) →
        Dynamic a → ∀ w ∈ elementWarnings orc E, w.1.code ≠ .a11y_invalid_attribute) ∧
    (∀ a, E.attr "alt" = some a → Dynamic a →
        ∀ w ∈ elementWarnings orc E, w.1.code ≠ .a11y_img_redundant_alt) := by
  -- the element rules
  have elem : ∀ r0 : Rule, r0 ∈ elementRules → (∀ r : Rule, r.code = r0.code → r = r0) →
      elementHolds orc E r0 = false → ∀ w ∈ elementWarnings orc E, w.1.code ≠ r0.code := by
    rintro r0 h0 hu hf ⟨r, s⟩ hw hc
    cases hu r hc
    rw [mem_elementWarnings] at hw
    cases hw with
    | attr hr => exact absurd h0 ((by decide : ∀ r ∈ attrRules, r ∉ elementRules) _ hr)
    | token hr => exact absurd h0 ((by decide : ∀ r ∈ tokenRules, r ∉ elementRules) _ hr)
    | element _ hh => rw [hf] at hh; cases hh
  obtain ⟨d1, d2, d3⟩ := elementHolds_dynamic orc E
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro i a ha hd r hr s hw rfl
    rw [mem_elementWarnings] at hw
    cases hw with
    | attr h1 h2 h3 =>
      rw [ha] at h2; cases h2
      rw [attrHolds_dynamic orc E a r (staticValue_dynamic a hd)] at h3
      · cases h3
      · revert hr; cases r <;> simp [Rule.code, valueCodes]
  · intro i a ha hd r j hw
    rw [mem_elementWarnings] at hw
    cases hw with
    | token h1 h2 h3 =>
      rw [ha] at h2; cases h2
      simp [tokensOf, staticValue_dynamic a hd] at h3
  · intro a ha hd
    refine elem .autocomplete (by decide) (by intro r; cases r <;> simp [Rule.code]) (d1 ?_)
    rw [Elem.sv, ha, staticValue_dynamic a hd]
  · intro a ha hd
    refine elem .invalidAttribute (by decide) (by intro r; cases r <;> simp [Rule.code]) (d2 ?_)
    rcases ha with ha | ⟨hn, ha⟩
    · have : E.has "href" = true := (has_iff _ _).mpr ⟨a, attr_name E _ a ha⟩
      simp [this, ha, staticTextValue, staticValue_dynamic a hd]
    · have : E.has "href" = false := (has_false_iff _ _).mpr hn
      simp [this, ha, staticTextValue, staticValue_dynamic a hd]
  · intro a ha hd
    refine elem .imgRedundantAlt (by decide) (by intro r; cases r <;> simp [Rule.code]) (d3 ?_)
    rw [Elem.stv, ha, staticTextValue, staticValue_dynamic a hd]

end SvelteStatic.Pkg92AnnexCDiagnostics01
