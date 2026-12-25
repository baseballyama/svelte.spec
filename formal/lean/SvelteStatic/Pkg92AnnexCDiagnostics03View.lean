/-
  Annex D.3 (SvelteStatic): what the accessibility checks read of a template
  (sec-a11y-attribute-model, sec-a11y-tables; package 92-annex-c-diagnostics-03).

  Three requirements say what the checks must not distinguish: a name of an attribute that is not
  exactly one of the names of the clause (a11y.attr.exact-name), a handler name that the rules do
  not look for (a11y.attr.handlers), and a tag name that no table lists (a11y.prototype-names).
  `ElemView E E'` relates two checked elements that agree on everything that the clause names: the
  three lists `namesRead`, `handlersRead` and `tagsRead` are the names that occur in the clause,
  and they are the only names for which the two elements, the elements inside them at any depth and
  their ancestors must agree. `elementHolds_view`, `tokenHolds_view` and `attrHolds_view` prove that
  the checks then give the same answers. The three requirements follow in
  SvelteStatic/Pkg92AnnexCDiagnostics03Names.lean.
-/
import SvelteStatic.Pkg92AnnexCDiagnostics03

namespace SvelteStatic.Pkg92AnnexCDiagnostics03

open SvelteCore SvelteStatic.A11y SvelteStatic.Pkg92AnnexCDiagnostics01
  SvelteStatic.Pkg92AnnexCDiagnostics02

/-! ## The names of the clause -/

/-- The names of attributes that the rules look up in a start tag (sec-a11y-attribute-model:
    "Every check of this clause that names an attribute of *E* ... uses this exact-name lookup"),
    in the order of the clause: the operations, the required ARIA properties, the element checks,
    the required attributes, and the attributes of the elements inside (`popover`, `alt`, `kind`)
    and of the ancestors (`shadowrootmode`). -/
def namesRead : List String :=
  ["role", "type", "list", "scope", "href", "aria-label", "aria-labelledby", "aria-hidden",
   "disabled", "aria-disabled", "tabindex", "contenteditable", "aria-checked", "aria-controls",
   "aria-expanded", "aria-level", "aria-valuenow", "aria-selected", "title", "inert", "xlink:href",
   "id", "name", "autocomplete", "alt", "for", "muted", "src", "lang", "popover", "kind",
   "shadowrootmode"]

/-- The handler names that the rules look for (sec-a11y-handler-classes,
    sec-a11y-interaction-checks): the interactive handlers, which include the recommended and the
    key handlers, and the handlers that stand for `mouseover` and `mouseout`. -/
def handlersRead : List String := interactiveHandlers ++ ["focus", "focusin", "blur", "focusout"]

/-- The tag names that the clause lists or names: those of its tables, and those that a rule tests
    itself. `slot` and `title` are the names that ClassifyElement tests (sec-classifyelement). -/
def tagsRead : List String :=
  elementRoles.map (·.1) ++ nestedImplicitRoles.map (·.1) ++ interactiveElements ++
  nonInteractiveElements ++ semanticRoleRows.map (·.1) ++ invisibleElements ++ headingElements ++
  distractingElements ++ labelableElements ++ requiredAttributes.map (·.1) ++
  interactiveRoleExceptions.map (·.1) ++
  ["a", "area", "input", "menuitem", "section", "article", "dialog", "th", "ul", "ol", "li", "menu",
   "img", "button", "label", "video", "track", "figcaption", "figure", "selectedcontent", "slot",
   "title"]

/-! ## Two start tags, elements and ancestors that agree on these names -/

/-- A start tag alone, to read its items with the functions of the model. -/
def tagOnly (l : List AttrItem) : Elem := ⟨{ (default : Element) with attributes := l }, []⟩

/-- Two start tags that agree on what the clause names: the attribute named `n`, for each `n` of
    `namesRead`; whether there is a spread; whether `h` is a handler name, for each `h` of
    `handlersRead`; and whether there is a content-editable binding. -/
structure TagView (l l' : List AttrItem) : Prop where
  attr : ∀ n ∈ namesRead, (tagOnly l).attr n = (tagOnly l').attr n
  spread : (tagOnly l).hasSpread = (tagOnly l').hasSpread
  handlers : ∀ h ∈ handlersRead, h ∈ (tagOnly l).handlers ↔ h ∈ (tagOnly l').handlers
  editable : (tagOnly l).contentEditableBinding = (tagOnly l').contentEditableBinding

theorem TagView.refl (l : List AttrItem) : TagView l l := ⟨fun _ _ => rfl, rfl, fun _ _ => Iff.rfl, rfl⟩

/-- Two tag names that are equal, or that the clause does not list. -/
def NameView (n n' : String) : Prop := n = n' ∨ (n ∉ tagsRead ∧ n' ∉ tagsRead)

mutual

/-- Two nodes that differ only in what the clause does not name: in the items of start tags
    (`TagView`) and in tag names (`NameView`), at any depth, inside blocks and snippets too. -/
inductive NodeView : Node → Node → Prop where
  | refl (n : Node) : NodeView n n
  | element {form : ElementForm} {name name' : String} {nsp nsp' sp sp' : Span}
      {attrs attrs' : List AttrItem} {ch ch' : List Node} {ending ending' : ElementEnd} :
      NameView name name' → TagView attrs attrs' → NodesView ch ch' →
      NodeView (.element ⟨form, name, nsp, attrs, ch, ending, sp⟩)
        (.element ⟨form, name', nsp', attrs', ch', ending', sp'⟩)
  | ifBlock {bs bs' : List IfBranch} {alt alt' : Option (List Node)} {sp sp' : Span} :
      BranchesView bs bs' → OptView alt alt' → NodeView (.ifBlock ⟨bs, alt, sp⟩) (.ifBlock ⟨bs', alt', sp'⟩)
  | eachBlock {x : Js} {ctx : Option Js} {ix : Option Ident} {key : Option Js}
      {body body' : List Node} {alt alt' : Option (List Node)} {sp sp' : Span} :
      NodesView body body' → OptView alt alt' →
      NodeView (.eachBlock ⟨x, ctx, ix, key, body, alt, sp⟩)
        (.eachBlock ⟨x, ctx, ix, key, body', alt', sp'⟩)
  | awaitBlock {x : Js} {p p' : Option (List Node)} {t t' c c' : Option AwaitClause} {sp sp' : Span} :
      OptView p p' → ClauseView t t' → ClauseView c c' →
      NodeView (.awaitBlock ⟨x, p, t, c, sp⟩) (.awaitBlock ⟨x, p', t', c', sp'⟩)
  | keyBlock {x : Js} {body body' : List Node} {sp sp' : Span} : NodesView body body' →
      NodeView (.keyBlock ⟨x, body, sp⟩) (.keyBlock ⟨x, body', sp'⟩)
  | snippetBlock {name : Ident} {tp : Option String} {ps : Js} {body body' : List Node}
      {sp sp' : Span} : NodesView body body' →
      NodeView (.snippetBlock ⟨name, tp, ps, body, sp⟩) (.snippetBlock ⟨name, tp, ps, body', sp'⟩)

/-- Child nodes. -/
inductive NodesView : List Node → List Node → Prop where
  | nil : NodesView [] []
  | cons {n n' : Node} {ns ns' : List Node} : NodeView n n' → NodesView ns ns' →
      NodesView (n :: ns) (n' :: ns')

/-- Optional fragments. -/
inductive OptView : Option (List Node) → Option (List Node) → Prop where
  | none : OptView none none
  | some {l l' : List Node} : NodesView l l' → OptView (some l) (some l')

/-- Branches of an if block. -/
inductive BranchesView : List IfBranch → List IfBranch → Prop where
  | nil : BranchesView [] []
  | cons {t : Js} {b b' : List Node} {sp sp' : Span} {bs bs' : List IfBranch} : NodesView b b' →
      BranchesView bs bs' → BranchesView (⟨t, b, sp⟩ :: bs) (⟨t, b', sp'⟩ :: bs')

/-- Optional clauses of an await block. -/
inductive ClauseView : Option AwaitClause → Option AwaitClause → Prop where
  | none : ClauseView none none
  | some {p : Option Js} {b b' : List Node} {o : Bool} {sp sp' : Span} : NodesView b b' →
      ClauseView (some ⟨p, b, o, sp⟩) (some ⟨p, b', o, sp'⟩)

end

/-- Two enclosing constructs that agree on what the clause names. -/
inductive AncView : Anc → Anc → Prop where
  | refl (a : Anc) : AncView a a
  | element {f : ElementForm} {n n' : String} {as as' : List String} : NameView n n' →
      ("shadowrootmode" ∈ as ↔ "shadowrootmode" ∈ as') → AncView (.element f n as) (.element f n' as')

/-- Two checked elements that agree on everything that the clause names, with their contents and
    their ancestors. -/
structure ElemView (E E' : Elem) : Prop where
  node : NodeView (.element E.e) (.element E'.e)
  anc : ListSim AncView E.anc E'.anc

theorem NodesView.of_refl : ∀ l, NodesView l l
  | [] => .nil
  | x :: l => .cons (.refl x) (NodesView.of_refl l)

theorem nodeView_parts {e e' : Element} (h : NodeView (.element e) (.element e')) :
    e.form = e'.form ∧ NameView e.name e'.name ∧ TagView e.attributes e'.attributes ∧
      NodesView e.children e'.children := by
  cases h with
  | refl => exact ⟨rfl, .inl rfl, .refl _, .of_refl _⟩
  | element h0 h1 h2 => exact ⟨rfl, h0, h1, h2⟩

/-! ## Tag names -/

theorem NameView.mem {n n' : String} (h : NameView n n') (l : List String)
    (hl : ∀ m ∈ l, m ∈ tagsRead) : (n ∈ l ↔ n' ∈ l) := by
  rcases h with rfl | ⟨h1, h2⟩
  · exact Iff.rfl
  · exact iff_of_false (fun h => h1 (hl _ h)) (fun h => h2 (hl _ h))

theorem NameView.contains {n n' : String} (h : NameView n n') (l : List String)
    (hl : ∀ m ∈ l, m ∈ tagsRead) : l.contains n = l.contains n' := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]; exact h.mem l hl

theorem NameView.beq {n n' : String} (h : NameView n n') (m : String) (hm : m ∈ tagsRead) :
    (n == m) = (n' == m) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  simpa using h.mem [m] (by simpa using hm)

theorem lookup_none {β : Type} (l : List (String × β)) (n : String) (h : n ∉ l.map (·.1)) :
    l.lookup n = none := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [List.lookup_cons, show (n == x.1) = false by simpa using h.1]
    exact ih h.2

theorem NameView.lookup {β : Type} {n n' : String} (h : NameView n n') (l : List (String × β))
    (hl : ∀ m ∈ l.map (·.1), m ∈ tagsRead) : l.lookup n = l.lookup n' := by
  rcases h with rfl | ⟨h1, h2⟩
  · rfl
  · rw [lookup_none l n (fun h => h1 (hl _ h)), lookup_none l n' (fun h => h2 (hl _ h))]

/-! ## Attributes: a start tag is read by the names of the clause only -/

theorem has_isSome (E : Elem) (n : String) : E.has n = (E.attr n).isSome := by
  rw [Bool.eq_iff_iff, has_iff_attr, Option.isSome_iff_exists]

/-- The attributes of the elements inside and of the ancestors are looked up in all the attributes
    (`itemsHave`), which is the same for a name that does not start with `on`. -/
theorem itemsHave_plain (l : List AttrItem) (n : String) (hn : ¬"on".toList <+: n.toList) :
    itemsHave l n = (tagOnly l).has n := by
  rw [Bool.eq_iff_iff, has_iff_hasAttr]
  unfold itemsHave HasAttr IsPlain
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨i, hi, h⟩
    cases i with
    | «attribute» a =>
      have h : a.name = n := by simpa using h
      exact ⟨a, ⟨hi, isEvent_of_name a (by rw [h]; exact hn)⟩, h⟩
    | _ => cases h
  · rintro ⟨a, ⟨hi, _⟩, rfl⟩
    exact ⟨_, hi, by simp⟩

theorem TagView.itemsHave {l l' : List AttrItem} (h : TagView l l') (n : String)
    (hn : n ∈ namesRead) : itemsHave l n = itemsHave l' n := by
  have hon : ∀ n ∈ namesRead, ¬"on".toList <+: n.toList := by
    simp only [← List.isPrefixOf_iff_prefix]; decide +kernel
  rw [itemsHave_plain l n (hon n hn), itemsHave_plain l' n (hon n hn), has_isSome, has_isSome,
    h.attr n hn]

theorem attrNames_shadow (l : List AttrItem) :
    "shadowrootmode" ∈ attrNames l ↔ itemsHave l "shadowrootmode" = true := by
  have hd : defaultSlotMark ≠ "shadowrootmode" := by decide +kernel
  unfold attrNames A11y.itemsHave
  simp only [List.mem_append, List.mem_filterMap, List.any_eq_true]
  constructor
  · rintro (⟨i, hi, h⟩ | ⟨i, hi, h⟩)
    · cases i with
      | «attribute» a => exact ⟨_, hi, by simpa using h⟩
      | _ => cases h
    · cases i with
      | «attribute» a =>
        simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
        exact absurd h.2 hd
      | _ => cases h
  · rintro ⟨i, hi, h⟩
    cases i with
    | «attribute» a => exact .inl ⟨_, hi, by simpa using h⟩
    | _ => cases h

theorem TagView.shadow {l l' : List AttrItem} (h : TagView l l') :
    "shadowrootmode" ∈ attrNames l ↔ "shadowrootmode" ∈ attrNames l' := by
  rw [attrNames_shadow, attrNames_shadow, h.itemsHave _ (by decide +kernel)]

/-! ## Ancestors -/

/-- What ClassifyElement reads of the ancestors is the same (sec-classifyelement). -/
theorem enclosing_view {l l' : List Anc} (h : ListSim AncView l l') :
    Ctx.enclosing l = Ctx.enclosing l' := by
  induction h with
  | nil => rfl
  | @cons x y xs ys hx _ ih =>
    cases hx with
    | refl => cases x <;> simp only [Ctx.enclosing, ih]
    | element hn hs =>
      have hs := Bool.eq_iff_iff.mpr
        ((List.contains_iff_mem ..).trans (hs.trans (List.contains_iff_mem ..).symm))
      simp only [Ctx.enclosing, ih, hn.beq "slot" (by decide +kernel), hn.beq "title" (by decide +kernel), hs]

/-- ClosestElementAncestorIn is the same for names of the clause (sec-a11y-closestancestor). -/
theorem closestGo_view (names : List String) (hN : ∀ m ∈ names, m ∈ tagsRead) {l l' : List Anc}
    (h : ListSim AncView l l') : closestGo names l = closestGo names l' := by
  induction h with
  | nil => rfl
  | @cons x y xs ys hx hl ih =>
    have he := enclosing_view hl
    cases hx with
    | refl =>
      cases x with
      | block k => simpa only [closestGo] using ih
      | element f n as =>
        cases f with
        | regular =>
          simp only [closestGo, Ctx.isSlotElement, Ctx.isTitleElement, he, ih]
          congr
        | special k => cases k <;> first | rfl | simpa only [closestGo] using ih
        | _ => simpa only [closestGo] using ih
    | @element f n n' as as' hn hs =>
      cases f with
      | regular =>
        simp only [closestGo, Ctx.isSlotElement, Ctx.isTitleElement, he, ih,
          hn.beq "slot" (by decide +kernel), hn.beq "title" (by decide +kernel), hn.contains names hN]
        congr
      | special k => cases k <;> first | rfl | simpa only [closestGo] using ih
      | _ => simpa only [closestGo] using ih

theorem ListSim.ancView_refl (l : List Anc) : ListSim AncView l l := ListSim.of_refl .refl l

/-! ## Contents -/

mutual

/-- HasAccessibleContent reads of the ancestors only what `AncView` keeps. -/
theorem contentNode_refl (orc : JsText) {anc anc' : List Anc} (ha : ListSim AncView anc anc')
    (n : Node) : contentNode orc anc n = contentNode orc anc' n := by
  match n with
  | .element ⟨form, name, nsp, attrs, ch, ending, sp⟩ =>
    have hr : isRegular anc ⟨form, name, nsp, attrs, ch, ending, sp⟩ =
        isRegular anc' ⟨form, name, nsp, attrs, ch, ending, sp⟩ := by
      simp only [isRegular, Ctx.isSlotElement, Ctx.isTitleElement, enclosing_view ha]
    simp only [contentNode, contentElement]
    rw [contentNodes_refl orc (.cons (.refl _) ha) ch, hr]
  | .text _ | .comment _ | .ifBlock _ | .eachBlock _ | .awaitBlock _ | .keyBlock _
  | .snippetBlock _ | .expressionTag _ | .htmlTag _ | .renderTag _ | .constTag _
  | .debugTag _ | .declarationTag _ => simp only [contentNode]

theorem contentNodes_refl (orc : JsText) {anc anc' : List Anc} (ha : ListSim AncView anc anc')
    (l : List Node) : contentNodes orc anc l = contentNodes orc anc' l := by
  match l with
  | [] => simp only [contentNodes]
  | n :: l =>
    simp only [contentNodes]
    rw [contentNode_refl orc ha n, contentNodes_refl orc ha l]

end

mutual

/-- HasAccessibleContent reads only names of the clause (sec-a11y-hascontent). -/
theorem contentNode_view (orc : JsText) {anc anc' : List Anc} (ha : ListSim AncView anc anc')
    {n n' : Node} (h : NodeView n n') : contentNode orc anc n = contentNode orc anc' n' := by
  match h with
  | .refl n => exact contentNode_refl orc ha n
  | .element (form := form) (name := name) (name' := name') (nsp := nsp) (nsp' := nsp') (sp := sp)
      (sp' := sp') (attrs := attrs) (attrs' := attrs') (ch := ch) (ch' := ch') (ending := ending)
      (ending' := ending') hn ht hc =>
    have hr : isRegular anc ⟨form, name, nsp, attrs, ch, ending, sp⟩ =
        isRegular anc' ⟨form, name', nsp', attrs', ch', ending', sp'⟩ := by
      simp only [isRegular, Ctx.isSlotElement, Ctx.isTitleElement, enclosing_view ha,
        hn.beq "slot" (by decide +kernel), hn.beq "title" (by decide +kernel)]
    have htag : ∀ m ∈ tagsRead,
        ((if form == .special .element then "svelte:element" else name) == m) =
        ((if form == .special .element then "svelte:element" else name') == m) := by
      intro m hm; split
      · rfl
      · exact hn.beq m hm
    simp only [contentNode, contentElement]
    rw [contentNodes_view orc (.cons (.element hn ht.shadow) ha) hc, hr,
      ht.itemsHave "popover" (by decide +kernel), ht.itemsHave "alt" (by decide +kernel),
      htag "img" (by decide +kernel), htag "selectedcontent" (by decide +kernel)]
  | .ifBlock .. | .eachBlock .. | .awaitBlock .. | .keyBlock .. | .snippetBlock .. =>
    simp only [contentNode]

theorem contentNodes_view (orc : JsText) {anc anc' : List Anc} (ha : ListSim AncView anc anc')
    {l l' : List Node} (h : NodesView l l') : contentNodes orc anc l = contentNodes orc anc' l' := by
  match h with
  | .nil => simp only [contentNodes]
  | .cons hn hl =>
    simp only [contentNodes]
    rw [contentNode_view orc ha hn, contentNodes_view orc ha hl]

end

mutual

/-- HasLabelableDescendant reads only names of the clause (sec-a11y-haslabelable). -/
theorem anyIn_view {n n' : Node} (h : NodeView n n') :
    labelableNode n = labelableNode n' ∧ anyIn labelableNode n = anyIn labelableNode n' := by
  match h with
  | .refl _ => exact ⟨rfl, rfl⟩
  | .element hn _ hc =>
    refine ⟨?_, ?_⟩
    · simp only [labelableNode, hn.beq "slot" (by decide +kernel),
        hn.contains labelableElements (by decide +kernel)]
    · simp only [anyIn, anyInElement]
      exact anyDesc_view hc
  | .ifBlock hb ha =>
    refine ⟨rfl, ?_⟩
    simp only [anyIn, anyInIf]
    rw [anyInBranches_view hb, anyInOpt_view ha]
  | .eachBlock hb ha =>
    refine ⟨rfl, ?_⟩
    simp only [anyIn, anyInEach]
    rw [anyDesc_view hb, anyInOpt_view ha]
  | .awaitBlock hp ht hc =>
    refine ⟨rfl, ?_⟩
    simp only [anyIn, anyInAwait]
    rw [anyInOpt_view hp, anyInClause_view ht, anyInClause_view hc]
  | .keyBlock hb =>
    refine ⟨rfl, ?_⟩
    simp only [anyIn, anyInKey]
    exact anyDesc_view hb
  | .snippetBlock hb =>
    refine ⟨rfl, ?_⟩
    simp only [anyIn, anyInSnippet]
    exact anyDesc_view hb

theorem anyDesc_view {l l' : List Node} (h : NodesView l l') :
    anyDesc labelableNode l = anyDesc labelableNode l' := by
  match h with
  | .nil => rfl
  | .cons hn hl =>
    simp only [anyDesc]
    rw [(anyIn_view hn).1, (anyIn_view hn).2, anyDesc_view hl]

theorem anyInOpt_view {l l' : Option (List Node)} (h : OptView l l') :
    anyInOpt labelableNode l = anyInOpt labelableNode l' := by
  match h with
  | .none => rfl
  | .some hl => simp only [anyInOpt]; exact anyDesc_view hl

theorem anyInBranches_view {l l' : List IfBranch} (h : BranchesView l l') :
    anyInBranches labelableNode l = anyInBranches labelableNode l' := by
  match h with
  | .nil => rfl
  | .cons hb hl =>
    simp only [anyInBranches, anyInBranch]
    rw [anyDesc_view hb, anyInBranches_view hl]

theorem anyInClause_view {l l' : Option AwaitClause} (h : ClauseView l l') :
    anyInClause labelableNode l = anyInClause labelableNode l' := by
  match h with
  | .none => rfl
  | .some hl => simp only [anyInClause]; exact anyDesc_view hl

end

/-- The children that a11y.figcaption-index counts. -/
theorem figure_view {l l' : List Node} (h : NodesView l l') (p : Node → Bool)
    (hp : ∀ n n', NodeView n n' → p n = p n') :
    ((l.filter p).findIdx? isFigcaption = (l'.filter p).findIdx? isFigcaption) ∧
      (l.filter p).length = (l'.filter p).length := by
  induction l generalizing l' with
  | nil => cases h; exact ⟨rfl, rfl⟩
  | cons n ns ih =>
    cases h with
    | cons hn hl =>
      obtain ⟨h1, h2⟩ := ih hl
      rw [List.filter_cons, List.filter_cons, ← hp _ _ hn]
      have hf : ∀ {n n' : Node}, NodeView n n' → isFigcaption n = isFigcaption n' := by
        intro n n' h
        cases h with
        | element hn _ _ => simp only [isFigcaption, hn.beq "figcaption" (by decide +kernel)]
        | _ => rfl
      split
      · exact ⟨by rw [List.findIdx?_cons, List.findIdx?_cons, hf hn, h1], by simp [h2]⟩
      · exact ⟨h1, h2⟩

/-- The first `track` child (a11y.media-caption). -/
theorem track_view {l l' : List Node} (h : NodesView l l') (f : Node → Option Element)
    (hf : ∀ n n', NodeView n n' → (f n = none ∧ f n' = none) ∨
      ∃ e e', f n = some e ∧ f n' = some e' ∧ NodeView (.element e) (.element e')) :
    (l.findSome? f = none ∧ l'.findSome? f = none) ∨
      ∃ e e', l.findSome? f = some e ∧ l'.findSome? f = some e' ∧
        NodeView (.element e) (.element e') := by
  induction l generalizing l' with
  | nil => cases h; exact Or.inl ⟨rfl, rfl⟩
  | cons n ns ih =>
    cases h with
    | cons hn hl =>
      simp only [List.findSome?_cons]
      rcases hf _ _ hn with ⟨h1, h2⟩ | ⟨e, e', h1, h2, h3⟩
      · rw [h1, h2]; exact ih hl
      · rw [h1, h2]; exact Or.inr ⟨e, e', rfl, rfl, h3⟩

/-! ## The operations of the clause -/

section
variable {E E' : Elem} (h : ElemView E E')
include h

theorem view_attr (n : String) (hn : n ∈ namesRead) : E.attr n = E'.attr n :=
  (nodeView_parts h.node).2.2.1.attr n hn

theorem view_has (n : String) (hn : n ∈ namesRead) : E.has n = E'.has n := by
  rw [has_isSome, has_isSome, view_attr h n hn]

theorem view_sv (n : String) (hn : n ∈ namesRead) : E.sv n = E'.sv n := by
  unfold Elem.sv; rw [view_attr h n hn]

theorem view_stv (n : String) (hn : n ∈ namesRead) : E.stv n = E'.stv n := by
  unfold Elem.stv; rw [view_attr h n hn]

theorem view_dynamic : E.dynamic = E'.dynamic := by
  simp only [Elem.dynamic, (nodeView_parts h.node).1]

theorem view_tag : NameView E.tag E'.tag := by
  unfold Elem.tag
  rw [view_dynamic h]
  split
  · exact .inl rfl
  · exact (nodeView_parts h.node).2.1

theorem view_hasSpread : E.hasSpread = E'.hasSpread := (nodeView_parts h.node).2.2.1.spread

theorem view_editable : E.contentEditableBinding = E'.contentEditableBinding :=
  (nodeView_parts h.node).2.2.1.editable

theorem view_handler (k : String) (hk : k ∈ handlersRead) :
    E.handlers.contains k = E'.handlers.contains k := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]
  exact (nodeView_parts h.node).2.2.1.handlers k hk

theorem view_handles (hs : List String) (hk : ∀ k ∈ hs, k ∈ handlersRead) :
    E.handles hs = E'.handles hs := by
  rw [Bool.eq_iff_iff, handles_iff, handles_iff]
  simp only [← mem_handlers]
  have := (nodeView_parts h.node).2.2.1.handlers
  exact ⟨fun ⟨k, h1, h2⟩ => ⟨k, h1, (this k (hk k h1)).mp h2⟩,
    fun ⟨k, h1, h2⟩ => ⟨k, h1, (this k (hk k h1)).mpr h2⟩⟩

theorem view_closest (names : List String) (hN : ∀ m ∈ names, m ∈ tagsRead) :
    closestAncestorIn E names = closestAncestorIn E' names := closestGo_view names hN h.anc

theorem view_interactivity : interactivity E = interactivity E' := by
  have ht := view_tag h
  simp only [interactivity, ht.beq "a" (by decide +kernel), ht.beq "area" (by decide +kernel),
    ht.beq "section" (by decide +kernel), ht.contains interactiveElements (by decide +kernel),
    ht.contains nonInteractiveElements (by decide +kernel), view_has h "href" (by decide +kernel),
    view_has h "aria-label" (by decide +kernel), view_has h "aria-labelledby" (by decide +kernel)]

theorem view_implicitRole : implicitRole E = implicitRole E' := by
  have ht := view_tag h
  simp only [implicitRole, ht.beq "input" (by decide +kernel), ht.beq "menuitem" (by decide +kernel),
    ht.lookup elementRoles (by decide +kernel), view_has h "list" (by decide +kernel),
    view_stv h "type" (by decide +kernel)]

theorem view_effectiveRole : effectiveRole E = effectiveRole E' := by
  simp only [effectiveRole, view_stv h "role" (by decide +kernel)]

theorem view_isHidden : isHidden E = isHidden E' := by
  simp only [isHidden, view_has h "aria-hidden" (by decide +kernel), view_sv h "aria-hidden" (by decide +kernel)]

theorem view_hasDisabled : hasDisabled E = hasDisabled E' := by
  simp only [hasDisabled, view_sv h "disabled" (by decide +kernel), view_sv h "aria-disabled" (by decide +kernel)]

theorem view_labelled : labelled E = labelled E' := by
  simp only [labelled, view_has h "aria-label" (by decide +kernel), view_has h "aria-labelledby" (by decide +kernel),
    view_has h "title" (by decide +kernel)]

theorem view_isSemantic (t : String) : isSemanticRoleElement t E = isSemanticRoleElement t E' := by
  have ht := view_tag h
  have hrow : ∀ row ∈ semanticRoleRows, row.1 ∈ tagsRead ∧
      ∀ c, row.2.1 = some c → c.1 ∈ namesRead := by decide +kernel
  have key : ∀ l : List (String × Option (String × String) × List String),
      (∀ row ∈ l, row ∈ semanticRoleRows) →
      l.any (fun (g, cond, roles) => g == E.tag && roles.contains t &&
        match cond with | none => true | some (n, v) => E.sv n == .str v) =
      l.any (fun (g, cond, roles) => g == E'.tag && roles.contains t &&
        match cond with | none => true | some (n, v) => E'.sv n == .str v) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons x l ih =>
      intro hl
      obtain ⟨g, cond, roles⟩ := x
      obtain ⟨h1, h2⟩ := hrow (g, cond, roles) (hl _ (by simp))
      rw [List.any_cons, List.any_cons, ih (fun row hr => hl row (by simp [hr]))]
      have hb : (g == E.tag) = (g == E'.tag) := by
        have := ht.beq g h1
        rwa [BEq.comm (a := E.tag), BEq.comm (a := E'.tag)] at this
      congr 1
      simp only [hb]
      cases cond with
      | none => rfl
      | some c => simp only [view_sv h c.1 (h2 c rfl)]
  simp only [isSemanticRoleElement, view_dynamic h]
  exact congrArg _ (key semanticRoleRows (fun _ h => h))

theorem view_hasContent (orc : JsText) : hasContent orc E = hasContent orc E' := by
  obtain ⟨h1, h2, h3, h4⟩ := nodeView_parts h.node
  unfold hasContent childAnc
  rw [h1]
  exact contentNodes_view orc (.cons (.element h2 h3.shadow) h.anc) h4

theorem view_labelable : hasLabelableDescendant E = hasLabelableDescendant E' :=
  anyDesc_view (nodeView_parts h.node).2.2.2

theorem view_figure :
    ((figureChildren E.e).findIdx? isFigcaption = (figureChildren E'.e).findIdx? isFigcaption) ∧
      (figureChildren E.e).length = (figureChildren E'.e).length := by
  refine figure_view (nodeView_parts h.node).2.2.2 _ ?_
  intro n n' h; cases h <;> rfl

theorem view_track :
    (match firstTrack E.e with
      | some tr => (⟨tr, childAnc E.e E.anc⟩ : Elem).hasSpread ||
          (⟨tr, childAnc E.e E.anc⟩ : Elem).sv "kind" == SValue.str "captions"
      | none => false) =
    (match firstTrack E'.e with
      | some tr => (⟨tr, childAnc E'.e E'.anc⟩ : Elem).hasSpread ||
          (⟨tr, childAnc E'.e E'.anc⟩ : Elem).sv "kind" == SValue.str "captions"
      | none => false) := by
  have := track_view (nodeView_parts h.node).2.2.2
    (fun | .element c => if c.form == .regular && c.name == "track" then some c else none
         | _ => none) ?_
  · rcases this with ⟨h1, h2⟩ | ⟨e, e', h1, h2, h3⟩
    · rw [show firstTrack E.e = none from h1, show firstTrack E'.e = none from h2]
    · rw [show firstTrack E.e = some e from h1, show firstTrack E'.e = some e' from h2]
      dsimp only
      have ht := (nodeView_parts h3).2.2.1
      have hs : (⟨e, childAnc E.e E.anc⟩ : Elem).hasSpread =
          (⟨e', childAnc E'.e E'.anc⟩ : Elem).hasSpread := ht.spread
      have hk : (⟨e, childAnc E.e E.anc⟩ : Elem).attr "kind" =
          (⟨e', childAnc E'.e E'.anc⟩ : Elem).attr "kind" := ht.attr "kind" (by decide +kernel)
      unfold Elem.sv
      rw [hs, hk]
  · intro n n' hn
    cases hn with
    | refl =>
      split
      · split
        · exact Or.inr ⟨_, _, rfl, rfl, .refl _⟩
        · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
    | element h0 h1 h2 =>
      dsimp only
      rw [h0.beq "track" (by decide +kernel)]
      split
      · exact Or.inr ⟨_, _, rfl, rfl, .element h0 h1 h2⟩
      · exact Or.inl ⟨rfl, rfl⟩
    | _ => exact Or.inl ⟨rfl, rfl⟩

/-! ## The checks -/

/-- The per-attribute rules give the same answer for the same attribute (sec-a11y-per-attribute,
    sec-a11y-role-property-checks). -/
theorem attrHolds_view (orc : JsText) (r : Rule) (a : Attribute) :
    attrHolds orc E r a = attrHolds orc E' r a := by
  have ht := view_tag h
  simp only [attrHolds, bne, view_dynamic h, view_interactivity h, view_hasSpread h, roleName,
    view_effectiveRole h, view_implicitRole h, ht.contains invisibleElements (by decide +kernel),
    ht.contains headingElements (by decide +kernel), ht.beq "dialog" (by decide +kernel),
    ht.beq "th" (by decide +kernel), view_has h "tabindex" (by decide +kernel), view_has h "role" (by decide +kernel),
    view_closest h ["dialog"] (by decide +kernel)]

/-- The per-token rules give the same answer for the same token (sec-a11y-role-checks). -/
theorem tokenHolds_view (r : Rule) (t : String) : tokenHolds E r t = tokenHolds E' r t := by
  have ht := view_tag h
  have hreq : (requiredPropertiesOf t).any (fun p => !E.has p) =
      (requiredPropertiesOf t).any (fun p => !E'.has p) := by
    have hp : ∀ p ∈ requiredPropertiesOf t, p ∈ namesRead := by
      intro p hp
      obtain ⟨ps, h1, h2⟩ := (requires_iff t p).mp hp
      exact (by decide +kernel : ∀ x ∈ requiredProperties, ∀ p ∈ x.2, p ∈ namesRead) _ h1 p h2
    revert hp
    generalize requiredPropertiesOf t = l
    intro hp
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [List.any_cons, List.any_cons, view_has h x (hp x (by simp)),
        ih (fun p hq => hp p (by simp [hq]))]
  have hul := ht.contains ["ul", "ol", "li", "menu"] (by decide +kernel)
  simp only [tokenHolds, view_dynamic h, view_interactivity h, view_hasSpread h,
    view_implicitRole h, view_isSemantic h, view_hasDisabled h, view_isHidden h, hreq, hul,
    ht.beq "a" (by decide +kernel), ht.beq "area" (by decide +kernel), view_has h "href" (by decide +kernel),
    ht.lookup nestedImplicitRoles (by decide +kernel), view_has h "tabindex" (by decide +kernel),
    ht.lookup interactiveRoleExceptions (by decide +kernel),
    view_closest h ["section", "article"] (by decide +kernel),
    view_handles h interactiveHandlers (by decide +kernel)]

/-- The element rules give the same answer (sec-a11y-element-checks). -/
theorem elementHolds_view (orc : JsText) (r : Rule) :
    elementHolds orc E r = elementHolds orc E' r := by
  have ht := view_tag h
  have f0 := ht.beq "video" (by decide +kernel)
  have f1 := view_has h "muted" (by decide +kernel)
  have f2 := view_has h "src" (by decide +kernel)
  have f3 := view_sv h "aria-hidden" (by decide +kernel)
  have f4 := ht.beq "a" (by decide +kernel)
  have f5 := ht.lookup requiredAttributes (by decide +kernel)
  have f6 := view_handles h keyHandlers (by decide +kernel)
  have f7 := view_handles h recommendedHandlers (by decide +kernel)
  have f8 := view_handles h interactiveHandlers (by decide +kernel)
  have f9 := view_handler h "click" (by decide +kernel)
  have f10 := view_handler h "mouseover" (by decide +kernel)
  have f11 := view_handler h "mouseout" (by decide +kernel)
  have f12 := view_handler h "focus" (by decide +kernel)
  have f13 := view_handler h "focusin" (by decide +kernel)
  have f14 := view_handler h "blur" (by decide +kernel)
  have f15 := view_handler h "focusout" (by decide +kernel)
  have f16 := view_closest h ["figure"] (by decide +kernel)
  have f17 := ht.contains distractingElements (by decide +kernel)
  have f18 := ht.contains headingElements (by decide +kernel)
  have f19 := ht.beq "button" (by decide +kernel)
  have f20 := ht.beq "input" (by decide +kernel)
  have f21 := ht.beq "img" (by decide +kernel)
  have f22 := ht.beq "label" (by decide +kernel)
  have f23 := ht.beq "figcaption" (by decide +kernel)
  have f24 := ht.beq "figure" (by decide +kernel)
  have f25 := view_has h "role" (by decide +kernel)
  have f26 := view_has h "tabindex" (by decide +kernel)
  have f27 := view_has h "contenteditable" (by decide +kernel)
  have f28 := view_has h "href" (by decide +kernel)
  have f29 := view_has h "xlink:href" (by decide +kernel)
  have f30 := view_has h "alt" (by decide +kernel)
  have f31 := view_has h "aria-label" (by decide +kernel)
  have f32 := view_has h "aria-labelledby" (by decide +kernel)
  have f33 := view_has h "type" (by decide +kernel)
  have f34 := view_has h "autocomplete" (by decide +kernel)
  have f35 := view_has h "for" (by decide +kernel)
  have f36 := view_attr h "href" (by decide +kernel)
  have f37 := view_attr h "xlink:href" (by decide +kernel)
  have f38 := view_sv h "inert" (by decide +kernel)
  have f39 := view_sv h "id" (by decide +kernel)
  have f40 := view_sv h "name" (by decide +kernel)
  have f41 := view_sv h "aria-disabled" (by decide +kernel)
  have f42 := view_sv h "autocomplete" (by decide +kernel)
  have f43 := view_stv h "tabindex" (by decide +kernel)
  have f44 := view_stv h "type" (by decide +kernel)
  have f45 := view_stv h "alt" (by decide +kernel)
  cases r
  case mediaCaption =>
    simp only [elementHolds, f0, view_hasSpread h,
      f1, f2,
      f3]
    exact congrArg (fun b => _ && !b) (view_track h)
  case missingRequired =>
    simp only [elementHolds, bne, view_hasSpread h, f4,
      f5]
    have k : (requiredAttributes.map (·.1)).Nodup := by decide +kernel
    cases hl : requiredAttributes.lookup E'.tag with
    | none => rfl
    | some rs =>
      have hr : ∀ n ∈ rs, n ∈ namesRead :=
        (by decide +kernel : ∀ x ∈ requiredAttributes, ∀ n ∈ x.2, n ∈ namesRead) _
          ((lookup_key _ k _ _).mp hl)
      have : rs.all (fun n => !E.has n) = rs.all (fun n => !E'.has n) := by
        rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
        exact forall_congr' fun n => imp_congr_right fun hn => by rw [view_has h n (hr n hn)]
      simp only [this]
  all_goals
    simp only [elementHolds, view_dynamic h, view_interactivity h, view_hasSpread h,
      view_effectiveRole h, view_isHidden h, view_labelled h, view_hasContent h orc,
      view_labelable h, view_editable h, (view_figure h).1, (view_figure h).2,
      f6,
      f7,
      f8,
      f9, f10,
      f11, f12,
      f13, f14,
      f15,
      f16,
      f17,
      f18,
      f4, f19,
      f20, f21,
      f22, f23,
      f24,
      f25, f26,
      f27, f28,
      f29, f30,
      f31, f32,
      f33, f34,
      f35,
      f36, f37,
      f3, f38,
      f39, f40,
      f41, f42,
      f43, f44, f45]

end

end SvelteStatic.Pkg92AnnexCDiagnostics03
