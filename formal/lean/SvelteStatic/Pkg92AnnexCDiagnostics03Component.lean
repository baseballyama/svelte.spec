/-
  Annex D.3 (SvelteStatic): the names of attributes, handlers and elements for whole components, and
  the tables of the rules of the package 92-annex-c-diagnostics-03 with their entries written out.

  SvelteStatic/Pkg92AnnexCDiagnostics03Names.lean speaks about the checks of one element. An
  implementation could still treat a tag name that is not listed in a special way before these checks,
  for instance by not checking the element at all. `component_checked` excludes that: two components
  that differ only in what the clause does not name have corresponding checked elements, with the
  same `svelte-ignore` comments, and `component_same` and `component_element_codes` compare the
  warnings of the components.
-/
import SvelteStatic.Pkg92AnnexCDiagnostics03Names

namespace SvelteStatic.Pkg92AnnexCDiagnostics03

open SvelteCore SvelteStatic.A11y SvelteStatic.Pkg92AnnexCDiagnostics01
  SvelteStatic.Pkg92AnnexCDiagnostics02

/-! ## The checked elements of two components (sec-a11y-applicability) -/

/-- Two checked elements that agree on everything that the clause names (`ElemView`), and to which
    the same `svelte-ignore` comments apply. -/
structure OccView (o o' : Occ) : Prop where
  elem : ElemView o.elem o'.elem
  ignores : o.ignores = o'.ignores

/-- Whether an element is checked depends only on names of the clause (a11y.scope.elements,
    a11y.scope.not-components). -/
theorem isChecked_view {anc anc' : List Anc} (ha : ListSim AncView anc anc') {form : ElementForm}
    {name name' : String} (hn : NameView name name') {nsp nsp' sp sp' : Span}
    {attrs attrs' : List AttrItem} {ch ch' : List Node} {ending ending' : ElementEnd} :
    isChecked anc ⟨form, name, nsp, attrs, ch, ending, sp⟩ =
      isChecked anc' ⟨form, name', nsp', attrs', ch', ending', sp'⟩ := by
  simp only [isChecked, isRegular, Ctx.isSlotElement, Ctx.isTitleElement, enclosing_view ha,
    hn.beq "slot" (by decide +kernel), hn.beq "title" (by decide +kernel)]

mutual

/-- The same node inside ancestors that agree on the names of the clause. -/
theorem occNode_anc {anc anc' : List Anc} (ha : ListSim AncView anc anc') (ign : List String)
    (n : Node) : ListSim OccView (occNode anc ign n) (occNode anc' ign n) := by
  match n with
  | .element ⟨form, name, nsp, attrs, ch, ending, sp⟩ =>
    simp only [occNode, occElement]
    rw [isChecked_view (attrs' := attrs) (ch' := ch) (ending' := ending) (nsp' := nsp) (sp' := sp)
      ha (.inl rfl)]
    refine ListSim.append ?_ (occNodes_anc (.cons (.refl _) ha) _ _ ch)
    split
    · exact .cons ⟨⟨.refl _, ha⟩, rfl⟩ .nil
    · exact .nil
  | .ifBlock ⟨bs, alt, _⟩ =>
    simp only [occNode, occIf]
    exact (occBranches_anc (.cons (.refl _) ha) _ bs).append (occOpt_anc (.cons (.refl _) ha) _ alt)
  | .eachBlock ⟨_, _, _, _, body, alt, _⟩ =>
    simp only [occNode, occEach]
    exact (occNodes_anc (.cons (.refl _) ha) _ _ body).append (occOpt_anc (.cons (.refl _) ha) _ alt)
  | .awaitBlock ⟨_, p, t, c, _⟩ =>
    simp only [occNode, occAwait]
    exact ((occOpt_anc (.cons (.refl _) ha) _ p).append
      (occClause_anc (.cons (.refl _) ha) _ t)).append (occClause_anc (.cons (.refl _) ha) _ c)
  | .keyBlock ⟨_, body, _⟩ =>
    simp only [occNode, occKey]; exact occNodes_anc (.cons (.refl _) ha) _ _ body
  | .snippetBlock ⟨_, _, _, body, _⟩ =>
    simp only [occNode, occSnippet]; exact occNodes_anc (.cons (.refl _) ha) _ _ body
  | .text _ | .comment _ | .expressionTag _ | .htmlTag _ | .renderTag _ | .constTag _
  | .debugTag _ | .declarationTag _ => simp only [occNode]; exact .nil

theorem occNodes_anc {anc anc' : List Anc} (ha : ListSim AncView anc anc')
    (ign pend : List String) (l : List Node) :
    ListSim OccView (occNodes anc ign pend l) (occNodes anc' ign pend l) := by
  match l with
  | [] => simp only [occNodes]; exact .nil
  | n :: l =>
    have hstep := fun i => occNode_anc ha i n
    unfold occNodes
    split
    · exact occNodes_anc ha _ _ l
    · exact occNodes_anc ha _ _ l
    · exact (hstep _).append (occNodes_anc ha _ _ l)

theorem occOpt_anc {anc anc' : List Anc} (ha : ListSim AncView anc anc') (ign : List String)
    (l : Option (List Node)) : ListSim OccView (occOpt anc ign l) (occOpt anc' ign l) := by
  match l with
  | none => simp only [occOpt]; exact .nil
  | some l => simp only [occOpt]; exact occNodes_anc ha _ _ l

theorem occBranches_anc {anc anc' : List Anc} (ha : ListSim AncView anc anc') (ign : List String)
    (l : List IfBranch) : ListSim OccView (occBranches anc ign l) (occBranches anc' ign l) := by
  match l with
  | [] => simp only [occBranches]; exact .nil
  | ⟨_, b, _⟩ :: l =>
    simp only [occBranches, occBranch]
    exact (occNodes_anc ha _ _ b).append (occBranches_anc ha _ l)

theorem occClause_anc {anc anc' : List Anc} (ha : ListSim AncView anc anc') (ign : List String)
    (l : Option AwaitClause) : ListSim OccView (occClause anc ign l) (occClause anc' ign l) := by
  match l with
  | none => simp only [occClause]; exact .nil
  | some ⟨_, b, _, _⟩ => simp only [occClause]; exact occNodes_anc ha _ _ b

end

mutual

/-- The checked elements of two nodes that agree on the names of the clause correspond. -/
theorem occNode_view {anc anc' : List Anc} (ha : ListSim AncView anc anc') (ign : List String)
    {n n' : Node} (h : NodeView n n') :
    ListSim OccView (occNode anc ign n) (occNode anc' ign n') := by
  match h with
  | .refl n => exact occNode_anc ha ign n
  | .element (form := form) (name := name) (name' := name') (nsp := nsp) (nsp' := nsp') (sp := sp)
      (sp' := sp') (attrs := attrs) (attrs' := attrs') (ch := ch) (ch' := ch') (ending := ending)
      (ending' := ending') hn ht hc =>
    simp only [occNode, occElement]
    rw [isChecked_view (attrs' := attrs') (ch' := ch') (ending' := ending') (nsp' := nsp')
      (sp' := sp') ha hn]
    refine ListSim.append ?_ (occNodes_view (.cons (.element hn ht.shadow) ha) _ _ hc)
    split
    · exact .cons ⟨⟨.element hn ht hc, ha⟩, rfl⟩ .nil
    · exact .nil
  | .ifBlock hb hl =>
    simp only [occNode, occIf]
    exact (occBranches_view (.cons (.refl _) ha) _ hb).append (occOpt_view (.cons (.refl _) ha) _ hl)
  | .eachBlock hb hl =>
    simp only [occNode, occEach]
    exact (occNodes_view (.cons (.refl _) ha) _ _ hb).append (occOpt_view (.cons (.refl _) ha) _ hl)
  | .awaitBlock hp ht hc =>
    simp only [occNode, occAwait]
    exact ((occOpt_view (.cons (.refl _) ha) _ hp).append
      (occClause_view (.cons (.refl _) ha) _ ht)).append (occClause_view (.cons (.refl _) ha) _ hc)
  | .keyBlock hb => simp only [occNode, occKey]; exact occNodes_view (.cons (.refl _) ha) _ _ hb
  | .snippetBlock hb =>
    simp only [occNode, occSnippet]; exact occNodes_view (.cons (.refl _) ha) _ _ hb

theorem occNodes_view {anc anc' : List Anc} (ha : ListSim AncView anc anc')
    (ign pend : List String) {l l' : List Node} (h : NodesView l l') :
    ListSim OccView (occNodes anc ign pend l) (occNodes anc' ign pend l') := by
  match h with
  | .nil => simp only [occNodes]; exact .nil
  | .cons (n := n) (n' := n') hn hl =>
    have hstep := fun i => occNode_view ha i hn
    cases hn with
    | refl =>
      unfold occNodes
      split
      · exact occNodes_view ha _ _ hl
      · exact occNodes_view ha _ _ hl
      · exact (hstep _).append (occNodes_view ha _ _ hl)
    | _ => simp only [occNodes]; exact (hstep _).append (occNodes_view ha _ _ hl)

theorem occOpt_view {anc anc' : List Anc} (ha : ListSim AncView anc anc') (ign : List String)
    {l l' : Option (List Node)} (h : OptView l l') :
    ListSim OccView (occOpt anc ign l) (occOpt anc' ign l') := by
  match h with
  | .none => simp only [occOpt]; exact .nil
  | .some hl => simp only [occOpt]; exact occNodes_view ha _ _ hl

theorem occBranches_view {anc anc' : List Anc} (ha : ListSim AncView anc anc') (ign : List String)
    {l l' : List IfBranch} (h : BranchesView l l') :
    ListSim OccView (occBranches anc ign l) (occBranches anc' ign l') := by
  match h with
  | .nil => simp only [occBranches]; exact .nil
  | .cons hb hl =>
    simp only [occBranches, occBranch]
    exact (occNodes_view ha _ _ hb).append (occBranches_view ha _ hl)

theorem occClause_view {anc anc' : List Anc} (ha : ListSim AncView anc anc') (ign : List String)
    {l l' : Option AwaitClause} (h : ClauseView l l') :
    ListSim OccView (occClause anc ign l) (occClause anc' ign l') := by
  match h with
  | .none => simp only [occClause]; exact .nil
  | .some hl => simp only [occClause]; exact occNodes_view ha _ _ hl

end

/-- Two components whose templates differ only in what the clause does not name (`NodesView`: names
    of attributes that are not exactly one of `namesRead`, handler names that are not one of
    `handlersRead`, and tag names that are not one of `tagsRead`, wherever they are) have
    corresponding checked elements: as many, in the same order, related by `ElemView`, and with the
    same `svelte-ignore` comments. -/
theorem component_checked (c c' : Component) (h : NodesView c.fragment c'.fragment) :
    ListSim OccView (checkedElements c) (checkedElements c') := occNodes_view .nil _ _ h

/-! ## The warnings of two components -/

/-- The codes that a component reports, from those of each checked element. -/
theorem a11yWarnings_codes (runes : Bool) (orc : JsText) (ren : RendererModule) (c : Component)
    (hren : ∀ m, ren ≠ .module m) :
    (a11yWarnings runes orc ren c).map (·.code) = (checkedElements c).flatMap (fun x =>
      ((elementWarnings orc x.elem).map (·.1.code)).filter (fun k => !ignored runes x.ignores k)) := by
  unfold a11yWarnings
  split
  · rename_i m; exact absurd rfl (hren m)
  · unfold a11yRaw
    generalize checkedElements c = l
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [List.flatMap_cons, List.filterMap_append, List.map_append, ih, List.flatMap_cons]
      congr 1
      generalize elementWarnings orc x.elem = ws
      induction ws with
      | nil => rfl
      | cons w ws ih' =>
        rw [List.map_cons, List.map_cons, List.filterMap_cons, List.filter_cons]
        cases ignored runes x.ignores w.1.code <;> simp <;> simpa using ih'

/-- **a11y.prototype-names** and **a11y.attr.handlers** for a component: change, anywhere in the
    template, tag names that are not listed to other such names, and handler names that no rule looks
    for, and keep the plain attributes of every checked element. The component has the same
    accessibility warnings, code by code in the same order, for every mode and renderer. So an
    element named `constructor` is checked, and its content too, exactly as one named `my-element`. -/
theorem component_same (runes : Bool) (orc : JsText) (ren : RendererModule) (c c' : Component)
    (h : NodesView c.fragment c'.fragment)
    (hp : (checkedElements c).map (·.elem.plain) = (checkedElements c').map (·.elem.plain)) :
    (a11yWarnings runes orc ren c).map (·.code) = (a11yWarnings runes orc ren c').map (·.code) := by
  by_cases hren : ∃ m, ren = .module m
  · obtain ⟨m, rfl⟩ := hren; rfl
  · have hren : ∀ m, ren ≠ .module m := fun m hm => hren ⟨m, hm⟩
    rw [a11yWarnings_codes _ _ _ _ hren, a11yWarnings_codes _ _ _ _ hren]
    have hs := component_checked c c' h
    revert hs hp
    generalize checkedElements c = l
    generalize checkedElements c' = l'
    intro hp hs
    induction hs with
    | nil => rfl
    | cons hx _ ih =>
      simp only [List.map_cons, List.cons.injEq] at hp
      simp only [List.flatMap_cons, ih hp.2, elementWarnings_view hx.elem hp.1, hx.ignores]

/-- The number of warnings of an element with a code that only element rules emit is the same for
    elements that agree on the names of the clause, whatever their other attributes are. -/
theorem element_code_view {E E' : Elem} (h : ElemView E E') (orc : JsText) (code : A11yCode)
    (hc : ∀ r : Rule, r.code = code → r ∈ elementRules) :
    (elementWarnings orc E).countP (fun w => decide (w.1.code = code)) =
      (elementWarnings orc E').countP (fun w => decide (w.1.code = code)) := by
  have own : ∀ (E : Elem) a, ownCount orc E code a = 0 := by
    intro E a
    have hz : ∀ (rs : List Rule) (p : Rule → Bool), (∀ r ∈ rs, r ∉ elementRules) →
        rs.countP (fun r => p r && decide (r.code = code)) = 0 := by
      intro rs p hrs
      rw [List.countP_eq_zero]
      intro r hr hh
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
      exact hrs r hr (hc r hh.2)
    unfold ownCount
    rw [hz _ _ (by decide)]
    simp only [hz tokenRules _ (by decide), Nat.zero_add]
    induction tokensOf orc a with
    | nil => rfl
    | cons _ _ ih => simpa using ih
  have sum0 : ∀ (E : Elem) (l : List Attribute), (l.map (ownCount orc E code)).sum = 0 := by
    intro E l
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.map_cons, List.sum_cons, own, ih]
  rw [warnings_count, warnings_count, sum0, sum0]
  simp only [elementHolds_view h]

/-- **a11y.attr.exact-name** for a component: add, remove or rename, anywhere in the template,
    attributes whose names are not exactly those that the clause looks up (`ALT` on an `img`, `HREF`
    on an `a`, `POPOVER` or `KIND` on an element inside another one). Every code that only element
    rules emit (all the codes of sec-a11y-interaction-checks and sec-a11y-element-specific-checks,
    `element_codes`) is reported by `a11yCheck` the same number of times, when the two components
    have the same mode and are not compiled for a renderer module. -/
theorem component_element_codes (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (orc : JsText)
    (opt : RendererOption) (c c' : Component) (h : NodesView c.fragment c'.fragment)
    (hm : determineMode syn st o c = determineMode syn st o c')
    (hr : ∀ m, rendererModule syn opt c ≠ .module m)
    (hr' : ∀ m, rendererModule syn opt c' ≠ .module m) (code : A11yCode)
    (hc : ∀ r : Rule, r.code = code → r ∈ elementRules) :
    (a11yCheck syn st o orc opt c).countP (fun d => decide (d.code = code)) =
      (a11yCheck syn st o orc opt c').countP (fun d => decide (d.code = code)) := by
  rw [a11yCheck_count _ _ _ _ _ _ _ hr, a11yCheck_count _ _ _ _ _ _ _ hr', hm]
  have hs := component_checked c c' h
  revert hs
  generalize checkedElements c = l
  generalize checkedElements c' = l'
  intro hs
  induction hs with
  | nil => rfl
  | cons hx _ ih =>
    simp only [List.map_cons, List.sum_cons, ih, hx.ignores, element_code_view hx.elem orc code hc]

/-- The codes of `component_element_codes`: each is emitted by element rules only. -/
theorem element_codes : ∀ code ∈
    [A11yCode.a11y_click_events_have_key_events, .a11y_no_noninteractive_tabindex,
     .a11y_no_noninteractive_element_interactions, .a11y_no_static_element_interactions,
     .a11y_mouse_events_have_key_events, .a11y_consider_explicit_label, .a11y_invalid_attribute,
     .a11y_missing_attribute, .a11y_autocomplete_valid, .a11y_img_redundant_alt,
     .a11y_label_has_associated_control, .a11y_media_has_caption, .a11y_figcaption_parent,
     .a11y_figcaption_index, .a11y_distracting_elements, .a11y_missing_content],
    ∀ r : Rule, r.code = code → r ∈ elementRules := by
  intro code hc r hr
  subst hr
  revert hc
  cases r <;> simp [Rule.code, elementRules]

/-! ## The tables of the rules, written out (sec-a11y-element-sets, sec-a11y-handler-classes) -/

/-- **a11y.missing-attribute.required** with the table of required attributes written out: the
    condition mentions the five tag names of the table and the attributes of each row. -/
theorem missing_required_rows (E : Elem) : MissingRequired E ↔ ¬HasSpread E ∧
    ((E.tag = "area" ∧ ¬HasAttr E "alt" ∧ ¬HasAttr E "aria-label" ∧ ¬HasAttr E "aria-labelledby") ∨
     (E.tag = "html" ∧ ¬HasAttr E "lang") ∨
     (E.tag = "iframe" ∧ ¬HasAttr E "title") ∨
     (E.tag = "img" ∧ ¬HasAttr E "alt") ∨
     (E.tag = "object" ∧ ¬HasAttr E "title" ∧ ¬HasAttr E "aria-label" ∧
       ¬HasAttr E "aria-labelledby")) := by
  unfold MissingRequired
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨ha, names, h, hn⟩
    simp only [requiredAttributes, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> simp_all
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩) <;> rw [h] <;>
      refine ⟨by decide, _, by simp [requiredAttributes]; rfl, ?_⟩ <;> simp [h']

/-- **a11y.static-interactions**, the interactive handlers written out (sec-a11y-handler-classes). -/
theorem interactive_handler_names (E : Elem) : (∃ h ∈ interactiveHandlers, HandlerName E h) ↔
    ∃ h ∈ ["keypress", "keydown", "keyup", "click", "contextmenu", "dblclick", "drag", "dragend",
      "dragenter", "dragexit", "dragleave", "dragover", "dragstart", "drop", "mousedown",
      "mouseenter", "mouseleave", "mousemove", "mouseout", "mouseover", "mouseup", "pointerdown",
      "pointerup", "pointermove", "pointerenter", "pointerleave", "pointerover", "pointerout",
      "pointercancel", "touchstart", "touchend", "touchmove", "touchcancel"], HandlerName E h := Iff.rfl

/-- The non-interactive elements written out (sec-a11y-interactivity step 2), which
    **a11y.noninteractive-interactions** and **a11y.static-interactions** use. -/
theorem noninteractive_tags (E : Elem) : NonInteractive E ↔ ¬Interactive E ∧
    ((E.tag = "section" ∧ (HasAttr E "aria-label" ∨ HasAttr E "aria-labelledby")) ∨
     E.tag ∈ ["abbr", "address", "article", "aside", "blockquote", "br", "caption", "code", "dd",
      "del", "details", "dfn", "dir", "dl", "dt", "em", "fieldset", "figcaption", "figure",
      "footer", "form", "h1", "h2", "h3", "h4", "h5", "h6", "hr", "html", "img", "ins", "label",
      "legend", "li", "main", "mark", "marquee", "math", "menu", "meter", "nav", "ol", "optgroup",
      "output", "p", "pre", "progress", "ruby", "strong", "sub", "sup", "table", "tbody", "tfoot",
      "thead", "time", "ul"]) := Iff.rfl

/-! ## Examples -/

/-- A component with a template. -/
def exComponent (l : List Node) : Component := ⟨"", false, [], [], [], l⟩

/-- A text attribute. -/
def exText2 (n v : String) : AttrItem :=
  .attribute ⟨n, default, .chunks .double [.text v v default], default⟩

/-- An element of the source. -/
def exNode (n : String) (as : List AttrItem) (ch : List Node) : Node :=
  .element ⟨.regular, n, default, as, ch, .endTag, default⟩

/-- `component_same` applies to `<constructor tabindex="0"><valueOf><img></valueOf></constructor>`
    and `<my-element tabindex="0"><b-c><img></b-c></my-element>`; both have two warnings. -/
theorem example_component_same (orc : JsText) (hz : orc.toNumber "0" = .number true .zero) :
    let c := exComponent [exNode "constructor" [exText2 "tabindex" "0"]
      [exNode "valueOf" [] [exNode "img" [] []]]]
    let c' := exComponent [exNode "my-element" [exText2 "tabindex" "0"]
      [exNode "b-c" [] [exNode "img" [] []]]]
    NodesView c.fragment c'.fragment ∧
    (checkedElements c).map (·.elem.plain) = (checkedElements c').map (·.elem.plain) ∧
    .a11y_no_noninteractive_tabindex ∈ (a11yWarnings true orc .unset c).map (·.code) ∧
    .a11y_missing_attribute ∈ (a11yWarnings true orc .unset c).map (·.code) := by
  intro c c'
  have hE1 : (⟨⟨⟨.regular, "constructor", default, [exText2 "tabindex" "0"],
      [exNode "valueOf" [] [exNode "img" [] []]], .endTag, default⟩, []⟩, []⟩ : Occ) ∈
      checkedElements c := List.mem_cons_self
  refine ⟨.cons (.element (.inr (by decide +kernel)) (.refl _)
      (.cons (.element (.inr (by decide +kernel)) (.refl _) (.of_refl _)) .nil)) .nil, rfl, ?_, ?_⟩
  · rw [a11yWarnings_codes _ _ _ _ (by intro m h; cases h), List.mem_flatMap]
    refine ⟨_, hE1, ?_⟩
    rw [List.mem_filter]
    refine ⟨List.mem_map.mpr ⟨(.noninteractiveTabindex, .element), ?_, rfl⟩, rfl⟩
    rw [elementRule_iff _ _ _ (by decide)]
    refine ⟨rfl, ?_⟩
    have h : ∀ orc' : JsText, orc'.toNumber = (fun s => if s = "0" then .number true .zero else .nan) →
      elementHolds orc' ⟨⟨.regular, "constructor", default, [exText2 "tabindex" "0"],
        [exNode "valueOf" [] [exNode "img" [] []]], .endTag, default⟩, []⟩
        .noninteractiveTabindex = true := by
      intro orc' h'
      simp only [elementHolds, h']; decide +kernel
    have h2 := h { orc with toNumber := fun s => if s = "0" then .number true .zero else .nan } rfl
    have hv : Elem.stv ⟨⟨.regular, "constructor", default, [exText2 "tabindex" "0"],
        [exNode "valueOf" [] [exNode "img" [] []]], .endTag, default⟩, []⟩ "tabindex" =
        .str "0" := by decide +kernel
    simp only [elementHolds, hv, hz] at h2 ⊢
    exact h2
  · rw [a11yWarnings_codes _ _ _ _ (by intro m h; cases h), List.mem_flatMap]
    refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩
    rw [List.mem_filter]
    refine ⟨List.mem_map.mpr ⟨(.missingRequired, .element), ?_, rfl⟩, rfl⟩
    rw [elementRule_iff _ _ _ (by decide)]
    exact ⟨rfl, by simp only [elementHolds]; decide +kernel⟩

/-- `component_element_codes` applies to `<button><img ALT="p"></button>` and
    `<button><img></button>` (sec-a11y-hascontent), and not to `<button><img alt="p"></button>`. -/
theorem example_component_names :
    NodesView [exNode "button" [] [exNode "img" [exText2 "ALT" "p"] []]]
      [exNode "button" [] [exNode "img" [] []]] ∧
    ¬TagView [exText2 "alt" "p"] [] := by
  have ev : Ctx.isEventAttribute ⟨"ALT", default, .chunks .double [.text "p" "p" default], default⟩ =
    false := by decide +kernel
  have h := tagView_insert [] [] (exText2 "ALT" "p") (.inl ⟨ev, by decide +kernel⟩)
  refine ⟨.cons (.element (.inl rfl) (.refl _) (.cons (.element (.inl rfl)
    ⟨fun n hn => (h.attr n hn).symm, h.spread.symm, fun k hk => (h.handlers k hk).symm,
      h.editable.symm⟩ .nil) .nil)) .nil, ?_⟩
  intro h
  have := h.attr "alt" (by decide +kernel)
  revert this
  decide +kernel

end SvelteStatic.Pkg92AnnexCDiagnostics03
