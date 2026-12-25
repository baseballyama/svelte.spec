/-
  Annex D.3 (SvelteStatic): exact names of attributes, handler names and tag names without an entry
  (a11y.attr.exact-name, a11y.attr.handlers, a11y.prototype-names; package
  92-annex-c-diagnostics-03).

  All three follow from the congruences of SvelteStatic/Pkg92AnnexCDiagnostics03View.lean. They
  speak about the warnings that `elementWarnings` and `a11yCheck` list, for every oracle and every
  element:

  - `exact_name`: an attribute whose name is not, letter for letter, one of `namesRead` changes no
    warning; it can only add the warnings of the per-attribute checks of that attribute itself;
  - `handler_names`, `handler_unread`: which handler names an element has, and that an event
    attribute or `on:` directive whose handler name the rules do not look for changes nothing;
  - `unlisted_same`, `unlisted_no_entry`, `unlisted_accepted`: a tag name that the clause does not
    list is treated as any other such name.
-/
import SvelteStatic.Pkg92AnnexCDiagnostics03View
import SvelteStatic.Pkg13Transitions02Accept

namespace SvelteStatic.Pkg92AnnexCDiagnostics03

open SvelteCore SvelteStatic.A11y SvelteStatic.Pkg92AnnexCDiagnostics01
  SvelteStatic.Pkg92AnnexCDiagnostics02

/-! ## The warnings of an element, counted -/

/-- The number of warnings with the code `code` that the per-attribute and per-token checks make for
    the attribute `a` of the element. -/
def ownCount (orc : JsText) (E : Elem) (code : A11yCode) (a : Attribute) : Nat :=
  attrRules.countP (fun r => attrHolds orc E r a && decide (r.code = code)) +
    ((tokensOf orc a).map (fun t =>
      tokenRules.countP (fun r => tokenHolds E r t && decide (r.code = code)))).sum

theorem countP_tagged (rs : List Rule) (p : Rule → Bool) (s : Site) (code : A11yCode) :
    (rs.filterMap (fun r => if p r then some (r, s) else none)).countP
      (fun w => decide (w.1.code = code)) = rs.countP (fun r => p r && decide (r.code = code)) := by
  rw [List.countP_filterMap]
  apply List.countP_congr
  intro r _
  cases p r <;> simp

theorem map_zipIdx_fst {α β : Type} (l : List α) (f : α → β) (g : α × Nat → β)
    (h : ∀ a i, g (a, i) = f a) : ∀ k, (l.zipIdx k).map g = l.map f := by
  induction l with
  | nil => intro k; rfl
  | cons x l ih => intro k; rw [List.zipIdx_cons, List.map_cons, List.map_cons, h, ih]

/-- The warnings of an element with a code: those of each plain attribute, and those of the
    element (sec-a11y-per-attribute, sec-a11y-element-checks). -/
theorem warnings_count (orc : JsText) (E : Elem) (code : A11yCode) :
    (elementWarnings orc E).countP (fun w => decide (w.1.code = code)) =
      (E.plain.map (ownCount orc E code)).sum +
        elementRules.countP (fun r => elementHolds orc E r && decide (r.code = code)) := by
  unfold elementWarnings
  rw [List.countP_append, countP_tagged, List.countP_flatMap]
  congr 2
  apply map_zipIdx_fst
  intro a i
  simp only [Function.comp_apply, ownCount, List.countP_append, countP_tagged, List.countP_flatMap]
  congr 2
  apply map_zipIdx_fst
  intro t j
  simp only [Function.comp_apply, countP_tagged]

theorem ownCount_view {E E' : Elem} (h : ElemView E E') (orc : JsText) (code : A11yCode)
    (a : Attribute) : ownCount orc E code a = ownCount orc E' code a := by
  simp only [ownCount, attrHolds_view h, tokenHolds_view h]

/-- Two elements that agree on what the clause names and have the same plain attributes have the
    same warnings, at the same places. -/
theorem elementWarnings_view {E E' : Elem} (h : ElemView E E') (hp : E.plain = E'.plain)
    (orc : JsText) : elementWarnings orc E = elementWarnings orc E' := by
  simp only [elementWarnings, hp, attrHolds_view h, tokenHolds_view h, elementHolds_view h]

/-! ## Adding an item to a start tag -/

/-- The element with another start tag. -/
def withTag (E : Elem) (l : List AttrItem) : Elem := ⟨{ E.e with attributes := l }, E.anc⟩

/-- An item of a start tag that has no name of the clause: a plain attribute whose name is none of
    `namesRead`; an event attribute or an `on:` directive whose handler name is none of
    `handlersRead`; a `bind:` directive that is not a content-editable binding; another directive;
    an attach tag. A spread is not one. -/
def Unread : AttrItem → Prop
  | .attribute a => (Ctx.isEventAttribute a = false ∧ a.name ∉ namesRead) ∨
      (Ctx.isEventAttribute a = true ∧ ∃ h, a.name = "on" ++ h ∧ h ∉ handlersRead)
  | .directive d => (d.kind = .on → d.name ∉ handlersRead) ∧
      (d.kind = .bind → d.name ∉ ["textContent", "innerHTML", "innerText"])
  | .attach _ _ => True
  | .spread _ _ => False

theorem isEvent_starts {a : Attribute} (h : Ctx.isEventAttribute a = true) :
    a.name.startsWith "on" = true := by
  simp only [Ctx.isEventAttribute, Bool.and_eq_true] at h; exact h.1

theorem tagView_insert (pre post : List AttrItem) (i : AttrItem) (h : Unread i) :
    TagView (pre ++ post) (pre ++ i :: post) where
  attr := by
    intro n hn
    simp only [Elem.attr, Elem.plain, tagOnly, List.filterMap_append, List.filterMap_cons,
      List.find?_append]
    congr 1
    cases i with
    | «attribute» a =>
      rcases h with ⟨h1, h2⟩ | ⟨h1, _⟩
      · simp only [h1, Bool.false_eq_true, ite_false]
        rw [List.find?_cons_of_neg]
        simp only [beq_iff_eq]
        rintro rfl; exact h2 hn
      · simp only [h1, ite_true]
    | _ => rfl
  spread := by
    simp only [Elem.hasSpread, tagOnly, List.any_append, List.any_cons]
    cases i with
    | spread e s => exact h.elim
    | _ => simp
  handlers := by
    intro k hk
    simp only [Elem.handlers, tagOnly, List.filterMap_append, List.filterMap_cons, List.mem_append]
    cases i with
    | «attribute» a =>
      rcases h with ⟨h1, _⟩ | ⟨h1, m, h2, h3⟩
      · simp only [h1, Bool.false_eq_true, ite_false]
      · simp only [h1, ite_true, List.mem_cons, (ofList_drop2 a.name m (isEvent_starts h1)).mpr h2]
        have : k ≠ m := fun e => h3 (e ▸ hk)
        simp [this]
    | directive d =>
      by_cases hd : d.kind = .on
      · have : (d.kind == DirectiveKind.on) = true := by rw [hd]; rfl
        have hne : k ≠ d.name := fun e => h.1 hd (e ▸ hk)
        simp [this, hne]
      · have : (d.kind == DirectiveKind.on) = false := by
          revert hd; generalize d.kind = q; cases q <;> first | (intro h; exact absurd rfl h) | (intro _; rfl)
        simp [this]
    | _ => exact Iff.rfl
  editable := by
    simp only [Elem.contentEditableBinding, tagOnly, List.any_append, List.any_cons]
    cases i with
    | directive d =>
      by_cases hd : d.kind = .bind
      · have := h.2 hd
        have hc : ["textContent", "innerHTML", "innerText"].contains d.name = false := by
          rw [← Bool.not_eq_true, List.contains_iff_mem]; exact this
        simp only [hc, Bool.and_false, Bool.false_or]
      · have : (d.kind == DirectiveKind.bind) = false := by
          revert hd; generalize d.kind = q; cases q <;> first | (intro h; exact absurd rfl h) | (intro _; rfl)
        simp only [this, Bool.false_and, Bool.false_or]
    | _ => simp

theorem elemView_tag (E : Elem) {l l' : List AttrItem} (h : TagView l l') :
    ElemView (withTag E l) (withTag E l') :=
  ⟨.element (.inl rfl) h (.of_refl _), ListSim.ancView_refl _⟩

/-! ## a11y.attr.exact-name -/

/-- **a11y.attr.exact-name**: "the presence and value of an attribute MUST be determined by its
    exact, case-sensitive name". Add a plain attribute `a` anywhere in the start tag of an element.
    If its name is not exactly one of the names that the clause looks up, then
    1. every check of the element is reported as without `a`: the attribute gives no element rule a
       presence or a value;
    2. every per-attribute and per-token check of every other attribute gives the same answer (for
       instance a required property of a role, or a `tabindex`);
    3. for each code, the number of warnings grows by the number that the per-attribute checks make
       for `a` itself (these use the lowercased name, a11y.attr.lowercase-name), so by nothing else. -/
theorem exact_name (orc : JsText) (E : Elem) (pre post : List AttrItem) (a : Attribute)
    (hp : Ctx.isEventAttribute a = false) (hn : a.name ∉ namesRead) :
    (∀ r, (r, Site.element) ∈ elementWarnings orc (withTag E (pre ++ .attribute a :: post)) ↔
      (r, Site.element) ∈ elementWarnings orc (withTag E (pre ++ post))) ∧
    (∀ (r : Rule) (b : Attribute) (t : String),
      attrHolds orc (withTag E (pre ++ .attribute a :: post)) r b =
        attrHolds orc (withTag E (pre ++ post)) r b ∧
      tokenHolds (withTag E (pre ++ .attribute a :: post)) r t =
        tokenHolds (withTag E (pre ++ post)) r t) ∧
    (∀ code, (elementWarnings orc (withTag E (pre ++ .attribute a :: post))).countP
        (fun w => decide (w.1.code = code)) =
      (elementWarnings orc (withTag E (pre ++ post))).countP (fun w => decide (w.1.code = code)) +
        ownCount orc (withTag E (pre ++ post)) code a) := by
  have hv := elemView_tag E (tagView_insert pre post (.attribute a) (.inl ⟨hp, hn⟩))
  refine ⟨?_, ?_, ?_⟩
  · intro r
    rw [mem_elementWarnings, mem_elementWarnings]
    constructor <;> intro h <;> cases h with
    | element h1 h2 => first
      | exact .element h1 (by rw [elementHolds_view hv]; exact h2)
      | exact .element h1 (by rw [← elementHolds_view hv]; exact h2)
  · intro r b t
    exact ⟨(attrHolds_view hv orc r b).symm, (tokenHolds_view hv r t).symm⟩
  · intro code
    rw [warnings_count, warnings_count]
    have h1 : (withTag E (pre ++ .attribute a :: post)).plain =
        (tagOnly pre).plain ++ a :: (tagOnly post).plain := by
      simp [Elem.plain, withTag, tagOnly, List.filterMap_append, hp]
    have h2 : (withTag E (pre ++ post)).plain = (tagOnly pre).plain ++ (tagOnly post).plain := by
      simp [Elem.plain, withTag, tagOnly, List.filterMap_append]
    have h3 : ownCount orc (withTag E (pre ++ .attribute a :: post)) code =
        ownCount orc (withTag E (pre ++ post)) code := funext fun b => (ownCount_view hv orc code b).symm
    simp only [h1, h2, h3, List.map_append, List.map_cons, List.sum_append, List.sum_cons,
      elementHolds_view hv]
    omega

/-- The names of the clause have no ASCII upper-case letter, so an attribute whose name has one is
    never the attribute that a check looks up, whatever name it has in lower case: `ALT` is not
    `alt`, and `ariA-label` is not `aria-label`. It satisfies the hypothesis of `exact_name`. -/
theorem upper_unread (n : String) (c : Char) (hc : c ∈ n.toList) (hu : 0x41 ≤ c.toNat ∧ c.toNat ≤ 0x5A) :
    n ∉ namesRead ∧ ¬IsAria n := by
  have h1 : ∀ m ∈ namesRead ++ ariaAttributeNames, ∀ c ∈ m.toList,
      ¬(0x41 ≤ c.toNat ∧ c.toNat ≤ 0x5A) := by decide +kernel
  refine ⟨fun h => h1 n (List.mem_append_left _ h) c hc hu, fun h => ?_⟩
  rw [← isAria_iff, isAriaAttribute, List.contains_iff_mem] at h
  exact h1 n (List.mem_append_right _ h) c hc hu

/-- a11y.attr.exact-name, first example (`<img ALT="photo">`): an `img` element without a spread
    none of whose plain attributes is named exactly `alt` is reported with
    `a11y_missing_attribute`, whatever other attributes it has. -/
theorem img_exact_alt (orc : JsText) (E : Elem) (ht : E.tag = "img") (hs : ¬HasSpread E)
    (h : ∀ a, IsPlain E a → a.name ≠ "alt") : (Rule.missingRequired, .element) ∈ elementWarnings orc E := by
  rw [missing_required_iff]
  refine ⟨rfl, hs, by rw [ht]; decide, ["alt"], by rw [ht]; decide +kernel, ?_⟩
  intro n hn
  rw [List.mem_singleton.mp hn]
  rintro ⟨a, h1, h2⟩; exact h a h1 h2

/-- a11y.attr.exact-name, second example (`ARIA-REQUIRED` on an `li`): an attribute whose name has
    an ASCII upper-case letter, or is for another reason not exactly an ARIA attribute, is never
    reported by the role and property rules (a11y.supports-props.explicit,
    a11y.supports-props.implicit), whatever its lowercased name. -/
theorem supports_exact (orc : JsText) (E : Elem) (i : Nat) (a : Attribute) (ha : E.plain[i]? = some a)
    (hn : ¬IsAria a.name) (r : Rule)
    (hr : r.code = .a11y_role_supports_aria_props ∨ r.code = .a11y_role_supports_aria_props_implicit) :
    (r, .attr i) ∉ elementWarnings orc E := by
  intro h
  rcases hr with hr | hr
  · obtain ⟨j, b, hj, hb, _, _, _, hu⟩ := supports_props_explicit.1 orc E r _ hr h
    cases hj; rw [ha] at hb; cases hb; exact hn hu.2.1
  · obtain ⟨j, b, hj, hb, _, _, _, hu⟩ := supports_props_implicit.1 orc E r _ hr h
    cases hj; rw [ha] at hb; cases hb; exact hn hu.2.1

/-! ## a11y.attr.handlers -/

/-- **a11y.attr.handlers**, first sentence: "Only event attributes and `on:` directives contribute
    handler names". `h` is a handler name of an element exactly when `on` and `h` is the name of an
    event attribute of it (so `onClick` contributes `Click` and `onclickcapture` contributes
    `clickcapture`), or it has an `on:` directive with the name `h`. The condition mentions neither
    the modifiers nor the value of the directive. -/
theorem handler_names (E : Elem) (h : String) : h ∈ E.handlers ↔
    (∃ a, AttrItem.attribute a ∈ E.e.attributes ∧ Ctx.isEventAttribute a = true ∧
      a.name = "on" ++ h) ∨
    (∃ d, AttrItem.directive d ∈ E.e.attributes ∧ d.kind = .on ∧ d.name = h) := mem_handlers E h

/-- a11y.attr.handlers, "one of the handler names that the rules below look for": add an event
    attribute or an `on:` directive anywhere in the start tag of an element. If the handler name
    that it contributes is none of `handlersRead`, the element has exactly the same warnings, at
    the same places. -/
theorem handler_unread (orc : JsText) (E : Elem) (pre post : List AttrItem) (i : AttrItem) (h : String)
    (hi : (∃ a, i = .attribute a ∧ Ctx.isEventAttribute a = true ∧ a.name = "on" ++ h) ∨
      (∃ d, i = .directive d ∧ d.kind = .on ∧ d.name = h))
    (hh : h ∉ handlersRead) :
    elementWarnings orc (withTag E (pre ++ i :: post)) =
      elementWarnings orc (withTag E (pre ++ post)) := by
  symm
  have hu : Unread i := by
    rcases hi with ⟨a, rfl, h1, h2⟩ | ⟨d, rfl, h1, rfl⟩
    · exact .inr ⟨h1, h, h2, hh⟩
    · exact ⟨fun _ => hh, fun h' => by rw [h1] at h'; cases h'⟩
  refine elementWarnings_view (elemView_tag E (tagView_insert pre post i hu)) ?_ orc
  simp only [Elem.plain, withTag, List.filterMap_append, List.filterMap_cons]
  rcases hi with ⟨a, rfl, h1, _⟩ | ⟨d, rfl, _, _⟩
  · simp only [h1, ite_true]
  · rfl

/-- a11y.attr.handlers, second sentence: `Click` and `clickcapture` are none of the handler names
    that the rules look for. In general, no such name has an ASCII upper-case letter, and none ends
    with `capture`. -/
theorem unread_handlers :
    "Click" ∉ handlersRead ∧ "clickcapture" ∉ handlersRead ∧
    (∀ (h : String) (c : Char), c ∈ h.toList → 0x41 ≤ c.toNat ∧ c.toNat ≤ 0x5A → h ∉ handlersRead) ∧
    (∀ h : String, h ++ "capture" ∉ handlersRead) := by
  have h1 : ∀ h ∈ handlersRead, ∀ c ∈ h.toList, ¬(0x41 ≤ c.toNat ∧ c.toNat ≤ 0x5A) := by
    decide +kernel
  have h2 : ∀ h ∈ handlersRead, ¬"capture".toList <:+ h.toList := by
    simp only [← List.isSuffixOf_iff_suffix]; decide +kernel
  refine ⟨by decide +kernel, by decide +kernel, fun h c hc hu hm => h1 h hm c hc hu, ?_⟩
  intro h hm
  exact h2 _ hm ⟨h.toList, by rw [String.toList_append]⟩

/-- `onClick={f}` and `onclickcapture={f}` change no warning of any element, wherever they stand in
    the start tag (a11y.attr.handlers). -/
theorem capture_unread (orc : JsText) (E : Elem) (pre post : List AttrItem) (n : String)
    (hn : n = "onClick" ∨ n = "onclickcapture") (f : Js) (b : Bool) (s1 s2 s3 : Span) :
    elementWarnings orc (withTag E (pre ++ .attribute ⟨n, s1, .expression f b s2, s3⟩ :: post)) =
      elementWarnings orc (withTag E (pre ++ post)) := by
  rcases hn with rfl | rfl
  · exact handler_unread orc E pre post _ "Click"
      (.inl ⟨_, rfl, (by
        simp only [Ctx.isEventAttribute, AttrValue.singleExpression?, Option.isSome_some, Bool.and_true]
        decide +kernel), (by decide +kernel : "onClick" = "on" ++ "Click")⟩) unread_handlers.1
  · exact handler_unread orc E pre post _ "clickcapture"
      (.inl ⟨_, rfl, (by
        simp only [Ctx.isEventAttribute, AttrValue.singleExpression?, Option.isSome_some, Bool.and_true]
        decide +kernel), (by decide +kernel : "onclickcapture" = "on" ++ "clickcapture")⟩) unread_handlers.2.1

/-- a11y.attr.handlers, last sentence: "A legacy forwarding directive without a handler expression
    (`on:click`) contributes its event name like any other `on:` directive". Two `on:` directives
    with the same event name, with any modifiers, with or without a handler, give an element the
    same warnings; so does an event attribute with that handler name in place of the directive. -/
theorem on_directive_same (orc : JsText) (E : Elem) (pre post : List AttrItem) (d : Directive)
    (i : AttrItem) (hd : d.kind = .on)
    (hi : (∃ d', i = .directive d' ∧ d'.kind = .on ∧ d'.name = d.name) ∨
      (∃ a, i = .attribute a ∧ Ctx.isEventAttribute a = true ∧ a.name = "on" ++ d.name)) :
    elementWarnings orc (withTag E (pre ++ .directive d :: post)) =
      elementWarnings orc (withTag E (pre ++ i :: post)) := by
  have hon : (d.kind == DirectiveKind.on) = true := by rw [hd]; rfl
  have hb : (d.kind == DirectiveKind.bind) = false := by rw [hd]; rfl
  refine elementWarnings_view (elemView_tag E ⟨?_, ?_, ?_, ?_⟩) ?_ orc
  · intro n _
    simp only [Elem.attr, Elem.plain, tagOnly, List.filterMap_append, List.filterMap_cons]
    rcases hi with ⟨d', rfl, _, _⟩ | ⟨a, rfl, h1, _⟩
    · rfl
    · simp only [h1, ite_true]
  · simp only [Elem.hasSpread, tagOnly, List.any_append, List.any_cons]
    rcases hi with ⟨d', rfl, _, _⟩ | ⟨a, rfl, _, _⟩ <;> rfl
  · intro k _
    simp only [Elem.handlers, tagOnly, List.filterMap_append, List.filterMap_cons, hon, ite_true]
    rcases hi with ⟨d', rfl, h1, h2⟩ | ⟨a, rfl, h1, h2⟩
    · have : (d'.kind == DirectiveKind.on) = true := by rw [h1]; rfl
      simp only [this, ite_true, h2]
    · simp only [h1, ite_true, (ofList_drop2 a.name d.name (isEvent_starts h1)).mpr h2]
  · simp only [Elem.contentEditableBinding, tagOnly, List.any_append, List.any_cons, hb,
      Bool.false_and]
    rcases hi with ⟨d', rfl, h1, _⟩ | ⟨a, rfl, _, _⟩
    · have : (d'.kind == DirectiveKind.bind) = false := by rw [h1]; rfl
      simp only [this, Bool.false_and]
    · rfl
  · simp only [Elem.plain, withTag, List.filterMap_append, List.filterMap_cons]
    rcases hi with ⟨d', rfl, _, _⟩ | ⟨a, rfl, h1, _⟩
    · rfl
    · simp only [h1, ite_true]

/-! ## a11y.prototype-names -/

/-- **a11y.prototype-names**, the general statement: a tag name that no table and no rule of the
    clause lists is treated as any other such name. Two elements that differ only in tag names that
    are not listed, their own, those of the elements inside them at any depth and those of their
    ancestors, have the same warnings, at the same places. (`ElemView` also allows start tags that
    agree on the names of the clause; the plain attributes of the element itself are the same.) -/
theorem unlisted_same (orc : JsText) (E E' : Elem) (h : ElemView E E')
    (hp : E.e.attributes = E'.e.attributes) : elementWarnings orc E = elementWarnings orc E' :=
  elementWarnings_view h (by simp only [Elem.plain, hp]) orc

/-- `unlisted_same` for the element alone: only its tag name changes. -/
theorem unlisted_rename (orc : JsText) (E : Elem) (n : String) (h : E.e.name ∉ tagsRead)
    (hn : n ∉ tagsRead) :
    elementWarnings orc E = elementWarnings orc ⟨{ E.e with name := n }, E.anc⟩ := by
  obtain ⟨⟨form, name, nsp, attrs, ch, ending, sp⟩, anc⟩ := E
  exact unlisted_same orc _ _ ⟨.element (.inr ⟨h, hn⟩) (.refl _) (.of_refl _), ListSim.ancView_refl _⟩ rfl

theorem not_tag {E : Elem} (h : E.tag ∉ tagsRead) {l : List String} (hl : ∀ m ∈ l, m ∈ tagsRead) :
    E.tag ∉ l := fun h' => h (hl _ h')

/-- The rules made once per element that do not need an entry of the tag name in a table: the
    interaction rules (sec-a11y-interaction-checks). -/
def interactionRules : List Rule :=
  [.clickEvents, .noninteractiveTabindex, .noninteractiveInteractions, .staticInteractions,
   .mouseover, .mouseout]

/-- **a11y.prototype-names**, table by table: "A tag name that is not listed in a table of this
    clause MUST be treated as having no entry in that table". An element with such a tag name has no
    implicit role and no nested implicit role, is static, is a semantic role element for no role,
    has no required attributes, is neither an invisible, a heading nor a distracting element, and
    has no exceptions for interactive roles; so no element rule other than the interaction rules
    applies to it. -/
theorem unlisted_no_entry (E : Elem) (h : E.tag ∉ tagsRead) :
    implicitRole E = none ∧ (∀ role, (E.tag, role) ∉ nestedImplicitRoles) ∧ Static E ∧
    (∀ role, ¬SemanticRole role E) ∧ (∀ names, (E.tag, names) ∉ requiredAttributes) ∧
    (∀ roles, (E.tag, roles) ∉ interactiveRoleExceptions) ∧
    E.tag ∉ invisibleElements ++ headingElements ++ distractingElements ∧
    (∀ orc r s, r ∈ elementRules → (r, s) ∈ elementWarnings orc E → r ∈ interactionRules) := by
  have key : ∀ {β : Type} (l : List (String × β)), (∀ m ∈ l.map (·.1), m ∈ tagsRead) →
      ∀ b, (E.tag, b) ∉ l := fun l hl b hb => h (hl _ (List.mem_map.mpr ⟨_, hb, rfl⟩))
  have ne : ∀ m ∈ tagsRead, E.tag ≠ m := fun m hm e => h (e ▸ hm)
  have hreq := key requiredAttributes (by decide +kernel)
  refine ⟨?_, key _ (by decide +kernel), ?_, ?_, hreq, key _ (by decide +kernel),
    not_tag h (by decide +kernel), ?_⟩
  · cases hr : implicitRole E with
    | none => rfl
    | some role =>
      rcases (implicitRole_iff E role).mp hr with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, _, h1⟩
      · exact absurd h1 (ne _ (by decide +kernel))
      · exact absurd h1 (ne _ (by decide +kernel))
      · exact absurd h1 (key elementRoles (by decide +kernel) role)
  · have hi : ¬Interactive E := by
      rintro (⟨h1 | h1, _⟩ | h1)
      · exact ne _ (by decide +kernel) h1
      · exact ne _ (by decide +kernel) h1
      · exact not_tag h (l := interactiveElements) (by decide +kernel) h1
    refine ⟨hi, ?_⟩
    rintro ⟨_, ⟨h1, _⟩ | h1⟩
    · exact ne _ (by decide +kernel) h1
    · exact not_tag h (l := nonInteractiveElements) (by decide +kernel) h1
  · rintro role ⟨_, cond, roles, h1, _⟩
    exact key semanticRoleRows (by decide +kernel) _ h1
  · intro orc r s hr hw
    rw [elementRule_iff orc E r hr] at hw
    have hb : ∀ m ∈ tagsRead, (E.tag == m) = false := fun m hm => by simpa using ne m hm
    have hd : E.tag ∉ distractingElements := not_tag h (by decide +kernel)
    have hh : E.tag ∉ headingElements := not_tag h (by decide +kernel)
    have hl : requiredAttributes.lookup E.tag = none := lookup_none _ _ (fun h' => h
      ((by decide +kernel : ∀ m ∈ requiredAttributes.map (·.1), m ∈ tagsRead) _ h'))
    obtain ⟨_, hw⟩ := hw
    cases r <;> first
      | (simp only [interactionRules]; decide)
      | exact absurd hr (by decide)
      | (simp [elementHolds, hd, hh, hl, hb "a" (by decide +kernel),
          hb "button" (by decide +kernel), hb "input" (by decide +kernel),
          hb "img" (by decide +kernel), hb "label" (by decide +kernel),
          hb "video" (by decide +kernel), hb "figcaption" (by decide +kernel),
          hb "figure" (by decide +kernel)] at hw)

/-- An element without attributes whose tag name is not listed has no warnings at all, whatever it
    contains and wherever it stands (a11y.prototype-names). -/
theorem unlisted_no_warning (orc : JsText) (E : Elem) (h : E.tag ∉ tagsRead)
    (ha : E.e.attributes = []) : elementWarnings orc E = [] := by
  have hp : E.plain = [] := by simp [Elem.plain, ha]
  have hh : E.handlers = [] := by simp [Elem.handlers, ha]
  rw [List.eq_nil_iff_forall_not_mem]
  rintro ⟨r, s⟩ hw
  have hw' := hw
  rw [mem_elementWarnings] at hw
  cases hw with
  | attr _ h1 => rw [hp] at h1; simp at h1
  | token _ h1 => rw [hp] at h1; simp at h1
  | element hr h1 =>
    have hi := (unlisted_no_entry E h).2.2.2.2.2.2.2 orc r _ hr hw'
    simp only [interactionRules, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [elementHolds, hh, Elem.handles, Elem.has, hp] at h1

/-- **a11y.prototype-names**, "`<constructor></constructor>` compiles without accessibility
    warnings", for every tag name that is not listed: the component whose template is an element of
    that name, without attributes and content, is accepted (`check` reports no error) and has no
    accessibility warning (`a11yCheck`), for all compile options and oracles. -/
theorem unlisted_accepted (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (orc : JsText)
    (opt : RendererOption) (src : String) (ts : Bool) (n : String) (nsp sp : Span) (ending : ElementEnd)
    (h : n ∉ tagsRead) :
    let c : Component := ⟨src, ts, [], [], [], [.element ⟨.regular, n, nsp, [], [], ending, sp⟩]⟩
    errors (check syn st o c) = [] ∧ a11yCheck syn st o orc opt c = [] := by
  intro c
  constructor
  · have hs : n ≠ "slot" := fun e => h (e ▸ (by decide +kernel : "slot" ∈ tagsRead))
    exact (Pkg13Transitions02.motion_listed (p := .top) syn st o
      (e := ⟨.regular, n, nsp, [], [], ending, sp⟩) (.regular rfl hs rfl rfl) trivial
      (fun _ hi => by cases hi) (fun _ hi => by cases hi)).mpr (by
        rintro (⟨_, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, l, _, m, _, r, h1, _⟩ | ⟨⟨_, h1, _⟩, _⟩ |
          ⟨_, _, h1, _⟩)
        · exact absurd h1 List.not_mem_nil
        · exact absurd h1 List.not_mem_nil
        · cases l <;> cases h1
        · exact absurd h1 List.not_mem_nil
        · exact absurd h1 List.not_mem_nil)
  · have hw : ∀ x ∈ checkedElements c, elementWarnings orc x.elem = [] := by
      intro x hx
      have hx : x = ⟨⟨⟨.regular, n, nsp, [], [], ending, sp⟩, []⟩, []⟩ := by
        simp only [c, checkedElements, occNodes, occNode, occElement, List.append_nil] at hx
        split at hx
        · exact List.mem_singleton.mp hx
        · cases hx
      subst hx
      exact unlisted_no_warning orc _ h rfl
    have hr : a11yRaw orc c = [] := by
      unfold a11yRaw
      rw [List.flatMap_eq_nil_iff]
      intro x hx; rw [hw x hx]; rfl
    unfold a11yCheck a11yWarnings
    split
    · rfl
    · rw [hr]; rfl

/-- a11y.prototype-names, "including names that coincide with properties of `Object.prototype`":
    none of these names is listed. -/
theorem prototype_unlisted :
    ∀ n ∈ ["constructor", "toString", "valueOf", "hasOwnProperty", "isPrototypeOf",
      "propertyIsEnumerable", "toLocaleString", "__proto__", "__defineGetter__", "__defineSetter__",
      "__lookupGetter__", "__lookupSetter__"], n ∉ tagsRead := by decide +kernel

end SvelteStatic.Pkg92AnnexCDiagnostics03
