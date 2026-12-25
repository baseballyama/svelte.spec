/-
  Annex D.3 (SvelteStatic): a11y.role.effective, "The element checks MUST use the effective role"
  (sec-a11y-effectiverole; package 92-annex-c-diagnostics-02), and that the ancestors which the
  rules of SvelteStatic/Pkg92AnnexCDiagnostics02.lean read are those of the template.

  `element_checks_effective` states that the element checks read the value of `role` only through
  EffectiveRole: changing the value to any other one with the same effective role changes none of
  them. `click_events`, `noninteractive_tabindex`, `noninteractive_interactions` and
  `static_interactions` state, with `supports_props_explicit` (SvelteStatic/
  Pkg92AnnexCDiagnostics01.lean), which condition on the effective role each check that reads it
  has.
-/
import SvelteStatic.Pkg92AnnexCDiagnostics02
import SvelteStatic.Pkg92AnnexCDiagnostics01Dynamic

namespace SvelteStatic.Pkg92AnnexCDiagnostics02

open SvelteCore SvelteStatic.A11y SvelteStatic.Pkg92AnnexCDiagnostics01

/-! ## Elements that differ only in the value of `role` -/

/-- Two start tags with the same items, except that the values of the attributes named `role` may
    differ (a11y.role.effective). -/
inductive ItemsButRole : List AttrItem → List AttrItem → Prop where
  | nil : ItemsButRole [] []
  | same (i : AttrItem) {l l' : List AttrItem} : ItemsButRole l l' → ItemsButRole (i :: l) (i :: l')
  | role {a a' : Attribute} {l l' : List AttrItem} : a.name = "role" → a'.name = "role" →
      ItemsButRole l l' → ItemsButRole (.attribute a :: l) (.attribute a' :: l')

/-- Two checked elements that differ at most in the values of the attributes named `role` (and in
    their spans): the same form, name, content and ancestors (a11y.role.effective). -/
structure SameButRole (E E' : Elem) : Prop where
  form : E.e.form = E'.e.form
  name : E.e.name = E'.e.name
  children : E.e.children = E'.e.children
  anc : E.anc = E'.anc
  items : ItemsButRole E.e.attributes E'.e.attributes

/-- An attribute named `role` is a plain attribute whatever its value: its name does not start with
    `on` (sec-iseventattribute). -/
theorem role_plain (a : Attribute) (h : a.name = "role") : Ctx.isEventAttribute a = false :=
  isEvent_of_name a (by rw [h]; decide +kernel)

/-- The plain attributes of such elements correspond, in order. -/
theorem plain_corr {l l' : List AttrItem} (h : ItemsButRole l l') :
    ∀ (E E' : Elem), E.e.attributes = l → E'.e.attributes = l' →
      E.plain.length = E'.plain.length ∧ ∀ i : Nat, E.plain[i]? = E'.plain[i]? ∨
        ∃ a a', E.plain[i]? = some a ∧ E'.plain[i]? = some a' ∧ a.name = "role" ∧ a'.name = "role" := by
  have key : ∀ f : AttrItem → Option Attribute,
      (∀ a, f (.attribute a) = if Ctx.isEventAttribute a then none else some a) →
      (l.filterMap f).length = (l'.filterMap f).length ∧ ∀ i : Nat,
        (l.filterMap f)[i]? = (l'.filterMap f)[i]? ∨
        ∃ a a', (l.filterMap f)[i]? = some a ∧ (l'.filterMap f)[i]? = some a' ∧
          a.name = "role" ∧ a'.name = "role" := by
    intro f hf
    induction h with
    | nil => simp
    | same i _ ih =>
      rw [List.filterMap_cons, List.filterMap_cons]
      cases f i with
      | none => exact ih
      | some a =>
        refine ⟨by simp [ih.1], fun k => ?_⟩
        cases k with
        | zero => simp
        | succ k => simpa using ih.2 k
    | @role a a' _ _ h1 h2 _ ih =>
      rw [List.filterMap_cons, List.filterMap_cons, hf, hf, role_plain a h1, role_plain a' h2]
      refine ⟨by simp [ih.1], fun k => ?_⟩
      cases k with
      | zero => exact .inr ⟨a, a', by simp, by simp, h1, h2⟩
      | succ k => simpa using ih.2 k
  rintro E E' rfl rfl
  exact key _ (fun _ => rfl)

theorem has_same {l l' : List AttrItem} (h : ItemsButRole l l') (E E' : Elem)
    (e : E.e.attributes = l) (e' : E'.e.attributes = l') (n : String) : E.has n = E'.has n := by
  apply has_congr
  obtain ⟨_, h2⟩ := plain_corr h E E' e e'
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_map]
  rcases h2 i with h | ⟨a, a', h, h', e1, e2⟩
  · rw [h]
  · rw [h, h']; simp [e1, e2]

theorem find?_corr {α : Type} (p : α → Bool) (l l' : List α) (hl : l.length = l'.length)
    (h : ∀ i : Nat, l[i]? = l'[i]? ∨
      ∃ a a', l[i]? = some a ∧ l'[i]? = some a' ∧ p a = false ∧ p a' = false) :
    l.find? p = l'.find? p := by
  induction l generalizing l' with
  | nil => cases l' with
    | nil => rfl
    | cons _ _ => simp at hl
  | cons x l ih =>
    cases l' with
    | nil => simp at hl
    | cons y l' =>
      have ih := ih l' (by simpa using hl) (fun i => by simpa using h (i + 1))
      rw [List.find?_cons, List.find?_cons, ih]
      rcases h 0 with h0 | ⟨a, a', h0, h0', e, e'⟩
      · simp at h0; rw [h0]
      · simp at h0 h0'; subst h0; subst h0'; rw [e, e']

theorem attr_same {l l' : List AttrItem} (h : ItemsButRole l l') (E E' : Elem)
    (e : E.e.attributes = l) (e' : E'.e.attributes = l') (n : String) (hn : n ≠ "role") :
    E.attr n = E'.attr n := by
  obtain ⟨h1, h2⟩ := plain_corr h E E' e e'
  refine find?_corr _ _ _ h1 fun i => ?_
  rcases h2 i with h | ⟨a, a', h, h', e1, e2⟩
  · exact .inl h
  · exact .inr ⟨a, a', h, h', by simpa [e1] using Ne.symm hn, by simpa [e2] using Ne.symm hn⟩

/-- What the model reads of a start tag besides the plain attributes is the same. -/
theorem items_same {l l' : List AttrItem} (h : ItemsButRole l l') :
    (∀ p : AttrItem → Bool, (∀ a, p (.attribute a) = false) → l.any p = l'.any p) ∧
    (∀ (β : Type) (f : AttrItem → Option β), (∀ a a', a.name = "role" → a'.name = "role" →
      f (.attribute a) = f (.attribute a')) → l.filterMap f = l'.filterMap f) := by
  induction h with
  | nil => simp
  | same i _ ih =>
    refine ⟨fun p hp => ?_, fun β f hf => ?_⟩
    · rw [List.any_cons, List.any_cons, ih.1 p hp]
    · rw [List.filterMap_cons, List.filterMap_cons, ih.2 β f hf]
  | role h1 h2 _ ih =>
    refine ⟨fun p hp => ?_, fun β f hf => ?_⟩
    · rw [List.any_cons, List.any_cons, ih.1 p hp, hp, hp]
    · rw [List.filterMap_cons, List.filterMap_cons, ih.2 β f hf, hf _ _ h1 h2]

theorem attrNames_same {l l' : List AttrItem} (h : ItemsButRole l l') : attrNames l = attrNames l' := by
  have h2 := items_same h
  unfold attrNames
  congr 1
  · exact h2.2 _ _ (fun a a' h h' => by simp [h, h'])
  · exact h2.2 _ _ (fun a a' h h' => by simp [h, h'])

theorem effectiveRole_same (E E' : Elem)
    (h : ∀ role, EffectiveRoleIs E role ↔ EffectiveRoleIs E' role) :
    effectiveRole E = effectiveRole E' := by
  apply Option.ext
  intro role
  rw [effectiveRole_iff, effectiveRole_iff]
  exact h role

/-- `EffectiveRoleIs` with RoleTokens as the relation of the clause (sec-a11y-effectiverole): with
    `v` the static text of the attribute named `role` and `ts` its tokens, the effective role is the
    first token that is an ARIA role and not abstract, or `v` when no token is. -/
theorem effectiveRole_tokens (E : Elem) (role : String) : EffectiveRoleIs E role ↔
    ∃ a v ts, E.attr "role" = some a ∧ StaticText a v ∧ RoleTokensAre v ts ∧
      ((∃ pre post, ts = pre ++ role :: post ∧ (role ∈ ariaRoles ∧ role ∉ abstractRoles) ∧
          ∀ u ∈ pre, ¬(u ∈ ariaRoles ∧ u ∉ abstractRoles)) ∨
       (role = v ∧ ∀ u ∈ ts, ¬(u ∈ ariaRoles ∧ u ∉ abstractRoles))) := by
  unfold EffectiveRoleIs
  constructor
  · rintro ⟨a, v, h1, h2, h⟩
    exact ⟨a, v, _, h1, h2, (roleTokens_iff v _).mp rfl, h⟩
  · rintro ⟨a, v, ts, h1, h2, h3, h⟩
    rw [← (roleTokens_iff v ts).mpr h3] at h
    exact ⟨a, v, h1, h2, h⟩

/-- **a11y.role.effective**: the element checks use the effective role, and nothing else of the
    value of `role`. For two elements that differ only in the values of `role` and have the same
    effective role (or both none), the checks made once per element (sec-a11y-element-checks,
    every rule of `elementRules`) are reported for both or for neither, and so are the role and
    property rules (sec-a11y-role-property-checks) at each attribute. -/
theorem element_checks_effective (orc : JsText) (E E' : Elem) (h : SameButRole E E')
    (hr : ∀ role, EffectiveRoleIs E role ↔ EffectiveRoleIs E' role) :
    (∀ r, (r, Site.element) ∈ elementWarnings orc E ↔ (r, Site.element) ∈ elementWarnings orc E') ∧
    (∀ r ∈ [Rule.supportsPropsExplicit, Rule.supportsPropsImplicit], ∀ i,
      (r, Site.attr i) ∈ elementWarnings orc E ↔ (r, Site.attr i) ∈ elementWarnings orc E') := by
  have heff := effectiveRole_same E E' hr
  have hhas : ∀ n, E.has n = E'.has n := has_same h.items E E' rfl rfl
  have hattr : ∀ n, n ≠ "role" → E.attr n = E'.attr n := attr_same h.items E E' rfl rfl
  have hsv : ∀ n, n ≠ "role" → E.sv n = E'.sv n := fun n hn => by unfold Elem.sv; rw [hattr n hn]
  have hstv : ∀ n, n ≠ "role" → E.stv n = E'.stv n := fun n hn => by unfold Elem.stv; rw [hattr n hn]
  have hdyn : E.dynamic = E'.dynamic := by unfold Elem.dynamic; rw [h.form]
  have htag : E.tag = E'.tag := by unfold Elem.tag; rw [hdyn, h.name]
  have hspread : E.hasSpread = E'.hasSpread := (items_same h.items).1 _ (fun _ => rfl)
  have hbind : E.contentEditableBinding = E'.contentEditableBinding :=
    (items_same h.items).1 _ (fun _ => rfl)
  have hhand : E.handlers = E'.handlers := by
    refine (items_same h.items).2 _ _ ?_
    intro a a' h h'
    show (if Ctx.isEventAttribute a then _ else _) = (if Ctx.isEventAttribute a' then _ else _)
    rw [role_plain a h, role_plain a' h']
    rfl
  have hhs : ∀ hs, E.handles hs = E'.handles hs := fun hs => by unfold Elem.handles; rw [hhand]
  have hint : interactivity E = interactivity E' := by
    unfold interactivity; simp only [htag, hhas]
  have hhid : isHidden E = isHidden E' := by
    unfold isHidden; rw [hhas, hsv _ (by decide)]
  have hlab : labelled E = labelled E' := by unfold labelled; simp only [hhas]
  have hanc : childAnc E.e E.anc = childAnc E'.e E'.anc := by
    unfold childAnc; rw [h.form, h.name, h.anc, attrNames_same h.items]
  have hcont : hasContent orc E = hasContent orc E' := by
    unfold hasContent; rw [hanc, h.children]
  have hdesc : hasLabelableDescendant E = hasLabelableDescendant E' := by
    unfold hasLabelableDescendant; rw [h.children]
  have htrack : firstTrack E.e = firstTrack E'.e := by unfold firstTrack; rw [h.children]
  have hfig : figureChildren E.e = figureChildren E'.e := by unfold figureChildren; rw [h.children]
  have hclose : ∀ ns, closestAncestorIn E ns = closestAncestorIn E' ns := fun ns => by
    unfold closestAncestorIn; rw [h.anc]
  have hel : ∀ r, elementHolds orc E r = elementHolds orc E' r := by
    intro r
    have ne : ∀ n, n ∈ ["tabindex", "aria-hidden", "inert", "id", "name", "aria-disabled", "type",
      "autocomplete", "alt", "kind", "href", "xlink:href"] → n ≠ "role" := by decide +kernel
    cases r <;> simp only [elementHolds, heff, hhas, hdyn, htag, hspread, hbind, hhand, hhs, hint,
      hhid, hlab, hanc, hcont, hdesc, htrack, hfig, hclose, 
      hstv "tabindex" (ne _ (by simp)), hsv "aria-hidden" (ne _ (by simp)),
      hsv "inert" (ne _ (by simp)), hsv "id" (ne _ (by simp)), hsv "name" (ne _ (by simp)),
      hsv "aria-disabled" (ne _ (by simp)), hstv "type" (ne _ (by simp)),
      hsv "autocomplete" (ne _ (by simp)), hstv "alt" (ne _ (by simp)),
      hattr "href" (ne _ (by simp)), hattr "xlink:href" (ne _ (by simp))]
  constructor
  · intro r
    rw [mem_elementWarnings, mem_elementWarnings]
    constructor <;> intro hh
    · cases hh with | element h1 h2 => exact .element h1 (hel r ▸ h2)
    · cases hh with | element h1 h2 => exact .element h1 (hel r ▸ h2)
  · have himp : implicitRole E = implicitRole E' := by
      unfold implicitRole; simp only [htag, hhas, hstv "type" (by decide)]
    have hname : roleName E = roleName E' := by unfold roleName; rw [heff, hhas, himp]
    have hrole : ∀ r ∈ [Rule.supportsPropsExplicit, Rule.supportsPropsImplicit], ∀ F : Elem,
        ∀ a : Attribute, a.name = "role" → attrHolds orc F r a = false := by
      intro r hr F a ha
      have : isAriaAttribute "role" = false := by decide +kernel
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> simp only [attrHolds, ha, this] <;> cases roleName F <;> simp
    have hsame : ∀ r ∈ [Rule.supportsPropsExplicit, Rule.supportsPropsImplicit], ∀ a,
        attrHolds orc E r a = attrHolds orc E' r a := by
      intro r hr a
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> simp only [attrHolds, hname, hhas]
    intro r hr i
    rw [mem_elementWarnings, mem_elementWarnings]
    have hc := (plain_corr h.items E E' rfl rfl).2 i
    constructor <;> intro hh
    · cases hh with
      | attr h1 h2 h3 =>
        rcases hc with hc | ⟨a, a', h4, _, h5, _⟩
        · exact .attr h1 (hc ▸ h2) (hsame r hr _ ▸ h3)
        · rw [h4] at h2; cases h2; rw [hrole r hr E _ h5] at h3; cases h3
    · cases hh with
      | attr h1 h2 h3 =>
        rcases hc with hc | ⟨a, a', _, h4, _, h5⟩
        · exact .attr h1 (hc.symm ▸ h2) ((hsame r hr _).symm ▸ h3)
        · rw [h4] at h2; cases h2; rw [hrole r hr E' _ h5] at h3; cases h3

/-! ## The element checks that read the effective role (sec-a11y-interaction-checks) -/

/-- The Boolean test of the effective role by the model, as a proposition. -/
theorem effective_any (E : Elem) (p : String → Bool) :
    (effectiveRole E).any p = true ↔ ∃ role, EffectiveRoleIs E role ∧ p role = true := by
  simp only [← effectiveRole_iff]
  cases effectiveRole E <;> simp

theorem effective_any_false (E : Elem) (p : String → Bool) :
    (effectiveRole E).any p = false ↔ ¬∃ role, EffectiveRoleIs E role ∧ p role = true := by
  rw [← effective_any]; simp

/-- a11y.role.effective, in a11y.click-events: the check uses the effective role, which must be a
    role other than `presentation` and `none` when the element has an attribute named `role`. -/
theorem click_events : OncePerElement .a11y_click_events_have_key_events fun _ E =>
    HandlerName E "click" ∧ (¬∃ h ∈ ["keydown", "keyup", "keypress"], HandlerName E h) ∧
    ¬IsDynamicElement E ∧ ¬Hidden E ∧
    (¬HasAttr E "role" ∨ ∃ role, EffectiveRoleIs E role ∧ role ∉ ["presentation", "none"]) ∧
    ¬Interactive E ∧ ¬HasSpread E := by
  refine oncePerElement_rule .clickEvents _ (by decide) (by intro r; cases r <;> simp [Rule.code]) ?_
  intro orc E
  simp only [elementHolds, Bool.and_eq_true, Bool.or_eq_true, effective_any, isPresentationRole,
    presentationRoles, Bool.not_eq_eq_eq_not, Bool.not_true, ← has_iff_hasAttr, ← hasSpread_false_iff,
    ← dynamic_false_iff, ← hidden_iff, ← interactive_iff, bne_iff_ne, ne_eq, List.contains_iff_mem,
    mem_handlers, ← handles_iff, ← Bool.not_eq_true, and_assoc, keyHandlers]

/-- a11y.role.effective, in a11y.noninteractive-tabindex: the effective role must not be an
    interactive role. -/
theorem noninteractive_tabindex : OncePerElement .a11y_no_noninteractive_tabindex fun orc E =>
    ¬IsDynamicElement E ∧ ¬Interactive E ∧
    (¬∃ role, EffectiveRoleIs E role ∧ role ∈ interactiveRoles) ∧
    ∃ a, E.attr "tabindex" = some a ∧
      ∀ s, StaticText a s → ∃ integral sign, orc.toNumber s = .number integral sign ∧ sign ≠ .neg := by
  refine oncePerElement_rule .noninteractiveTabindex _ (by decide)
    (by intro r; cases r <;> simp [Rule.code]) ?_
  intro orc E
  simp only [elementHolds, Bool.and_eq_true, effective_any_false, isInteractiveRole,
    List.contains_iff_mem, Bool.not_eq_eq_eq_not, Bool.not_true, dynamic_false_iff,
    ← interactive_iff, bne_iff_ne, ne_eq, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  unfold Elem.stv staticTextValue
  have h := has_iff_attr E "tabindex"
  cases ha : E.attr "tabindex" with
  | none => rw [ha] at h; simp at h; simp [h]
  | some a =>
    rw [ha] at h; simp at h
    simp only [h, true_and, Option.some.injEq, exists_eq_left', ← staticValue_str]
    cases staticValue (some a) with
    | str s =>
      simp only [SValue.str.injEq, forall_eq']
      cases orc.toNumber s with
      | nan => simp
      | number i sg =>
        simp only [NumClass.number.injEq]
        cases sg
        · refine iff_of_false (by simp) ?_
          rintro ⟨_, _, ⟨_, h⟩, h'⟩; exact h' h.symm
        · exact iff_of_true (by simp) ⟨i, _, ⟨rfl, rfl⟩, by simp⟩
        · exact iff_of_true (by simp) ⟨i, _, ⟨rfl, rfl⟩, by simp⟩
    | _ => simp

/-- a11y.role.effective, in a11y.noninteractive-interactions: the effective role decides whether
    the element counts as non-interactive. -/
theorem noninteractive_interactions :
    OncePerElement .a11y_no_noninteractive_element_interactions fun _ E =>
      ¬HasSpread E ∧ ¬HasAttr E "contenteditable" ∧ ¬Hidden E ∧
      (¬∃ role, EffectiveRoleIs E role ∧ role ∈ ["presentation", "none"]) ∧
      ((¬Interactive E ∧ ∃ role, EffectiveRoleIs E role ∧ role ∈ nonInteractiveRoles) ∨
       (NonInteractive E ∧ ¬HasAttr E "role")) ∧
      ∃ h ∈ ["click", "mousedown", "mouseup", "keypress", "keydown", "keyup"], HandlerName E h := by
  refine oncePerElement_rule .noninteractiveInteractions _ (by decide)
    (by intro r; cases r <;> simp [Rule.code]) ?_
  intro orc E
  simp only [elementHolds, Bool.and_eq_true, Bool.or_eq_true, effective_any, effective_any_false,
    isPresentationRole, isNonInteractiveRole, presentationRoles, Bool.not_eq_eq_eq_not,
    Bool.not_true, has_false_iff, hasSpread_false_iff, ← hidden_iff, ← interactive_iff,
    ← nonInteractive_iff, bne_iff_ne, ne_eq, beq_iff_eq, List.contains_iff_mem, ← handles_iff,
    Bool.not_eq_true, and_assoc, recommendedHandlers]

/-- a11y.role.effective, in a11y.static-interactions: the effective role must exist when the element
    has an attribute named `role`, and be in none of the three classes of roles. -/
theorem static_interactions : OncePerElement .a11y_no_static_element_interactions fun _ E =>
    ¬HasSpread E ∧ (¬HasAttr E "role" ∨ ∃ role, EffectiveRoleIs E role) ∧ ¬Hidden E ∧ Static E ∧
    (¬∃ role, EffectiveRoleIs E role ∧
      (role ∈ interactiveRoles ∨ role ∈ nonInteractiveRoles ∨ role ∈ abstractRoles)) ∧
    ∃ h ∈ interactiveHandlers, HandlerName E h := by
  refine oncePerElement_rule .staticInteractions _ (by decide)
    (by intro r; cases r <;> simp [Rule.code]) ?_
  intro orc E
  have : (effectiveRole E).isSome = true ↔ ∃ role, EffectiveRoleIs E role := by
    simp only [← effectiveRole_iff, Option.isSome_iff_exists]
  simp only [elementHolds, Bool.and_eq_true, Bool.or_eq_true, effective_any_false, this,
    isInteractiveRole, isNonInteractiveRole, isAbstractRole, Bool.not_eq_eq_eq_not, Bool.not_true,
    has_false_iff, hasSpread_false_iff, ← hidden_iff, ← static_iff, beq_iff_eq,
    List.contains_iff_mem, ← handles_iff, Bool.not_eq_true, and_assoc, or_assoc]

/-! ## The ancestors are those of the template (sec-a11y-closestancestor) -/

/-- `ElemIn` for a longer list of nodes. -/
theorem elemIn_mono {anc : List Anc} {ns ns' : List Node} {e : Element} {ancE : List Anc}
    (h : ElemIn anc ns e ancE) (hs : ∀ n ∈ ns, n ∈ ns') : ElemIn anc ns' e ancE := by
  cases h with
  | here h => exact .here (hs _ h)
  | inElement h h' => exact .inElement (hs _ h) h'
  | inIf h h1 h' => exact .inIf (hs _ h) h1 h'
  | inElse h h1 h' => exact .inElse (hs _ h) h1 h'
  | inEach h h' => exact .inEach (hs _ h) h'
  | inEachElse h h1 h' => exact .inEachElse (hs _ h) h1 h'
  | inPending h h1 h' => exact .inPending (hs _ h) h1 h'
  | inThen h h1 h' => exact .inThen (hs _ h) h1 h'
  | inCatch h h1 h' => exact .inCatch (hs _ h) h1 h'
  | inKey h h' => exact .inKey (hs _ h) h'
  | inSnippet h h' => exact .inSnippet (hs _ h) h'

/-- Every element that the traversal of a list of nodes lists occurs in the list, with the
    ancestors that the traversal gives it. -/
theorem occNodes_sound (anc : List Anc) (ign pend : List String) (ns : List Node) :
    ∀ o ∈ occNodes anc ign pend ns, ElemIn anc ns o.elem.e o.elem.anc := by
  revert anc ign pend ns
  apply occNodes.induct
    (motive_1 := fun anc ign pend ns => ∀ o ∈ occNodes anc ign pend ns,
      ElemIn anc ns o.elem.e o.elem.anc)
    (motive_2 := fun anc ign n => ∀ o ∈ occNode anc ign n, ElemIn anc [n] o.elem.e o.elem.anc)
    (motive_3 := fun anc ign b => ∀ o ∈ occSnippet anc ign b,
      ElemIn anc b.body o.elem.e o.elem.anc)
    (motive_4 := fun anc ign b => ∀ o ∈ occKey anc ign b, ElemIn anc b.body o.elem.e o.elem.anc)
    (motive_5 := fun anc ign b => ∀ o ∈ occAwait anc ign b,
      (∃ p, b.pending = some p ∧ ElemIn anc p o.elem.e o.elem.anc) ∨
      (∃ cl, b.thenClause = some cl ∧ ElemIn anc cl.body o.elem.e o.elem.anc) ∨
      (∃ cl, b.catchClause = some cl ∧ ElemIn anc cl.body o.elem.e o.elem.anc))
    (motive_6 := fun anc ign b => ∀ o ∈ occClause anc ign b,
      ∃ cl, b = some cl ∧ ElemIn anc cl.body o.elem.e o.elem.anc)
    (motive_7 := fun anc ign b => ∀ o ∈ occOpt anc ign b,
      ∃ ns, b = some ns ∧ ElemIn anc ns o.elem.e o.elem.anc)
    (motive_8 := fun anc ign b => ∀ o ∈ occEach anc ign b,
      ElemIn anc b.body o.elem.e o.elem.anc ∨
      ∃ fb, b.fallback = some fb ∧ ElemIn anc fb o.elem.e o.elem.anc)
    (motive_9 := fun anc ign b => ∀ o ∈ occIf anc ign b,
      (∃ br ∈ b.branches, ElemIn anc br.body o.elem.e o.elem.anc) ∨
      ∃ alt, b.alternate = some alt ∧ ElemIn anc alt o.elem.e o.elem.anc)
    (motive_10 := fun anc ign b => ∀ o ∈ occBranches anc ign b,
      ∃ br ∈ b, ElemIn anc br.body o.elem.e o.elem.anc)
    (motive_11 := fun anc ign b => ∀ o ∈ occBranch anc ign b,
      ElemIn anc b.body o.elem.e o.elem.anc)
    (motive_12 := fun anc ign e => ∀ o ∈ occElement anc ign e,
      o.elem = ⟨e, anc⟩ ∨
      ElemIn (Anc.element e.form e.name (attrNames e.attributes) :: anc) e.children
        o.elem.e o.elem.anc)
  all_goals intros
  case case1 ih o ho =>
    rcases ih o ho with h | h
    · rw [h]; exact .here (by simp)
    · exact .inElement (List.mem_singleton.mpr rfl) h
  case case2 ih o ho =>
    rcases ih o ho with ⟨br, h1, h2⟩ | ⟨alt, h1, h2⟩
    · exact .inIf (List.mem_singleton.mpr rfl) h1 h2
    · exact .inElse (List.mem_singleton.mpr rfl) h1 h2
  case case3 ih o ho =>
    rcases ih o ho with h | ⟨fb, h1, h2⟩
    · exact .inEach (List.mem_singleton.mpr rfl) h
    · exact .inEachElse (List.mem_singleton.mpr rfl) h1 h2
  case case4 ih o ho =>
    rcases ih o ho with ⟨p, h1, h2⟩ | ⟨cl, h1, h2⟩ | ⟨cl, h1, h2⟩
    · exact .inPending (List.mem_singleton.mpr rfl) h1 h2
    · exact .inThen (List.mem_singleton.mpr rfl) h1 h2
    · exact .inCatch (List.mem_singleton.mpr rfl) h1 h2
  case case5 ih o ho => exact .inKey (List.mem_singleton.mpr rfl) (ih o ho)
  case case6 ih o ho => exact .inSnippet (List.mem_singleton.mpr rfl) (ih o ho)
  case case7 t _ _ h1 h2 h3 h4 h5 h6 o ho =>
    cases t with
    | element e => exact (h1 e rfl).elim
    | ifBlock b => exact (h2 b rfl).elim
    | eachBlock b => exact (h3 b rfl).elim
    | awaitBlock b => exact (h4 b rfl).elim
    | keyBlock b => exact (h5 b rfl).elim
    | snippetBlock b => exact (h6 b rfl).elim
    | _ => simp [occNode] at ho
  case case8 ih o ho =>
    simp only [occElement, List.mem_append] at ho
    rcases ho with ho | ho
    · split at ho
      · exact .inl (by rw [List.mem_singleton.mp ho])
      · cases ho
    · exact .inr (ih o ho)
  case case9 ih o ho => exact ih o ho
  case case10 ih2 ih1 o ho =>
    simp only [occIf, List.mem_append] at ho
    rcases ho with ho | ho
    · exact .inl (ih2 o ho)
    · exact .inr (ih1 o ho)
  case case11 ih2 ih1 o ho =>
    simp only [occEach, List.mem_append] at ho
    rcases ho with ho | ho
    · exact .inl (ih2 o ho)
    · exact .inr (ih1 o ho)
  case case12 ih3 ih2 ih1 o ho =>
    simp only [occAwait, List.mem_append] at ho
    rcases ho with (ho | ho) | ho
    · exact .inl (ih3 o ho)
    · exact .inr (.inl (ih2 o ho))
    · exact .inr (.inr (ih1 o ho))
  case case13 ih o ho => exact ih o ho
  case case14 ih o ho => exact ih o ho
  case case15 o ho => simp [occNodes] at ho
  case case16 ih o ho => exact elemIn_mono (ih o ho) (fun _ h => List.mem_cons_of_mem _ h)
  case case17 ih o ho => exact elemIn_mono (ih o ho) (fun _ h => List.mem_cons_of_mem _ h)
  case case18 anc ign pend n ns h1 h2 ih2 ih1 o ho =>
    have ho : o ∈ occNode anc (ign ++ pend) n ++ occNodes anc ign [] ns := by
      cases n with
      | comment c => exact (h1 c rfl).elim
      | text t => exact (h2 t rfl).elim
      | _ => exact ho
    rcases List.mem_append.mp ho with ho | ho
    · exact elemIn_mono (ih2 o ho) (fun _ h => by rw [List.mem_singleton.mp h]; simp)
    · exact elemIn_mono (ih1 o ho) (fun _ h => List.mem_cons_of_mem _ h)
  case case19 o ho => simp [occBranches] at ho
  case case20 ih2 ih1 o ho =>
    simp only [occBranches, List.mem_append] at ho
    rcases ho with ho | ho
    · exact ⟨_, by simp, ih2 o ho⟩
    · obtain ⟨br, h1, h2⟩ := ih1 o ho
      exact ⟨br, List.mem_cons_of_mem _ h1, h2⟩
  case case21 o ho => simp [occOpt] at ho
  case case22 ih o ho => exact ⟨_, rfl, ih o ho⟩
  case case23 o ho => simp [occClause] at ho
  case case24 ih o ho => exact ⟨_, rfl, ih o ho⟩

/-- sec-a11y-closestancestor: the converse of `checkedElements_complete`. Every checked element that
    the model lists occurs in the template with exactly the ancestors that the rules read
    (`ElemIn`), so `AncestorIn` is about the elements and blocks that enclose it in the source. -/
theorem checkedElements_sound (c : Component) :
    ∀ o ∈ checkedElements c, ElemIn [] c.fragment o.elem.e o.elem.anc :=
  occNodes_sound [] [] [] c.fragment

end SvelteStatic.Pkg92AnnexCDiagnostics02
