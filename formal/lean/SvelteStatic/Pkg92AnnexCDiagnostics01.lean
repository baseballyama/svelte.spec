/-
  Annex D.3 (SvelteStatic): the per-attribute rules of the accessibility diagnostics
  (sec-a11y-per-attribute, sec-a11y-role-property-checks; package 92-annex-c-diagnostics-01).

  Each requirement is one theorem `OncePerAttribute code P`: `P` is the condition of the clause on
  a checked element and one of its plain attributes, written as a proposition about the names and
  values of the source (no Boolean function of the model), and `OncePerAttribute` says that the
  warnings which `elementWarnings` and `a11yCheck` (the function of the subcommand `a11y`) list
  with that code are exactly one for each plain attribute for which `P` holds.
  The theorems on dynamic values (a11y.attr.dynamic) are in
  SvelteStatic/Pkg92AnnexCDiagnostics01Dynamic.lean.
-/
import SvelteStatic.A11yTheorems

namespace SvelteStatic.Pkg92AnnexCDiagnostics01

open SvelteCore SvelteStatic.A11y

/-! ## The attribute model as propositions (sec-a11y-attribute-model) -/

/-- The attribute has no value, as in `disabled` (sec-a11y-staticvalue step 2). -/
def NoValue (a : Attribute) : Prop := a.value = .boolean

/-- The value of the attribute is exactly one text chunk, whose decoded text is `s`
    (sec-a11y-staticvalue step 3). -/
def StaticText (a : Attribute) (s : String) : Prop :=
  ∃ q raw sp, a.value = .chunks q [.text raw s sp]

/-- The value of the attribute contains an expression: it is **dynamic** (sec-a11y-staticvalue,
    a11y.attr.dynamic), as in `{x}`, `"{x}"` and `"a{x}"`. -/
def Dynamic (a : Attribute) : Prop := ∃ e sp, Chunk.expression e sp ∈ a.value.chunkList

/-- *v* of sec-a11y-aria-value: the static text, or the empty String for an attribute without
    value. A dynamic value has none. -/
def AriaValueIs (a : Attribute) (v : String) : Prop := (NoValue a ∧ v = "") ∨ StaticText a v

/-- `a` is a plain attribute of the element: one of its attributes for which IsEventAttribute is
    false (sec-a11y-attribute-model). -/
def IsPlain (E : Elem) (a : Attribute) : Prop :=
  AttrItem.attribute a ∈ E.e.attributes ∧ Ctx.isEventAttribute a = false

/-- The element has an attribute named `n`, exactly (sec-a11y-attribute-model,
    a11y.attr.exact-name). -/
def HasAttr (E : Elem) (n : String) : Prop := ∃ a, IsPlain E a ∧ a.name = n

/-- The element has a spread (sec-a11y-attribute-model). -/
def HasSpread (E : Elem) : Prop := ∃ i ∈ E.e.attributes, ∃ e sp, i = AttrItem.spread e sp

/-- The element is a `svelte:element` (a11y.scope.svelte-element). -/
def IsDynamicElement (E : Elem) : Prop := E.e.form = .special .element

/-- ElementInteractivity(E) is *interactive* (sec-a11y-interactivity step 1). -/
def Interactive (E : Elem) : Prop :=
  ((E.tag = "a" ∨ E.tag = "area") ∧ HasAttr E "href") ∨
  E.tag ∈ ["audio", "button", "canvas", "datalist", "dialog", "embed", "input", "menuitem",
    "option", "select", "summary", "td", "textarea", "th", "tr", "video"]

/-- `n` starts with `aria-` (sec-a11y-aria-checks). -/
def AriaPrefixed (n : String) : Prop := ∃ rest, n = "aria-" ++ rest

/-- `n` is an ARIA attribute: a name of the table of sec-a11y-aria-attributes. -/
def IsAria (n : String) : Prop := ∃ ty toks, (n, ty, toks) ∈ ariaAttributes

/-- `p` is a supported property of the ARIA role `role` (sec-a11y-supported-properties): never for
    `none` and `doc-pullquote`, and otherwise a global ARIA property or a property of the row of
    the table that lists the role. -/
def Supports (role p : String) : Prop :=
  role ≠ "none" ∧ role ≠ "doc-pullquote" ∧
    (p ∈ globalAriaProperties ∨ ∃ row ∈ supportedRows, role ∈ row.1 ∧ p ∈ row.2)

/-- `role` is EffectiveRole(E) (sec-a11y-effectiverole): with `v` the static text of the attribute
    named `role`, the first token of RoleTokens(v) that is an ARIA role and not abstract, or `v`
    itself when no token is. -/
def EffectiveRoleIs (E : Elem) (role : String) : Prop :=
  ∃ a v, E.attr "role" = some a ∧ StaticText a v ∧
    ((∃ pre post, roleTokens v = pre ++ role :: post ∧
        (role ∈ ariaRoles ∧ role ∉ abstractRoles) ∧
        ∀ u ∈ pre, ¬(u ∈ ariaRoles ∧ u ∉ abstractRoles)) ∨
     (role = v ∧ ∀ u ∈ roleTokens v, ¬(u ∈ ariaRoles ∧ u ∉ abstractRoles)))

/-- The static text of the attribute named `type` of the element (StaticTextValue,
    sec-a11y-staticvalue). -/
def TypeIs (E : Elem) (t : String) : Prop := ∃ a, E.attr "type" = some a ∧ StaticText a t

/-- `role` is ImplicitRole(E) (sec-a11y-implicit-roles): the three cases of the clause, with its
    tables `inputTypeRoles` and `elementRoles`. -/
def ImplicitRoleIs (E : Elem) (role : String) : Prop :=
  (E.tag = "input" ∧ ∃ t, TypeIs E t ∧ t ≠ "" ∧
    ((HasAttr E "list" ∧ t ∈ ["email", "search", "tel", "text", "url"] ∧ role = "combobox") ∨
     (¬(HasAttr E "list" ∧ t ∈ ["email", "search", "tel", "text", "url"]) ∧
       (t, role) ∈ inputTypeRoles))) ∨
  (E.tag = "menuitem" ∧ ∃ t, TypeIs E t ∧
    (t, role) ∈ [("command", "menuitem"), ("checkbox", "menuitemcheckbox"),
      ("radio", "menuitemradio")]) ∨
  (E.tag ≠ "input" ∧ E.tag ≠ "menuitem" ∧ (E.tag, role) ∈ elementRoles)

/-! ## The Boolean functions of the model decide these propositions -/

/-- The plain attributes of the model are those of the clause (sec-a11y-attribute-model). -/
theorem mem_plain (E : Elem) (a : Attribute) : a ∈ E.plain ↔ IsPlain E a := by
  simp only [Elem.plain, List.mem_filterMap, IsPlain]
  constructor
  · rintro ⟨i, hi, h⟩
    cases i with
    | «attribute» b =>
      simp only [Option.ite_none_left_eq_some, Option.some.injEq] at h
      obtain ⟨h, rfl⟩ := h
      exact ⟨hi, by simpa using h⟩
    | _ => simp at h
  · rintro ⟨hi, h⟩
    exact ⟨_, hi, by simp [h]⟩

theorem has_iff_hasAttr (E : Elem) (n : String) : E.has n = true ↔ HasAttr E n := by
  rw [has_iff]; simp only [mem_plain, HasAttr]

theorem has_false_iff (E : Elem) (n : String) : E.has n = false ↔ ¬HasAttr E n := by
  rw [← has_iff_hasAttr]; simp

theorem hasSpread_false_iff (E : Elem) : E.hasSpread = false ↔ ¬HasSpread E := by
  rw [← Bool.not_eq_true, not_congr]
  simp only [Elem.hasSpread, List.any_eq_true, HasSpread]
  constructor
  · rintro ⟨i, hi, h⟩
    cases i with
    | spread e sp => exact ⟨_, hi, e, sp, rfl⟩
    | _ => cases h
  · rintro ⟨i, hi, e, sp, rfl⟩
    exact ⟨_, hi, rfl⟩

theorem dynamic_iff (E : Elem) : E.dynamic = true ↔ IsDynamicElement E := by
  unfold Elem.dynamic IsDynamicElement
  cases E.e.form with
  | special k => cases k <;> simp <;> rfl
  | _ => simp <;> rfl

theorem dynamic_false_iff (E : Elem) : E.dynamic = false ↔ ¬IsDynamicElement E := by
  rw [← dynamic_iff]; simp

/-- The tag name (sec-a11y-attribute-model, a11y.scope.svelte-element): `svelte:element` for a
    `svelte:element`, and the name as written for any other element. -/
theorem tag_spec (E : Elem) : (IsDynamicElement E → E.tag = "svelte:element") ∧
    (¬IsDynamicElement E → E.tag = E.e.name) := by
  constructor <;> intro h
  · simp [Elem.tag, (dynamic_iff E).mpr h]
  · simp [Elem.tag, (dynamic_false_iff E).mpr h]

/-- sec-a11y-interactivity step 1. -/
theorem interactive_iff (E : Elem) : interactivity E = .interactive ↔ Interactive E := by
  unfold interactivity Interactive
  rw [← has_iff_hasAttr]
  split
  · rename_i h
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
    simpa [interactiveElements] using h
  · rename_i h
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
    constructor
    · split <;> simp
    · intro h'; exact absurd h' h

theorem staticValue_boolean (a : Attribute) : staticValue (some a) = .true_ ↔ NoValue a := by
  unfold staticValue NoValue
  dsimp only
  split <;> simp_all

theorem staticValue_str (a : Attribute) (s : String) :
    staticValue (some a) = .str s ↔ StaticText a s := by
  unfold StaticText
  constructor
  · intro h
    unfold staticValue at h
    dsimp only at h
    split at h
    · cases h
    · rename_i q raw d sp hv
      cases h
      exact ⟨q, raw, sp, hv⟩
    · cases h
  · rintro ⟨q, raw, sp, h⟩
    simp [staticValue, h]

/-- StaticValue is null exactly when the attribute has a value that is not one text chunk
    (sec-a11y-staticvalue step 4). -/
theorem staticValue_null (a : Attribute) :
    staticValue (some a) = .null ↔ ¬NoValue a ∧ ∀ s, ¬StaticText a s := by
  simp only [← staticValue_boolean, ← staticValue_str]
  cases staticValue (some a) <;> simp

theorem ariaValue_iff (a : Attribute) (v : String) : ariaValue a = some v ↔ AriaValueIs a v := by
  unfold ariaValue AriaValueIs
  rw [← staticValue_boolean, ← staticValue_str]
  cases staticValue (some a) <;> simp [eq_comm]

/-- The value *v* of an ARIA attribute is unique. -/
theorem ariaValueIs_unique {a : Attribute} {v w : String} (h : AriaValueIs a v)
    (h' : AriaValueIs a w) : v = w := by
  rw [← ariaValue_iff] at h h'
  exact Option.some.inj (h.symm.trans h')

theorem startsWith_iff (n : String) : n.startsWith "aria-" = true ↔ AriaPrefixed n := by
  rw [String.startsWith_string_iff]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨String.ofList t, ?_⟩
    apply String.toList_inj.mp
    simp [← ht]
  · rintro ⟨rest, rfl⟩
    exact ⟨rest.toList, by simp⟩

theorem isAria_iff (n : String) : isAriaAttribute n = true ↔ IsAria n := by
  simp only [isAriaAttribute, ariaAttributeNames, List.contains_iff_mem, List.mem_map, IsAria]
  constructor
  · rintro ⟨⟨m, ty, toks⟩, h, rfl⟩; exact ⟨ty, toks, h⟩
  · rintro ⟨ty, toks, h⟩; exact ⟨_, h, rfl⟩

/-- In a list whose keys are distinct, `find?` by key returns the entry of the key. -/
theorem find?_key {β : Type} (l : List (String × β)) (h : (l.map (·.1)).Nodup) (n : String) (b : β) :
    l.find? (·.1 == n) = some (n, b) ↔ (n, b) ∈ l := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨m, c⟩ := x
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at h
    rw [List.find?_cons]
    by_cases hm : m = n
    · subst hm
      simp only [BEq.rfl, Option.some.injEq, Prod.mk.injEq, true_and, List.mem_cons]
      constructor
      · intro h'; exact Or.inl h'.symm
      · rintro (h' | h')
        · exact h'.symm
        · exact absurd rfl (h.1 _ h')
    · have hb : (m == n) = false := by simpa using hm
      simp only [hb, ih h.2, List.mem_cons, Prod.mk.injEq]
      constructor
      · exact Or.inr
      · rintro (⟨h', _⟩ | h')
        · exact absurd h'.symm hm
        · exact h'

/-- The same for `lookup`. -/
theorem lookup_key {β : Type} (l : List (String × β)) (h : (l.map (·.1)).Nodup) (n : String) (b : β) :
    l.lookup n = some b ↔ (n, b) ∈ l := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨m, c⟩ := x
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at h
    rw [List.lookup_cons]
    by_cases hm : n = m
    · subst hm
      simp only [BEq.rfl, Option.some.injEq, Prod.mk.injEq, true_and, List.mem_cons]
      constructor
      · intro h'; exact Or.inl h'.symm
      · rintro (h' | h')
        · exact h'.symm
        · exact absurd rfl (h.1 _ h')
    · have hb : (n == m) = false := by simpa using hm
      simp only [hb, ih h.2, List.mem_cons, Prod.mk.injEq, hm, false_and, false_or]

/-- sec-a11y-aria-attributes: the lookup of the model is the row of the table. -/
theorem ariaAttribute?_iff (n : String) (ty : AriaType) (toks : List String) :
    ariaAttribute? n = some (ty, toks) ↔ (n, ty, toks) ∈ ariaAttributes := by
  rw [← find?_key ariaAttributes ariaAttributeNames_nodup]
  unfold ariaAttribute?
  cases h : ariaAttributes.find? (·.1 == n) with
  | none => simp
  | some x =>
    obtain ⟨m, y⟩ := x
    have : m = n := by simpa using List.find?_some h
    simp [this]

/-- The names of the ARIA attributes start with `aria-` (sec-a11y-aria-attributes). -/
theorem isAria_prefixed (n : String) (ty : AriaType) (toks : List String)
    (h : (n, ty, toks) ∈ ariaAttributes) : AriaPrefixed n := by
  rw [← startsWith_iff, String.startsWith_string_iff, ← List.isPrefixOf_iff_prefix]
  have : ∀ x ∈ ariaAttributes, "aria-".toList.isPrefixOf x.1.toList = true := by decide +kernel
  exact this _ h

/-- sec-a11y-supported-properties: for an ARIA role, the list of the model holds exactly the
    supported properties of the clause. -/
theorem supports_iff (role p : String) (hr : role ∈ ariaRoles) :
    p ∈ supportedPropertiesOf role ↔ Supports role p := by
  have hrow : ∀ r ∈ ariaRoles, ∀ row ∈ supportedRows, r ∈ row.1 →
      supportedRows.find? (·.1.contains r) = some row := by decide +kernel
  have hex : ∀ r ∈ ariaRoles, (supportedRows.find? (·.1.contains r)).isSome = true := by
    decide +kernel
  unfold supportedPropertiesOf Supports
  by_cases hn : role = "none"
  · subst hn; simp [supportsNothing]
  by_cases hd : role = "doc-pullquote"
  · subst hd; simp [supportsNothing]
  have : supportsNothing.contains role = false := by simp [supportsNothing, hn, hd]
  rw [this]
  obtain ⟨row, hrw⟩ := Option.isSome_iff_exists.mp (hex role hr)
  have hm : role ∈ row.1 := by simpa using List.find?_some hrw
  simp only [Bool.false_eq_true, ite_false, hrw, Option.map_some, Option.getD_some, List.mem_append]
  constructor
  · rintro (h | h)
    · exact ⟨hn, hd, Or.inl h⟩
    · exact ⟨hn, hd, Or.inr ⟨row, List.mem_of_find?_eq_some hrw, hm, h⟩⟩
  · rintro ⟨_, _, h | ⟨row', h1, h2, h3⟩⟩
    · exact Or.inl h
    · have := hrow role hr row' h1 h2
      rw [hrw] at this
      cases this
      exact Or.inr h3

theorem stv_iff (E : Elem) (n s : String) :
    E.stv n = .str s ↔ ∃ a, E.attr n = some a ∧ StaticText a s := by
  unfold Elem.stv staticTextValue
  cases h : E.attr n with
  | none => simp [staticValue]
  | some a =>
    simp only [Option.some.injEq, exists_eq_left', ← staticValue_str]
    cases staticValue (some a) <;> simp

/-- sec-a11y-effectiverole. -/
theorem effectiveRole_iff (E : Elem) (role : String) :
    effectiveRole E = some role ↔ EffectiveRoleIs E role := by
  rw [effectiveRole_spec]
  unfold EffectiveRoleIs
  simp only [stv_iff, isAriaRole, isAbstractRole, Bool.and_eq_true, List.contains_iff_mem,
    Bool.not_eq_eq_eq_not, Bool.not_true, ← Bool.not_eq_true]
  constructor
  · rintro ⟨v, ⟨a, h1, h2⟩, h⟩; exact ⟨a, v, h1, h2, h⟩
  · rintro ⟨a, v, h1, h2, h⟩; exact ⟨v, ⟨a, h1, h2⟩, h⟩

/-- sec-a11y-implicit-roles. -/
theorem implicitRole_iff (E : Elem) (role : String) :
    implicitRole E = some role ↔ ImplicitRoleIs E role := by
  have k1 : (inputTypeRoles.map (·.1)).Nodup := by decide +kernel
  have k2 : (elementRoles.map (·.1)).Nodup := by decide +kernel
  unfold implicitRole ImplicitRoleIs TypeIs
  simp only [← stv_iff, ← has_iff_hasAttr]
  by_cases h1 : E.tag = "input"
  · simp only [h1, BEq.rfl, ite_true, true_and, ne_eq, not_true_eq_false, false_and, or_false,
      String.reduceEq]
    cases hs : E.stv "type" with
    | str t =>
      simp only [SValue.str.injEq, exists_eq_left']
      by_cases ht : t = ""
      · simp [ht]
      · simp only [beq_iff_eq, ht, ite_false, not_false_eq_true, true_and, Bool.and_eq_true,
          comboboxInputTypes, List.contains_iff_mem]
        split
        · rename_i h; simp only [h, true_and, not_true_eq_false, false_and, or_false,
            Option.some.injEq]
          exact eq_comm
        · rename_i h
          rw [lookup_key _ k1]
          simp only [h, not_false_eq_true, true_and]
          constructor
          · exact Or.inr
          · rintro (⟨a, b, _⟩ | h'); exact absurd ⟨a, b⟩ h; exact h'
    | _ => simp
  · by_cases h2 : E.tag = "menuitem"
    · simp only [h2, String.reduceBEq, Bool.false_eq_true, ite_false, BEq.rfl, ite_true, ne_eq,
        not_true_eq_false, false_and, and_false, or_false, String.reduceEq, false_or, true_and,
        List.mem_cons, Prod.mk.injEq, List.not_mem_nil]
      cases E.stv "type" with
      | str t =>
        simp only [SValue.str.injEq, exists_eq_left']
        split <;> simp_all [eq_comm]
      | _ => simp
    · simp [h1, h2, lookup_key _ k2]

/-! ## Once per attribute (sec-a11y-per-attribute) -/

open Classical in
/-- "The checks of this sub-clause are made once per attribute; when several attributes match, a
    warning is emitted for each" (sec-a11y-per-attribute), for the code `code` with the condition
    `P` on a checked element and one of its plain attributes. For every oracle:
    1. the checks of an element emit the code at its `i`-th plain attribute exactly when `P` holds
       for that attribute, and nowhere else;
    2. they emit it as many times as the element has plain attributes for which `P` holds;
    3. `a11yCheck` (the subcommand `a11y`) reports it for a component, for all compile options
       that do not name a renderer module (a11y.scope.custom-renderer), as many times as the
       checked elements whose `svelte-ignore` comments do not ignore it (a11y.ignore) have such
       attributes. -/
def OncePerAttribute (code : A11yCode) (P : JsText → Elem → Attribute → Prop) : Prop :=
  (∀ orc E r s, r.code = code → ((r, s) ∈ elementWarnings orc E →
      ∃ i a, s = .attr i ∧ E.plain[i]? = some a ∧ P orc E a)) ∧
  (∀ orc E i a, E.plain[i]? = some a → P orc E a →
      ∃ r, r.code = code ∧ (r, .attr i) ∈ elementWarnings orc E) ∧
  (∀ orc E, (elementWarnings orc E).countP (fun w => w.1.code = code) =
      E.plain.countP (fun a => P orc E a)) ∧
  (∀ syn st o orc opt c, (∀ m, rendererModule syn opt c ≠ .module m) →
      (a11yCheck syn st o orc opt c).countP (fun d => d.code = code) =
        ((checkedElements c).map (fun x =>
          if ignored (determineMode syn st o c == .runes) x.ignores code then 0
          else x.elem.plain.countP (fun a => P orc x.elem a))).sum)

/-- At most one element of a list without repetitions satisfies `p` when `p` holds for one element
    at most, so the count is 1 if there is one, and 0 otherwise. -/
theorem countP_unique {α : Type} (l : List α) (hl : l.Nodup) (p : α → Bool)
    (h : ∀ x ∈ l, ∀ y ∈ l, p x = true → p y = true → x = y) (Q : Prop) [Decidable Q]
    (hQ : Q ↔ ∃ x ∈ l, p x = true) : l.countP p = if Q then 1 else 0 := by
  have h1 : l.countP p ≤ 1 := by
    rw [List.countP_eq_length_filter]
    have hn : (l.filter p).Nodup := hl.filter _
    match hf : l.filter p with
    | [] => simp
    | [_] => simp
    | x :: y :: r =>
      rw [hf] at hn
      have hx : x ∈ l.filter p := by rw [hf]; simp
      have hy : y ∈ l.filter p := by rw [hf]; simp
      rw [List.mem_filter] at hx hy
      have := h x hx.1 y hy.1 hx.2 hy.2
      simp [this] at hn
  split
  · rename_i hq
    have : 0 < l.countP p := List.countP_pos_iff.mpr (hQ.mp hq)
    omega
  · rename_i hq
    exact List.countP_eq_zero.mpr fun x hx hp => hq (hQ.mpr ⟨x, hx, hp⟩)

theorem sum_map_ite {α : Type} (l : List α) (p : α → Bool) :
    (l.map (fun x => if p x = true then 1 else 0)).sum = l.countP p := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih, List.countP_cons]; omega

/-- The general form of the requirements of sec-a11y-per-attribute: a code whose rules are all
    per-attribute rules, of which at most one holds for an attribute, is emitted once for each
    plain attribute for which one of them holds. -/
theorem oncePerAttribute (code : A11yCode) (P : JsText → Elem → Attribute → Prop)
    (h1 : ∀ r : Rule, r.code = code → r ∈ attrRules)
    (h2 : ∀ orc E a r r', r.code = code → r'.code = code → attrHolds orc E r a = true →
      attrHolds orc E r' a = true → r = r')
    (h3 : ∀ orc E a, P orc E a ↔ ∃ r : Rule, r.code = code ∧ attrHolds orc E r a = true) :
    OncePerAttribute code P := by
  classical
  have hT : ∀ r ∈ tokenRules, r.code ≠ code := by
    intro r hr hc
    have : ∀ r ∈ tokenRules, r ∉ attrRules := by decide
    exact this r hr (h1 r hc)
  have hE : ∀ r ∈ elementRules, r.code ≠ code := by
    intro r hr hc
    have : ∀ r ∈ elementRules, r ∉ attrRules := by decide
    exact this r hr (h1 r hc)
  have hcount : ∀ orc E, (elementWarnings orc E).countP (fun w => decide (w.1.code = code)) =
      E.plain.countP (fun a => @decide (P orc E a) (Classical.propDecidable _)) := by
    intro orc E
    unfold elementWarnings
    rw [List.countP_append, List.countP_flatMap]
    have e0 : (elementRules.filterMap (fun r => if elementHolds orc E r then
        some (r, Site.element) else none)).countP (fun w => decide (w.1.code = code)) = 0 := by
      rw [List.countP_eq_zero]
      rintro ⟨r, s⟩ hw
      simp only [List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq,
        Prod.mk.injEq] at hw
      obtain ⟨r', hr', _, rfl, rfl⟩ := hw
      simpa using hE r' hr'
    rw [e0, Nat.add_zero, ← sum_map_ite]
    rw [show E.plain.map (fun a => if @decide (P orc E a) (Classical.propDecidable _) = true
        then 1 else 0) = (E.plain.zipIdx.map Prod.fst).map (fun a =>
          if @decide (P orc E a) (Classical.propDecidable _) = true then 1 else 0) by
      rw [List.zipIdx_map_fst], List.map_map]
    congr 1
    apply List.map_congr_left
    rintro ⟨a, i⟩ _
    simp only [Function.comp_apply, List.countP_append]
    have t0 : ((tokensOf orc a).zipIdx.flatMap fun (t, j) => tokenRules.filterMap (fun r =>
        if tokenHolds E r t then some (r, Site.token i j) else none)).countP
        (fun w => decide (w.1.code = code)) = 0 := by
      rw [List.countP_eq_zero]
      rintro ⟨r, s⟩ hw
      simp only [List.mem_flatMap, List.mem_filterMap, Option.ite_none_right_eq_some,
        Option.some.injEq, Prod.mk.injEq] at hw
      obtain ⟨_, _, r', hr', _, rfl, rfl⟩ := hw
      simpa using hT r' hr'
    rw [t0, Nat.add_zero, List.countP_filterMap]
    rw [countP_unique attrRules (by decide) _ ?_ (P orc E a)]
    · simp
    · rw [h3]
      constructor
      · rintro ⟨r, hc, hh⟩; exact ⟨r, h1 r hc, by simp [hh, hc]⟩
      · rintro ⟨r, _, hh⟩
        cases hr : attrHolds orc E r a <;> simp_all
        exact ⟨r, hh, hr⟩
    · intro r _ r' _ hh hh'
      cases hr : attrHolds orc E r a <;> cases hr' : attrHolds orc E r' a <;> simp_all
      exact h2 orc E a r r' hh hh' hr hr'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro orc E r s hc h
    rw [mem_elementWarnings] at h
    cases h with
    | attr _ ha hh => exact ⟨_, _, rfl, ha, (h3 orc E _).mpr ⟨r, hc, hh⟩⟩
    | token hr => exact absurd hc (hT r hr)
    | element hr => exact absurd hc (hE r hr)
  · intro orc E i a ha hP
    obtain ⟨r, hc, hh⟩ := (h3 orc E a).mp hP
    exact ⟨r, hc, (mem_elementWarnings ..).mpr (.attr (h1 r hc) ha hh)⟩
  · exact hcount
  · intro syn st o orc opt c hren
    unfold a11yCheck a11yWarnings
    generalize (determineMode syn st o c == .runes) = runes
    split
    · rename_i m hm; exact absurd hm (hren m)
    · unfold a11yRaw
      generalize checkedElements c = l
      induction l with
      | nil => rfl
      | cons x l ih =>
        rw [List.flatMap_cons, List.filterMap_append, List.countP_append, ih, List.map_cons,
          List.sum_cons]
        congr 1
        rw [← hcount orc x.elem, List.filterMap_map, List.countP_filterMap]
        split
        · rename_i hi
          rw [List.countP_eq_zero]
          rintro ⟨r, s⟩ _
          simp only [Function.comp_apply]
          by_cases hc : r.code = code
          · subst hc; simp [hi]
          · split <;> simp [hc]
        · rename_i hi
          apply List.countP_congr
          rintro ⟨r, s⟩ _
          simp only [Function.comp_apply]
          by_cases hc : r.code = code
          · subst hc; simp [hi]
          · split <;> simp [hc]

/-- `oncePerAttribute` for a code of one rule. -/
theorem oncePerAttribute_rule (r : Rule) (P : JsText → Elem → Attribute → Prop) (h1 : r ∈ attrRules)
    (h2 : ∀ r' : Rule, r'.code = r.code → r' = r)
    (h3 : ∀ orc E a, attrHolds orc E r a = true ↔ P orc E a) : OncePerAttribute r.code P := by
  refine oncePerAttribute _ _ (fun r' h => h2 r' h ▸ h1) ?_ ?_
  · intro _ _ _ r' r'' h h' _ _; rw [h2 r' h, h2 r'' h']
  · intro orc E a
    rw [← h3]
    exact ⟨fun h => ⟨r, rfl, h⟩, fun ⟨r', h, h'⟩ => h2 r' h ▸ h'⟩

/-! ## ARIA attributes (sec-a11y-aria-checks) -/

/-- **a11y.aria-attributes**: `a11y_aria_attributes` is emitted once for each plain attribute whose
    lowercased name starts with `aria-`, on an element whose tag name is `meta`, `html`, `script`
    or `style`. -/
theorem aria_attributes : OncePerAttribute .a11y_aria_attributes fun orc E a =>
    AriaPrefixed (orc.toLowerCase a.name) ∧ E.tag ∈ ["meta", "html", "script", "style"] := by
  refine oncePerAttribute_rule .ariaAttributes _ (by decide) (by intro r; cases r <;> simp [Rule.code]) ?_
  intro orc E a
  simp only [attrHolds, Bool.and_eq_true, startsWith_iff, List.contains_iff_mem, invisibleElements]

/-- **a11y.unknown-aria-attribute**: `a11y_unknown_aria_attribute` is emitted once for each plain
    attribute whose lowercased name starts with `aria-` and is none of the 51 names of the table
    (`aria-` alone included, `unknown_example`). -/
theorem unknown_aria_attribute : OncePerAttribute .a11y_unknown_aria_attribute fun orc _ a =>
    AriaPrefixed (orc.toLowerCase a.name) ∧ ¬IsAria (orc.toLowerCase a.name) := by
  refine oncePerAttribute_rule .unknownAriaAttribute _ (by decide)
    (by intro r; cases r <;> simp [Rule.code]) ?_
  intro orc E a
  simp only [attrHolds, Bool.and_eq_true, startsWith_iff, ← isAria_iff]
  simp

/-- **a11y.hidden**: `a11y_hidden` is emitted once for each plain attribute whose lowercased name
    is `aria-hidden` on an element whose tag name is `h1` to `h6`; the condition does not mention
    the value of the attribute. -/
theorem hidden : OncePerAttribute .a11y_hidden fun orc E a =>
    orc.toLowerCase a.name = "aria-hidden" ∧ E.tag ∈ ["h1", "h2", "h3", "h4", "h5", "h6"] := by
  refine oncePerAttribute_rule .hidden _ (by decide) (by intro r; cases r <;> simp [Rule.code]) ?_
  intro orc E a
  have hp : AriaPrefixed "aria-hidden" := ⟨"hidden", by decide +kernel⟩
  simp only [attrHolds, Bool.and_eq_true, startsWith_iff, beq_iff_eq, List.contains_iff_mem,
    headingElements]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.1 ▸ hp, h.1⟩, h.2⟩⟩

/-- **a11y.aria-activedescendant**: `a11y_aria_activedescendant_has_tabindex` is emitted once for
    each plain attribute whose lowercased name is `aria-activedescendant`, on an element that is
    not a dynamic element, is not interactive, has no attribute named `tabindex` and no spread. -/
theorem aria_activedescendant :
    OncePerAttribute .a11y_aria_activedescendant_has_tabindex fun orc E a =>
      orc.toLowerCase a.name = "aria-activedescendant" ∧ ¬IsDynamicElement E ∧ ¬Interactive E ∧
        ¬HasAttr E "tabindex" ∧ ¬HasSpread E := by
  refine oncePerAttribute_rule .ariaActivedescendant _ (by decide)
    (by intro r; cases r <;> simp [Rule.code]) ?_
  intro orc E a
  have hp : AriaPrefixed "aria-activedescendant" := ⟨"activedescendant", by decide +kernel⟩
  simp only [attrHolds, Bool.and_eq_true, startsWith_iff, beq_iff_eq, Bool.not_eq_eq_eq_not,
    Bool.not_true, bne_iff_ne, ne_eq, interactive_iff, has_false_iff, hasSpread_false_iff,
    dynamic_false_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨_, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩; exact ⟨h1, h2, h3, h4, h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨⟨⟨⟨⟨h1 ▸ hp, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩

/-! ## ARIA attribute values (sec-a11y-aria-value) -/

/-- What the eight value-type rules share: the attribute is a row of the table, its value is not
    dynamic, and the value is invalid for the type of the row. -/
theorem typed_iff (orc : JsText) (E : Elem) (a : Attribute) (r : Rule)
    (hr : r ∈ [.typeString, .typeNumber, .typeBoolean, .typeIdlist, .typeInteger, .typeToken,
      .typeTokenlist, .typeTristate]) :
    attrHolds orc E r a = true ↔ ∃ ty toks v, (orc.toLowerCase a.name, ty, toks) ∈ ariaAttributes ∧
      AriaValueIs a v ∧ typeRule ty = r ∧ invalidValue orc ty toks v = true := by
  have key : attrHolds orc E r a = ((orc.toLowerCase a.name).startsWith "aria-" &&
      match ariaAttribute? (orc.toLowerCase a.name), ariaValue a with
      | some (ty, toks), some v => typeRule ty == r && invalidValue orc ty toks v
      | _, _ => false) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [key, Bool.and_eq_true, startsWith_iff]
  simp only [← ariaValue_iff, ← ariaAttribute?_iff]
  constructor
  · rintro ⟨_, h⟩
    split at h
    · rename_i ty toks v h1 h2
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨ty, toks, v, h1, h2, h⟩
    · cases h
  · rintro ⟨ty, toks, v, h1, h2, h3, h4⟩
    refine ⟨isAria_prefixed _ ty toks ((ariaAttribute?_iff ..).mp h1), ?_⟩
    simp [h1, h2, h3, h4]

/-- The condition of a11y.aria-type.string: an ARIA attribute of type id or string without value or
    with the empty String. -/
def StringTypeError (orc : JsText) (a : Attribute) : Prop :=
  ((orc.toLowerCase a.name, .id, []) ∈ ariaAttributes ∨
    (orc.toLowerCase a.name, .string, []) ∈ ariaAttributes) ∧ AriaValueIs a ""

/-- The condition of a11y.aria-type.number: an ARIA attribute of type number whose value is the
    empty String (or missing) or converts to NaN. -/
def NumberTypeError (orc : JsText) (a : Attribute) : Prop :=
  (orc.toLowerCase a.name, .number, []) ∈ ariaAttributes ∧
    ∃ v, AriaValueIs a v ∧ (v = "" ∨ orc.toNumber v = .nan)

/-- sec-a11y-aria-attributes: a row of a type without tokens has the empty list of tokens. -/
theorem no_tokens (n : String) (ty : AriaType) (toks : List String)
    (h : (n, ty, toks) ∈ ariaAttributes) (h1 : ty ≠ .token) (h2 : ty ≠ .tokenlist) : toks = [] := by
  have := ariaAttributes_tokens _ h
  simp only [ne_eq, h1, h2, or_self, eq_iff_iff, iff_false, Decidable.not_not] at this
  exact this

/-- The rule of a11y.aria-type.string, alone: it holds exactly under `StringTypeError`. -/
theorem typeString_iff (orc : JsText) (E : Elem) (a : Attribute) :
    attrHolds orc E .typeString a = true ↔ StringTypeError orc a := by
  rw [typed_iff _ _ _ _ (by simp)]
  constructor
  · rintro ⟨ty, toks, v, h, hv, hr, hi⟩
    cases ty <;> simp [typeRule] at hr <;> simp [invalidValue] at hi <;> subst hi <;>
      cases no_tokens _ _ _ h (by simp) (by simp)
    · exact ⟨Or.inl h, hv⟩
    · exact ⟨Or.inr h, hv⟩
  · rintro ⟨h | h, hv⟩
    · exact ⟨_, _, _, h, hv, rfl, rfl⟩
    · exact ⟨_, _, _, h, hv, rfl, rfl⟩

/-- The rule of a11y.aria-type.number, alone: it holds exactly under `NumberTypeError`. -/
theorem typeNumber_iff (orc : JsText) (E : Elem) (a : Attribute) :
    attrHolds orc E .typeNumber a = true ↔ NumberTypeError orc a := by
  rw [typed_iff _ _ _ _ (by simp)]
  constructor
  · rintro ⟨ty, toks, v, h, hv, hr, hi⟩
    cases ty <;> simp [typeRule] at hr
    simp [invalidValue] at hi
    cases no_tokens _ _ _ h (by simp) (by simp)
    exact ⟨h, v, hv, hi⟩
  · rintro ⟨h, v, hv, hi⟩
    exact ⟨_, _, _, h, hv, rfl, by simpa [invalidValue] using hi⟩

/-- **a11y.aria-type.string** and **a11y.aria-type.number**: `a11y_incorrect_aria_attribute_type`
    is emitted once for each plain attribute whose lowercased name is an ARIA attribute of type id
    or string and whose value *v* is the empty String, and once for each one of type number whose
    value *v* is the empty String or has ToNumber(*v*) NaN. (The two requirements share the code;
    `typeString_iff` and `typeNumber_iff` are the two rules.) -/
theorem aria_type_string_number :
    OncePerAttribute .a11y_incorrect_aria_attribute_type fun orc _ a =>
      StringTypeError orc a ∨ NumberTypeError orc a := by
  have hc : ∀ r : Rule, r.code = .a11y_incorrect_aria_attribute_type →
      r = .typeString ∨ r = .typeNumber := by intro r; cases r <;> simp [Rule.code]
  refine oncePerAttribute _ _ ?_ ?_ ?_
  · intro r h; rcases hc r h with rfl | rfl <;> decide
  · intro orc E a r r' h h' hh hh'
    have excl : ¬(StringTypeError orc a ∧ NumberTypeError orc a) := by
      rintro ⟨⟨h1, _⟩, h2, _⟩
      rw [← ariaAttribute?_iff] at h1 h2
      rw [← ariaAttribute?_iff, h2] at h1
      simp at h1
    rcases hc r h with rfl | rfl <;> rcases hc r' h' with rfl | rfl <;>
      first
      | rfl
      | (rw [typeString_iff] at hh; rw [typeNumber_iff] at hh'; exact absurd ⟨hh, hh'⟩ excl)
      | (rw [typeNumber_iff] at hh; rw [typeString_iff] at hh'; exact absurd ⟨hh', hh⟩ excl)
  · intro orc E a
    rw [← typeString_iff orc E, ← typeNumber_iff orc E]
    constructor
    · rintro (h | h)
      · exact ⟨_, rfl, h⟩
      · exact ⟨_, rfl, h⟩
    · rintro ⟨r, h, hh⟩
      rcases hc r h with rfl | rfl
      · exact Or.inl hh
      · exact Or.inr hh

/-- **a11y.aria-type.boolean**: `a11y_incorrect_aria_attribute_type_boolean` is emitted once for
    each plain attribute whose lowercased name is an ARIA attribute of type boolean and whose value
    *v* (the empty String when there is none) is neither "true" nor "false". -/
theorem aria_type_boolean :
    OncePerAttribute .a11y_incorrect_aria_attribute_type_boolean fun orc _ a =>
      (orc.toLowerCase a.name, .boolean, []) ∈ ariaAttributes ∧
        ∃ v, AriaValueIs a v ∧ v ≠ "true" ∧ v ≠ "false" := by
  refine oncePerAttribute_rule .typeBoolean _ (by decide) (by intro r; cases r <;> simp [Rule.code]) ?_
  intro orc E a
  rw [typed_iff _ _ _ _ (by simp)]
  constructor
  · rintro ⟨ty, toks, v, h, hv, hr, hi⟩
    cases ty <;> simp [typeRule] at hr
    simp [invalidValue] at hi
    cases no_tokens _ _ _ h (by simp) (by simp)
    exact ⟨h, v, hv, hi⟩
  · rintro ⟨h, v, hv, hi⟩
    exact ⟨_, _, _, h, hv, rfl, by simpa [invalidValue] using hi⟩

/-- **a11y.aria-type.idlist**: `a11y_incorrect_aria_attribute_type_idlist` is emitted once for each
    plain attribute whose lowercased name is an ARIA attribute of type idlist and whose value *v*
    is the empty String. A value of white space only is not the empty String, so it is accepted
    (`idlist_accepts_nonempty`). -/
theorem aria_type_idlist :
    OncePerAttribute .a11y_incorrect_aria_attribute_type_idlist fun orc _ a =>
      (orc.toLowerCase a.name, .idlist, []) ∈ ariaAttributes ∧ AriaValueIs a "" := by
  refine oncePerAttribute_rule .typeIdlist _ (by decide) (by intro r; cases r <;> simp [Rule.code]) ?_
  intro orc E a
  rw [typed_iff _ _ _ _ (by simp)]
  constructor
  · rintro ⟨ty, toks, v, h, hv, hr, hi⟩
    cases ty <;> simp [typeRule] at hr
    simp [invalidValue] at hi
    cases no_tokens _ _ _ h (by simp) (by simp)
    exact ⟨h, hi ▸ hv⟩
  · rintro ⟨h, hv⟩
    exact ⟨_, _, _, h, hv, rfl, rfl⟩

/-- a11y.aria-type.idlist, last sentence: whatever the lowercased name, an attribute with a static
    value other than the empty String (white space only included) is never reported with
    `a11y_incorrect_aria_attribute_type_idlist`. -/
theorem idlist_accepts_nonempty (orc : JsText) (E : Elem) (i : Nat) (a : Attribute) (v : String)
    (ha : E.plain[i]? = some a) (hs : StaticText a v) (hv : v ≠ "") (r : Rule)
    (hr : r.code = .a11y_incorrect_aria_attribute_type_idlist) :
    (r, .attr i) ∉ elementWarnings orc E := by
  intro h
  obtain ⟨j, b, hj, hb, _, hw⟩ := aria_type_idlist.1 orc E r _ hr h
  cases hj
  rw [ha] at hb
  cases hb
  exact hv (ariaValueIs_unique (Or.inr hs) hw)

/-- **a11y.aria-type.integer**: `a11y_incorrect_aria_attribute_type_integer` is emitted once for
    each plain attribute whose lowercased name is an ARIA attribute of type integer and whose value
    *v* is the empty String or has a ToNumber(*v*) that is not an integral Number (NaN included). -/
theorem aria_type_integer :
    OncePerAttribute .a11y_incorrect_aria_attribute_type_integer fun orc _ a =>
      (orc.toLowerCase a.name, .integer, []) ∈ ariaAttributes ∧
        ∃ v, AriaValueIs a v ∧ (v = "" ∨ ¬∃ sign, orc.toNumber v = .number true sign) := by
  refine oncePerAttribute_rule .typeInteger _ (by decide) (by intro r; cases r <;> simp [Rule.code]) ?_
  intro orc E a
  have hc : ∀ v, invalidValue orc .integer [] v = true ↔
      (v = "" ∨ ¬∃ sign, orc.toNumber v = .number true sign) := by
    intro v
    simp only [invalidValue, Bool.or_eq_true, String.isEmpty_iff]
    cases hn : orc.toNumber v with
    | nan => simp
    | number b s => cases b <;> simp
  rw [typed_iff _ _ _ _ (by simp)]
  constructor
  · rintro ⟨ty, toks, v, h, hv, hr, hi⟩
    cases ty <;> simp [typeRule] at hr
    cases no_tokens _ _ _ h (by simp) (by simp)
    exact ⟨h, v, hv, (hc v).mp hi⟩
  · rintro ⟨h, v, hv, hi⟩
    exact ⟨_, _, _, h, hv, rfl, (hc v).mpr hi⟩

/-- **a11y.aria-type.token**: `a11y_incorrect_aria_attribute_type_token` is emitted once for each
    plain attribute whose lowercased name is an ARIA attribute of type token and whose value *v*,
    lowercased, is not one of the allowed tokens of that attribute. -/
theorem aria_type_token :
    OncePerAttribute .a11y_incorrect_aria_attribute_type_token fun orc _ a =>
      ∃ toks, (orc.toLowerCase a.name, .token, toks) ∈ ariaAttributes ∧
        ∃ v, AriaValueIs a v ∧ orc.toLowerCase v ∉ toks := by
  refine oncePerAttribute_rule .typeToken _ (by decide) (by intro r; cases r <;> simp [Rule.code]) ?_
  intro orc E a
  rw [typed_iff _ _ _ _ (by simp)]
  constructor
  · rintro ⟨ty, toks, v, h, hv, hr, hi⟩
    cases ty <;> simp [typeRule] at hr
    exact ⟨toks, h, v, hv, by simpa [invalidValue] using hi⟩
  · rintro ⟨toks, h, v, hv, hi⟩
    exact ⟨_, _, _, h, hv, rfl, by simpa [invalidValue] using hi⟩

/-- **a11y.aria-type.tokenlist**: `a11y_incorrect_aria_attribute_type_tokenlist` is emitted once for
    each plain attribute whose lowercased name is an ARIA attribute of type tokenlist and for which
    some element of the split of the lowercased *v* at `/\s+/` (the oracle `splitWs`) is not an
    allowed token of that attribute. See `tokenlist_split` for the split itself. -/
theorem aria_type_tokenlist :
    OncePerAttribute .a11y_incorrect_aria_attribute_type_tokenlist fun orc _ a =>
      ∃ toks, (orc.toLowerCase a.name, .tokenlist, toks) ∈ ariaAttributes ∧
        ∃ v, AriaValueIs a v ∧ ∃ part ∈ orc.splitWs (orc.toLowerCase v), part ∉ toks := by
  refine oncePerAttribute_rule .typeTokenlist _ (by decide)
    (by intro r; cases r <;> simp [Rule.code]) ?_
  intro orc E a
  rw [typed_iff _ _ _ _ (by simp)]
  constructor
  · rintro ⟨ty, toks, v, h, hv, hr, hi⟩
    cases ty <;> simp [typeRule] at hr
    exact ⟨toks, h, v, hv, by simpa [invalidValue] using hi⟩
  · rintro ⟨toks, h, v, hv, hi⟩
    exact ⟨_, _, _, h, hv, rfl, by simpa [invalidValue] using hi⟩

/-- The white space of the regular expression `/\s/` (ECMA-262 CharacterClassEscape `s`:
    WhiteSpace and LineTerminator). -/
def isEsSpace (c : Char) : Bool :=
  (0x9 ≤ c.toNat && c.toNat ≤ 0xD) || c.toNat == 0x20 || c.toNat == 0xA0 || c.toNat == 0x1680 ||
  (0x2000 ≤ c.toNat && c.toNat ≤ 0x200A) || c.toNat == 0x2028 || c.toNat == 0x2029 ||
  c.toNat == 0x202F || c.toNat == 0x205F || c.toNat == 0x3000 || c.toNat == 0xFEFF

/-- The answer of the oracle for `s` is the split of ECMA-262: at every maximal run of white
    space, without trimming (`splitRuns`, characterized by `SplitAt`). -/
def SplitsAsEs (orc : JsText) (s : String) : Prop := orc.splitWs s = splitRuns isEsSpace s

/-- a11y.aria-type.tokenlist, the split: when the oracle splits the lowercased value as ECMA-262
    does, the attribute is reported exactly when some piece `t` of the split of the lowercased
    value at every maximal run of white space (`SplitAt`: a leading run gives an empty first piece)
    is not an allowed token. -/
theorem tokenlist_split (orc : JsText) (E : Elem) (a : Attribute) (v : String) (toks : List String)
    (hrow : (orc.toLowerCase a.name, .tokenlist, toks) ∈ ariaAttributes) (hv : AriaValueIs a v)
    (hs : SplitsAsEs orc (orc.toLowerCase v)) :
    attrHolds orc E .typeTokenlist a = true ↔
      ∃ ts, SplitAt isEsSpace (orc.toLowerCase v).toList ts ∧ ∃ t ∈ ts, String.ofList t ∉ toks := by
  have hsp := (splitRuns_iff isEsSpace (orc.toLowerCase v) _).mp rfl
  rw [typed_iff _ _ _ _ (by simp)]
  constructor
  · rintro ⟨ty, toks', w, h, hw, hr, hi⟩
    rw [← ariaAttribute?_iff] at h hrow
    rw [hrow] at h
    cases h
    cases ariaValueIs_unique hv hw
    simp only [invalidValue, List.any_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
      ← Bool.not_eq_true, List.contains_iff_mem] at hi
    obtain ⟨t, ht, hn⟩ := hi
    rw [show orc.splitWs (orc.toLowerCase v) = _ from hs] at ht
    exact ⟨_, hsp, t.toList, List.mem_map.mpr ⟨t, ht, rfl⟩, by simpa using hn⟩
  · rintro ⟨ts, hts, t, ht, hn⟩
    cases splitAt_unique _ hts hsp
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
    refine ⟨_, _, v, hrow, hv, rfl, ?_⟩
    simp only [invalidValue, List.any_eq_true]
    exact ⟨p, by rw [show orc.splitWs (orc.toLowerCase v) = _ from hs]; exact hp, by simpa using hn⟩

/-- a11y.aria-type.tokenlist, "a leading space produces an empty first element, which is not
    allowed": a value whose lowercased form starts with white space is reported, whatever
    follows. -/
theorem tokenlist_leading_space (orc : JsText) (E : Elem) (a : Attribute) (v : String)
    (toks : List String) (c : Char) (cs : List Char)
    (hrow : (orc.toLowerCase a.name, .tokenlist, toks) ∈ ariaAttributes) (hv : AriaValueIs a v)
    (hs : SplitsAsEs orc (orc.toLowerCase v)) (hc : (orc.toLowerCase v).toList = c :: cs)
    (hw : isEsSpace c = true) : attrHolds orc E .typeTokenlist a = true := by
  rw [tokenlist_split orc E a v toks hrow hv hs]
  refine ⟨_, (splitRuns_iff isEsSpace (orc.toLowerCase v) _).mp rfl, [], ?_, ?_⟩
  · simp [splitRuns, hc, splitRunsGo, hw]
  · have : ∀ x ∈ ariaAttributes, "" ∉ x.2.2 := by decide +kernel
    exact this _ hrow

/-- **a11y.aria-type.tristate**: `a11y_incorrect_aria_attribute_type_tristate` is emitted once for
    each plain attribute whose lowercased name is an ARIA attribute of type tristate and whose
    value *v* is none of "true", "false" and "mixed". -/
theorem aria_type_tristate :
    OncePerAttribute .a11y_incorrect_aria_attribute_type_tristate fun orc _ a =>
      (orc.toLowerCase a.name, .tristate, []) ∈ ariaAttributes ∧
        ∃ v, AriaValueIs a v ∧ v ≠ "true" ∧ v ≠ "false" ∧ v ≠ "mixed" := by
  refine oncePerAttribute_rule .typeTristate _ (by decide) (by intro r; cases r <;> simp [Rule.code]) ?_
  intro orc E a
  rw [typed_iff _ _ _ _ (by simp)]
  constructor
  · rintro ⟨ty, toks, v, h, hv, hr, hi⟩
    cases ty <;> simp [typeRule] at hr
    simp [invalidValue] at hi
    cases no_tokens _ _ _ h (by simp) (by simp)
    exact ⟨h, v, hv, hi.1.1, hi.1.2, hi.2⟩
  · rintro ⟨h, v, hv, h1, h2, h3⟩
    exact ⟨_, _, _, h, hv, rfl, by simp [invalidValue, h1, h2, h3]⟩

/-! ## The role attribute and other attributes (sec-a11y-role-checks,
    sec-a11y-other-attribute-checks) -/

/-- **a11y.misplaced-role**: `a11y_misplaced_role` is emitted once for each plain attribute whose
    lowercased name is `role` on an element whose tag name is `meta`, `html`, `script` or
    `style`. -/
theorem misplaced_role : OncePerAttribute .a11y_misplaced_role fun orc E a =>
    orc.toLowerCase a.name = "role" ∧ E.tag ∈ ["meta", "html", "script", "style"] := by
  refine oncePerAttribute_rule .misplacedRole _ (by decide)
    (by intro r; cases r <;> simp [Rule.code]) ?_
  intro orc E a
  simp [attrHolds, invisibleElements]

/-- **a11y.accesskey**: `a11y_accesskey` is emitted once for each plain attribute whose lowercased
    name is `accesskey`; the condition mentions neither the value nor the element. -/
theorem accesskey : OncePerAttribute .a11y_accesskey fun orc _ a =>
    orc.toLowerCase a.name = "accesskey" := by
  refine oncePerAttribute_rule .accesskey _ (by decide) (by intro r; cases r <;> simp [Rule.code]) ?_
  intro orc E a
  simp [attrHolds]

/-- **a11y.misplaced-scope**: `a11y_misplaced_scope` is emitted once for each plain attribute whose
    lowercased name is `scope`, on an element that is not a dynamic element and whose tag name is
    not `th`. -/
theorem misplaced_scope : OncePerAttribute .a11y_misplaced_scope fun orc E a =>
    orc.toLowerCase a.name = "scope" ∧ ¬IsDynamicElement E ∧ E.tag ≠ "th" := by
  refine oncePerAttribute_rule .misplacedScope _ (by decide)
    (by intro r; cases r <;> simp [Rule.code]) ?_
  intro orc E a
  simp only [attrHolds, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true,
    bne_iff_ne, dynamic_false_iff, and_assoc]

/-- **a11y.positive-tabindex**: `a11y_positive_tabindex` is emitted once for each plain attribute
    whose lowercased name is `tabindex` and which has no value (the Boolean true, whose ToNumber is
    1), or a static text whose ToNumber is a positive Number. -/
theorem positive_tabindex : OncePerAttribute .a11y_positive_tabindex fun orc _ a =>
    orc.toLowerCase a.name = "tabindex" ∧
      (NoValue a ∨ ∃ s, StaticText a s ∧ ∃ integral, orc.toNumber s = .number integral .pos) := by
  refine oncePerAttribute_rule .positiveTabindex _ (by decide)
    (by intro r; cases r <;> simp [Rule.code]) ?_
  intro orc E a
  simp only [attrHolds, Bool.and_eq_true, beq_iff_eq, ← staticValue_boolean, ← staticValue_str]
  cases staticValue (some a) with
  | null => simp
  | true_ => simp
  | str s =>
    simp only [reduceCtorEq, SValue.str.injEq, exists_eq_left', false_or]
    cases orc.toNumber s with
    | nan => simp
    | number b sg => cases sg <;> simp

/-! ## Role and property rules (sec-a11y-role-property-checks) -/

/-- *b* is reported for *roleName*: its name is, exactly, an ARIA attribute that is not a supported
    property of the ARIA role `role` (sec-a11y-role-property-checks). -/
def Unsupported (role : String) (b : Attribute) : Prop :=
  role ∈ ariaRoles ∧ IsAria b.name ∧ ¬Supports role b.name

theorem unsupported_iff (role : String) (b : Attribute) : (isAriaRole role && isAriaAttribute b.name &&
    !(supportedPropertiesOf role).contains b.name) = true ↔ Unsupported role b := by
  unfold Unsupported
  simp only [Bool.and_eq_true, isAriaRole, List.contains_iff_mem, isAria_iff, and_assoc,
    Bool.not_eq_eq_eq_not, Bool.not_true, ← Bool.not_eq_true]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, fun h => h3 ((supports_iff _ _ h1).mpr h)⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, fun h => h3 ((supports_iff _ _ h1).mp h)⟩

/-- **a11y.supports-props.explicit**: `a11y_role_supports_aria_props` is emitted once for each plain
    attribute whose exact name is an ARIA attribute that the effective role of the element does not
    support, when the element has an attribute named `role` and its effective role is an ARIA
    role. -/
theorem supports_props_explicit : OncePerAttribute .a11y_role_supports_aria_props fun _ E b =>
    HasAttr E "role" ∧ ∃ role, EffectiveRoleIs E role ∧ Unsupported role b := by
  refine oncePerAttribute_rule .supportsPropsExplicit _ (by decide)
    (by intro r; cases r <;> simp [Rule.code]) ?_
  intro orc E b
  simp only [← has_iff_hasAttr, ← effectiveRole_iff, ← unsupported_iff]
  unfold attrHolds roleName
  cases E.has "role"
  · simp
  · cases effectiveRole E <;> simp

/-- **a11y.supports-props.implicit**: `a11y_role_supports_aria_props_implicit` is emitted once for
    each plain attribute whose exact name is an ARIA attribute that the implicit role of the element
    does not support, when the element has no attribute named `role` and has an implicit role. -/
theorem supports_props_implicit :
    OncePerAttribute .a11y_role_supports_aria_props_implicit fun _ E b =>
      ¬HasAttr E "role" ∧ ∃ role, ImplicitRoleIs E role ∧ Unsupported role b := by
  refine oncePerAttribute_rule .supportsPropsImplicit _ (by decide)
    (by intro r; cases r <;> simp [Rule.code]) ?_
  intro orc E b
  simp only [← has_iff_hasAttr, ← implicitRole_iff, ← unsupported_iff]
  unfold attrHolds roleName
  cases E.has "role"
  · cases implicitRole E <;> simp
  · simp

end SvelteStatic.Pkg92AnnexCDiagnostics01
