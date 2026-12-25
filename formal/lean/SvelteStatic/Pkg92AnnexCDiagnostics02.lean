/-
  Annex D.3 (SvelteStatic): the rules on the tokens of the `role` attribute and the rules on the
  closest element ancestor of the accessibility diagnostics (sec-a11y-role-checks, a11y.autofocus,
  a11y.figcaption-parent; package 92-annex-c-diagnostics-02).

  As in SvelteStatic/Pkg92AnnexCDiagnostics01.lean, the condition of each requirement is a
  proposition about the names and values of the source and about the tables of the clause, not a
  Boolean function of the model. `OncePerToken code P` says that the warnings which
  `elementWarnings` and `a11yCheck` (the function of the subcommand `a11y`) list with that code are
  exactly one for each token of RoleTokens, of each attribute whose lowercased name is `role`, for
  which `P` holds; `OncePerElement` is the same for the rules made once per element.
  a11y.role.effective is in SvelteStatic/Pkg92AnnexCDiagnostics02Effective.lean.
-/
import SvelteStatic.Pkg92AnnexCDiagnostics01
import SvelteStatic.A11yComplete

namespace SvelteStatic.Pkg92AnnexCDiagnostics02

open SvelteCore SvelteStatic.A11y SvelteStatic.Pkg92AnnexCDiagnostics01

/-! ## RoleTokens as a relation (sec-a11y-roletokens) -/

/-- `d` is `c` with ASCII upper alpha (U+0041 to U+005A) replaced by the corresponding lower alpha,
    32 code points higher, and any other code point unchanged (sec-a11y-roletokens step 1). -/
def AsciiLower (c d : Char) : Prop :=
  if 0x41 ≤ c.toNat ∧ c.toNat ≤ 0x5A then d.toNat = c.toNat + 32 else d = c

/-- `low` is `v` with `AsciiLower` applied to every code point (sec-a11y-roletokens step 1). -/
def AsciiLowered (v low : List Char) : Prop :=
  low.length = v.length ∧ ∀ (i : Nat) (c d : Char), v[i]? = some c → low[i]? = some d → AsciiLower c d

/-- The code points that separate tokens (sec-a11y-roletokens step 2). -/
def isSeparator (c : Char) : Bool := decide (c.toNat ∈ [0x20, 0x09, 0x0A, 0x0D, 0x0C])

/-- `ts` is RoleTokens(v) (sec-a11y-roletokens, a11y.role.tokens): the split of the lowercased
    value at every maximal run of separators (`SplitAt`, which determines the list,
    `splitAt_unique`). -/
def RoleTokensAre (v : String) (ts : List String) : Prop :=
  ∃ low, AsciiLowered v.toList low ∧ SplitAt isSeparator low (ts.map String.toList)

theorem isSeparator_eq : isSeparator = isRoleSpace := by
  funext c
  have h : ∀ d : Char, (c == d) = decide (c.toNat = d.toNat) := by
    intro d
    by_cases hd : c = d
    · simp [hd]
    · have : ¬c.toNat = d.toNat := fun h' => hd (Char.toNat_inj.mp h')
      simp [hd, this]
  unfold isSeparator isRoleSpace
  simp only [h, List.mem_cons, List.not_mem_nil, or_false]
  rw [show (' ' : Char).toNat = 0x20 from rfl, show ('\t' : Char).toNat = 0x09 from rfl,
    show ('\n' : Char).toNat = 0x0A from rfl, show ('\r' : Char).toNat = 0x0D from rfl]
  rw [show (c.toNat == 0x0C) = decide (c.toNat = 0x0C) from rfl]
  simp only [Bool.decide_or, Bool.or_assoc]

theorem asciiLower_iff (c d : Char) : AsciiLower c d ↔ d = asciiLowerChar c := by
  unfold AsciiLower asciiLowerChar
  have e : ((decide ('A' ≤ c) && decide (c ≤ 'Z')) = true) ↔ (0x41 ≤ c.toNat ∧ c.toNat ≤ 0x5A) := by
    rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff]
    exact Iff.rfl
  split
  · rename_i h
    rw [ite_eq_left (e.mpr h), ← Char.toNat_inj, toNat_ofNat_valid]
    exact Or.inl (by omega)
  · rename_i h
    rw [ite_eq_right (fun h' => h (e.mp h'))]

theorem asciiLowered_iff (v low : List Char) : AsciiLowered v low ↔ low = v.map asciiLowerChar := by
  unfold AsciiLowered
  simp only [asciiLower_iff]
  constructor
  · rintro ⟨hl, h⟩
    apply List.ext_getElem? ; intro i
    rw [List.getElem?_map]
    by_cases hi : i < v.length
    · rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by omega : i < low.length)]
      exact congrArg some (h i _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem (by omega)))
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]; rfl
  · rintro rfl
    refine ⟨by simp, ?_⟩
    intro i c d h1 h2
    rw [List.getElem?_map, h1] at h2
    exact (Option.some.inj h2).symm

/-- `roleTokens` computes RoleTokens (sec-a11y-roletokens). -/
theorem roleTokens_iff (v : String) (ts : List String) : roleTokens v = ts ↔ RoleTokensAre v ts := by
  unfold RoleTokensAre
  simp only [asciiLowered_iff, exists_eq_left, isSeparator_eq]
  exact roleTokens_spec v ts

/-- a11y.role.tokens, "only ASCII upper-case letters are lowercased" and "only ASCII white space
    separates tokens": a value without these code points is its own only token, whatever else it
    contains. So `lin\u{212A}` is not `link`, and U+00A0 does not separate tokens. -/
theorem roleTokens_other (v : String)
    (h : ∀ c ∈ v.toList, ¬(0x41 ≤ c.toNat ∧ c.toNat ≤ 0x5A) ∧
      c.toNat ∉ [0x20, 0x09, 0x0A, 0x0D, 0x0C]) (ts : List String) :
    RoleTokensAre v ts ↔ ts = [v] := by
  have : RoleTokensAre v [v] := by
    refine ⟨v.toList, ⟨rfl, ?_⟩, ?_⟩
    · intro i c d h1 h2
      rw [h1] at h2; cases h2
      have := (h c (List.mem_of_getElem? h1)).1
      simp only [AsciiLower, ite_eq_right this]
    · exact .last fun c hc => by simpa [isSeparator] using (h c hc).2
  constructor
  · intro h'; rw [← roleTokens_iff] at h' this; rw [← h', this]
  · rintro rfl; exact this

/-- `ts` are the tokens of the attribute `a` that are checked (sec-a11y-role-checks): RoleTokens of
    its static text when its lowercased name is `role`, and none for another name, a dynamic value
    or no value. -/
def AttrTokens (orc : JsText) (a : Attribute) (ts : List String) : Prop :=
  (orc.toLowerCase a.name = "role" ∧ ∃ v, StaticText a v ∧ RoleTokensAre v ts) ∨
  (¬(orc.toLowerCase a.name = "role" ∧ ∃ v, StaticText a v) ∧ ts = [])

/-- `t` is the `j`-th token of the `i`-th plain attribute of the element (sec-a11y-role-checks). -/
def TokenAt (orc : JsText) (E : Elem) (i j : Nat) (t : String) : Prop :=
  ∃ a ts, E.plain[i]? = some a ∧ AttrTokens orc a ts ∧ ts[j]? = some t

theorem attrTokens_iff (orc : JsText) (a : Attribute) (ts : List String) :
    AttrTokens orc a ts ↔ ts = tokensOf orc a := by
  unfold AttrTokens tokensOf
  simp only [← staticValue_str, ← roleTokens_iff, beq_iff_eq]
  by_cases h : orc.toLowerCase a.name = "role"
  · simp only [h, true_and, ite_true]
    cases staticValue (some a) with
    | str v => simp [eq_comm]
    | _ => simp
  · simp [h]

theorem tokenAt_iff (orc : JsText) (E : Elem) (i j : Nat) (t : String) :
    TokenAt orc E i j t ↔ ∃ a, E.plain[i]? = some a ∧ (tokensOf orc a)[j]? = some t := by
  simp [TokenAt, attrTokens_iff]

/-! ## Handlers, disabled and hidden elements, interactivity, semantic role elements -/

/-- `h` is a handler name of the element (sec-a11y-attribute-model, a11y.attr.handlers): `on` and
    `h` is the name of an event attribute, or `h` is the name of an `on:` directive. -/
def HandlerName (E : Elem) (h : String) : Prop :=
  (∃ a, AttrItem.attribute a ∈ E.e.attributes ∧ Ctx.isEventAttribute a = true ∧ a.name = "on" ++ h) ∨
  (∃ d, AttrItem.directive d ∈ E.e.attributes ∧ d.kind = .on ∧ d.name = h)

/-- HasDisabledAttribute(E) (sec-a11y-hasdisabled). -/
def Disabled (E : Elem) : Prop :=
  (∃ a, E.attr "disabled" = some a ∧ (NoValue a ∨ ∃ s, StaticText a s ∧ s ≠ "")) ∨
  (∃ a, E.attr "aria-disabled" = some a ∧ StaticText a "true")

/-- IsHiddenFromScreenReader(E) (sec-a11y-ishidden): an attribute named `aria-hidden` with the
    static text `true`, or without a static text (no value, or a dynamic value). -/
def Hidden (E : Elem) : Prop :=
  ∃ a, E.attr "aria-hidden" = some a ∧ (StaticText a "true" ∨ ∀ s, ¬StaticText a s)

/-- ElementInteractivity(E) is *non-interactive* (sec-a11y-interactivity step 2). -/
def NonInteractive (E : Elem) : Prop :=
  ¬Interactive E ∧
  ((E.tag = "section" ∧ (HasAttr E "aria-label" ∨ HasAttr E "aria-labelledby")) ∨
    E.tag ∈ nonInteractiveElements)

/-- ElementInteractivity(E) is *static* (sec-a11y-interactivity step 3). -/
def Static (E : Elem) : Prop := ¬Interactive E ∧ ¬NonInteractive E

/-- IsSemanticRoleElement(role, E) (sec-a11y-semantic-role-elements): a row of the table has the
    tag name, lists the role, and its condition, if any, is the static text of the attribute. -/
def SemanticRole (role : String) (E : Elem) : Prop :=
  ¬IsDynamicElement E ∧ ∃ cond roles, (E.tag, cond, roles) ∈ semanticRoleRows ∧ role ∈ roles ∧
    ∀ n v, cond = some (n, v) → ∃ a, E.attr n = some a ∧ StaticText a v

/-- `p` is a required property of `role` (sec-a11y-required-properties). -/
def Requires (role p : String) : Prop := ∃ ps, (role, ps) ∈ requiredProperties ∧ p ∈ ps

theorem ofList_drop2 (s h : String) (hs : s.startsWith "on" = true) :
    dropChars s 2 = h ↔ s = "on" ++ h := by
  rw [String.startsWith_string_iff] at hs
  obtain ⟨t, ht⟩ := hs
  unfold dropChars
  rw [← String.toList_inj, ← String.toList_inj, String.toList_append, ← ht]
  simp

theorem mem_handlers (E : Elem) (h : String) : h ∈ E.handlers ↔ HandlerName E h := by
  simp only [Elem.handlers, List.mem_filterMap, HandlerName]
  constructor
  · rintro ⟨i, hi, h'⟩
    cases i with
    | «attribute» a =>
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h'
      refine .inl ⟨a, hi, h'.1, (ofList_drop2 _ _ ?_).mp h'.2⟩
      have := h'.1
      simp only [Ctx.isEventAttribute, Bool.and_eq_true] at this
      exact this.1
    | directive d =>
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h'
      refine .inr ⟨d, hi, ?_, h'.2⟩
      have := h'.1
      generalize d.kind = k at this ⊢
      cases k <;> first | rfl | exact absurd this (by decide)
    | _ => simp at h'
  · rintro (⟨a, hi, he, hn⟩ | ⟨d, hi, hk, hn⟩)
    · refine ⟨_, hi, ?_⟩
      have := he
      simp only [Ctx.isEventAttribute, Bool.and_eq_true] at this
      simp [he, (ofList_drop2 _ _ this.1).mpr hn]
    · refine ⟨_, hi, ?_⟩
      have : (d.kind == DirectiveKind.on) = true := by rw [hk]; rfl
      simp [this, hn]

theorem handles_iff (E : Elem) (hs : List String) :
    E.handles hs = true ↔ ∃ h ∈ hs, HandlerName E h := by
  simp only [Elem.handles, List.any_eq_true, List.contains_iff_mem, mem_handlers]
  exact ⟨fun ⟨h, a, b⟩ => ⟨h, b, a⟩, fun ⟨h, a, b⟩ => ⟨h, b, a⟩⟩

theorem disabled_iff (E : Elem) : hasDisabled E = true ↔ Disabled E := by
  unfold hasDisabled Disabled Elem.sv
  rw [Bool.or_eq_true]
  apply or_congr
  · cases E.attr "disabled" with
    | none => simp [staticValue]
    | some a =>
      simp only [Option.some.injEq, exists_eq_left', ← staticValue_boolean, ← staticValue_str]
      cases staticValue (some a) <;> simp
  · cases E.attr "aria-disabled" with
    | none => simp [staticValue]
    | some a => simp [← staticValue_str]

theorem has_iff_attr (E : Elem) (n : String) : E.has n = true ↔ ∃ a, E.attr n = some a := by
  rw [← Option.isSome_iff_exists]
  simp [Elem.has, Elem.attr, List.any_eq_true]

theorem hidden_iff (E : Elem) : isHidden E = true ↔ Hidden E := by
  unfold isHidden Hidden Elem.sv
  have h := has_iff_attr E "aria-hidden"
  cases ha : E.attr "aria-hidden" with
  | none => rw [ha] at h; simp at h; simp [h]
  | some a =>
    rw [ha] at h; simp at h
    simp only [h, Option.some.injEq, exists_eq_left', ← staticValue_str]
    cases staticValue (some a) <;> simp

theorem nonInteractive_iff (E : Elem) : interactivity E = .nonInteractive ↔ NonInteractive E := by
  unfold NonInteractive
  rw [← interactive_iff, ← has_iff_hasAttr, ← has_iff_hasAttr]
  unfold interactivity
  split
  · simp
  · split
    · rename_i h
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
      simp [h]
    · rename_i h
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
      simp [h]

theorem static_iff (E : Elem) : interactivity E = .static ↔ Static E := by
  unfold Static
  rw [← interactive_iff, ← nonInteractive_iff]
  cases interactivity E <;> simp

theorem semanticRole_iff (role : String) (E : Elem) :
    isSemanticRoleElement role E = true ↔ SemanticRole role E := by
  unfold isSemanticRoleElement SemanticRole
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, dynamic_false_iff,
    List.any_eq_true, Prod.exists]
  apply and_congr_right; intro _
  have key : ∀ n v, (E.sv n == .str v) = true ↔ ∃ a, E.attr n = some a ∧ StaticText a v := by
    intro n v
    unfold Elem.sv
    cases E.attr n with
    | none => simp [staticValue]
    | some a => simp [← staticValue_str]
  constructor
  · rintro ⟨t, cond, roles, hm, h⟩
    simp only [beq_iff_eq, List.contains_iff_mem] at h
    obtain ⟨⟨rfl, hr⟩, hc⟩ := h
    refine ⟨cond, roles, hm, hr, ?_⟩
    rintro n v rfl
    exact (key n v).mp hc
  · rintro ⟨cond, roles, hm, hr, hc⟩
    refine ⟨_, cond, roles, hm, ?_⟩
    simp only [beq_iff_eq, List.contains_iff_mem]
    refine ⟨⟨trivial, hr⟩, ?_⟩
    cases cond with
    | none => rfl
    | some x => exact (key x.1 x.2).mpr (hc _ _ rfl)

theorem requires_iff (role p : String) : p ∈ requiredPropertiesOf role ↔ Requires role p := by
  have k : (requiredProperties.map (·.1)).Nodup := by decide +kernel
  unfold requiredPropertiesOf Requires
  simp only [← lookup_key _ k]
  cases requiredProperties.lookup role <;> simp

/-- sec-a11y-required-properties: only ARIA roles have required properties. -/
theorem requires_aria (role p : String) (h : Requires role p) : role ∈ ariaRoles := by
  obtain ⟨ps, h, _⟩ := h
  have : ∀ x ∈ requiredProperties, x.1 ∈ ariaRoles := by decide +kernel
  exact this _ h

/-! ## The closest element ancestor (sec-a11y-closestancestor) -/

/-- The enclosing construct is a `svelte:element`. -/
def DynAnc (a : Anc) : Prop := ∃ n attrs, a = .element (.special .element) n attrs

/-- The construct has an attribute named `n`. -/
def AncNamed (a : Anc) (n : String) : Prop := ∃ f m attrs, a = .element f m attrs ∧ n ∈ attrs

/-- The construct is `svelte:head`. -/
def HeadAnc (a : Anc) : Prop := ∃ m attrs, a = .element (.special .head) m attrs

/-- The construct is a component. -/
def CompAnc (a : Anc) : Prop := ∃ m attrs, a = .element .component m attrs

/-- `R a rest n` says that the construct `a`, whose own ancestors are `rest` (nearest first), is a
    regular element with tag name `n`, by ClassifyElement (sec-classifyelement) for the ancestors
    too: an element of the syntax that is neither
    - the `title` element of `svelte:head` (step 3: the nearest ancestor that is a regular element,
      a component or `svelte:head` is `svelte:head`), nor
    - a legacy `slot` element (step 4: no ancestor is a regular element with an attribute named
      `shadowrootmode`).
    The clause defines `R` for `a` from `R` for the ancestors of `a`: a `slot` or `title` ancestor
    is a regular element only by its own ancestors. `regularAnc_classify` and `regularAnc_unique`:
    exactly one relation satisfies it. -/
def Classifies (R : Anc → List Anc → String → Prop) : Prop :=
  ∀ a rest n, R a rest n ↔ (∃ attrs, a = .element .regular n attrs) ∧
    ¬(n = "slot" ∧ ¬∃ pre b post m, rest = pre ++ b :: post ∧ R b post m ∧
        AncNamed b "shadowrootmode") ∧
    ¬(n = "title" ∧ ∃ pre h post, rest = pre ++ h :: post ∧ HeadAnc h ∧
        ∀ p b q, pre = p ++ b :: q → (∀ m, ¬R b (q ++ h :: post) m) ∧ ¬CompAnc b ∧ ¬HeadAnc b)

/-- The relation that `Classifies` determines (`regularAnc_classify`, `regularAnc_unique`). -/
def RegularAnc (a : Anc) (rest : List Anc) (n : String) : Prop :=
  (∃ attrs, a = .element .regular n attrs) ∧
  ¬(n = "slot" ∧ (Ctx.enclosing rest).1 = false) ∧ ¬(n = "title" ∧ (Ctx.enclosing rest).2 = true)

/-- `RegularAnc` for a regular element of the syntax, as the model tests it. -/
theorem regularAnc_elem (n m : String) (attrs : List String) (rest : List Anc) :
    RegularAnc (.element .regular n attrs) rest m ↔ m = n ∧
      (n == "slot" && !(Ctx.enclosing rest).1 || n == "title" && (Ctx.enclosing rest).2) = false := by
  unfold RegularAnc
  constructor
  · rintro ⟨⟨_, e⟩, h1, h2⟩
    cases e
    refine ⟨rfl, ?_⟩
    rw [← Bool.not_eq_true]
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true]
    exact fun h => h.elim h1 h2
  · rintro ⟨rfl, h⟩
    rw [← Bool.not_eq_true] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true,
      not_or] at h
    exact ⟨⟨_, rfl⟩, h⟩

theorem shadow_cons (x : Anc) (rest : List Anc) : (Ctx.enclosing (x :: rest)).1 = true ↔
    (∃ m, RegularAnc x rest m ∧ AncNamed x "shadowrootmode") ∨ (Ctx.enclosing rest).1 = true := by
  have no : ∀ {f n attrs}, f ≠ ElementForm.regular → ∀ m, ¬RegularAnc (.element f n attrs) rest m := by
    rintro f n attrs hf m ⟨⟨_, e⟩, _⟩; cases e; exact hf rfl
  cases x with
  | block k =>
    refine ⟨.inr, ?_⟩
    rintro (⟨m, ⟨⟨_, e⟩, _⟩, _⟩ | h)
    · cases e
    · exact h
  | element f n attrs =>
    simp only [Ctx.enclosing]
    by_cases hf : f = .regular
    · subst hf
      simp only [regularAnc_elem, show (ElementForm.regular == ElementForm.regular) = true from rfl,
        ite_true]
      have hn : AncNamed (.element .regular n attrs) "shadowrootmode" ↔ "shadowrootmode" ∈ attrs :=
        ⟨fun ⟨_, _, _, e, h⟩ => by cases e; exact h, fun h => ⟨_, _, _, rfl, h⟩⟩
      rw [hn]
      split
      · rename_i h; simp [h]
      · rename_i h; simp [h]
    · have hb : (f == ElementForm.regular) = false := by
        cases f <;> first | rfl | exact absurd rfl hf
      simp only [hb, no hf, false_and, exists_false, false_or]
      split
      · rename_i h; cases h
      · split
        · exact Iff.rfl
        · split <;> exact Iff.rfl

theorem head_cons (x : Anc) (rest : List Anc) : (Ctx.enclosing (x :: rest)).2 = true ↔
    HeadAnc x ∨ ((∀ m, ¬RegularAnc x rest m) ∧ ¬CompAnc x ∧ (Ctx.enclosing rest).2 = true) := by
  cases x with
  | block k =>
    simp [Ctx.enclosing, HeadAnc, CompAnc, RegularAnc]
  | element f n attrs =>
    by_cases hf : f = .regular
    · subst hf
      simp only [Ctx.enclosing]
      simp only [regularAnc_elem, show (ElementForm.regular == ElementForm.regular) = true from rfl,
        ite_true]
      split
      · rename_i h; simp [h, HeadAnc, CompAnc]
      · rename_i h; simp [h, HeadAnc, CompAnc]
    · have no : ∀ m, ¬RegularAnc (.element f n attrs) rest m := by
        rintro m ⟨⟨_, e⟩, _⟩; cases e; exact hf rfl
      cases f with
      | regular => exact absurd rfl hf
      | component =>
        simp [Ctx.enclosing, HeadAnc, CompAnc, show (ElementForm.component == ElementForm.regular) = false from rfl,
          show (ElementForm.component == ElementForm.component) = true from rfl]
      | options =>
        have h1 : (ElementForm.options == ElementForm.regular) = false := rfl
        have h2 : (ElementForm.options == ElementForm.component) = false := rfl
        have h3 : (ElementForm.options == ElementForm.special .head) = false := rfl
        simp [Ctx.enclosing, HeadAnc, CompAnc, no, h1, h2, h3]
      | special k =>
        have h1 : (ElementForm.special k == ElementForm.regular) = false := by cases k <;> rfl
        have h2 : (ElementForm.special k == ElementForm.component) = false := by cases k <;> rfl
        cases k <;> simp [Ctx.enclosing, HeadAnc, CompAnc, no, h1, h2] <;> rfl

theorem shadow_iff (rest : List Anc) : (Ctx.enclosing rest).1 = true ↔
    ∃ pre b post m, rest = pre ++ b :: post ∧ RegularAnc b post m ∧ AncNamed b "shadowrootmode" := by
  induction rest with
  | nil => simp [Ctx.enclosing]
  | cons x rest ih =>
    rw [shadow_cons, ih]
    constructor
    · rintro (⟨m, h⟩ | ⟨pre, b, post, m, rfl, h⟩)
      · exact ⟨[], x, rest, m, rfl, h⟩
      · exact ⟨x :: pre, b, post, m, rfl, h⟩
    · rintro ⟨pre, b, post, m, e, h⟩
      cases pre with
      | nil => cases e; exact .inl ⟨m, h⟩
      | cons y pre => cases e; exact .inr ⟨pre, b, post, m, rfl, h⟩

theorem head_iff (rest : List Anc) : (Ctx.enclosing rest).2 = true ↔
    ∃ pre h post, rest = pre ++ h :: post ∧ HeadAnc h ∧ ∀ p b q, pre = p ++ b :: q →
      (∀ m, ¬RegularAnc b (q ++ h :: post) m) ∧ ¬CompAnc b ∧ ¬HeadAnc b := by
  classical
  induction rest with
  | nil => simp [Ctx.enclosing]
  | cons x rest ih =>
    rw [head_cons]
    constructor
    · intro hx
      by_cases hh : HeadAnc x
      · exact ⟨[], x, rest, rfl, hh, by simp⟩
      · obtain ⟨h1, h2, h3⟩ := hx.resolve_left hh
        obtain ⟨pre, h, post, rfl, hd, hp⟩ := ih.mp h3
        refine ⟨x :: pre, h, post, rfl, hd, ?_⟩
        intro p b q e
        cases p with
        | nil => cases e; exact ⟨h1, h2, hh⟩
        | cons y p => cases e; exact hp p b q rfl
    · rintro ⟨pre, h, post, e, hd, hp⟩
      cases pre with
      | nil => cases e; exact .inl hd
      | cons y pre =>
        cases e
        have := hp [] x pre rfl
        exact .inr ⟨this.1, this.2.1, ih.mpr ⟨pre, h, post, rfl, hd,
          fun p b q e => hp (x :: p) b q (by rw [e]; rfl)⟩⟩

/-- `RegularAnc` satisfies ClassifyElement (sec-classifyelement). -/
theorem regularAnc_classify : Classifies RegularAnc := by
  intro a rest n
  rw [← shadow_iff, ← head_iff, Bool.not_eq_true]
  exact Iff.rfl

/-- ClassifyElement (sec-classifyelement) determines which ancestors are regular elements. -/
theorem regularAnc_unique {R : Anc → List Anc → String → Prop} (h : Classifies R) :
    ∀ a rest n, R a rest n ↔ RegularAnc a rest n := by
  have key : ∀ k rest, rest.length ≤ k → ∀ a n, R a rest n ↔ RegularAnc a rest n := by
    intro k
    induction k with
    | zero =>
      intro rest hk a n
      rw [h, regularAnc_classify]
      cases rest with
      | nil => simp
      | cons _ _ => simp at hk
    | succ k ih =>
      intro rest hk a n
      rw [h, regularAnc_classify]
      refine and_congr_right fun _ => and_congr ?_ ?_
      · refine not_congr (and_congr_right fun _ => not_congr ?_)
        refine exists_congr fun pre => exists_congr fun b => exists_congr fun post =>
          exists_congr fun m => and_congr_right fun e => ?_
        rw [ih post (by rw [e] at hk; simp at hk; omega)]
      · refine not_congr (and_congr_right fun _ => ?_)
        refine exists_congr fun pre => exists_congr fun d => exists_congr fun post =>
          and_congr_right fun e => and_congr_right fun _ => ?_
        refine forall_congr' fun p => forall_congr' fun b => forall_congr' fun q =>
          imp_congr_right fun e' => and_congr_left fun _ => forall_congr' fun m => not_congr ?_
        exact ih _ (by rw [e, e'] at hk; simp at hk ⊢; omega) _ _
  exact fun a rest => key _ rest (Nat.le_refl _) a

/-- `a` is the closest element ancestor among `anc` (nearest first), and `rest` are its ancestors:
    `a` is a `svelte:element` or a regular element, and every nearer ancestor is neither
    ("Ancestors that are not elements ... are skipped", sec-a11y-closestancestor). -/
def ClosestElement (anc : List Anc) (a : Anc) (rest : List Anc) : Prop :=
  ∃ pre, anc = pre ++ a :: rest ∧ (DynAnc a ∨ ∃ n, RegularAnc a rest n) ∧
    ∀ p b q, pre = p ++ b :: q → ¬DynAnc b ∧ ∀ n, ¬RegularAnc b (q ++ a :: rest) n

/-- ClosestElementAncestorIn(E, names) (sec-a11y-closestancestor): the element has a closest
    element ancestor, and it is a `svelte:element` or its tag name is in `names`. -/
def AncestorIn (E : Elem) (names : List String) : Prop :=
  ∃ a rest, ClosestElement E.anc a rest ∧ (DynAnc a ∨ ∃ n ∈ names, RegularAnc a rest n)

/-- The closest element ancestor is unique (sec-a11y-closestancestor): the rules look at one
    ancestor only. -/
theorem closestElement_unique {anc : List Anc} {a a' : Anc} {rest rest' : List Anc}
    (h : ClosestElement anc a rest) (h' : ClosestElement anc a' rest') : a = a' ∧ rest = rest' := by
  obtain ⟨pre, h1, h2, h3⟩ := h
  obtain ⟨pre', h1', h2', h3'⟩ := h'
  rw [h1] at h1'
  rcases List.append_eq_append_iff.mp h1' with ⟨m, e1, e2⟩ | ⟨m, e1, e2⟩
  · cases m with
    | nil => simp at e2; exact e2
    | cons b m =>
      simp only [List.cons_append, List.cons.injEq] at e2
      obtain ⟨rfl, rfl⟩ := e2
      have := h3' pre a m e1
      rcases h2 with h2 | ⟨n, h2⟩
      · exact absurd h2 this.1
      · exact absurd h2 (this.2 n)
  · cases m with
    | nil => simp at e2; exact ⟨e2.1.symm, e2.2.symm⟩
    | cons b m =>
      simp only [List.cons_append, List.cons.injEq] at e2
      obtain ⟨rfl, rfl⟩ := e2
      have := h3 pre' a' m e1
      rcases h2' with h2 | ⟨n, h2⟩
      · exact absurd h2 this.1
      · exact absurd h2 (this.2 n)

theorem closest_nil (a : Anc) (rest : List Anc) : ¬ClosestElement [] a rest := by
  rintro ⟨pre, h, _⟩; simp at h

/-- An element at the head is the closest one. -/
theorem closest_here (a : Anc) (anc : List Anc) (h : DynAnc a ∨ ∃ n, RegularAnc a anc n) :
    ClosestElement (a :: anc) a anc := ⟨[], rfl, h, by simp⟩

/-- Another construct at the head is skipped. -/
theorem closest_skip (b : Anc) (anc : List Anc) (h1 : ¬DynAnc b) (h2 : ∀ n, ¬RegularAnc b anc n)
    (a : Anc) (rest : List Anc) :
    ClosestElement (b :: anc) a rest ↔ ClosestElement anc a rest := by
  constructor
  · rintro ⟨pre, h, ha, hp⟩
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rcases ha with ha | ⟨n, ha⟩
      · exact absurd ha h1
      · exact absurd ha (h2 n)
    | cons c pre =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨pre, rfl, ha, fun p x q e => hp (b :: p) x q (by simp [e])⟩
  · rintro ⟨pre, rfl, ha, hp⟩
    refine ⟨b :: pre, rfl, ha, ?_⟩
    intro p x q e
    cases p with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨h1, h2⟩
    | cons c p =>
      simp only [List.cons_append, List.cons.injEq] at e
      exact hp p x q e.2

theorem closestGo_iff (names : List String) (anc : List Anc) : closestGo names anc = true ↔
    ∃ a rest, ClosestElement anc a rest ∧ (DynAnc a ∨ ∃ n ∈ names, RegularAnc a rest n) := by
  induction anc with
  | nil => simp [closestGo, closest_nil]
  | cons b anc ih =>
    have skip : ¬DynAnc b → (∀ n, ¬RegularAnc b anc n) → (closestGo names anc = true ↔
        ∃ a rest, ClosestElement (b :: anc) a rest ∧
          (DynAnc a ∨ ∃ n ∈ names, RegularAnc a rest n)) := by
      intro h1 h2; simp only [closest_skip b anc h1 h2]; exact ih
    unfold closestGo
    split
    · simp_all
    · rename_i n attrs rest e
      cases e
      exact iff_of_true rfl ⟨_, _, closest_here _ _ (.inl ⟨_, _, rfl⟩), .inl ⟨_, _, rfl⟩⟩
    · rename_i n attrs rest e
      cases e
      have hd : ¬DynAnc (.element .regular n attrs) := by rintro ⟨_, _, h⟩; cases h
      have hs : (Ctx.isSlotElement anc ⟨.regular, n, default, [], [], .endTag, default⟩ ||
          Ctx.isTitleElement anc ⟨.regular, n, default, [], [], .endTag, default⟩) =
          (n == "slot" && !(Ctx.enclosing anc).1 || n == "title" && (Ctx.enclosing anc).2) := rfl
      rw [hs]
      split
      · rename_i h
        apply skip hd
        intro m hm
        rw [regularAnc_elem, h] at hm
        exact absurd hm.2 (by decide)
      · rename_i h
        have hr : RegularAnc (.element .regular n attrs) anc n :=
          (regularAnc_elem ..).mpr ⟨rfl, Bool.eq_false_iff.mpr h⟩
        rw [List.contains_iff_mem]
        constructor
        · intro hn; exact ⟨_, _, closest_here _ _ (.inr ⟨_, hr⟩), .inr ⟨n, hn, hr⟩⟩
        · rintro ⟨a, r, hc, hh⟩
          obtain ⟨rfl, rfl⟩ := closestElement_unique hc (closest_here _ _ (.inr ⟨_, hr⟩))
          rcases hh with hh | ⟨m, hm, ⟨_, e⟩, _⟩
          · exact absurd hh hd
          · cases e; exact hm
    · rename_i x rest h1 h2 e
      cases e
      apply skip
      · rintro ⟨n, attrs, rfl⟩; exact h1 _ _ rfl
      · rintro n ⟨⟨attrs, rfl⟩, _⟩; exact h2 _ _ rfl

/-- ClosestElementAncestorIn (sec-a11y-closestancestor). -/
theorem closestAncestorIn_iff (E : Elem) (names : List String) :
    closestAncestorIn E names = true ↔ AncestorIn E names := closestGo_iff names E.anc

theorem closestAncestorIn_false_iff (E : Elem) (names : List String) :
    closestAncestorIn E names = false ↔ ¬AncestorIn E names := by
  rw [← closestAncestorIn_iff]; simp

/-! ## Once per token (sec-a11y-role-checks) -/

open Classical in
/-- "Each can emit one warning per token, so a repeated token, or two tokens that both meet a
    condition, cause the code to be emitted once per token" (sec-a11y-role-checks), for the code
    `code` with the condition `P` on a checked element and a token. For every oracle:
    1. the checks of an element emit the code only at a token of RoleTokens for which `P` holds;
    2. they emit it at each such token;
    3. they emit it as many times as there are such tokens, repeated ones included (`T a` are the
       tokens of the attribute `a`; `AttrTokens` determines them);
    4. `a11yCheck` (the subcommand `a11y`) reports it for a component, for all compile options that
       do not name a renderer module (a11y.scope.custom-renderer), as many times as the checked
       elements whose `svelte-ignore` comments do not ignore it (a11y.ignore) have such tokens. -/
def OncePerToken (code : A11yCode) (P : Elem → String → Prop) : Prop :=
  (∀ orc E r s, r.code = code → (r, s) ∈ elementWarnings orc E →
      ∃ i j t, s = .token i j ∧ TokenAt orc E i j t ∧ P E t) ∧
  (∀ orc E i j t, TokenAt orc E i j t → P E t →
      ∃ r, r.code = code ∧ (r, .token i j) ∈ elementWarnings orc E) ∧
  (∀ orc (T : Attribute → List String), (∀ a, AttrTokens orc a (T a)) →
    (∀ E, (elementWarnings orc E).countP (fun w => w.1.code = code) =
      (E.plain.map (fun a => (T a).countP (fun t => P E t))).sum) ∧
    (∀ syn st o opt c, (∀ m, rendererModule syn opt c ≠ .module m) →
      (a11yCheck syn st o orc opt c).countP (fun d => d.code = code) =
        ((checkedElements c).map (fun x =>
          if ignored (determineMode syn st o c == .runes) x.ignores code then 0
          else (x.elem.plain.map (fun a => (T a).countP (fun t => P x.elem t))).sum)).sum))

/-- The number of warnings with a code that `a11yCheck` reports, from the number for each checked
    element (a11y.ignore, a11y.scope.custom-renderer). -/
theorem a11yCheck_count (code : A11yCode) (syn : JsSyntax) (st : JsStatic) (o : CheckOptions)
    (orc : JsText) (opt : RendererOption) (c : Component)
    (hren : ∀ m, rendererModule syn opt c ≠ .module m) :
    (a11yCheck syn st o orc opt c).countP (fun d => decide (d.code = code)) =
      ((checkedElements c).map (fun x =>
        if ignored (determineMode syn st o c == .runes) x.ignores code then 0
        else (elementWarnings orc x.elem).countP (fun w => decide (w.1.code = code)))).sum := by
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
      rw [List.filterMap_map, List.countP_filterMap]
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

/-- The general form of the requirements of sec-a11y-role-checks: a code whose rules are all
    per-token rules, of which at most one holds for a token, is emitted once for each token for
    which one of them holds. -/
theorem oncePerToken (code : A11yCode) (P : Elem → String → Prop)
    (h1 : ∀ r : Rule, r.code = code → r ∈ tokenRules)
    (h2 : ∀ E t r r', r.code = code → r'.code = code → tokenHolds E r t = true →
      tokenHolds E r' t = true → r = r')
    (h3 : ∀ E t, P E t ↔ ∃ r : Rule, r.code = code ∧ tokenHolds E r t = true) :
    OncePerToken code P := by
  classical
  have hA : ∀ r ∈ attrRules, r.code ≠ code := by
    intro r hr hc
    have : ∀ r ∈ attrRules, r ∉ tokenRules := by decide
    exact this r hr (h1 r hc)
  have hE : ∀ r ∈ elementRules, r.code ≠ code := by
    intro r hr hc
    have : ∀ r ∈ elementRules, r ∉ tokenRules := by decide
    exact this r hr (h1 r hc)
  have hcount : ∀ orc E, (elementWarnings orc E).countP (fun w => decide (w.1.code = code)) =
      (E.plain.map (fun a => (tokensOf orc a).countP
        (fun t => @decide (P E t) (Classical.propDecidable _)))).sum := by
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
    rw [e0, Nat.add_zero]
    conv => rhs; rw [show E.plain = E.plain.zipIdx.map Prod.fst by rw [List.zipIdx_map_fst], List.map_map]
    congr 1
    apply List.map_congr_left
    rintro ⟨a, i⟩ _
    simp only [Function.comp_apply, List.countP_append]
    have a0 : (attrRules.filterMap (fun r => if attrHolds orc E r a then
        some (r, Site.attr i) else none)).countP (fun w => decide (w.1.code = code)) = 0 := by
      rw [List.countP_eq_zero]
      rintro ⟨r, s⟩ hw
      simp only [List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq,
        Prod.mk.injEq] at hw
      obtain ⟨r', hr', _, rfl, rfl⟩ := hw
      simpa using hA r' hr'
    rw [a0, Nat.zero_add, List.countP_flatMap, ← sum_map_ite]
    conv => rhs; rw [show tokensOf orc a = (tokensOf orc a).zipIdx.map Prod.fst by
      rw [List.zipIdx_map_fst], List.map_map]
    congr 1
    apply List.map_congr_left
    rintro ⟨t, j⟩ _
    simp only [Function.comp_apply, List.countP_filterMap]
    rw [countP_unique tokenRules (by decide) _ ?_ (P E t)]
    · simp
    · rw [h3]
      constructor
      · rintro ⟨r, hc, hh⟩; exact ⟨r, h1 r hc, by simp [hh, hc]⟩
      · rintro ⟨r, _, hh⟩
        cases hr : tokenHolds E r t <;> simp_all
        exact ⟨r, hh, hr⟩
    · intro r _ r' _ hh hh'
      cases hr : tokenHolds E r t <;> cases hr' : tokenHolds E r' t <;> simp_all
      exact h2 E t r r' hh hh' hr hr'
  refine ⟨?_, ?_, ?_⟩
  · intro orc E r s hc h
    rw [mem_elementWarnings] at h
    cases h with
    | attr hr => exact absurd hc (hA r hr)
    | token _ ha ht hh =>
      exact ⟨_, _, _, rfl, (tokenAt_iff ..).mpr ⟨_, ha, ht⟩, (h3 E _).mpr ⟨r, hc, hh⟩⟩
    | element hr => exact absurd hc (hE r hr)
  · intro orc E i j t ht hP
    obtain ⟨a, ha, ht⟩ := (tokenAt_iff ..).mp ht
    obtain ⟨r, hc, hh⟩ := (h3 E t).mp hP
    exact ⟨r, hc, (mem_elementWarnings ..).mpr (.token (h1 r hc) ha ht hh)⟩
  · intro orc T hT
    have hT : T = tokensOf orc := funext fun a => (attrTokens_iff ..).mp (hT a)
    subst hT
    refine ⟨hcount orc, ?_⟩
    intro syn st o opt c hren
    rw [a11yCheck_count code syn st o orc opt c hren]
    simp only [hcount]

/-- `oncePerToken` for a code of one rule. -/
theorem oncePerToken_rule (r : Rule) (P : Elem → String → Prop) (h1 : r ∈ tokenRules)
    (h2 : ∀ r' : Rule, r'.code = r.code → r' = r)
    (h3 : ∀ E t, tokenHolds E r t = true ↔ P E t) : OncePerToken r.code P := by
  refine oncePerToken _ _ (fun r' h => h2 r' h ▸ h1) ?_ ?_
  · intro _ _ r' r'' h h' _ _; rw [h2 r' h, h2 r'' h']
  · intro E t
    rw [← h3]
    exact ⟨fun h => ⟨r, rfl, h⟩, fun ⟨r', h, h'⟩ => h2 r' h ▸ h'⟩

/-! ## The conditions of sec-a11y-role-checks -/

/-- a11y.no-abstract-role: the token is not empty and is an abstract role. -/
def AbstractToken (t : String) : Prop := t ≠ "" ∧ t ∈ abstractRoles

/-- a11y.unknown-role: "otherwise", the token is not empty and is not an ARIA role. -/
def UnknownToken (t : String) : Prop := ¬AbstractToken t ∧ t ≠ "" ∧ t ∉ ariaRoles

/-- a11y.redundant-role: the token is the implicit role of the element, unless the tag name is
    `ul`, `ol`, `li` or `menu`, or it is `a` or `area` and there is no attribute named `href`. -/
def Redundant (E : Elem) (t : String) : Prop :=
  ImplicitRoleIs E t ∧ ¬(E.tag ∈ ["ul", "ol", "li", "menu"] ∨
    ((E.tag = "a" ∨ E.tag = "area") ∧ ¬HasAttr E "href"))

/-- a11y.redundant-role.nested: the token is `banner` on `header` or `contentinfo` on `footer`, and
    the closest element ancestor is neither a `svelte:element` nor a `section` or `article`. -/
def RedundantNested (E : Elem) (t : String) : Prop :=
  ((E.tag = "header" ∧ t = "banner") ∨ (E.tag = "footer" ∧ t = "contentinfo")) ∧
    ¬AncestorIn E ["section", "article"]

/-- a11y.required-props. -/
def MissingProps (E : Elem) (t : String) : Prop :=
  ¬IsDynamicElement E ∧ ¬SemanticRole t E ∧ t ∈ ariaRoles ∧ ¬HasSpread E ∧
    ∃ p, Requires t p ∧ ¬HasAttr E p

/-- a11y.interactive-supports-focus. -/
def NeedsFocus (E : Elem) (t : String) : Prop :=
  ¬HasSpread E ∧ ¬Disabled E ∧ ¬Hidden E ∧ t ∈ interactiveRoles ∧ Static E ∧
    ¬HasAttr E "tabindex" ∧ ∃ h ∈ interactiveHandlers, HandlerName E h

/-- a11y.interactive-to-noninteractive. -/
def InteractiveMadeNon (E : Elem) (t : String) : Prop :=
  ¬HasSpread E ∧ Interactive E ∧ t ∈ nonInteractiveRoles

/-- a11y.noninteractive-to-interactive. -/
def NonMadeInteractive (E : Elem) (t : String) : Prop :=
  ¬HasSpread E ∧ NonInteractive E ∧ t ∈ interactiveRoles ∧
    ¬∃ rs, (E.tag, rs) ∈ interactiveRoleExceptions ∧ t ∈ rs

/-- The condition of each per-token rule (sec-a11y-role-checks); no other rule is one. -/
def TokenCondition : Rule → Elem → String → Prop
  | .noAbstractRole, _, t => AbstractToken t
  | .unknownRole, _, t => UnknownToken t
  | .redundantRole, E, t => Redundant E t
  | .redundantRoleNested, E, t => RedundantNested E t
  | .requiredProps, E, t => MissingProps E t
  | .interactiveSupportsFocus, E, t => NeedsFocus E t
  | .interactiveToNoninteractive, E, t => InteractiveMadeNon E t
  | .noninteractiveToInteractive, E, t => NonMadeInteractive E t
  | _, _, _ => False

/-- The Boolean conditions of the model are the conditions of the clause, for every element and
    every token (sec-a11y-role-checks). -/
theorem tokenHolds_iff (E : Elem) (r : Rule) (t : String) :
    tokenHolds E r t = true ↔ TokenCondition r E t := by
  cases r <;> simp only [tokenHolds, TokenCondition] <;> try (simp; done)
  case noAbstractRole => simp [AbstractToken, isAbstractRole]
  case unknownRole =>
    simp only [UnknownToken, AbstractToken, isAbstractRole, isAriaRole, Bool.and_eq_true,
      Bool.not_eq_eq_eq_not, Bool.not_true, ← Bool.not_eq_true, List.contains_iff_mem,
      String.isEmpty_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨fun h => h2 h.2, h1, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h2, fun h => h1 ⟨h2, h⟩⟩, h3⟩
  case redundantRole =>
    simp only [Redundant, ← implicitRole_iff, ← has_iff_hasAttr, Bool.and_eq_true, beq_iff_eq,
      Bool.not_eq_eq_eq_not, Bool.not_true, ← Bool.not_eq_true, List.contains_iff_mem,
      Bool.or_eq_true, not_or, and_assoc]
  case redundantRoleNested =>
    have k : (nestedImplicitRoles.map (·.1)).Nodup := by decide +kernel
    simp only [RedundantNested, Bool.and_eq_true, beq_iff_eq, lookup_key _ k, Bool.not_eq_eq_eq_not,
      Bool.not_true, closestAncestorIn_false_iff]
    simp [nestedImplicitRoles]
  case requiredProps =>
    simp only [MissingProps, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
      dynamic_false_iff, hasSpread_false_iff, List.any_eq_true, has_false_iff, requires_iff]
    rw [← Bool.not_eq_true (isSemanticRoleElement t E), semanticRole_iff]
    constructor
    · rintro ⟨⟨⟨⟨h1, h2⟩, _⟩, h4⟩, p, h5, h6⟩
      exact ⟨h1, h2, requires_aria t p h5, h4, p, h5, h6⟩
    · rintro ⟨h1, h2, _, h4, p, h5, h6⟩
      refine ⟨⟨⟨⟨h1, h2⟩, ?_⟩, h4⟩, p, h5, h6⟩
      rw [← requires_iff] at h5
      cases hq : requiredPropertiesOf t with
      | nil => rw [hq] at h5; cases h5
      | cons _ _ => rfl
  case interactiveSupportsFocus =>
    simp only [NeedsFocus, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, has_false_iff,
      hasSpread_false_iff, beq_iff_eq, static_iff, handles_iff, ← disabled_iff, ← hidden_iff,
      isInteractiveRole, List.contains_iff_mem, Bool.not_eq_true, and_assoc]
  case interactiveToNoninteractive =>
    simp only [InteractiveMadeNon, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
      hasSpread_false_iff, beq_iff_eq, interactive_iff, isNonInteractiveRole, List.contains_iff_mem,
      and_assoc]
  case noninteractiveToInteractive =>
    have k : (interactiveRoleExceptions.map (·.1)).Nodup := by decide +kernel
    simp only [NonMadeInteractive, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
      hasSpread_false_iff, beq_iff_eq, nonInteractive_iff, isInteractiveRole, List.contains_iff_mem,
      and_assoc, ← lookup_key _ k]
    cases interactiveRoleExceptions.lookup E.tag <;> simp

/-! ## The requirements -/

/-- **a11y.role.tokens**: a per-token rule is reported exactly at the tokens of RoleTokens
    (`RoleTokensAre`, sec-a11y-roletokens) of the static text of the attributes whose lowercased
    name is `role`, each checked separately: whether it is reported at the `j`-th token of the
    `i`-th attribute depends on that token and the element only. -/
theorem role_tokens (orc : JsText) (E : Elem) (r : Rule) (hr : r ∈ tokenRules) (s : Site) :
    (r, s) ∈ elementWarnings orc E ↔
      ∃ i j a v ts t, s = .token i j ∧ E.plain[i]? = some a ∧ orc.toLowerCase a.name = "role" ∧
        StaticText a v ∧ RoleTokensAre v ts ∧ ts[j]? = some t ∧ TokenCondition r E t := by
  rw [mem_elementWarnings]
  constructor
  · intro h
    cases h with
    | attr h' => exact absurd hr ((by decide : ∀ r ∈ attrRules, r ∉ tokenRules) r h')
    | element h' => exact absurd hr ((by decide : ∀ r ∈ elementRules, r ∉ tokenRules) r h')
    | token hr' ha ht hh =>
      rename_i i j a t
      rcases (attrTokens_iff orc a _).mpr rfl with ⟨hn, v, hv, hts⟩ | ⟨_, h0⟩
      · exact ⟨i, j, a, v, _, t, rfl, ha, hn, hv, hts, ht, (tokenHolds_iff ..).mp hh⟩
      · rw [h0] at ht; simp at ht
  · rintro ⟨i, j, a, v, ts, t, rfl, ha, hn, hv, hts, ht, hc⟩
    have : ts = tokensOf orc a := (attrTokens_iff orc a ts).mp (.inl ⟨hn, v, hv, hts⟩)
    exact .token hr ha (this ▸ ht) ((tokenHolds_iff ..).mpr hc)

/-- **a11y.no-abstract-role**: `a11y_no_abstract_role` is emitted once for each token that is not
    empty and is an abstract role. -/
theorem no_abstract_role : OncePerToken .a11y_no_abstract_role fun _ t => AbstractToken t :=
  oncePerToken_rule .noAbstractRole _ (by decide) (by intro r; cases r <;> simp [Rule.code])
    fun E t => tokenHolds_iff E _ t

/-- **a11y.unknown-role**: `a11y_unknown_role` is emitted once for each token that is not empty and
    is not an ARIA role, and for which `a11y_no_abstract_role` is not emitted. -/
theorem unknown_role : OncePerToken .a11y_unknown_role fun _ t => UnknownToken t :=
  oncePerToken_rule .unknownRole _ (by decide) (by intro r; cases r <;> simp [Rule.code])
    fun E t => tokenHolds_iff E _ t

/-- a11y.unknown-role: "Otherwise" removes nothing, since every abstract role is an ARIA role
    (sec-a11y-aria-roles). -/
theorem unknownToken_iff (t : String) : UnknownToken t ↔ t ≠ "" ∧ t ∉ ariaRoles := by
  have : ∀ r ∈ abstractRoles, r ∈ ariaRoles := by decide +kernel
  exact ⟨fun h => h.2, fun h => ⟨fun h' => h.2 (this t h'.2), h⟩⟩

/-- a11y.redundant-role and a11y.redundant-role.nested never hold for the same token: `header` and
    `footer` have no implicit role. -/
theorem redundant_disjoint (E : Elem) (t : String) : ¬(Redundant E t ∧ RedundantNested E t) := by
  rintro ⟨⟨h, _⟩, h', _⟩
  rcases h' with ⟨e, _⟩ | ⟨e, _⟩ <;>
  · rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, h⟩
    · rw [e] at h; exact absurd h (by decide)
    · rw [e] at h; exact absurd h (by decide)
    · rw [e] at h
      have : ∀ x ∈ elementRoles, x.1 ≠ "header" ∧ x.1 ≠ "footer" := by decide +kernel
      have := this _ h
      simp at this

/-- **a11y.redundant-role** and **a11y.redundant-role.nested**: `a11y_no_redundant_roles` is emitted
    once for each token for which the condition of one of the two requirements holds
    (`redundant_disjoint`: never both). -/
theorem redundant_role :
    OncePerToken .a11y_no_redundant_roles fun E t => Redundant E t ∨ RedundantNested E t := by
  have hr : ∀ r : Rule, r.code = .a11y_no_redundant_roles →
      r = .redundantRole ∨ r = .redundantRoleNested := by
    intro r; cases r <;> simp [Rule.code]
  refine oncePerToken _ _ ?_ ?_ ?_
  · intro r h; rcases hr r h with rfl | rfl <;> decide
  · intro E t r r' h h' hh hh'
    rw [tokenHolds_iff] at hh hh'
    rcases hr r h with rfl | rfl <;> rcases hr r' h' with rfl | rfl
    · rfl
    · exact absurd ⟨hh, hh'⟩ (redundant_disjoint E t)
    · exact absurd ⟨hh', hh⟩ (redundant_disjoint E t)
    · rfl
  · intro E t
    simp only [tokenHolds_iff]
    constructor
    · rintro (h | h)
      · exact ⟨.redundantRole, rfl, h⟩
      · exact ⟨.redundantRoleNested, rfl, h⟩
    · rintro ⟨r, h, hh⟩
      rcases hr r h with rfl | rfl
      · exact .inl hh
      · exact .inr hh

/-- **a11y.required-props**: `a11y_role_has_required_aria_props` is emitted once for each token *t*
    that is an ARIA role with a required property that no attribute of the element names, on an
    element that is not a dynamic element, for which IsSemanticRoleElement(*t*, *E*) is false, and
    that has no spread. -/
theorem required_props : OncePerToken .a11y_role_has_required_aria_props MissingProps :=
  oncePerToken_rule .requiredProps _ (by decide) (by intro r; cases r <;> simp [Rule.code])
    fun E t => tokenHolds_iff E _ t

/-- **a11y.interactive-supports-focus**: `a11y_interactive_supports_focus` is emitted once for each
    token that is an interactive role, on a static element with an interactive handler, without a
    spread and without an attribute named `tabindex`, that is neither disabled nor hidden. -/
theorem interactive_supports_focus : OncePerToken .a11y_interactive_supports_focus NeedsFocus :=
  oncePerToken_rule .interactiveSupportsFocus _ (by decide)
    (by intro r; cases r <;> simp [Rule.code]) fun E t => tokenHolds_iff E _ t

/-- a11y.interactive-supports-focus: "and therefore not a presentation role". -/
theorem interactive_not_presentation :
    ∀ t ∈ interactiveRoles, t ∉ presentationRoles ∧ t ∉ nonInteractiveRoles := by decide +kernel

/-- a11y.interactive-supports-focus: "A dynamic element is static, so this applies to
    `svelte:element`". -/
theorem dynamic_static (E : Elem) (h : IsDynamicElement E) : Static E := by
  have ht := (tag_spec E).1 h
  refine ⟨?_, ?_⟩
  · unfold Interactive; rw [ht]; simp
  · unfold NonInteractive; rw [ht]; simp [nonInteractiveElements]

/-- **a11y.interactive-to-noninteractive**: `a11y_no_interactive_element_to_noninteractive_role` is
    emitted once for each token that is a non-interactive role (the presentation roles are,
    `presentationRoles_nonInteractive`), on an interactive element without a spread. -/
theorem interactive_to_noninteractive :
    OncePerToken .a11y_no_interactive_element_to_noninteractive_role InteractiveMadeNon :=
  oncePerToken_rule .interactiveToNoninteractive _ (by decide)
    (by intro r; cases r <;> simp [Rule.code]) fun E t => tokenHolds_iff E _ t

/-- **a11y.noninteractive-to-interactive**: `a11y_no_noninteractive_element_to_interactive_role` is
    emitted once for each token that is an interactive role and that the table of exceptions
    (sec-a11y-element-sets) does not allow for the tag name, on a non-interactive element without a
    spread. -/
theorem noninteractive_to_interactive :
    OncePerToken .a11y_no_noninteractive_element_to_interactive_role NonMadeInteractive :=
  oncePerToken_rule .noninteractiveToInteractive _ (by decide)
    (by intro r; cases r <;> simp [Rule.code]) fun E t => tokenHolds_iff E _ t

/-- **a11y.autofocus**: `a11y_autofocus` is emitted once for each plain attribute whose lowercased
    name is `autofocus`, on an element whose tag name is not `dialog` and whose closest element
    ancestor is neither a `svelte:element` nor a `dialog`. -/
theorem autofocus : OncePerAttribute .a11y_autofocus fun orc E a =>
    orc.toLowerCase a.name = "autofocus" ∧ E.tag ≠ "dialog" ∧ ¬AncestorIn E ["dialog"] := by
  refine oncePerAttribute_rule .autofocus _ (by decide) (by intro r; cases r <;> simp [Rule.code]) ?_
  intro orc E a
  simp only [attrHolds, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_eq_eq_not,
    Bool.not_true, closestAncestorIn_false_iff, and_assoc]

/-- a11y.autofocus: "Only the nearest element ancestor is considered". When the parent of the
    element is a regular element that is not a `dialog` (nor a legacy `slot` element or a `title`),
    what encloses the parent makes no difference: the attribute is reported. -/
theorem autofocus_nearest (E : Elem) (n : String) (attrs : List String) (rest : List Anc)
    (h : E.anc = .element .regular n attrs :: rest) (hn : n ∉ ["dialog", "slot", "title"]) :
    ¬AncestorIn E ["dialog"] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  have hr : RegularAnc (.element .regular n attrs) rest n :=
    ⟨⟨_, rfl⟩, fun h => hn.2.1 h.1, fun h => hn.2.2 h.1⟩
  rintro ⟨a, r, hc, hh⟩
  rw [h] at hc
  obtain ⟨rfl, rfl⟩ := closestElement_unique hc (closest_here _ _ (.inr ⟨n, hr⟩))
  rcases hh with ⟨_, _, e⟩ | ⟨m, hm, ⟨_, e⟩, _⟩
  · cases e
  · cases e; simp [hn.1] at hm

/-! ## Once per element (sec-a11y-element-checks) -/

open Classical in
/-- "The following checks are made once per checked element" (sec-a11y-element-checks), for a code
    with the condition `P` on a checked element: the checks of an element emit the code at the
    element when `P` holds, once, and never otherwise; and `a11yCheck` reports it for a component,
    for all compile options that do not name a renderer module, as many times as there are checked
    elements for which `P` holds and whose `svelte-ignore` comments do not ignore it. -/
def OncePerElement (code : A11yCode) (P : JsText → Elem → Prop) : Prop :=
  (∀ orc E r s, r.code = code → (r, s) ∈ elementWarnings orc E → s = .element ∧ P orc E) ∧
  (∀ orc E, (elementWarnings orc E).countP (fun w => w.1.code = code) = if P orc E then 1 else 0) ∧
  (∀ syn st o orc opt c, (∀ m, rendererModule syn opt c ≠ .module m) →
      (a11yCheck syn st o orc opt c).countP (fun d => d.code = code) =
        (checkedElements c).countP (fun x =>
          !ignored (determineMode syn st o c == .runes) x.ignores code && decide (P orc x.elem)))

/-- The general form for a code of one per-element rule. -/
theorem oncePerElement_rule (r : Rule) (P : JsText → Elem → Prop) (h1 : r ∈ elementRules)
    (h2 : ∀ r' : Rule, r'.code = r.code → r' = r)
    (h3 : ∀ orc E, elementHolds orc E r = true ↔ P orc E) : OncePerElement r.code P := by
  classical
  have hs : ∀ orc E r' s, r'.code = r.code → (r', s) ∈ elementWarnings orc E →
      s = .element ∧ P orc E := by
    intro orc E r' s hc h
    cases h2 r' hc
    rw [mem_elementWarnings] at h
    cases h with
    | attr h' => exact absurd h1 ((by decide : ∀ r ∈ attrRules, r ∉ elementRules) r h')
    | token h' => exact absurd h1 ((by decide : ∀ r ∈ tokenRules, r ∉ elementRules) r h')
    | element _ hh => exact ⟨rfl, (h3 orc E).mp hh⟩
  have hcount : ∀ orc E, (elementWarnings orc E).countP (fun w => decide (w.1.code = r.code)) =
      if P orc E then 1 else 0 := by
    intro orc E
    apply countP_unique _ (nodup_elementWarnings orc E)
    · rintro ⟨r1, s1⟩ m1 ⟨r2, s2⟩ m2 c1 c2
      simp only [decide_eq_true_eq] at c1 c2
      rw [(hs orc E r1 s1 c1 m1).1, (hs orc E r2 s2 c2 m2).1, h2 r1 c1, h2 r2 c2]
    · constructor
      · intro hP
        exact ⟨(r, .element), (mem_elementWarnings ..).mpr (.element h1 ((h3 orc E).mpr hP)), by simp⟩
      · rintro ⟨⟨r1, s1⟩, m1, c1⟩
        exact (hs orc E r1 s1 (by simpa using c1) m1).2
  refine ⟨hs, hcount, ?_⟩
  intro syn st o orc opt c hren
  rw [a11yCheck_count r.code syn st o orc opt c hren, ← sum_map_ite]
  congr 1
  apply List.map_congr_left
  intro x _
  simp only [hcount]
  cases ignored (determineMode syn st o c == .runes) x.ignores r.code <;> simp

/-- **a11y.figcaption-parent**: `a11y_figcaption_parent` is emitted once for each element whose tag
    name is `figcaption` and whose closest element ancestor is neither a `svelte:element` nor a
    `figure`. -/
theorem figcaption_parent : OncePerElement .a11y_figcaption_parent fun _ E =>
    E.tag = "figcaption" ∧ ¬AncestorIn E ["figure"] := by
  refine oncePerElement_rule .figcaptionParent _ (by decide)
    (by intro r; cases r <;> simp [Rule.code]) ?_
  intro orc E
  simp only [elementHolds, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true,
    closestAncestorIn_false_iff]

end SvelteStatic.Pkg92AnnexCDiagnostics02
