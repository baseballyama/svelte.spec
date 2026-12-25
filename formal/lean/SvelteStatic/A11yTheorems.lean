/-
  Annex D.3 (SvelteStatic): theorems about the model of the accessibility diagnostics
  (SvelteStatic/A11y.lean, sec-a11y-diagnostics). They hold for every oracle `JsText` (and every
  `JsSyntax`, `JsStatic` and compile options where these appear). The axiom audit is
  SvelteStatic/AxiomsA11y.lean. See spec/93-annex-d-formal/05-static.md (sec-annex-d-static-a11y).
-/
import SvelteStatic.A11y

namespace SvelteStatic.A11y

open SvelteCore

/-! ## The tables (sec-a11y-tables) -/

/-- sec-a11y-aria-attributes: "the 51 names in the following table", each listed once. -/
theorem ariaAttributes_length : ariaAttributes.length = 51 := by decide +kernel

/-- sec-a11y-aria-attributes: the names of the ARIA attributes are distinct. -/
theorem ariaAttributeNames_nodup : ariaAttributeNames.Nodup := by decide +kernel

/-- sec-a11y-aria-attributes: an attribute has allowed tokens exactly when its value type is
    token or tokenlist. -/
theorem ariaAttributes_tokens :
    ∀ x ∈ ariaAttributes, (x.2.2 ≠ []) = (x.2.1 = .token ∨ x.2.1 = .tokenlist) := by
  decide +kernel

/-- sec-a11y-aria-attributes: the global ARIA properties are ARIA attributes. -/
theorem globalAriaProperties_aria : ∀ p ∈ globalAriaProperties, p ∈ ariaAttributeNames := by
  decide +kernel

/-- sec-a11y-aria-roles: the four classes have 12, 38, 88 and 1 names, 139 in all. -/
theorem ariaRoles_sizes :
    abstractRoles.length = 12 ∧ interactiveRoles.length = 38 ∧ nonInteractiveRoles.length = 88 ∧
    ariaRoles.length = 139 := by decide +kernel

/-- sec-a11y-aria-roles: "Every ARIA role is in exactly one class": the 139 names are distinct,
    so the classes are pairwise disjoint and `generic` is in none of them. -/
theorem ariaRoles_nodup : ariaRoles.Nodup := by decide +kernel

/-- sec-a11y-aria-roles: the presentation roles are non-interactive roles. -/
theorem presentationRoles_nonInteractive : ∀ r ∈ presentationRoles, r ∈ nonInteractiveRoles := by
  decide +kernel

/-- sec-a11y-supported-properties: "Every ARIA role (including the abstract roles and `generic`)
    appears in exactly one row", and every role of a row is an ARIA role. -/
theorem supportedRows_partition :
    (∀ r ∈ ariaRoles, (supportedRows.filter (·.1.contains r)).length = 1) ∧
    (∀ row ∈ supportedRows, ∀ r ∈ row.1, r ∈ ariaRoles) := by decide +kernel

/-- sec-a11y-supported-properties: the supported properties are ARIA attributes. -/
theorem supportedRows_aria : ∀ row ∈ supportedRows, ∀ p ∈ row.2, p ∈ ariaAttributeNames := by
  decide +kernel

/-- sec-a11y-required-properties: the roles with required properties are ARIA roles, their
    required properties are ARIA attributes, and every required property of a role is a supported
    property of it (so that an element with a role and all its required properties is never
    reported by a11y.supports-props.explicit for them). -/
theorem requiredProperties_supported :
    ∀ x ∈ requiredProperties, x.1 ∈ ariaRoles ∧ x.2 ≠ [] ∧
      ∀ p ∈ x.2, p ∈ ariaAttributeNames ∧ p ∈ supportedPropertiesOf x.1 := by decide +kernel

/-- sec-a11y-implicit-roles: every implicit role and nested implicit role is an ARIA role that is
    not abstract. -/
theorem implicitRoles_aria :
    ∀ x ∈ inputTypeRoles ++ elementRoles ++ nestedImplicitRoles ++ [("", "combobox")],
      x.2 ∈ ariaRoles ∧ x.2 ∉ abstractRoles := by decide +kernel

/-- sec-a11y-interactivity: no tag name is both interactive whatever its attributes and
    non-interactive. -/
theorem interactiveElements_disjoint : ∀ n ∈ interactiveElements, n ∉ nonInteractiveElements := by
  decide +kernel

/-- sec-a11y-semantic-role-elements: the roles of the table are ARIA roles, and its conditions
    are on `type` and `scope` only. -/
theorem semanticRoleRows_aria :
    ∀ x ∈ semanticRoleRows, (∀ r ∈ x.2.2, r ∈ ariaRoles) ∧
      (x.2.1.all (fun c => c.1 == "type" || c.1 == "scope")) := by decide +kernel

/-- sec-a11y-handler-classes: the key handlers are recommended interactive handlers, and those are
    interactive handlers. -/
theorem handlers_sub :
    (∀ h ∈ keyHandlers, h ∈ recommendedHandlers) ∧ (∀ h ∈ recommendedHandlers, h ∈ interactiveHandlers) := by
  decide +kernel

/-- sec-a11y-element-sets: the interactive roles allowed by the exceptions of
    a11y.noninteractive-to-interactive are interactive roles, so every entry can apply (the rule
    requires an interactive role). -/
theorem interactiveRoleExceptions_roles :
    ∀ x ∈ interactiveRoleExceptions, ∀ r ∈ x.2, r ∈ interactiveRoles := by
  decide +kernel

/-- sec-a11y-autofill-tokens: the four sets of autofill tokens are pairwise disjoint, so the
    steps of IsValidAutocomplete that remove them do not overlap. -/
theorem autofillTokens_disjoint :
    (∀ t ∈ addressTypeTokens, t ∉ autofillFieldNameTokens ∧ t ∉ contactTypeTokens ∧ t ∉ contactFieldNameTokens) ∧
    (∀ t ∈ autofillFieldNameTokens, t ∉ contactTypeTokens ∧ t ∉ contactFieldNameTokens) ∧
    (∀ t ∈ contactTypeTokens, t ∉ contactFieldNameTokens) := by decide +kernel

/-- The rules: each of the 46 emitting requirements of sec-a11y-per-attribute and
    sec-a11y-element-checks is one rule, in exactly one of the three lists. -/
theorem rules_partition :
    (attrRules ++ tokenRules ++ elementRules).Nodup ∧ (attrRules ++ tokenRules ++ elementRules).length = 46 ∧
    ∀ r : Rule, r ∈ attrRules ++ tokenRules ++ elementRules := by
  refine ⟨by decide, by decide, ?_⟩
  intro r; cases r <;> decide

/-! ## The codes (sec-a11y-diagnostics) -/

/-- a11y.warning-only: every code of the clause is a compile warning. -/
theorem a11yCode_warning (c : A11yCode) : c.severity = .warning := rfl

/-- a11y.aria-type.id-reserved: no rule emits `a11y_incorrect_aria_attribute_type_id`. -/
theorem rule_code_ne_typeId (r : Rule) : r.code ≠ .a11y_incorrect_aria_attribute_type_id := by
  cases r <;> decide

/-- Every code of the clause except the reserved `a11y_incorrect_aria_attribute_type_id` is
    emitted by some rule (sec-a11y-diagnostics specifies, for every code that starts with `a11y_`,
    when it is emitted). -/
theorem rule_code_surjective (c : A11yCode) (h : c ≠ .a11y_incorrect_aria_attribute_type_id) :
    ∃ r : Rule, r.code = c := by
  cases c
  all_goals first
    | exact absurd rfl h
    | exact ⟨.accesskey, rfl⟩ | exact ⟨.ariaActivedescendant, rfl⟩ | exact ⟨.ariaAttributes, rfl⟩
    | exact ⟨.autocomplete, rfl⟩ | exact ⟨.autofocus, rfl⟩ | exact ⟨.clickEvents, rfl⟩
    | exact ⟨.considerExplicitLabel, rfl⟩ | exact ⟨.distracting, rfl⟩ | exact ⟨.figcaptionIndex, rfl⟩
    | exact ⟨.figcaptionParent, rfl⟩ | exact ⟨.hidden, rfl⟩ | exact ⟨.imgRedundantAlt, rfl⟩
    | exact ⟨.typeString, rfl⟩ | exact ⟨.typeBoolean, rfl⟩ | exact ⟨.typeIdlist, rfl⟩
    | exact ⟨.typeInteger, rfl⟩ | exact ⟨.typeToken, rfl⟩ | exact ⟨.typeTokenlist, rfl⟩
    | exact ⟨.typeTristate, rfl⟩ | exact ⟨.interactiveSupportsFocus, rfl⟩
    | exact ⟨.invalidAttribute, rfl⟩ | exact ⟨.labelControl, rfl⟩ | exact ⟨.mediaCaption, rfl⟩
    | exact ⟨.misplacedRole, rfl⟩ | exact ⟨.misplacedScope, rfl⟩ | exact ⟨.missingHref, rfl⟩
    | exact ⟨.missingContent, rfl⟩ | exact ⟨.mouseover, rfl⟩ | exact ⟨.noAbstractRole, rfl⟩
    | exact ⟨.interactiveToNoninteractive, rfl⟩ | exact ⟨.noninteractiveInteractions, rfl⟩
    | exact ⟨.noninteractiveToInteractive, rfl⟩ | exact ⟨.noninteractiveTabindex, rfl⟩
    | exact ⟨.redundantRole, rfl⟩ | exact ⟨.staticInteractions, rfl⟩ | exact ⟨.positiveTabindex, rfl⟩
    | exact ⟨.requiredProps, rfl⟩ | exact ⟨.supportsPropsExplicit, rfl⟩
    | exact ⟨.supportsPropsImplicit, rfl⟩ | exact ⟨.unknownAriaAttribute, rfl⟩
    | exact ⟨.unknownRole, rfl⟩

/-! ## Operations (sec-a11y-operations) -/

/-- Splitting at runs never gives the empty list (sec-a11y-roletokens step 2: "an empty value
    produces the list containing one empty String"). -/
theorem splitRunsGo_ne_nil (p : Char → Bool) (cs cur : List Char) (sep : Bool) :
    splitRunsGo p cs cur sep ≠ [] := by
  induction cs generalizing cur sep with
  | nil => simp [splitRunsGo]
  | cons c cs ih =>
    simp only [splitRunsGo]
    split
    · split
      · exact ih _ _
      · simp
    · exact ih _ _

/-- The code points of the pieces come from the input (or the current token) and are not
    separators. -/
theorem splitRunsGo_chars (p : Char → Bool) (cs cur : List Char) (sep : Bool)
    (hcur : ∀ c ∈ cur, p c = false) :
    ∀ t ∈ splitRunsGo p cs cur sep, ∀ c ∈ t.toList, p c = false ∧ (c ∈ cs ∨ c ∈ cur) := by
  induction cs generalizing cur sep with
  | nil =>
    intro t ht c hc
    simp only [splitRunsGo, List.mem_singleton] at ht
    subst ht
    simp only [String.toList_ofList, List.mem_reverse] at hc
    exact ⟨hcur c hc, Or.inr hc⟩
  | cons d cs ih =>
    intro t ht c hc
    simp only [splitRunsGo] at ht
    split at ht
    · split at ht
      · obtain ⟨h1, h2⟩ := ih cur true hcur t ht c hc
        refine ⟨h1, ?_⟩
        rcases h2 with h | h
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · exact Or.inr h
      · simp only [List.mem_cons] at ht
        rcases ht with rfl | ht
        · simp only [String.toList_ofList, List.mem_reverse] at hc
          exact ⟨hcur c hc, Or.inr hc⟩
        · obtain ⟨h1, h2⟩ := ih [] true (by simp) t ht c hc
          refine ⟨h1, ?_⟩
          rcases h2 with h | h
          · exact Or.inl (List.mem_cons_of_mem _ h)
          · simp at h
    · rename_i hd
      have hd' : p d = false := by simpa using hd
      obtain ⟨h1, h2⟩ := ih (d :: cur) false (by
        intro x hx; simp only [List.mem_cons] at hx; rcases hx with rfl | hx
        · exact hd'
        · exact hcur x hx) t ht c hc
      refine ⟨h1, ?_⟩
      simp only [List.mem_cons] at h2
      rcases h2 with h | h | h
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · exact Or.inl (h ▸ List.mem_cons_self)
      · exact Or.inr h

/-- `Char.ofNat` of a valid code point is that code point. -/
theorem toNat_ofNat_valid (n : Nat) (h : n.isValidChar) : (Char.ofNat n).toNat = n := by
  unfold Char.ofNat
  simp only [h, ↓reduceDIte]
  simp [Char.ofNatAux, Char.toNat]

/-- ASCII lowercase leaves no ASCII upper-case letter (sec-a11y-roletokens step 1). -/
theorem asciiLowerChar_not_upper (d : Char) : ¬('A' ≤ asciiLowerChar d ∧ asciiLowerChar d ≤ 'Z') := by
  unfold asciiLowerChar
  intro ⟨ha, hz⟩
  by_cases hu : ('A' ≤ d && d ≤ 'Z') = true
  · have hu' := hu
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hu'
    obtain ⟨hu1, hu2⟩ := hu'
    have h1 : 'A'.toNat ≤ d.toNat := hu1
    have h2 : d.toNat ≤ 'Z'.toNat := hu2
    have hv : (d.toNat + 32).isValidChar := by
      left; simp at h2 ⊢; omega
    simp only [hu, ↓reduceIte] at hz
    have hz' : (Char.ofNat (d.toNat + 32)).toNat ≤ 'Z'.toNat := hz
    rw [toNat_ofNat_valid _ hv] at hz'
    simp at hz' h1; omega
  · simp only [hu, Bool.false_eq_true, ↓reduceIte] at ha hz
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hu
    exact hu ha hz

/-- Step 2 of RoleTokens as a relation (sec-a11y-roletokens): `ts` is the list of substrings of
    `cs` obtained by splitting it at every maximal run of the code points for which `p` holds.
    `last`: a piece without such a code point ends the list (so an empty `cs` gives one empty
    piece, and a trailing run an empty last piece); `sep`: a piece `t` without such a code point,
    then a non-empty run `r` of them that is maximal (the rest does not start with one), then the
    split of the rest (a leading run gives an empty first piece). -/
inductive SplitAt (p : Char → Bool) : List Char → List (List Char) → Prop where
  | last {t : List Char} : (∀ c ∈ t, p c = false) → SplitAt p t [t]
  | sep {t r rest : List Char} {ts : List (List Char)} : (∀ c ∈ t, p c = false) → r ≠ [] →
      (∀ c ∈ r, p c = true) → (∀ c ∈ rest.head?, p c = false) → SplitAt p rest ts →
      SplitAt p (t ++ r ++ rest) (t :: ts)

/-- Inside a run, `splitRunsGo` skips the rest of the run. -/
theorem splitRunsGo_true (p : Char → Bool) (cs : List Char) :
    splitRunsGo p cs [] true = splitRunsGo p (cs.dropWhile p) [] false := by
  induction cs with
  | nil => simp [splitRunsGo]
  | cons c cs ih =>
    cases hc : p c
    · simp [splitRunsGo, hc]
    · simp [splitRunsGo, hc, ih]

/-- The rest after a run does not start with a code point of the run. -/
theorem head_dropWhile_false (p : Char → Bool) (l : List Char) :
    ∀ c ∈ (l.dropWhile p).head?, p c = false := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases hx : p x
    · simp [hx]
    · simpa [List.dropWhile_cons, hx] using ih

/-- The code points of `takeWhile p` satisfy `p`. -/
theorem takeWhile_true (p : Char → Bool) (l : List Char) : ∀ x ∈ l.takeWhile p, p x = true := by
  induction l with
  | nil => simp
  | cons y l ih =>
    cases hy : p y
    · simp [hy]
    · intro x hx
      simp only [List.takeWhile_cons, hy, ↓reduceIte, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hy
      · exact ih x hx

/-- `dropWhile` does not lengthen a list. -/
theorem length_dropWhile_le (p : Char → Bool) (l : List Char) : (l.dropWhile p).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons y l ih =>
    cases hy : p y
    · simp [hy]
    · simp only [List.dropWhile_cons, hy, ↓reduceIte, List.length_cons]; omega

/-- `splitRunsGo` splits at the maximal runs (`SplitAt`), from any current token. -/
theorem splitAt_splitRunsGo (p : Char → Bool) : ∀ (n : Nat) (cs : List Char), cs.length ≤ n →
    ∀ cur : List Char, (∀ c ∈ cur, p c = false) →
    SplitAt p (cur.reverse ++ cs) ((splitRunsGo p cs cur false).map String.toList) := by
  intro n
  induction n with
  | zero =>
    intro cs hl cur hcur
    have : cs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    simpa [splitRunsGo] using SplitAt.last (p := p) (t := cur.reverse) (by simpa using hcur)
  | succ n ih =>
    intro cs hl cur hcur
    cases cs with
    | nil => simpa [splitRunsGo] using SplitAt.last (p := p) (t := cur.reverse) (by simpa using hcur)
    | cons c cs =>
      simp only [List.length_cons] at hl
      cases hc : p c
      · have := ih cs (by omega) (c :: cur) (by
          intro x hx; simp only [List.mem_cons] at hx; rcases hx with rfl | hx
          · exact hc
          · exact hcur x hx)
        simpa [splitRunsGo, hc] using this
      · simp only [splitRunsGo, hc, ↓reduceIte, Bool.false_eq_true, List.map_cons, String.toList_ofList]
        rw [splitRunsGo_true]
        have key : cur.reverse ++ c :: cs = cur.reverse ++ (c :: cs.takeWhile p) ++ cs.dropWhile p := by
          simp [List.takeWhile_append_dropWhile]
        rw [key]
        refine SplitAt.sep (by simpa using hcur) (List.cons_ne_nil _ _) ?_ (head_dropWhile_false p cs) ?_
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact hc
          · exact takeWhile_true p cs x hx
        · have := ih (cs.dropWhile p) (Nat.le_trans (length_dropWhile_le p cs) (by omega)) [] (by simp)
          simpa using this

/-- Without a separator, `splitRunsGo` gives one piece. -/
theorem splitRunsGo_nosep (p : Char → Bool) (cs cur : List Char) (h : ∀ c ∈ cs, p c = false) :
    splitRunsGo p cs cur false = [String.ofList (cur.reverse ++ cs)] := by
  induction cs generalizing cur with
  | nil => simp [splitRunsGo]
  | cons c cs ih =>
    have hc : p c = false := h c (by simp)
    simp [splitRunsGo, hc, ih (c :: cur) (fun x hx => h x (by simp [hx]))]

/-- At the first separator, `splitRunsGo` ends the current piece. -/
theorem splitRunsGo_sep (p : Char → Bool) (t u cur : List Char) (x : Char)
    (ht : ∀ c ∈ t, p c = false) (hx : p x = true) :
    splitRunsGo p (t ++ x :: u) cur false = String.ofList (cur.reverse ++ t) :: splitRunsGo p u [] true := by
  induction t generalizing cur with
  | nil => simp [splitRunsGo, hx]
  | cons c t ih =>
    have hc : p c = false := ht c (by simp)
    simp [splitRunsGo, hc, ih (c :: cur) (fun y hy => ht y (by simp [hy]))]

/-- Dropping a maximal run. -/
theorem dropWhile_append_of (p : Char → Bool) (r rest : List Char) (hr : ∀ c ∈ r, p c = true)
    (hrest : ∀ c ∈ rest.head?, p c = false) : (r ++ rest).dropWhile p = rest := by
  induction r with
  | nil =>
    cases rest with
    | nil => rfl
    | cons y rest => simp at hrest; simp [hrest]
  | cons c r ih =>
    have hc : p c = true := hr c (by simp)
    simp [hc, ih (fun y hy => hr y (by simp [hy]))]

/-- Every split at maximal runs is the one that `splitRunsGo` computes. -/
theorem splitAt_eq (p : Char → Bool) {cs : List Char} {ts : List (List Char)} (h : SplitAt p cs ts) :
    ts = (splitRunsGo p cs [] false).map String.toList := by
  induction h with
  | last ht => simp [splitRunsGo_nosep p _ [] ht]
  | @sep t r rest ts ht hr hrp hrest _ ih =>
    obtain ⟨x, r', rfl⟩ := List.exists_cons_of_ne_nil hr
    have hx : p x = true := hrp x (by simp)
    have hr' : ∀ c ∈ r', p c = true := fun c hc => hrp c (by simp [hc])
    rw [List.append_assoc, List.cons_append, splitRunsGo_sep p t _ [] x ht hx, splitRunsGo_true,
      dropWhile_append_of p r' rest hr' hrest]
    simp [ih]

/-- `splitRuns p s` is exactly the split of `s` at the maximal runs of `p` (`SplitAt`). -/
theorem splitRuns_iff (p : Char → Bool) (s : String) (ts : List String) :
    splitRuns p s = ts ↔ SplitAt p s.toList (ts.map String.toList) := by
  constructor
  · rintro rfl
    simpa [splitRuns] using splitAt_splitRunsGo p s.toList.length s.toList (Nat.le_refl _) [] (by simp)
  · intro h
    have := splitAt_eq p h
    have h2 := congrArg (List.map String.ofList) this
    simp only [List.map_map] at h2
    simp [Function.comp_def, String.ofList_toList] at h2
    simpa [splitRuns] using h2.symm

/-- The split at maximal runs is unique (sec-a11y-roletokens step 2 determines the list). -/
theorem splitAt_unique (p : Char → Bool) {cs : List Char} {ts ts' : List (List Char)}
    (h : SplitAt p cs ts) (h' : SplitAt p cs ts') : ts = ts' := by
  rw [splitAt_eq p h, splitAt_eq p h']

/-- RoleTokens (sec-a11y-roletokens, a11y.role.tokens): `roleTokens v` is the list `ts` exactly
    when `ts` is the split, at every maximal run of U+0020, U+0009, U+000A, U+000D and U+000C
    (step 2, `SplitAt`), of `v` with every ASCII upper-case letter replaced by the corresponding
    lower-case letter and no other code point changed (step 1, `asciiLowerChar`). -/
theorem roleTokens_spec (v : String) (ts : List String) :
    roleTokens v = ts ↔ SplitAt isRoleSpace (v.toList.map asciiLowerChar) (ts.map String.toList) := by
  simpa [roleTokens] using splitRuns_iff isRoleSpace (String.ofList (v.toList.map asciiLowerChar)) ts

/-- A consequence of `roleTokens_spec` (sec-a11y-roletokens, a11y.role.tokens): the list of
    tokens is never empty, and no token contains a separator (U+0020, U+0009, U+000A, U+000D,
    U+000C) or an ASCII upper-case letter. -/
theorem roleTokens_chars (v : String) :
    roleTokens v ≠ [] ∧
    ∀ t ∈ roleTokens v, ∀ c ∈ t.toList, isRoleSpace c = false ∧ ¬('A' ≤ c ∧ c ≤ 'Z') := by
  refine ⟨splitRunsGo_ne_nil _ _ _ _, ?_⟩
  intro t ht c hc
  obtain ⟨h1, h2⟩ := splitRunsGo_chars isRoleSpace _ [] false (by simp) t ht c hc
  refine ⟨h1, ?_⟩
  simp only [String.toList_ofList, List.mem_map, List.not_mem_nil, or_false] at h2
  obtain ⟨d, _, rfl⟩ := h2
  exact asciiLowerChar_not_upper d

/-- EffectiveRole (sec-a11y-effectiverole, a11y.role.effective): the effective role is the first
    token of RoleTokens that is an ARIA role and not an abstract role; when there is none, it is
    the whole value of `role`; and there is none when StaticTextValue of `role` is null. -/
theorem effectiveRole_spec (E : Elem) (t : String) :
    effectiveRole E = some t ↔ ∃ v, E.stv "role" = .str v ∧
      ((∃ pre post, roleTokens v = pre ++ t :: post ∧ (isAriaRole t && !isAbstractRole t) = true ∧
          ∀ u ∈ pre, (!(isAriaRole u && !isAbstractRole u)) = true) ∨
       (t = v ∧ ∀ u ∈ roleTokens v, ¬ (isAriaRole u && !isAbstractRole u) = true)) := by
  unfold effectiveRole
  cases hstv : E.stv "role" with
  | str v =>
    simp only [SValue.str.injEq, exists_eq_left']
    cases hf : (roleTokens v).find? (fun t => isAriaRole t && !isAbstractRole t) with
    | some u =>
      simp only [Option.some.injEq]
      constructor
      · intro h; subst h
        obtain ⟨hp, pre, post, heq, hpre⟩ := List.find?_eq_some_iff_append.mp hf
        exact Or.inl ⟨pre, post, heq, hp, hpre⟩
      · rintro (⟨pre, post, heq, hp, hpre⟩ | ⟨rfl, hall⟩)
        · have : (roleTokens v).find? (fun t => isAriaRole t && !isAbstractRole t) = some t :=
            List.find?_eq_some_iff_append.mpr ⟨hp, pre, post, heq, hpre⟩
          rw [hf] at this; exact Option.some.inj this
        · exact absurd (List.find?_some hf) (hall u (List.mem_of_find?_eq_some hf))
    | none =>
      simp only [Option.some.injEq]
      constructor
      · intro h; subst h
        exact Or.inr ⟨rfl, List.find?_eq_none.mp hf⟩
      · rintro (⟨pre, post, heq, hp, _⟩ | ⟨rfl, _⟩)
        · exact absurd hp (List.find?_eq_none.mp hf t (by rw [heq]; simp))
        · rfl
  | null => simp
  | true_ => simp

/-- a11y.attr.exact-name: an element has an attribute named `n` exactly when one of its plain
    attributes has the name `n`, case-sensitively. -/
theorem has_iff (E : Elem) (n : String) : E.has n = true ↔ ∃ a ∈ E.plain, a.name = n := by
  simp [Elem.has]

/-- The attribute named `n` is the first plain attribute with that exact name
    (a11y.attr.exact-name). -/
theorem attr_name (E : Elem) (n : String) (a : Attribute) (h : E.attr n = some a) :
    a ∈ E.plain ∧ a.name = n := by
  unfold Elem.attr at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- `has` depends only on the names of the plain attributes. -/
theorem has_congr (E E' : Elem) (h : E.plain.map (·.name) = E'.plain.map (·.name)) (n : String) :
    E.has n = E'.has n := by
  have : ∀ (l : List Attribute), l.any (·.name == n) = (l.map (·.name)).any (· == n) := by
    intro l; simp [List.any_map, Function.comp_def]
  simp only [Elem.has, this, h]

/-- sec-a11y-interactivity: the interactivity of an element depends only on its tag name and on
    the names of its plain attributes ("with any value, including a dynamic one"), not on their
    values. -/
theorem interactivity_names (E E' : Elem) (ht : E.tag = E'.tag)
    (hn : E.plain.map (·.name) = E'.plain.map (·.name)) : interactivity E = interactivity E' := by
  simp only [interactivity, ht, has_congr E E' hn]

/-- sec-a11y-isvalidautocomplete steps 1-2: an absent or dynamic value (null) and the empty String
    are valid, and an attribute without value (true) is not. -/
theorem isValidAutocomplete_trivial (orc : JsText) :
    isValidAutocomplete orc .null = true ∧ isValidAutocomplete orc (.str "") = true ∧
    isValidAutocomplete orc .true_ = false := by
  simp [isValidAutocomplete]

/-! ## The rules (sec-a11y-per-attribute, sec-a11y-element-checks) -/

/-- a11y.attr.dynamic for the per-attribute checks: no value-type check of sec-a11y-aria-value and
    no `a11y_positive_tabindex` for an attribute whose value is dynamic (StaticValue null). -/
theorem attrHolds_dynamic (orc : JsText) (E : Elem) (a : Attribute) (r : Rule)
    (h : staticValue (some a) = .null)
    (hr : r ∈ [.typeString, .typeNumber, .typeBoolean, .typeIdlist, .typeInteger, .typeToken,
      .typeTokenlist, .typeTristate, .positiveTabindex]) :
    attrHolds orc E r a = false := by
  have hv : ariaValue a = none := by simp [ariaValue, h]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [attrHolds, hv, h]

/-- a11y.attr.dynamic for the element checks: no `a11y_autocomplete_valid` for a dynamic
    `autocomplete`, no `a11y_invalid_attribute` for a dynamic `href` (or `xlink:href`), and no
    `a11y_img_redundant_alt` for a dynamic `alt`. -/
theorem elementHolds_dynamic (orc : JsText) (E : Elem) :
    (E.sv "autocomplete" = .null → elementHolds orc E .autocomplete = false) ∧
    (staticTextValue (if E.has "href" then E.attr "href" else E.attr "xlink:href") = .null →
      elementHolds orc E .invalidAttribute = false) ∧
    (E.stv "alt" = .null → elementHolds orc E .imgRedundantAlt = false) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simp [elementHolds, h, isValidAutocomplete]
  · simp only [elementHolds]
    split <;> simp_all
  · simp [elementHolds, h]

/-- **a11y.img-redundant-alt**: the rule holds exactly for an `img` element without a spread whose
    `alt` is a static non-empty text with one of the words, unless `aria-hidden` has no value or
    the static value "true". -/
theorem imgRedundantAlt_iff (orc : JsText) (E : Elem) :
    elementHolds orc E .imgRedundantAlt = true ↔
      E.tag = "img" ∧ E.hasSpread = false ∧ E.sv "aria-hidden" ≠ .true_ ∧
        E.sv "aria-hidden" ≠ .str "true" ∧
        ∃ s, E.stv "alt" = .str s ∧ s ≠ "" ∧ orc.redundantAltWord s = true := by
  simp only [elementHolds, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Bool.not_eq_eq_eq_not,
    Bool.not_true]
  constructor
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    refine ⟨h1, h4, h2, h3, ?_⟩
    split at h5
    · rename_i s hs
      simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h5
      exact ⟨s, hs, by simpa using h5.1, h5.2⟩
    · cases h5
  · rintro ⟨h1, h4, h2, h3, s, hs, hne, hw⟩
    refine ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ?_⟩
    rw [hs]
    simp [hne, hw]

/-- `aria-hidden="false"`, `aria-hidden=""` and a dynamic or absent `aria-hidden` do not suppress
    the warning (a11y.img-redundant-alt). -/
theorem imgRedundantAlt_not_hidden (orc : JsText) (E : Elem) (s : String) (h1 : E.tag = "img")
    (h2 : E.hasSpread = false) (hs : E.stv "alt" = .str s) (hne : s ≠ "")
    (hw : orc.redundantAltWord s = true)
    (hh : E.sv "aria-hidden" = .str "false" ∨ E.sv "aria-hidden" = .str "" ∨
      E.sv "aria-hidden" = .null) : elementHolds orc E .imgRedundantAlt = true := by
  rw [imgRedundantAlt_iff]
  refine ⟨h1, h2, ?_, ?_, s, hs, hne, hw⟩ <;> rcases hh with h | h | h <;> rw [h] <;> simp

/-- a11y.attr.lowercase-name: the per-attribute checks of sec-a11y-per-attribute see the name of
    an attribute only through its lowercased name: two attributes with the same value and the
    same lowercased name give the same result for every rule but those of
    sec-a11y-role-property-checks, which use the exact name. -/
theorem attrHolds_lower (orc : JsText) (E : Elem) (a a' : Attribute) (r : Rule)
    (hn : orc.toLowerCase a.name = orc.toLowerCase a'.name) (hv : a.value = a'.value)
    (hr : r ≠ .supportsPropsExplicit ∧ r ≠ .supportsPropsImplicit) :
    attrHolds orc E r a = attrHolds orc E r a' := by
  have h1 : ariaValue a = ariaValue a' := by simp [ariaValue, staticValue, hv]
  have h2 : staticValue (some a) = staticValue (some a') := by simp [staticValue, hv]
  cases r <;> simp_all [attrHolds]

/-- The role tokens examined for an attribute depend only on its lowercased name and its value
    (a11y.attr.lowercase-name). -/
theorem tokensOf_lower (orc : JsText) (a a' : Attribute)
    (hn : orc.toLowerCase a.name = orc.toLowerCase a'.name) (hv : a.value = a'.value) :
    tokensOf orc a = tokensOf orc a' := by
  simp [tokensOf, staticValue, hn, hv]

/-! ## The warnings of one element -/

/-- The warnings of a checked element as a relation (sec-a11y-per-attribute,
    sec-a11y-element-checks): a per-attribute rule at a plain attribute, a per-token rule at a
    token of a plain attribute, or an element rule, whose condition holds. -/
inductive Emits (orc : JsText) (E : Elem) : Rule → Site → Prop where
  | attr {r : Rule} {i : Nat} {a : Attribute} : r ∈ attrRules → E.plain[i]? = some a →
      attrHolds orc E r a = true → Emits orc E r (.attr i)
  | token {r : Rule} {i j : Nat} {a : Attribute} {t : String} : r ∈ tokenRules →
      E.plain[i]? = some a → (tokensOf orc a)[j]? = some t → tokenHolds E r t = true →
      Emits orc E r (.token i j)
  | element {r : Rule} : r ∈ elementRules → elementHolds orc E r = true → Emits orc E r .element

/-- `elementWarnings` lists exactly the rules and sites of `Emits`. -/
theorem mem_elementWarnings (orc : JsText) (E : Elem) (r : Rule) (s : Site) :
    (r, s) ∈ elementWarnings orc E ↔ Emits orc E r s := by
  constructor
  · intro h
    simp only [elementWarnings, List.mem_append, List.mem_flatMap, List.mem_filterMap,
      Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨⟨a, i⟩, hai, h⟩ | ⟨r', hr', hh, rfl, rfl⟩
    · rw [List.mem_zipIdx_iff_getElem?] at hai
      rcases h with ⟨r', hr', hh, rfl, rfl⟩ | ⟨⟨t, j⟩, htj, r', hr', hh, rfl, rfl⟩
      · exact .attr hr' hai hh
      · rw [List.mem_zipIdx_iff_getElem?] at htj
        exact .token hr' hai htj hh
    · exact .element hr' hh
  · intro h
    cases h with
    | @attr i a hr ha hh =>
      refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨(a, i), List.mem_zipIdx_iff_getElem?.mpr ha, ?_⟩)
      exact List.mem_append_left _ (List.mem_filterMap.mpr ⟨r, hr, by simp [hh]⟩)
    | @token i j a t hr ha ht hh =>
      refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨(a, i), List.mem_zipIdx_iff_getElem?.mpr ha, ?_⟩)
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨(t, j), List.mem_zipIdx_iff_getElem?.mpr ht, ?_⟩)
      exact List.mem_filterMap.mpr ⟨r, hr, by simp [hh]⟩
    | element hr hh =>
      exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨r, hr, by simp [hh]⟩)

/-- The pairs of a `filterMap` that tags the rules of a list without repetition with one site are
    distinct. -/
theorem nodup_tagged (rs : List Rule) (hrs : rs.Nodup) (p : Rule → Bool) (s : Site) :
    (rs.filterMap (fun r => if p r then some (r, s) else none)).Nodup := by
  refine List.Pairwise.filterMap _ ?_ hrs
  intro a b hab x hx y hy
  simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hx hy
  rw [← hx.2, ← hy.2]
  intro h; exact hab (Prod.mk.inj h).1

/-- The indices of `zipIdx` are distinct. -/
theorem zipIdx_pairwise {α : Type} (l : List α) : l.zipIdx.Pairwise (fun x y => x.2 ≠ y.2) := by
  have h := List.nodup_range' (s := 0) (n := l.length)
  rw [← List.zipIdx_map_snd 0 l] at h
  exact List.pairwise_map.mp h

/-- `elementWarnings` lists no rule and site twice. -/
theorem nodup_elementWarnings (orc : JsText) (E : Elem) : (elementWarnings orc E).Nodup := by
  have hA : attrRules.Nodup := by decide
  have hT : tokenRules.Nodup := by decide
  have hE : elementRules.Nodup := by decide
  unfold elementWarnings
  rw [List.Nodup, List.pairwise_append]
  refine ⟨?_, nodup_tagged _ hE _ _, ?_⟩
  · rw [List.pairwise_flatMap]
    refine ⟨?_, ?_⟩
    · intro ⟨a, i⟩ _
      rw [List.pairwise_append]
      refine ⟨nodup_tagged _ hA _ _, ?_, ?_⟩
      · rw [List.pairwise_flatMap]
        refine ⟨fun _ _ => nodup_tagged _ hT _ _, ?_⟩
        refine (zipIdx_pairwise (tokensOf orc a)).imp ?_
        intro x y hxy u hu v hv
        simp only [List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq] at hu hv
        obtain ⟨_, _, _, rfl⟩ := hu
        obtain ⟨_, _, _, rfl⟩ := hv
        intro h; simp only [Prod.mk.injEq, Site.token.injEq] at h; exact hxy h.2.2
      · intro u hu v hv
        simp only [List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq] at hu
        obtain ⟨_, _, _, rfl⟩ := hu
        simp only [List.mem_flatMap, List.mem_filterMap, Option.ite_none_right_eq_some,
          Option.some.injEq] at hv
        obtain ⟨_, _, _, _, _, rfl⟩ := hv
        simp
    · refine (zipIdx_pairwise E.plain).imp ?_
      intro x y hxy u hu v hv
      simp only [List.mem_append, List.mem_flatMap, List.mem_filterMap,
        Option.ite_none_right_eq_some, Option.some.injEq] at hu hv
      intro h
      rcases hu with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;>
        rcases hv with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;>
        simp_all
  · intro u hu v hv
    simp only [List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq] at hv
    obtain ⟨_, _, _, rfl⟩ := hv
    simp only [List.mem_flatMap, List.mem_append, List.mem_filterMap,
      Option.ite_none_right_eq_some, Option.some.injEq] at hu
    rcases hu with ⟨_, _, ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩⟩ <;> simp

/-- An element of a list without repetitions occurs at most once. -/
theorem count_le_one_of_nodup {α : Type} [BEq α] [LawfulBEq α] {l : List α} (h : l.Nodup) (a : α) :
    l.count a ≤ 1 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.nodup_cons] at h
    rw [List.count_cons]
    by_cases hb : b = a
    · subst hb; simp [List.count_eq_zero.mpr h.1]
    · have := ih h.2; simp [hb, this]

/-- A list reports the warnings of an element when it lists every rule and site of `Emits`
    exactly once. -/
def Reports (orc : JsText) (E : Elem) (l : List (Rule × Site)) : Prop :=
  l.Nodup ∧ ∀ r s, (r, s) ∈ l ↔ Emits orc E r s

/-- `elementWarnings` lists every pair of `Emits` exactly once. `Emits` restates
    `elementWarnings` rule by rule with the same conditions (`attrHolds`, `tokenHolds`,
    `elementHolds`), so this and `reports_unique` are bookkeeping that holds by construction: they
    say that the list has no duplicates (each rule is emitted at most once per site), not that the
    conditions are those of the clause. -/
theorem reports_elementWarnings (orc : JsText) (E : Elem) :
    Reports orc E (elementWarnings orc E) :=
  ⟨nodup_elementWarnings orc E, mem_elementWarnings orc E⟩

/-- Two lists without duplicates with the same members are permutations of each other (true of
    any relation; see `reports_elementWarnings`). -/
theorem reports_unique (orc : JsText) (E : Elem) (l l' : List (Rule × Site))
    (h : Reports orc E l) (h' : Reports orc E l') : l.Perm l' := by
  rw [List.perm_ext_iff_of_nodup h.1 h'.1]
  intro ⟨r, s⟩
  rw [h.2, h'.2]

/-- Each element rule is emitted at most once per element (for example `a11y_figcaption_index`
    "once per `figure`", a11y.figcaption-index); by construction of `elementWarnings`. -/
theorem elementRule_once (orc : JsText) (E : Elem) (r : Rule) :
    (elementWarnings orc E).count (r, .element) ≤ 1 :=
  count_le_one_of_nodup (nodup_elementWarnings orc E) _

/-! ## The checked elements and the warnings of a component -/

set_option linter.unusedSimpArgs false in
/-- A property that holds of every checked element with any ignore data holds of every
    occurrence that the traversal of a fragment lists. -/
theorem occNodes_all (P : Occ → Prop)
    (hel : ∀ anc ign (e : Element), isChecked anc e = true → P ⟨⟨e, anc⟩, ign⟩)
    (anc : List Anc) (ign pend : List String) (ns : List Node) :
    ∀ o ∈ occNodes anc ign pend ns, P o := by
  revert anc ign pend ns
  apply occNodes.induct
    (motive_1 := fun anc ign pend ns => ∀ o ∈ occNodes anc ign pend ns, P o)
    (motive_2 := fun anc ign n => ∀ o ∈ occNode anc ign n, P o)
    (motive_3 := fun anc ign b => ∀ o ∈ occSnippet anc ign b, P o)
    (motive_4 := fun anc ign b => ∀ o ∈ occKey anc ign b, P o)
    (motive_5 := fun anc ign b => ∀ o ∈ occAwait anc ign b, P o)
    (motive_6 := fun anc ign b => ∀ o ∈ occClause anc ign b, P o)
    (motive_7 := fun anc ign b => ∀ o ∈ occOpt anc ign b, P o)
    (motive_8 := fun anc ign b => ∀ o ∈ occEach anc ign b, P o)
    (motive_9 := fun anc ign b => ∀ o ∈ occIf anc ign b, P o)
    (motive_10 := fun anc ign b => ∀ o ∈ occBranches anc ign b, P o)
    (motive_11 := fun anc ign b => ∀ o ∈ occBranch anc ign b, P o)
    (motive_12 := fun anc ign b => ∀ o ∈ occElement anc ign b, P o)
  all_goals intros
  all_goals first
    | (rename_i form name nsp attrs children ending sp ih o ho
       simp only [occElement, List.mem_append] at ho
       rcases ho with ho | ho
       · split at ho
         · rename_i hc
           simp only [List.mem_singleton] at ho
           subst ho
           exact hel _ _ _ hc
         · simp at ho
       · exact ih o ho)
    | (simp only [occNode, occElement, occIf, occBranches, occBranch, occOpt, occEach, occAwait,
        occClause, occKey, occSnippet, occNodes, List.mem_append, List.not_mem_nil,
        List.mem_singleton] at *
       try split at *
       all_goals (try (rename_i h; obtain h | h := h))
       all_goals (try (rename_i h; obtain h | h := h))
       all_goals (try simp_all)
       done)
    | (rename_i t _ _ h1 h2 h3 h4 h5 h6 o ho
       cases t <;> simp_all [occNode]
       done)
    | (rename_i n _ _ h3 h4 h5 h6 o ho
       cases n <;> simp_all [occNodes])

/-- a11y.scope.elements, a11y.scope.svelte-element, a11y.scope.not-components: every element
    whose checks are made is a regular element (neither a legacy `slot` element nor the `title`
    element of `svelte:head`) or a `svelte:element`; components and the other special elements
    are never checked. -/
theorem checkedElements_form (c : Component) :
    ∀ o ∈ checkedElements c, isChecked o.elem.anc o.elem.e = true ∧
      (o.elem.e.form = .regular ∨ o.elem.e.form = .special .element) := by
  apply occNodes_all
  intro anc ign e h
  refine ⟨h, ?_⟩
  show e.form = .regular ∨ e.form = .special .element
  simp only [isChecked, isRegular, Bool.or_eq_true, Bool.and_eq_true] at h
  generalize e.form = f at h ⊢
  rcases h with ⟨⟨h, _⟩, _⟩ | h
  · left
    cases f with
    | regular => rfl
    | special k => cases k <;> exact absurd h (by decide)
    | _ => exact absurd h (by decide)
  · right
    cases f with
    | special k => cases k <;> first | rfl | exact absurd h (by decide)
    | _ => exact absurd h (by decide)

/-! ### The `svelte-ignore` comments that apply to a checked element (sec-svelte-ignore-scope) -/

/-- Whether a node is a comment or a text node (sec-svelte-ignore-scope). -/
def commentOrText : Node → Bool
  | .comment _ | .text _ => true
  | _ => false

/-- The data of a node that is a `svelte-ignore` comment (sec-svelte-ignore), and none for any
    other node. -/
def ignoreData : Node → List String
  | .comment cm => if isIgnoreComment cm.data then [cm.data] else []
  | _ => []

/-- The data of the `svelte-ignore` comments that apply to the node that follows `pre` in its
    fragment (sec-svelte-ignore-scope): the comments that precede it in the same fragment with
    only comments and text nodes between, that is, those of the longest suffix of `pre` made of
    comments and text nodes, in order. -/
def applyingIgnores (pre : List Node) : List String :=
  ((pre.reverse.takeWhile commentOrText).reverse).flatMap ignoreData

/-- A node that is neither a comment nor a text node has no ignore data. -/
theorem ignoreData_of_not (n : Node) (h : commentOrText n = false) : ignoreData n = [] := by
  cases n <;> simp_all [commentOrText, ignoreData]

/-- `takeWhile` of a list with one more element at the end. -/
theorem takeWhile_snoc (q : Node → Bool) (l : List Node) (m : Node) :
    (l ++ [m]).takeWhile q = if l.all q then (if q m then l ++ [m] else l) else l.takeWhile q := by
  induction l with
  | nil => cases h : q m <;> simp [h]
  | cons x l ih =>
    cases hx : q x
    · simp [hx]
    · cases hm : q m <;> simp only [List.cons_append, List.takeWhile_cons, hx, ↓reduceIte, ih,
        List.all_cons, Bool.true_and, hm] <;> split <;> rfl

/-- `takeWhile` of a list whose elements all satisfy the predicate. -/
theorem takeWhile_all (q : Node → Bool) (l : List Node) (h : l.all q = true) : l.takeWhile q = l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp_all

/-- `applyingIgnores` of a longer prefix. -/
theorem applyingIgnores_cons (m : Node) (pre : List Node) :
    applyingIgnores (m :: pre) =
      if pre.all commentOrText then ignoreData m ++ applyingIgnores pre else applyingIgnores pre := by
  unfold applyingIgnores
  rw [List.reverse_cons, takeWhile_snoc]
  by_cases ha : pre.all commentOrText = true
  · have ha' : pre.reverse.all commentOrText = true := by simpa using ha
    rw [takeWhile_all _ _ ha']
    cases hm : commentOrText m
    · simp [ha, ha', ignoreData_of_not m hm]
    · simp [ha, ha']
  · have ha' : pre.reverse.all commentOrText = false := by simpa using ha
    simp [ha, ha']

/-- sec-svelte-ignore-scope: comments and text nodes are not checked elements and contain
    none. -/
theorem occNodes_cot (anc : List Anc) (ign : List String) (ns : List Node) (h : ns.all commentOrText = true) :
    ∀ pend, occNodes anc ign pend ns = [] := by
  induction ns with
  | nil => intro; simp [occNodes]
  | cons n ns ih =>
    intro pend
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases n <;> simp_all [commentOrText, occNodes]

/-- `occNodes_split` with pending comment data. -/
theorem occNodes_append_gen (anc : List Anc) (ign : List String) (n : Node)
    (hn : commentOrText n = false) (post : List Node) (pre : List Node) :
    ∀ pend, occNodes anc ign pend (pre ++ n :: post) =
      occNodes anc ign pend pre ++
        occNode anc (ign ++ ((if pre.all commentOrText then pend else []) ++ applyingIgnores pre)) n ++
        occNodes anc ign [] post := by
  induction pre with
  | nil =>
    intro pend
    cases n <;> simp_all [commentOrText, occNodes, applyingIgnores]
  | cons m pre ih =>
    intro pend
    rw [applyingIgnores_cons]
    cases m with
    | comment cm =>
      simp only [List.cons_append, occNodes, ih, List.all_cons, commentOrText, Bool.true_and]
      by_cases ha : pre.all commentOrText = true
      · simp only [ha, ↓reduceIte, ignoreData]
        split <;> simp
      · simp [ha]
    | text t =>
      simp only [List.cons_append, occNodes, ih, List.all_cons, commentOrText, Bool.true_and]
      by_cases ha : pre.all commentOrText = true
      · simp [ha, ignoreData]
      · simp [ha]
    | _ =>
      simp only [List.cons_append, occNodes, ih, List.all_cons, commentOrText, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_assoc]
      split <;> simp [ignoreData]

/-- sec-svelte-ignore-scope, markup.ignore.text-between, markup.ignore.not-siblings, a11y.ignore:
    in a fragment, the checked elements in and under a node `n` that is neither a comment nor a
    text node receive, besides the inherited data `ign`, exactly the data of the `svelte-ignore`
    comments that apply to `n` (`applyingIgnores` of the nodes before it); the nodes before and
    after `n` are traversed independently, so a comment does not apply past the first such node
    that follows it. With `occNodes_cot` this determines `occNodes` on every fragment. -/
theorem occNodes_split (anc : List Anc) (ign : List String) (pre : List Node) (n : Node)
    (post : List Node) (hn : commentOrText n = false) :
    occNodes anc ign [] (pre ++ n :: post) =
      occNodes anc ign [] pre ++ occNode anc (ign ++ applyingIgnores pre) n ++ occNodes anc ign [] post := by
  rw [occNodes_append_gen anc ign n hn post pre []]
  simp

/-- An occurrence with the data `pre` of enclosing comments added in front. -/
def addIgn (pre : List String) (o : Occ) : Occ := ⟨o.elem, pre ++ o.ignores⟩

/-- sec-svelte-ignore-scope ("A node inherits the ignored codes of every enclosing node"),
    markup.ignore.suppress: the data that a fragment inherits from the nodes that enclose it is
    added, unchanged, to the data of every checked element in it, at any depth (inside elements,
    blocks, snippets and the children of components). -/
theorem occNodes_inherit (anc : List Anc) (ign pend : List String) (ns : List Node) :
    ∀ pre, occNodes anc (pre ++ ign) pend ns = (occNodes anc ign pend ns).map (addIgn pre) := by
  revert anc ign pend ns
  apply occNodes.induct
    (motive_1 := fun anc ign pend ns => ∀ pre, occNodes anc (pre ++ ign) pend ns = (occNodes anc ign pend ns).map (addIgn pre))
    (motive_2 := fun anc ign n => ∀ pre, occNode anc (pre ++ ign) n = (occNode anc ign n).map (addIgn pre))
    (motive_3 := fun anc ign b => ∀ pre, occSnippet anc (pre ++ ign) b = (occSnippet anc ign b).map (addIgn pre))
    (motive_4 := fun anc ign b => ∀ pre, occKey anc (pre ++ ign) b = (occKey anc ign b).map (addIgn pre))
    (motive_5 := fun anc ign b => ∀ pre, occAwait anc (pre ++ ign) b = (occAwait anc ign b).map (addIgn pre))
    (motive_6 := fun anc ign b => ∀ pre, occClause anc (pre ++ ign) b = (occClause anc ign b).map (addIgn pre))
    (motive_7 := fun anc ign b => ∀ pre, occOpt anc (pre ++ ign) b = (occOpt anc ign b).map (addIgn pre))
    (motive_8 := fun anc ign b => ∀ pre, occEach anc (pre ++ ign) b = (occEach anc ign b).map (addIgn pre))
    (motive_9 := fun anc ign b => ∀ pre, occIf anc (pre ++ ign) b = (occIf anc ign b).map (addIgn pre))
    (motive_10 := fun anc ign b => ∀ pre, occBranches anc (pre ++ ign) b = (occBranches anc ign b).map (addIgn pre))
    (motive_11 := fun anc ign b => ∀ pre, occBranch anc (pre ++ ign) b = (occBranch anc ign b).map (addIgn pre))
    (motive_12 := fun anc ign b => ∀ pre, occElement anc (pre ++ ign) b = (occElement anc ign b).map (addIgn pre))
  all_goals intros
  all_goals (simp only [occNodes, occNode, occElement, occIf, occBranches, occBranch, occOpt, occEach,
    occAwait, occClause, occKey, occSnippet, List.map_append, List.map_nil, List.append_assoc] at *)
  all_goals (try split) <;> simp_all [addIgn]

/-- sec-svelte-ignore-scope: the checked elements under an element `e` (in its fragment, at any
    depth) carry the data of the comments that apply to `e` (or that `e` inherits), followed by
    the data of the comments inside. -/
theorem occElement_children (anc : List Anc) (ign : List String) (e : Element) :
    occElement anc ign e = (if isChecked anc e then [⟨⟨e, anc⟩, ign⟩] else []) ++
      (occNodes (childAnc e anc) [] [] e.children).map (addIgn ign) := by
  obtain ⟨form, name, nsp, attrs, children, ending, sp⟩ := e
  have := occNodes_inherit (Anc.element form name (attrNames attrs) :: anc) [] [] children ign
  simp only [List.append_nil] at this
  simp only [occElement, childAnc, this]

/-- The warnings of a component (a11y.ignore, a11y.scope.custom-renderer): a warning is reported
    exactly when the component is not compiled for a renderer module and some checked element
    emits a rule (`Emits`) whose code the `svelte-ignore` comments that apply to that element do
    not ignore; it is reported with the code of the rule, at that element. -/
theorem mem_a11yWarnings (runes : Bool) (orc : JsText) (ren : RendererModule) (c : Component)
    (d : A11yDiag) :
    d ∈ a11yWarnings runes orc ren c ↔ (∀ s, ren ≠ .module s) ∧
      ∃ o ∈ checkedElements c, ∃ r s, Emits orc o.elem r s ∧ ignored runes o.ignores r.code = false ∧
        d = ⟨r.code, o.elem.e.span⟩ := by
  unfold a11yWarnings
  cases ren with
  | module m => simp
  | unset | null =>
    simp only [a11yRaw, List.mem_filterMap, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨w, ⟨o, ho, ⟨r, s⟩, hrs, rfl⟩, hw⟩
      split at hw
      · cases hw
      · rename_i hi
        refine ⟨by simp, o, ho, r, s, (mem_elementWarnings orc o.elem r s).mp hrs, by simpa using hi, ?_⟩
        exact (Option.some.inj hw).symm
    · rintro ⟨_, o, ho, r, s, he, hi, rfl⟩
      refine ⟨⟨r, s, o.elem.e.span, o.ignores⟩, ⟨o, ho, (r, s), (mem_elementWarnings orc o.elem r s).mpr he, rfl⟩, ?_⟩
      simp [hi]

/-- a11y.scope.custom-renderer: a component compiled for a renderer module has no warnings of the
    clause. -/
theorem a11yWarnings_module (runes : Bool) (orc : JsText) (c : Component) (m : String) :
    a11yWarnings runes orc (.module m) c = [] := rfl

/-- a11y.scope.custom-renderer: when the `experimental.customRenderer` option is unset,
    ComponentRendererModule returns unset and the checks are performed. -/
theorem rendererModule_unset (syn : JsSyntax) (c : Component) :
    rendererModule syn .unset c = .unset := rfl

/-- a11y.scope.custom-renderer: when the option is `true` and `<svelte:options>` has no
    `customRenderer` attribute, ComponentRendererModule returns null and the checks are
    performed. -/
theorem rendererModule_true (syn : JsSyntax) (c : Component)
    (h : ∀ e ∈ c.options, ∀ a, AttrItem.attribute a ∈ e.attributes → a.name ≠ "customRenderer") :
    rendererModule syn .true_ c = .null := by
  unfold rendererModule
  dsimp only
  split
  · rename_i a ha
    obtain ⟨e, he, hea⟩ := List.exists_of_findSome?_eq_some ha
    obtain ⟨item, hi, hia⟩ := List.exists_of_findSome?_eq_some hea
    cases item with
    | «attribute» a' =>
      simp only at hia
      split at hia
      · rename_i hn
        cases hia
        exact absurd (by simpa using hn) (h e he a hi)
      · cases hia
    | _ => simp at hia
  · rfl

/-- a11y.scope.not-components and a11y.ignore: every warning of a component is reported at a
    checked element, which is a regular element or a `svelte:element`. -/
theorem a11yWarnings_scope (runes : Bool) (orc : JsText) (ren : RendererModule) (c : Component) :
    ∀ d ∈ a11yWarnings runes orc ren c, ∃ o ∈ checkedElements c, d.span = o.elem.e.span ∧
      (o.elem.e.form = .regular ∨ o.elem.e.form = .special .element) := by
  intro d hd
  obtain ⟨_, o, ho, r, s, _, _, rfl⟩ := (mem_a11yWarnings runes orc ren c d).mp hd
  exact ⟨o, ho, rfl, (checkedElements_form c o ho).2⟩

/-- a11y.aria-type.id-reserved: `a11y_incorrect_aria_attribute_type_id` is never reported. -/
theorem a11yWarnings_not_typeId (runes : Bool) (orc : JsText) (ren : RendererModule) (c : Component) :
    ∀ d ∈ a11yWarnings runes orc ren c, d.code ≠ .a11y_incorrect_aria_attribute_type_id := by
  intro d hd
  obtain ⟨_, o, _, r, s, _, _, rfl⟩ := (mem_a11yWarnings runes orc ren c d).mp hd
  exact rule_code_ne_typeId r

/-- a11y.ignore, as a corollary of `mem_a11yWarnings`: a warning that a checked element emits is
    reported for that element unless the comments of that element (its `ignores`, which
    `occNodes_split`, `occNodes_inherit` and `occElement_children` characterize) ignore its code;
    comments that apply to other elements do not matter. -/
theorem a11yWarnings_ignored (runes : Bool) (orc : JsText) (ren : RendererModule) (c : Component)
    (o : Occ) (ho : o ∈ checkedElements c) (r : Rule) (s : Site) (he : Emits orc o.elem r s)
    (hn : ∀ s, ren ≠ .module s) :
    (⟨r.code, o.elem.e.span⟩ : A11yDiag) ∈ a11yWarnings runes orc ren c ∨
      ignored runes o.ignores r.code = true := by
  cases hi : ignored runes o.ignores r.code
  · exact Or.inl ((mem_a11yWarnings runes orc ren c _).mpr ⟨hn, o, ho, r, s, he, hi, rfl⟩)
  · exact Or.inr rfl

/-- A lemma for `a11yCheck_options`: the mode enters `a11yWarnings` only through `ignored`, so two
    modes in which the comments of every checked element ignore the same codes give the same
    warnings. (The hypothesis is that agreement; the content of a11y.mode-independent is
    `a11yCheck_options`.) -/
theorem a11yWarnings_mode (orc : JsText) (ren : RendererModule) (c : Component) (runes runes' : Bool)
    (h : ∀ o ∈ checkedElements c, ∀ code, ignored runes o.ignores code = ignored runes' o.ignores code) :
    a11yWarnings runes orc ren c = a11yWarnings runes' orc ren c := by
  unfold a11yWarnings
  cases ren with
  | module => rfl
  | unset | null =>
    simp only [a11yRaw]
    generalize checkedElements c = l at h
    induction l with
    | nil => rfl
    | cons o l ih =>
      simp only [List.flatMap_cons, List.filterMap_append]
      rw [ih (fun o' ho' => h o' (List.mem_cons_of_mem _ ho'))]
      congr 1
      have ho := h o List.mem_cons_self
      generalize elementWarnings orc o.elem = ws
      induction ws with
      | nil => rfl
      | cons w ws ihw => simp only [List.map_cons, List.filterMap_cons, ho, ihw]

/-- Comments without data ignore nothing. -/
theorem ignored_nil (runes : Bool) (code : A11yCode) : ignored runes [] code = false := rfl

/-- The definition of `a11yCheck`: the compile options enter only through the mode
    (DetermineComponentMode) and the renderer option through ComponentRendererModule. -/
theorem a11yCheck_eq (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (orc : JsText)
    (opt : RendererOption) (c : Component) :
    a11yCheck syn st o orc opt c =
      a11yWarnings (determineMode syn st o c == .runes) orc (rendererModule syn opt c) c := rfl

/-- a11y.mode-independent: for a component in which no `svelte-ignore` comment applies to any
    checked element, the warnings are the same for any two compile options `o` and `o'` (in
    particular in runes and in legacy mode, and with or without `customElement` and
    `experimental.async`); the options other than these and the renderer option are not inputs
    of `a11yCheck` at all. -/
theorem a11yCheck_options (syn : JsSyntax) (st : JsStatic) (o o' : CheckOptions) (orc : JsText)
    (opt : RendererOption) (c : Component) (h : ∀ x ∈ checkedElements c, x.ignores = []) :
    a11yCheck syn st o orc opt c = a11yCheck syn st o' orc opt c := by
  unfold a11yCheck
  apply a11yWarnings_mode
  intro x hx code
  simp [h x hx, ignored]

/-- a11y.scope.custom-renderer: when the `experimental.customRenderer` option is a String `s`
    (any String, including the empty String) and `<svelte:options>` has no `customRenderer`
    attribute, ComponentRendererModule returns `s` and there is no warning of the clause. -/
theorem a11yCheck_renderer_module (syn : JsSyntax) (st : JsStatic) (o : CheckOptions)
    (orc : JsText) (s : String) (c : Component)
    (h : ∀ e ∈ c.options, ∀ a, AttrItem.attribute a ∈ e.attributes → a.name ≠ "customRenderer") :
    a11yCheck syn st o orc (.module s) c = [] := by
  have : rendererModule syn (.module s) c = .module s := by
    unfold rendererModule
    dsimp only
    split
    · rename_i a ha
      obtain ⟨e, he, hea⟩ := List.exists_of_findSome?_eq_some ha
      obtain ⟨item, hi, hia⟩ := List.exists_of_findSome?_eq_some hea
      cases item with
      | «attribute» a' =>
        simp only at hia
        split at hia
        · rename_i hn
          cases hia
          exact absurd (by simpa using hn) (h e he a hi)
        · cases hia
      | _ => simp at hia
    · rfl
  simp [a11yCheck, this, a11yWarnings]

/-- a11y.warning-filter: a warning is reported exactly when it is a warning of the clause and the
    filter keeps it. -/
theorem mem_a11yReported (keep : A11yDiag → Bool) (ds : List A11yDiag) (d : A11yDiag) :
    d ∈ a11yReported keep ds ↔ d ∈ ds ∧ keep d = true := by
  simp [a11yReported]

/-! ## Examples of the clause, decided by the kernel -/

/-- An empty span. -/
def sp0 : Span := ⟨0, 0⟩

/-- An attribute with a static double-quoted value. -/
def exAttr (n v : String) : AttrItem := .attribute ⟨n, sp0, .chunks .double [.text v v sp0], sp0⟩

/-- A regular element at the top level. -/
def exElem (name : String) (attrs : List AttrItem) (children : List Node := []) : Elem :=
  ⟨⟨.regular, name, sp0, attrs, children, .endTag, sp0⟩, []⟩

/-- The oracle of a table without entries (ASCII lowercase; every string converts to NaN). -/
def exOrc : JsText := TextTable.toJsText {}

/-- The rules of the warnings of an element. -/
def exRules (E : Elem) : List Rule := (elementWarnings exOrc E).map (·.1)

/-- sec-a11y-role-checks: `<button role="button button">` emits `a11y_no_redundant_roles` twice,
    once per token. -/
theorem example_redundant_twice :
    (exRules (exElem "button" [exAttr "role" "button button"] [.text ⟨"x", "x", sp0⟩])).count
      .redundantRole = 2 := by decide +kernel

/-- a11y.role.effective: in `role="switch checkbox"` the role is `switch`, and in
    `role="button link"` it is `button`; `role="WIDGET"` and `role="bogus widget"` have the
    effective roles `WIDGET` and `bogus widget`. -/
theorem example_effective :
    effectiveRole (exElem "div" [exAttr "role" "switch checkbox"]) = some "switch" ∧
    effectiveRole (exElem "div" [exAttr "role" "button link"]) = some "button" ∧
    effectiveRole (exElem "div" [exAttr "role" "WIDGET"]) = some "WIDGET" ∧
    effectiveRole (exElem "div" [exAttr "role" "bogus widget"]) = some "bogus widget" := by
  decide +kernel

/-- a11y.role.tokens: only ASCII letters are lowercased, so `lin\u{212A}` (with U+212A KELVIN
    SIGN) is not `link` and is reported as an unknown role. -/
theorem example_kelvin :
    .unknownRole ∈ exRules (exElem "div" [exAttr "role" "lin\u212A"]) := by decide +kernel

/-- a11y.prototype-names: `<constructor></constructor>` has no warning. -/
theorem example_prototype_names : exRules (exElem "constructor" []) = [] := by decide +kernel

/-- a11y.attr.exact-name: `<img ALT="photo">` has no attribute named `alt` and is reported with
    `a11y_missing_attribute`. -/
theorem example_exact_name :
    exRules (exElem "img" [exAttr "ALT" "photo"]) = [.missingRequired] := by decide +kernel

/-- An element node with children. -/
def exNode (name : String) (children : List Node) (sp : Span := sp0) : Node :=
  .element ⟨.regular, name, sp0, [], children, .endTag, sp⟩
/-- A text node. -/
def exText (s : String) : Node := .text ⟨s, s, sp0⟩
/-- A `svelte-ignore` comment node. -/
def exIgnore (code : String) : Node := .comment ⟨" svelte-ignore " ++ code ++ " ", sp0⟩
/-- A component with only a fragment. -/
def exComponent (f : Fragment) : Component := ⟨"", false, [], [], [], f⟩

/-- The span of the `figure` element of `example_ignore_figure`. -/
def figSpan : Span := ⟨1, 2⟩

/-- a11y.ignore: `a11y_figcaption_index` results from the checks of the `figure` element, so a
    `svelte-ignore` comment before the `figure` suppresses it, and one placed directly before the
    `figcaption` does not (in both modes). -/
theorem example_ignore_figure (runes : Bool) :
    a11yWarnings runes exOrc .unset (exComponent [exIgnore "a11y_figcaption_index",
      exNode "figure" [exNode "p" [exText "p"], exNode "figcaption" [exText "c"], exNode "p" [exText "p"]] figSpan]) = [] ∧
    a11yWarnings runes exOrc .unset (exComponent [
      exNode "figure" [exNode "p" [exText "p"], exIgnore "a11y_figcaption_index", exNode "figcaption" [exText "c"], exNode "p" [exText "p"]] figSpan]) =
      [⟨.a11y_figcaption_index, figSpan⟩] := by
  cases runes <;> decide +kernel

end SvelteStatic.A11y
