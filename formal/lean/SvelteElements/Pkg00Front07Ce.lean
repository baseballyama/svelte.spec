/-
  Annex D.12 (SvelteElements), package "00-front-07": the custom elements profile
  (conformance.profile.custom-elements, conformance.profile.custom-elements.gated).
-/
import SvelteElements.Pkg00Front07

namespace SvelteElements.Pkg00Front07

open SvelteCore SvelteStatic SvelteStatic.Unified SvelteStatic.Pkg08Async01
open SvelteStatic.Pkg91AnnexBLegacy03 (withoutAttribute withOption get_withOption get_withOption_ne)
open SvelteElements.Pkg19CustomElements02 (xctx ofCompile_ceOption IsNull Attr optionsAttr_attr missing_iff)
open SvelteElements.Pkg22CustomRenderers02 (Clean.customElementDiags)

/-! ## The valid values -/

/-- A valid tag name (sec-validatecustomelementtagname): the empty String (implementation-defined,
    Annex E), or an ASCII lower-case letter followed by characters of TagNameRegExp, one of them `-`,
    that is not a reserved name. -/
def ValidName (s : String) : Prop :=
  s = "" ∨ (∃ ch rest, s.toList = ch :: rest ∧ ('a' ≤ ch ∧ ch ≤ 'z') ∧
    (∀ x ∈ rest, XCtx.isTagNameChar x = true) ∧ '-' ∈ rest) ∧ s ∉ XCtx.reservedTagNames

/-- An object literal without spreads and with identifier keys only (options.ce.object-shape). -/
def PlainObject (ps : List JsProperty) : Prop :=
  ∀ p ∈ ps, p.form ≠ .spread ∧ ∃ n, p.key = .name n

/-- One option of a prop (options.ce.props): `type`, `reflect` or `attribute`, with a literal of the
    kind that it needs. -/
def ValidPropOption (syn : JsSyntax) (r : JsProperty) : Prop :=
  (r.key = .name "type" ∧ ∃ s, syn.shape r.value = .literal (.string s) ∧
    s ∈ ["String", "Number", "Boolean", "Array", "Object"]) ∨
  (r.key = .name "reflect" ∧ ∃ b, syn.shape r.value = .literal (.boolean b)) ∨
  (r.key = .name "attribute" ∧ ∃ s, syn.shape r.value = .literal (.string s))

/-- A valid object literal (sec-readcustomelementoption): the properties `tag`, `props` and `shadow`,
    where they are present, have valid values. -/
structure ValidObject (syn : JsSyntax) (ps : List JsProperty) : Prop where
  plain : PlainObject ps
  tag : ∀ p, XCtx.propNamed ps "tag" = some p →
    ∃ s, syn.shape p.value = .literal (.string s) ∧ ValidName s
  props : ∀ p, XCtx.propNamed ps "props" = some p → ∃ es, syn.shape p.value = .object es ∧
    PlainObject es ∧ ∀ e ∈ es, ∃ qs, syn.shape e.value = .object qs ∧ PlainObject qs ∧
      ∀ r ∈ qs, ValidPropOption syn r
  shadow : ∀ p, XCtx.propNamed ps "shadow" = some p →
    syn.shape p.value = .literal (.string "open") ∨ syn.shape p.value = .literal (.string "none") ∨
      ∃ qs, syn.shape p.value = .object qs

/-- The valid values of the attribute `customElement` of `<svelte:options>`
    (sec-svelte-options-custom-element, conformance.profile.custom-elements.gated): the empty value,
    one static text that is a valid tag name, `null`, or a valid object literal. In particular the
    attribute without a value, a text with an expression, and every other expression are not valid. -/
inductive ValidValue (syn : JsSyntax) : AttrValue → Prop
  | empty {v} : v ≠ .boolean → v.chunkList = [] → ValidValue syn v
  | tag {v raw d sp} : v.chunkList = [.text raw d sp] → ValidName d → ValidValue syn v
  | null {v e sp} : v.chunkList.head? = some (.expression e sp) → syn.bareShape e = .literal .null →
      ValidValue syn v
  | object {v e sp ps} : v.chunkList.head? = some (.expression e sp) → syn.bareShape e = .object ps →
      ValidObject syn ps → ValidValue syn v

/-- The codes of an invalid value (sec-readcustomelementoption). -/
def valueCodes : List XCode :=
  [.svelte_options_invalid_customelement, .svelte_options_invalid_tagname,
   .svelte_options_reserved_tagname, .svelte_options_invalid_customelement_props,
   .svelte_options_invalid_customelement_shadow]

theorem validateTagName_iff (s : String) : XCtx.validateTagName (some s) = none ↔ ValidName s := by
  unfold XCtx.validateTagName ValidName XCtx.matchesTagName
  dsimp only
  cases hs : s.toList with
  | nil =>
    have : s = "" := by rw [← String.toList_inj]; exact hs
    subst this
    simp
  | cons ch rest =>
    have hne : s ≠ "" := by rintro rfl; cases hs
    have : s.isEmpty = false := by simpa using hne
    simp only [this, Bool.false_eq_true, ↓reduceIte, hne, false_or]
    by_cases hr : s ∈ XCtx.reservedTagNames
    · simp only [hr, not_true_eq_false, and_false, iff_false]
      split
      · simp
      · simp [hr]
    · simp [hr, and_assoc]

theorem validateTagName_code {t : Option String} {e : XCode} (h : XCtx.validateTagName t = some e) :
    e ∈ valueCodes := by
  unfold XCtx.validateTagName at h
  split at h
  · cases h; decide
  · split at h
    · cases h
    · split at h
      · cases h; decide
      · split at h <;> cases h; decide

theorem plain_iff (ps : List JsProperty) : ps.all XCtx.plainProp = true ↔ PlainObject ps := by
  rw [List.all_eq_true]
  refine forall_congr' fun p => forall_congr' fun _ => ?_
  unfold XCtx.plainProp
  rw [Bool.and_eq_true]
  refine and_congr ?_ ?_
  · cases p.form <;> simp [bne] <;> rfl
  · cases p.key <;> simp

theorem validPropOption_iff (y : XCtx) (r : JsProperty) :
    y.validPropOption r = true ↔ ValidPropOption y.x.syn r := by
  unfold XCtx.validPropOption ValidPropOption XCtx.propValueShape
  split <;> rename_i h1 h2
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]
  · rename_i h3
    simp only [Bool.false_eq_true, false_iff]
    rintro (⟨h, s, hs, _⟩ | ⟨h, b, hs⟩ | ⟨h, s, hs⟩)
    · exact h3 s h hs
    · exact h1 b h hs
    · exact h2 s h hs

/-- The errors of ReadCustomElementOption for an object literal, in their order. -/
theorem steps_iff (A P S : Bool) (T : Option XCode) (e1 e2 e3 : XCode) (ps : List JsProperty) :
    (∃ r, (if !A then Except.error e1 else match T with
      | some c => .error c
      | none => if !P then .error e2 else if !S then .error e3 else .ok (some ps)) =
        (Except.ok r : Except XCode (Option (List JsProperty)))) ↔
      A = true ∧ T = none ∧ P = true ∧ S = true := by
  cases A <;> cases T <;> cases P <;> cases S <;> simp

theorem steps_code (L : List XCode) (A P S : Bool) (T : Option XCode) (e1 e2 e3 : XCode)
    (ps : List JsProperty) (h1 : e1 ∈ L) (h2 : e2 ∈ L) (h3 : e3 ∈ L) (hT : ∀ c, T = some c → c ∈ L)
    {e : XCode} (h : (if !A then Except.error e1 else match T with
      | some c => .error c
      | none => if !P then .error e2 else if !S then .error e3 else .ok (some ps)) =
        (Except.error e : Except XCode (Option (List JsProperty)))) : e ∈ L := by
  cases A <;> cases T <;> cases P <;> cases S <;> simp_all

/-- The step of ReadCustomElementOption for an object literal. -/
theorem object_iff (y : XCtx) (ps : List JsProperty) :
    (∃ r, (if !ps.all XCtx.plainProp then Except.error XCode.svelte_options_invalid_customelement else
        let tagErr := match XCtx.propNamed ps "tag" with
          | some p => match y.propValueShape p with
            | .literal (.string s) => XCtx.validateTagName (some s)
            | _ => some .svelte_options_invalid_tagname
          | none => none
        match tagErr with
        | some c => .error c
        | none =>
        let propsOk := match XCtx.propNamed ps "props" with
          | some p => match y.propValueShape p with
            | .object entries => entries.all (fun q =>
                XCtx.plainProp q && match y.propValueShape q with
                  | .object qs => qs.all (fun r => XCtx.plainProp r && y.validPropOption r)
                  | _ => false)
            | _ => false
          | none => true
        if !propsOk then .error .svelte_options_invalid_customelement_props else
        let shadowOk := match XCtx.propNamed ps "shadow" with
          | some p => match y.propValueShape p with
            | .literal (.string "open") | .literal (.string "none") | .object _ => true
            | _ => false
          | none => true
        if !shadowOk then .error .svelte_options_invalid_customelement_shadow else
        .ok (some ps)) = Except.ok r) ↔ ValidObject y.x.syn ps := by
  have ht : (match XCtx.propNamed ps "tag" with
          | some p => match y.propValueShape p with
            | .literal (.string s) => XCtx.validateTagName (some s)
            | _ => some .svelte_options_invalid_tagname
          | none => none) = none ↔ ∀ p, XCtx.propNamed ps "tag" = some p →
      ∃ s, y.x.syn.shape p.value = .literal (.string s) ∧ ValidName s := by
    cases XCtx.propNamed ps "tag" with
    | none => simp
    | some p =>
      simp only [Option.some.injEq, forall_eq']
      unfold XCtx.propValueShape
      split
      · rename_i s hs
        rw [hs, validateTagName_iff]
        simp
      · rename_i hs
        simp only [reduceCtorEq, false_iff]
        rintro ⟨s, h, _⟩; exact hs s h
  have hp : (match XCtx.propNamed ps "props" with
          | some p => match y.propValueShape p with
            | .object entries => entries.all (fun q =>
                XCtx.plainProp q && match y.propValueShape q with
                  | .object qs => qs.all (fun r => XCtx.plainProp r && y.validPropOption r)
                  | _ => false)
            | _ => false
          | none => true) = true ↔ ∀ p, XCtx.propNamed ps "props" = some p →
      ∃ es, y.x.syn.shape p.value = .object es ∧
      PlainObject es ∧ ∀ e ∈ es, ∃ qs, y.x.syn.shape e.value = .object qs ∧ PlainObject qs ∧
        ∀ r ∈ qs, ValidPropOption y.x.syn r := by
    cases XCtx.propNamed ps "props" with
    | none => simp
    | some p =>
      simp only [Option.some.injEq, forall_eq']
      unfold XCtx.propValueShape
      split
      · rename_i es hs
        rw [hs]
        simp only [ExprShape.object.injEq, exists_eq_left']
        rw [← plain_iff, List.all_eq_true, List.all_eq_true, ← forall_and]
        refine forall_congr' fun e => ?_
        rw [← imp_and]
        refine imp_congr_right fun _ => ?_
        rw [Bool.and_eq_true]
        refine and_congr_right fun _ => ?_
        split
        · rename_i qs hq
          rw [hq]
          simp only [ExprShape.object.injEq, exists_eq_left']
          rw [← plain_iff, List.all_eq_true, List.all_eq_true, ← forall_and]
          refine forall_congr' fun r => ?_
          rw [← imp_and, Bool.and_eq_true, validPropOption_iff]
        · rename_i hq
          simp only [Bool.false_eq_true, false_iff]
          rintro ⟨qs, h, _⟩; exact hq qs h
      · rename_i hs
        simp only [Bool.false_eq_true, false_iff]
        rintro ⟨es, h, _⟩; exact hs es h
  have hs : (match XCtx.propNamed ps "shadow" with
          | some p => match y.propValueShape p with
            | .literal (.string "open") | .literal (.string "none") | .object _ => true
            | _ => false
          | none => true) = true ↔ ∀ p, XCtx.propNamed ps "shadow" = some p →
      y.x.syn.shape p.value = .literal (.string "open") ∨
      y.x.syn.shape p.value = .literal (.string "none") ∨
      ∃ qs, y.x.syn.shape p.value = .object qs := by
    cases XCtx.propNamed ps "shadow" with
    | none => simp
    | some p =>
      simp only [Option.some.injEq, forall_eq']
      unfold XCtx.propValueShape
      split
      · rename_i h; simp [h]
      · rename_i h; simp [h]
      · rename_i h; simp [h]
      · rename_i h1 h2 h3
        simp only [Bool.false_eq_true, false_iff]
        rintro (h | h | ⟨qs, h⟩)
        · exact h1 h
        · exact h2 h
        · exact h3 qs h
  refine (steps_iff (ps.all XCtx.plainProp) _ _ _ _ _ _ ps).trans ?_
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨(plain_iff ps).mp h1, ht.mp h2, hp.mp h3, hs.mp h4⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨(plain_iff ps).mpr h1, ht.mpr h2, hp.mpr h3, hs.mpr h4⟩

/-- **`XCtx.readCustomElement` accepts exactly the valid values** (sec-readcustomelementoption). -/
theorem readCustomElement_iff (y : XCtx) (a : Attribute) :
    (∃ r, y.readCustomElement a = .ok r) ↔ ValidValue y.x.syn a.value := by
  unfold XCtx.readCustomElement
  split
  · rename_i hv
    refine iff_of_false (by simp) ?_
    rw [hv]
    intro h
    cases h with
    | empty h _ => exact h rfl
    | tag h _ => cases h
    | null h _ => cases h
    | object h _ _ => cases h
  · rename_i hne
    split
    · rename_i hc
      exact iff_of_true ⟨_, rfl⟩ (.empty hne (by simpa using hc))
    · rename_i raw d sp hc
      dsimp only
      have key : (y.x.staticOptionValue a.value = .str d ∧ a.value.chunkList = [.text raw d sp]) ∨
          (y.x.staticOptionValue a.value = .none ∧
            ∀ raw d sp, a.value.chunkList ≠ [.text raw d sp]) := by
        unfold Ctx.staticOptionValue
        cases hl : a.value.chunkList with
        | nil => rw [hl] at hc; cases hc
        | cons x l =>
          rw [hl] at hc
          simp only [List.head?_cons, Option.some.injEq] at hc
          subst hc
          cases l with
          | nil => exact .inl ⟨rfl, rfl⟩
          | cons z l => exact .inr ⟨rfl, by simp⟩
      have hnot : ∀ e sp', a.value.chunkList.head? ≠ some (.expression e sp') := by
        intro e sp' h; rw [hc] at h; cases h
      rcases key with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1]
        have hv := validateTagName_iff d
        constructor
        · rintro ⟨r, h⟩
          split at h
          · cases h
          · rename_i h'; exact .tag h2 (hv.mp h')
        · intro h
          have hd : ValidName d := by
            cases h with
            | empty _ h => rw [h] at h2; cases h2
            | tag h h' => rw [h] at h2; cases h2; exact h'
            | null h _ => exact absurd h (hnot _ _)
            | object h _ _ => exact absurd h (hnot _ _)
          rw [hv.mpr hd]
          exact ⟨_, rfl⟩
      · rw [h1]
        refine iff_of_false (by rintro ⟨r, h⟩; cases h) ?_
        intro h
        cases h with
        | empty _ h => rw [h] at hc; cases hc
        | tag h _ => exact h2 _ _ _ h
        | null h _ => exact absurd h (hnot _ _)
        | object h _ _ => exact absurd h (hnot _ _)
    · rename_i e sp hc
      have hinv : ∀ {e' sp'}, a.value.chunkList.head? = some (.expression e' sp') → e' = e := by
        intro e' sp' h; rw [hc] at h; cases h; rfl
      have hno : ∀ {raw d sp'}, a.value.chunkList ≠ [.text raw d sp'] := by
        intro raw d sp' h; rw [h] at hc; cases hc
      split
      · rename_i h; exact iff_of_true ⟨_, rfl⟩ (.null hc h)
      · rename_i ps hps
        refine (object_iff y ps).trans ⟨fun h => .object hc hps h, ?_⟩
        intro h
        cases h with
        | empty _ h => rw [h] at hc; cases hc
        | tag h _ => exact absurd h hno
        | null h h' => rw [hinv h, hps] at h'; cases h'
        | object h h' h3 => rw [hinv h, hps] at h'; cases h'; exact h3
      · rename_i h1 h2
        refine iff_of_false (by simp) ?_
        intro h
        cases h with
        | empty _ h => rw [h] at hc; cases hc
        | tag h _ => exact absurd h hno
        | null h h' => rw [hinv h] at h'; exact h1 h'
        | object h h' _ => rw [hinv h] at h'; exact h2 _ h'

/-- The error of an invalid value has one of the codes of ReadCustomElementOption. -/
theorem readCustomElement_code (y : XCtx) (a : Attribute) {e : XCode}
    (h : y.readCustomElement a = .error e) : e ∈ valueCodes := by
  unfold XCtx.readCustomElement at h
  split at h
  · cases h; decide
  · split at h
    · cases h
    · dsimp only at h
      split at h
      · rename_i hv; cases h; exact validateTagName_code hv
      · cases h
    · split at h
      · cases h
      · refine steps_code valueCodes _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide) ?_ h
        intro c ht
        split at ht
        · split at ht
          · exact validateTagName_code ht
          · cases ht; decide
        · cases ht
      · cases h; decide

/-! ## The attribute in the check -/

/-- The attribute as `Pkg19CustomElements02.Attr` has it. -/
theorem Sole.attr {c : Component} {a : Attribute} (h : Sole "customElement" c.options a) : Attr c a := by
  obtain ⟨e, m, r, he, hn, h1, _, h3⟩ := h.split
  refine ⟨e, he, ?_⟩
  have key : ∀ l : List AttrItem, (∀ i ∈ l, i ∈ m ++ r) →
      (XCtx.plainAttrs { e with attributes := l }).filter (·.name == "customElement") = [] := by
    intro l hl
    rw [List.filter_eq_nil_iff]
    intro b hb hbn
    obtain ⟨i, hi, he⟩ := List.mem_filterMap.mp hb
    split at he
    · cases he
      have hname : b.name = "customElement" := by simpa using hbn
      exact h3 _ (hl _ hi) (0, b.name, b.span) (by simp [Ctx.attrKey, hname]) ⟨rfl, hname⟩
    · cases he
  have hp : XCtx.plainAttrs e = XCtx.plainAttrs { e with attributes := m } ++
      a :: XCtx.plainAttrs { e with attributes := r } := by
    unfold XCtx.plainAttrs
    rw [h1, List.filterMap_append]
    rfl
  rw [hp, List.filter_append, key m (fun i hi => List.mem_append_left _ hi),
    List.filter_cons_of_pos (by simp [hn]), key r (fun i hi => List.mem_append_right _ hi)]
  rfl

theorem valueCodes_name : ∀ e ∈ valueCodes, awaitCodes.contains (UCode.ext e).name = false := by
  decide +kernel

section
variable (u : UInput) (c : Component) {a : Attribute}

theorem customElementDiags_eq (hs : Sole "customElement" c.options a) :
    Clean.customElementDiags (rulesCtx u c) = match (rulesCtx u c).readCustomElement a with
      | .error e => [xdiag e a.span]
      | .ok _ => if (rulesCtx u c).ceOption == some false then
          [xdiag .options_missing_custom_element a.span] else [] := by
  unfold Clean.customElementDiags rulesCtx
  rw [(optionsAttr_attr _ _ _ _ hs.attr).1]
  rfl

theorem valueCode_facts {e : XCode} (h : e ∈ valueCodes) :
    e.severity = .error ∧ XCtx.rendererExempt (.ext e) = false ∧
      isAwaitDiag (UDiag.ofX (xdiag e a.span)) = false := by
  refine and_assoc.mp ⟨?_, valueCodes_name e h⟩
  unfold valueCodes at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨rfl, by decide⟩

/-- **conformance.profile.custom-elements.gated**, the invalid values: a value of the attribute
    `customElement` that is not valid is an early error at the attribute, with one of the codes of
    ReadCustomElementOption, for every value of the compile options (`u.compileOptions` is
    arbitrary): whether or not the option is set. -/
theorem invalid_rejected (hs : Sole "customElement" c.options a)
    (hv : ¬ValidValue (uSyn u.groups u.syntax) a.value) :
    ∃ e ∈ valueCodes, RejectedWith u c e.name a.span := by
  have hr := mt (readCustomElement_iff (rulesCtx u c) a).mp hv
  cases h : (rulesCtx u c).readCustomElement a with
  | ok r => exact absurd ⟨r, h⟩ hr
  | error e =>
    have hc := readCustomElement_code _ _ h
    obtain ⟨f1, f2, f3⟩ := valueCode_facts (a := a) hc
    refine ⟨e, hc, UDiag.ofX (xdiag e a.span), ?_, ?_, rfl, rfl⟩
    · unfold compile
      dsimp only
      rw [checkAsync_other _ _ _ f3, mem_full_error _ _ (by rw [UDiag.severity_ofX]; exact f1)]
      refine .inl ⟨_, (mem_checkAll_error _ _ _ _ _ _ (d := xdiag e a.span) f1).mpr ⟨.inr ?_, fun _ => f2⟩, rfl⟩
      unfold XCtx.rules
      have : xdiag e a.span ∈ (rulesCtx u c).checkOptionsAttributes := by
        rw [Pkg22CustomRenderers02.Clean.checkOptionsAttributes_eq, customElementDiags_eq u c hs, h]
        simp
      simp only [List.mem_append]
      simp [show xdiag e a.span ∈ (xctx (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static)
        u.codes u.compileOptions c).checkOptionsAttributes from this]
    · rw [UDiag.severity_ofX]; exact f1

/-- **The acceptance of a component with the attribute** (conformance.profile.custom-elements,
    conformance.profile.custom-elements.gated): it is accepted if and only if the value of the
    attribute is valid and the component is accepted without the attribute, as a component that is a
    custom element component exactly when the original is (`isCe`). So a valid attribute is never a
    reason to reject a component, neither with the option nor without it, and an invalid one always
    is. The hypotheses: the compile options are an object whose `customElement` option gives a
    Boolean, before and after it is set to `isCe u c`. -/
theorem accepted_iff {ps : List OptProp} {b0 : Bool}
    (hco : u.compileOptions = .object ps) (hs : Sole "customElement" c.options a)
    (h0 : (rulesCtx u c).ceOption = some b0)
    (h1 : (rulesCtx (setCe u (isCe u c)) (withoutAttribute c "customElement")).ceOption =
      some (isCe u c)) :
    Accepted u c ↔ ValidValue (uSyn u.groups u.syntax) a.value ∧
      Accepted (setCe u (isCe u c)) (withoutAttribute c "customElement") := by
  constructor
  · intro h
    have hv : ValidValue (uSyn u.groups u.syntax) a.value := by
      apply Classical.byContradiction
      intro hv
      obtain ⟨_, _, hr⟩ := invalid_rejected u c hs hv
      exact hr.not_accepted h
    refine ⟨hv, ?_⟩
    rw [accepted_iff_no_error] at h ⊢
    intro d hd he
    exact h d ((errors_without u c hco hs h0 h1 he).mpr (.inr hd)) he
  · rintro ⟨hv, h⟩
    rw [accepted_iff_no_error] at h ⊢
    intro d hd he
    rcases (errors_without u c hco hs h0 h1 he).mp hd with ⟨x, hx, _, rfl, _⟩ | h'
    · obtain ⟨r, hr⟩ := (readCustomElement_iff (rulesCtx u c) a).mpr hv
      rw [customElementDiags_eq u c hs, hr] at hx
      dsimp only at hx
      split at hx
      · rw [List.mem_singleton] at hx; subst hx
        rw [UDiag.severity_ofX] at he; cases he
      · cases hx
    · exact h d h' he

/-- **conformance.profile.custom-elements.gated**, the warning: `options_missing_custom_element` is
    reported at `s` exactly when `s` is the attribute, its value is valid and the option is false
    (or missing), unless `warningFilter` or a `svelte-ignore` comment of JavaScript removes it. -/
theorem warning_iff (hs : Sole "customElement" c.options a) (s : Span) :
    (∃ d ∈ (compile u c).diagnostics, d = UDiag.ofX (xdiag .options_missing_custom_element s)) ↔
      s = a.span ∧ ValidValue (uSyn u.groups u.syntax) a.value ∧
      (rulesCtx u c).ceOption = some false ∧ "options_missing_custom_element" ∉ u.filtered ∧
      "options_missing_custom_element" ∉ (u.ctx c).scriptIgnoreCodes s := by
  have hf : isAwaitDiag (UDiag.ofX (xdiag .options_missing_custom_element s)) = false := by
    unfold isAwaitDiag awaitCodes
    show List.contains _ (UCode.ext .options_missing_custom_element).name = false
    decide +kernel
  have hall : UDiag.ofX (xdiag .options_missing_custom_element s) ∈ checkUnifiedFull u c ↔
      xdiag .options_missing_custom_element s ∈ checkAll (uSyn u.groups u.syntax)
        (uSt u.groups u.syntax u.static) u.codes u.compileOptions u.filtered c := by
    constructor
    · intro h
      unfold checkUnifiedFull checkUnified at h
      simp only [List.mem_append, List.mem_map, List.mem_filter] at h
      rcases h with (((⟨x, hx, he⟩ | ⟨⟨x, _, he⟩ | ⟨x, _, he⟩, _⟩) | ⟨x, _, he⟩) | ⟨x, _, he⟩) | ⟨x, _, he⟩
      · have : x = xdiag .options_missing_custom_element s := by
          obtain ⟨xc, xs⟩ := x
          cases xc <;> simp [UDiag.ofX, xdiag] at he ⊢
          exact he
        rw [← this]; exact hx
      all_goals (simp [UDiag.ofX, UDiag.ofE, UDiag.ofA11y, xdiag] at he)
    · exact fun h => checkUnifiedFull_keeps _ _ _ (checkUnified_checkAll _ _ _ h)
  constructor
  · rintro ⟨d, hd, rfl⟩
    unfold compile at hd
    dsimp only at hd
    rw [checkAsync_other _ _ _ hf, hall, missing_iff _ _ _ _ hs.attr] at hd
    obtain ⟨h1, h2, h3⟩ := hd
    exact ⟨h1, (readCustomElement_iff (rulesCtx u c) a).mp h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨_, ?_, rfl⟩
    unfold compile
    dsimp only
    rw [checkAsync_other _ _ _ hf, hall, missing_iff _ _ _ _ hs.attr]
    exact ⟨h1, (readCustomElement_iff (rulesCtx u c) a).mpr h2, h3⟩

end

end SvelteElements.Pkg00Front07
