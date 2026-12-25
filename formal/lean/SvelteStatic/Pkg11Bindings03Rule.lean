/-
  Annex D.5 (SvelteStatic), package 11-bindings-03: `XCtx.validateBindTarget`
  (ValidateBindTarget, sec-validatebindtarget) computes the relation `Violates` of
  `Pkg11Bindings03Table.lean`, for every directive, element and element name (`validate_iff`).
-/
import SvelteStatic.Pkg11Bindings03Table

namespace SvelteStatic.Pkg11Bindings03

open SvelteCore

/-- `Violates` for a name and an element that the table accepts (sec-bind-targets-table): only the rules
    for attributes and for `offsetWidth` are left. -/
theorem violates_allowed {n en : String} {items : List AttrItem} (h : TableAllows n en) (k : XCode) :
    Violates n en items k ↔
      (k = .attribute_invalid_type ∧ BadType n en items) ∨
      (k = .bind_invalid_target ∧ en = "input" ∧ ((n = "checked" ∧ OtherType items "checkbox") ∨
        (n = "files" ∧ OtherType items "file"))) ∨
      (k = .attribute_invalid_multiple ∧ BadMultiple n en items) ∨
      (k = .bind_invalid_target ∧ n = "offsetWidth" ∧ en ∈ svgElementNames) ∨
      (Content n ∧ ¬ BadType n en items ∧ ¬ BadMultiple n en items ∧
        ((k = .attribute_contenteditable_missing ∧ Absent items "contenteditable") ∨
          (k = .attribute_contenteditable_dynamic ∧
            ∃ a, First items "contenteditable" a ∧ Dynamic a.value))) := by
  have hname : BindingName n := by
    rcases h with ⟨l, h, _⟩ | ⟨h, _⟩ | h
    · exact .inl ⟨l, h⟩
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  have hcase := table_cases n
  have hres : ∀ l, Restricts n l → en ∈ l := by
    intro l hl
    rcases h with ⟨l', h', hm⟩ | ⟨h', _⟩ | h'
    · exact restricts_unique h' hl ▸ hm
    · rcases hcase with ⟨_, _, _, hn, _⟩ | ⟨_, _, hn, _⟩ | ⟨_, _, hn, _⟩ | ⟨_, hn⟩
      · exact absurd h' hn
      · exact absurd hl (hn l)
      · exact absurd hl (hn l)
      · exact absurd hname hn
    · rcases hcase with ⟨_, _, _, _, hn⟩ | ⟨_, _, hn, _⟩ | ⟨_, _, hn, _⟩ | ⟨_, hn⟩
      · exact absurd h' hn
      · exact absurd hl (hn l)
      · exact absurd hl (hn l)
      · exact absurd hname hn
  have hex : NotOnWindow n → ¬ WindowOrDocument en := by
    intro hw
    rcases h with ⟨l', h', hm⟩ | ⟨_, h'⟩ | h'
    · rcases hcase with ⟨_, _, _, hn, _⟩ | ⟨_, _, hn, _⟩ | ⟨_, _, hn, _⟩ | ⟨_, hn⟩
      · exact absurd hw hn
      · exact absurd h' (hn l')
      · exact absurd h' (hn l')
      · exact absurd hname hn
    · exact h'
    · rcases hcase with ⟨_, _, _, hn, _⟩ | ⟨_, _, _, hn⟩ | ⟨_, _, _, hn⟩ | ⟨_, hn⟩
      · exact absurd hw hn
      · exact absurd h' hn
      · exact absurd hw hn
      · exact absurd hname hn
  constructor
  · intro hv
    cases hv with
    | unknown h => exact absurd hname h
    | restricted h he => exact absurd (hres _ h) he
    | excluded h he => exact absurd he (hex h)
    | type _ h => exact .inl ⟨rfl, h⟩
    | checked h he ht => exact .inr (.inl ⟨rfl, he, .inl ⟨h, ht⟩⟩)
    | files h he ht => exact .inr (.inl ⟨rfl, he, .inr ⟨h, ht⟩⟩)
    | multiple _ h => exact .inr (.inr (.inl ⟨rfl, h⟩))
    | offsetWidth h he => exact .inr (.inr (.inr (.inl ⟨rfl, h, he⟩)))
    | missing h _ h5 h6 ha => exact .inr (.inr (.inr (.inr ⟨h, h5, h6, .inl ⟨rfl, ha⟩⟩)))
    | dynamic h _ h5 h6 ha hv => exact .inr (.inr (.inr (.inr ⟨h, h5, h6, .inr ⟨rfl, _, ha, hv⟩⟩)))
  · rintro (⟨rfl, h'⟩ | ⟨rfl, he, ⟨h', ht⟩ | ⟨h', ht⟩⟩ | ⟨rfl, h'⟩ | ⟨rfl, h', he⟩ |
      ⟨h', h5, h6, ⟨rfl, ha⟩ | ⟨rfl, a, ha, hv⟩⟩)
    · exact .type h h'
    · exact .checked h' he ht
    · exact .files h' he ht
    · exact .multiple h h'
    · exact .offsetWidth h' he
    · exact .missing h' (hex (.inl h')) h5 h6 ha
    · exact .dynamic h' (hex (.inl h')) h5 h6 ha hv

/-- `Violates` for a name and an element that the table rejects: steps 2 to 4 of ValidateBindTarget. -/
theorem violates_table {n en : String} {items : List AttrItem} (h : ¬ TableAllows n en) (k : XCode) :
    Violates n en items k ↔
      (k = .bind_invalid_name ∧ ¬ BindingName n) ∨
      (k = .bind_invalid_target ∧ ∃ l, Restricts n l ∧ en ∉ l) ∨
      (k = .bind_invalid_name ∧ NotOnWindow n ∧ WindowOrDocument en) := by
  have hin : ∀ l, Restricts n l → en ∉ l := fun l hl he => h (.inl ⟨l, hl, he⟩)
  have hc : NotOnWindow n → WindowOrDocument en := fun hw =>
    Classical.byContradiction fun he => h (.inr (.inl ⟨hw, he⟩))
  constructor
  · intro hv
    cases hv with
    | unknown h => exact .inl ⟨rfl, h⟩
    | restricted h he => exact .inr (.inl ⟨rfl, _, h, he⟩)
    | excluded h he => exact .inr (.inr ⟨rfl, h, he⟩)
    | type h' _ | multiple h' _ => exact absurd h' h
    | checked h' he _ | files h' he _ =>
      have hr : Restricts n ["input"] := .input (by rw [h']; decide)
      exact .inr (.inl ⟨rfl, _, hr, hin _ hr⟩)
    | offsetWidth h' he =>
      have := hc (h' ▸ .inr (by decide))
      rcases this with rfl | rfl <;> exact absurd he (by decide)
    | missing h' he | dynamic h' he => exact absurd (hc (.inl h')) he
  · rintro (⟨rfl, h'⟩ | ⟨rfl, l, hl, he⟩ | ⟨rfl, hw, he⟩)
    · exact .unknown h'
    · exact .restricted hl he
    · exact .excluded hw he

/-- Steps 5 to 8 of ValidateBindTarget (sec-validatebindtarget), the part of
    `XCtx.validateBindTarget` after the lookup in the table (`validate_after`). -/
def afterTable (d : Directive) (e : Element) (en : String) : Option XCode :=
  match (if (en == "input" && d.name != "this") = true then
      match (XCtx.plainAttrs e).find? (·.name == "type") with
      | some a =>
        if (!XCtx.isStaticText a.value) = true then
          if (d.name != "value" || a.value == AttrValue.boolean) = true then
            some XCode.attribute_invalid_type else none
        else if ((d.name == "checked" && (Ctx.valueText? a.value).getD "" != "checkbox") ||
            (d.name == "files" && (Ctx.valueText? a.value).getD "" != "file")) = true then
          some .bind_invalid_target else none
      | none => if (d.name == "checked" || d.name == "files") = true then
          some .bind_invalid_target else none
    else none : Option XCode) with
  | some c => some c
  | none =>
    if (en == "select" && d.name != "this" &&
        ((XCtx.plainAttrs e).find? (·.name == "multiple")).any
          (fun a => !(a.value == AttrValue.boolean || XCtx.isStaticText a.value))) = true then
      some XCode.attribute_invalid_multiple
    else if (d.name == "offsetWidth" && svgElementNames.contains en) = true then
      some .bind_invalid_target
    else if ["innerHTML", "innerText", "textContent"].contains d.name = true then
      match (XCtx.plainAttrs e).find? (·.name == "contenteditable") with
      | none => some XCode.attribute_contenteditable_missing
      | some a => if (a.value == AttrValue.boolean || XCtx.isStaticText a.value) = true then none
          else some .attribute_contenteditable_dynamic
    else none

/-- When the table accepts the name on the element, steps 2 to 4 pass (sec-validatebindtarget). -/
theorem validate_after (d : Directive) (e : Element) (en : String)
    (hallow : TableAllows d.name en) : XCtx.validateBindTarget d e en = afterTable d e en := by
  have hstep : (∃ l, bindTable d.name = some (.on l) ∧ l.contains en = true) ∨
      ∃ l, bindTable d.name = some (.anyBut l) ∧ l.contains en = false := by
    rcases table_cases d.name with ⟨l, hb, hr, h1, h2⟩ | ⟨hb, hw, h1, h2⟩ | ⟨hb, ha, h1, h2⟩ | ⟨_, h1⟩
    · refine .inl ⟨_, hb, ?_⟩
      rcases hallow with ⟨l', h', hm⟩ | ⟨h', _⟩ | h'
      · cases restricts_unique h' hr
        simp [hm]
      · exact absurd h' h1
      · exact absurd h' h2
    · refine .inr ⟨_, hb, ?_⟩
      rcases hallow with ⟨l', h', _⟩ | ⟨_, h'⟩ | h'
      · exact absurd h' (h1 _)
      · simpa [WindowOrDocument] using h'
      · exact absurd h' h2
    · exact .inr ⟨_, hb, rfl⟩
    · rcases hallow with ⟨l', h', _⟩ | ⟨h', _⟩ | h'
      · exact absurd (.inl ⟨_, h'⟩) h1
      · exact absurd (.inr (.inl h')) h1
      · exact absurd (.inr (.inr h')) h1
  unfold XCtx.validateBindTarget afterTable
  dsimp only
  rcases hstep with ⟨l, hb, hc⟩ | ⟨l, hb, hc⟩ <;>
  · rw [hb]
    dsimp only
    rw [hc]
    rfl

theorem after_iff (d : Directive) (e : Element) (en : String) (k : XCode)
    (hallow : TableAllows d.name en) :
    afterTable d e en = some k ↔ Violates d.name en e.attributes k := by
  rw [violates_allowed hallow]
  unfold afterTable
  generalize d.name = n at hallow ⊢
  -- the attributes
  have hm : (∃ a, (XCtx.plainAttrs e).find? (·.name == "multiple") = some a ∧
        (a.value == AttrValue.boolean || XCtx.isStaticText a.value) = false) ↔
      ∃ a, First e.attributes "multiple" a ∧ Dynamic a.value := by
    rcases attr_cases e "multiple" with ⟨hf, _, hn⟩ | ⟨a, hf, ha, hu, _⟩
    · rw [hf]
      exact ⟨fun ⟨_, h, _⟩ => (by cases h), fun ⟨a, h, _⟩ => (hn a h).elim⟩
    · rw [hf]
      have hd : (a.value == AttrValue.boolean || XCtx.isStaticText a.value) = false ↔
          Dynamic a.value := by
        rcases value_cases a.value with ⟨h, _, _, hd⟩ | ⟨t, _, h, _, _, hd, _⟩ | ⟨hd, h, _, h'⟩
        · rw [h] at hd ⊢; exact ⟨fun h => (by cases h), fun h => absurd h hd⟩
        · rw [h, Bool.or_true]; exact ⟨fun h => (by cases h), fun h => absurd h hd⟩
        · rw [h, h']; exact ⟨fun _ => hd, fun _ => rfl⟩
      constructor
      · rintro ⟨_, h, h'⟩; cases h; exact ⟨a, ha, hd.mp h'⟩
      · rintro ⟨a', h, h'⟩; cases hu a' h; exact ⟨a, rfl, hd.mpr h'⟩
  have hmult : (en == "select" && n != "this" &&
      ((XCtx.plainAttrs e).find? (·.name == "multiple")).any
        (fun a => !(a.value == AttrValue.boolean || XCtx.isStaticText a.value))) = true ↔
      BadMultiple n en e.attributes := by
    unfold BadMultiple
    rw [← hm]
    simp [Option.any_eq_true, and_assoc]
  -- step 8
  have h8 : ∀ k', (match (XCtx.plainAttrs e).find? (·.name == "contenteditable") with
        | none => some XCode.attribute_contenteditable_missing
        | some a => if (a.value == AttrValue.boolean || XCtx.isStaticText a.value) = true then none
            else some .attribute_contenteditable_dynamic) = some k' ↔
      ((k' = .attribute_contenteditable_missing ∧ Absent e.attributes "contenteditable") ∨
        (k' = .attribute_contenteditable_dynamic ∧
          ∃ a, First e.attributes "contenteditable" a ∧ Dynamic a.value)) := by
    intro k'
    rcases attr_cases e "contenteditable" with ⟨hf, ha, hn⟩ | ⟨a, hf, ha, hu, hna⟩
    · rw [hf]
      constructor
      · intro h; cases h; exact .inl ⟨rfl, ha⟩
      · rintro (⟨rfl, _⟩ | ⟨_, a, h, _⟩)
        · rfl
        · exact (hn a h).elim
    · rw [hf]
      dsimp only
      have hdyn : (∃ a', First e.attributes "contenteditable" a' ∧ Dynamic a'.value) ↔
          Dynamic a.value := ⟨fun ⟨a', h, h'⟩ => hu a' h ▸ h', fun h => ⟨a, ha, h⟩⟩
      rw [hdyn]
      rcases value_cases a.value with ⟨h, _, _, hd⟩ | ⟨t, _, h, _, _, hd, _⟩ | ⟨hd, h, _, h'⟩
      · have hb : (a.value == AttrValue.boolean) = true := by rw [h]; rfl
        have hd : ¬ Dynamic a.value := h ▸ hd
        simp [hna, hd, hb]
      · simp [h, hna, hd]
      · simp [h, h', hna, hd, eq_comm]
  have htail : (if (en == "select" && n != "this" &&
        ((XCtx.plainAttrs e).find? (·.name == "multiple")).any
          (fun a => !(a.value == AttrValue.boolean || XCtx.isStaticText a.value))) = true then
        some XCode.attribute_invalid_multiple
      else if (n == "offsetWidth" && svgElementNames.contains en) = true then
        some .bind_invalid_target
      else if ["innerHTML", "innerText", "textContent"].contains n = true then
        (match (XCtx.plainAttrs e).find? (·.name == "contenteditable") with
        | none => some XCode.attribute_contenteditable_missing
        | some a => if (a.value == AttrValue.boolean || XCtx.isStaticText a.value) = true then none
            else some .attribute_contenteditable_dynamic)
      else none) = some k ↔
      (k = .attribute_invalid_multiple ∧ BadMultiple n en e.attributes) ∨
      (k = .bind_invalid_target ∧ n = "offsetWidth" ∧ en ∈ svgElementNames) ∨
      (Content n ∧ ¬ BadMultiple n en e.attributes ∧
        ((k = .attribute_contenteditable_missing ∧ Absent e.attributes "contenteditable") ∨
          (k = .attribute_contenteditable_dynamic ∧
            ∃ a, First e.attributes "contenteditable" a ∧ Dynamic a.value))) := by
    by_cases hbm : BadMultiple n en e.attributes
    · rw [ite_eq_left (hmult.mpr hbm)]
      have hsvg : en ∉ svgElementNames := by rw [hbm.1]; decide
      simp [hbm, hsvg, eq_comm]
    · rw [ite_eq_right (fun h => hbm (hmult.mp h))]
      by_cases ho : n = "offsetWidth" ∧ en ∈ svgElementNames
      · obtain ⟨rfl, ho⟩ := ho
        rw [ite_eq_left (by simp [ho])]
        have hc : ¬ Content "offsetWidth" := by decide
        simp [hbm, ho, hc, eq_comm]
      · rw [ite_eq_right (by simpa using ho)]
        by_cases hc : Content n
        · rw [ite_eq_left (List.contains_iff_mem.mpr hc), h8]
          simp [hbm, ho, hc]
        · rw [ite_eq_right (fun h => hc (List.contains_iff_mem.mp h))]
          simp [hbm, ho, hc]
  -- step 5
  by_cases hin : en = "input" ∧ n ≠ "this"
  · obtain ⟨rfl, hth⟩ := hin
    have hnm : ¬ BadMultiple n "input" e.attributes := by rintro ⟨h, _⟩; revert h; decide
    have hsvg : "input" ∉ svgElementNames := by decide
    rw [ite_eq_left (by simp [hth])]
    rcases attr_cases e "type" with ⟨hf, ha, hn⟩ | ⟨a, hf, ha, hu, hna⟩
    · -- no attribute
      have hbt : ¬ BadType n "input" e.attributes := by
        rintro ⟨_, _, a, h, _⟩; exact hn a h
      have ho : ∀ w, OtherType e.attributes w := fun w => .inl ha
      rw [hf]
      dsimp only
      by_cases hc : n = "checked" ∨ n = "files"
      · have hcont : ¬ Content n := by rcases hc with h | h <;> rw [h] <;> decide
        rw [ite_eq_left (by simpa using hc)]
        rcases hc with rfl | rfl <;> simp [hbt, ho, hnm, hcont, eq_comm]
      · rw [ite_eq_right (by simpa using hc)]
        rw [not_or] at hc
        dsimp only
        rw [htail]
        simp [hbt, hc.1, hc.2]
    · rw [hf]
      dsimp only
      have hbt : BadType n "input" e.attributes ↔
          (a.value = .boolean ∨ (Dynamic a.value ∧ n ≠ "value")) :=
        ⟨fun ⟨_, _, a', h, h'⟩ => hu a' h ▸ h', fun h => ⟨rfl, hth, a, ha, h⟩⟩
      have ho : ∀ w, OtherType e.attributes w ↔ ∃ t, StaticText a.value t ∧ t ≠ w := by
        intro w
        constructor
        · rintro (h | ⟨a', t, h, h'⟩)
          · exact absurd h hna
          · exact ⟨t, hu a' h ▸ h'⟩
        · rintro ⟨t, h⟩; exact .inr ⟨a, t, ha, h⟩
      rcases value_cases a.value with ⟨h, h1, h2, hd⟩ | ⟨t, hst, h1, h2, h3, hd, h4⟩ | ⟨hd, h1, h2, h4⟩
      · -- no value
        have hb : BadType n "input" e.attributes := hbt.mpr (.inl h)
        have hbe : (a.value == AttrValue.boolean) = true := by rw [h]; rfl
        simp only [h1, hbe, Bool.not_false, ite_true, Bool.or_true]
        simp [hb, ho, h2, hnm, hsvg, eq_comm]
      · -- static text
        have hb : ¬ BadType n "input" e.attributes := by
          rw [hbt]; rintro (h | ⟨h, _⟩)
          · rw [h] at h1; cases h1
          · exact hd h
        have ho' : ∀ w, OtherType e.attributes w ↔ t ≠ w := by
          intro w; rw [ho]
          exact ⟨fun ⟨t', h, h'⟩ => h3 t' h ▸ h', fun h => ⟨t, hst, h⟩⟩
        simp only [h1, h2, Bool.not_true, Bool.false_eq_true, ite_false, Option.getD_some]
        by_cases hc : (n = "checked" ∧ t ≠ "checkbox") ∨ (n = "files" ∧ t ≠ "file")
        · have hcont : ¬ Content n := by rcases hc with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> decide
          rw [ite_eq_left (by simpa using hc)]
          rcases hc with ⟨rfl, ht⟩ | ⟨rfl, ht⟩ <;> simp [hb, ho', hnm, hcont, ht, eq_comm]
        · rw [ite_eq_right (by simpa using hc)]
          dsimp only
          rw [htail]
          simp only [hb, ho', hc, and_false, false_or, not_false_eq_true, true_and]
      · -- an expression tag
        have ho' : ∀ w, ¬ OtherType e.attributes w := by
          intro w; rw [ho]; rintro ⟨t, h, _⟩; exact h2 t h
        simp only [h1, h4, Bool.not_false, ite_true, Bool.or_false]
        by_cases hv' : n = "value"
        · have hb : ¬ BadType n "input" e.attributes := by
            rw [hbt]; rintro (h | ⟨_, h⟩)
            · rw [h] at h4; cases h4
            · exact h hv'
          rw [ite_eq_right (by simp [hv'])]
          dsimp only
          rw [htail]
          simp only [hb, ho', and_false, false_or, or_self, not_false_eq_true, true_and]
        · have hb : BadType n "input" e.attributes := hbt.mpr (.inr ⟨hd, hv'⟩)
          rw [ite_eq_left (by simpa using hv')]
          simp [hb, ho', hnm, hsvg, eq_comm]
  · rw [ite_eq_right (by simpa using hin)]
    dsimp only
    have hbt : ¬ BadType n en e.attributes := fun ⟨h1, h2, _⟩ => hin ⟨h1, h2⟩
    have hno : ¬ (en = "input" ∧ ((n = "checked" ∧ OtherType e.attributes "checkbox") ∨
        (n = "files" ∧ OtherType e.attributes "file"))) := by
      rintro ⟨h1, ⟨h2, _⟩ | ⟨h2, _⟩⟩ <;> exact hin ⟨h1, by rw [h2]; decide⟩
    rw [htail]
    simp only [hbt, hno, and_false, false_or, not_false_eq_true, true_and]

/-- **ValidateBindTarget is `Violates`** (sec-validatebindtarget): for every directive, element and
    element name, the function returns the error `k` exactly when the directive breaks the rule of `k`.
    So it returns at most one error, and none exactly when no rule is broken. -/
theorem validate_iff (d : Directive) (e : Element) (en : String) (k : XCode) :
    XCtx.validateBindTarget d e en = some k ↔ Violates d.name en e.attributes k := by
  by_cases hallow : TableAllows d.name en
  · rw [validate_after d e en hallow, after_iff d e en k hallow]
  · rw [violates_table hallow]
    unfold XCtx.validateBindTarget
    dsimp only
    rcases table_cases d.name with ⟨l, hb, hr, h1, h2⟩ | ⟨hb, hw, h1, h2⟩ | ⟨hb, ha, h1, h2⟩ | ⟨hb, h1⟩
    · have he : en ∉ l := fun he => hallow (.inl ⟨l, hr, he⟩)
      have hn : BindingName d.name := .inl ⟨l, hr⟩
      have hx : ∃ l, Restricts d.name l ∧ en ∉ l := ⟨l, hr, he⟩
      rw [hb]
      simp [he, hn, hx, h1, eq_comm]
    · have he : WindowOrDocument en := Classical.byContradiction fun he =>
        hallow (.inr (.inl ⟨hw, he⟩))
      have hn : BindingName d.name := .inr (.inl hw)
      have hin : ["svelte:window", "svelte:document"].contains en = true := by
        rcases he with rfl | rfl <;> decide
      rw [hb]
      dsimp only
      rw [ite_eq_left hin]
      simp [he, hn, hw, h1, eq_comm]
    · exact absurd (.inr (.inr ha)) hallow
    · have hnr : ∀ l, ¬ Restricts d.name l := fun l h => h1 (.inl ⟨l, h⟩)
      have hnw : ¬ NotOnWindow d.name := fun h => h1 (.inr (.inl h))
      rw [hb]
      simp [h1, hnr, hnw, eq_comm]

/-- A directive breaks at most one rule (the order of ValidateBindTarget, sec-validatebindtarget). -/
theorem violates_unique {n en : String} {items : List AttrItem} {k k' : XCode}
    (h : Violates n en items k) (h' : Violates n en items k') : k = k' := by
  let d : Directive := ⟨.bind, n, [], none, ⟨0, 0⟩, ⟨0, 0⟩⟩
  let e : Element := ⟨.regular, en, ⟨0, 0⟩, items, [], .void, ⟨0, 0⟩⟩
  have := ((validate_iff d e en k).mpr h).symm.trans ((validate_iff d e en k').mpr h')
  cases this; rfl

end SvelteStatic.Pkg11Bindings03
