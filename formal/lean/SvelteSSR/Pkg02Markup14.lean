/-
  Annex D.7 (SvelteSSR), work package 02-markup-14: server rendering of `textarea`, `select` and `option` elements
  (sec-textarea-value, sec-select-option-value), on the server renderer of work package 11-bindings-04 (`bssr`).

  * `areaNode`: a `textarea` of the template with content, lowered with `lower` of SvelteRender/Pkg02Markup14Area.lean, which the client
    uses too: its text, or its chunks, become the value.
  * `area_attribute`, `area_content`: html.textarea.server. `area_default_value`: html.textarea.server-default-value.
  * `select_tag`: the `body` of a component that is a `select`; `select_value`, `select_without_value`: html.select.server;
    `select_default`: html.select.default-value.
  * `optionText`: the text of an `option` from its source (sec-decodecharacterreferences, sec-whitespace); `option_attribute`,
    `option_expression`, `option_text`: the value of an option (html.select.server-compare). `Matches` is the comparison.

  The command `form-ssr` runs these definitions.
  See spec/93-annex-d-formal/07-ssr.md, sec-annex-d-ssr-pkg-02-14.
-/
import SvelteSSR.Pkg11Bindings04Options
import SvelteRender.Pkg02Markup14Area
import SvelteRender.Pkg02Markup12
import SvelteSyntax.Text

namespace SvelteSSR.Pkg02Markup14

open SvelteCore SvelteRender SvelteSSR SvelteSSR.Pkg11Bindings04
open SvelteRender.Pkg02Markup14 (Chunk Src Low lower dropFirst)
open SvelteRender.BindEventsExt (Markup.WNode Markup.WCtx)

variable {V : Type}

/-! ## The textarea element -/

/-- A chunk as a part of an attribute value. -/
def partOf : Chunk Js → TPart
  | .text s => .text s
  | .expr e => .expr e

/-- The attribute value that the chunks of a value are (sec-attribute-values): a single expression tag is not converted. -/
def avalOf : List (Chunk Js) → AVal
  | [.expr e] => .expr e
  | cs => .concat (cs.map partOf)

/-- The start tag of a `textarea` with the items `items` and the content `cs`: content that is not empty gives the value
    (html.textarea.server). -/
def areaItems (items : List BItem) (cs : List (Chunk Js)) : List BItem :=
  match lower (.content cs) with
  | .static s => if s = "" then items else items ++ [.plain (.attr "value" (.text s))]
  | .value cs => items ++ [.plain (.attr "value" (avalOf cs))]

/-- A `textarea` element with content. -/
def areaNode (items : List BItem) (cs : List (Chunk Js)) : BNode := .element .html "textarea" (areaItems items cs) []

/-- No item of a start tag is a binding. -/
def Unbound (items : List BItem) : Prop := ∀ name b, .bind name b ∉ items

theorem serialize_plain {S : BCtx V} {nm : String} {v : V} {o : Option String} (h1 : (nm == "hidden") = false)
    (h2 : (nm == "translate") = false) (h : serializeAttr S.toSCtx false nm v = .ok o) :
    (S.nullish v = true → o = none) ∧ (S.nullish v = false → ∃ s, S.text v = .ok s ∧ o = some s) := by
  refine ⟨serializeAttr_nul h, fun hn => ?_⟩
  simp only [serializeAttr, hn, Bool.false_eq_true, ite_false, Bool.false_or] at h
  simp only [h1, h2, Bool.false_and, Bool.false_eq_true, ite_false] at h
  obtain ⟨s, hs, h⟩ := E.bind_ok h
  exact ⟨s, hs, (E.pure_ok h).symm⟩

/-- The entry of an attribute of a `textarea` that gives its text. -/
theorem area_entry {S : BCtx V} (hS : S.Lawful) {name nm : String} (hnm : nm = "value" ∨ nm = "defaultvalue") (hk : name.toLower = nm)
    {a : AVal} {pre post : List BItem} {sc : Scope V} {t : Start V} {l l' : Calls V}
    (h : startTag S .html "textarea" false (pre ++ .plain (.attr name a) :: post) sc l = (.ok t, l'))
    (h1 : NoKey S .html sc nm pre) (h2 : NoKey S .html sc nm post) :
    ∃ v e, attrValue S.srv sc a = .ok v ∧ findE nm t.entries = some e ∧ e.nul = S.nullish v ∧
      (S.nullish v = true → e.out = none) ∧ (S.nullish v = false → ∃ s, S.text v = .ok s ∧ e.out = some s) := by
  have hkey : keyOf .html name = nm := hk
  obtain ⟨v, w', e, k1, k2, k3, k4⟩ := entry_stays hS h (hkey ▸ h1) (hkey ▸ h2)
  rw [hkey] at k2 k3 k4
  have hw : w' = v := by
    rcases k2 with k2 | ⟨_, _, k2 | k2⟩
    · exact k2
    · exfalso
      have key : ∀ x ∈ booleanAttrNames, x.toLower ≠ "defaultvalue" ∧ x.toLower ≠ "value" := by decide +kernel
      have := key name (by simpa [isBooleanAttr] using k2)
      rcases hnm with h | h
      · exact this.2 (hk.trans h)
      · exact this.1 (hk.trans h)
    · rcases hnm with h | h <;> rw [h] at k2 <;> exact absurd k2 (by decide)
  subst hw
  obtain ⟨_, _, q3, _, _, q⟩ := mkEntry_ok k3 id
  refine ⟨w', e, k1, k4, q3, ?_⟩
  rcases hnm with h | h <;> subst h
  · have e1 : noAttr "textarea" "value" = false := by decide
    have e2 : outName "textarea" "value" = "value" := by decide
    exact serialize_plain (nm := "value") (by decide) (by decide) (by simpa [entryOut, e1, e2, notBool_value, isHtml] using q)
  · have e1 : noAttr "textarea" "defaultvalue" = false := by decide
    have e2 : outName "textarea" "defaultvalue" = "defaultvalue" := by decide
    have e3 : isBooleanAttr "defaultvalue" = false := by decide
    exact serialize_plain (nm := "defaultvalue") (by decide) (by decide) (by simpa [entryOut, e1, e2, e3, isHtml] using q)

/-- The content of the start tag without a binding is not given by one. -/
theorem no_content {S : BCtx V} (hS : S.Lawful) {tag : String} {items : List BItem} (hb : Unbound items) {sc : Scope V} {t : Start V}
    {l l' : Calls V} (h : startTag S .html tag false items sc l = (.ok t, l')) : t.content = none :=
  (steps_adds hS _ h).2 fun name b hm => absurd hm (hb name b)

/-- The text between the tags of a `textarea` without children in the markup, from what replaces its content. -/
theorem area_inner {P : BProg} {S : BCtx V} {Mk : Markers} {n : Nat} {sc : Scope V} {o : Option String} {ks : List (DNode Unit)}
    (h : Shows P S Mk n none sc [] (areaText o) ks) :
    serList (dStripL ks) = escText (guardLF (o.getD "")).toList := by
  have none_case : ∀ {ks : List (DNode Unit)}, Shows P S Mk n none sc [] none ks → serList (dStripL ks) = [] := by
    rintro ks ⟨s, l, l', _, h⟩
    simp only [bList] at h
    cases (M.pure_ok h).1; rfl
  cases o with
  | none => rw [none_case h]; rfl
  | some s =>
    unfold areaText at h; dsimp only at h
    split at h
    · rename_i e; subst e; rw [none_case h]; rfl
    · simp only [Shows] at h; rw [h, dStripL_content, serList_content]; rfl

/-- What the server output of a `textarea` says: `inner` between its tags is the escaped String `s`, with a line feed before a
    String that starts with one; the HTML parser reads these characters as text and drops one line feed at the start, so that the value
    of the element is `s`. -/
def ReadsAs (inner : Str) (s : String) : Prop :=
  inner = escText (guardLF s).toList ∧ run .data inner = (guardLF s).toList.map .char ∧ dropLF (guardLF s).toList = s.toList

theorem readsAs {inner : Str} {s : String} (h : inner = escText (guardLF s).toList) : ReadsAs inner s :=
  ⟨h, by rw [h]; exact tokens_escText _, dropLF_guard s⟩

/-- **html.textarea.server**, a `value` attribute: whatever other attributes and spread attributes the start tag has, as long as they
    do not give a `value`, the server output of a `textarea` with the attribute `value` (in any case of its letters) has no
    attribute `value`, and the text between its tags is the String of the value, escaped and guarded (`ReadsAs`). For undefined and
    null it is that of the `defaultValue`, if there is one, and nothing otherwise. -/
theorem area_attribute {P : BProg} {S : BCtx V} (hS : S.Lawful) {Mk : Markers} {n : Nat} {sc : Scope V} {name : String} {a : AVal}
    {pre post : List BItem} {body head : Str} {l l' : Calls V} (hn : name.toLower = "value")
    (hb : Unbound (pre ++ .plain (.attr name a) :: post)) (h1 : NoKey S .html sc "value" pre) (h2 : NoKey S .html sc "value" post)
    (h : bssr P S Mk (n + 1) sc [.element .html "textarea" (pre ++ .plain (.attr name a) :: post) []] l = (.ok (body, head), l')) :
    ∃ v as inner, attrValue S.srv sc a = .ok v ∧ body = wrap Mk "textarea" as inner ∧ attrIs as "value" none ∧
      (S.nullish v = false → ∃ s, S.text v = .ok s ∧ ReadsAs inner s) ∧
      (S.nullish v = true → NoKey S .html sc "defaultvalue" (pre ++ .plain (.attr name a) :: post) → inner = []) := by
  obtain ⟨t, l1, ks, k1, k2, k3⟩ := page_ok not_special.2.1 (by decide) h
  rw [page_markup _ _ _ _ (by decide) (by decide) (by decide)] at k3
  obtain ⟨v, e, q1, q2, q3, q4, q5⟩ := area_entry hS (.inl rfl) hn k1 h1 h2
  have hc := no_content hS hb k1
  have k2 : Shows P S Mk n none sc [] (contentOf "textarea" true t) ks := by simpa [childSel] using k2
  simp only [contentOf, hc, ite_true, q2] at k2
  refine ⟨v, _, _, q1, k3, ?_, fun hv => ?_, fun hv hk => ?_⟩
  · rw [attrIs, lookup_dAttrs _ "value" (by decide) (by decide)]
    have : (dataOf "textarea" t).attrs.lookup "value" = none := by
      rw [List.lookup_eq_none_iff]
      intro p hp
      simpa using fun hh : "value" = p.1 => no_value_attr (.inr rfl) t p hp hh.symm
    rw [this]
  · obtain ⟨s, hs, ho⟩ := q5 hv
    rw [q3, hv, ho] at k2
    exact ⟨s, hs, readsAs (area_inner (o := some s) k2)⟩
  · rw [q3, hv] at k2
    have : findE "defaultvalue" t.entries = none := by
      rw [(steps_adds hS _ k1).1.same]
      · rfl
      · rintro x ⟨i, hi, ha⟩ hx; rw [hx] at ha; exact hk i hi _ ha
    simp only [areaDefault, ite_true, this, Option.bind_none] at k2
    rw [area_inner (o := none) k2]; rfl

/-- The value of the chunks of a content (html.textarea.server): that of a single expression tag itself, the concatenation
    otherwise; a leading line feed of a first chunk that is text is removed as on the client. -/
def ContentValue (S : BCtx V) (sc : Scope V) (cs : List (Chunk Js)) (v : V) : Prop :=
  match lower (.content cs) with
  | .static s => v = S.srv.ofString s
  | .value cs => attrValue S.srv sc (avalOf cs) = .ok v

/-- **html.textarea.server**, content: likewise, the server output of a `textarea` with the content `cs`, static text or chunks with
    expression tags, has the String of the value of this content, escaped and guarded, between its tags. If the content is empty
    text, the text is that of the `defaultValue`. -/
theorem area_content {P : BProg} {S : BCtx V} (hS : S.Lawful) (ht : ∀ s, S.text (S.srv.ofString s) = .ok s ∧ S.nullish (S.srv.ofString s) = false)
    {Mk : Markers} {n : Nat} {sc : Scope V} {items : List BItem} {cs : List (Chunk Js)} {body head : Str} {l l' : Calls V}
    (hb : Unbound items) (h1 : NoKey S .html sc "value" items) (hc : lower (.content cs) ≠ .static "")
    (h : bssr P S Mk (n + 1) sc [areaNode items cs] l = (.ok (body, head), l')) :
    ∃ v as inner, ContentValue S sc cs v ∧ body = wrap Mk "textarea" as inner ∧ attrIs as "value" none ∧
      (S.nullish v = false → ∃ s, S.text v = .ok s ∧ ReadsAs inner s) ∧
      (∀ s, lower (.content cs) = .static s → ReadsAs inner s) := by
  have hub : ∀ a, Unbound (items ++ [.plain (.attr "value" a)]) := by
    intro a name b hm
    rcases List.mem_append.mp hm with hm | hm
    · exact hb name b hm
    · simp at hm
  have hno : NoKey S .html sc "value" ([] : List BItem) := by intro i hi; cases hi
  unfold areaNode areaItems at h
  unfold ContentValue
  cases hl : lower (.content cs) with
  | static s =>
    have hs : s ≠ "" := fun e => hc (by rw [hl, e])
    simp only [hl, hs, ite_false] at h
    obtain ⟨v, as, inner, q1, q2, q3, q4, _⟩ := area_attribute (post := []) hS (by decide +kernel) (hub _) h1 hno h
    have hv : v = S.srv.ofString s := (E.pure_ok q1).symm
    have hr : ReadsAs inner s := by
      obtain ⟨s', g1, g2⟩ := q4 (by rw [hv]; exact (ht s).2)
      rw [hv, (ht s).1] at g1; cases g1; exact g2
    exact ⟨v, as, inner, hv, q2, q3, q4, fun s' h' => by cases h'; exact hr⟩
  | value cs' =>
    simp only [hl] at h
    obtain ⟨v, as, inner, q1, q2, q3, q4, _⟩ := area_attribute (post := []) hS (by decide +kernel) (hub _) h1 hno h
    exact ⟨v, as, inner, q1, q2, q3, q4, fun s' h' => by cases h'⟩

/-- **html.textarea.server-default-value**: the server output of a `textarea` with a `defaultValue` attribute (in any case of its
    letters), without a `value` and without content, has the String of its value between its tags, escaped and guarded, and nothing for
    undefined and null. -/
theorem area_default_value {P : BProg} {S : BCtx V} (hS : S.Lawful) {Mk : Markers} {n : Nat} {sc : Scope V} {name : String} {a : AVal}
    {pre post : List BItem} {body head : Str} {l l' : Calls V} (hn : name.toLower = "defaultvalue")
    (hb : Unbound (pre ++ .plain (.attr name a) :: post)) (hv : NoKey S .html sc "value" (pre ++ .plain (.attr name a) :: post))
    (h1 : NoKey S .html sc "defaultvalue" pre) (h2 : NoKey S .html sc "defaultvalue" post)
    (h : bssr P S Mk (n + 1) sc [.element .html "textarea" (pre ++ .plain (.attr name a) :: post) []] l = (.ok (body, head), l')) :
    ∃ v as inner, attrValue S.srv sc a = .ok v ∧ body = wrap Mk "textarea" as inner ∧
      (S.nullish v = false → ∃ s, S.text v = .ok s ∧ ReadsAs inner s) ∧ (S.nullish v = true → inner = []) := by
  obtain ⟨t, l1, ks, k1, k2, k3⟩ := page_ok not_special.2.1 (by decide) h
  rw [page_markup _ _ _ _ (by decide) (by decide) (by decide)] at k3
  obtain ⟨v, e, q1, q2, q3, q4, q5⟩ := area_entry hS (.inr rfl) hn k1 h1 h2
  have hc := no_content hS hb k1
  have hnone : findE "value" t.entries = none := by
    rw [(steps_adds hS _ k1).1.same]
    · rfl
    · rintro x ⟨i, hi, ha⟩ hx; rw [hx] at ha; exact hv i hi _ ha
  have k2 : Shows P S Mk n none sc [] (contentOf "textarea" true t) ks := by simpa [childSel] using k2
  simp only [contentOf, hc, ite_true, hnone, areaDefault, q2, Option.bind_some] at k2
  refine ⟨v, _, _, q1, k3, fun hv => ?_, fun hv => ?_⟩
  · obtain ⟨s, hs, ho⟩ := q5 hv
    rw [ho] at k2
    exact ⟨s, hs, readsAs (area_inner (o := some s) k2)⟩
  · rw [q4 hv] at k2
    rw [area_inner (o := none) k2]; rfl

/-! ## The select element -/

/-- **The server output of a `select` without a binding**: its start tag has neither a `value` nor a `defaultValue` attribute, and
    every option in its content, at any depth in the output, is as `OptionSpec` says for the value of the `select` (`selVal`): it
    comes from an `option` of the source that is rendered there, and has the `selected` attribute exactly when its own start tag
    gives it or the `select` has a value that the value of the option matches. -/
theorem select_tag {P : BProg} {S : BCtx V} (hS : S.Lawful) {Mk : Markers} {n : Nat} {sc : Scope V} {items : List BItem}
    {cs : List BNode} {body head : Str} {l l' : Calls V} (hb : Unbound items)
    (h : bssr P S Mk (n + 1) sc [.element .html "select" items cs] l = (.ok (body, head), l')) :
    ∃ t l1 as s multiple, ∃ ks : List (DNode Unit), startTag S .html "select" false items sc l = (.ok t, l1) ∧
      bFragScope S sc cs = .ok s ∧ body = wrap Mk "select" as (serList (dStripL ks)) ∧
      attrIs as "value" none ∧ attrIs as "defaultvalue" none ∧ (multiple = true ↔ hasAttr as "multiple") ∧
      optsL (OptionSpec P S Mk n ((selVal S t.entries).map (⟨·, multiple⟩)) s cs) ks := by
  obtain ⟨t, l1, ks, h1, h2, h3⟩ := page_ok not_special.2.2 (by decide) h
  rw [page_markup _ _ _ _ (by decide) (by decide) (by decide)] at h3
  have hcont : contentOf "select" cs.isEmpty t = none := by simp [contentOf, no_content hS hb h1]
  have hsel : childSel S "select" t none =
      (selVal S t.entries).map (⟨·, (dataOf "select" t).attrs.any (·.1 == "multiple")⟩) := by simp [childSel]
  rw [hsel, hcont] at h2
  obtain ⟨s, m, m', hs, r⟩ := h2
  have hno : ∀ nm, nm = "value" ∨ nm = "defaultvalue" → attrIs (dAttrs (dataOf "select" t)) nm none := by
    intro nm hnm
    rw [attrIs, lookup_dAttrs _ nm (by rcases hnm with h | h <;> rw [h] <;> decide) (by rcases hnm with h | h <;> rw [h] <;> decide)]
    have : (dataOf "select" t).attrs.lookup nm = none := by
      rw [List.lookup_eq_none_iff]
      intro p hp
      have hp' := hp
      simp only [dataOf, List.mem_filterMap] at hp'
      obtain ⟨e, _, he⟩ := hp'
      have hne : nm ≠ p.1 := by
        intro hh
        rcases hnm with h | h
        · exact no_value_attr (.inl rfl) t p hp (by rw [← hh, h])
        · obtain ⟨_, k | k | k⟩ := emit_some he
          · exact absurd k.2.1 (by decide)
          · exact absurd k.2.1 (by decide)
          · exact k.1 (by rw [← k.2.2.1, ← hh, h])
      simpa using hne
    rw [this]
  exact ⟨t, l1, _, s, (dataOf "select" t).attrs.any (·.1 == "multiple"), ks, h1, hs, h3, hno _ (.inl rfl), hno _ (.inr rfl),
    by rw [hasAttr_dAttrs _ _ (by decide) (by decide)], bList_opts r⟩

theorem entry_val {S : BCtx V} {ns : Ns} {tag nm : String} {b : Bool} {w w' : V} {e : Entry V} (h : mkEntry S ns tag nm b w w' = .ok e) :
    e.val = w := by
  simp only [mkEntry] at h
  obtain ⟨o, _, h⟩ := E.bind_ok h
  cases E.pure_ok h; rfl

theorem select_entry {S : BCtx V} (hS : S.Lawful) {name nm : String} (hk : name.toLower = nm) {a : AVal} {pre post : List BItem}
    {sc : Scope V} {t : Start V} {l l' : Calls V}
    (h : startTag S .html "select" false (pre ++ .plain (.attr name a) :: post) sc l = (.ok t, l'))
    (h1 : NoKey S .html sc nm pre) (h2 : NoKey S .html sc nm post) :
    ∃ v e, attrValue S.srv sc a = .ok v ∧ findE nm t.entries = some e ∧ e.val = v := by
  have hkey : keyOf .html name = nm := hk
  obtain ⟨v, w', e, k1, _, k3, k4⟩ := entry_stays hS h (hkey ▸ h1) (hkey ▸ h2)
  rw [hkey] at k4
  exact ⟨v, e, k1, k4, entry_val k3⟩

theorem no_entry {S : BCtx V} (hS : S.Lawful) {nm : String} {items : List BItem} {sc : Scope V} {t : Start V} {l l' : Calls V}
    (h : startTag S .html "select" false items sc l = (.ok t, l')) (hk : NoKey S .html sc nm items) : findE nm t.entries = none := by
  rw [(steps_adds hS _ h).1.same]
  · rfl
  · rintro x ⟨i, hi, ha⟩ hx; rw [hx] at ha; exact hk i hi _ ha

/-- **html.select.server**: the server output of a `select` with a `value` attribute (in any case of its letters) whose value is `v`
    omits the attribute, and every option in it has the `selected` attribute exactly when its start tag gives it or its value matches
    `v` (`Matches`, html.select.server-compare; `multiple` says whether the output has the attribute `multiple`). `v` is not undefined,
    or there is no `defaultValue`. -/
theorem select_value {P : BProg} {S : BCtx V} (hS : S.Lawful) {Mk : Markers} {n : Nat} {sc : Scope V} {name : String} {a : AVal}
    {pre post : List BItem} {cs : List BNode} {body head : Str} {l l' : Calls V} (hn : name.toLower = "value")
    (hb : Unbound (pre ++ .plain (.attr name a) :: post)) (h1 : NoKey S .html sc "value" pre) (h2 : NoKey S .html sc "value" post)
    (hd : NoKey S .html sc "defaultvalue" (pre ++ .plain (.attr name a) :: post) ∨
      ∀ v, attrValue S.srv sc a = .ok v → S.isUndefined v = false)
    (h : bssr P S Mk (n + 1) sc [.element .html "select" (pre ++ .plain (.attr name a) :: post) cs] l = (.ok (body, head), l')) :
    ∃ v as s multiple, ∃ ks : List (DNode Unit), attrValue S.srv sc a = .ok v ∧ bFragScope S sc cs = .ok s ∧
      body = wrap Mk "select" as (serList (dStripL ks)) ∧ attrIs as "value" none ∧ (multiple = true ↔ hasAttr as "multiple") ∧
      optsL (OptionSpec P S Mk n (some ⟨v, multiple⟩) s cs) ks := by
  obtain ⟨t, l1, as, s, m, ks, k1, k2, k3, k4, _, k6, k7⟩ := select_tag hS hb h
  obtain ⟨v, e, q1, q2, q3⟩ := select_entry hS hn k1 h1 h2
  refine ⟨v, as, s, m, ks, q1, k2, k3, k4, k6, ?_⟩
  have : selVal S t.entries = some v := by
    simp only [selVal, q2]
    rcases hd with hd | hd
    · rw [no_entry hS k1 hd]; simp only [q3]
    · cases findE "defaultvalue" t.entries with
      | none => simp only [q3]
      | some d => simp only [q3, hd v q1, Bool.false_eq_true, ite_false]
  rw [this] at k7; exact k7

/-- **html.select.server**, no value: in a `select` without a value and a default value, no option gets the `selected` attribute from
    the server, also none whose value is undefined: it has it exactly when its own start tag gives it. -/
theorem select_without_value {P : BProg} {S : BCtx V} (hS : S.Lawful) {Mk : Markers} {n : Nat} {sc : Scope V} {items : List BItem}
    {cs : List BNode} {body head : Str} {l l' : Calls V} (hb : Unbound items) (h1 : NoKey S .html sc "value" items)
    (h2 : NoKey S .html sc "defaultvalue" items)
    (h : bssr P S Mk (n + 1) sc [.element .html "select" items cs] l = (.ok (body, head), l')) :
    ∃ as s, ∃ ks : List (DNode Unit), bFragScope S sc cs = .ok s ∧ body = wrap Mk "select" as (serList (dStripL ks)) ∧
      optsL (OptionSpec P S Mk n none s cs) ks ∧
      (∀ m sc' ns dyn is os as ks', OptionOf P S Mk m none sc' ns dyn is os as ks' → hasAttr as "selected" →
        ∃ t l l', startTag S ns "option" dyn is sc' l = (.ok t, l') ∧ hasAttr (dAttrs (dataOf "option" t)) "selected") := by
  obtain ⟨t, l1, as, s, m, ks, k1, k2, k3, _, _, _, k7⟩ := select_tag hS hb h
  have : selVal S t.entries = none := by simp only [selVal, no_entry hS k1 h1, no_entry hS k1 h2]; rfl
  rw [this] at k7
  refine ⟨as, s, ks, k2, k3, k7, ?_⟩
  rintro m sc' ns dyn is os as ks' ⟨t, v, l, l', g1, _, _, _, g5⟩ hs
  rcases g5.mp hs with g | ⟨_, _, g, _⟩
  · exact ⟨t, l, l', g1, g⟩
  · cases g

/-- **html.select.default-value** on the server: a `select` with a `defaultValue` attribute whose value is `d`, and without a `value`
    or with one that is undefined, omits the attribute, and its options are marked as for the value `d`. -/
theorem select_default {P : BProg} {S : BCtx V} (hS : S.Lawful) {Mk : Markers} {n : Nat} {sc : Scope V} {name : String} {a : AVal}
    {pre post items : List BItem} {cs : List BNode} {body head : Str} {l l' : Calls V} (hn : name.toLower = "defaultvalue")
    (hi : items = pre ++ .plain (.attr name a) :: post)
    (hb : Unbound items) (h1 : NoKey S .html sc "defaultvalue" pre) (h2 : NoKey S .html sc "defaultvalue" post)
    (hv : NoKey S .html sc "value" items ∨ ∃ nm b pre' post', items = pre' ++ .plain (.attr nm b) :: post' ∧ nm.toLower = "value" ∧
      NoKey S .html sc "value" pre' ∧ NoKey S .html sc "value" post' ∧ ∀ v, attrValue S.srv sc b = .ok v → S.isUndefined v = true)
    (h : bssr P S Mk (n + 1) sc [.element .html "select" items cs] l = (.ok (body, head), l')) :
    ∃ d as s multiple, ∃ ks : List (DNode Unit), attrValue S.srv sc a = .ok d ∧ bFragScope S sc cs = .ok s ∧
      body = wrap Mk "select" as (serList (dStripL ks)) ∧ attrIs as "value" none ∧ attrIs as "defaultvalue" none ∧
      (multiple = true ↔ hasAttr as "multiple") ∧ optsL (OptionSpec P S Mk n (some ⟨d, multiple⟩) s cs) ks := by
  obtain ⟨t, l1, as, s, m, ks, k1, k2, k3, k4, k5, k6, k7⟩ := select_tag hS hb h
  obtain ⟨d, e, q1, q2, q3⟩ := select_entry hS hn (hi ▸ k1) h1 h2
  refine ⟨d, as, s, m, ks, q1, k2, k3, k4, k5, k6, ?_⟩
  have : selVal S t.entries = some d := by
    rcases hv with hv | ⟨nm, b, pre', post', e1, e2, e3, e4, e5⟩
    · simp only [selVal, no_entry hS k1 hv, q2, Option.map_some, q3]
    · obtain ⟨w, x, r1, r2, r3⟩ := select_entry hS e2 (e1 ▸ k1) e3 e4
      simp only [selVal, r2, q2, r3, e5 w r1, ite_true, q3]
  rw [this] at k7; exact k7

/-! ## The value of an option -/

/-- The text of an `option` whose source is `src` (html.select.server-compare): character references are decoded
    (sec-decodecharacterreferences), then white space is processed (sec-whitespace). -/
def optionText (refs : SvelteSyntax.NamedRefs) (src : String) : String :=
  match SvelteRender.BindEventsExt.Markup.clean ⟨false, false, false, false⟩
    [.text ((SvelteSyntax.decodeCharRefs refs false (src.toList.map Char.toNat)).map Char.ofNat)] with
  | [.text s] => String.ofList s
  | _ => ""

/-- The children of an `option` whose content is text. -/
def optionKids (refs : SvelteSyntax.NamedRefs) (src : String) : List BNode :=
  if optionText refs src = "" then [] else [.text [.text (optionText refs src)]]

/-- The text of an option: if the decoded source is `core` with white space around it, it is `core`; if it is only white space, it is
    empty. -/
theorem optionText_core (refs : SvelteSyntax.NamedRefs) (src : String) {w core w' : List Char}
    (h : (SvelteSyntax.decodeCharRefs refs false (src.toList.map Char.toNat)).map Char.ofNat = w ++ core ++ w')
    (hw : SvelteRender.Pkg02Markup12.Ws w) (hw' : SvelteRender.Pkg02Markup12.Ws w') (hc : SvelteRender.Pkg02Markup12.Solid core) :
    optionText refs src = String.ofList core := by
  obtain ⟨⟨a, xs, rfl, ha⟩, ys, b, he, hb⟩ := hc
  open SvelteRender.BindEventsExt.Markup in
  have h1 : trimStart (w ++ (a :: xs) ++ w') = a :: xs ++ w' := by
    rw [List.append_assoc, SvelteRender.Pkg02Markup12.trimStart_ws hw]; simp [trimStart, ha]
  open SvelteRender.BindEventsExt.Markup in
  have h2 : trimEnd (a :: xs ++ w') = a :: xs := by
    rw [he, List.append_assoc]
    exact SvelteRender.Pkg02Markup12.trimEnd_solid ys hb hw'
  open SvelteRender.BindEventsExt.Markup in
  have h3 : endsWs (a :: xs) = false := by
    rw [he, SvelteRender.Pkg02Markup12.endsWs_append]; simpa [endsWs] using hb
  open SvelteRender.BindEventsExt.Markup in
  have h4 : wsOnly (.text (w ++ (a :: xs) ++ w')) = false := by simp [wsOnly, ha]
  open SvelteRender.BindEventsExt.Markup in
  have h5 : wsOnly (.text (a :: xs ++ w')) = false := by simp [wsOnly, ha]
  open SvelteRender.BindEventsExt.Markup in
  have h6 : clean ⟨false, false, false, false⟩ [.text (w ++ (a :: xs) ++ w')] = [.text (a :: xs)] := by
    simp only [clean, step1, List.filter, Bool.false_eq_true, ite_false, trimLead, List.dropWhile, h4, h1, trimTrail, ite_true, h5, h2,
      step5, fixStart, fixEnd, isExpr, startsWs, ha, h3, List.head?, Bool.not_false, Bool.or_true, keepText]
    simp
  unfold optionText; rw [h, h6]

/-- **html.select.server-compare**, an option with a `value` attribute: its value is that of the attribute, not converted. -/
theorem option_attribute {S : BCtx V} (hS : S.Lawful) {name : String} {a : AVal} {pre post : List BItem} {cs : List BNode}
    {sc : Scope V} {t : Start V} {l l' : Calls V} (hn : name.toLower = "value")
    (h : startTag S .html "option" false (pre ++ .plain (.attr name a) :: post) sc l = (.ok t, l'))
    (h1 : NoKey S .html sc "value" pre) (h2 : NoKey S .html sc "value" post) :
    ∃ v, attrValue S.srv sc a = .ok v ∧ optionVal S sc t.entries cs = .ok (some v) := option_value_attr hS hn h h1 h2

theorem option_no_value {S : BCtx V} (hS : S.Lawful) {items : List BItem} {sc : Scope V} {t : Start V} {l l' : Calls V}
    (h : startTag S .html "option" false items sc l = (.ok t, l')) (h1 : NoKey S .html sc "value" items) :
    findE "value" t.entries = none := by
  rw [(steps_adds hS _ h).1.same]
  · rfl
  · rintro x ⟨i, hi, ha⟩ hx; rw [hx] at ha; exact h1 i hi _ ha

/-- **html.select.server-compare**, an option without a `value` attribute whose content is a single expression tag: its value is that of
    the expression, not converted. -/
theorem option_expression {S : BCtx V} (hS : S.Lawful) {items : List BItem} {e : Js} {sc : Scope V} {t : Start V} {l l' : Calls V}
    (h : startTag S .html "option" false items sc l = (.ok t, l')) (h1 : NoKey S .html sc "value" items) {v : V}
    (hv : S.srv.eval sc e = .ok v) : optionVal S sc t.entries [.text [.expr e]] = .ok (some v) := by
  simp only [optionVal, option_no_value hS h h1, hv]; rfl

/-- **html.select.server-compare**, an option without a `value` attribute whose content is text: its value is the String of the decoded
    text without the white space around it, not escaped, although the output shows it escaped. -/
theorem option_text {S : BCtx V} (hS : S.Lawful) {items : List BItem} (refs : SvelteSyntax.NamedRefs) (src : String) {sc : Scope V}
    {t : Start V} {l l' : Calls V} (h : startTag S .html "option" false items sc l = (.ok t, l')) (h1 : NoKey S .html sc "value" items)
    {w core w' : List Char}
    (hs : (SvelteSyntax.decodeCharRefs refs false (src.toList.map Char.toNat)).map Char.ofNat = w ++ core ++ w')
    (hw : SvelteRender.Pkg02Markup12.Ws w) (hw' : SvelteRender.Pkg02Markup12.Ws w') (hc : SvelteRender.Pkg02Markup12.Solid core) :
    optionVal S sc t.entries (optionKids refs src) = .ok (some (S.ofString (String.ofList core))) := by
  have h2 := optionText_core refs src hs hw hw' hc
  have h3 : String.ofList core ≠ "" := by
    obtain ⟨⟨a, xs, rfl, _⟩, _⟩ := hc
    intro h; have := congrArg String.toList h; simp at this
  unfold optionKids; rw [h2, ite_eq_right h3]
  simp only [optionVal, option_no_value hS h h1, textRun]
  show (Except.ok (some (S.ofString (String.ofList core ++ ""))) : R V (Option V)) = _
  rw [String.append_empty]

end SvelteSSR.Pkg02Markup14
