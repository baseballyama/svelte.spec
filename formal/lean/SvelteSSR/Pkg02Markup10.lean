/-
  Annex D.7 (SvelteSSR), work package 02-markup-10: the server output of a boolean attribute name with a String value
  on an element with a spread attribute (attr.spread.boolean-string), on the start tags of
  `Pkg19CustomElements08.lean` (`srvTag`, sec-serializeattribute). The client part is
  `SvelteRender/Pkg02Markup10Reqs.lean`.
-/
import SvelteSSR.Pkg19CustomElements08Names
import SvelteSSR.FullAttrs
import SvelteRender.Pkg02Markup09Route

namespace SvelteSSR.Pkg02Markup10

open SvelteCore SvelteRender SvelteSSR.Pkg19CustomElements08

variable {V : Type}

/-- The facts of ECMA-262 about Strings that the theorem uses: a String is neither undefined nor null and no function,
    and it is truthy unless it is empty. -/
def StringLaws (S : XCtx V) : Prop :=
  ∀ v s, S.string? v = some s → S.nullish v = false ∧ S.isFn v = false ∧ (S.truthy v = true ∨ s = "")

/-- A boolean attribute name, in any case, is not a name that the server leaves out. -/
theorem boolean_kept {k : String} (hb : isBooleanAttr k.toLower = true) : Pkg11Bindings04.skipName k = false := by
  have h0 : ∀ b ∈ booleanAttrNames, ¬ "on".toList <+: b.toList ∧ ¬ "$$".toList <+: b.toList ∧ b ≠ "" ∧
      ∀ c ∈ b.toList, 'a' ≤ c ∧ c ≤ 'z' := by decide
  obtain ⟨h1, h2, h3, h4⟩ := h0 _ (List.contains_iff_mem.mp hb)
  have hl : k.toLower.toList = k.toList.map Char.toLower := SvelteRender.Pkg02Markup09.lower_list k
  have hc : ∀ c ∈ k.toList, 'a' ≤ c.toLower ∧ c.toLower ≤ 'z' := fun c hc =>
    h4 _ (by rw [hl]; exact List.mem_map.mpr ⟨c, hc, rfl⟩)
  have hd : k.startsWith "$$" = false := by
    cases hx : k.startsWith "$$" with
    | false => rfl
    | true =>
      obtain ⟨t, ht⟩ := SvelteRender.Pkg02Markup09.starts_iff.mp hx
      refine absurd ?_ h2
      rw [hl, ← ht]
      exact ⟨t.map Char.toLower, by rw [List.map_append]; rfl⟩
  have he : (k == "") = false := by
    cases hx : (k == "") with
    | false => rfl
    | true => rw [beq_iff_eq.mp hx] at h3; exact absurd (by decide +kernel) h3
  have ho : k.toLower.startsWith "on" = false := by
    cases hx : k.toLower.startsWith "on" with
    | false => rfl
    | true => exact absurd (SvelteRender.Pkg02Markup09.starts_iff.mp hx) h1
  have hw : k.toList.any (fun c => isWS c || c == '\r' || "\"'>/=".toList.contains c) = false := by
    rw [List.any_eq_false]
    intro c hm hx
    have h5 := hc c hm
    have : ∀ c : Char, (isWS c || c == '\r' || "\"'>/=".toList.contains c) = true →
        c ∈ [' ', '\t', '\n', '\x0c', '\r', '"', '\'', '>', '/', '='] := by
      intro c h
      simp only [isWS, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      revert h
      simp only [String.toList]
      intro h
      have e : "\"'>/=".toList = ['"', '\'', '>', '/', '='] := by decide
      simp only [String.toList] at e
      grind
    have h6 := this c hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h6
    rcases h6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd h5 (by decide)
  unfold Pkg11Bindings04.skipName
  rw [hd, he, hw, ho]; rfl

/-- **A boolean name with a String value is written as `name=""` on the server** (attr.spread.boolean-string): in every
    start tag with a spread attribute, for every key `k` of the merged object (`lastValue` of the entries of the
    attributes and spread objects in source order) whose name in lower case is a boolean attribute name and whose
    value is a String, also the empty one, the output has the attribute with the empty String. It does not matter
    whether the key comes from a spread attribute or from an attribute such as `disabled=""` (`static_entry`). -/
theorem server_boolean_string {S : XCtx V} (HS : StringLaws S) {tag : String} {sc : Scope V} {items : List Item}
    {t : Tag V} (hsp : items.any Item.isSpread = true) (hc : isCE .html tag items = false)
    (h : srvTag S .html tag items sc = .ok t) :
    ∃ es, mapR (srvEntries S .html sc) items = .ok es ∧
      ∀ k v s, lastValue k es.flatten = some v → isBooleanAttr k.toLower = true → S.string? v = some s →
        (k.toLower, "") ∈ t.d.attrs := by
  obtain ⟨es, h1, h2⟩ := spread_attrs S .html tag sc hsp h
  refine ⟨es, h1, fun k v s hv hb hs => (h2 _ _).mpr ⟨k, v, hv, ?_, ?_, ?_⟩⟩
  · obtain ⟨-, hf, -⟩ := HS v s hs
    simp [kept, hf, boolean_kept hb]
  · rw [hc]; rfl
  · obtain ⟨hn, -, ht⟩ := HS v s hs
    show serializeAttr S.toSCtx (isHtml .html && isBooleanAttr k.toLower) k.toLower v = _
    rw [hb]
    exact serializeAttr_boolean_present S.toSCtx _ v hn (ht.imp_right fun e => by rw [hs, e])

/-- **The empty String of a boolean name is written as `name=""` in every start tag** (attr.spread.boolean-string): also
    in SVG and MathML and on a custom element, where the other values of such a name are not those of a boolean
    attribute. `spreadName` is the name in the output: `k` in lower case, or `k` in these cases. -/
theorem server_empty_string {S : XCtx V} (HS : StringLaws S) (ht : ∀ v s, S.string? v = some s → S.text v = .ok s)
    {ns : Ns} {tag : String} {sc : Scope V} {items : List Item} {t : Tag V} (hsp : items.any Item.isSpread = true)
    (h : srvTag S ns tag items sc = .ok t) :
    ∃ es, mapR (srvEntries S ns sc) items = .ok es ∧
      ∀ k v, lastValue k es.flatten = some v → isBooleanAttr k.toLower = true → S.string? v = some "" →
        (spreadName ns (isCE ns tag items) k, "") ∈ t.d.attrs := by
  obtain ⟨es, h1, h2⟩ := spread_attrs S ns tag sc hsp h
  refine ⟨es, h1, fun k v hv hb hs => (h2 _ _).mpr ⟨k, v, hv, ?_, rfl, ?_⟩⟩
  · obtain ⟨-, hf, -⟩ := HS v "" hs
    simp [kept, hf, boolean_kept hb]
  · obtain ⟨hn, -, -⟩ := HS v "" hs
    have hne : spreadName ns (isCE ns tag items) k ≠ "translate" := by
      intro e
      have : k.toLower = "translate" := by
        unfold spreadName at e
        split at e
        · exact e
        · rw [e]; decide +kernel
      rw [this] at hb
      exact absurd hb (by decide)
    unfold outValue serializeAttr
    simp only [hn, hs, ht v "" hs, beq_iff_eq, hne, bne_self_eq_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    split <;> rfl

/-- **The server writes no function and no name that starts with `$$`** (attr.spread.skipped): every attribute of a
    start tag with a spread attribute, in every namespace and also on a custom element, is that of a key of the merged
    object that does not start with `$$` and whose value is not a function. (`class` and `style` are not among these
    attributes, `srvEntries`.) -/
theorem server_skipped {S : XCtx V} {ns : Ns} {tag : String} {sc : Scope V} {items : List Item} {t : Tag V}
    (hsp : items.any Item.isSpread = true) (h : srvTag S ns tag items sc = .ok t) :
    ∃ es, mapR (srvEntries S ns sc) items = .ok es ∧ ∀ nm s, (nm, s) ∈ t.d.attrs →
      ∃ k v, lastValue k es.flatten = some v ∧ nm = spreadName ns (isCE ns tag items) k ∧ S.isFn v = false ∧
        k.startsWith "$$" = false := by
  obtain ⟨es, h1, h2⟩ := spread_attrs S ns tag sc hsp h
  refine ⟨es, h1, fun nm s hm => ?_⟩
  obtain ⟨k, v, hv, hk, hn, -⟩ := (h2 nm s).mp hm
  simp only [kept, Bool.and_eq_true, Bool.not_eq_true'] at hk
  refine ⟨k, v, hv, hn, hk.1, ?_⟩
  have := hk.2
  simp only [Pkg11Bindings04.skipName, Bool.or_eq_false_iff] at this
  exact this.1.1.1

/-- The entry of an attribute with a text-only value: its name in lower case, and the String. -/
theorem static_entry {S : XCtx V} {sc : Scope V} (n s : String) :
    srvEntries S .html sc (.plain (.attr n (.text s))) = .ok [(srvName .html n, S.ofString s)] := rfl

end SvelteSSR.Pkg02Markup10
