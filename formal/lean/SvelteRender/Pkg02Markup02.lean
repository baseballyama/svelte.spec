/-
  Annex D.6 (SvelteRender), work package 02-markup-02: EvaluateAttributeValue
  (sec-evaluateattributevalue) of a text-only attribute value, from the source text of the component
  (attr.eval.text): the abstract syntax of the component (`SvelteSyntax.Build.construct`), the
  lowering of the attribute (`Lower.avalOf`, `Lower.lowerAttrs`) and its evaluation (`attrValue`,
  `attrString`), which the client and the server models share (`SvelteSSR.srvStep`).
-/
import SvelteRender.Lower
import SvelteRender.Attrs
import SvelteSyntax.Pkg02Markup02Build

namespace SvelteRender.Pkg02Markup02

open SvelteCore SvelteSyntax SvelteSyntax.Build SvelteSyntax.Pkg02Markup02

/-- A text-only value (attr.eval.text, sec-attributes-syntax): it is written with a value, and no
    chunk of it is an expression. -/
def TextOnly (v : AttrValue) : Prop :=
  v ≠ .boolean ∧ ∀ e sp, .expression e sp ∉ v.chunkList

/-- **A text-only value evaluates to its decoded text** (attr.eval.text), for the value of every
    attribute, class, style or directive item of every element, component or special element, at any
    depth of a component: there is a part `S[a, b)` of the source text such that the value is written
    `S[a, b)` and EvaluateAttributeValue gives the String DecodeCharacterReferences(`S[a, b)`, true),
    in every scope and for every JavaScript, on the client and on the server (`R`). The theorems of
    `SvelteSyntax/Pkg02Markup02.lean` with `inAttribute` true give that String, in particular
    `decode_attr_kept` (text.charref.attribute-without-semicolon). -/
theorem text_value {C : Ctx} {X : Ext} {c : Component} (h : construct C X = some c) {m : Mode}
    {e : Element} (ho : Occurs c m (.element e)) {it : AttrItem} (hi : it ∈ e.attributes)
    {v : AttrValue} (hv : itemValue it = some v) (ht : TextOnly v) :
    ∃ a b q, (v = .chunks q [] ∧ b ≤ a ∨ ∃ data, v = .chunks q [.text (C.str a b) data ⟨a, b⟩]) ∧
      ∀ {V : Type} (R : RCtx V) (sc : Scope V), attrValue R sc (Lower.avalOf v) =
        pure (R.ofString (cpsToString (decodeCharRefs C.refs true (C.cps a b)))) := by
  cases v with
  | boolean => exact absurd rfl ht.1
  | expression e _ sp => exact absurd (List.mem_singleton.mpr rfl) (ht.2 e sp)
  | chunks q cs =>
    obtain ⟨⟨a, b, hr⟩, -⟩ := attribute_decoded h ho hi hv
    rcases textOnly_value hr ht.2 with ⟨rfl, hle⟩ | rfl
    · refine ⟨a, b, q, .inl ⟨rfl, hle⟩, fun R sc => ?_⟩
      have h0 : C.cps a b = [] := by
        simp only [Ctx.cps, Array.toList_eq_nil_iff, Array.extract_eq_empty_iff]
        omega
      simp only [h0, decodeCharRefs]
      rfl
    · exact ⟨a, b, q, .inr ⟨_, rfl⟩, fun R sc => rfl⟩

/-- **The value of a text-only attribute is the decoding of what is written after its `=`**
    (attr.eval.text, sec-attributes-syntax): for every attribute (not a directive) of every element,
    component or special element with a text-only value, the source text has, from the start to the end
    of the attribute, the name, `=` with white space around it, and the value; `S[a, b)` is the value
    without its quotes (`ValueAt`), and EvaluateAttributeValue gives
    DecodeCharacterReferences(`S[a, b)`, true). -/
theorem text_value_at {C : Ctx} {X : Ext} {c : Component} (h : construct C X = some c) {m : Mode}
    {e : Element} (ho : Occurs c m (.element e)) {at' : Attribute} (hi : .attribute at' ∈ e.attributes)
    (ht : TextOnly at'.value) :
    ∃ q cs i a b, at'.value = .chunks q cs ∧ at'.name = C.str at'.span.start at'.nameSpan.stop ∧
      EqualsAt C.S at'.nameSpan.stop i ∧ ValueAt C.S i at'.span.stop q a b ∧
      Lower.avalOf at'.value = .text (cpsToString (decodeCharRefs C.refs true (C.cps a b))) ∧
      ∀ {V : Type} (R : RCtx V) (sc : Scope V), attrValue R sc (Lower.avalOf at'.value) =
        pure (R.ofString (cpsToString (decodeCharRefs C.refs true (C.cps a b)))) := by
  cases hv : at'.value with
  | boolean => rw [hv] at ht; exact absurd rfl ht.1
  | expression e _ sp => rw [hv] at ht; exact absurd (List.mem_singleton.mpr rfl) (ht.2 e sp)
  | chunks q cs =>
    obtain ⟨h1, i, a, b, h2, h3, hr⟩ := attribute_place_ok h ho hi q cs hv
    have hl : Lower.avalOf (.chunks q cs) =
        .text (cpsToString (decodeCharRefs C.refs true (C.cps a b))) := by
      rw [hv] at ht
      rcases textOnly_value hr ht.2 with ⟨rfl, hle⟩ | rfl
      · have h0 : C.cps a b = [] := by
          simp only [Ctx.cps, Array.toList_eq_nil_iff, Array.extract_eq_empty_iff]
          omega
        simp only [h0, decodeCharRefs]; rfl
      · rfl
    exact ⟨q, cs, i, a, b, rfl, h1, h2, h3, hl, fun R sc => by rw [hl]; rfl⟩

/-- **The content attribute of a text-only value is its decoded text** (attr.eval.text,
    attr.runtime.static): an ordinary attribute (not `class`, `style` or an event attribute) with a
    text-only value is lowered to an attribute of the same name, whose content attribute on the
    client is the String DecodeCharacterReferences(raw, true) of the source text of the value, which
    is in the place that `text_value_at` gives. -/
theorem text_attribute {C : Ctx} {X : Ext} {c : Component} (h : construct C X = some c) {m : Mode}
    {e : Element} (ho : Occurs c m (.element e)) {at' : Attribute} (hi : .attribute at' ∈ e.attributes)
    (ht : TextOnly at'.value) (hc : at'.name ≠ "class") (hs : at'.name ≠ "style") :
    ∃ q cs i a b, at'.value = .chunks q cs ∧ EqualsAt C.S at'.nameSpan.stop i ∧
      ValueAt C.S i at'.span.stop q a b ∧
      Lower.lowerAttrs [.attribute at'] = .ok [.attr at'.name (Lower.avalOf at'.value)] ∧
      ∀ {V : Type} (R : RCtx V) (sc : Scope V), attrString R sc at'.name (Lower.avalOf at'.value) =
        pure (some (cpsToString (decodeCharRefs C.refs true (C.cps a b)))) := by
  obtain ⟨q, cs, i, a, b, hv, -, h2, h3, hl, -⟩ := text_value_at h ho hi ht
  have hn : at'.value.singleExpression? = none := by
    cases hx : at'.value.singleExpression? with
    | none => rfl
    | some x =>
      exfalso
      rw [hv] at ht hx
      unfold AttrValue.singleExpression? at hx
      split at hx
      · rename_i heq; cases heq
      · rename_i heq; cases heq; exact ht.2 _ _ (List.mem_singleton.mpr rfl)
      · cases hx
  refine ⟨q, cs, i, a, b, hv, h2, h3, ?_, fun R sc => ?_⟩
  · simp [Lower.lowerAttrs, hc, hs, hn]
    rfl
  · rw [hl]; rfl

end SvelteRender.Pkg02Markup02
