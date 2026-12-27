/-
  Annex D.7 (SvelteSSR), work package 02-markup-15: the attributes of a start tag on the server
  (sec-attribute-runtime-server).

  * `emitP_pieces`, `emitM_pieces`: the text of the attributes is the concatenation of one piece for each item, in
    source order, or for each key of the merged object, in its order. `Writes` and `WritesKey` say what a piece is, with
    SerializeAttribute stated step by step (`SerializeAttribute`);
  * `serialize` (attr.server.serialize), `boolean_iff`, `boolean_static`, `boolean_custom`, `boolean_client`,
    `boolean_spread` (attr.server.boolean), `spread_keys`, `spread_text` (attr.server.spread), `default_value`, `default_value_spread`,
    `default_other` (attr.server.default-value).
-/
import SvelteSSR.Pkg02Markup15
import SvelteRender.Pkg02Markup09Thm

namespace SvelteSSR.Pkg02Markup15

open SvelteCore SvelteRender SvelteSSR
open SvelteRender.Pkg02Markup09 (isEvent)
open SvelteSSR.Pkg19CustomElements08 (spreadName lastValue)
open SvelteStatic (isJsWhitespace)

set_option autoImplicit false

variable {V : Type}

/-- The facts of ECMA-262 that the theorems use, and that the value sanitization of HTML is idempotent. -/
structure Laws (S : MCtx V) : Prop where
  text_string : ∀ v s, S.string? v = some s → S.text v = .ok s
  string_ofString : ∀ s, S.string? (S.ofString s) = some s
  nullish_ofString : ∀ s, S.nullish (S.ofString s) = false
  nullish_undefined : S.nullish S.undefined = true
  nullish_true : S.nullish S.true_ = false
  nullish_falsy : ∀ v, S.nullish v = true → S.truthy v = false
  string_truthy : ∀ v s, S.string? v = some s → S.truthy v = decide (s ≠ "")
  string_nullish : ∀ v s, S.string? v = some s → S.nullish v = false
  san_idem : ∀ t s, S.san t (S.san t s) = S.san t s

/-! ## SerializeAttribute -/

/-- Step 1: whether the attribute is serialized as a boolean attribute. -/
def AsBoolean (S : MCtx V) (name : String) (v : V) (isBoolean : Bool) : Prop :=
  isBoolean = true ∨ (name = "hidden" ∧ S.string? v ≠ some "until-found")

/-- Step 4: the value that is converted to a String. -/
def Replaced (S : MCtx V) (name : String) (v u : V) : Prop :=
  (name = "translate" ∧ ((S.boolOf? v = some true ∧ u = S.ofString "yes") ∨ (S.boolOf? v = some false ∧ u = S.ofString "no"))) ∨
    (¬ (name = "translate" ∧ ∃ b, S.boolOf? v = some b) ∧ u = v)

/-- **SerializeAttribute(name, value, isBoolean)** returns the text (sec-serializeattribute). -/
inductive SerializeAttribute (S : MCtx V) (name : String) (v : V) (isBoolean : Bool) : Str → Prop
  /-- Step 2. -/
  | nullish : S.nullish v = true → SerializeAttribute S name v isBoolean []
  /-- Step 3. -/
  | falsy : S.nullish v = false → AsBoolean S name v isBoolean → S.truthy v = false → S.string? v ≠ some "" →
      SerializeAttribute S name v isBoolean []
  /-- Step 5. -/
  | present : S.nullish v = false → AsBoolean S name v isBoolean → (S.truthy v = true ∨ S.string? v = some "") →
      SerializeAttribute S name v isBoolean (' ' :: name.toList ++ ['=', '"', '"'])
  /-- Steps 4 and 6. -/
  | text {u : V} {s : String} : S.nullish v = false → ¬ AsBoolean S name v isBoolean → Replaced S name v u →
      S.text u = .ok s →
      SerializeAttribute S name v isBoolean (' ' :: name.toList ++ ['=', '"'] ++ esc s.toList ++ ['"'])

/-- The text of attributes. -/
def txt (p : List (String × String)) : Str := (toD p).flatMap attrText

theorem txt_append (a b : List (String × String)) : txt (a ++ b) = txt a ++ txt b := by
  simp [txt, toD]

theorem txt_one (n s : String) : txt [(n, s)] = ' ' :: n.toList ++ ['=', '"'] ++ esc s.toList ++ ['"'] := by
  simp [txt, toD, attrText]

theorem ser_spec {S : MCtx V} {name : String} {v : V} {b : Bool} {o : Option String}
    (h : serializeAttr S.toSCtx b name v = .ok o) :
    SerializeAttribute S name v b (txt (o.toList.map (name, ·))) := by
  unfold serializeAttr at h
  dsimp only at h
  cases hn : S.nullish v with
  | true =>
    simp only [hn, ↓reduceIte] at h
    cases E.pure_ok h
    exact .nullish hn
  | false =>
    simp only [hn, Bool.false_eq_true, ↓reduceIte] at h
    have hb : (b || (name == "hidden" && S.string? v != some "until-found")) = true ↔ AsBoolean S name v b := by
      simp [AsBoolean]
    cases hB : (b || (name == "hidden" && S.string? v != some "until-found")) with
    | true =>
      simp only [hB, Bool.true_and, ↓reduceIte] at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hc
        cases E.pure_ok h
        exact .falsy hn (hb.mp hB) hc.1 hc.2
      · rename_i hc
        simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq, not_and, Decidable.not_not] at hc
        cases E.pure_ok h
        have : txt ((some "").toList.map (name, ·)) = ' ' :: name.toList ++ ['=', '"', '"'] := by
          simp [txt, toD, attrText, esc]
        rw [this]
        refine .present hn (hb.mp hB) ?_
        cases ht : S.truthy v with
        | true => exact .inl rfl
        | false => exact .inr (hc ht)
    | false =>
      simp only [hB, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨s, hs, h⟩ := E.bind_ok h
      cases E.pure_ok h
      have hnb : ¬ AsBoolean S name v b := fun e => by rw [hb.mpr e] at hB; cases hB
      show SerializeAttribute S name v b (txt [(name, s)])
      rw [txt_one]
      by_cases ht : name = "translate"
      · subst ht
        simp only [beq_self_eq_true, ↓reduceIte] at hs
        cases hv : S.boolOf? v with
        | none =>
          rw [hv] at hs
          exact .text hn hnb (.inr ⟨by simp [hv], rfl⟩) hs
        | some x =>
          rw [hv] at hs
          cases x with
          | true => exact .text hn hnb (.inl ⟨rfl, .inl ⟨hv, rfl⟩⟩) hs
          | false => exact .text hn hnb (.inl ⟨rfl, .inr ⟨hv, rfl⟩⟩) hs
      · rw [ite_eq_right (by simpa using ht)] at hs
        exact .text hn hnb (.inr ⟨fun e => ht e.1, rfl⟩) hs

/-- An attribute that is written has the name, and a text of its own. -/
theorem put_ok {S : MCtx V} {ns : Ns} {nm : String} {w : V} {acc as : List (String × String)}
    (h : put S ns nm w acc = .ok as) : ∃ o : Option String, as = acc ++ o.toList.map (nm, ·) ∧
      serializeAttr S.toSCtx (isHtml ns && isBooleanAttr nm) nm w = .ok o := by
  unfold put at h
  obtain ⟨o, ho, h⟩ := E.bind_ok h
  refine ⟨o, ?_, ho⟩
  cases o <;> cases E.pure_ok h <;> simp

/-! ## A start tag without a spread attribute -/

/-- Another attribute of the start tag has the name `t` and a value that is neither undefined nor null. -/
def Given (S : MCtx V) (ns : Ns) (sc : Scope V) (t : String) (items : List It) : Prop :=
  ∃ n v w, It.attr n v ∈ items ∧ isEvent n v = false ∧ dflt n = none ∧ srvName ns n = t ∧
    attrValue S.srv sc v = .ok w ∧ S.nullish w = false

theorem given_iff {S : MCtx V} {ns : Ns} {sc : Scope V} {t : String} : ∀ {items : List It} {b : Bool},
    given S ns sc t items = .ok b → (b = true ↔ Given S ns sc t items)
  | [], b, h => by cases E.pure_ok h; simp [Given]
  | .spread e :: is, b, h => by
    rw [given_iff (items := is) h]
    simp [Given]
  | .dir d :: is, b, h => by
    rw [given_iff (items := is) h]
    simp [Given]
  | .attr n v :: is, b, h => by
    unfold given at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none, beq_iff_eq] at hc
      obtain ⟨w, hw, h⟩ := E.bind_ok h
      split at h
      · rename_i hn
        rw [given_iff (items := is) h]
        constructor
        · rintro ⟨n', v', w', hm, r⟩; exact ⟨n', v', w', List.mem_cons_of_mem _ hm, r⟩
        · rintro ⟨n', v', w', hm, h1, h2, h3, h4, h5⟩
          rcases List.mem_cons.mp hm with e | hm
          · cases e; rw [hw] at h4; cases h4; rw [hn] at h5; cases h5
          · exact ⟨n', v', w', hm, h1, h2, h3, h4, h5⟩
      · rename_i hn
        cases E.pure_ok h
        exact ⟨fun _ => ⟨n, v, w, List.mem_cons_self, hc.1.1, hc.1.2, hc.2, hw, by simpa using hn⟩, fun _ => rfl⟩
    · rename_i hc
      rw [given_iff (items := is) h]
      constructor
      · rintro ⟨n', v', w', hm, r⟩; exact ⟨n', v', w', List.mem_cons_of_mem _ hm, r⟩
      · rintro ⟨n', v', w', hm, h1, h2, h3, h4, h5⟩
        rcases List.mem_cons.mp hm with e | hm
        · cases e; exact absurd (by simp [h1, h2, h3]) hc
        · exact ⟨n', v', w', hm, h1, h2, h3, h4, h5⟩

theorem static_not_dyn {v : AVal} {s : String} (h : staticText v = some s) : isDyn v = false := by
  cases v <;> first | rfl | exact nomatch h

theorem dyn_of_none {v : AVal} (h : staticText v = none) : isDyn v = true := by
  cases v <;> first | rfl | exact nomatch h

/-- **What an attribute of a start tag without a spread attribute contributes to the output**: `o` is its text. -/
inductive Writes (S : MCtx V) (ns : Ns) (tag : String) (ce : Bool) (sc : Scope V) (all : List It) : It → Str → Prop
  /-- An event attribute (attr.runtime.event-not-attribute). -/
  | event {n : String} {v : AVal} : isEvent n v = true → Writes S ns tag ce sc all (.attr n v) []
  /-- `defaultValue` or `defaultChecked` on another element than `input`. -/
  | dropped {n t : String} {v : AVal} : isEvent n v = false → dflt n = some t → isTag "input" ns tag = false →
      Writes S ns tag ce sc all (.attr n v) []
  /-- `defaultValue` (`defaultChecked`) next to a `value` (`checked`) that is neither undefined nor null. -/
  | overridden {n t : String} {v : AVal} : isEvent n v = false → dflt n = some t → isTag "input" ns tag = true →
      Given S (caseNs ns tag) sc t all → Writes S ns tag ce sc all (.attr n v) []
  /-- `defaultValue` (`defaultChecked`) otherwise. -/
  | default {n t : String} {v : AVal} {w : V} {o : Str} : isEvent n v = false → dflt n = some t →
      isTag "input" ns tag = true → ¬ Given S (caseNs ns tag) sc t all → value S ns ce true sc t v = .ok w →
      SerializeAttribute S t w (isHtml ns && isBooleanAttr t) o → Writes S ns tag ce sc all (.attr n v) o
  /-- A directive. -/
  | directive {d : String} : Writes S ns tag ce sc all (.dir d) []
  /-- The `value` of a `textarea` is its content (html.textarea.server), that of a `select` selects options
      (html.select.server). -/
  | content {n : String} {v : AVal} : isEvent n v = false → dflt n = none → isContent ns tag (srvName (caseNs ns tag) n) = true →
      Writes S ns tag ce sc all (.attr n v) []
  /-- Every other static attribute: its text under its name in the output. -/
  | static {n s : String} {v : AVal} : isEvent n v = false → dflt n = none →
      isContent ns tag (srvName (caseNs ns tag) n) = false → staticText v = some s →
      Writes S ns tag ce sc all (.attr n v) (' ' :: (srvName (caseNs ns tag) n).toList ++ ['=', '"'] ++ esc s.toList ++ ['"'])
  /-- Every other attribute: SerializeAttribute under its name in the output. -/
  | plain {n : String} {v : AVal} {w : V} {o : Str} : isEvent n v = false → dflt n = none → isDyn v = true →
      isContent ns tag (srvName (caseNs ns tag) n) = false → value S ns ce false sc (srvName (caseNs ns tag) n) v = .ok w →
      SerializeAttribute S (srvName (caseNs ns tag) n) w (isHtml ns && isBooleanAttr (srvName (caseNs ns tag) n)) o →
      Writes S ns tag ce sc all (.attr n v) o

/-- Two lists whose elements are related in order. -/
inductive Pairs {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Pairs R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} : R a b → Pairs R as bs → Pairs R (a :: as) (b :: bs)

theorem Pairs.split {α β : Type} {R : α → β → Prop} : ∀ {a b : List α} {l : List β}, Pairs R (a ++ b) l →
    ∃ la lb, l = la ++ lb ∧ Pairs R a la ∧ Pairs R b lb
  | [], _, l, h => ⟨[], l, rfl, .nil, h⟩
  | x :: a, b, _, .cons h1 h2 => by
    obtain ⟨la, lb, rfl, h3, h4⟩ := Pairs.split (a := a) h2
    exact ⟨_ :: la, lb, rfl, .cons h1 h3, h4⟩

theorem emitP_pieces {S : MCtx V} {ns : Ns} {tag : String} {ce : Bool} {sc : Scope V} {all : List It} :
    ∀ {is : List It} {acc as : List (String × String)}, is.any It.isSpread = false →
      emitP S ns tag ce sc all is acc = .ok as →
      ∃ ps, Pairs (Writes S ns tag ce sc all) is ps ∧ txt as = txt acc ++ ps.flatten
  | [], acc, as, _, h => by cases E.pure_ok h; exact ⟨[], .nil, by simp⟩
  | .spread e :: is, acc, as, hs, h => by simp [It.isSpread] at hs
  | .dir d :: is, acc, as, hs, h => by
    obtain ⟨ps, h1, h2⟩ := emitP_pieces (is := is) (by simpa [It.isSpread] using hs) (by simpa only [emitP] using h)
    exact ⟨[] :: ps, .cons .directive h1, by simpa using h2⟩
  | .attr n v :: is, acc, as, hs, h => by
    have hs' : is.any It.isSpread = false := by simpa [It.isSpread] using hs
    have skip : emitP S ns tag ce sc all is acc = .ok as → Writes S ns tag ce sc all (.attr n v) [] →
        ∃ ps, Pairs (Writes S ns tag ce sc all) (.attr n v :: is) ps ∧ txt as = txt acc ++ ps.flatten := by
      intro h w
      obtain ⟨ps, h1, h2⟩ := emitP_pieces hs' h
      exact ⟨[] :: ps, .cons w h1, by simpa using h2⟩
    have write : ∀ nm w acc', put S ns nm w acc = .ok acc' → emitP S ns tag ce sc all is acc' = .ok as →
        (∀ o, SerializeAttribute S nm w (isHtml ns && isBooleanAttr nm) o → Writes S ns tag ce sc all (.attr n v) o) →
        ∃ ps, Pairs (Writes S ns tag ce sc all) (.attr n v :: is) ps ∧ txt as = txt acc ++ ps.flatten := by
      intro nm w acc' hp h hw
      obtain ⟨o, rfl, ho⟩ := put_ok hp
      obtain ⟨ps, h1, h2⟩ := emitP_pieces hs' h
      refine ⟨_ :: ps, .cons (hw _ (ser_spec ho)) h1, ?_⟩
      rw [h2, txt_append]; simp
    unfold emitP at h
    split at h
    · rename_i he; exact skip h (.event he)
    · rename_i he
      rw [Bool.not_eq_true] at he
      split at h
      · rename_i t ht
        split at h
        · rename_i hi
          obtain ⟨g, hg, h⟩ := E.bind_ok h
          split at h
          · rename_i hgt; exact skip h (.overridden he ht hi ((given_iff hg).mp hgt))
          · rename_i hgt
            obtain ⟨w, hw, h⟩ := E.bind_ok h
            obtain ⟨acc', hp, h⟩ := E.bind_ok h
            exact write t w acc' hp h fun o ho => .default he ht hi (fun e => hgt ((given_iff hg).mpr e)) hw ho
        · rename_i hi; exact skip h (.dropped he ht (by simpa using hi))
      · rename_i ht
        split at h
        · rename_i hc; exact skip h (.content he ht hc)
        · rename_i hc
          rw [Bool.not_eq_true] at hc
          obtain ⟨acc', hp, h⟩ := E.bind_ok h
          unfold putAttr at hp
          split at hp
          · rename_i s hv
            cases E.pure_ok hp
            obtain ⟨ps, h1, h2⟩ := emitP_pieces hs' h
            exact ⟨_ :: ps, .cons (.static he ht hc hv) h1, by rw [h2, txt_append, txt_one]; simp⟩
          · rename_i hv
            obtain ⟨w, hw, hp⟩ := E.bind_ok hp
            exact write _ w acc' hp h fun o ho => .plain he ht (dyn_of_none hv) hc hw ho

theorem tagAttrs_plain {S : MCtx V} {ns : Ns} {tag : String} {items : List It} {sc : Scope V}
    {as : List (String × String)} (hs : items.any It.isSpread = false) (h : tagAttrs S ns tag items sc = .ok as) :
    ∃ ps, Pairs (Writes S ns tag (custom ns tag items) sc items) items ps ∧ txt as = ps.flatten := by
  unfold tagAttrs at h
  split at h
  · cases h
  · rw [hs] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨ps, h1, h2⟩ := emitP_pieces hs h
    exact ⟨ps, h1, by simpa [txt, toD] using h2⟩

/-- The piece of an attribute of a start tag without a spread attribute, between those of the attributes before and
    after it. -/
theorem piece {S : MCtx V} {ns : Ns} {tag : String} {pre post : List It} {i : It} {sc : Scope V}
    {as : List (String × String)} (hs : (pre ++ i :: post).any It.isSpread = false)
    (h : tagAttrs S ns tag (pre ++ i :: post) sc = .ok as) :
    ∃ pa o pb, txt as = pa.flatten ++ o ++ pb.flatten ∧
      Writes S ns tag (custom ns tag (pre ++ i :: post)) sc (pre ++ i :: post) i o ∧
      Pairs (Writes S ns tag (custom ns tag (pre ++ i :: post)) sc (pre ++ i :: post)) pre pa ∧
      Pairs (Writes S ns tag (custom ns tag (pre ++ i :: post)) sc (pre ++ i :: post)) post pb := by
  obtain ⟨ps, h1, h2⟩ := tagAttrs_plain hs h
  obtain ⟨pa, pb, rfl, h3, h4⟩ := h1.split
  cases h4 with
  | @cons _ o _ pb hw h4 => exact ⟨pa, o, pb, by rw [h2]; simp, hw, h3, h4⟩

/-- **The attributes of a start tag** (attr.server.serialize): for a start tag without a spread attribute, the text is
    one piece for each attribute, in source order. The piece of every attribute that is not static, an event attribute, a
    `defaultValue` or `defaultChecked`, or the value of a `textarea`, is SerializeAttribute of its value under its name
    in lower case (`srvName`: as written on SVG and MathML elements, `caseNs`). Nothing is merged: two attributes whose
    names differ only in case give two pieces. For static attributes see `serialize_static`, for a start tag with a spread
    attribute `spread_text`. -/
theorem serialize {S : MCtx V} {ns : Ns} {tag : String} {pre post : List It} {n : String} {v : AVal} {sc : Scope V}
    {as : List (String × String)} (hs : (pre ++ .attr n v :: post).any It.isSpread = false)
    (h : tagAttrs S ns tag (pre ++ .attr n v :: post) sc = .ok as)
    (hv : isDyn v = true) (he : isEvent n v = false) (hd : dflt n = none)
    (hc : isContent ns tag (srvName (caseNs ns tag) n) = false) :
    ∃ pa o pb w, txt as = pa.flatten ++ o ++ pb.flatten ∧
      value S ns (custom ns tag (pre ++ .attr n v :: post)) false sc (srvName (caseNs ns tag) n) v = .ok w ∧
      SerializeAttribute S (srvName (caseNs ns tag) n) w (isHtml ns && isBooleanAttr (srvName (caseNs ns tag) n)) o ∧
      Pairs (Writes S ns tag (custom ns tag (pre ++ .attr n v :: post)) sc (pre ++ .attr n v :: post)) pre pa ∧
      Pairs (Writes S ns tag (custom ns tag (pre ++ .attr n v :: post)) sc (pre ++ .attr n v :: post)) post pb := by
  obtain ⟨pa, o, pb, h2, hw, h3, h4⟩ := piece hs h
  cases hw with
  | plain _ _ _ _ h5 h6 => exact ⟨pa, o, pb, _, h2, h5, h6, h3, h4⟩
  | static _ _ _ e => rw [static_not_dyn e] at hv; cases hv
  | event e => rw [he] at e; cases e
  | dropped _ e _ => rw [hd] at e; cases e
  | overridden _ e _ _ => rw [hd] at e; cases e
  | default _ e _ _ _ _ => rw [hd] at e; cases e
  | content _ _ e => rw [hc] at e; cases e

/-- **A static attribute** (sec-attribute-runtime-server, attr.server.serialize, attr.server.hidden, attr.runtime.static):
    its piece is its name and its text, or the empty String, escaped, whatever the name is, also `hidden` and a boolean
    attribute name. -/
theorem serialize_static {S : MCtx V} {ns : Ns} {tag : String} {pre post : List It} {n s : String} {v : AVal}
    {sc : Scope V} {as : List (String × String)} (hs : (pre ++ .attr n v :: post).any It.isSpread = false)
    (h : tagAttrs S ns tag (pre ++ .attr n v :: post) sc = .ok as)
    (hv : staticText v = some s) (he : isEvent n v = false) (hd : dflt n = none)
    (hc : isContent ns tag (srvName (caseNs ns tag) n) = false) :
    ∃ pa pb, txt as = pa.flatten ++ (' ' :: (srvName (caseNs ns tag) n).toList ++ ['=', '"'] ++ esc s.toList ++ ['"']) ++
        pb.flatten ∧
      Pairs (Writes S ns tag (custom ns tag (pre ++ .attr n v :: post)) sc (pre ++ .attr n v :: post)) pre pa ∧
      Pairs (Writes S ns tag (custom ns tag (pre ++ .attr n v :: post)) sc (pre ++ .attr n v :: post)) post pb := by
  obtain ⟨pa, o, pb, h2, hw, h3, h4⟩ := piece hs h
  cases hw with
  | static _ _ _ e => rw [hv] at e; cases e; exact ⟨pa, pb, h2, h3, h4⟩
  | plain _ _ e => rw [static_not_dyn hv] at e; cases e
  | event e => rw [he] at e; cases e
  | dropped _ e _ => rw [hd] at e; cases e
  | overridden _ e _ _ => rw [hd] at e; cases e
  | default _ e _ _ _ _ => rw [hd] at e; cases e
  | content _ _ e => rw [hc] at e; cases e

/-! ## Boolean attributes -/

/-- SerializeAttribute of a value as a boolean attribute: the text is `name=""` if the value is truthy or the empty
    String, and empty otherwise. -/
theorem ser_boolean {S : MCtx V} (L : Laws S) {name : String} {v : V} {b : Bool} {o : Str} (hb : AsBoolean S name v b)
    (h : SerializeAttribute S name v b o) :
    ((S.truthy v = true ∨ S.string? v = some "") ∧ o = ' ' :: name.toList ++ ['=', '"', '"']) ∨
      (¬ (S.truthy v = true ∨ S.string? v = some "") ∧ o = []) := by
  cases h with
  | nullish hn =>
    refine .inr ⟨?_, rfl⟩
    rintro (h | h)
    · rw [L.nullish_falsy _ hn] at h; cases h
    · rw [L.string_nullish _ _ h] at hn; cases hn
  | falsy _ _ h1 h2 => exact .inr ⟨by simp [h1, h2], rfl⟩
  | present _ _ h1 => exact .inl ⟨h1, rfl⟩
  | text _ h1 => exact absurd hb h1

theorem boolName_facts : ∀ b ∈ booleanAttrNames, b ≠ "value" ∧ b ≠ "defaultvalue" ∧ b ≠ "defaultchecked" := by decide

theorem lower_defaultValue : "defaultValue".toLower = "defaultvalue" := by
  apply String.toList_injective; rw [Pkg02Markup09.lower_list]; decide

theorem lower_defaultChecked : "defaultChecked".toLower = "defaultchecked" := by
  apply String.toList_injective; rw [Pkg02Markup09.lower_list]; decide

theorem dflt_none_of_boolean {ns : Ns} {n : String} (hb : isBooleanAttr (srvName ns n) = true) : dflt n = none := by
  have hm := List.contains_iff_mem.mp hb
  have hf := boolName_facts _ hm
  unfold dflt
  split
  · rename_i e; rw [beq_iff_eq] at e; subst e
    unfold srvName at hm; split at hm
    · rw [lower_defaultValue] at hm; revert hm; decide
    · revert hm; decide
  · split
    · rename_i e; rw [beq_iff_eq] at e; subst e
      unfold srvName at hm; split at hm
      · rw [lower_defaultChecked] at hm; revert hm; decide
      · revert hm; decide
    · rfl

/-- **A boolean attribute** (attr.server.boolean): on an HTML element that is not a custom element and has no spread
    attribute, a boolean attribute with the value `w`, literal or not, is written as `name=""` if `w` is truthy, and is
    omitted if `w` is falsy, the empty String included. -/
theorem boolean_iff {S : MCtx V} (L : Laws S) {ns : Ns} {tag : String} {pre post : List It} {n : String} {v : AVal}
    {sc : Scope V} {as : List (String × String)} (hs : (pre ++ .attr n v :: post).any It.isSpread = false)
    (h : tagAttrs S ns tag (pre ++ .attr n v :: post) sc = .ok as) (hns : isHtml ns = true)
    (hce : custom ns tag (pre ++ .attr n v :: post) = false) (hv : isDyn v = true) (he : isEvent n v = false)
    (hb : isBooleanAttr (srvName (caseNs ns tag) n) = true) :
    ∃ pa o pb w, txt as = pa.flatten ++ o ++ pb.flatten ∧ attrValue S.srv sc v = .ok w ∧
      ((S.truthy w = true ∧ o = ' ' :: (srvName (caseNs ns tag) n).toList ++ ['=', '"', '"']) ∨ (S.truthy w = false ∧ o = [])) ∧
      Pairs (Writes S ns tag (custom ns tag (pre ++ .attr n v :: post)) sc (pre ++ .attr n v :: post)) pre pa ∧
      Pairs (Writes S ns tag (custom ns tag (pre ++ .attr n v :: post)) sc (pre ++ .attr n v :: post)) post pb := by
  have hc : isContent ns tag (srvName (caseNs ns tag) n) = false := by
    have := (boolName_facts _ (List.contains_iff_mem.mp hb)).1
    simp [isContent, this]
  obtain ⟨pa, o, pb, w, h1, h2, h3, h4, h5⟩ := serialize hs h hv he (dflt_none_of_boolean hb) hc
  rw [hns, hb, Bool.true_and] at h3
  have key : ∃ w', attrValue S.srv sc v = .ok w' ∧
      w = if S.string? w' = some "" then S.undefined else w' := by
    rw [hce] at h2
    unfold value at h2
    cases v with
    | bool => cases hv
    | text => cases hv
    | expr e =>
      obtain ⟨w', hw', h2⟩ := E.bind_ok h2
      refine ⟨w', hw', ?_⟩
      have := E.pure_ok h2
      simpa [hns, hb] using this.symm
    | concat e =>
      obtain ⟨w', hw', h2⟩ := E.bind_ok h2
      refine ⟨w', hw', ?_⟩
      have := E.pure_ok h2
      simpa [hns, hb] using this.symm
  obtain ⟨w', hw', rfl⟩ := key
  refine ⟨pa, o, pb, w', h1, hw', ?_, h4, h5⟩
  split at h3
  · rename_i e
    refine .inr ⟨by rw [L.string_truthy _ _ e]; simp, ?_⟩
    rcases ser_boolean L (.inl rfl) h3 with ⟨hx, _⟩ | ⟨_, hx⟩
    · rcases hx with hx | hx
      · rw [L.nullish_falsy _ L.nullish_undefined] at hx; cases hx
      · have := L.string_nullish _ _ hx; rw [L.nullish_undefined] at this; cases this
    · exact hx
  · rename_i e
    rcases ser_boolean L (.inl rfl) h3 with ⟨hx, ho⟩ | ⟨hx, ho⟩
    · exact .inl ⟨hx.resolve_right e, ho⟩
    · exact .inr ⟨by simpa using fun h => hx (.inl h), ho⟩

/-- A static boolean attribute, without a value or with any text, the empty one included, is present, with this text as its
    value (attr.server.boolean, attr.runtime.static). -/
theorem boolean_static {S : MCtx V} {ns : Ns} {tag : String} {pre post : List It} {n s : String} {v : AVal}
    {sc : Scope V} {as : List (String × String)} (hs : (pre ++ .attr n v :: post).any It.isSpread = false)
    (h : tagAttrs S ns tag (pre ++ .attr n v :: post) sc = .ok as) (hv : staticText v = some s)
    (he : isEvent n v = false) (hb : isBooleanAttr (srvName (caseNs ns tag) n) = true) :
    ∃ pa pb : List Str, txt as =
      pa.flatten ++ (' ' :: (srvName (caseNs ns tag) n).toList ++ ['=', '"'] ++ esc s.toList ++ ['"']) ++ pb.flatten := by
  have hc : isContent ns tag (srvName (caseNs ns tag) n) = false := by
    have := (boolName_facts _ (List.contains_iff_mem.mp hb)).1
    simp [isContent, this]
  obtain ⟨pa, pb, h1, _, _⟩ := serialize_static hs h hv he (dflt_none_of_boolean hb) hc
  exact ⟨pa, pb, h1⟩

/-- A boolean attribute of a custom element without a spread attribute (attr.server.serialize, attr.server.boolean): the
    empty String is not replaced there, so `name=""` is written for it and for a truthy value, and nothing otherwise. -/
theorem boolean_custom {S : MCtx V} (L : Laws S) {ns : Ns} {tag : String} {pre post : List It} {n : String} {v : AVal}
    {sc : Scope V} {as : List (String × String)} (hs : (pre ++ .attr n v :: post).any It.isSpread = false)
    (h : tagAttrs S ns tag (pre ++ .attr n v :: post) sc = .ok as)
    (hce : custom ns tag (pre ++ .attr n v :: post) = true) (hv : isDyn v = true) (he : isEvent n v = false)
    (hb : isBooleanAttr (srvName (caseNs ns tag) n) = true) :
    ∃ (pa : List Str) (o : Str) (pb : List Str) (w : V), txt as = pa.flatten ++ o ++ pb.flatten ∧
      attrValue S.srv sc v = .ok w ∧
      (((S.truthy w = true ∨ S.string? w = some "") ∧ o = ' ' :: (srvName (caseNs ns tag) n).toList ++ ['=', '"', '"']) ∨
        (¬ (S.truthy w = true ∨ S.string? w = some "") ∧ o = [])) := by
  have hc : isContent ns tag (srvName (caseNs ns tag) n) = false := by
    have := (boolName_facts _ (List.contains_iff_mem.mp hb)).1
    simp [isContent, this]
  have hns : isHtml ns = true := by
    unfold custom at hce; rw [Bool.and_eq_true] at hce; exact hce.1
  obtain ⟨pa, o, pb, w, h1, h2, h3, _, _⟩ := serialize hs h hv he (dflt_none_of_boolean hb) hc
  rw [hns, hb, Bool.true_and] at h3
  rw [hce] at h2
  refine ⟨pa, o, pb, w, h1, ?_, ser_boolean L (.inl rfl) h3⟩
  unfold value at h2
  cases v with
  | bool => cases hv
  | text => cases hv
  | expr e =>
    obtain ⟨w', hw', h2⟩ := E.bind_ok h2
    have := E.pure_ok h2
    simp at this
    exact this ▸ hw'
  | concat e =>
    obtain ⟨w', hw', h2⟩ := E.bind_ok h2
    have := E.pure_ok h2
    simp at this
    exact this ▸ hw'

/-- **The server and the client agree on a boolean attribute** (attr.server.boolean): under the hypotheses of
    `Pkg02Markup09.boolean_current`, by which the property of a boolean attribute that reflects its content attribute
    `a` makes it present on the client, the attribute is present in the client DOM if and only if its piece in the
    server output is `name=""`; otherwise that piece is empty. The element is neither an SVG nor a MathML element. (`autofocus` and `selected` have steps of their own on
    the client; `boolean_iff` includes them.) -/
theorem boolean_client {S : MCtx V} (L : Laws S) {C : Pkg02Markup09.ACtx V} (HC : Pkg02Markup09.Laws C)
    (hS : C.toRCtx = S.srv) {tag : String} (hcl : caseNs .html tag = .html) {I : Pkg02Markup09.Idl} {T : Pkg02Markup09.Tag}
    (hT : T.ns = .html) (hTc : T.custom = false) {pre post : List It} {n : String} {v : AVal} {sc : Scope V}
    {as : List (String × String)} (hs : (pre ++ .attr n v :: post).any It.isSpread = false)
    (h : tagAttrs S .html tag (pre ++ .attr n v :: post) sc = .ok as)
    (hce : custom .html tag (pre ++ .attr n v :: post) = false) (hv : isDyn v = true) (he : isEvent n v = false)
    (hb : isBooleanAttr n.toLower = true) (hn : n.toLower ≠ "autofocus" ∧ n.toLower ≠ "selected")
    {items : List Pkg02Markup09.Item} {text : String} {Lv : Pkg02Markup09.Live V} {p a : String}
    (hp : p = (Pkg02Markup09.aliases.lookup n.toLower).getD n.toLower) (hk : I.kind T.ns T.name p = .bool a)
    (ha : Pkg02Markup09.Alone I T items (n, v) (Pkg02Markup09.propSlots I T p))
    (hr : Pkg02Markup09.Reach C I T items text (Pkg02Markup09.propSlots I T p) sc Lv) :
    ∃ (pa pb : List Str) (q : Str), txt as = pa.flatten ++ q ++ pb.flatten ∧
      ((Pkg02Markup09.look Lv.dom.attrs (false, a)).isSome = true ↔ q = ' ' :: n.toLower.toList ++ ['=', '"', '"']) ∧
      ((Pkg02Markup09.look Lv.dom.attrs (false, a)).isSome = false ↔ q = []) := by
  obtain ⟨pa, q, pb, w, h1, h2, h3, _, _⟩ := boolean_iff L hs h rfl hce hv he (by rw [hcl]; exact hb)
  rw [hcl] at h3
  have hst : Pkg02Markup09.isStatic v = false := by cases v <;> first | rfl | cases hv
  obtain ⟨w', hw', _, hx⟩ := Pkg02Markup09.boolean_current HC hT hTc hst
    (show n.toLower ∈ Pkg02Markup09.booleanNames from List.contains_iff_mem.mp hb) hn hp ha hr
  have ht : C.truthy = S.truthy := (congrArg RCtx.truthy hS).trans rfl
  rw [hS] at hw'
  rw [hw'] at h2; cases h2
  have hx := hx a hk
  rw [ht] at hx
  refine ⟨pa, pb, q, h1, ?_, ?_⟩
  · rw [hx]
    rcases h3 with ⟨h3, rfl⟩ | ⟨h3, rfl⟩
    · exact ⟨fun _ => rfl, fun _ => h3⟩
    · rw [h3]; simp
  · rw [← Bool.not_eq_true, hx]
    rcases h3 with ⟨h3, rfl⟩ | ⟨h3, rfl⟩
    · rw [h3]; simp
    · rw [h3]; simp

/-! ## A start tag with a spread attribute -/

/-- The names that are never written for a key of a merged object (attr.server.spread): the empty name, a name that
    starts with `$$`, an event handler name, and a name with white space, one of `"`, `'`, `>`, `/`, `=`, or a noncharacter. -/
def Omitted (k : String) : Prop :=
  k = "" ∨ k.startsWith "$$" = true ∨ (k.toLower.startsWith "on" = true ∧ 2 < k.toList.length) ∨
    ∃ c ∈ k.toList, isJsWhitespace c = true ∨ c ∈ ['"', '\'', '>', '/', '='] ∨
      (0xFDD0 ≤ c.toNat ∧ c.toNat ≤ 0xFDEF) ∨ 0xFFFE ≤ c.toNat % 0x10000

theorem badChar_iff (c : Char) : badChar c = true ↔ isJsWhitespace c = true ∨ c ∈ ['"', '\'', '>', '/', '='] ∨
    (0xFDD0 ≤ c.toNat ∧ c.toNat ≤ 0xFDEF) ∨ 0xFFFE ≤ c.toNat % 0x10000 := by
  simp only [badChar, isNonchar, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.mem_cons,
    List.not_mem_nil, or_false, or_assoc]

theorem badKey_iff (k : String) : badKey k = true ↔ Omitted k := by
  simp only [badKey, Omitted, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, badChar_iff, Bool.and_eq_true,
    decide_eq_true_eq, gt_iff_lt, or_assoc]
  constructor
  · rintro (h | h | h | h)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr h))
    · exact .inr (.inr (.inl h))
  · rintro (h | h | h | h)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr h))
    · exact .inr (.inr (.inl h))

/-- The merged object has a value for the attribute `t` that is neither undefined nor null (nor a function). -/
def GivenM (S : MCtx V) (ns : Ns) (ce : Bool) (t : String) (m : List (String × V)) : Prop :=
  ∃ k v, (k, v) ∈ m ∧ spreadName ns ce k = t ∧ S.isFn v = false ∧ S.nullish v = false

theorem givenM_iff {S : MCtx V} {ns : Ns} {ce : Bool} {t : String} {m : List (String × V)} :
    givenM S ns ce t m = true ↔ GivenM S ns ce t m := by
  simp only [givenM, GivenM, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true']
  constructor
  · rintro ⟨⟨k, v⟩, h, ⟨h1, h2⟩, h3⟩; exact ⟨k, v, h, h1, h2, h3⟩
  · rintro ⟨k, v, h, h1, h2, h3⟩; exact ⟨(k, v), h, ⟨h1, h2⟩, h3⟩

/-- **What a property of the merged object contributes to the output.** -/
inductive WritesKey (S : MCtx V) (ns : Ns) (tag : String) (ce : Bool) (all : List (String × V)) : String × V → Str → Prop
  /-- Functions and the omitted names (attr.server.spread). -/
  | omitted {k : String} {v : V} : S.isFn v = true ∨ Omitted k → WritesKey S ns tag ce all (k, v) []
  /-- `defaultValue` or `defaultChecked` on another element than `input`. -/
  | dropped {k t : String} {v : V} : S.isFn v = false → ¬ Omitted k → dfltKey k = some t →
      isTag "input" ns tag = false → WritesKey S ns tag ce all (k, v) []
  /-- `defaultValue` (`defaultChecked`) next to a `value` (`checked`). -/
  | overridden {k t : String} {v : V} : S.isFn v = false → ¬ Omitted k → dfltKey k = some t →
      isTag "input" ns tag = true → GivenM S (caseNs ns tag) ce t all → WritesKey S ns tag ce all (k, v) []
  /-- `defaultValue` (`defaultChecked`) otherwise. -/
  | default {k t : String} {v : V} {o : Str} : S.isFn v = false → ¬ Omitted k → dfltKey k = some t →
      isTag "input" ns tag = true → ¬ GivenM S (caseNs ns tag) ce t all →
      SerializeAttribute S t v (isHtml ns && isBooleanAttr t) o → WritesKey S ns tag ce all (k, v) o
  /-- The `value` of a `textarea` or a `select`. -/
  | content {k : String} {v : V} : S.isFn v = false → ¬ Omitted k → dfltKey k = none →
      isContent ns tag (spreadName (caseNs ns tag) ce k) = true → WritesKey S ns tag ce all (k, v) []
  /-- Every other property: SerializeAttribute under its name in the output. -/
  | plain {k : String} {v : V} {o : Str} : S.isFn v = false → ¬ Omitted k → dfltKey k = none →
      isContent ns tag (spreadName (caseNs ns tag) ce k) = false →
      SerializeAttribute S (spreadName (caseNs ns tag) ce k) v (isHtml ns && isBooleanAttr (spreadName (caseNs ns tag) ce k)) o →
      WritesKey S ns tag ce all (k, v) o

theorem emitM_pieces {S : MCtx V} {ns : Ns} {tag : String} {ce : Bool} {all : List (String × V)} :
    ∀ {m : List (String × V)} {acc as : List (String × String)}, emitM S ns tag ce all m acc = .ok as →
      ∃ ps, Pairs (WritesKey S ns tag ce all) m ps ∧ txt as = txt acc ++ ps.flatten
  | [], acc, as, h => by cases E.pure_ok h; exact ⟨[], .nil, by simp⟩
  | (k, v) :: m, acc, as, h => by
    have skip : emitM S ns tag ce all m acc = .ok as → WritesKey S ns tag ce all (k, v) [] →
        ∃ ps, Pairs (WritesKey S ns tag ce all) ((k, v) :: m) ps ∧ txt as = txt acc ++ ps.flatten := by
      intro h w
      obtain ⟨ps, h1, h2⟩ := emitM_pieces h
      exact ⟨[] :: ps, .cons w h1, by simpa using h2⟩
    have write : ∀ nm acc', put S ns nm v acc = .ok acc' → emitM S ns tag ce all m acc' = .ok as →
        (∀ o, SerializeAttribute S nm v (isHtml ns && isBooleanAttr nm) o → WritesKey S ns tag ce all (k, v) o) →
        ∃ ps, Pairs (WritesKey S ns tag ce all) ((k, v) :: m) ps ∧ txt as = txt acc ++ ps.flatten := by
      intro nm acc' hp h hw
      obtain ⟨o, rfl, ho⟩ := put_ok hp
      obtain ⟨ps, h1, h2⟩ := emitM_pieces h
      refine ⟨_ :: ps, .cons (hw _ (ser_spec ho)) h1, ?_⟩
      rw [h2, txt_append]; simp
    unfold emitM at h
    split at h
    · rename_i hc
      rw [Bool.or_eq_true, badKey_iff] at hc
      exact skip h (.omitted hc)
    · rename_i hc
      rw [Bool.or_eq_true, badKey_iff, not_or, Bool.not_eq_true] at hc
      split at h
      · rename_i t ht
        split at h
        · rename_i hi
          rw [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, givenM_iff] at hi
          obtain ⟨acc', hp, h⟩ := E.bind_ok h
          exact write t acc' hp h fun o ho => .default hc.1 hc.2 ht hi.1 hi.2 ho
        · rename_i hi
          rw [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true (givenM _ _ _ _ _), givenM_iff] at hi
          cases hin : isTag "input" ns tag with
          | false => exact skip h (.dropped hc.1 hc.2 ht hin)
          | true => exact skip h (.overridden hc.1 hc.2 ht hin (Classical.not_not.mp fun e => hi ⟨hin, e⟩))
      · rename_i ht
        split at h
        · rename_i hx; exact skip h (.content hc.1 hc.2 ht hx)
        · rename_i hx
          obtain ⟨acc', hp, h⟩ := E.bind_ok h
          exact write _ acc' hp h fun o ho => .plain hc.1 hc.2 ht (by simpa using hx) ho

/-! ### The merged object -/

theorem merged_append (es : List (String × V)) (p : String × V) : merged (es ++ [p]) = setKey (merged es) p := by
  simp [merged, List.foldl_append]

/-- The keys of the merged object are in the order in which each first occurs. -/
theorem merged_keys (es : List (String × V)) (p : String × V) :
    (merged (es ++ [p])).map (·.1) =
      if p.1 ∈ (merged es).map (·.1) then (merged es).map (·.1) else (merged es).map (·.1) ++ [p.1] := by
  rw [merged_append]
  unfold setKey
  have : (merged es).any (·.1 == p.1) = true ↔ p.1 ∈ (merged es).map (·.1) := by
    rw [List.any_eq_true, List.mem_map]
    exact ⟨fun ⟨q, h1, h2⟩ => ⟨q, h1, beq_iff_eq.mp h2⟩, fun ⟨q, h1, h2⟩ => ⟨q, h1, beq_iff_eq.mpr h2⟩⟩
  by_cases h : p.1 ∈ (merged es).map (·.1)
  · rw [ite_eq_left (this.mpr h), ite_eq_left h, List.map_map]
    apply List.map_congr_left
    intro q _
    simp only [Function.comp]
    split
    · rename_i e; exact (beq_iff_eq.mp e).symm
    · rfl
  · rw [ite_eq_right (fun e => h (this.mp e)), ite_eq_right h]
    simp

theorem merged_nodup (es : List (String × V)) : ((merged es).map (·.1)).Nodup := by
  suffices ∀ es : List (String × V), ((merged es.reverse).map (·.1)).Nodup by simpa using this es.reverse
  intro es
  induction es with
  | nil => exact List.nodup_nil
  | cons p es ih =>
    rw [List.reverse_cons, merged_keys]
    split
    · exact ih
    · rename_i h
      rw [List.nodup_append]
      refine ⟨ih, by simp, ?_⟩
      intro a ha b hb e
      rw [List.mem_singleton] at hb
      exact h (hb ▸ e ▸ ha)

/-- The merged object has, for each key, the last value (sec-applyspreadattributes). -/
theorem mem_merged (k : String) (v : V) (es : List (String × V)) :
    (k, v) ∈ merged es ↔ lastValue k es = some v := by
  suffices ∀ es : List (String × V), (k, v) ∈ merged es.reverse ↔ (es.find? fun p => p.1 == k).map (·.2) = some v by
    have h := this es.reverse
    rwa [List.reverse_reverse] at h
  intro es
  induction es with
  | nil => simp [merged]
  | cons p es ih =>
    obtain ⟨k', v'⟩ := p
    rw [List.reverse_cons, merged_append, List.find?_cons]
    have hk : ((merged es.reverse).any (·.1 == k')) = true ↔ ∃ w, (k', w) ∈ merged es.reverse := by
      simp only [List.any_eq_true, beq_iff_eq]
      exact ⟨fun ⟨q, h1, h2⟩ => ⟨q.2, h2 ▸ h1⟩, fun ⟨w, h⟩ => ⟨_, h, rfl⟩⟩
    unfold setKey
    dsimp only
    by_cases h : k' = k
    · subst h
      simp only [beq_self_eq_true, Option.map_some, Option.some.injEq]
      split
      · rename_i ha
        obtain ⟨w, hw⟩ := hk.mp ha
        rw [List.mem_map]
        constructor
        · rintro ⟨q, _, hq⟩
          split at hq
          · cases hq; rfl
          · rename_i hne; rw [hq] at hne; simp at hne
        · rintro rfl; exact ⟨_, hw, by simp⟩
      · rename_i ha
        rw [List.mem_append]
        constructor
        · rintro (h | h)
          · exact absurd (hk.mpr ⟨_, h⟩) ha
          · simp at h; exact h.symm
        · rintro rfl; exact .inr (by simp)
    · have h' : (k' == k) = false := by simpa using h
      rw [h']
      dsimp only
      rw [← ih]
      split
      · rw [List.mem_map]
        constructor
        · rintro ⟨q, hq, e⟩
          split at e
          · cases e; exact absurd rfl h
          · exact e ▸ hq
        · intro hq
          refine ⟨_, hq, ?_⟩
          rw [ite_eq_right]
          simpa using fun e : k = k' => h e.symm
      · rw [List.mem_append]
        simp [Ne.symm h]

theorem tagAttrs_spread {S : MCtx V} {ns : Ns} {tag : String} {items : List It} {sc : Scope V}
    {as : List (String × String)} (hs : items.any It.isSpread = true) (h : tagAttrs S ns tag items sc = .ok as) :
    ∃ es, mapR (entries S (caseNs ns tag) sc) items = .ok es ∧
      emitM S ns tag (custom ns tag items) (merged es.flatten) (merged es.flatten) [] = .ok as := by
  unfold tagAttrs at h
  split at h
  · cases h
  · obtain ⟨es, he, h⟩ := E.bind_ok h
    dsimp only at h
    split at h
    · cases h
    · exact ⟨es, he, h⟩

/-- **A start tag with a spread attribute** (attr.server.spread, attr.server.serialize): with the entries `es` of the
    attributes and spread objects in source order, the text of the attributes is one piece for each property of the
    merged object, in its order (`merged_keys`), and this object has each key once with its last value
    (`mem_merged`). `WritesKey` says which pieces are empty: exactly those of functions and omitted names, the defaults
    of `default_value_spread`, and values that SerializeAttribute omits. -/
theorem spread_text {S : MCtx V} {ns : Ns} {tag : String} {items : List It} {sc : Scope V}
    {as : List (String × String)} (hs : items.any It.isSpread = true) (h : tagAttrs S ns tag items sc = .ok as) :
    ∃ es ps, mapR (entries S (caseNs ns tag) sc) items = .ok es ∧
      Pairs (WritesKey S ns tag (custom ns tag items) (merged es.flatten)) (merged es.flatten) ps ∧
      txt as = ps.flatten ∧ ((merged es.flatten).map (·.1)).Nodup ∧
      ∀ k v, (k, v) ∈ merged es.flatten ↔ lastValue k es.flatten = some v := by
  obtain ⟨es, he, h⟩ := tagAttrs_spread hs h
  obtain ⟨ps, h1, h2⟩ := emitM_pieces h
  exact ⟨es, ps, he, h1, by simpa [txt, toD] using h2, merged_nodup _, fun k v => mem_merged k v _⟩

theorem put_mem {S : MCtx V} {ns : Ns} {nm : String} {w : V} {acc as : List (String × String)}
    (h : put S ns nm w acc = .ok as) {x : String × String} (hx : x ∈ as) : x ∈ acc ∨ x.1 = nm := by
  obtain ⟨o, rfl, _⟩ := put_ok h
  rcases List.mem_append.mp hx with hx | hx
  · exact .inl hx
  · obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx; exact .inr rfl

theorem emitM_names {S : MCtx V} {ns : Ns} {tag : String} {ce : Bool} {all : List (String × V)} :
    ∀ {m : List (String × V)} {acc as : List (String × String)}, emitM S ns tag ce all m acc = .ok as →
      ∀ x ∈ as, x ∈ acc ∨ ∃ k v, (k, v) ∈ m ∧ S.isFn v = false ∧ ¬ Omitted k ∧
        (x.1 = spreadName (caseNs ns tag) ce k ∨ (isTag "input" ns tag = true ∧ dfltKey k = some x.1))
  | [], acc, as, h, x, hx => by cases E.pure_ok h; exact .inl hx
  | (k, v) :: m, acc, as, h, x, hx => by
    have lift : (x ∈ acc ∨ ∃ k v, (k, v) ∈ m ∧ S.isFn v = false ∧ ¬ Omitted k ∧
        (x.1 = spreadName (caseNs ns tag) ce k ∨ (isTag "input" ns tag = true ∧ dfltKey k = some x.1))) →
        x ∈ acc ∨ ∃ k' v', (k', v') ∈ (k, v) :: m ∧ S.isFn v' = false ∧ ¬ Omitted k' ∧
        (x.1 = spreadName (caseNs ns tag) ce k' ∨ (isTag "input" ns tag = true ∧ dfltKey k' = some x.1)) := by
      rintro (h | ⟨k', v', h, r⟩)
      · exact .inl h
      · exact .inr ⟨k', v', List.mem_cons_of_mem _ h, r⟩
    unfold emitM at h
    split at h
    · exact lift (emitM_names h x hx)
    · rename_i hc
      rw [Bool.or_eq_true, badKey_iff, not_or, Bool.not_eq_true] at hc
      split at h
      · rename_i t ht
        split at h
        · rename_i hi
          rw [Bool.and_eq_true] at hi
          obtain ⟨acc', hp, h⟩ := E.bind_ok h
          rcases emitM_names h x hx with hx | ⟨k', v', h', r⟩
          · rcases put_mem hp hx with hx | hx
            · exact .inl hx
            · exact .inr ⟨k, v, List.mem_cons_self, hc.1, hc.2, .inr ⟨hi.1, hx ▸ ht⟩⟩
          · exact .inr ⟨k', v', List.mem_cons_of_mem _ h', r⟩
        · exact lift (emitM_names h x hx)
      · split at h
        · exact lift (emitM_names h x hx)
        · obtain ⟨acc', hp, h⟩ := E.bind_ok h
          rcases emitM_names h x hx with hx | ⟨k', v', h', r⟩
          · rcases put_mem hp hx with hx | hx
            · exact .inl hx
            · exact .inr ⟨k, v, List.mem_cons_self, hc.1, hc.2, .inl hx⟩
          · exact .inr ⟨k', v', List.mem_cons_of_mem _ h', r⟩

/-- **The names after a spread attribute** (attr.server.spread): every attribute of the output comes from a property of
    the merged object whose value is no function and whose key is not omitted. -/
theorem spread_keys {S : MCtx V} {ns : Ns} {tag : String} {items : List It} {sc : Scope V}
    {as : List (String × String)} (hs : items.any It.isSpread = true) (h : tagAttrs S ns tag items sc = .ok as) :
    ∃ es, mapR (entries S (caseNs ns tag) sc) items = .ok es ∧ ∀ x ∈ as, ∃ k v, lastValue k es.flatten = some v ∧
      S.isFn v = false ∧ ¬ Omitted k ∧
      (x.1 = spreadName (caseNs ns tag) (custom ns tag items) k ∨ (isTag "input" ns tag = true ∧ dfltKey k = some x.1)) := by
  obtain ⟨es, he, h⟩ := tagAttrs_spread hs h
  refine ⟨es, he, fun x hx => ?_⟩
  rcases emitM_names h x hx with hx | ⟨k, v, h1, r⟩
  · cases hx
  · exact ⟨k, v, (mem_merged k v _).mp h1, r⟩

/-- Every property of the merged object has its piece. -/
theorem spread_piece {S : MCtx V} {ns : Ns} {tag : String} {items : List It} {sc : Scope V}
    {as : List (String × String)} (hs : items.any It.isSpread = true) (h : tagAttrs S ns tag items sc = .ok as)
    {es : List (List (String × V))} (he : mapR (entries S (caseNs ns tag) sc) items = .ok es) {k : String} {v : V}
    (hk : lastValue k es.flatten = some v) :
    ∃ a o b : Str, txt as = a ++ o ++ b ∧ WritesKey S ns tag (custom ns tag items) (merged es.flatten) (k, v) o := by
  obtain ⟨es', ps, he', h1, h2, _, h3⟩ := spread_text hs h
  rw [he] at he'; cases he'
  obtain ⟨a, b, e⟩ := List.append_of_mem ((h3 k v).mpr hk)
  generalize hm : merged es.flatten = m at *
  have h1' : Pairs (WritesKey S ns tag (custom ns tag items) m) (a ++ (k, v) :: b) ps := e ▸ h1
  obtain ⟨pa, pb, rfl, _, h4⟩ := h1'.split
  cases h4 with
  | @cons _ o _ pb hw _ => exact ⟨pa.flatten, o, pb.flatten, by rw [h2]; simp, hw⟩

/-- **A boolean attribute after a spread attribute** (attr.server.boolean, attr.spread.boolean-string): `name=""` if the
    value is truthy or the empty String, and omitted otherwise. -/
theorem boolean_spread {S : MCtx V} (L : Laws S) {ns : Ns} {tag : String} {items : List It} {sc : Scope V}
    {as : List (String × String)} (hs : items.any It.isSpread = true) (h : tagAttrs S ns tag items sc = .ok as)
    (hns : isHtml ns = true) {es : List (List (String × V))} (he : mapR (entries S (caseNs ns tag) sc) items = .ok es) {k : String}
    {v : V} (hk : lastValue k es.flatten = some v) (hf : S.isFn v = false) (ho : ¬ Omitted k)
    (hb : isBooleanAttr (spreadName (caseNs ns tag) (custom ns tag items) k) = true) (hd : dfltKey k = none) :
    ∃ a o b : Str, txt as = a ++ o ++ b ∧
      (((S.truthy v = true ∨ S.string? v = some "") ∧
          o = ' ' :: (spreadName (caseNs ns tag) (custom ns tag items) k).toList ++ ['=', '"', '"']) ∨
        (¬ (S.truthy v = true ∨ S.string? v = some "") ∧ o = [])) := by
  obtain ⟨a, o, b, h1, hw⟩ := spread_piece hs h he hk
  refine ⟨a, o, b, h1, ?_⟩
  cases hw with
  | omitted e => exact absurd e (by simp [hf, ho])
  | dropped _ _ e _ => rw [hd] at e; cases e
  | overridden _ _ e _ _ => rw [hd] at e; cases e
  | default _ _ e _ _ _ => rw [hd] at e; cases e
  | content _ _ _ e =>
    have := (boolName_facts _ (List.contains_iff_mem.mp hb)).1
    simp [isContent, this] at e
  | plain _ _ _ _ e => exact ser_boolean L (.inl (by simp [hns, hb])) e

/-! ## Defaults -/

theorem event_not {n : String} (h : ¬ "on".toList <+: n.toList) (v : AVal) : isEvent n v = false := by
  have h' : n.startsWith "on" = false := by
    rw [← Bool.not_eq_true, Pkg02Markup09.starts_iff]; exact h
  cases v <;> simp [isEvent, h']

/-- **`defaultValue` and `defaultChecked` of an input** (attr.server.default-value), without a spread attribute: the
    attribute gives nothing if the start tag also has the attribute `t` (`value`, `checked`) with a value that is neither
    undefined nor null; otherwise its value is serialized under the name `t`, at its place. -/
theorem default_value {S : MCtx V} {ns : Ns} {tag : String} {pre post : List It} {n t : String} {v : AVal}
    {sc : Scope V} {as : List (String × String)} (hs : (pre ++ .attr n v :: post).any It.isSpread = false)
    (h : tagAttrs S ns tag (pre ++ .attr n v :: post) sc = .ok as) (hd : dflt n = some t)
    (hi : isTag "input" ns tag = true) :
    ∃ pa o pb, txt as = pa.flatten ++ o ++ pb.flatten ∧
      Pairs (Writes S ns tag (custom ns tag (pre ++ .attr n v :: post)) sc (pre ++ .attr n v :: post)) pre pa ∧
      Pairs (Writes S ns tag (custom ns tag (pre ++ .attr n v :: post)) sc (pre ++ .attr n v :: post)) post pb ∧
      (Given S (caseNs ns tag) sc t (pre ++ .attr n v :: post) → o = []) ∧
      (¬ Given S (caseNs ns tag) sc t (pre ++ .attr n v :: post) →
        ∃ w, value S ns (custom ns tag (pre ++ .attr n v :: post)) true sc t v = .ok w ∧
          SerializeAttribute S t w (isHtml ns && isBooleanAttr t) o) := by
  have he : isEvent n v = false := by
    unfold dflt at hd
    split at hd
    · rename_i e; rw [beq_iff_eq] at e; subst e; exact event_not (by decide) v
    · split at hd
      · rename_i e; rw [beq_iff_eq] at e; subst e; exact event_not (by decide) v
      · cases hd
  obtain ⟨pa, o, pb, h2, hw, h3, h4⟩ := piece hs h
  refine ⟨pa, o, pb, h2, h3, h4, ?_⟩
  cases hw with
  | event e => rw [he] at e; cases e
  | dropped _ _ e => rw [hi] at e; cases e
  | overridden _ e _ g => rw [hd] at e; cases e; exact ⟨fun _ => rfl, fun g' => absurd g g'⟩
  | default _ e _ g h5 h6 => rw [hd] at e; cases e; exact ⟨fun g' => absurd g' g, fun _ => ⟨_, h5, h6⟩⟩
  | content _ e _ => rw [hd] at e; cases e
  | static _ e _ _ => rw [hd] at e; cases e
  | plain _ e _ _ _ _ => rw [hd] at e; cases e

/-- **`defaultValue` and `defaultChecked` on other elements** (attr.server.default-value), `select` and `textarea`
    included: they give no attribute. -/
theorem default_other {S : MCtx V} {ns : Ns} {tag : String} {pre post : List It} {n t : String} {v : AVal}
    {sc : Scope V} {as : List (String × String)} (hs : (pre ++ .attr n v :: post).any It.isSpread = false)
    (h : tagAttrs S ns tag (pre ++ .attr n v :: post) sc = .ok as) (hd : dflt n = some t)
    (hi : isTag "input" ns tag = false) :
    ∃ pa pb, txt as = pa.flatten ++ pb.flatten ∧
      Pairs (Writes S ns tag (custom ns tag (pre ++ .attr n v :: post)) sc (pre ++ .attr n v :: post)) pre pa ∧
      Pairs (Writes S ns tag (custom ns tag (pre ++ .attr n v :: post)) sc (pre ++ .attr n v :: post)) post pb := by
  obtain ⟨pa, o, pb, h2, hw, h3, h4⟩ := piece hs h
  have : o = [] := by
    cases hw with
    | event _ => rfl
    | dropped _ _ _ => rfl
    | overridden _ _ e _ => rfl
    | default _ _ e _ _ _ => rw [hi] at e; cases e
    | content _ _ _ => rfl
    | static _ e _ _ => rw [hd] at e; cases e
    | plain _ e _ _ _ _ => rw [hd] at e; cases e
  subst this
  exact ⟨pa, pb, by rw [h2]; simp, h3, h4⟩

/-- **Defaults in a merged object** (attr.server.default-value with a spread attribute). -/
theorem default_value_spread {S : MCtx V} {ns : Ns} {tag : String} {items : List It} {sc : Scope V}
    {as : List (String × String)} (hs : items.any It.isSpread = true) (h : tagAttrs S ns tag items sc = .ok as)
    {es : List (List (String × V))} (he : mapR (entries S (caseNs ns tag) sc) items = .ok es) {k t : String} {v : V}
    (hk : lastValue k es.flatten = some v) (hf : S.isFn v = false) (ho : ¬ Omitted k) (hd : dfltKey k = some t) :
    ∃ a o b : Str, txt as = a ++ o ++ b ∧ (isTag "input" ns tag = false → o = []) ∧
      (isTag "input" ns tag = true →
        (GivenM S (caseNs ns tag) (custom ns tag items) t (merged es.flatten) → o = []) ∧
        (¬ GivenM S (caseNs ns tag) (custom ns tag items) t (merged es.flatten) →
          SerializeAttribute S t v (isHtml ns && isBooleanAttr t) o)) := by
  obtain ⟨a, o, b, h1, hw⟩ := spread_piece hs h he hk
  refine ⟨a, o, b, h1, ?_⟩
  cases hw with
  | omitted e => exact absurd e (by simp [hf, ho])
  | dropped _ _ _ e => exact ⟨fun _ => rfl, fun e' => (by rw [e] at e'; cases e')⟩
  | overridden _ _ e hi g => rw [hd] at e; cases e; exact ⟨fun _ => rfl, fun _ => ⟨fun _ => rfl, fun g' => absurd g g'⟩⟩
  | default _ _ e hi g h5 =>
    rw [hd] at e; cases e
    exact ⟨fun e' => (by rw [hi] at e'; cases e'), fun _ => ⟨fun g' => absurd g' g, fun _ => h5⟩⟩
  | content _ _ e _ => rw [hd] at e; cases e
  | plain _ _ e _ _ => rw [hd] at e; cases e

end SvelteSSR.Pkg02Markup15
