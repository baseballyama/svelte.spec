/-
  Annex D.7 (SvelteSSR), work package 02-markup-11: the `class` and `style` attributes of a regular element in the
  server output (sec-class-attribute, sec-style-attribute, sec-serializeattribute), for the start tags of
  `SvelteRender/Pkg02Markup11.lean`.

  The compiler writes a value whose expressions it knows into the output (`folded`), and the others are computed by
  the server runtime. `serverTag` is the text of the start tag with the two attributes. The theorems read it with
  the HTML tokenizer of `Parse.lean`, and compare it with the element that the client creates.
-/
import SvelteSSR.RoundTrip
import SvelteRender.Pkg02Markup11Reqs

namespace SvelteSSR.Pkg02Markup11

open SvelteCore SvelteRender SvelteRender.Pkg02Markup11
open SvelteRender.Lower (avalOf)
open SvelteRender.BindEventsExt.Markup (lastOf)
open SvelteRender.Pkg14ElementDirectives04 (Css)

variable {V : Type}

/-- What an implementation chooses: the expressions whose value its compiler knows, with the value; and whether it
    writes `style=""` where that is implementation-defined (attr.style.server, Annex E). -/
structure Compiler (V : Type) where
  known : Js → Option V
  keep : Bool

/-- What the compiler knows is right: the expression has this value in every scope. -/
def Compiler.Sound (K : Compiler V) (C : Vals V) : Prop :=
  ∀ e v, K.known e = some v → ∀ sc, C.eval sc e = .ok v

/-- The String of several chunks whose expressions are all known. -/
def foldParts (C : Vals V) (K : Compiler V) : List TPart → Option String
  | [] => some ""
  | .text s :: ps => (foldParts C K ps).map (s ++ ·)
  | .expr e :: ps => match K.known e with
    | some v => match C.text v with
      | .ok s => (foldParts C K ps).map (s ++ ·)
      | .error _ => none
    | none => none

/-- The String that the compiler writes into the output for a value: a static text, an expression that is known to
    be a String, or several chunks whose expressions are all known. -/
def folded (C : Vals V) (K : Compiler V) : AVal → Option String
  | .bool => none
  | .text s => some s
  | .expr e => (K.known e).bind C.string?
  | .concat ps => foldParts C K ps

/-- The `class` attribute of the output, none when it is omitted (attr.class.server). -/
def serverClass (C : Vals V) (K : Compiler V) (sc : Scope V) (items : List AttrItem) : R V (Option String) :=
  if items.any isSpread then do
    let ps ← merged C sc items
    mergedClass C (lastOf ps "class")
  else match attrNamed "class" items with
    | none => pure none
    | some a => match folded C K (avalOf a) with
      | some s => pure (attrOf s)
      | none => classAttr C sc a

/-- The style String on the server, before the empty String is omitted. -/
def serverStyleString (C : Vals V) (K : Compiler V) (sc : Scope V) (items : List AttrItem) : R V (Option String) :=
  if items.any isSpread then do
    let ps ← merged C sc items
    mergedStyle C (lastOf ps "style")
  else match attrNamed "style" items with
    | none => pure none
    | some a => match folded C K (avalOf a) with
      | some s => pure (some s)
      | none => styleAttr C sc a

/-- Whether it is implementation-defined that an empty `style` is omitted (attr.style.server): there is a spread
    attribute, or the value is known at compile time. -/
def emptyStyleFree (C : Vals V) (K : Compiler V) (items : List AttrItem) : Bool :=
  items.any isSpread || (match attrNamed "style" items with
    | some a => (folded C K (avalOf a)).isSome
    | none => false)

/-- The `style` attribute of the output, none when it is omitted (attr.style.server). An attribute of the template
    (text-only or without a value) is written as it is. -/
def serverStyle (C : Vals V) (K : Compiler V) (sc : Scope V) (items : List AttrItem) : R V (Option String) := do
  let s ← serverStyleString C K sc items
  pure (if s = some "" ∧ inTemplate "style" items = false ∧ (emptyStyleFree C K items && K.keep) = false then none
    else s)

/-- The attributes of the start tag. -/
def attrsOut (c s : Option String) : List (Str × Str) :=
  c.toList.map (fun t => ("class".toList, t.toList)) ++ s.toList.map (fun t => ("style".toList, t.toList))

/-- **The text of the start tag of an element with its `class` and `style` attributes** (sec-attribute-runtime-server);
    the values are escaped by `serAttrs` (sec-serializeattribute). -/
def serverTag (C : Vals V) (K : Compiler V) (sc : Scope V) (name : String) (items : List AttrItem) : R V Str := do
  let c ← serverClass C K sc items
  let s ← serverStyle C K sc items
  pure ('<' :: name.toList ++ serAttrs (attrsOut c s) ++ ['>'])

/-! ## The values of the server are those of the client -/

variable {C : Vals V} {K : Compiler V} {sc : Scope V} {items : List AttrItem}

theorem foldParts_run (HK : K.Sound C) (sc : Scope V) : ∀ {ps : List TPart} {s : String},
    foldParts C K ps = some s → textRun C.toRCtx sc ps = .ok s
  | [], s, h => by cases h; rfl
  | .text t :: ps, s, h => by
    unfold foldParts at h
    obtain ⟨u, h1, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [textRun, foldParts_run HK sc h1]; rfl
  | .expr e :: ps, s, h => by
    unfold foldParts at h
    split at h
    · rename_i v hv
      split at h
      · rename_i t ht
        obtain ⟨u, h1, rfl⟩ := Option.map_eq_some_iff.mp h
        rw [textRun, HK e v hv sc]
        show (C.text v >>= _) = _
        rw [ht, foldParts_run HK sc h1]; rfl
      · cases h
    · cases h

/-- What the compiler writes for a value is what the runtime would compute, for a class value and for a style value. -/
theorem folded_run (HL : Laws C) (HK : K.Sound C) (sc : Scope V) {a : AttrValue} {s : String}
    (h : folded C K (avalOf a) = some s) :
    classAttr C sc a = .ok (attrOf s) ∧ styleAttr C sc a = .ok (some s) := by
  unfold classAttr styleAttr
  cases ha : avalOf a with
  | bool => rw [ha] at h; cases h
  | text t => rw [ha] at h; cases h; exact ⟨rfl, rfl⟩
  | expr e =>
    rw [ha] at h
    obtain ⟨v, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    have hs := HL.shape_string v s h2
    have he := HK e v h1 sc
    constructor
    · show (C.eval sc e >>= _) = _
      rw [he]
      show (classString C _ v >>= _) = _
      unfold classString
      rw [hs]
      show (C.str v >>= _) = _
      rw [HL.str_string v s h2]; rfl
    · show (C.eval sc e >>= _) = _
      rw [he]
      have hn : C.nullish v = false := by
        cases hn : C.nullish v with
        | false => rfl
        | true => cases (HL.nullish_shape v _ hs).mp hn
      show styleBaseV C.toRCtx v = _
      unfold styleBaseV
      rw [hn, HL.text_string v s h2]; rfl
  | concat ps =>
    rw [ha] at h
    have hr := foldParts_run HK sc (ps := ps) (s := s) h
    constructor
    · show ((textRun C.toRCtx sc ps >>= _) >>= _) = _
      rw [hr]
      show (classString C _ (C.ofString s) >>= _) = _
      rw [classString_text HL]; rfl
    · show (textRun C.toRCtx sc ps >>= _) = _
      rw [hr]; rfl

/-- **The class String of the server is that of the client**, in every form of the value (attr.class.server). -/
theorem serverClass_eq (HL : Laws C) (HK : K.Sound C) (sc : Scope V) (items : List AttrItem) :
    serverClass C K sc items = classOf C sc items := by
  unfold serverClass classOf
  split
  · rfl
  · cases attrNamed "class" items with
    | none => rfl
    | some a =>
      dsimp only
      split
      · rename_i s h; exact (folded_run HL HK sc h).1.symm
      · rfl

theorem serverStyleString_eq (HL : Laws C) (HK : K.Sound C) (sc : Scope V) (items : List AttrItem) :
    serverStyleString C K sc items = styleOf C sc items := by
  unfold serverStyleString styleOf
  split
  · rfl
  · cases attrNamed "style" items with
    | none => rfl
    | some a =>
      dsimp only
      split
      · rename_i s h; exact (folded_run HL HK sc h).2.symm
      · rfl

/-- **The server HTML has the attributes of the template that the client expects**: the hypotheses of `Reach.hydrate`
    hold for the attributes of the server output. -/
theorem server_hydrates (HL : Laws C) (HK : K.Sound C) {a b : Option String}
    (ha : serverClass C K sc items = .ok a) (hb : serverStyle C K sc items = .ok b) :
    classOf C sc items = .ok a ∧ (inTemplate "style" items = true → styleOf C sc items = .ok b) := by
  refine ⟨by rw [← serverClass_eq HL HK]; exact ha, fun ht => ?_⟩
  obtain ⟨s, h1, h2⟩ := bind_ok hb
  rw [← serverStyleString_eq HL HK, h1]
  rw [ht] at h2
  cases h2; simp

/-! ## The start tag -/

/-- The values have no U+0000, which the HTML parser does not keep in an attribute value. -/
def NoNul (C : Vals V) (K : Compiler V) (sc : Scope V) (items : List AttrItem) : Prop :=
  ∀ t, serverClass C K sc items = .ok (some t) ∨ serverStyle C K sc items = .ok (some t) → noNul t.toList = true

/-- The tokenizer reads one start tag token with exactly the two attributes. -/
theorem server_tokens {name : String} {out : Str} (h : serverTag C K sc name items = .ok out)
    (hn : nameOKU name.toList = true) (h0 : NoNul C K sc items) :
    ∃ c s st attrs, serverClass C K sc items = .ok c ∧ serverStyle C K sc items = .ok s ∧
      steps .data out = (st, [.startTag (lowerS name.toList) attrs false]) ∧
      attrs.lookup "class".toList = c.map String.toList ∧ attrs.lookup "style".toList = s.map String.toList := by
  obtain ⟨c, h1, h⟩ := bind_ok h
  obtain ⟨s, h2, h⟩ := bind_ok h
  cases h
  have hc : ∀ t ∈ c, noNul t.toList = true := fun t ht => h0 t (.inl (by rw [h1, Option.mem_def.mp ht]))
  have hs : ∀ t ∈ s, noNul t.toList = true := fun t ht => h0 t (.inr (by rw [h2, Option.mem_def.mp ht]))
  refine ⟨c, s, _, attrsOut c s, h1, h2, steps_startTag _ _ hn ?_, ?_, ?_⟩
  · unfold attrsOK attrsOut
    cases c with
    | none => cases s with
      | none => rfl
      | some b =>
        simp only [Option.toList_none, Option.toList_some, List.map_nil, List.map_cons, List.nil_append,
          List.all_cons, List.all_nil, hs b rfl]
        decide
    | some a => cases s with
      | none =>
        simp only [Option.toList_none, Option.toList_some, List.map_nil, List.map_cons, List.append_nil,
          List.all_cons, List.all_nil, hc a rfl]
        decide
      | some b =>
        simp only [Option.toList_some, List.map_cons, List.map_nil, List.singleton_append, List.all_cons,
          List.all_nil, hc a rfl, hs b rfl]
        decide
  · cases c <;> cases s <;> rfl
  · cases c <;> cases s <;> rfl

/-- **attr.class.server**: the class attribute that the HTML tokenizer reads from the server output is the class
    String that the client gives the element in the same scope, whatever characters it has and whatever the form of
    the value is; when that is null, there is no class attribute. -/
theorem server_class (HL : Laws C) (HK : K.Sound C) {name : String} {out : Str}
    (h : serverTag C K sc name items = .ok out) (hn : nameOKU name.toList = true) (h0 : NoNul C K sc items) :
    ∃ st attrs, steps .data out = (st, [.startTag (lowerS name.toList) attrs false]) ∧
      ∀ (css : Css) (ns : Ns) (el : El), Reach C css ns items sc el →
        attrs.lookup "class".toList = el.cls.attr.map String.toList := by
  obtain ⟨c, s, st, attrs, h1, -, h3, h4, -⟩ := server_tokens h hn h0
  refine ⟨st, attrs, h3, fun css ns el hr => ?_⟩
  obtain ⟨c', h5, h6, -⟩ := (reach_now hr).cls
  rw [serverClass_eq HL HK, h5] at h1; cases h1
  rw [h4, h6]

/-- **attr.class.server, the empty class in each form**: a known String literal that is empty, chunks that are known
    and give the empty String, an expression whose class String is empty (or null), and a `class` of a spread attribute
    with an empty class String give no class attribute, not even an empty one. -/
theorem server_class_empty (HL : Laws C) (HK : K.Sound C) {name : String} {out : Str}
    (h : serverTag C K sc name items = .ok out) (hn : nameOKU name.toList = true) (h0 : NoNul C K sc items)
    (he : (items.any isSpread = false ∧ ∃ a, attrNamed "class" items = some a ∧
        (folded C K (avalOf a) = some "" ∨ ∃ e w, avalOf a = .expr e ∧ C.eval sc e = .ok w ∧
          classString C (converts C a) w = .ok "")) ∨
      (items.any isSpread = true ∧ ∃ ps, merged C sc items = .ok ps ∧
        (lastOf ps "class" = none ∨ ∃ w, lastOf ps "class" = some w ∧ classString C true w = .ok ""))) :
    ∃ st attrs, steps .data out = (st, [.startTag (lowerS name.toList) attrs false]) ∧
      attrs.lookup "class".toList = none := by
  obtain ⟨c, s, st, attrs, h1, -, h3, h4, -⟩ := server_tokens h hn h0
  refine ⟨st, attrs, h3, ?_⟩
  suffices hc : c = none by rw [h4, hc]; rfl
  rw [serverClass_eq HL HK] at h1
  unfold classOf at h1
  rcases he with ⟨hs, a, ha, hf | ⟨e, w, hv, hw, hx⟩⟩ | ⟨hs, ps, hp, hl | ⟨w, hl, hx⟩⟩
  · rw [hs, ha] at h1
    have h1 : classAttr C sc a = .ok c := h1
    rw [(folded_run HL HK sc hf).1] at h1; cases h1; rfl
  · rw [hs, ha] at h1
    have h1 : classAttr C sc a = .ok c := h1
    unfold classAttr at h1
    rw [hv] at h1
    obtain ⟨w', h5, h1⟩ := bind_ok h1
    rw [show attrValue C.toRCtx sc (.expr e) = .ok w from hw] at h5; cases h5
    rw [hx] at h1; cases h1; rfl
  · rw [hs, hp] at h1
    have h1 : mergedClass C (lastOf ps "class") = .ok c := h1
    rw [hl] at h1; cases h1; rfl
  · rw [hs, hp] at h1
    have h1 : mergedClass C (lastOf ps "class") = .ok c := h1
    rw [hl] at h1
    have h1 : (classString C true w >>= fun s => pure (attrOf s)) = .ok c := h1
    rw [hx] at h1; cases h1; rfl

/-- **attr.class.static-empty, on the server**: `class=""` gives no class attribute, and `class` without a value an
    empty one, or the class `true` when it is the last `class` next to a spread attribute (`merged_bare`). -/
theorem server_static_empty (HL : Laws C) (HK : K.Sound C) {name : String} {out : Str}
    (h : serverTag C K sc name items = .ok out) (hn : nameOKU name.toList = true) (h0 : NoNul C K sc items) :
    ∃ st attrs, steps .data out = (st, [.startTag (lowerS name.toList) attrs false]) ∧
      (items.any isSpread = false → ∀ a, attrNamed "class" items = some a →
        (avalOf a = .text "" → attrs.lookup "class".toList = none) ∧
        (avalOf a = .bool → attrs.lookup "class".toList = some [])) ∧
      (items.any isSpread = true → ∀ ps, merged C sc items = .ok ps →
        (lastOf ps "class" = some (C.ofString "") → attrs.lookup "class".toList = none) ∧
        (lastOf ps "class" = some C.true_ → attrs.lookup "class".toList = some "true".toList)) := by
  obtain ⟨c, s, st, attrs, h1, h2, h3, h4, -⟩ := server_tokens h hn h0
  refine ⟨st, attrs, h3, ?_⟩
  rw [serverClass_eq HL HK] at h1
  have key : ∀ (css : Css), ∃ el, Reach C css .html items sc el ∧ el.cls.attr = c := by
    intro css
    rw [← serverClass_eq HL HK] at h1
    obtain ⟨h5, h6⟩ := server_hydrates HL HK h1 h2
    have hx : ∃ el, hydrate C css .html sc items c s = .ok el := by
      unfold hydrate
      rw [h5]
      obtain ⟨t, h7, -⟩ := bind_ok h2
      rw [serverStyleString_eq HL HK] at h7
      rw [h7]
      exact ⟨_, rfl⟩
    obtain ⟨el, hx⟩ := hx
    have hr : Reach C css .html items sc el := .hydrate (fun _ => h5) h6 hx
    obtain ⟨c', h8, h9, -⟩ := (reach_now hr).cls
    rw [h5] at h8; cases h8
    exact ⟨el, hr, h9⟩
  obtain ⟨el, hr, hc⟩ := key ⟨fun _ => [], fun _ => false, fun _ _ => false⟩
  obtain ⟨k1, k2⟩ := class_static_empty HL hr
  rw [hc] at k1 k2
  rw [h4]
  refine ⟨fun hs a ha => ⟨fun hv => ?_, fun hv => ?_⟩, fun hs ps hp => ⟨fun hv => ?_, fun hv => ?_⟩⟩
  · rw [(k1 hs a ha).1 hv]; rfl
  · rw [(k1 hs a ha).2 hv]; rfl
  · rw [(k2 hs ps hp).1 hv]; rfl
  · rw [(k2 hs ps hp).2 hv]; rfl

/-- **attr.style.server**: the `style` attribute that the HTML tokenizer reads from the server output for a dynamic
    value `w` is the String of `w`, whatever characters it has. It is omitted for undefined and null, and for the
    empty String unless there is a spread attribute or the value is known at compile time (`emptyStyleFree`), where
    the output is implementation-defined: `style=""` or nothing, by `K.keep`. -/
theorem server_style (HL : Laws C) (HK : K.Sound C) {name : String} {out : Str}
    (h : serverTag C K sc name items = .ok out) (hn : nameOKU name.toList = true) (h0 : NoNul C K sc items)
    (hd : inTemplate "style" items = false) {w : V} (hv : HasValue C sc items "style" w) :
    ∃ st attrs, steps .data out = (st, [.startTag (lowerS name.toList) attrs false]) ∧
      (C.nullish w = true → attrs.lookup "style".toList = none) ∧
      (C.nullish w = false → ∃ s, C.text w = .ok s ∧
        (s ≠ "" → attrs.lookup "style".toList = some s.toList) ∧
        (s = "" → emptyStyleFree C K items = false → attrs.lookup "style".toList = none) ∧
        (s = "" → emptyStyleFree C K items = true →
          attrs.lookup "style".toList = if K.keep then some [] else none)) := by
  obtain ⟨c, s, st, attrs, -, h2, h3, -, h5⟩ := server_tokens h hn h0
  refine ⟨st, attrs, h3, ?_⟩
  obtain ⟨t, h6, h7⟩ := bind_ok h2
  rw [serverStyleString_eq HL HK] at h6
  have ht : styleBaseV C.toRCtx w = .ok t := by rw [← styleOf_value HL hv]; exact h6
  cases h7
  rw [h5]
  unfold styleBaseV at ht
  constructor
  · intro hw; rw [hw] at ht; cases ht; simp
  · intro hw
    rw [hw] at ht
    obtain ⟨u, h8, ht⟩ := bind_ok ht
    cases ht
    refine ⟨u, h8, fun hu => by simp [hu], fun hu hf => by simp [hu, hf, hd], fun hu hf => ?_⟩
    subst hu
    cases hk : K.keep <;> simp [hf, hd]

/-! ## The text of the output, for every value -/

/-- The text of an attribute with a String value, and nothing for none. -/
def attrText (n : String) : Option String → Str
  | none => []
  | some s => ' ' :: n.toList ++ '=' :: '"' :: escAttr s.toList ++ ['"']

/-- **attr.class.server and attr.style.server, as text**: for every value, also one with U+0000, the output has the
    class String of the client, escaped as an attribute value, or no `class` at all when the client has none; and the
    String of a dynamic `style` value, escaped, or no `style`. -/
theorem server_text (HL : Laws C) (HK : K.Sound C) {name : String} {out : Str}
    (h : serverTag C K sc name items = .ok out) :
    ∃ s, serverStyle C K sc items = .ok s ∧
      (∀ (css : Css) (ns : Ns) (el : El), Reach C css ns items sc el →
        out = '<' :: name.toList ++ attrText "class" el.cls.attr ++ attrText "style" s ++ ['>']) ∧
      ∀ w, inTemplate "style" items = false → HasValue C sc items "style" w →
        (C.nullish w = true → s = none) ∧
        (C.nullish w = false → ∃ t, C.text w = .ok t ∧ (t ≠ "" → s = some t) ∧
          (t = "" → emptyStyleFree C K items = false → s = none) ∧ (t = "" → s = none ∨ s = some "")) := by
  obtain ⟨c, h1, h⟩ := bind_ok h
  obtain ⟨s, h2, h⟩ := bind_ok h
  cases h
  refine ⟨s, h2, fun css ns el hr => ?_, fun w hd hv => ?_⟩
  · obtain ⟨c', h5, h6, -⟩ := (reach_now hr).cls
    rw [serverClass_eq HL HK, h5] at h1; cases h1
    rw [h6]
    cases c <;> cases s <;> simp [attrsOut, serAttrs, serAttr, attrText]
  · obtain ⟨t, h6, h7⟩ := bind_ok h2
    rw [serverStyleString_eq HL HK, styleOf_value HL hv] at h6
    cases h7
    unfold styleBaseV at h6
    constructor
    · intro hw; rw [hw] at h6; cases h6; simp
    · intro hw
      rw [hw] at h6
      obtain ⟨u, h8, h6⟩ := bind_ok h6
      cases h6
      refine ⟨u, h8, fun hu => by simp [hu], fun hu hf => by simp [hu, hf, hd], fun hu => ?_⟩
      subst hu
      split
      · exact .inl rfl
      · exact .inr rfl

end SvelteSSR.Pkg02Markup11
