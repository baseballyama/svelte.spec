/-
  Annex D.7 (SvelteSSR): server rendering and hydration of all attributes
  (sec-annex-d-ssr-full-attrs).

  `ssr_render` and `ssr_hydrate` (`SvelteSSR/Theorems.lean`) hold for admissible fragments
  (`tadmList`), whose attributes the server writes exactly as the client sets them. This file
  drops that hypothesis. For any fragment, with boolean attributes, `hidden`, `translate`,
  attributes without a value, names with uppercase letters and two-way bindings:

  * SerializeAttribute (`serializeAttr`, sec-serializeattribute) has the properties that the
    server clauses require (`serializeAttr_nullish`, `serializeAttr_boolean_present`,
    `serializeAttr_boolean_absent`, `serializeAttr_hidden_until_found`,
    `serializeAttr_translate_true`, `serializeAttr_translate_false`, `srvStep_name`);
  * the server output of a fragment is the server output of the client's instance (`srvOf`)
    up to the attributes of its elements (`sRender_shape`): the same elements, texts, markers
    and nesting, whatever the attributes (`ARel`);
  * hydrating that server output succeeds, adopts every node and only repairs attributes
    (`HAction.adoptingOrAttr`), and leaves the client's DOM, in which every element has the
    attributes that `repairAttrs` gives from the attributes of the corresponding element of the
    target (the parsed server output) and the client's attributes (`ARel3`, `RepairedFrom`;
    `hydrate_ssr_all`, `ssr_hydrate_all`): with `repairAttrs_set`, `repairAttrs_remove` and
    `repairAttrs_keep`, every attribute that the client renders has the client value, except
    `src`, `srcset` and the `href` of `link`, and no other attribute remains
    (hydrate.attribute.repair, attr.runtime.hydration-src).
-/
import SvelteSSR.Theorems

namespace SvelteSSR

open SvelteCore SvelteRender

set_option linter.unusedSectionVars false

variable {V : Type}

/-! ## DOMs that differ only in attributes -/

/-- Two lists of DOM nodes with the same texts, comments, `{@html}` markup, element namespaces,
    names, listeners and nesting, whose elements' attributes are related by `R` (the name of the
    element, its attributes on the left, on the right) (sec-annex-d-ssr-full-attrs). With
    `R = AnyAttrs`, the server output of a fragment and the server output of the client's
    instance (`sRender_shape`). `ARel3` relates the hydrated DOM, the target and the client's
    DOM. -/
inductive ARel {L : Type} (R : Str → List (Str × Str) → List (Str × Str) → Prop) :
    List (DNode L) → List (DNode L) → Prop where
  | nil : ARel R [] []
  | text {d : Str} {xs ys : List (DNode L)} : ARel R xs ys → ARel R (.text d :: xs) (.text d :: ys)
  | comment {d : Str} {xs ys : List (DNode L)} :
      ARel R xs ys → ARel R (.comment d :: xs) (.comment d :: ys)
  | raw {h : Str} {xs ys : List (DNode L)} : ARel R xs ys → ARel R (.raw h :: xs) (.raw h :: ys)
  | elem {ns : Ns} {n : Str} {a b : List (Str × Str)} {ls : List L} {cs cs' xs ys : List (DNode L)} :
      R n a b → ARel R cs cs' → ARel R xs ys →
      ARel R (.element ns n a ls cs :: xs) (.element ns n b ls cs' :: ys)

/-- Any attributes (sec-annex-d-ssr-full-attrs): `ARel AnyAttrs` compares the structure only. -/
def AnyAttrs (_ : Str) (_ _ : List (Str × Str)) : Prop := True

/-- The attributes `a` of a hydrated element named `n` are those that `repairAttrs` gives from its
    attributes `s` in the target before hydration (the server's) and the attributes `b` that the
    client renders (hydrate.attribute.repair, attr.runtime.hydration-src,
    sec-annex-d-ssr-full-attrs). -/
def RepairedFrom (n : Str) (s a b : List (Str × Str)) : Prop := a = (repairAttrs n s b).1

/-- The hydrated DOM, the target before hydration and the client's DOM (sec-annex-d-ssr-full-attrs):
    three lists of nodes with the same texts, comments, `{@html}` markup, element namespaces,
    names and nesting; the hydrated and the client's elements have the same listeners; the
    attributes of each element are related by `R` (its name, its attributes in the target, after
    hydration and on the client). `created` is an empty text that hydration creates and that has
    no node in the target (an empty text run, which the server does not write, sec-text-server). -/
inductive ARel3 {L : Type} (R : Str → List (Str × Str) → List (Str × Str) → List (Str × Str) → Prop) :
    List (DNode L) → List (DNode L) → List (DNode L) → Prop where
  | nil : ARel3 R [] [] []
  | text {d : Str} {xs ss ys : List (DNode L)} : ARel3 R xs ss ys →
      ARel3 R (.text d :: xs) (.text d :: ss) (.text d :: ys)
  | created {xs ss ys : List (DNode L)} : ARel3 R xs ss ys →
      ARel3 R (.text [] :: xs) ss (.text [] :: ys)
  | comment {d : Str} {xs ss ys : List (DNode L)} : ARel3 R xs ss ys →
      ARel3 R (.comment d :: xs) (.comment d :: ss) (.comment d :: ys)
  | raw {h : Str} {xs ss ys : List (DNode L)} : ARel3 R xs ss ys →
      ARel3 R (.raw h :: xs) (.raw h :: ss) (.raw h :: ys)
  | elem {ns : Ns} {n : Str} {s a b : List (Str × Str)} {ls ls' : List L}
      {cs css cs' xs ss ys : List (DNode L)} :
      R n s a b → ARel3 R cs css cs' → ARel3 R xs ss ys →
      ARel3 R (.element ns n a ls cs :: xs) (.element ns n s ls' css :: ss)
        (.element ns n b ls cs' :: ys)

/-- The actions of a hydration that adopts every node and changes at most attributes
    (api.hydrate.adopt, hydrate.attribute.repair): `HAction.adopting`, setting and removing an
    attribute. -/
def HAction.adoptingOrAttr : HAction → Bool
  | .setAttr => true
  | .removeAttr => true
  | a => a.adopting

theorem adopting_attr (a : HAction) (h : a.adopting = true) : a.adoptingOrAttr = true := by
  cases a <;> simp_all [HAction.adoptingOrAttr]

theorem all_adopting_attr (l : List HAction) (h : l.all HAction.adopting = true) :
    l.all HAction.adoptingOrAttr = true := by
  simp only [List.all_eq_true] at h ⊢
  exact fun a ha => adopting_attr a (h a ha)

theorem repairedFrom_refl (n : Str) (a : List (Str × Str)) : RepairedFrom n a a a := by
  simp [RepairedFrom, repairAttrs_same]

section arel
variable {L : Type} {R : Str → List (Str × Str) → List (Str × Str) → Prop}

theorem ARel.append {a b c d : List (DNode L)} (h1 : ARel R a b) (h2 : ARel R c d) :
    ARel R (a ++ c) (b ++ d) := by
  induction h1 with
  | nil => exact h2
  | text _ ih => exact .text ih
  | comment _ ih => exact .comment ih
  | raw _ ih => exact .raw ih
  | elem hr hc _ _ ih => exact .elem hr hc ih

theorem ARel.refl (hR : ∀ n a, R n a a) : ∀ (xs : List (DNode L)), ARel R xs xs
  | [] => .nil
  | .text _ :: xs => .text (ARel.refl hR xs)
  | .comment _ :: xs => .comment (ARel.refl hR xs)
  | .raw _ :: xs => .raw (ARel.refl hR xs)
  | .element _ n a _ cs :: xs => .elem (hR n a) (ARel.refl hR cs) (ARel.refl hR xs)

theorem ARel.mono {R' : Str → List (Str × Str) → List (Str × Str) → Prop}
    (hR : ∀ n a b, R n a b → R' n a b) {xs ys : List (DNode L)} (h : ARel R xs ys) :
    ARel R' xs ys := by
  induction h with
  | nil => exact .nil
  | text _ ih => exact .text ih
  | comment _ ih => exact .comment ih
  | raw _ ih => exact .raw ih
  | elem hr _ _ ihc ih => exact .elem (hR _ _ _ hr) ihc ih

theorem ARel.split : ∀ {A : List (DNode L)} (B1 B2 : List (DNode L)), ARel R A (B1 ++ B2) →
    ∃ A1 A2, A = A1 ++ A2 ∧ ARel R A1 B1 ∧ ARel R A2 B2
  | A, [], B2, h => ⟨[], A, rfl, .nil, h⟩
  | A, b :: B1, B2, h => by
    cases h with
    | text h =>
      obtain ⟨A1, A2, rfl, h1, h2⟩ := ARel.split B1 B2 h
      exact ⟨_ :: A1, A2, rfl, .text h1, h2⟩
    | comment h =>
      obtain ⟨A1, A2, rfl, h1, h2⟩ := ARel.split B1 B2 h
      exact ⟨_ :: A1, A2, rfl, .comment h1, h2⟩
    | raw h =>
      obtain ⟨A1, A2, rfl, h1, h2⟩ := ARel.split B1 B2 h
      exact ⟨_ :: A1, A2, rfl, .raw h1, h2⟩
    | elem hr hc h =>
      obtain ⟨A1, A2, rfl, h1, h2⟩ := ARel.split B1 B2 h
      exact ⟨_ :: A1, A2, rfl, .elem hr hc h1, h2⟩

theorem ARel.strip {xs ys : List (DNode L)} (h : ARel R xs ys) :
    ARel R (stripList xs) (stripList ys) := by
  induction h with
  | nil => exact .nil
  | text _ ih => simpa [stripList, stripNode] using ARel.text ih
  | comment _ ih => simpa [stripList, stripNode] using ih
  | raw _ ih => simpa [stripList, stripNode] using ARel.raw ih
  | elem hr _ _ ihc ih => simpa [stripList, stripNode] using ARel.elem hr ihc ih

theorem ARel.dstrip {xs ys : List (DNode L)} (h : ARel R xs ys) :
    ARel R (dStripL xs) (dStripL ys) := by
  induction h with
  | nil => exact .nil
  | text _ ih => simpa [dStripL, SvelteSSR.dStrip] using ARel.text ih
  | comment _ ih => simpa [dStripL, SvelteSSR.dStrip] using ARel.comment ih
  | raw _ ih => simpa [dStripL, SvelteSSR.dStrip] using ARel.raw ih
  | @elem ns n a b ls cs cs' xs ys hr _ _ ihc ih =>
    by_cases hs : dSpecial n = true
    · simpa [dStripL, SvelteSSR.dStrip, hs] using ih
    · simpa [dStripL, SvelteSSR.dStrip, hs] using ARel.elem hr ihc ih

theorem ARel.headIsText {xs ys : List (DNode L)} (h : ARel R xs ys) :
    SvelteSSR.headIsText xs = SvelteSSR.headIsText ys := by
  cases h <;> rfl

theorem dHeadL_append (M : Markers) (a b : List (DNode L)) :
    dHeadL M (a ++ b) = dHeadL M a ++ dHeadL M b := by
  simp [dHeadL, dSpecialsL_append, List.filter_append, List.flatMap_append]

theorem dHeadL_cons (M : Markers) (x : DNode L) (xs : List (DNode L)) :
    dHeadL M (x :: xs) = dHeadL M [x] ++ dHeadL M xs := by
  rw [← dHeadL_append]; rfl

theorem ARel.blk (M : Markers) (b : Branch) {xs ys : List (DNode L)} (h : ARel R xs ys) :
    ARel R (blk1 M b xs) (blk1 M b ys) := by
  simp only [SvelteSSR.blk1]
  exact .comment (ARel.append h (.comment (.comment .nil)))

theorem ARel.dHead (M : Markers) {xs ys : List (DNode L)} (h : ARel R xs ys) :
    ARel R (dHeadL M xs) (dHeadL M ys) := by
  induction h with
  | nil => exact .nil
  | @text d xs ys _ ih =>
    rw [dHeadL_cons M (.text d) xs, dHeadL_cons M (.text d) ys]
    refine ARel.append ?_ ih
    simp only [dHeadL, dSpecialsL, dSpecials, List.append_nil, List.filter_nil, List.flatMap_nil]
    exact .nil
  | @comment d xs ys _ ih =>
    rw [dHeadL_cons M (.comment d) xs, dHeadL_cons M (.comment d) ys]
    refine ARel.append ?_ ih
    simp only [dHeadL, dSpecialsL, dSpecials, List.append_nil, List.filter_nil, List.flatMap_nil]
    exact .nil
  | @raw d xs ys _ ih =>
    rw [dHeadL_cons M (.raw d) xs, dHeadL_cons M (.raw d) ys]
    refine ARel.append ?_ ih
    simp only [dHeadL, dSpecialsL, dSpecials, List.append_nil, List.filter_nil, List.flatMap_nil]
    exact .nil
  | @elem ns n a b ls cs cs' xs ys hr hc _ ihc ih =>
    rw [dHeadL_cons M (.element ns n a ls cs) xs, dHeadL_cons M (.element ns n b ls cs') ys]
    refine ARel.append ?_ ih
    have e : ∀ (a : List (Str × Str)) (cs : List (DNode L)),
        dHeadL M [.element ns n a ls cs] =
          (if (dSpecial n && n == headName) = true then blk1 M .head (dStripL cs) else []) ++
            dHeadL M cs := by
      intro a cs
      by_cases h1 : dSpecial n = true
      · by_cases h2 : (n == headName) = true
        · simp [dHeadL, dSpecialsL, dSpecials, h1, h2]
        · simp [dHeadL, dSpecialsL, dSpecials, h1, h2]
      · simp [dHeadL, dSpecialsL, dSpecials, h1]
    rw [e, e]
    refine ARel.append ?_ ihc
    split
    · exact ARel.blk M .head (ARel.dstrip hc)
    · exact .nil

/-- A list of nodes without elements (sec-annex-d-ssr-full-attrs). -/
def noElems : List (DNode L) → Bool
  | [] => true
  | .element .. :: _ => false
  | _ :: xs => noElems xs

theorem ARel.eq_of_noElems : ∀ {xs ys : List (DNode L)}, ARel R xs ys → noElems ys = true → xs = ys
  | _, _, .nil, _ => rfl
  | _, _, .text h, hn => by rw [ARel.eq_of_noElems h (by simpa [noElems] using hn)]
  | _, _, .comment h, hn => by rw [ARel.eq_of_noElems h (by simpa [noElems] using hn)]
  | _, _, .raw h, hn => by rw [ARel.eq_of_noElems h (by simpa [noElems] using hn)]
  | _, _, .elem _ _ _, hn => by simp [noElems] at hn

end arel

section arel3
variable {L : Type} {R : Str → List (Str × Str) → List (Str × Str) → List (Str × Str) → Prop}

theorem ARel3.append {a b c d e f : List (DNode L)} (h1 : ARel3 R a b c) (h2 : ARel3 R d e f) :
    ARel3 R (a ++ d) (b ++ e) (c ++ f) := by
  induction h1 with
  | nil => exact h2
  | text _ ih => exact .text ih
  | created _ ih => exact .created ih
  | comment _ ih => exact .comment ih
  | raw _ ih => exact .raw ih
  | elem hr hc _ _ ih => exact .elem hr hc ih

theorem ARel3.refl (hR : ∀ n a, R n a a a) : ∀ (xs : List (DNode L)), ARel3 R xs xs xs
  | [] => .nil
  | .text _ :: xs => .text (ARel3.refl hR xs)
  | .comment _ :: xs => .comment (ARel3.refl hR xs)
  | .raw _ :: xs => .raw (ARel3.refl hR xs)
  | .element _ n a _ cs :: xs => .elem (hR n a) (ARel3.refl hR cs) (ARel3.refl hR xs)

/-- Forgetting the target (sec-annex-d-ssr-full-attrs): the hydrated DOM and the client's DOM have
    the same shape. -/
theorem ARel3.forget {xs ss ys : List (DNode L)} (h : ARel3 R xs ss ys) :
    ARel (fun n a b => ∃ s, R n s a b) xs ys := by
  induction h with
  | nil => exact .nil
  | text _ ih => exact .text ih
  | created _ ih => exact .text ih
  | comment _ ih => exact .comment ih
  | raw _ ih => exact .raw ih
  | elem hr _ _ ihc ih => exact .elem ⟨_, hr⟩ ihc ih

theorem ARel3.length {xs ss ys : List (DNode L)} (h : ARel3 R xs ss ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | text _ ih => simp [ih]
  | created _ ih => simp [ih]
  | comment _ ih => simp [ih]
  | raw _ ih => simp [ih]
  | elem _ _ _ _ ih => simp [ih]

/-- Splitting at a position of the client's DOM (sec-annex-d-ssr-full-attrs). -/
theorem ARel3.split : ∀ {X S : List (DNode L)} (Y1 Y2 : List (DNode L)), ARel3 R X S (Y1 ++ Y2) →
    ∃ X1 X2 S1 S2, X = X1 ++ X2 ∧ S = S1 ++ S2 ∧ ARel3 R X1 S1 Y1 ∧ ARel3 R X2 S2 Y2
  | X, S, [], Y2, h => ⟨[], X, [], S, rfl, rfl, .nil, h⟩
  | _, _, y :: Y1, Y2, h => by
    cases h with
    | text h =>
      obtain ⟨X1, X2, S1, S2, rfl, rfl, h1, h2⟩ := ARel3.split Y1 Y2 h
      exact ⟨_ :: X1, X2, _ :: S1, S2, rfl, rfl, .text h1, h2⟩
    | created h =>
      obtain ⟨X1, X2, S1, S2, rfl, rfl, h1, h2⟩ := ARel3.split Y1 Y2 h
      exact ⟨_ :: X1, X2, S1, S2, rfl, rfl, .created h1, h2⟩
    | comment h =>
      obtain ⟨X1, X2, S1, S2, rfl, rfl, h1, h2⟩ := ARel3.split Y1 Y2 h
      exact ⟨_ :: X1, X2, _ :: S1, S2, rfl, rfl, .comment h1, h2⟩
    | raw h =>
      obtain ⟨X1, X2, S1, S2, rfl, rfl, h1, h2⟩ := ARel3.split Y1 Y2 h
      exact ⟨_ :: X1, X2, _ :: S1, S2, rfl, rfl, .raw h1, h2⟩
    | elem hr hc h =>
      obtain ⟨X1, X2, S1, S2, rfl, rfl, h1, h2⟩ := ARel3.split Y1 Y2 h
      exact ⟨_ :: X1, X2, _ :: S1, S2, rfl, rfl, .elem hr hc h1, h2⟩

end arel3

/-! ## SerializeAttribute -/

section serialize
variable (S : SCtx V)

/-- **Nullish values** (attr.server.nullish, step 2 of SerializeAttribute): an attribute whose
    value is undefined or null is omitted. -/
theorem serializeAttr_nullish (isBool : Bool) (name : String) (v : V) (h : S.nullish v = true) :
    serializeAttr S isBool name v = pure none := by
  simp [serializeAttr, h]

/-- **Boolean attributes, present** (attr.server.boolean, step 5): a boolean attribute whose value
    is truthy, or is the empty String, is written with the empty value. -/
theorem serializeAttr_boolean_present (name : String) (v : V) (hn : S.nullish v = false)
    (ht : S.truthy v = true ∨ S.string? v = some "") :
    serializeAttr S true name v = pure (some "") := by
  rcases ht with ht | ht <;> simp [serializeAttr, hn, ht]

/-- **Boolean attributes, absent** (attr.server.boolean, step 3): a boolean attribute whose value
    is falsy and not the empty String is omitted. -/
theorem serializeAttr_boolean_absent (name : String) (v : V) (ht : S.truthy v = false)
    (hs : S.string? v ≠ some "") : serializeAttr S true name v = pure none := by
  by_cases hn : S.nullish v = true
  · simp [serializeAttr, hn]
  · simp [serializeAttr, hn, ht, hs]

/-- **`hidden="until-found"`** (attr.server.hidden, step 1): the String `until-found` of a `hidden`
    attribute is written as it is. -/
theorem serializeAttr_hidden_until_found (hL : S.Lawful) :
    serializeAttr S false "hidden" (S.ofString "until-found") = pure (some "until-found") := by
  have hn := hL.nullish_ofString "until-found"
  have hs := hL.string_ofString "until-found"
  simp [serializeAttr, hn, hs, hL.text_string _ _ hs]
  rfl

/-- **`hidden` as a boolean attribute** (attr.server.hidden, step 1): any other value of `hidden`
    is serialized as a boolean attribute. -/
theorem serializeAttr_hidden_boolean (isBool : Bool) (v : V)
    (hu : S.string? v ≠ some "until-found") :
    serializeAttr S isBool "hidden" v = serializeAttr S true "hidden" v := by
  simp [serializeAttr, hu]

/-- **`translate={true}`** (attr.server.translate, step 4): written as `translate="yes"`. -/
theorem serializeAttr_translate_true (hL : S.Lawful) (v : V) (hn : S.nullish v = false)
    (hb : S.boolOf? v = some true) :
    serializeAttr S false "translate" v = pure (some "yes") := by
  have hs := hL.string_ofString "yes"
  have e1 : S.string? v ≠ some "until-found" ∨ True := Or.inr trivial
  clear e1
  simp [serializeAttr, hn, hb, hL.text_string _ _ hs]
  rfl

/-- **`translate={false}`** (attr.server.translate, step 4): written as `translate="no"`. -/
theorem serializeAttr_translate_false (hL : S.Lawful) (v : V) (hn : S.nullish v = false)
    (hb : S.boolOf? v = some false) :
    serializeAttr S false "translate" v = pure (some "no") := by
  have hs := hL.string_ofString "no"
  simp [serializeAttr, hn, hb, hL.text_string _ _ hs]
  rfl

/-- **Names** (attr.server.serialize): the server writes an attribute of an HTML element under its
    ASCII-lowercased name, and of an SVG or MathML element under its name as written; a later
    attribute of the same name replaces an earlier one. -/
theorem srvStep_name (ns : Ns) (tag : String) (spread : Bool) (sc : Scope V) (acc : AttrAcc V)
    (name : String) (v : AVal) (acc' : AttrAcc V)
    (h : srvStep S ns tag spread sc acc (.attr name v) = .ok acc') :
    ∀ p ∈ acc'.attrs, p ∈ acc.attrs ∧ p.1 ≠ (if isHtml ns then name.toLower else name) ∨
      p.1 = (if isHtml ns then name.toLower else name) := by
  simp only [srvStep] at h
  obtain ⟨w, -, h⟩ := E.bind_ok h
  obtain ⟨o, -, h⟩ := E.bind_ok h
  intro p hp
  cases o with
  | none =>
    cases E.pure_ok h
    simp only [List.mem_filter, bne_iff_ne, ne_eq] at hp
    exact Or.inl ⟨hp.1, hp.2⟩
  | some s =>
    cases E.pure_ok h
    simp only [List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · exact Or.inl ⟨hp.1, hp.2⟩
    · exact Or.inr rfl

end serialize

/-! ## The server output of any fragment -/

/-- Whether a server output shows no `failed` snippet of a boundary: no opening marker of a failed
    boundary, at any depth (svelte-boundary.server.failed, sec-annex-d-ssr-full-attrs). It is the
    server side of `Inst.healthyL`: with attributes that the client does not evaluate as the
    server does, the server can throw where the client does not, and a boundary then shows its
    `failed` snippet on the server only. -/
def noFailedL {L : Type} (M : Markers) : List (DNode L) → Bool
  | [] => true
  | .comment m :: xs => !(m == M.opening .boundaryFailed) && noFailedL M xs
  | .element _ _ _ _ cs :: xs => noFailedL M cs && noFailedL M xs
  | _ :: xs => noFailedL M xs

theorem noFailedL_append {L : Type} (M : Markers) :
    ∀ (a b : List (DNode L)), noFailedL M (a ++ b) = (noFailedL M a && noFailedL M b)
  | [], _ => by simp [noFailedL]
  | .comment m :: a, b => by simp [noFailedL, noFailedL_append M a b, Bool.and_assoc]
  | .element _ _ _ _ cs :: a, b => by simp [noFailedL, noFailedL_append M a b, Bool.and_assoc]
  | .text _ :: a, b => by simp [noFailedL, noFailedL_append M a b]
  | .raw _ :: a, b => by simp [noFailedL, noFailedL_append M a b]

theorem noFailedL_blk1 {L : Type} (M : Markers) (b : Branch) (c : List (DNode L))
    (h : noFailedL M (blk1 M b c) = true) : noFailedL M c = true := by
  simp only [blk1, List.cons_append, noFailedL, noFailedL_append, Bool.and_eq_true] at h
  exact h.2.1

theorem noFailedL_rootOut {L : Type} (M : Markers) (b : Branch) (c : List (DNode L))
    (h : noFailedL M (rootOut M b c) = true) : noFailedL M c = true := by
  simp only [rootOut, List.cons_append, noFailedL, noFailedL_append, Bool.and_eq_true] at h
  exact h.2.1

theorem noFailedL_failed {L : Type} (M : Markers) (c : List (DNode L)) :
    noFailedL M (blk1 M .boundaryFailed c) = false := by
  simp [blk1, noFailedL]

theorem ok_eq {ε α : Type} {x : Except ε α} {a b : α} (h1 : x = .ok a) (h2 : x = .ok b) : a = b := by
  rw [h1] at h2; cases h2; rfl

section shape
variable (P : Prog) (S : SCtx V) (M : Markers) {L : Type}

theorem itemsOut_shape {parts : List (List (DNode L))} {items : List (Inst V)}
    (H : ∀ i (hi : i < parts.length), ∃ k c, items[i]? = some (.item k c) ∧
      ARel AnyAttrs parts[i] (srvOfL M c)) (hl : parts.length = items.length) :
    ARel AnyAttrs (itemsOut M parts) (srvItems M items) := by
  induction parts generalizing items with
  | nil => cases items with
    | nil => exact .nil
    | cons _ _ => simp at hl
  | cons pt parts ih =>
    cases items with
    | nil => simp at hl
    | cons it items =>
      obtain ⟨k, c, h0, hr⟩ := H 0 (by simp)
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h0
      subst h0
      simp only [itemsOut, srvItems, srvOf]
      refine ARel.append hr (.comment (ih (fun i hi => ?_) (by simpa using hl)))
      obtain ⟨k', c', h1, h2⟩ := H (i + 1) (by simpa using hi)
      exact ⟨k', c', by simpa using h1, by simpa using h2⟩

theorem mapR_shape {α : Type} (F : α × Nat → R V (Inst V)) (G : α → R V (List (DNode L)))
    (H : ∀ a j b out, F (a, j) = .ok b → G a = .ok out → Inst.healthy b = true →
      noFailedL M out = true → ∃ k c, b = .item k c ∧ ARel AnyAttrs out (srvOfL M c)) :
    ∀ (xs : List α) (i : Nat) (items : List (Inst V)) (parts : List (List (DNode L))),
      mapR F (indexed xs i) = .ok items → mapR G xs = .ok parts → Inst.healthyL items = true →
      noFailedL M (itemsOut M parts) = true →
      ARel AnyAttrs (itemsOut M parts) (srvItems M items)
  | [], i, items, parts, h, hg, _, _ => by
    cases h; cases hg; exact .nil
  | x :: xs, i, items, parts, h, hg, hh, hf => by
    simp only [indexed, mapR] at h hg
    obtain ⟨b, hb, h⟩ := E.bind_ok h
    obtain ⟨bs, hbs, h⟩ := E.bind_ok h
    cases E.pure_ok h
    obtain ⟨o, ho, hg⟩ := E.bind_ok hg
    obtain ⟨os, hos, hg⟩ := E.bind_ok hg
    cases E.pure_ok hg
    simp only [Inst.healthyL, Bool.and_eq_true] at hh
    simp only [itemsOut, noFailedL_append, noFailedL, Bool.and_eq_true] at hf
    obtain ⟨k, c, rfl, hr⟩ := H x i b o hb ho hh.1 hf.1
    simp only [itemsOut, srvItems, srvOf]
    exact ARel.append hr (.comment (mapR_shape F G H xs (i + 1) bs os hbs hos hh.2 hf.2.2))

variable (g : Nat) (callM : List Nat → Scope V → List RNode → R V (List (Inst V)))
  (call : Scope V → List RNode → R V (List (DNode L)))
  (HM : ∀ p sc ns is out, callM p sc ns = .ok is → call sc ns = .ok out → Inst.healthyL is = true →
    noFailedL M out = true → ARel AnyAttrs out (srvOfL M is))
include HM

mutual
theorem sList_shape : ∀ (ns : List RNode) (p : List Nat) (i : Nat) (sc : Scope V)
    (is : List (Inst V)) (out : List (DNode L)), mList P S.srv g callM p i sc ns = .ok is →
    sList P S M call sc ns = .ok out → Inst.healthyL is = true → noFailedL M out = true →
    ARel AnyAttrs out (srvOfL M is)
  | [], _, _, _, is, out, h, hs, _, _ => by cases h; cases hs; exact .nil
  | n :: ns, p, i, sc, is, out, h, hs, hh, hf => by
    simp only [mList] at h
    obtain ⟨a, ha, h⟩ := E.bind_ok h
    obtain ⟨b, hb, h⟩ := E.bind_ok h
    cases E.pure_ok h
    simp only [sList] at hs
    obtain ⟨a', ha', hs⟩ := E.bind_ok hs
    obtain ⟨b', hb', hs⟩ := E.bind_ok hs
    cases E.pure_ok hs
    simp only [Inst.healthyL, Bool.and_eq_true] at hh
    simp only [noFailedL_append, Bool.and_eq_true] at hf
    simp only [srvOfL]
    exact ARel.append (sNode_shape n (i :: p) sc a a' ha ha' hh.1 hf.1)
      (sList_shape ns p (i + 1) sc b b' hb hb' hh.2 hf.2)

theorem sNode_shape : ∀ (n : RNode) (p : List Nat) (sc : Scope V) (x : Inst V)
    (out : List (DNode L)), mNode P S.srv g callM p sc n = .ok x →
    sNode P S M call sc n = .ok out → Inst.healthy x = true → noFailedL M out = true →
    ARel AnyAttrs out (srvOf M x)
  | .text parts, p, sc, x, out, h, hs, _, _ => by
    simp only [mNode] at h
    obtain ⟨s, hs0, h⟩ := E.bind_ok h
    cases E.pure_ok h
    simp only [sNode, bind_ok_eq hs0] at hs
    cases E.pure_ok hs
    exact ARel.refl (fun _ _ => trivial) _
  | .html e, p, sc, x, out, h, hs, _, _ => by
    simp only [mNode] at h
    obtain ⟨v, hv, h⟩ := E.bind_ok h
    obtain ⟨s, hs0, h⟩ := E.bind_ok h
    cases E.pure_ok h
    simp only [sNode, bind_ok_eq hv, bind_ok_eq hs0] at hs
    cases E.pure_ok hs
    exact ARel.refl (fun _ _ => trivial) _
  | .element ns tag as cs, p, sc, x, out, h, hs, hh, hf => by
    simp only [mNode] at h
    obtain ⟨d, -, h⟩ := E.bind_ok h
    obtain ⟨s, hsc, h⟩ := E.bind_ok h
    obtain ⟨k, hk, h⟩ := E.bind_ok h
    cases E.pure_ok h
    simp only [sNode] at hs
    obtain ⟨d', -, hs⟩ := E.bind_ok hs
    simp only [bind_ok_eq hsc] at hs
    obtain ⟨k', hk', hs⟩ := E.bind_ok hs
    cases E.pure_ok hs
    simp only [Inst.healthy] at hh
    simp only [noFailedL, Bool.and_true] at hf
    exact .elem trivial (sList_shape cs p 0 s k k' hk hk' hh hf) .nil
  | .dynamic ns te as cs, p, sc, x, out, h, hs, hh, hf => by
    simp only [mNode] at h
    obtain ⟨v, hv, h⟩ := E.bind_ok h
    simp only [sNode, bind_ok_eq hv] at hs
    cases ht : S.srv.truthy v
    · simp only [ht, Bool.false_eq_true, ite_false] at h hs
      cases E.pure_ok h
      cases E.pure_ok hs
      exact ARel.refl (fun _ _ => trivial) _
    · simp only [ht, ite_true] at h hs
      cases hst : S.srv.string? v with
      | none => simp only [hst] at h; cases h
      | some t =>
        simp only [hst] at h hs
        obtain ⟨d, -, h⟩ := E.bind_ok h
        obtain ⟨s, hsc, h⟩ := E.bind_ok h
        obtain ⟨k, hk, h⟩ := E.bind_ok h
        cases E.pure_ok h
        obtain ⟨d', -, hs⟩ := E.bind_ok hs
        simp only [bind_ok_eq hsc] at hs
        obtain ⟨k', hk', hs⟩ := E.bind_ok hs
        cases E.pure_ok hs
        simp only [Inst.healthy, Inst.healthyL, Bool.and_true] at hh
        have hf' := noFailedL_blk1 M _ _ hf
        simp only [noFailedL, Bool.and_true] at hf'
        simp only [srvOf, Option.isSome_some, ite_true, srvOfL, List.append_nil]
        exact ARel.blk M _ (.elem trivial (sList_shape cs (0 :: p) 0 s k k' hk hk' hh hf') .nil)
  | .ifb t c a, p, sc, x, out, h, hs, hh, hf => by
    simp only [mNode] at h
    obtain ⟨v, hv, h⟩ := E.bind_ok h
    simp only [sNode, bind_ok_eq hv] at hs
    cases ht : S.srv.truthy v
    · simp only [ht, Bool.false_eq_true, ite_false] at h hs
      obtain ⟨s, hsc, h⟩ := E.bind_ok h
      obtain ⟨k, hk, h⟩ := E.bind_ok h
      cases E.pure_ok h
      simp only [bind_ok_eq hsc] at hs
      obtain ⟨k', hk', hs⟩ := E.bind_ok hs
      cases E.pure_ok hs
      simp only [Inst.healthy] at hh
      exact ARel.blk M _ (sList_shape a p 0 s k k' hk hk' hh (noFailedL_blk1 M _ _ hf))
    · simp only [ht, ite_true] at h hs
      obtain ⟨s, hsc, h⟩ := E.bind_ok h
      obtain ⟨k, hk, h⟩ := E.bind_ok h
      cases E.pure_ok h
      simp only [bind_ok_eq hsc] at hs
      obtain ⟨k', hk', hs⟩ := E.bind_ok hs
      cases E.pure_ok hs
      simp only [Inst.healthy] at hh
      exact ARel.blk M _ (sList_shape c p 0 s k k' hk hk' hh (noFailedL_blk1 M _ _ hf))
  | .each coll ctx idx key body fb, p, sc, x, out, h, hs, hh, hf => by
    simp only [mNode] at h
    obtain ⟨v, hv, h⟩ := E.bind_ok h
    obtain ⟨xs, hxs, h⟩ := E.bind_ok h
    obtain ⟨scs, hscs, h⟩ := E.bind_ok h
    obtain ⟨keys, -, h⟩ := E.bind_ok h
    simp only [sNode, bind_ok_eq hv, bind_ok_eq hxs, bind_ok_eq hscs] at hs
    cases hd : hasDup S.srv.sameValueZero keys
    · simp only [hd, Bool.false_eq_true, ite_false] at h
      cases he : xs.isEmpty
      · simp only [he, Bool.false_eq_true, ite_false] at h hs
        obtain ⟨items, hitems, h⟩ := E.bind_ok h
        cases E.pure_ok h
        obtain ⟨parts, hparts, hs⟩ := E.bind_ok hs
        cases E.pure_ok hs
        simp only [Inst.healthy, Inst.healthyL, Bool.and_true] at hh
        simp only [srvOf, Bool.false_eq_true, ite_false]
        refine .comment (ARel.append ?_ (.comment .nil))
        exact mapR_shape M _ (fun s0 => do
            let s ← fragScope S.srv s0 body
            sList P S M call s body) (fun a j b o hb ho hb' hf' => by
          obtain ⟨s, hsc, hb⟩ := E.bind_ok hb
          obtain ⟨c, hc, hb⟩ := E.bind_ok hb
          cases E.pure_ok hb
          simp only [bind_ok_eq hsc] at ho
          simp only [Inst.healthy] at hb'
          exact ⟨_, c, rfl, sList_shape body _ 0 s c o hc ho hb' hf'⟩)
          scs 0 items parts hitems hparts hh (noFailedL_rootOut M _ _ hf)
      · simp only [he, ite_true] at h hs
        obtain ⟨s, hsc, h⟩ := E.bind_ok h
        obtain ⟨k, hk, h⟩ := E.bind_ok h
        cases E.pure_ok h
        simp only [bind_ok_eq hsc] at hs
        obtain ⟨k', hk', hs⟩ := E.bind_ok hs
        cases E.pure_ok hs
        simp only [Inst.healthy, Inst.healthyL, Bool.true_and] at hh
        simp only [srvOf, ite_true]
        exact ARel.blk M _ (sList_shape fb (0 :: p) 0 s k k' hk hk' hh (noFailedL_blk1 M _ _ hf))
    · simp only [hd, ite_true] at h
      cases h
  | .key e body, p, sc, x, out, h, hs, hh, hf => by
    simp only [mNode] at h
    obtain ⟨_, -, h⟩ := E.bind_ok h
    obtain ⟨s, hsc, h⟩ := E.bind_ok h
    obtain ⟨c, hc, h⟩ := E.bind_ok h
    cases E.pure_ok h
    simp only [sNode, bind_ok_eq hsc] at hs
    obtain ⟨c', hc', hs⟩ := E.bind_ok hs
    cases E.pure_ok hs
    simp only [Inst.healthy] at hh
    exact ARel.blk M _ (sList_shape body p 0 s c c' hc hc' hh (noFailedL_blk1 M _ _ hf))
  | .await e pend tp tb cp cb hasCatch, p, sc, x, out, h, hs, hh, hf => by
    simp only [mNode] at h
    obtain ⟨v, hv, h⟩ := E.bind_ok h
    obtain ⟨st, hst, h⟩ := E.bind_ok h
    simp only [sNode, bind_ok_eq hv, bind_ok_eq hst] at hs
    cases st with
    | pending =>
      simp only at h hs
      obtain ⟨s, hsc, h⟩ := E.bind_ok h
      obtain ⟨c, hc, h⟩ := E.bind_ok h
      cases E.pure_ok h
      simp only [bind_ok_eq hsc] at hs
      obtain ⟨c', hc', hs⟩ := E.bind_ok hs
      cases E.pure_ok hs
      simp only [Inst.healthy] at hh
      exact ARel.blk M _ (sList_shape pend p 0 s c c' hc hc' hh (noFailedL_blk1 M _ _ hf))
    | value w =>
      simp only at h hs
      cases tp <;> simp only at h hs <;> obtain ⟨bs, hbs, h⟩ := E.bind_ok h <;>
      simp only [bind_ok_eq hbs] at hs <;>
      ( obtain ⟨s, hsc, h⟩ := E.bind_ok h
        obtain ⟨c, hc, h⟩ := E.bind_ok h
        cases E.pure_ok h
        simp only [bind_ok_eq hsc] at hs
        obtain ⟨c', hc', hs⟩ := E.bind_ok hs
        cases E.pure_ok hs
        simp only [Inst.healthy] at hh
        exact ARel.blk M _ (sList_shape tb p 0 s c c' hc hc' hh (noFailedL_blk1 M _ _ hf)))
    | rejected w =>
      simp only at h hs
      cases hasCatch
      · simp only [Bool.false_eq_true, ite_false] at h; cases h
      · simp only [ite_true] at h hs
        cases cp <;> simp only at h hs <;> obtain ⟨bs, hbs, h⟩ := E.bind_ok h <;>
        simp only [bind_ok_eq hbs] at hs <;>
        ( obtain ⟨s, hsc, h⟩ := E.bind_ok h
          obtain ⟨c, hc, h⟩ := E.bind_ok h
          cases E.pure_ok h
          simp only [bind_ok_eq hsc] at hs
          obtain ⟨c', hc', hs⟩ := E.bind_ok hs
          cases E.pure_ok hs
          simp only [Inst.healthy] at hh
          exact ARel.blk M _ (sList_shape cb p 0 s c c' hc hc' hh (noFailedL_blk1 M _ _ hf)))
  | .snippet _ _, p, sc, x, out, h, hs, _, _ => by
    simp only [mNode] at h; cases E.pure_ok h
    simp only [sNode] at hs; cases E.pure_ok hs; exact .nil
  | .constTag _ _, p, sc, x, out, h, hs, _, _ => by
    simp only [mNode] at h; cases E.pure_ok h
    simp only [sNode] at hs; cases E.pure_ok hs; exact .nil
  | .render f args opt, p, sc, x, out, h, hs, hh, hf => by
    simp only [mNode] at h
    simp only [sNode] at hs
    cases hl : sc.lookup f with
    | none =>
      simp only [hl] at h hs
      cases opt
      · simp only [Bool.false_eq_true, ite_false] at h; cases h
      · simp only [ite_true] at h hs; cases E.pure_ok h; cases E.pure_ok hs; exact .nil
    | some b =>
      cases b with
      | val v =>
        simp only [hl] at h hs
        by_cases hc : (opt && S.srv.nullish v) = true
        · simp only [hc, ite_true] at h hs; cases E.pure_ok h; cases E.pure_ok hs; exact .nil
        · simp only [hc, Bool.false_eq_true, ite_false] at h; cases h
      | snip sid clo =>
        simp only [hl] at h hs
        obtain ⟨vs, hvs, h⟩ := E.bind_ok h
        simp only [bind_ok_eq hvs] at hs
        cases hd : P.snip sid with
        | none => simp only [hd] at h; cases h
        | some d =>
          simp only [hd] at h hs
          obtain ⟨s, hsc, h⟩ := E.bind_ok h
          obtain ⟨c, hc, h⟩ := E.bind_ok h
          cases E.pure_ok h
          simp only [bind_ok_eq hsc] at hs
          obtain ⟨c', hc', hs⟩ := E.bind_ok hs
          cases E.pure_ok hs
          simp only [Inst.healthy] at hh
          exact ARel.blk M _ (HM p s d.body c c' hc hc' hh (noFailedL_blk1 M _ _ hf))
  | .comp name props snips, p, sc, x, out, h, hs, hh, hf => by
    simp only [mNode] at h
    obtain ⟨vals, hvals, h⟩ := E.bind_ok h
    simp only [sNode, bind_ok_eq hvals] at hs
    cases hd : P.comp name with
    | none => simp only [hd] at h; cases h
    | some d =>
      simp only [hd] at h hs
      obtain ⟨s, hsc, h⟩ := E.bind_ok h
      obtain ⟨c, hc, h⟩ := E.bind_ok h
      cases E.pure_ok h
      simp only [bind_ok_eq hsc] at hs
      obtain ⟨c', hc', hs⟩ := E.bind_ok hs
      cases E.pure_ok hs
      simp only [Inst.healthy] at hh
      exact ARel.blk M _ (HM p s d.body c c' hc hc' hh (noFailedL_blk1 M _ _ hf))
  | .boundary failed cs, p, sc, x, out, h, hs, hh, hf => by
    simp only [mNode] at h
    split at h
    · rename_i c hin
      cases E.pure_ok h
      obtain ⟨s, hsc, hk⟩ := E.bind_ok hin
      simp only [Inst.healthy, Option.isNone_none, Bool.true_and] at hh
      simp only [sNode] at hs
      split at hs
      · rename_i f hf0
        cases E.pure_ok hs
        simp only [bind_ok_eq hsc] at hf0
        exact ARel.blk M _ (sList_shape cs p 0 s c f hk hf0 hh (noFailedL_blk1 M _ _ hf))
      · split at hs
        · split at hs
          · obtain ⟨e', -, hs⟩ := E.bind_ok hs
            obtain ⟨s', -, hs⟩ := E.bind_ok hs
            obtain ⟨c', -, hs⟩ := E.bind_ok hs
            cases E.pure_ok hs
            rw [noFailedL_failed] at hf
            cases hf
          · cases hs
        · cases hs
      · cases hs
    · split at h
      · split at h
        · obtain ⟨s, -, h⟩ := E.bind_ok h
          obtain ⟨c, -, h⟩ := E.bind_ok h
          cases E.pure_ok h
          simp [Inst.healthy] at hh
        · cases h
      · cases h
    · cases h
end

end shape

/-- **The server output of any fragment has the shape of the client's instance**
    (sec-ssr-construct-output, sec-annex-d-ssr-full-attrs): when the client instantiates a
    fragment, with any attributes, in the context in which the server evaluates it, and the
    server renders it without showing a `failed` snippet, the server output is `srvOfL` of the
    instance up to the attributes of its elements: the same texts, markers, `{@html}` markup,
    elements and nesting. Unlike `sRender_mount`, no admissibility is assumed. -/
theorem sRender_shape (P : Prog) (S : SCtx V) (M : Markers) {L : Type} (g : Nat) :
    ∀ (n : Nat) (p : List Nat) (sc : Scope V) (ns : List RNode) (is : List (Inst V))
      (out : List (DNode L)), mount P S.srv g n p sc ns = .ok is →
      sRender P S M n sc ns = .ok out → Inst.healthyL is = true → noFailedL M out = true →
      ARel AnyAttrs out (srvOfL M is)
  | 0, _, _, _, _, _, h, _, _, _ => by cases h
  | n + 1, p, sc, ns, is, out, h, hs, hh, hf => by
    simp only [mount] at h
    obtain ⟨s, hsc, h⟩ := E.bind_ok h
    simp only [sRender, bind_ok_eq hsc] at hs
    exact sList_shape P S M g (mount P S.srv g n) (sRender P S M n)
      (fun p sc ns is out h hs hh hf => sRender_shape P S M g n p sc ns is out h hs hh hf)
      ns p 0 s is out h hs hh hf

/-! ## Hydrating the server output of any fragment -/

section claimAll
variable {L : Type}

theorem ARel.startsClose (M : Markers) {R : Str → List (Str × Str) → List (Str × Str) → Prop}
    {A B : List (DNode L)} (h : ARel R A B) (r : List (DNode L)) :
    SvelteSSR.startsClose M (A ++ r) = SvelteSSR.startsClose M (B ++ r) := by
  cases h <;> rfl

theorem ARel.headIsText_append {R : Str → List (Str × Str) → List (Str × Str) → Prop}
    {A B : List (DNode L)} (h : ARel R A B) (r : List (DNode L)) :
    SvelteSSR.headIsText (A ++ r) = SvelteSSR.headIsText (B ++ r) := by
  cases h <;> rfl

theorem setAll_log (el : Str) : ∀ (sv cl : List (Str × Str)),
    (setAll el sv cl).2.all HAction.adoptingOrAttr = true
  | _, [] => rfl
  | sv, (k, v) :: rest => by
    simp only [setAll]
    split
    · exact setAll_log el sv rest
    · simp [HAction.adoptingOrAttr, setAll_log el _ rest]

theorem repairAttrs_log (el : Str) (sv cl : List (Str × Str)) :
    (repairAttrs el sv cl).2.all HAction.adoptingOrAttr = true := by
  simp only [repairAttrs, List.all_append, setAll_log, Bool.true_and, List.all_map]
  simp [Function.comp_def, HAction.adoptingOrAttr]

end claimAll

section claimAll2
variable (M : Markers) (hM : M.OK)
include hM

/-- The conclusion of the claim lemmas for server output with any attributes
    (sec-annex-d-ssr-full-attrs): the claim of the server nodes `A` succeeds and leaves `rest`;
    the hydrated nodes without markers, `A` without markers and `dom` are related by `ARel3`: each
    hydrated element has the attributes that `repairAttrs` gives from its attributes in `A` and
    in `dom`; every action adopts a node or repairs an attribute. -/
def AdoptsA (r : Except HFail (HOut (Lis V))) (rest A dom : List (DNode (Lis V))) : Prop :=
  ∃ out log, r = .ok (out, rest, log) ∧ ARel3 RepairedFrom (stripList out) (stripList A) dom ∧
    log.all HAction.adoptingOrAttr = true

omit hM in
theorem adoptsA_of_adopts {r : Except HFail (HOut (Lis V))} {rest A dom : List (DNode (Lis V))}
    (h : Adopts r rest dom) (hA : ARel3 RepairedFrom dom (stripList A) dom) : AdoptsA r rest A dom := by
  obtain ⟨out, log, h1, h2, h3⟩ := h
  exact ⟨out, log, h1, h2 ▸ hA, all_adopting_attr _ h3⟩

theorem block_all (b : Branch) (c : List (Inst V)) (fr A rest : List (DNode (Lis V)))
    (H : AdoptsA (claimList M c (A ++ (.comment M.sep :: .comment M.close :: rest)))
      (.comment M.sep :: .comment M.close :: rest) A (dStripL (domOfL (Inst.viewL c)))) :
    AdoptsA (blockWith M b (claimList M c) fr
      (.comment (M.opening b) :: (A ++ (.comment M.sep :: .comment M.close :: rest)))) rest
      (.comment (M.opening b) :: (A ++ [.comment M.sep, .comment M.close]))
      (dStripL (domOfL (Inst.viewL c))) := by
  obtain ⟨out, log, h1, h2, h3⟩ := H
  refine ⟨.comment (M.opening b) :: out ++ [.comment M.sep, .comment M.close],
    .claim :: log ++ [.claim, .claim], ?_, ?_, ?_⟩
  · simp [blockWith, h1]
  · simpa [stripList_append, stripList, stripNode] using h2
  · simp [h3, HAction.adoptingOrAttr, HAction.adopting]

/-- The inversion of `ARel` for the server output of a block (sec-annex-d-ssr-full-attrs). -/
theorem arel_blk1 {b : Branch} {A C : List (DNode (Lis V))}
    (h : ARel AnyAttrs A (blk1 M b C)) :
    ∃ A1, A = .comment (M.opening b) :: (A1 ++ [.comment M.sep, .comment M.close]) ∧
      ARel AnyAttrs A1 C := by
  simp only [blk1, List.cons_append] at h
  cases h with
  | comment h =>
    obtain ⟨A1, A2, rfl, h1, h2⟩ := ARel.split _ _ h
    have := ARel.eq_of_noElems h2 rfl
    exact ⟨A1, by rw [this], h1⟩

mutual
theorem claimNode_all : ∀ (x : Inst V) (A rest : List (DNode (Lis V))),
    ARel AnyAttrs A (dStripL (srvOf M x)) → Inst.eok x = true →
    Inst.tsep M x = true → (needsSep x = true → headIsText rest = false) →
    AdoptsA (claimNode M x (A ++ rest)) rest A (dStripL (domOfL (Inst.view x)))
  | .text i s, A, rest, hA, he, ht, hn => by
    rw [ARel.eq_of_noElems hA (by by_cases hs : s = "" <;> simp [srvOf, hs, dStripL, dStrip, noElems])]
    refine adoptsA_of_adopts (claimNode_srv M hM _ rest he ht hn) ?_
    by_cases hs : s = ""
    · subst hs
      simpa [srvOf, Inst.view, domOfL, domOf, dStripL, dStrip, stripList, stripNode] using
        (ARel3.created (R := RepairedFrom) (.nil : ARel3 RepairedFrom ([] : List (DNode (Lis V))) [] []))
    · simpa [srvOf, hs, Inst.view, domOfL, domOf, dStripL, dStrip, stripList, stripNode] using
        (ARel3.refl repairedFrom_refl [(.text s.toList : DNode (Lis V))])
  | .raw i v s, A, rest, hA, he, ht, hn => by
    rw [ARel.eq_of_noElems hA (by
      by_cases hs : s = "" <;> simp [srvOf, hs, blk1, dStripL, dStrip, noElems])]
    refine adoptsA_of_adopts (claimNode_srv M hM _ rest he ht hn) ?_
    by_cases hs : s = ""
    · simp [srvOf, hs, blk1, Inst.view, domOfL, domOf, dStripL, dStrip, stripList, stripNode]
      exact .nil
    · simpa [srvOf, hs, blk1, Inst.view, domOfL, domOf, dStripL, dStrip, stripList, stripNode] using
        (ARel3.refl repairedFrom_refl [(.raw s.toList : DNode (Lis V))])
  | .elem i ns tag d cs, A, rest, hA, he, ht, hn => by
    by_cases hsp : isSpecialTag tag = true
    · rw [ARel.eq_of_noElems hA (by simp [srvOf, dStripL, dStrip, dSpecial_toList, hsp, noElems])]
      refine adoptsA_of_adopts (claimNode_srv M hM _ rest he ht hn) ?_
      simp [srvOf, hsp, Inst.view, domOfL, domOf, dStripL, dStrip, dSpecial_toList, stripList]
      exact .nil
    · simp only [Inst.eok] at he
      simp only [Inst.tsep] at ht
      have e : dStripL (srvOf M (Inst.elem i ns tag d cs) : List (DNode (Lis V))) =
          [.element ns tag.toList (dAttrs d) [] (dStripL (srvOfL M cs))] := by
        simp [srvOf, dStripL, dStrip, dSpecial_toList, hsp]
      rw [e] at hA
      cases hA with
      | @elem _ _ a _ _ A' _ _ _ _ hc hn' =>
        cases hn'
        obtain ⟨kids, log, h1, h2, h3⟩ := claimList_all cs A' [] (by simpa using hc) he ht rfl
        rw [List.append_nil] at h1
        refine ⟨[.element ns tag.toList (repairAttrs tag.toList a (dAttrs d)).1 d.listeners kids],
          .claim :: (repairAttrs tag.toList a (dAttrs d)).2 ++ log, ?_, ?_, ?_⟩
        · simp only [List.cons_append, List.nil_append]
          simp only [claimNode, hsp, Bool.false_eq_true, ite_false, h1, List.cons_append]
        · simp only [Inst.view, domOfL, domOf, List.append_nil, dStripL, dStrip, dSpecial_toList, hsp,
            Bool.false_eq_true, ite_false, stripList, stripNode]
          exact .elem rfl h2 .nil
        · simp [h3, HAction.adoptingOrAttr, HAction.adopting, repairAttrs_log]
  | .none, A, rest, hA, _, _, _ => by
    cases hA
    exact ⟨[], [], rfl, .nil, rfl⟩
  | .ifb t c, A, rest, hA, he, ht, _ => by
    simp only [Inst.eok] at he
    simp only [Inst.tsep] at ht
    simp only [srvOf, dStripL_blk1] at hA
    obtain ⟨A1, rfl, h1⟩ := arel_blk1 M hM hA
    simp only [claimNode, Inst.view, List.cons_append, List.append_assoc, List.cons_append,
      List.nil_append]
    exact block_all M hM _ c _ A1 rest (claimList_all c A1 _ h1 he ht rfl)
  | .each items fbOn fb, A, rest, hA, he, ht, _ => by
    simp only [Inst.eok, Bool.and_eq_true] at he
    obtain ⟨⟨hfe, hi⟩, hf⟩ := he
    simp only [Inst.tsep, Bool.and_eq_true] at ht
    cases fbOn
    · simp only [Bool.false_eq_true, ite_false, List.isEmpty_iff] at hfe
      subst hfe
      simp only [srvOf, Bool.false_eq_true, ite_false] at hA
      rw [dStripL_rootOut] at hA
      simp only [rootOut, List.cons_append] at hA
      cases hA with
      | comment h =>
        obtain ⟨A1, A2, rfl, h1, h2⟩ := ARel.split _ _ h
        rw [ARel.eq_of_noElems h2 rfl]
        obtain ⟨kids, log, k1, k2, k3⟩ :=
          claimItems_all items A1 (.comment M.close :: rest) h1 hi ht.1 (by simp [startsClose])
        refine ⟨.comment (M.opening .each) :: kids ++ [.comment M.close], .claim :: log ++ [.claim],
          ?_, ?_, ?_⟩
        · simp [claimNode, k1]
        · simpa [stripList_append, stripList, stripNode, Inst.view, Inst.viewL] using k2
        · simp [k3, HAction.adoptingOrAttr, HAction.adopting]
    · simp only [ite_true, List.isEmpty_iff] at hfe
      subst hfe
      simp only [srvOf, ite_true, dStripL_blk1] at hA
      obtain ⟨A1, rfl, h1⟩ := arel_blk1 M hM hA
      simp only [claimNode, ite_true, Inst.view, Inst.viewL, List.nil_append, List.cons_append,
        List.append_assoc]
      exact block_all M hM _ fb _ A1 rest (claimList_all fb A1 _ h1 hf ht.2 rfl)
  | .item _ c, A, rest, hA, he, ht, hn => by
    simp only [Inst.eok] at he
    simp only [Inst.tsep] at ht
    simp only [srvOf] at hA
    simp only [claimNode, Inst.view]
    exact claimList_all c A rest hA he ht (hn rfl)
  | .key _ c, A, rest, hA, he, ht, _ => by
    simp only [Inst.eok] at he
    simp only [Inst.tsep] at ht
    simp only [srvOf, dStripL_blk1] at hA
    obtain ⟨A1, rfl, h1⟩ := arel_blk1 M hM hA
    simp only [claimNode, Inst.view, List.cons_append, List.append_assoc, List.nil_append]
    exact block_all M hM _ c _ A1 rest (claimList_all c A1 _ h1 he ht rfl)
  | .await _ c, A, rest, hA, he, ht, _ => by
    simp only [Inst.eok] at he
    simp only [Inst.tsep] at ht
    simp only [srvOf, dStripL_blk1] at hA
    obtain ⟨A1, rfl, h1⟩ := arel_blk1 M hM hA
    simp only [claimNode, Inst.view, List.cons_append, List.append_assoc, List.nil_append]
    exact block_all M hM _ c _ A1 rest (claimList_all c A1 _ h1 he ht rfl)
  | .call _ c, A, rest, hA, he, ht, _ => by
    simp only [Inst.eok] at he
    simp only [Inst.tsep] at ht
    simp only [srvOf, dStripL_blk1] at hA
    obtain ⟨A1, rfl, h1⟩ := arel_blk1 M hM hA
    simp only [claimNode, Inst.view, List.cons_append, List.append_assoc, List.nil_append]
    exact block_all M hM _ c _ A1 rest (claimList_all c A1 _ h1 he ht rfl)
  | .comp c, A, rest, hA, he, ht, _ => by
    simp only [Inst.eok] at he
    simp only [Inst.tsep] at ht
    simp only [srvOf, dStripL_blk1] at hA
    obtain ⟨A1, rfl, h1⟩ := arel_blk1 M hM hA
    simp only [claimNode, Inst.view, List.cons_append, List.append_assoc, List.nil_append]
    exact block_all M hM _ c _ A1 rest (claimList_all c A1 _ h1 he ht rfl)
  | .dyn _ c, A, rest, hA, he, ht, _ => by
    simp only [Inst.eok] at he
    simp only [Inst.tsep] at ht
    simp only [srvOf, dStripL_blk1] at hA
    obtain ⟨A1, rfl, h1⟩ := arel_blk1 M hM hA
    simp only [claimNode, Inst.view, List.cons_append, List.append_assoc, List.nil_append]
    exact block_all M hM _ c _ A1 rest (claimList_all c A1 _ h1 he ht rfl)
  | .boundary _ c, A, rest, hA, he, ht, _ => by
    simp only [Inst.eok] at he
    simp only [Inst.tsep] at ht
    simp only [srvOf, dStripL_blk1] at hA
    obtain ⟨A1, rfl, h1⟩ := arel_blk1 M hM hA
    simp only [claimNode, Inst.view, List.cons_append, List.append_assoc, List.nil_append]
    exact block_all M hM _ c _ A1 rest (claimList_all c A1 _ h1 he ht rfl)

theorem claimItems_all : ∀ (xs : List (Inst V)) (A rest : List (DNode (Lis V))),
    ARel AnyAttrs A (dStripL (srvItems M xs)) → Inst.eokL xs = true → Inst.tsepI M xs = true →
    startsClose M rest = true →
    AdoptsA (claimItems M xs (A ++ rest)) rest A (dStripL (domOfL (Inst.viewL xs)))
  | [], A, rest, hA, _, _, hc => by
    cases hA
    exact ⟨[], [], by simp [claimItems, hc], .nil, rfl⟩
  | x :: xs, A, rest, hA, he, ht, hc => by
    simp only [Inst.eokL, Bool.and_eq_true] at he
    simp only [Inst.tsepI, Bool.and_eq_true] at ht
    have e : dStripL (srvItems M (x :: xs) : List (DNode (Lis V))) =
        dStripL (srvOf M x) ++ (.comment M.sep :: dStripL (srvItems M xs)) := by
      simp [srvItems, dStripL_append, dStripL, dStrip]
    rw [e] at hA
    obtain ⟨A1, A2, rfl, h1, h2⟩ := ARel.split _ _ hA
    cases h2 with
    | @comment _ A3 _ h3 =>
      have hsc : startsClose M (A1 ++ (.comment M.sep :: (A3 ++ rest))) = false := by
        rw [ARel.startsClose M h1]
        exact startsClose_srv M hM x _ (by simp [startsClose, hM.sep_ne_close])
      obtain ⟨a, l1, k1, ks1, ka1⟩ :=
        claimNode_all x A1 (.comment M.sep :: (A3 ++ rest)) h1 he.1 ht.1 (fun _ => rfl)
      obtain ⟨b, l2, k2, ks2, ka2⟩ := claimItems_all xs A3 rest h3 he.2 ht.2 hc
      refine ⟨a ++ .comment M.sep :: b, l1 ++ .claim :: l2, ?_, ?_, ?_⟩
      · simp only [List.append_assoc, List.cons_append]
        simp only [claimItems, hsc, Bool.false_eq_true, ite_false, k1, ite_true, k2]
      · simpa [stripList_append, stripList, stripNode, Inst.viewL, domOfL_append,
          dStripL_append] using ARel3.append ks1 ks2
      · simp [ka1, ka2, HAction.adoptingOrAttr, HAction.adopting]

theorem claimList_all : ∀ (xs : List (Inst V)) (A rest : List (DNode (Lis V))),
    ARel AnyAttrs A (dStripL (srvOfL M xs)) → Inst.eokL xs = true → Inst.tsepL M xs = true →
    headIsText rest = false →
    AdoptsA (claimList M xs (A ++ rest)) rest A (dStripL (domOfL (Inst.viewL xs)))
  | [], A, rest, hA, _, _, _ => by
    cases hA
    exact ⟨[], [], rfl, .nil, rfl⟩
  | x :: xs, A, rest, hA, he, ht, hr => by
    simp only [Inst.eokL, Bool.and_eq_true] at he
    simp only [Inst.tsepL, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at ht
    obtain ⟨⟨htx, htxs⟩, hsep⟩ := ht
    simp only [srvOfL, dStripL_append] at hA
    obtain ⟨A1, A2, rfl, h1, h2⟩ := ARel.split _ _ hA
    obtain ⟨b, l2, k2, ks2, ka2⟩ := claimList_all xs A2 rest h2 he.2 htxs hr
    obtain ⟨a, l1, k1, ks1, ka1⟩ := claimNode_all x A1 (A2 ++ rest) h1 he.1 htx
      (fun hn => by
        rw [ARel.headIsText_append h2]
        rcases hsep with h | h
        · rw [hn] at h; cases h
        · exact headIsText_append h hr)
    refine ⟨a ++ b, l1 ++ l2, ?_, ?_, ?_⟩
    · simp only [List.append_assoc, claimList, k1, k2]
    · simpa [stripList_append, Inst.viewL, domOfL_append, dStripL_append] using ARel3.append ks1 ks2
    · simp [ka1, ka2]
end

/-- Claiming head content whose server output has any attributes (svelte-head.hydrate,
    sec-annex-d-ssr-full-attrs). -/
theorem claimHeads_all : ∀ (hs : List (List (Inst V))) (pre H rest : List (DNode (Lis V))),
    findHead M pre = none →
    ARel AnyAttrs H (hs.flatMap (fun c => blk1 M .head (dStripL (srvOfL M c)))) →
    (∀ c ∈ hs, Inst.eokL c = true ∧ Inst.tsepL M c = true) →
    ∃ out log, claimHeads M hs (pre ++ H ++ rest) = .ok (out, [], log) ∧
      ARel3 RepairedFrom (stripList out) (stripList (pre ++ H ++ rest))
        (stripList pre ++ hs.flatMap (fun c => dStripL (domOfL (Inst.viewL c))) ++ stripList rest) ∧
      log.all HAction.adoptingOrAttr = true
  | [], pre, H, rest, _, hH, _ => by
    cases hH
    exact ⟨pre ++ rest, [], by simp [claimHeads], by
      simpa [stripList_append] using ARel3.refl repairedFrom_refl (stripList pre ++ stripList rest), rfl⟩
  | c :: cs, pre, H, rest, hpre, hH, h => by
    have hc := h c (List.mem_cons_self ..)
    simp only [List.flatMap_cons] at hH
    obtain ⟨H1, H2, rfl, k1, k2⟩ := ARel.split _ _ hH
    obtain ⟨A1, rfl, ka⟩ := arel_blk1 M hM k1
    obtain ⟨a, l1, h1, hs1, ha1⟩ := block_all M hM .head c (freshOf c) A1 (H2 ++ rest)
      (claimList_all M hM c A1 _ ka hc.1 hc.2 rfl)
    obtain ⟨b, l2, h2, hs2, ha2⟩ := claimHeads_all cs [] H2 rest rfl k2
      (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [List.nil_append] at h2
    have e2 : pre ++ (.comment (M.opening .head) :: (A1 ++ [.comment M.sep, .comment M.close]) ++ H2) ++
        rest = pre ++ .comment (M.opening .head) :: (A1 ++ (.comment M.sep :: .comment M.close ::
          (H2 ++ rest))) := by simp
    refine ⟨pre ++ a ++ b, l1 ++ l2, ?_, ?_, ?_⟩
    · rw [e2]
      simp only [claimHeads, findHead_append M _ pre hpre, h1, h2]
    · have := ARel3.append (ARel3.append (ARel3.refl repairedFrom_refl (stripList pre)) hs1) hs2
      simpa [stripList_append, stripList, stripNode, blk1, List.flatMap_cons, List.append_assoc] using this
    · simp [ha1, ha2]

end claimAll2

/-! ## The theorems -/

section main
variable (P : Prog) (S : SCtx V) (M : Markers) (hM : M.OK)
include hM

/-- **Hydration of the server output of any fragment** (api.hydrate.adopt,
    hydrate.attribute.repair, attr.runtime.hydration-src, svelte-head.hydrate; sec-annex-d-ssr-full-attrs):
    when the target contains, between nodes without a root marker before it and any nodes after
    it, body nodes that are the server output of an instance up to attributes, and the head
    contains head nodes that are its head output up to attributes, `hydrate` succeeds with that
    instance; every action adopts a node or repairs an attribute; and without markers the target
    is the surrounding nodes around the client's DOM, and the head the surrounding head nodes
    around the content of `svelte:head`, each element with the attributes that `repairAttrs` gives
    from its server attributes and the client's. -/
theorem hydrate_ssr_all (g n : Nat) (sc : Scope V) (ns : List RNode) (is : List (Inst V))
    (A H before after headBefore headAfter : List (DNode (Lis V))) (recover : Bool)
    (h : mount P S.srv g n [] sc ns = .ok is) (ht : Inst.tsepL M is = true)
    (hA : ARel AnyAttrs A (dStripL (srvOfL M is))) (hH : ARel AnyAttrs H (dHeadL M (srvOfL M is)))
    (hb : findStart M before = none) (hhb : findHead M headBefore = none) :
    ∃ body head log,
      hydrate P S M g n sc ns (before ++ rootOut M .root A ++ after)
        (headBefore ++ H ++ headAfter) recover = .hydrated is body head log ∧
      ARel3 RepairedFrom (stripList body) (stripList (before ++ rootOut M .root A ++ after))
        (stripList before ++ dStripL (domOfL (Inst.viewL is)) ++ stripList after) ∧
      ARel3 RepairedFrom (stripList head) (stripList (headBefore ++ H ++ headAfter))
        (stripList headBefore ++ domOfL (headL (Inst.viewL is)) ++ stripList headAfter) ∧
      log.all HAction.adoptingOrAttr = true := by
  have he := mount_eok P S.srv g n [] sc ns is h
  obtain ⟨kids, l1, h1, hs1, ha1⟩ :=
    claimList_all M hM is A (.comment M.close :: after) hA he ht rfl
  have hok := headsL_ok M is (fun x hx => ⟨eokL_mem is he x hx, tsepL_mem M is ht x hx⟩)
  have hhead : dHeadL M (srvOfL M is : List (DNode (Lis V))) =
      (Inst.headsL is).flatMap (fun c => blk1 M .head (dStripL (srvOfL M c))) := by
    rw [dHeadL]
    show ((dSpecialsL (srvOfL M is : List (DNode (Lis V)))).filter isHeadD).flatMap _ = _
    rw [headsL_srv M is he, List.flatMap_map]
  rw [hhead] at hH
  obtain ⟨hd, l2, h2, hs2, ha2⟩ := claimHeads_all M hM (Inst.headsL is) headBefore H headAfter hhb hH hok
  have et : before ++ rootOut M .root A ++ after =
      before ++ .comment (M.opening .root) :: (A ++ .comment M.close :: after) := by
    simp [rootOut]
  refine ⟨before ++ .comment (M.opening .root) :: kids ++ .comment M.close :: after,
    hd ++ [], l1 ++ l2, ?_, ?_, ?_, ?_⟩
  · rw [et]
    simp only [hydrate, findStart_append M _ before hb, h, h1, h2, ite_true]
  · have := ARel3.append (ARel3.append (ARel3.refl repairedFrom_refl (stripList before)) hs1)
      (ARel3.refl repairedFrom_refl (stripList after))
    simpa [stripList_append, stripList, stripNode, rootOut] using this
  · rw [List.append_nil]
    have eh : (Inst.headsL is).flatMap (fun c => dStripL (domOfL (Inst.viewL c))) =
        domOfL (headL (Inst.viewL is)) := by
      rw [headL]
      show _ = domOfL (((Tree.specialsL (Inst.viewL is)).filter isHeadT).flatMap _)
      have e : ((Tree.specialsL (Inst.viewL is)).filter isHeadT).flatMap
          (fun x => Tree.stripL x.2.2) =
          (((Tree.specialsL (Inst.viewL is)).filter isHeadT).map (fun y => y.2.2)).flatMap
            Tree.stripL := by rw [List.flatMap_map]
      rw [e, headsL_view is he, List.flatMap_map, domOfL_flatMap]
      simp only [strip_domL]
    rw [← eh]
    exact hs2
  · simp [ha1, ha2]

/-- The body of `hydrate_ssr_all` (sec-annex-d-ssr-full-attrs, sec-annex-d-ssr-full-update): the
    hydrated target is the nodes before the root, its markers around the hydrated nodes `kids`,
    and the nodes after it; `kids` without markers is related by `ARel3` to the server nodes and
    the client's DOM. -/
theorem hydrate_ssr_kids (g n : Nat) (sc : Scope V) (ns : List RNode) (is : List (Inst V))
    (A H before after headBefore headAfter : List (DNode (Lis V))) (recover : Bool)
    (h : mount P S.srv g n [] sc ns = .ok is) (ht : Inst.tsepL M is = true)
    (hA : ARel AnyAttrs A (dStripL (srvOfL M is))) (hH : ARel AnyAttrs H (dHeadL M (srvOfL M is)))
    (hb : findStart M before = none) (hhb : findHead M headBefore = none) :
    ∃ kids head log,
      hydrate P S M g n sc ns (before ++ rootOut M .root A ++ after)
        (headBefore ++ H ++ headAfter) recover =
        .hydrated is (before ++ .comment (M.opening .root) :: kids ++ .comment M.close :: after) head log ∧
      ARel3 RepairedFrom (stripList kids) (stripList A) (dStripL (domOfL (Inst.viewL is))) := by
  have he := mount_eok P S.srv g n [] sc ns is h
  obtain ⟨kids, l1, h1, hs1, -⟩ :=
    claimList_all M hM is A (.comment M.close :: after) hA he ht rfl
  have hok := headsL_ok M is (fun x hx => ⟨eokL_mem is he x hx, tsepL_mem M is ht x hx⟩)
  have hhead : dHeadL M (srvOfL M is : List (DNode (Lis V))) =
      (Inst.headsL is).flatMap (fun c => blk1 M .head (dStripL (srvOfL M c))) := by
    rw [dHeadL]
    show ((dSpecialsL (srvOfL M is : List (DNode (Lis V)))).filter isHeadD).flatMap _ = _
    rw [headsL_srv M is he, List.flatMap_map]
  rw [hhead] at hH
  obtain ⟨hd, l2, h2, -, -⟩ := claimHeads_all M hM (Inst.headsL is) headBefore H headAfter hhb hH hok
  have et : before ++ rootOut M .root A ++ after =
      before ++ .comment (M.opening .root) :: (A ++ .comment M.close :: after) := by
    simp [rootOut]
  refine ⟨kids, hd ++ [], l1 ++ l2, ?_, hs1⟩
  rw [et]
  simp only [hydrate, findStart_append M _ before hb, h, h1, h2, ite_true]

/-- **Server rendering followed by hydration, for any attributes** (api.hydrate.adopt,
    hydrate.attribute.repair, sec-ssr, sec-hydrate; sec-annex-d-ssr-full-attrs): for any fragment
    that the client instantiates in the server's context, without a boundary showing its `failed`
    snippet on either side, whose server output is serializable, server rendering succeeds; the
    browser parses its body back; hydrating it adopts every node and repairs only attributes; and
    the result, without markers, is the client's DOM of `render` (in the target and in the head),
    with each element's attributes repaired from the server's. No admissibility is assumed. -/
theorem ssr_hydrate_all (g n : Nat) (sc : Scope V) (ns : List RNode) (is : List (Inst V))
    (out : List (DNode (Lis V))) (before after headBefore headAfter : List (DNode (Lis V)))
    (recover : Bool)
    (h : mount P S.srv g n [] sc ns = .ok is) (hs : sRender P S M n sc ns = .ok out)
    (hh : Inst.healthyL is = true) (hf : noFailedL M out = true) (ht : Inst.tsepL M is = true)
    (hb : findStart M before = none) (hhb : findHead M headBefore = none)
    (hwf : wfList .html (rootOut M .root (dStripL out)) = true) :
    ∃ bodyNodes headNodes ts, ssrTree P S M n sc ns = .ok (bodyNodes, headNodes) ∧
      render P S.srv n sc ns = .ok ts ∧
      ∃ body head log,
        hydrate P S M g n sc ns (before ++ parseHtml (serList bodyNodes) ++ after)
          (headBefore ++ headNodes ++ headAfter) recover = .hydrated is body head log ∧
        ARel3 RepairedFrom (stripList body) (stripList (before ++ parseHtml (serList bodyNodes) ++ after))
          (stripList before ++ domOfL (Tree.stripL ts) ++ stripList after) ∧
        ARel3 RepairedFrom (stripList head) (stripList (headBefore ++ headNodes ++ headAfter))
          (stripList headBefore ++ domOfL (headL ts) ++ stripList headAfter) ∧
        log.all HAction.adoptingOrAttr = true := by
  have hv := mount_view P S.srv g n [] sc ns
  rw [h] at hv
  cases hr : render P S.srv n sc ns with
  | error e => rw [hr] at hv; cases hv
  | ok ts =>
    rw [hr] at hv
    simp only [Except.map, Except.ok.injEq] at hv
    have hsh := sRender_shape P S M g n [] sc ns is out h hs hh hf
    refine ⟨rootOut M .root (dStripL out), dHeadL M out, ts, by simp only [ssrTree, bind_ok_eq hs]; rfl, rfl, ?_⟩
    rw [parse_serialize _ hwf]
    obtain ⟨body, head, log, h1, h2, h3, h4⟩ :=
      hydrate_ssr_all P S M hM g n sc ns is (dStripL out) (dHeadL M out) before after headBefore
        headAfter recover h ht (ARel.dstrip hsh) (ARel.dHead M hsh) hb hhb
    refine ⟨body, head, log, h1, ?_, ?_, h4⟩
    · rw [← hv, ← strip_domL]; exact h2
    · rw [← hv]; exact h3

end main

end SvelteSSR
