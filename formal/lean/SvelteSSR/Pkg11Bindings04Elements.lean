/-
  Annex D.7 (SvelteSSR), package 11-bindings-04: the markup of a component that consists of one element
  with a binding.

  `page Mk ns tag as ks` is the `body` for an element with the attributes `as` and the content `ks`
  between the hydration markers of the root. The theorems give the attributes and the content for every
  start tag around the directive, spread attributes included:

  * `server_value`, `server_default_value`, `value_as_attribute`: bind.server.value,
    bind.server.default-value, bind.server.spread;
  * `server_flag`: bind.server.spread for `checked` and `open`;
  * `server_group`: bind.server.group, bind.server.spread;
  * `server_textarea`: bind.server.textarea; `server_content`, `server_content_dynamic`:
    bind.server.content;
  * `page_input`, `page_markup`, `page_text`: how the HTML parser reads such a `body`.
-/
import SvelteSSR.Pkg11Bindings04Tree

namespace SvelteSSR.Pkg11Bindings04

open SvelteCore SvelteRender SvelteSSR
open SvelteRender.BindEventsExt (serverNo)

set_option linter.unusedSectionVars false

variable {V : Type}

/-! ## The markup of one element -/

/-- The `body` of a component whose template is one element. -/
def page (Mk : Markers) (ns : Ns) (tag : String) (as : List (Str × Str)) (ks : List (DNode Unit)) : Str :=
  serList (rootOut Mk .root [.element ns tag.toList as [] ks])

/-- The `body` of a component whose template is one element with content, from the markup of its content. -/
def wrap (Mk : Markers) (tag : String) (as : List (Str × Str)) (inner : Str) : Str :=
  "<!--".toList ++ Mk.opening .root ++ "-->".toList ++
    '<' :: tag.toList ++ serAttrs as ++ ['>'] ++ inner ++ '<' :: '/' :: tag.toList ++ ['>'] ++
      "<!--".toList ++ Mk.close ++ "-->".toList

/-- The markup of an element that is neither void, nor a raw text element, nor `pre`: its content stands
    between its tags as it is serialized. -/
theorem page_markup (Mk : Markers) (tag : String) (as : List (Str × Str)) (ks : List (DNode Unit))
    (h1 : isVoid tag.toList = false) (h2 : isRaw tag.toList = false) (h3 : tag.toList ≠ preName) :
    page Mk .html tag as ks = wrap Mk tag as (serList ks) := by
  simp [page, wrap, rootOut, serList, serNode, voidIn, rawIn, h1, h2, h3, preLF]

/-- Escaped text and markup as the content of an element. -/
theorem serList_content (s : String) (esc : Bool) :
    serList (L := Unit) (contentNodes (s, esc)) = if esc then escText s.toList else s.toList := by
  simp only [contentNodes]
  by_cases h : s = ""
  · subst h; cases esc <;> simp [serList, escText]
  · cases esc <;> simp [h, serList, serNode]

/-- **An `input` is read back with its attributes** (sec-annex-d-ssr-parse): the HTML parser makes of the
    `body` one `input` element with exactly the attributes `as`. -/
theorem page_input (Mk : Markers) (hM : Mk.OK) (as : List (Str × Str)) (ha : attrsOK as = true)
    (ks : List (DNode Unit)) :
    normList (L' := Unit) (parseHtml (L := Unit) (page Mk .html "input" as ks)) =
      [.element .html "input".toList as [] []] := by
  have h0 : page Mk .html "input" as ks = page Mk .html "input" as [] := by
    have : isVoid ['i', 'n', 'p', 'u', 't'] = true := by decide
    simp [page, rootOut, serList, serNode, voidIn, this]
  rw [h0]
  have : wfList .html (rootOut Mk .root [(DNode.element .html "input".toList as [] [] : DNode Unit)]) = true := by
    have h1 : elemOK .html .html "input".toList = true := by decide
    have h2 : voidIn .html "input".toList = true := by decide
    simp only [rootOut, wfList, wfNode, List.cons_append, List.nil_append, hM.opening_ok, hM.close_ok,
      h1, h2, attrsOKIn, ha, DNode.isText, headIsText]
    simp [nsAttrOK]
  rw [page, parse_serialize _ this]
  simp [rootOut, normList, normNode]

/-- **Text content is read back as one text** (sec-annex-d-ssr-parse): for an element that the parser
    model admits, the content is the text `s` with nothing of it read as markup. -/
theorem page_text (Mk : Markers) (hM : Mk.OK) (tag : String) (as : List (Str × Str))
    (ha : attrsOK as = true) (hn : safeName tag.toList = true) (hv : isVoid tag.toList = false)
    (hr : isRaw tag.toList = false) (s : String) (hs : noNul s.toList = true) :
    normList (L' := Unit) (parseHtml (L := Unit) (page Mk .html tag as (contentNodes (s, true)))) =
      [.element .html tag.toList as [] (contentNodes (s, true))] := by
  have : wfList .html (rootOut Mk .root
      [(DNode.element .html tag.toList as [] (contentNodes (s, true)) : DNode Unit)]) = true := by
    by_cases h : s = ""
    · simp [rootOut, wfList, wfNode, hM.opening_ok, hM.close_ok, elemOK, attrsOKIn, ha, hn, hv, hr, voidIn,
        rawIn, contentNodes, h, DNode.isText, headIsText, nsAttrOK]
    · have hs' : s.toList.isEmpty = false := by
        simpa using fun hh : s.toList = [] => h (by simpa using hh)
      simp [rootOut, wfList, wfNode, hM.opening_ok, hM.close_ok, elemOK, attrsOKIn, ha, hn, hv, hr, voidIn,
        rawIn, contentNodes, h, hs, DNode.isText, headIsText, nsAttrOK]
  rw [page, parse_serialize _ this]
  by_cases h : s = ""
  · simp [rootOut, normList, normNode, contentNodes, h]
  · simp [rootOut, normList, normNode, contentNodes, h]

/-- What an element shows: the content that replaces its children, or its children, rendered in the scope
    of its fragment. -/
def Shows (P : BProg) (S : BCtx V) (Mk : Markers) (n : Nat) (sel : Option (Sel V)) (sc : Scope V)
    (cs : List BNode) (c : Option (String × Bool)) (ks : List (DNode Unit)) : Prop :=
  match c with
  | some c => ks = contentNodes c
  | none => ∃ s l l', bFragScope S sc cs = .ok s ∧ bList P S Mk (bRender P S Mk n) sel s cs l = (.ok ks, l')

theorem dStripL_content (c : String × Bool) :
    dStripL (contentNodes c : List (DNode Unit)) = contentNodes c := by
  simp only [contentNodes]
  split
  · rfl
  · split <;> simp [dStripL, dStrip]

/-- **A component that is one element**: its start tag, and its `body`. -/
theorem page_ok {P : BProg} {S : BCtx V} {Mk : Markers} {n : Nat} {sc : Scope V} {ns : Ns} {tag : String}
    {items : List BItem} {cs : List BNode} {body head : Str} {l l' : Calls V}
    (ht : dSpecial tag.toList = false) (ho : tag ≠ "option")
    (h : bssr P S Mk (n + 1) sc [.element ns tag items cs] l = (.ok (body, head), l')) :
    ∃ t l1 ks, startTag S ns tag false items sc l = (.ok t, l1) ∧
      Shows P S Mk n (childSel S tag t none) sc cs (contentOf tag cs.isEmpty t) ks ∧
      body = page Mk ns tag (dAttrs (dataOf tag t)) (dStripL ks) := by
  simp only [bssr] at h
  obtain ⟨out, l1, h1, h2⟩ := M.bind_ok h
  have h2 := (M.pure_ok h2).1
  simp only [bRender] at h1
  obtain ⟨s, l2, h3, h4⟩ := M.bind_ok h1
  have hs : s = sc := by
    have := (M.liftR_ok h3).1
    simp only [bFragScope, List.map_cons, List.map_nil, declOf, fragScope, constBinds] at this
    exact (E.pure_ok this).symm
  subst hs
  cases (M.liftR_ok h3).2
  simp only [bList] at h4
  obtain ⟨a, l3, h5, h6⟩ := M.bind_ok h4
  obtain ⟨b, l4, h7, h8⟩ := M.bind_ok h6
  cases (M.pure_ok h7).1
  have h8 := (M.pure_ok h8).1
  simp only [bNode] at h5
  obtain ⟨t, l5, h9, h10⟩ := M.bind_ok h5
  refine ⟨t, l5, ?_⟩
  have fin : ∀ ks m, (do
      let on ← liftR (if tag = "option" then optionOn S s none t cs else pure false)
      pure [DNode.element ns tag.toList (dAttrs (addSelected on (dataOf tag t))) [] ks] :
        M V (List (DNode Unit))) m = (.ok a, l3) →
      body = page Mk ns tag (dAttrs (dataOf tag t)) (dStripL ks) := by
    intro ks m hk
    obtain ⟨on, m1, k1, k2⟩ := M.bind_ok hk
    have k1 := (M.liftR_ok k1).1
    rw [ite_eq_right ho] at k1
    cases E.pure_ok k1
    have k2 := (M.pure_ok k2).1
    simp only [Prod.mk.injEq] at h2
    rw [← h2.1, ← h8, ← k2]
    simp [page, addSelected, dStripL, dStrip, ht]
  cases hc : contentOf tag cs.isEmpty t with
  | some c =>
    rw [hc] at h10
    obtain ⟨ks, m, k1, k2⟩ := M.bind_ok h10
    cases (M.pure_ok k1).1
    exact ⟨_, h9, rfl, fin _ _ k2⟩
  | none =>
    rw [hc] at h10
    obtain ⟨s1, m, k1, k2⟩ := M.bind_ok h10
    obtain ⟨ks, m1, k3, k4⟩ := M.bind_ok k2
    exact ⟨ks, h9, ⟨s1, m, m1, (M.liftR_ok k1).1, k3⟩, fin _ _ k4⟩

/-! ## What a binding gives -/

theorem keyOf_facts : keyOf .html "value" = "value" ∧ keyOf .html "checked" = "checked" := by
  decide +kernel

/-- A binding that is rendered as an attribute. -/
theorem bindStep_attr {S : BCtx V} (hS : S.Lawful) {ns : Ns} {tag : String} {items : List BItem}
    {sc : Scope V} {acc acc' : Start V} {name : String} {b : BExpr} {l l' : Calls V}
    (hc : contributes tag name items = true) (hg : name ≠ "group") (hn : isContent tag name = false)
    (h : bindStep S ns tag items sc acc name b l = (.ok acc', l')) :
    ∃ sv e, ServerValue S sc b sv ∧
      mkEntry S ns tag (keyOf ns name) true sv
        (if isBooleanAttr (keyOf ns name) && S.string? sv == some "" then S.undefined else sv) = .ok e ∧
      findE (keyOf ns name) acc'.entries = some e ∧ e.bound = true := by
  simp only [contributes, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not,
    Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hc
  simp only [isContent, Bool.or_eq_false_iff, beq_eq_false_iff_ne, Bool.and_eq_false_iff] at hn
  simp only [bindStep] at h
  rw [ite_eq_right hc.1.1, ite_eq_right (by
    rintro ⟨e1, e2, e3⟩; rcases hc.1.2 with (c2 | c2) | c2
    · exact c2 e1
    · exact c2 e2
    · exact c2 e3), ite_eq_right hg] at h
  obtain ⟨sv, l1, h1, h⟩ := M.bind_ok h
  rw [ite_eq_right (by
    rintro (e | e | ⟨e1, e2⟩)
    · exact hn.1.1.1 e
    · exact hn.1.1.2 e
    · rcases hn.2 with c | c
      · exact c e1
      · exact c e2), ite_eq_right hn.1.2] at h
  obtain ⟨e, l2, h2, h⟩ := M.bind_ok h
  have h := (M.pure_ok h).1
  have h2 := (M.liftR_ok h2).1
  obtain ⟨k1, _, _, k4, _⟩ := mkEntry_ok h2 (blank_nullish hS)
  refine ⟨sv, e, ⟨l, l1, h1⟩, h2, ?_, k4⟩
  rw [← h, ← k1]; exact findE_set_bound e _ k4

theorem notBool_value : isBooleanAttr "value" = false := by decide

/-- SerializeAttribute of a `value` attribute: omitted for undefined and null, else ToString. -/
theorem serialize_value {S : BCtx V} {v : V} {o : Option String}
    (h : serializeAttr S.toSCtx false "value" v = .ok o) :
    (S.nullish v = true → o = none) ∧ (S.nullish v = false → ∃ s, S.text v = .ok s ∧ o = some s) := by
  refine ⟨serializeAttr_nul h, fun hn => ?_⟩
  simp only [serializeAttr, hn, Bool.false_eq_true, ite_false, Bool.false_or] at h
  have h1 : ("value" == "hidden") = false := by decide
  have h2 : ("value" == "translate") = false := by decide
  simp only [h1, h2, Bool.false_and, Bool.false_eq_true, ite_false] at h
  obtain ⟨s, hs, h⟩ := E.bind_ok h
  exact ⟨s, hs, (E.pure_ok h).symm⟩

/-- The entry of `bind:value` on an `input`. -/
theorem input_value_entry {S : BCtx V} (hS : S.Lawful) {b : BExpr} {pre post : List BItem} {sc : Scope V}
    {t : Start V} {l l' : Calls V}
    (hf : staticText "type" (pre ++ .bind "value" b :: post) ≠ some "file") (hp : NoBind .html "value" post)
    (h : startTag S .html "input" false (pre ++ .bind "value" b :: post) sc l = (.ok t, l')) :
    ∃ sv e, ServerValue S sc b sv ∧ findE "value" t.entries = some e ∧ e.nul = S.nullish sv ∧
      serializeAttr S.toSCtx false "value" sv = .ok e.out := by
  obtain ⟨acc, acc', l1, l2, h1, h2⟩ := bound_stays hS h hp
  have hc : contributes "input" "value" (pre ++ .bind "value" b :: post) = true := by
    have : "value" ∉ serverNo := by decide
    simp [contributes, this, hf]
  obtain ⟨sv, e, h3, h4, h5, h6⟩ := bindStep_attr hS hc (by decide) (by decide) h1
  rw [keyOf_facts.1] at h4 h5
  simp only [notBool_value, Bool.false_and, Bool.false_eq_true, ite_false] at h4
  obtain ⟨_, _, k3, _, _, k6⟩ := mkEntry_ok h4 id
  refine ⟨sv, e, h3, h2 e h6 h5, k3, ?_⟩
  have e1 : noAttr "input" "value" = false := by decide
  have e2 : outName "input" "value" = "value" := by decide
  simpa [entryOut, e1, e2, notBool_value, isHtml] using k6

/-- The value of an attribute of the element in the markup. -/
def attrIs (as : List (Str × Str)) (nm : String) (v : Option String) : Prop :=
  as.lookup nm.toList = v.map String.toList

theorem not_special : dSpecial "input".toList = false ∧ dSpecial "textarea".toList = false ∧
    dSpecial "select".toList = false := by decide

/-- **`bind:value` on an `input`** (bind.server.value, bind.server.spread, bind.server.function): the
    server renders the `value` attribute with ToString of the server value, unless that is undefined or
    null; then there is no `value` attribute, if no `defaultValue` is given. This holds for any other
    items before and after the directive, also spread attributes whose objects have a `value` property;
    the server value is the value of the expression or what the getter returns (`serverValue_place`,
    `serverValue_fn`). The element is not a file input (`server_file_value`), and no other binding gives
    its `value` (bind.early.duplicate). By `page_input` the HTML parser reads exactly the attributes
    `as`. -/
theorem server_value {P : BProg} {S : BCtx V} (hS : S.Lawful) {Mk : Markers} {n : Nat} {sc : Scope V}
    {b : BExpr} {pre post : List BItem} {cs : List BNode} {body head : Str} {l l' : Calls V}
    (hf : staticText "type" (pre ++ .bind "value" b :: post) ≠ some "file") (hp : NoBind .html "value" post)
    (h : bssr P S Mk (n + 1) sc [.element .html "input" (pre ++ .bind "value" b :: post) cs] l =
      (.ok (body, head), l')) :
    ∃ sv as ks, ServerValue S sc b sv ∧ body = page Mk .html "input" as ks ∧
      (S.nullish sv = false → ∃ s, S.text sv = .ok s ∧ attrIs as "value" (some s)) ∧
      (S.nullish sv = true → NoKey S .html sc "defaultvalue" (pre ++ .bind "value" b :: post) →
        attrIs as "value" none) := by
  obtain ⟨t, l1, ks, h1, _, h3⟩ := page_ok not_special.1 (by decide) h
  obtain ⟨sv, e, k1, k2, k3, k4⟩ := input_value_entry hS hf hp h1
  refine ⟨sv, _, _, k1, h3, ?_, ?_⟩ <;> intro hn <;>
    simp only [attrIs, lookup_dAttrs _ "value" (by decide) (by decide), lookup_value (startTag_good hS h1), k2,
      k3, hn, ite_true, Bool.false_eq_true, ite_false]
  · obtain ⟨s, hs, ho⟩ := (serialize_value k4).2 hn
    exact ⟨s, hs, by rw [ho]⟩
  · intro hk
    have : findE "defaultvalue" t.entries = none := by
      rw [(steps_adds hS _ h1).1.same]
      · rfl
      · rintro x ⟨i, hi, ha⟩ hx; rw [hx] at ha; exact hk i hi _ ha
    rw [this]; rfl

/-- **`bind:value` and `defaultValue`** (bind.server.default-value, bind.server.spread): an `input` with
    `bind:value` and a `defaultValue` attribute (`d`, in any case of its letters, at any place `pre'`,
    `post'` of the same start tag). If the server value is undefined or null, the `value` attribute is
    ToString of the default (none if that is nullish too); otherwise it is ToString of the server value,
    and the default is not rendered. -/
theorem server_default_value {P : BProg} {S : BCtx V} (hS : S.Lawful) {Mk : Markers} {n : Nat}
    {sc : Scope V} {b : BExpr} {d : String} {a : AVal} {pre post pre' post' : List BItem} {cs : List BNode}
    {body head : Str} {l l' : Calls V}
    (hf : staticText "type" (pre ++ .bind "value" b :: post) ≠ some "file") (hp : NoBind .html "value" post)
    (hd : d.toLower = "defaultvalue")
    (hi : pre ++ .bind "value" b :: post = pre' ++ .plain (.attr d a) :: post')
    (hk1 : NoKey S .html sc "defaultvalue" pre') (hk2 : NoKey S .html sc "defaultvalue" post')
    (h : bssr P S Mk (n + 1) sc [.element .html "input" (pre ++ .bind "value" b :: post) cs] l =
      (.ok (body, head), l')) :
    ∃ sv dv as ks, ServerValue S sc b sv ∧ attrValue S.srv sc a = .ok dv ∧ body = page Mk .html "input" as ks ∧
      (S.nullish sv = false → ∃ s, S.text sv = .ok s ∧ attrIs as "value" (some s)) ∧
      (S.nullish sv = true → S.nullish dv = false → ∃ s, S.text dv = .ok s ∧ attrIs as "value" (some s)) ∧
      (S.nullish sv = true → S.nullish dv = true → attrIs as "value" none) := by
  obtain ⟨t, l1, ks, h1, _, h3⟩ := page_ok not_special.1 (by decide) h
  obtain ⟨sv, e, k1, k2, k3, k4⟩ := input_value_entry hS hf hp h1
  have hkey : keyOf .html d = "defaultvalue" := hd
  have h1' := h1
  rw [hi] at h1'
  obtain ⟨dv, w', e', m1, m2, m3, m4⟩ := entry_stays hS h1' (hkey ▸ hk1) (hkey ▸ hk2)
  rw [hkey] at m2 m3 m4
  have hw : w' = dv := by
    rcases m2 with m2 | ⟨_, _, m2 | m2⟩
    · exact m2
    · exfalso
      have key : ∀ x ∈ booleanAttrNames, x.toLower ≠ "defaultvalue" := by decide +kernel
      exact key d (by simpa [isBooleanAttr] using m2) hd
    · exact absurd m2 (by decide)
  subst hw
  obtain ⟨_, _, _, _, _, q⟩ := mkEntry_ok m3 id
  have q : serializeAttr S.toSCtx false "value" w' = .ok e'.out := by
    have e1 : noAttr "input" "defaultvalue" = false := by decide
    have e2 : outName "input" "defaultvalue" = "value" := by decide
    simpa [entryOut, e1, e2, notBool_value, isHtml] using q
  refine ⟨sv, w', _, _, k1, m1, h3, ?_, ?_, ?_⟩ <;> intro hn <;>
    simp only [attrIs, lookup_dAttrs _ "value" (by decide) (by decide), lookup_value (startTag_good hS h1), k2,
      k3, hn, ite_true, Bool.false_eq_true, ite_false, m4, Option.bind_some]
  · obtain ⟨s, hs, ho⟩ := (serialize_value k4).2 hn
    exact ⟨s, hs, by rw [ho]⟩
  · intro hdv
    obtain ⟨s, hs, ho⟩ := (serialize_value q).2 hdv
    exact ⟨s, hs, by rw [ho]⟩
  · intro hdv; rw [(serialize_value q).1 hdv]

/-- **As a `value` attribute would be** (bind.server.value): an `input` with `bind:value={e}` and the same
    `input` with the attribute `value={e}` in its place have the same `value` attribute in the markup, if
    nothing else gives the element a `value` or a `defaultValue`. -/
theorem value_as_attribute {P : BProg} {S : BCtx V} (hS : S.Lawful) {Mk : Markers} {n : Nat}
    {sc : Scope V} {e : Js} {pre post : List BItem} {cs : List BNode} {body head body' head' : Str}
    {l l' m m' : Calls V}
    (hf : staticText "type" (pre ++ .bind "value" (.place e) :: post) ≠ some "file")
    (hv : NoKey S .html sc "value" pre ∧ NoKey S .html sc "value" post)
    (hd : NoKey S .html sc "defaultvalue" pre ∧ NoKey S .html sc "defaultvalue" post)
    (h : bssr P S Mk (n + 1) sc [.element .html "input" (pre ++ .bind "value" (.place e) :: post) cs] l =
      (.ok (body, head), l'))
    (h' : bssr P S Mk (n + 1) sc [.element .html "input" (pre ++ .plain (.attr "value" (.expr e)) :: post) cs] m =
      (.ok (body', head'), m')) :
    ∃ as as' ks ks', body = page Mk .html "input" as ks ∧ body' = page Mk .html "input" as' ks' ∧
      as.lookup "value".toList = as'.lookup "value".toList := by
  have hnb : NoBind .html "value" post := fun name b hb hk => hv.2 _ hb true ⟨hk.symm, rfl⟩
  have hd1 : NoKey S .html sc "defaultvalue" (pre ++ .bind "value" (.place e) :: post) := by
    intro i hi x ha
    rcases List.mem_append.mp hi with hi | hi
    · exact hd.1 i hi x ha
    · rcases List.mem_cons.mp hi with rfl | hi
      · exact absurd ha.1 (by decide +kernel)
      · exact hd.2 i hi x ha
  obtain ⟨sv, as, ks, h1, h2, h3, h4⟩ := server_value hS hf hnb h
  obtain ⟨t, l1, ks', k1, _, k3⟩ := page_ok not_special.1 (by decide) h'
  refine ⟨as, _, ks, _, h2, k3, ?_⟩
  obtain ⟨w, w', x, m1, m2, m3, m4⟩ := entry_stays (name := "value") hS k1
    (by rw [keyOf_facts.1]; exact hv.1) (by rw [keyOf_facts.1]; exact hv.2)
  rw [keyOf_facts.1] at m2 m3 m4
  have hw : w' = w := by
    rcases m2 with m2 | ⟨_, _, m2 | m2⟩
    · exact m2
    · exact absurd m2 (by decide)
    · exact absurd m2 (by decide)
  subst hw
  obtain ⟨_, _, q1, _, _, q⟩ := mkEntry_ok m3 id
  have q : serializeAttr S.toSCtx false "value" w' = .ok x.out := by
    have e1 : noAttr "input" "value" = false := by decide
    have e2 : outName "input" "value" = "value" := by decide
    simpa [entryOut, e1, e2, notBool_value, isHtml] using q
  have hsv : sv = w' := by
    have := (serverValue_place S sc e sv).mp h1
    simp only [attrValue] at m1
    rw [this] at m1; cases m1; rfl
  subst hsv
  have hnone : findE "defaultvalue" t.entries = none := by
    rw [(steps_adds hS _ k1).1.same]
    · rfl
    · rintro y ⟨i, hi, ha⟩ hy
      rw [hy] at ha
      rcases List.mem_append.mp hi with hi | hi
      · exact hd.1 i hi _ ha
      · rcases List.mem_cons.mp hi with rfl | hi
        · exact absurd ha.1 (by decide +kernel)
        · exact hd.2 i hi _ ha
  rw [lookup_dAttrs _ "value" (by decide) (by decide), lookup_value (startTag_good hS k1), m4]
  simp only [q1]
  cases hn : S.nullish sv with
  | true =>
    rw [show as.lookup "value".toList = none from h4 hn hd1]
    simp [hnone]
  | false =>
    obtain ⟨s, s1, s2⟩ := h3 hn
    obtain ⟨s', s3, s4⟩ := (serialize_value q).2 hn
    rw [s1] at s3; cases s3
    rw [show as.lookup "value".toList = some s.toList from s2]
    simp [s4]

/-! ## Boolean attributes -/

/-- The attribute of `checked` and `open` in the output: that of their entry, if no `defaultChecked` replaces
    a `checked` without a value. -/
theorem lookup_flag {t : Start V} (g : Good t.entries) {tag nm : String} {e : Entry V}
    (hf : findE nm t.entries = some e) (hnm : nm = "checked" ∨ nm = "open")
    (hx : nm = "open" ∨ e.nul = false ∨ findE "defaultchecked" t.entries = none) :
    (dataOf tag t).attrs.lookup nm = e.out := by
  have hh := hasValue_iff (nm := "checked") g.nodup
  have hname := (findE_name hf).2
  simp only [dataOf]
  rw [lookup_filterMap _ nm nm _ g.nodup, hf]
  · rcases hnm with rfl | rfl <;> cases ho : e.out <;> simp [emit, hname, ho]
  · intro x hxm p hp
    obtain ⟨_, h | h | h⟩ := emit_some hp
    · rcases hnm with rfl | rfl <;> simp [h.1, h.2.2.2]
    · rcases hx with rfl | hx | hx
      · simp [h.1, h.2.2.2]
      · rcases hnm with rfl | rfl
        · rw [hf, h.2.2.1] at hh; simp [hx] at hh
        · simp [h.1, h.2.2.2]
      · simp only [findE, List.find?_eq_none] at hx
        exact absurd h.1 (by simpa using hx x hxm)
    · rw [h.2.2.1]

/-- **`bind:checked` and `bind:open` with spread attributes** (bind.server.spread, with bind.server.checked and
    bind.server.open): on an `input` or on any element with `bind:open`, whatever attributes and spread
    attributes are before and after the directive, also with a `checked` or `open` property, the markup has the
    boolean attribute exactly when the server value is truthy. (For a `checked` that is undefined or null this
    is said without a `defaultChecked`, see bind.server.default-checked.) `hT` and `hN` are facts of
    ToBoolean: the empty String, undefined and null are falsy. -/
theorem server_flag {P : BProg} {S : BCtx V} (hS : S.Lawful) (hT : ∀ v, S.string? v = some "" → S.truthy v = false)
    (hN : ∀ v, S.nullish v = true → S.truthy v = false) {Mk : Markers} {n : Nat} {sc : Scope V}
    {tag name : String} {b : BExpr} {pre post : List BItem} {cs : List BNode} {body head : Str} {l l' : Calls V}
    (hn : name = "checked" ∧ tag = "input" ∨ name = "open") (ht : dSpecial tag.toList = false) (ho : tag ≠ "option")
    (hp : NoBind .html name post)
    (h : bssr P S Mk (n + 1) sc [.element .html tag (pre ++ .bind name b :: post) cs] l = (.ok (body, head), l')) :
    ∃ sv as ks, ServerValue S sc b sv ∧ body = page Mk .html tag as ks ∧
      (S.truthy sv = true → attrIs as name (some "")) ∧
      (S.truthy sv = false → (name = "open" ∨ S.nullish sv = false ∨
          NoKey S .html sc "defaultchecked" (pre ++ .bind name b :: post)) → attrIs as name none) := by
  have hn' : name = "checked" ∨ name = "open" := hn.imp And.left id
  have hkey : keyOf .html name = name := by rcases hn' with rfl | rfl <;> decide +kernel
  have hbool : isBooleanAttr name = true := by rcases hn' with rfl | rfl <;> decide
  have hno : noAttr tag name = false := by rcases hn' with rfl | rfl <;> simp [noAttr]
  have hout : outName tag name = name := by rcases hn' with rfl | rfl <;> simp [outName]
  have hcl : name ≠ "class" ∧ name ≠ "style" := by rcases hn' with rfl | rfl <;> decide
  obtain ⟨t, l1, ks, h1, _, h3⟩ := page_ok ht ho h
  obtain ⟨acc, acc', m1, m2, k1, k2⟩ := bound_stays hS h1 hp
  obtain ⟨sv, e, q1, q2, q3, q4⟩ := bindStep_attr hS
    (by rcases hn' with rfl | rfl
        · have : "checked" ∉ serverNo := by decide
          simp [contributes, this]
        · have : "open" ∉ serverNo := by decide
          simp [contributes, this])
    (by rcases hn' with rfl | rfl <;> decide) (by rcases hn' with rfl | rfl <;> simp [isContent]) k1
  rw [hkey] at q2 q3
  simp only [hbool, Bool.true_and] at q2
  obtain ⟨_, _, r3, _, _, r6⟩ := mkEntry_ok q2 (by simpa using blank_nullish (b := true) hS (v := sv))
  have hfind := k2 e q4 q3
  simp only [entryOut, hno, hout, hbool, isHtml, Bool.true_and, Bool.false_eq_true, ite_false] at r6
  refine ⟨sv, _, _, q1, h3, fun hs => ?_, fun hs hx => ?_⟩
  · have hnn : S.nullish sv = false := by
      cases hh : S.nullish sv with
      | false => rfl
      | true => rw [hN sv hh] at hs; cases hs
    have hst : (S.string? sv == some "") = false := by
      cases hh : (S.string? sv == some "") with
      | false => rfl
      | true => rw [hT sv (by simpa using hh)] at hs; cases hs
    rw [attrIs, lookup_dAttrs _ name hcl.1 hcl.2,
      lookup_flag (startTag_good hS h1) hfind hn' (.inr (.inl (r3.trans hnn)))]
    rw [hst] at r6
    simp only [serializeAttr, hnn, hs, Bool.true_or, Bool.not_true, Bool.and_false, Bool.false_and,
      Bool.false_eq_true, ite_false, ite_true] at r6
    rw [← E.pure_ok r6]
  · rw [attrIs, lookup_dAttrs _ name hcl.1 hcl.2,
      lookup_flag (startTag_good hS h1) hfind hn' (hx.imp id (Or.imp r3.trans fun hk => ?_))]
    · have : e.out = none := by
        split at r6
        · exact serializeAttr_nul r6 hS.undefined_nullish
        · rename_i hst
          have hst : (S.string? sv != some "") = true := by simpa [bne] using hst
          simp only [serializeAttr, hs, hst, Bool.true_or, Bool.not_false, Bool.and_true, ite_true] at r6
          split at r6 <;> exact (E.pure_ok r6).symm
      rw [this]
    · rw [(steps_adds hS _ h1).1.same]
      · rfl
      · rintro x ⟨i, hi, ha⟩ hx; rw [hx] at ha; exact hk i hi _ ha

/-! ## Groups -/

/-- `includes` of an Array is the SameValueZero search (ECMA-262, `Array.prototype.includes`). -/
theorem includes_array (S : BCtx V) (v x : V) (xs : List V) (h : S.arr? v = some xs) (r : Bool) :
    includes S v x = .ok r ↔ (r = true ↔ ∃ y ∈ xs, S.sameValueZero y x = true) := by
  simp only [includes, h, pure, Except.pure, Except.ok.injEq]
  rw [← List.any_eq_true]
  cases r <;> cases xs.any (fun y => S.sameValueZero y x) <;> simp

/-- **`bind:group`** (bind.server.group, bind.server.group-nullish, bind.server.spread): on an `input` with
    a `value` attribute (`a`, with the value `g`), whatever the other items are, the markup has the
    attribute `checked` exactly when

    * for a static `type="checkbox"`: the server value is neither undefined nor null and includes `g`
      (`includes_array` for an Array);
    * otherwise: the server value is strictly equal to `g`.

    A `checked` attribute or property of a spread attribute does not change it. Without a `value`
    attribute nothing is rendered (`server_group_no_value`). -/
theorem server_group {P : BProg} {S : BCtx V} (hS : S.Lawful) {Mk : Markers} {n : Nat} {sc : Scope V}
    {b : BExpr} {a : AVal} {pre post : List BItem} {cs : List BNode} {body head : Str} {l l' : Calls V}
    (hv : valueAttr (pre ++ .bind "group" b :: post) = some a) (hp : NoBind .html "checked" post)
    (h : bssr P S Mk (n + 1) sc [.element .html "input" (pre ++ .bind "group" b :: post) cs] l =
      (.ok (body, head), l')) :
    ∃ sv g as ks on, ServerValue S sc b sv ∧ attrValue S.srv sc a = .ok g ∧
      body = page Mk .html "input" as ks ∧ attrIs as "checked" (if on then some "" else none) ∧
      (staticText "type" (pre ++ .bind "group" b :: post) = some "checkbox" →
        (S.nullish sv = true → on = false) ∧ (S.nullish sv = false → includes S sv g = .ok on)) ∧
      (staticText "type" (pre ++ .bind "group" b :: post) ≠ some "checkbox" → on = S.strictEq sv g) := by
  obtain ⟨t, l1, ks, h1, _, h3⟩ := page_ok not_special.1 (by decide) h
  obtain ⟨acc, acc', m1, m2, k1, k2⟩ := bound_stays hS h1 hp
  simp only [bindStep] at k1
  rw [ite_eq_right (by decide), ite_eq_right (by rintro ⟨e, _⟩; exact absurd e (by decide)),
    ite_eq_left trivial, hv] at k1
  obtain ⟨sv, m3, q1, k1⟩ := M.bind_ok k1
  obtain ⟨g, m4, q2, k1⟩ := M.bind_ok k1
  obtain ⟨on, m5, q3, k1⟩ := M.bind_ok k1
  have k1 := (M.pure_ok k1).1
  have q3 := (M.liftR_ok q3).1
  have hset := findE_set_bound (V := V) ⟨"checked", g, false, if on then some "" else none, true⟩ acc.entries rfl
  have hfind := k2 _ rfl (by rw [← k1]; exact hset)
  refine ⟨sv, g, _, _, on, ⟨_, _, q1⟩, (M.liftR_ok q2).1, h3, ?_, ?_, ?_⟩
  · rw [attrIs, lookup_dAttrs _ "checked" (by decide) (by decide),
      lookup_checked (startTag_good hS h1) hfind rfl]
  · intro ht
    rw [ite_eq_left ht] at q3
    constructor <;> intro hn <;> simp only [hn, ite_true, Bool.false_eq_true, ite_false] at q3
    · exact (E.pure_ok q3).symm
    · exact q3
  · intro ht
    rw [ite_eq_right ht] at q3
    exact (E.pure_ok q3).symm

/-! ## Content -/

/-- The names of the bindings that give the content of an element. -/
def contentName (tag name : String) : Prop :=
  name = "textContent" ∨ name = "innerText" ∨ name = "innerHTML" ∨ (name = "value" ∧ tag = "textarea")

theorem contentName_iff (tag name : String) : isContent tag name = true ↔ contentName tag name := by
  simp [isContent, contentName, or_assoc]

/-- The content that a value gives (bind.server.textarea, bind.server.content); `dc`: what a `textarea` without a
    value shows. -/
def ContentOf (S : BCtx V) (name : String) (dc : Option (String × Bool)) (sv : V) (c : Option (String × Bool)) : Prop :=
  if name = "innerHTML" then
    (S.truthy sv = false → c = none) ∧ (S.truthy sv = true → ∃ s, S.text sv = .ok s ∧ c = some (s, false))
  else
    (S.nullish sv = true → c = if name = "value" then dc else none) ∧
      (S.nullish sv = false → ∃ s, S.text sv = .ok s ∧ (s = "" → c = none) ∧
        (s ≠ "" → c = some (if name = "value" then guardLF s else s, true)))

/-- The content of an element with a binding of its content, whatever other items its start tag has. -/
theorem content_start {S : BCtx V} (hS : S.Lawful) {ns : Ns} {tag name : String} {dyn : Bool} {b : BExpr}
    {pre post : List BItem} {sc : Scope V} {t : Start V} {l l' : Calls V}
    (hn : contentName tag name) (hp : ∀ name' b', .bind name' b' ∈ post → ¬ contentName tag name')
    (h : startTag S ns tag dyn (pre ++ .bind name b :: post) sc l = (.ok t, l')) :
    ∃ sv, ServerValue S sc b sv ∧ ∀ nk, ContentOf S name (areaDefault nk t) sv (contentOf tag nk t) := by
  obtain ⟨acc, l1, _, h⟩ := steps_append S ns tag _ _ sc pre _ _ _ _ _ h
  simp only [steps] at h
  obtain ⟨acc', l2, h1, h2⟩ := M.bind_ok h
  have h3 := (steps_adds hS post h2).2 fun name' b' hb => by
    have := hp name' b' hb
    rw [← contentName_iff] at this
    simpa using this
  simp only [itemStep, bindStep] at h1
  have hno : name ∉ serverNo ∧ name ≠ "group" ∧ ¬ (name = "value" ∧ tag = "input" ∧
      staticText "type" (pre ++ .bind name b :: post) = some "file") := by
    rcases hn with rfl | rfl | rfl | ⟨rfl, rfl⟩ <;> refine ⟨by decide, by decide, ?_⟩ <;>
      rintro ⟨e1, e2, _⟩ <;> first | exact absurd e1 (by decide) | exact absurd e2 (by decide)
  rw [ite_eq_right hno.1, ite_eq_right hno.2.2, ite_eq_right hno.2.1] at h1
  obtain ⟨sv, m1, k1, h1⟩ := M.bind_ok h1
  refine ⟨sv, ⟨_, _, k1⟩, fun nk => ?_⟩
  by_cases hi : name = "innerHTML"
  · rw [ite_eq_right (by subst hi; rintro (e | e | ⟨e, _⟩) <;> exact absurd e (by decide)),
      ite_eq_left hi] at h1
    simp only [ContentOf, hi, ite_true]
    split at h1
    · rename_i ht
      obtain ⟨s, m2, k2, h1⟩ := M.bind_ok h1
      have h1 := (M.pure_ok h1).1
      rw [← h1] at h3
      refine ⟨fun hh => (by rw [ht] at hh; cases hh), fun _ => ⟨s, (M.liftR_ok k2).1, ?_⟩⟩
      simp [contentOf, h3]
    · rename_i ht
      have h1 := (M.pure_ok h1).1
      rw [← h1] at h3
      exact ⟨fun _ => by simp [contentOf, h3], fun hh => absurd hh ht⟩
  · rw [ite_eq_left (by rcases hn with e | e | e | e <;> simp_all)] at h1
    obtain ⟨c, m2, k2, h1⟩ := M.bind_ok h1
    have h1 := (M.pure_ok h1).1
    have k2 := (M.liftR_ok k2).1
    rw [← h1] at h3
    simp only [ContentOf, hi, ite_false]
    simp only [textContent] at k2
    split at k2
    · rename_i hh
      refine ⟨fun _ => ?_, fun h => by rw [hh] at h; cases h⟩
      cases E.pure_ok k2
      by_cases hv : name = "value" <;> simp [contentOf, h3, hv]
    · rename_i hh
      obtain ⟨s, k3, k2⟩ := E.bind_ok k2
      refine ⟨fun h => absurd h hh, fun _ => ⟨s, k3, fun e => ?_, fun e => ?_⟩⟩ <;> cases E.pure_ok k2
      · simp [contentOf, h3, e]
      · by_cases hv : name = "value" <;> simp [contentOf, h3, e, hv]

/-- The parser drops the line feed that is added and nothing else (sec-annex-d-ssr-parse, html.textarea.server). -/
theorem dropLF_guard (s : String) : dropLF (guardLF s).toList = s.toList := by
  unfold guardLF
  split
  · rename_i h
    have : "\n".toList = ['\n'] := rfl
    rw [String.toList_append, this]; rfl
  · rename_i h
    unfold dropLF
    split
    · rename_i r h'; exact absurd h' (h r)
    · rfl

/-- What a `textarea` without a value shows (html.textarea.server-default-value): its children if it has any, and otherwise
    the escaped String of its `defaultValue` (`o`, none without one), with a line feed before a String that starts with
    one. -/
theorem areaDefault_text (S : BCtx V) (P : BProg) (Mk : Markers) (n : Nat) (sel : Option (Sel V)) (sc : Scope V) (t : Start V)
    {ks : List (DNode Unit)} (h : Shows P S Mk n sel sc [] (areaDefault true t) ks) :
    serList (dStripL ks) = escText (guardLF (((findE "defaultvalue" t.entries).bind (·.out)).getD "")).toList := by
  have none_case : ∀ {ks : List (DNode Unit)}, Shows P S Mk n sel sc [] none ks → serList (dStripL ks) = [] := by
    rintro ks ⟨s, l, l', _, h⟩
    simp only [bList] at h
    cases (M.pure_ok h).1; rfl
  simp only [areaDefault, ite_true, areaText] at h
  cases hd : (findE "defaultvalue" t.entries).bind (·.out) with
  | none => rw [hd] at h; rw [none_case h]; rfl
  | some s =>
    rw [hd] at h
    simp only at h
    split at h
    · rename_i e; subst e; rw [none_case h]; rfl
    · rw [h, dStripL_content, serList_content]; rfl

/-- **`bind:value` on a `textarea`** (bind.server.textarea, bind.server.spread, html.textarea.server-default-value). The
    markup between the tags is:

    * for an undefined or null server value, that of the children if there are any, and otherwise the
      escaped `defaultValue` that the start tag gives (`areaDefault_text`);
    * otherwise ToString of the server value, escaped (also for `0` and `false`), with a line feed before a
      String that starts with one, and the children if the String is empty.

    The HTML parser reads the escaped text as the characters of the String and drops the line feed that is
    added. The element has no `value` attribute, whatever spread attributes it has. -/
theorem server_textarea {P : BProg} {S : BCtx V} (hS : S.Lawful) {Mk : Markers} {n : Nat} {sc : Scope V}
    {b : BExpr} {pre post : List BItem} {cs : List BNode} {body head : Str} {l l' : Calls V}
    (hp : ∀ name b', .bind name b' ∈ post → ¬ contentName "textarea" name)
    (h : bssr P S Mk (n + 1) sc [.element .html "textarea" (pre ++ .bind "value" b :: post) cs] l =
      (.ok (body, head), l')) :
    ∃ sv as t ks, ServerValue S sc b sv ∧ attrIs as "value" none ∧
      (∃ l1, startTag S .html "textarea" false (pre ++ .bind "value" b :: post) sc l = (.ok t, l1)) ∧
      body = wrap Mk "textarea" as (serList (dStripL ks)) ∧
      (S.nullish sv = true → cs ≠ [] → Shows P S Mk n none sc cs none ks) ∧
      (S.nullish sv = true → cs = [] →
        serList (dStripL ks) = escText (guardLF (((findE "defaultvalue" t.entries).bind (·.out)).getD "")).toList) ∧
      (S.nullish sv = false → ∃ s, S.text sv = .ok s ∧ (s = "" → Shows P S Mk n none sc cs none ks) ∧
        (s ≠ "" → serList (dStripL ks) = escText (guardLF s).toList ∧
          run .data (escText (guardLF s).toList) = (guardLF s).toList.map .char ∧
          dropLF (guardLF s).toList = s.toList)) := by
  obtain ⟨t, l1, ks, h1, h2, h3⟩ := page_ok not_special.2.1 (by decide) h
  obtain ⟨sv, k1, k2⟩ := content_start hS (.inr (.inr (.inr ⟨rfl, rfl⟩))) hp h1
  have k2 := k2 cs.isEmpty
  simp only [ContentOf, show ("value" = "innerHTML") = False from by decide, ite_false, ite_true] at k2
  rw [page_markup _ _ _ _ (by decide) (by decide) (by decide)] at h3
  have h2 : Shows P S Mk n none sc cs (contentOf "textarea" cs.isEmpty t) ks := by simpa [childSel] using h2
  refine ⟨sv, dAttrs (dataOf "textarea" t), t, ks, k1, ?_, ⟨_, h1⟩, h3, ?_, ?_, ?_⟩
  · rw [attrIs, lookup_dAttrs _ "value" (by decide) (by decide)]
    have : (dataOf "textarea" t).attrs.lookup "value" = none := by
      rw [List.lookup_eq_none_iff]
      intro p hp'
      simpa using fun hh : "value" = p.1 => no_value_attr (.inr rfl) t p hp' hh.symm
    rw [this]
  · intro hn hc
    rw [k2.1 hn, show cs.isEmpty = false from by simpa using hc] at h2
    exact h2
  · rintro hn rfl
    rw [k2.1 hn] at h2
    exact areaDefault_text S P Mk n none sc t h2
  · intro hn
    obtain ⟨s, q1, q2, q3⟩ := k2.2 hn
    refine ⟨s, q1, fun e => by rw [q2 e] at h2; exact h2, fun e => ⟨?_, tokens_escText _, dropLF_guard s⟩⟩
    rw [q3 e] at h2
    rw [h2, dStripL_content, serList_content]; rfl

/-- What `bind:textContent`, `bind:innerText` and `bind:innerHTML` give (bind.server.content), as the
    content `inner` of the element: the children (`ks`), or the text of the value, escaped or not. -/
def ContentShown (P : BProg) (S : BCtx V) (Mk : Markers) (n : Nat) (sel : Option (Sel V)) (sc : Scope V)
    (cs : List BNode) (name : String) (sv : V) (ks : List (DNode Unit)) : Prop :=
  if name = "innerHTML" then
    (S.truthy sv = false → Shows P S Mk n sel sc cs none ks) ∧
      (S.truthy sv = true → ∃ s, S.text sv = .ok s ∧ serList (dStripL ks) = s.toList)
  else
    (S.nullish sv = true → Shows P S Mk n sel sc cs none ks) ∧
      (S.nullish sv = false → ∃ s, S.text sv = .ok s ∧ (s = "" → Shows P S Mk n sel sc cs none ks) ∧
        (s ≠ "" → ks = contentNodes (s, true) ∧ serList (dStripL ks) = escText s.toList))

theorem shown_of {P : BProg} {S : BCtx V} {Mk : Markers} {n : Nat} {sel : Option (Sel V)} {sc : Scope V}
    {cs : List BNode} {name : String} {sv : V} {ks : List (DNode Unit)} {c dc : Option (String × Bool)}
    (hv : name ≠ "value") (h1 : ContentOf S name dc sv c) (h2 : Shows P S Mk n sel sc cs c ks) :
    ContentShown P S Mk n sel sc cs name sv ks := by
  simp only [ContentOf, hv, ite_false] at h1
  simp only [ContentShown]
  split at h1
  · rename_i hi
    rw [ite_eq_left hi]
    refine ⟨fun hh => by rw [h1.1 hh] at h2; exact h2, fun hh => ?_⟩
    obtain ⟨s, q1, q2⟩ := h1.2 hh
    rw [q2] at h2
    exact ⟨s, q1, by rw [h2, dStripL_content, serList_content]; rfl⟩
  · rename_i hi
    rw [ite_eq_right hi]
    refine ⟨fun hh => by rw [h1.1 hh] at h2; exact h2, fun hh => ?_⟩
    obtain ⟨s, q1, q2, q3⟩ := h1.2 hh
    refine ⟨s, q1, fun e => by rw [q2 e] at h2; exact h2, fun e => ?_⟩
    rw [q3 e] at h2
    exact ⟨h2, by rw [h2, dStripL_content, serList_content]; rfl⟩

/-- **`bind:textContent`, `bind:innerText` and `bind:innerHTML`** (bind.server.content) on an element of
    any name and namespace, with any other attributes. `textContent` and `innerText` show the children
    if the server value is undefined or null or its ToString is empty, and otherwise its ToString, escaped, which
    the HTML parser reads as one text (`page_text`); `innerHTML` shows the children if the server value is
    falsy, and otherwise its ToString as markup. `page_markup` gives the markup of the element from that of
    the content. -/
theorem server_content {P : BProg} {S : BCtx V} (hS : S.Lawful) {Mk : Markers} {n : Nat} {sc : Scope V}
    {ns : Ns} {tag name : String} {b : BExpr} {pre post : List BItem} {cs : List BNode}
    {body head : Str} {l l' : Calls V}
    (ht : dSpecial tag.toList = false) (ho : tag ≠ "option" ∧ tag ≠ "select")
    (hn : name = "textContent" ∨ name = "innerText" ∨ name = "innerHTML")
    (hp : ∀ name' b', .bind name' b' ∈ post → ¬ contentName tag name')
    (h : bssr P S Mk (n + 1) sc [.element ns tag (pre ++ .bind name b :: post) cs] l = (.ok (body, head), l')) :
    ∃ sv as ks, ServerValue S sc b sv ∧ body = page Mk ns tag as (dStripL ks) ∧
      ContentShown P S Mk n none sc cs name sv ks := by
  obtain ⟨t, l1, ks, h1, h2, h3⟩ := page_ok ht ho.1 h
  obtain ⟨sv, k1, k2⟩ := content_start hS (by rcases hn with e | e | e <;> simp [contentName, e]) hp h1
  refine ⟨sv, _, ks, k1, h3, shown_of (by rcases hn with e | e | e <;> simp [e]) (k2 cs.isEmpty) ?_⟩
  simpa [childSel, ho.2] using h2

/-- **The same on `svelte:element`** (bind.server.content): for the tag name `t` that its expression gives. -/
theorem server_content_dynamic {P : BProg} {S : BCtx V} (hS : S.Lawful) {Mk : Markers} {n : Nat}
    {sel : Option (Sel V)} {sc : Scope V} {ns : Ns} {te : Js} {tv : V} {t name : String} {b : BExpr}
    {pre post : List BItem} {cs : List BNode} {out : List (DNode Unit)} {l l' : Calls V}
    (hn : name = "textContent" ∨ name = "innerText" ∨ name = "innerHTML")
    (hp : ∀ name' b', .bind name' b' ∈ post → ¬ contentName (normTag (creationNs ns t) t) name')
    (h1 : S.srv.eval sc te = .ok tv) (h2 : S.truthy tv = true) (h3 : S.string? tv = some t)
    (h : bNode P S Mk (bRender P S Mk n) sel sc (.dynamic ns te (pre ++ .bind name b :: post) cs) l =
      (.ok out, l')) :
    ∃ sv as ks, ServerValue S sc b sv ∧
      out = blk1 Mk .dynSome [.element (creationNs ns t) (normTag (creationNs ns t) t).toList as [] ks] ∧
      ContentShown P S Mk n sel sc cs name sv ks := by
  simp only [bNode] at h
  obtain ⟨v, l1, k1, h⟩ := M.bind_ok h
  have k1 := (M.liftR_ok k1).1
  rw [h1] at k1; cases k1
  have e2 : S.srv.truthy tv = true := h2
  have e3 : S.srv.string? tv = some t := h3
  rw [ite_eq_left e2, e3] at h
  simp only at h
  obtain ⟨st, l2, k2, h⟩ := M.bind_ok h
  obtain ⟨sv, q1, q2⟩ := content_start hS (by rcases hn with e | e | e <;> simp [contentName, e]) hp k2
  cases hc : contentOf (normTag (creationNs ns t) t) cs.isEmpty st with
  | some c =>
    have q2 := q2 cs.isEmpty
    rw [hc] at h q2
    obtain ⟨ks, m, r1, r2⟩ := M.bind_ok h
    cases (M.pure_ok r1).1
    obtain ⟨on, _, _, r2⟩ := M.bind_ok r2
    exact ⟨sv, _, _, q1, (M.pure_ok r2).1.symm, shown_of (by rcases hn with e | e | e <;> simp [e]) q2 rfl⟩
  | none =>
    have q2 := q2 cs.isEmpty
    rw [hc] at h q2
    obtain ⟨s1, m, r1, r2⟩ := M.bind_ok h
    obtain ⟨ks, m1, r3, r4⟩ := M.bind_ok r2
    obtain ⟨on, _, _, r4⟩ := M.bind_ok r4
    exact ⟨sv, _, ks, q1, (M.pure_ok r4).1.symm, shown_of (by rcases hn with e | e | e <;> simp [e]) q2 ⟨s1, m, m1, (M.liftR_ok r1).1, r3⟩⟩

end SvelteSSR.Pkg11Bindings04
