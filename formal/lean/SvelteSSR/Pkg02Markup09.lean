/-
  Annex D.7 (SvelteSSR), work package 02-markup-09: the attributes of a regular element without a spread
  attribute on the server (sec-attribute-runtime-server, sec-serializeattribute), for the attributes of
  `SvelteRender/Pkg02Markup09.lean`.

  `serverAttrs` is `srvAttrs` of `Pkg19CustomElements08.lean` for the attributes of a start tag under their
  names in the output: an event attribute writes nothing, and the test of attr.runtime.boolean sees the
  lowercased name. The attributes that are not written under their own name (`special`) are outside this model:
  `defaultValue` and `defaultChecked` (attr.server.default-value) and the `value` of a `textarea` or a `select`.
-/
import SvelteSSR.Pkg19CustomElements08Names
import SvelteRender.Pkg02Markup09Route

namespace SvelteSSR.Pkg02Markup09

open SvelteCore SvelteRender SvelteRender.Pkg02Markup09

/-- An attribute of a start tag for the server: `class`, `style` and event attributes are separate items, and the
    others have their name in the output. -/
def toItem (ns : Ns) (i : Pkg02Markup09.Item) : Pkg19CustomElements08.Item :=
  if isEvent i.1 i.2 then .plain (.event i.1 (match i.2 with
    | .expr e => e
    | _ => Lower.identJs i.1 ⟨0, 0⟩))
  else if srvName ns i.1 = "class" then .plain (.classAttr i.2 true)
  else if srvName ns i.1 = "style" then .plain (.styleAttr i.2)
  else .plain (.attr (srvName ns i.1) i.2)

/-- Whether an attribute is not serialized as an attribute of its name: `defaultValue` and `defaultChecked`
    written exactly so become `value` and `checked` of an `input` and are omitted on other elements
    (attr.server.default-value); the `value` of a `textarea` is its content, that of a `select` selects an option. -/
def special (ns : Ns) (tag : String) (i : Pkg02Markup09.Item) : Bool :=
  i.1 == "defaultValue" || i.1 == "defaultChecked" ||
    ((tag == "textarea" || tag == "select") && srvName ns i.1 == "value")

variable {V : Type} (S : Pkg19CustomElements08.XCtx V)

/-- The attributes that the server writes for a start tag, without `class` and `style`. A start tag with a
    `special` attribute is outside the model. -/
def serverAttrs (ns : Ns) (tag : String) (items : List Pkg02Markup09.Item) (sc : Scope V) :
    R V (List (String × String)) :=
  if items.any (special ns tag) then throw (.model "an attribute that the server does not write under its name")
  else Pkg19CustomElements08.srvAttrs S ns tag (items.map (toItem ns)) sc

theorem serverAttrs_ok {ns : Ns} {tag : String} {items : List Pkg02Markup09.Item} {sc : Scope V}
    {as : List (String × String)} (h : serverAttrs S ns tag items sc = .ok as) :
    Pkg19CustomElements08.srvAttrs S ns tag (items.map (toItem ns)) sc = .ok as := by
  unfold serverAttrs at h
  split at h
  · cases h
  · exact h

/-- Whether an attribute writes the attribute `k` on the server. -/
def writes (ns : Ns) (k : String) (i : Pkg02Markup09.Item) : Bool :=
  !isEvent i.1 i.2 && srvName ns i.1 == k && k != "class" && k != "style"

theorem no_spread (ns : Ns) (items : List Pkg02Markup09.Item) :
    (items.map (toItem ns)).any Pkg19CustomElements08.Item.isSpread = false := by
  simp only [List.any_eq_false, List.mem_map]
  rintro _ ⟨i, -, rfl⟩
  unfold toItem
  repeat' split
  all_goals simp [Pkg19CustomElements08.Item.isSpread]

theorem srvName_twice (ns : Ns) (n : String) : srvName ns (srvName ns n) = srvName ns n := by
  unfold srvName; split <;> simp [Pkg02Markup09.lower_idem]

theorem write_look (k : String) (o : Option String) (l : List (String × String)) :
    ∀ ws : List (String × Option String), (∀ w ∈ ws, w.1 ≠ k) →
      (ws.foldl (fun l w => updAttr l w.1 w.2) l).lookup k = l.lookup k
  | [], _ => rfl
  | w :: ws, h => by
    rw [List.foldl_cons, write_look k o _ ws fun x hx => h x (List.mem_cons_of_mem _ hx)]
    exact updAttr_other _ _ _ (Ne.symm (h w (List.mem_cons_self ..))) _

/-- What one item writes. -/
theorem writes_one {ns : Ns} {tag : String} {ce : Bool} {sc : Scope V} {i : Pkg02Markup09.Item}
    {ws : List (String × Option String)}
    (h : Pkg19CustomElements08.srvWrites S ns tag ce sc (toItem ns i) = .ok ws) :
    ∀ w ∈ ws, writes ns w.1 i = true := by
  intro w hw
  unfold toItem at h
  split at h
  · cases h; cases hw
  · rename_i h0
    split at h
    · cases h; cases hw
    · rename_i h1
      split at h
      · cases h; cases hw
      · rename_i h2
        have hn : ∀ o, w ∈ [(srvName ns (srvName ns i.1), o)] → writes ns w.1 i = true := by
          intro o hw
          rw [List.mem_singleton, srvName_twice] at hw
          subst hw
          simp [writes, h0, h1, h2]
        cases hv : i.2 <;> rw [hv] at h
        · cases h; exact hn _ hw
        all_goals
          obtain ⟨o, -, h⟩ := E.bind_ok h
          cases h; exact hn _ hw

theorem writes_none {ns : Ns} {tag : String} {ce : Bool} {sc : Scope V} {k : String} :
    ∀ {items : List Pkg02Markup09.Item} {ws : List (List (String × Option String))},
      mapR (Pkg19CustomElements08.srvWrites S ns tag ce sc) (items.map (toItem ns)) = .ok ws →
      (∀ i ∈ items, writes ns k i = false) → ∀ w ∈ ws.flatten, w.1 ≠ k
  | [], _, h, _, w, hw => by cases h; cases hw
  | i :: items, _, h, hk, w, hw => by
    simp only [List.map_cons, mapR] at h
    obtain ⟨y, hy, h⟩ := E.bind_ok h
    obtain ⟨ys, hys, h⟩ := E.bind_ok h
    cases h
    rw [List.flatten_cons, List.mem_append] at hw
    rcases hw with hw | hw
    · rintro rfl
      exact absurd (writes_one S hy w hw) (by rw [hk i (List.mem_cons_self ..)]; decide)
    · exact writes_none hys (fun j hj => hk j (List.mem_cons_of_mem _ hj)) w hw

/-- **No attribute is written that no attribute of the start tag writes**: event attributes are not serialized
    (attr.runtime.event-not-attribute). -/
theorem server_from {ns : Ns} {tag : String} {items : List Pkg02Markup09.Item} {sc : Scope V}
    {as : List (String × String)} (h : serverAttrs S ns tag items sc = .ok as) {k : String}
    (hk : ∀ i ∈ items, writes ns k i = false) : as.lookup k = none := by
  replace h := serverAttrs_ok S h
  unfold Pkg19CustomElements08.srvAttrs at h
  rw [no_spread] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨ws, hw, h⟩ := E.bind_ok h
  cases h
  exact write_look k none [] _ (writes_none S hw hk)

/-- **An attribute is serialized with SerializeAttribute under its name in the output** (attr.runtime.event-uppercase,
    attr.runtime.alias-case, attr.runtime.value-progress): for an attribute whose value is not static and that is
    no event attribute, the attribute of the output is what `srvAttrVal` gives, unless a later attribute writes
    the same name. -/
theorem server_attr {ns : Ns} {tag : String} {pre post : List Pkg02Markup09.Item} {n : String} {v : AVal}
    {sc : Scope V} {as : List (String × String)}
    (h : serverAttrs S ns tag (pre ++ (n, v) :: post) sc = .ok as)
    (hw : writes ns (srvName ns n) (n, v) = true) (hv : v ≠ .bool)
    (hp : ∀ i ∈ post, writes ns (srvName ns n) i = false) :
    srvAttrVal S.toSCtx ns tag (Pkg19CustomElements08.isCE ns tag ((pre ++ (n, v) :: post).map (toItem ns))) sc
      (srvName ns n) v = .ok (as.lookup (srvName ns n)) := by
  replace h := serverAttrs_ok S h
  unfold Pkg19CustomElements08.srvAttrs at h
  rw [no_spread] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  revert h
  generalize Pkg19CustomElements08.isCE ns tag ((pre ++ (n, v) :: post).map (toItem ns)) = ce
  intro h
  obtain ⟨ws, hs, h⟩ := E.bind_ok h
  cases h
  rw [List.map_append, List.map_cons] at hs
  obtain ⟨la, lb, -, hb, rfl⟩ := Pkg19CustomElements08.mapR_append _ _ _ _ hs
  obtain ⟨y, ys, hy, hys, rfl⟩ := Pkg19CustomElements08.mapR_cons hb
  simp only [writes, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hw
  have hi : toItem ns (n, v) = .plain (.attr (srvName ns n) v) := by
    unfold toItem
    simp only [hw.1.1.1, hw.1.2, hw.2, Bool.false_eq_true, ↓reduceIte]
  rw [hi] at hy
  have hy : ∃ o, srvAttrVal S.toSCtx ns tag ce sc (srvName ns n) v = .ok o ∧ y = [(srvName ns n, o)] := by
    cases v with
    | bool => exact absurd rfl hv
    | _ =>
      obtain ⟨o, ho, hy⟩ := E.bind_ok hy
      cases hy
      exact ⟨o, ho, by rw [srvName_twice]⟩
  obtain ⟨o, ho, rfl⟩ := hy
  rw [ho]
  congr 1
  unfold Pkg19CustomElements08.writeAll
  rw [List.flatten_append, List.flatten_cons, List.foldl_append, List.singleton_append, List.foldl_cons,
    write_look _ o _ _ (writes_none S hys hp)]
  exact (updAttr_self _ _ _).symm

/-- A name that is no boolean attribute, `hidden` or `translate` is serialized as the String of the value, and
    omitted for a nullish value. -/
theorem outcome_plain {ns : Ns} {tag : String} {ce : Bool} {sc : Scope V} {k : String} {v : AVal} {o : Option String}
    (hk : isBooleanAttr k = false ∧ k ≠ "hidden" ∧ k ≠ "translate") (hl : srvName ns k = k)
    (h : srvAttrVal S.toSCtx ns tag ce sc k v = .ok o) :
    ∃ w, attrValue S.srv sc v = .ok w ∧ (S.nullish w = true → o = none) ∧
      (S.nullish w = false → ∃ s, S.text w = .ok s ∧ o = some s) := by
  unfold srvAttrVal at h
  obtain ⟨w, hw, h⟩ := E.bind_ok h
  refine ⟨w, hw, ?_⟩
  have h1 : (k == "hidden") = false := by simpa using hk.2.1
  have h2 : (k == "translate") = false := by simpa using hk.2.2
  simp only [hl, boolCovered, hk.1, Bool.and_false, Bool.false_and, serializeAttr, h1, h2, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte] at h
  constructor
  · intro hn; rw [ite_eq_left hn] at h; exact (E.pure_ok h).symm
  · intro hn
    rw [hn] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨s, hs, h⟩ := E.bind_ok h
    exact ⟨s, hs, (E.pure_ok h).symm⟩

/-- **The `value` attribute of a `progress` element is written on the server for every value that is not nullish**
    (attr.runtime.value-progress), as the String of the value; so for 0 it is `value="0"`. -/
theorem server_value {tag : String} {pre post : List Pkg02Markup09.Item} {v : AVal} {sc : Scope V}
    {as : List (String × String)} (h : serverAttrs S .html tag (pre ++ ("value", v) :: post) sc = .ok as)
    (hv : v ≠ .bool) (hp : ∀ i ∈ post, writes .html "value" i = false) :
    ∃ w, attrValue S.srv sc v = .ok w ∧ (S.nullish w = false →
      ∃ s, S.text w = .ok s ∧ as.lookup "value" = some s) := by
  have hl : srvName .html "value" = "value" := by decide +kernel
  have hw : writes .html (srvName .html "value") ("value", v) = true := by
    have : isEvent "value" v = false := by
      have : "value".startsWith "on" = false := by decide +kernel
      simp [isEvent, this]
    simp [writes, this, hl]
  have h1 := server_attr S h hw hv (by rwa [hl])
  rw [hl] at h1
  obtain ⟨w, h2, -, h3⟩ := outcome_plain S (by decide) hl h1
  exact ⟨w, h2, h3⟩

/-- A name that starts with `on` is no boolean attribute. -/
theorem on_plain {k : String} (h : k.startsWith "on" = true) :
    isBooleanAttr k = false ∧ k ≠ "hidden" ∧ k ≠ "translate" := by
  have h := Pkg02Markup09.starts_iff.mp h
  have ha : ∀ b ∈ booleanAttrNames ++ ["hidden", "translate"], ¬ "on".toList <+: b.toList := by decide
  refine ⟨?_, ?_, ?_⟩
  · cases hb : isBooleanAttr k with
    | false => rfl
    | true => exact absurd h (ha k (List.mem_append_left _ (List.contains_iff_mem.mp hb)))
  · rintro rfl; exact ha _ (by decide) h
  · rintro rfl; exact ha _ (by decide) h

/-- **An attribute such as `ONCLICK={f}` is serialized under its lowercased name with ToString**
    (attr.runtime.event-uppercase): its name as written does not start with `on`, and its lowercased name does;
    the text of the output is the String of the value, also of a function. -/
theorem server_uppercase {tag : String} {pre post : List Pkg02Markup09.Item} {n : String} {v : AVal} {sc : Scope V}
    {as : List (String × String)} (h : serverAttrs S .html tag (pre ++ (n, v) :: post) sc = .ok as)
    (hv : isStatic v = false) (hn : n.startsWith "on" = false) (hl : n.toLower.startsWith "on" = true)
    (hp : ∀ i ∈ post, writes .html n.toLower i = false) :
    ∃ w, attrValue S.srv sc v = .ok w ∧ (S.nullish w = true → as.lookup n.toLower = none) ∧
      (S.nullish w = false → ∃ s, S.text w = .ok s ∧ as.lookup n.toLower = some s) := by
  have hs := Pkg02Markup09.starts_iff.mp hl
  have h1 : srvName .html n = n.toLower := rfl
  have hw : writes .html (srvName .html n) (n, v) = true := by
    have he : isEvent n v = false := by simp [isEvent, hn]
    have h2 : n.toLower ≠ "class" := by intro e; rw [e] at hs; exact absurd hs (by decide)
    have h3 : n.toLower ≠ "style" := by intro e; rw [e] at hs; exact absurd hs (by decide)
    simp [writes, he, h1, h2, h3]
  have h2 := server_attr S h hw (by rintro rfl; cases hv) (by rwa [h1])
  rw [h1] at h2
  exact outcome_plain S (on_plain hl) (by rw [← h1]; exact srvName_twice _ _) h2

/-- **A boolean attribute or an alias in any case is serialized under its lowercased name**
    (attr.runtime.alias-case): no attribute of another spelling is written for it, the output is the one of the
    lowercased name, and for a boolean attribute name it is `name=""` exactly if the value is truthy (`hu`, `h0`:
    undefined is nullish, and the empty String is falsy); `server_alias_plain` is for the other names. The
    spellings `defaultValue` and `defaultChecked` themselves have a rule of their own (`hd`,
    attr.server.default-value). -/
theorem server_alias {tag : String} {pre post : List Pkg02Markup09.Item} {n : String} {v : AVal} {sc : Scope V}
    (hv : isStatic v = false) (hb : n.toLower ∈ tableNames) (hd : n ≠ "defaultValue" ∧ n ≠ "defaultChecked")
    (hu : S.nullish S.undefined = true)
    (h0 : ∀ w, S.string? w = some "" → S.truthy w = false) :
    serverAttrs S .html tag (pre ++ (n, v) :: post) sc = serverAttrs S .html tag (pre ++ (n.toLower, v) :: post) sc ∧
      ∀ as, serverAttrs S .html tag (pre ++ (n, v) :: post) sc = .ok as →
        Pkg19CustomElements08.isCE .html tag ((pre ++ (n, v) :: post).map (toItem .html)) = false →
        tag.contains '-' = false → n.toLower ∈ booleanNames →
        (∀ i ∈ post, writes .html n.toLower i = false) →
        ∃ w, attrValue S.srv sc v = .ok w ∧
          as.lookup n.toLower = if S.nullish w || !S.truthy w then none else some "" := by
  have he : ∀ m, m.toLower = n.toLower → isEvent m v = false := fun m hm => table_event (hm ▸ hb)
  constructor
  · unfold serverAttrs
    have hs : special .html tag (n, v) = special .html tag (n.toLower, v) := by
      have hx : ∀ b ∈ ["defaultValue", "defaultChecked"], b.toList.map Char.toLower ≠ b.toList := by decide
      have hl : ∀ b ∈ ["defaultValue", "defaultChecked"], n.toLower ≠ b := by
        intro b hb' e
        refine hx b hb' ?_
        rw [← lower_list, ← e, lower_idem]
      have h1 := hl "defaultValue" (by simp)
      have h2 := hl "defaultChecked" (by simp)
      simp only [special, beq_false_of_ne hd.1, beq_false_of_ne hd.2, beq_false_of_ne h1, beq_false_of_ne h2,
        srvName, isHtml, lower_idem, ↓reduceIte]
    have : toItem .html (n, v) = toItem .html (n.toLower, v) := by
      unfold toItem
      simp only [he n rfl, he n.toLower (lower_idem n), srvName, isHtml, lower_idem, Bool.false_eq_true,
        ↓reduceIte]
    simp only [List.map_append, List.map_cons, this, List.any_append, List.any_cons, hs]
  · intro as h hc ht hn hp
    have hcs : n.toLower ≠ "class" ∧ n.toLower ≠ "style" := by
      have : ∀ b ∈ booleanNames, b ≠ "class" ∧ b ≠ "style" := by decide
      exact this _ hn
    have hw : writes .html (srvName .html n) (n, v) = true := by
      simp [writes, he n rfl, srvName, isHtml, hcs]
    have h2 := server_attr S h hw (by rintro rfl; cases hv) hp
    rw [hc] at h2
    have hk : srvName .html n = n.toLower := rfl
    rw [hk] at h2
    have hbn : isBooleanAttr n.toLower = true := List.contains_iff_mem.mpr hn
    have hcov : boolCovered .html tag false n.toLower v = true := by
      unfold boolCovered
      rw [hbn, ht]
      cases v <;> first | rfl | cases hv
    unfold srvAttrVal at h2
    obtain ⟨w, hw, h2⟩ := E.bind_ok h2
    refine ⟨w, hw, ?_⟩
    dsimp only at h2
    have hk2 : srvName .html n.toLower = n.toLower := lower_idem n
    rw [hcov, hk2, hbn] at h2
    simp only [Bool.true_and] at h2
    by_cases hz : (S.string? w == some "") = true
    · rw [ite_eq_left hz] at h2
      simp only [serializeAttr, hu, ↓reduceIte] at h2
      rw [h0 w (by simpa using hz)]
      simpa using (E.pure_ok h2).symm
    · rw [ite_eq_right hz] at h2
      have hz' : (S.string? w != some "") = true := by simpa using hz
      simp only [serializeAttr, isHtml, Bool.true_and, Bool.true_or, hz', Bool.and_true, ↓reduceIte] at h2
      split at h2
      · rename_i hu; rw [hu]; exact (E.pure_ok h2).symm
      · rename_i hu
        rw [Bool.not_eq_true] at hu
        split at h2
        · rename_i hu'; rw [hu']; simpa [hu] using (E.pure_ok h2).symm
        · rename_i hu'; rw [Bool.not_eq_true] at hu'; rw [hu, hu']; exact (E.pure_ok h2).symm

/-- **A name of the alias table that is no boolean attribute name is serialized under its lowercased name too**
    (attr.runtime.alias-case): `srcObject`, and `defaultValue` and `defaultChecked` in another spelling than this
    one. The output is the String of the value, and nothing for undefined and null. -/
theorem server_alias_plain {tag : String} {pre post : List Pkg02Markup09.Item} {n : String} {v : AVal} {sc : Scope V}
    {as : List (String × String)} (h : serverAttrs S .html tag (pre ++ (n, v) :: post) sc = .ok as)
    (hv : isStatic v = false) (hb : n.toLower ∈ tableNames) (hn : n.toLower ∉ booleanNames)
    (hp : ∀ i ∈ post, writes .html n.toLower i = false) :
    ∃ w, attrValue S.srv sc v = .ok w ∧ (S.nullish w = true → as.lookup n.toLower = none) ∧
      (S.nullish w = false → ∃ s, S.text w = .ok s ∧ as.lookup n.toLower = some s) := by
  have hk : ∀ b ∈ tableNames, b ∉ booleanNames →
      isBooleanAttr b = false ∧ b ≠ "hidden" ∧ b ≠ "translate" ∧ b ≠ "class" ∧ b ≠ "style" := by decide
  obtain ⟨h1, h2, h3, h4, h5⟩ := hk _ hb hn
  have hl : srvName .html n = n.toLower := rfl
  have hw : writes .html (srvName .html n) (n, v) = true := by
    simp [writes, table_event hb, hl, h4, h5]
  have h6 := server_attr S h hw (by rintro rfl; cases hv) (by rwa [hl])
  rw [hl] at h6
  exact outcome_plain S ⟨h1, h2, h3⟩ (by rw [← hl]; exact srvName_twice _ _) h6

end SvelteSSR.Pkg02Markup09
