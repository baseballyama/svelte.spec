/-
  Annex D.7 (SvelteSSR), package "19-custom-elements-08": the names of the attributes that a spread
  attribute gives on the server (ce.data.server-spread-case).

  * `spread_attrs`: the attributes of a start tag with a spread attribute are exactly the entries of the merged
    object that attr.server.spread keeps, each serialized with SerializeAttribute under the name `spreadName`;
  * `spread_custom_element`, `spread_html`, `spread_foreign`: for a property of a spread attribute, that name
    is its key as written on a custom element (and in SVG and MathML), and its key in lower case on another
    HTML element;
  * `custom_element_names`, `html_names`: the same for every attribute of the output;
  * `html_attr`: the attribute is in the text of the HTML under this name.
-/
import SvelteSSR.Pkg19CustomElements08

namespace SvelteSSR.Pkg19CustomElements08

open SvelteCore SvelteRender SvelteSSR SvelteElements SvelteElements.CE.Full

variable {V : Type}

/-! ## The merged object -/

/-- The value of the last entry with a key: what an object has after `{ ...a, k: v, ...b }`. -/
def lastValue (k : String) (es : List (String × V)) : Option V :=
  (es.reverse.find? fun p => p.1 == k).map (·.2)

theorem mergeAll_append (es : List (String × V)) (p : String × V) :
    mergeAll (es ++ [p]) = (mergeAll es).filter (fun q => q.1 != p.1) ++ [p] := by
  simp [mergeAll, List.foldl_append]

theorem mem_merge_reverse (k : String) (v : V) : ∀ es : List (String × V),
    (k, v) ∈ mergeAll es.reverse ↔ (es.find? fun p => p.1 == k).map (·.2) = some v
  | [] => by simp [mergeAll]
  | (k', v') :: es => by
    rw [List.reverse_cons, mergeAll_append, List.mem_append, List.mem_filter, mem_merge_reverse k v es,
      List.find?_cons]
    by_cases h : k' = k
    · subst h; simp [eq_comm]
    · have h' : (k' == k) = false := by simpa using h
      simp [h', Ne.symm h]

/-- The merged object has, for each key, the last value. -/
theorem mem_merge (k : String) (v : V) (es : List (String × V)) :
    (k, v) ∈ mergeAll es ↔ lastValue k es = some v := by
  have h := mem_merge_reverse k v es.reverse
  rwa [List.reverse_reverse] at h

theorem lastValue_mid {k : String} {v : V} {a b : List (String × V)} (h : ∀ p ∈ b, p.1 ≠ k) :
    lastValue k (a ++ (k, v) :: b) = some v := by
  unfold lastValue
  have hb : (b.reverse.find? fun p => p.1 == k) = none := by
    rw [List.find?_eq_none]
    intro p hp
    simpa using h p (List.mem_reverse.mp hp)
  simp [List.reverse_append, List.find?_append, hb]

theorem lastValue_mem {k : String} {v : V} {es : List (String × V)} (h : lastValue k es = some v) :
    (k, v) ∈ es := by
  unfold lastValue at h
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  have h1 := List.find?_some hp
  rw [beq_iff_eq] at h1
  rw [← h1]
  exact List.mem_reverse.mp (List.mem_of_find?_eq_some hp)

/-! ## `mapR` -/

theorem mapR_cons {α β : Type} {f : α → R V β} {x : α} {a : List α} {l : List β}
    (h : mapR f (x :: a) = .ok l) : ∃ y ys, f x = .ok y ∧ mapR f a = .ok ys ∧ l = y :: ys := by
  simp only [mapR] at h
  obtain ⟨y, hy, h⟩ := E.bind_ok h
  obtain ⟨ys, hys, h⟩ := E.bind_ok h
  cases h
  exact ⟨y, ys, hy, hys, rfl⟩

theorem mapR_from {α β : Type} {f : α → R V β} :
    ∀ {l : List α} {l' : List β}, mapR f l = .ok l' → ∀ b ∈ l', ∃ a ∈ l, f a = .ok b
  | [], _, h, b, hb => by cases h; cases hb
  | a :: l, _, h, b, hb => by
    obtain ⟨y, ys, hy, hys, rfl⟩ := mapR_cons h
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨a, List.mem_cons_self .., hy⟩
    · obtain ⟨a', ha', he⟩ := mapR_from hys b hb
      exact ⟨a', List.mem_cons_of_mem _ ha', he⟩

theorem mapR_to {α β : Type} {f : α → R V β} :
    ∀ {l : List α} {l' : List β}, mapR f l = .ok l' → ∀ a ∈ l, ∃ b ∈ l', f a = .ok b
  | [], _, _, _, ha => by cases ha
  | x :: l, _, h, a, ha => by
    obtain ⟨y, ys, hy, hys, rfl⟩ := mapR_cons h
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨y, List.mem_cons_self .., hy⟩
    · obtain ⟨b, hb, he⟩ := mapR_to hys a ha
      exact ⟨b, List.mem_cons_of_mem _ hb, he⟩

theorem mapR_append {α β : Type} (f : α → R V β) : ∀ (a b : List α) (l : List β),
    mapR f (a ++ b) = .ok l → ∃ la lb, mapR f a = .ok la ∧ mapR f b = .ok lb ∧ l = la ++ lb
  | [], b, l, h => ⟨[], l, rfl, h, rfl⟩
  | x :: a, b, l, h => by
    obtain ⟨y, ys, hy, hys, rfl⟩ := mapR_cons h
    obtain ⟨la, lb, h1, h2, rfl⟩ := mapR_append f a b ys hys
    exact ⟨y :: la, lb, by simp only [mapR, hy, h1]; rfl, h2, rfl⟩

/-! ## Start tags -/

section tag
variable (S : XCtx V) (ns : Ns) (tag : String) (sc : Scope V)

/-- SerializeAttribute under the output name `nm` (sec-serializeattribute). -/
abbrev outValue (nm : String) (v : V) : R V (Option String) :=
  serializeAttr S.toSCtx (isHtml ns && isBooleanAttr nm) nm v

/-- **The attributes of a server start tag with a spread attribute** (attr.server.spread,
    ce.data.server-spread-case): there are entries `es` of the items in source order such that the output has
    an attribute `nm="s"` exactly when some key `k` has the last value `v` among them, the entry is kept, `nm`
    is `spreadName` of `k`, and SerializeAttribute of `v` is `s`. -/
theorem spread_attrs {items : List Item} {t : Tag V} (hs : items.any Item.isSpread = true)
    (h : srvTag S ns tag items sc = .ok t) :
    ∃ es, mapR (srvEntries S ns sc) items = .ok es ∧
      ∀ nm s, (nm, s) ∈ t.d.attrs ↔ ∃ k v, lastValue k es.flatten = some v ∧ kept S (k, v) = true ∧
        nm = spreadName ns (isCE ns tag items) k ∧ outValue S ns nm v = .ok (some s) := by
  unfold srvTag at h
  obtain ⟨as, ha, h⟩ := E.bind_ok h
  obtain ⟨acc, _, h⟩ := E.bind_ok h
  cases h
  unfold srvAttrs at ha
  rw [hs] at ha
  simp only [ite_true] at ha
  obtain ⟨es, he, ha⟩ := E.bind_ok ha
  obtain ⟨os, ho, ha⟩ := E.bind_ok ha
  cases ha
  refine ⟨es, he, fun nm s => ?_⟩
  show (nm, s) ∈ os.filterMap (fun o => o.2.map (o.1, ·)) ↔ _
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨nm', o⟩, hm, hp⟩
    obtain ⟨⟨k, v⟩, hkv, hf⟩ := mapR_from ho _ hm
    unfold entryOut at hf
    obtain ⟨s', hs', hf⟩ := E.bind_ok hf
    cases hf
    obtain ⟨s'', rfl, hp⟩ := Option.map_eq_some_iff.mp hp
    cases hp
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hkv
    exact ⟨k, v, (mem_merge k v _).mp h1, h2, rfl, hs'⟩
  · rintro ⟨k, v, h1, h2, rfl, h3⟩
    obtain ⟨b, hb, hf⟩ := mapR_to ho (k, v) (List.mem_filter.mpr ⟨(mem_merge k v _).mpr h1, h2⟩)
    unfold entryOut at hf
    obtain ⟨s', hs', hf⟩ := E.bind_ok hf
    have he : (.ok s' : R V (Option String)) = .ok (some s) := hs'.symm.trans h3
    cases he
    cases hf
    exact ⟨_, hb, rfl⟩

/-- An item gives the key `k` to the merged object: an attribute of the source whose name in lower case (in
    HTML) is `k`, or a spread attribute whose object has a property `k`. -/
def Gives (k : String) : Item → Prop
  | .plain (.attr n _) => srvName ns n = k
  | .plain _ => False
  | .spread e => ∃ o ps, S.eval sc e = .ok o ∧ S.props o = .ok ps ∧ ∃ v, (k, v) ∈ ps

theorem srvEntries_gives {i : Item} {ws : List (String × V)} (h : srvEntries S ns sc i = .ok ws) :
    ∀ w ∈ ws, Gives S ns sc w.1 i := by
  intro w hw
  match i with
  | .plain (.attr n v) =>
    simp only [srvEntries] at h
    obtain ⟨o, _, h⟩ := E.bind_ok h
    cases h
    rw [List.mem_singleton] at hw
    rw [hw]; exact rfl
  | .plain (.event _ _) | .plain (.classAttr _ _) | .plain (.styleAttr _) | .plain (.classDir _ _)
  | .plain (.styleDir _ _ _) => simp only [srvEntries] at h; cases h; cases hw
  | .spread e =>
    simp only [srvEntries] at h
    obtain ⟨o, ho, h⟩ := E.bind_ok h
    obtain ⟨ps, hps, h⟩ := E.bind_ok h
    cases h
    exact ⟨o, ps, ho, hps, w.2, (List.mem_filter.mp hw).1⟩

/-- **A property of a spread attribute on the server** (ce.data.server-spread-case, attr.server.spread): in
    any start tag, whatever comes before and after the spread attribute, a property `k` with the value `v`
    is written under the name `spreadName` with SerializeAttribute of `v`, unless it is omitted (`kept`) or
    a later property or attribute has the same key. (`class` and `style` are not attributes of
    this list; they are in the output under these names.) -/
theorem server_spread {pre post : List Item} {e : Js} {t : Tag V} {o : V} {p1 p2 : List (String × V)}
    {k : String} {v : V} {s : String}
    (h : srvTag S ns tag (pre ++ .spread e :: post) sc = .ok t)
    (he : S.eval sc e = .ok o) (hp : S.props o = .ok (p1 ++ (k, v) :: p2))
    (hc : k ≠ "class" ∧ k ≠ "style") (hk : kept S (k, v) = true)
    (h1 : ∀ q ∈ p2, q.1 ≠ k) (h2 : ∀ i ∈ post, ¬ Gives S ns sc k i)
    (hs : outValue S ns (spreadName ns (isCE ns tag (pre ++ .spread e :: post)) k) v = .ok (some s)) :
    (spreadName ns (isCE ns tag (pre ++ .spread e :: post)) k, s) ∈ t.d.attrs := by
  obtain ⟨es, hes, hall⟩ := spread_attrs S ns tag sc (by simp [Item.isSpread]) h
  refine (hall _ _).mpr ⟨k, v, ?_, hk, rfl, hs⟩
  obtain ⟨la, lb, _, hb, rfl⟩ := mapR_append _ pre _ _ hes
  obtain ⟨ws, wp, hws, hwp, rfl⟩ := mapR_cons hb
  simp only [srvEntries] at hws
  obtain ⟨o', ho', hws⟩ := E.bind_ok hws
  rw [he] at ho'; cases ho'
  obtain ⟨ps', hps', hws⟩ := E.bind_ok hws
  rw [hp] at hps'; cases hps'
  cases hws
  have hkc : ((k != "class") && (k != "style")) = true := by simp [hc.1, hc.2]
  have hl : (la ++ ((p1 ++ (k, v) :: p2).filter fun p => p.1 != "class" && p.1 != "style") :: wp).flatten =
      (la.flatten ++ p1.filter fun p => p.1 != "class" && p.1 != "style") ++
        (k, v) :: ((p2.filter fun p => p.1 != "class" && p.1 != "style") ++ wp.flatten) := by
    simp only [List.filter_append, List.filter_cons, hkc, ite_true, List.flatten_append, List.flatten_cons,
      List.append_assoc, List.cons_append]
  rw [hl]
  refine lastValue_mid fun w hwm => ?_
  rcases List.mem_append.mp hwm with hwm | hwm
  · exact h1 w (List.mem_filter.mp hwm).1
  · obtain ⟨ws', hws', hwm⟩ := List.mem_flatten.mp hwm
    obtain ⟨i, hi, hie⟩ := mapR_from hwp ws' hws'
    intro hn
    exact h2 i hi (hn ▸ srvEntries_gives S ns sc hie w hwm)

/-- **ce.data.server-spread-case**, custom elements: on an HTML element whose name contains `-` or that has
    an `is` attribute, the property `k` of a spread attribute is written under the name `k`, with its case
    preserved. -/
theorem spread_custom_element {pre post : List Item} {e : Js} {t : Tag V} {o : V}
    {p1 p2 : List (String × V)} {k : String} {v : V} {s : String}
    (hce : isCE .html tag (pre ++ .spread e :: post) = true)
    (h : srvTag S .html tag (pre ++ .spread e :: post) sc = .ok t)
    (he : S.eval sc e = .ok o) (hp : S.props o = .ok (p1 ++ (k, v) :: p2))
    (hc : k ≠ "class" ∧ k ≠ "style") (hk : kept S (k, v) = true)
    (h1 : ∀ q ∈ p2, q.1 ≠ k) (h2 : ∀ i ∈ post, ¬ Gives S .html sc k i)
    (hs : outValue S .html k v = .ok (some s)) : (k, s) ∈ t.d.attrs := by
  have hn : spreadName .html true k = k := rfl
  have := server_spread S .html tag sc (s := s) h he hp hc hk h1 h2
  rw [hce, hn] at this
  exact this hs

/-- **ce.data.server-spread-case**, other HTML elements: the property `k` is written under the name `k` in
    lower case. -/
theorem spread_html {pre post : List Item} {e : Js} {t : Tag V} {o : V}
    {p1 p2 : List (String × V)} {k : String} {v : V} {s : String}
    (hce : isCE .html tag (pre ++ .spread e :: post) = false)
    (h : srvTag S .html tag (pre ++ .spread e :: post) sc = .ok t)
    (he : S.eval sc e = .ok o) (hp : S.props o = .ok (p1 ++ (k, v) :: p2))
    (hc : k ≠ "class" ∧ k ≠ "style") (hk : kept S (k, v) = true)
    (h1 : ∀ q ∈ p2, q.1 ≠ k) (h2 : ∀ i ∈ post, ¬ Gives S .html sc k i)
    (hs : outValue S .html k.toLower v = .ok (some s)) : (k.toLower, s) ∈ t.d.attrs := by
  have hn : spreadName .html false k = k.toLower := rfl
  have := server_spread S .html tag sc (s := s) h he hp hc hk h1 h2
  rw [hce, hn] at this
  exact this hs

/-- On an element in the SVG or MathML namespace the key is kept as well (attr.server.serialize). -/
theorem spread_foreign {pre post : List Item} {e : Js} {t : Tag V} {o : V}
    {p1 p2 : List (String × V)} {k : String} {v : V} {s : String} (hns : isHtml ns = false)
    (h : srvTag S ns tag (pre ++ .spread e :: post) sc = .ok t)
    (he : S.eval sc e = .ok o) (hp : S.props o = .ok (p1 ++ (k, v) :: p2))
    (hc : k ≠ "class" ∧ k ≠ "style") (hk : kept S (k, v) = true)
    (h1 : ∀ q ∈ p2, q.1 ≠ k) (h2 : ∀ i ∈ post, ¬ Gives S ns sc k i)
    (hs : outValue S ns k v = .ok (some s)) : (k, s) ∈ t.d.attrs := by
  have hn : ∀ b, spreadName ns b k = k := fun _ => by simp [spreadName, hns]
  have := server_spread S ns tag sc (s := s) h he hp hc hk h1 h2
  rw [hn] at this
  exact this hs

/-- **Every attribute name of a custom element** (ce.data.server-spread-case): with a spread attribute, the
    name is the key of a property of a spread attribute, unchanged, or the name of an attribute of the source
    in lower case. -/
theorem custom_element_names {items : List Item} {t : Tag V} (hs : items.any Item.isSpread = true)
    (hce : isCE .html tag items = true) (h : srvTag S .html tag items sc = .ok t) :
    ∀ p ∈ t.d.attrs, ∃ i ∈ items, Gives S .html sc p.1 i := by
  obtain ⟨es, hes, hall⟩ := spread_attrs S .html tag sc hs h
  rintro ⟨nm, s⟩ hp
  obtain ⟨k, v, hl, _, rfl, _⟩ := (hall _ _).mp hp
  obtain ⟨ws, hws, hm⟩ := List.mem_flatten.mp (lastValue_mem hl)
  obtain ⟨i, hi, hie⟩ := mapR_from hes ws hws
  rw [hce]
  exact ⟨i, hi, srvEntries_gives S .html sc hie _ hm⟩

/-- **Every attribute name of another HTML element** (ce.data.server-spread-case): with a spread attribute,
    the name is such a key in lower case. -/
theorem html_names {items : List Item} {t : Tag V} (hs : items.any Item.isSpread = true)
    (hce : isCE .html tag items = false) (h : srvTag S .html tag items sc = .ok t) :
    ∀ p ∈ t.d.attrs, ∃ k, p.1 = k.toLower ∧ ∃ i ∈ items, Gives S .html sc k i := by
  obtain ⟨es, hes, hall⟩ := spread_attrs S .html tag sc hs h
  rintro ⟨nm, s⟩ hp
  obtain ⟨k, v, hl, _, rfl, _⟩ := (hall _ _).mp hp
  obtain ⟨ws, hws, hm⟩ := List.mem_flatten.mp (lastValue_mem hl)
  obtain ⟨i, hi, hie⟩ := mapR_from hes ws hws
  rw [hce]
  exact ⟨k, rfl, i, hi, srvEntries_gives S .html sc hie _ hm⟩

/-- The attributes that the start tag has in the HTML are those of `t.d.attrs`, with the names as they are:
    `Out.dnode` writes them with `dAttrs`, and `serList` writes a name unchanged. -/
theorem dnode_attr {L : Type} (M : Markers) (t : Tag V) (kids : List (Out V)) (k s : String)
    (h : (k, s) ∈ t.d.attrs) :
    ∃ as cs, (Out.el ns tag t kids).dnode (L := L) M = [.element ns tag.toList as [] cs] ∧
      (k.toList, s.toList) ∈ as := by
  refine ⟨_, _, rfl, ?_⟩
  unfold dAttrs
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨(k, s), h, rfl⟩))

/-- **The attribute in the text of the HTML** (ce.data.server-spread-case): the serialization of the element
    contains ` k="s"`, with the name `k` as it is and `s` escaped (SerializeAttribute step 6), inside its start
    tag: only attributes stand between the tag name and it. -/
theorem html_attr {L : Type} (M : Markers) (t : Tag V) (kids : List (Out V)) (k s : String)
    (h : (k, s) ∈ t.d.attrs) :
    ∃ as bs rest, serList ((Out.el ns tag t kids).dnode (L := L) M) =
      '<' :: tag.toList ++ serAttrs as ++ (' ' :: k.toList ++ '=' :: '"' :: escAttr s.toList ++ ['"']) ++
        serAttrs bs ++ '>' :: rest := by
  obtain ⟨as, cs, he, hm⟩ := dnode_attr (L := L) ns tag M t kids k s h
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hm
  refine ⟨a, b, if voidIn ns tag.toList then [] else (if rawIn ns tag.toList then rawText cs
    else preLF ns tag.toList cs ++ serList cs) ++ '<' :: '/' :: tag.toList ++ ['>'], ?_⟩
  rw [he]
  simp only [serList, serNode, serAttrs, serAttr, List.flatMap_append, List.flatMap_cons, List.append_assoc,
    List.cons_append, List.nil_append, List.append_nil]

end tag

end SvelteSSR.Pkg19CustomElements08
