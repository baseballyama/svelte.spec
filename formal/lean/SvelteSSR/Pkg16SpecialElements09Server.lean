/-
  Annex D.7 (SvelteSSR), package "16-special-elements-09", server output: the attributes of a `svelte:element`
  in the output of server rendering (svelte-element.attributes, svelte-element.create).

  Server rendering applies the start tag of a `svelte:element` as that of a regular element with a spread
  attribute (sec-svelte-element, sec-spread-attributes). `dynAttrs` is that rule for any start tag;
  * `dyn_with_spread`: it gives the attributes of the regular element that has the same start tag and one more
    spread attribute, of an object without properties; `dyn_spread_eq`: with a spread attribute of its own, those
    of the regular element;
  * `dyn_attrs`: exactly which attributes these are;
  * `dyn_attr`: an attribute of the source is serialized with SerializeAttribute, and an attribute whose value is
    a function is omitted; the value of an attribute without a value is `true`.
-/
import SvelteSSR.Pkg19CustomElements08Names

namespace SvelteSSR.Pkg16SpecialElements09

open SvelteCore SvelteRender SvelteSSR SvelteElements SvelteElements.CE.Full SvelteSSR.Pkg19CustomElements08

variable {V : Type} (S : XCtx V) (ns : Ns) (tag : String)

/-- The attributes of the start tag of a `svelte:element` with the tag name `tag` in the namespace `ns`, on the
    server (svelte-element.attributes): the merged object of its attributes and spread attributes, without
    functions and omitted names, serialized (attr.server.spread). `class`, `style` and the directives are those of
    `srvTag`. -/
def dynAttrs (items : List Item) (sc : Scope V) : R V (List (String × String)) := do
  let es ← mapR (srvEntries S ns sc) items
  let os ← mapR (entryOut S ns (isCE ns tag items)) ((mergeAll es.flatten).filter (kept S))
  pure (os.filterMap fun o => o.2.map (o.1, ·))

/-- With a spread attribute, a `svelte:element` has the attributes of the regular element
    (svelte-element.attributes). -/
theorem dyn_spread_eq {items : List Item} (hs : items.any Item.isSpread = true) (sc : Scope V) :
    dynAttrs S ns tag items sc = srvAttrs S ns tag items sc := by
  unfold srvAttrs; rw [ite_eq_left hs]; rfl

theorem mapR_snoc {α β : Type} (f : α → R V β) (x : α) {b : β} (h : f x = .ok b) : ∀ l : List α,
    mapR f (l ++ [x]) = (mapR f l >>= fun bs => pure (bs ++ [b]))
  | [] => by simp only [List.nil_append, mapR, h]; rfl
  | a :: l => by
    simp only [List.cons_append, mapR, mapR_snoc f x h l]
    cases f a with
    | error e => rfl
    | ok y => cases mapR f l <;> rfl

/-- **The attributes of a `svelte:element` are those of a regular element with a spread attribute**
    (svelte-element.attributes, svelte-element.create), on the server: they are the attributes of the regular
    element with the same start tag and a spread attribute `{...e}` whose object has no properties, for every
    start tag, and an exception is the same. -/
theorem dyn_with_spread (items : List Item) (sc : Scope V) {e : Js} {o : V} (he : S.eval sc e = .ok o)
    (hp : S.props o = .ok []) :
    srvAttrs S ns tag (items ++ [.spread e]) sc = dynAttrs S ns tag items sc := by
  rw [← dyn_spread_eq S ns tag (by simp [Item.isSpread])]
  have h1 : srvEntries S ns sc (.spread e) = .ok [] := by simp only [srvEntries, he]; show (S.props o >>= _) = _; rw [hp]; rfl
  have h2 : isCE ns tag (items ++ [.spread e]) = isCE ns tag items := by simp [isCE, hasIs]
  unfold dynAttrs
  rw [h2, mapR_snoc _ _ h1]
  cases mapR (srvEntries S ns sc) items with
  | error x => rfl
  | ok es =>
    show (mapR _ ((mergeAll (es ++ [[]]).flatten).filter _) >>= _) = _
    simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
    rfl

variable {S ns tag} {items : List Item} {sc : Scope V} {as : List (String × String)}

/-- Exactly which attributes the output has (svelte-element.attributes): `nm="s"` if and only if some key `k` has
    the last value `v` among the attributes and spread properties `es` in source order, `v` is no function and `k`
    is not omitted, `nm` is the name of `k` in the output, and SerializeAttribute of `v` is `s`. -/
theorem dyn_attrs (h : dynAttrs S ns tag items sc = .ok as) :
    ∃ es, mapR (srvEntries S ns sc) items = .ok es ∧
      ∀ nm s, (nm, s) ∈ as ↔ ∃ k v, lastValue k es.flatten = some v ∧ kept S (k, v) = true ∧
        nm = spreadName ns (isCE ns tag items) k ∧ outValue S ns nm v = .ok (some s) := by
  unfold dynAttrs at h
  obtain ⟨es, he, h⟩ := E.bind_ok h
  obtain ⟨os, ho, h⟩ := E.bind_ok h
  cases h
  refine ⟨es, he, fun nm s => ?_⟩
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

/-- **An attribute of a `svelte:element` in the output** (svelte-element.attributes): for an attribute `n` that no
    later attribute or spread property replaces, with the value `w` (`true` without a value):
    * if `w` is no function and the name is not omitted, the output has the attribute exactly with the text that
      SerializeAttribute gives for `w`, if it gives one;
    * if `w` is a function, the key `srvName ns n` has no attribute: every attribute of the output comes from
      another key. -/
theorem dyn_attr {pre post : List Item} {n : String} {v : AVal} (hi : items = pre ++ .plain (.attr n v) :: post)
    (hl : ∀ i ∈ post, ¬ Gives S ns sc (srvName ns n) i) (h : dynAttrs S ns tag items sc = .ok as) :
    ∃ w, attrValue S.srv sc v = .ok w ∧ (v = .bool → w = S.true_) ∧
      (kept S (srvName ns n, w) = true → ∀ s,
        outValue S ns (spreadName ns (isCE ns tag items) (srvName ns n)) w = .ok (some s) →
          (spreadName ns (isCE ns tag items) (srvName ns n), s) ∈ as) ∧
      (S.isFn w = true → ∀ nm s, (nm, s) ∈ as → ∃ k, k ≠ srvName ns n ∧
        nm = spreadName ns (isCE ns tag items) k) := by
  subst hi
  obtain ⟨es, hes, hall⟩ := dyn_attrs h
  obtain ⟨la, lb, _, hb, rfl⟩ := mapR_append _ pre _ _ hes
  obtain ⟨ws, wp, hws, hwp, rfl⟩ := mapR_cons hb
  simp only [srvEntries] at hws
  obtain ⟨w, hw, hws⟩ := E.bind_ok hws
  cases hws
  have hlast : lastValue (srvName ns n) (la ++ [(srvName ns n, w)] :: wp).flatten = some w := by
    have e : (la ++ [(srvName ns n, w)] :: wp).flatten = la.flatten ++ (srvName ns n, w) :: wp.flatten := by simp
    rw [e]
    refine lastValue_mid fun p hp hk => ?_
    obtain ⟨l, hl', hp⟩ := List.mem_flatten.mp hp
    obtain ⟨i, hi, hie⟩ := mapR_from hwp l hl'
    exact hl i hi (hk ▸ srvEntries_gives S ns sc hie p hp)
  refine ⟨w, hw, ?_, fun hk s hs => (hall _ _).mpr ⟨_, w, hlast, hk, rfl, hs⟩, fun hf nm s hm => ?_⟩
  · rintro rfl; cases hw; rfl
  · obtain ⟨k, v', h1, h2, h3, -⟩ := (hall nm s).mp hm
    refine ⟨k, ?_, h3⟩
    rintro rfl
    rw [hlast] at h1; cases h1
    simp [kept, hf] at h2

/-! ## Example -/

/-- `<svelte:element this="p" data-x data-f={() => {}} data-n={1}>`, with functions as values that are omitted: the
    output has `data-x="true"` and `data-n="1"` (svelte-element.attributes). -/
example (S : XCtx V) (sc : Scope V) (f one : V) (ef e1 : Js) (h1 : S.eval sc ef = .ok f) (h2 : S.eval sc e1 = .ok one)
    (hf : S.isFn f = true) (ht : S.isFn S.true_ = false) (hn : S.isFn one = false)
    (s1 : outValue S .html "data-x" S.true_ = .ok (some "true")) (s2 : outValue S .html "data-n" one = .ok (some "1")) :
    dynAttrs S .html "p" [.plain (.attr "data-x" .bool), .plain (.attr "data-f" (.expr ef)),
      .plain (.attr "data-n" (.expr e1))] sc = .ok [("data-x", "true"), ("data-n", "1")] := by
  have n1 : srvName .html "data-x" = "data-x" := by decide +kernel
  have n2 : srvName .html "data-f" = "data-f" := by decide +kernel
  have n3 : srvName .html "data-n" = "data-n" := by decide +kernel
  have n4 : ∀ b, spreadName .html b "data-x" = "data-x" := by intro b; cases b <;> decide +kernel
  have n5 : ∀ b, spreadName .html b "data-n" = "data-n" := by intro b; cases b <;> decide +kernel
  have k1 : Pkg11Bindings04.skipName "data-x" = false := by decide +kernel
  have k3 : Pkg11Bindings04.skipName "data-n" = false := by decide +kernel
  have h0 : attrValue S.srv sc .bool = .ok S.true_ := rfl
  have h1' : attrValue S.srv sc (.expr ef) = .ok f := h1
  have h2' : attrValue S.srv sc (.expr e1) = .ok one := h2
  have hfil : List.filter (kept S) [("data-x", S.true_), ("data-f", f), ("data-n", one)] =
      [("data-x", S.true_), ("data-n", one)] := by simp [kept, hf, ht, hn, k1, k3]
  have hm : mergeAll [("data-x", S.true_), ("data-f", f), ("data-n", one)] =
      [("data-x", S.true_), ("data-f", f), ("data-n", one)] := by simp [mergeAll]
  unfold dynAttrs
  simp only [mapR, srvEntries, h0, h1', h2', n1, n2, n3, bind, Except.bind, pure, Except.pure, List.flatten_cons,
    List.flatten_nil, List.cons_append, List.nil_append, hm,
    hfil]
  simp [entryOut, n4, n5, bind, Except.bind, pure, Except.pure, s1, s2]

end SvelteSSR.Pkg16SpecialElements09
