/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-05": the event attributes of a start tag and of
  an evaluated template.

  * `target_cases`: the type and the options of an event attribute
    (renderer.event.capture);
  * `late_tag`, `merged_tag`: what `evsX` gives for a start tag without and with a spread;
  * `eval_tags`: every element of an evaluated template has the listeners of a start tag of a component whose
    renderer is the one that the calls for the element are made on.
-/
import SvelteElements.Pkg22CustomRenderers05Life

namespace SvelteElements.Pkg22CustomRenderers05

open SvelteCore SvelteRender SvelteRender.Unify SvelteRender.BindEventsExt
open SvelteElements (NewKind Rd place)
open SvelteRender.BindEventsExt.Markup (merge oget lastOf merge_last)
open SvelteRender.Pkg12Events02 (eventAttributeTarget startsWithOn)
open SvelteElements.Pkg22CustomRenderers03
open SvelteElements.Pkg22CustomRenderers04

set_option autoImplicit false

variable {V : Type} (c : CfgE V)

/-! ## Names -/

theorem on_toList {name : String} (h : startsWithOn name = true) : ∃ t : List Char, name.toList = 'o' :: 'n' :: t := by
  obtain ⟨t, ht⟩ := List.isPrefixOf_iff_prefix.mp h
  exact ⟨t, ht.symm⟩

/-- **The type and the options of an event attribute** (renderer.event.capture): for a name `on` followed by
    `t`: if the name ends with `capture` and is neither `ongotpointercapture` nor `onlostpointercapture`, the type
    is the name without `on` and without this suffix, with its case, and the option `capture` is true; otherwise
    the type is `t`, with its case, and `capture` is false. -/
theorem target_cases (name t : String) (h : name = "on" ++ t) :
    (∀ u, t = u ++ "capture" → name ≠ "ongotpointercapture" → name ≠ "onlostpointercapture" →
      eventAttributeTarget name = ⟨u, true⟩) ∧
    ((name = "ongotpointercapture" ∨ name = "onlostpointercapture" ∨ ∀ u, t ≠ u ++ "capture") →
      eventAttributeTarget name = ⟨t, false⟩) := by
  have hl : name.toList.drop 2 = t.toList := by rw [h, String.toList_append]; rfl
  have hne : ∀ s : String, name ≠ "on" ++ s → (t.toList != s.toList) = true := by
    intro s hs
    rw [bne_iff_ne]
    intro he
    exact hs (by rw [h, String.toList_inj.mp he])
  constructor
  · intro u hu h1 h2
    have hs : "capture".toList.isSuffixOf t.toList = true := by
      rw [List.isSuffixOf_iff_suffix, hu, String.toList_append]; exact List.suffix_append ..
    unfold eventAttributeTarget
    dsimp only
    rw [hl, hs, hne "gotpointercapture" h1, hne "lostpointercapture" h2]
    simp only [Bool.and_self, ite_true]
    have : t.toList.take (t.toList.length - 7) = u.toList := by
      rw [hu, String.toList_append, List.length_append, show "capture".toList.length = 7 from rfl, Nat.add_sub_cancel,
        List.take_left']
      rfl
    rw [this, String.ofList_toList]
  · intro hc
    have hf : ("capture".toList.isSuffixOf t.toList && t.toList != "gotpointercapture".toList &&
        t.toList != "lostpointercapture".toList) = false := by
      have tl : ∀ s : String, name = "on" ++ s → t = s := by
        intro s hs
        have : (name.toList.drop 2) = s.toList := by rw [hs, String.toList_append]; rfl
        exact String.toList_inj.mp (hl.symm.trans this)
      rcases hc with hc | hc | hc
      · rw [tl "gotpointercapture" hc]; decide +kernel
      · rw [tl "lostpointercapture" hc]; decide +kernel
      · have : "capture".toList.isSuffixOf t.toList = false := by
          rw [Bool.eq_false_iff]
          intro hs
          obtain ⟨u, hu⟩ := List.isSuffixOf_iff_suffix.mp hs
          refine hc (String.ofList u) (String.toList_inj.mp ?_)
          rw [String.toList_append, String.toList_ofList]; exact hu.symm
        rw [this]; rfl
    unfold eventAttributeTarget
    dsimp only
    rw [hl, hf]
    simp [String.ofList_toList]

/-! ## Start tags -/

/-- The name of an item that is an event attribute, with its handler expression. -/
def evItem : AttrItem → Option (String × Js)
  | .attribute a => if isEv a then a.value.singleExpression?.map fun e => (a.name, e) else none
  | _ => none

theorem lateEvs_eq (sc : EScope V) : ∀ its : List AttrItem,
    lateEvs sc its = (its.filterMap evItem).map fun p => (p.1, .late p.2 sc)
  | [] => rfl
  | .attribute a :: its => by
    unfold lateEvs
    rw [lateEvs_eq sc its, List.filterMap_cons]
    cases he : a.value.singleExpression? with
    | none => simp [evItem, he]
    | some e => cases hi : isEv a <;> simp [evItem, he, hi]
  | .spread _ _ :: its | .directive _ :: its | .attach _ _ :: its => by
    unfold lateEvs
    rw [lateEvs_eq sc its]; rfl

variable {c}

/-- **An element without a spread attribute** (renderer.event.listener): what its start tag says about listeners
    is its event attributes, in order, each with its expression and the scope, whatever the value is; their
    names are distinct. -/
theorem late_tag {dyn : Bool} {sc : EScope V} {its : List AttrItem} {ev : Evs V} (h : evsX c dyn sc its = .ok ev)
    (hm : spreadMode dyn its = false) :
    ev.merged = false ∧ ev.names.Nodup ∧ ev.hs = (its.filterMap evItem).map fun p => (p.1, .late p.2 sc) := by
  unfold evsX at h
  rw [hm] at h
  simp only [Bool.false_eq_true, ite_false] at h
  split at h
  · rename_i hn
    obtain ⟨hs, h1, h⟩ := E.bind_ok h
    cases E.pure_ok h1
    obtain ⟨as, _, h⟩ := E.bind_ok h
    cases E.pure_ok h
    exact ⟨rfl, hn, lateEvs_eq sc its⟩
  · obtain ⟨hs, h1, _⟩ := E.bind_ok h; cases h1

theorem keyed_mem {o : List (String × V)} (h : (o.map (·.1)).Nodup) {k : String} {v : V} : (k, v) ∈ o ↔ oget o k = some v := by
  induction o with
  | nil => simp [oget]
  | cons p o ih =>
    obtain ⟨k', v'⟩ := p
    rw [List.map_cons, List.nodup_cons] at h
    unfold oget
    by_cases hk : k' = k
    · subst hk
      simp only [beq_self_eq_true, ite_true, Option.some.injEq, List.mem_cons, Prod.mk.injEq, true_and]
      constructor
      · rintro (h' | h')
        · exact h'.symm
        · exact absurd (List.mem_map_of_mem (f := (·.1)) h') h.1
      · intro h'; exact .inl h'.symm
    · have : (k' == k) = false := beq_eq_false_iff_ne.mpr hk
      simp only [this, Bool.false_eq_true, ite_false, List.mem_cons, Prod.mk.injEq, Ne.symm hk, false_and, false_or]
      exact ih h.2

/-- **An element with a spread attribute, or a `svelte:element`** (renderer.event.spread, sec-applyspreadattributes
    step 2): its event handlers are the properties of the merged object whose key begins with `on`; the value for
    a key is the last one that an attribute or a spread property gives for it in source order (`raw`). -/
theorem merged_tag {dyn : Bool} {sc : EScope V} {its : List AttrItem} {ev : Evs V} (h : evsX c dyn sc its = .ok ev)
    (hm : spreadMode dyn its = true) :
    ev.merged = true ∧ ev.names.Nodup ∧ ∃ raw, rawVals c.x.base true sc its = .ok raw ∧
      ∀ k f, (k, f) ∈ ev.hs ↔ startsWithOn k = true ∧ ∃ v, f = .val v ∧ lastOf raw k = some v := by
  unfold evsX at h
  rw [hm] at h
  simp only [ite_true] at h
  obtain ⟨raw, h2, h⟩ := E.bind_ok h
  obtain ⟨hs, h1, h⟩ := E.bind_ok h
  cases E.pure_ok h1
  obtain ⟨as, _, h⟩ := E.bind_ok h
  cases E.pure_ok h
  have hk := Unify.Spread.keyed_merge raw
  refine ⟨rfl, ?_, raw, h2, fun k f => ?_⟩
  · show ((mergedEvs raw).map (·.1)).Nodup
    rw [mergedEvs, List.map_map]
    exact (List.filter_sublist.map _).nodup hk
  · show (k, f) ∈ mergedEvs raw ↔ _
    rw [mergedEvs, List.mem_map]
    constructor
    · rintro ⟨⟨k', v⟩, h3, h4⟩
      cases h4
      obtain ⟨h5, h6⟩ := List.mem_filter.mp h3
      exact ⟨h6, v, rfl, by rw [← merge_last]; exact (keyed_mem hk).mp h5⟩
    · rintro ⟨h3, v, rfl, h4⟩
      exact ⟨(k, v), List.mem_filter.mpr ⟨(keyed_mem hk).mpr (by rw [merge_last]; exact h4), h3⟩, rfl⟩

/-! ## Evaluated templates -/

variable (c)

/-- What an element of the renderer `q.1` says about listeners comes from a start tag, evaluated for this
    renderer; the node of a crossing and a wrapper say nothing. -/
def FromTag (q : Rd × Evs V) : Prop :=
  q.2 = Evs.none ∨ ∃ dyn sc its, evsIn c q.1 dyn sc its = .ok q.2

/-- `FromTag` for all elements of trees in content of `r`. -/
def AllTags (r : Rd) (ts : List (T V (Evs V))) : Prop := ∀ q ∈ tagsL r ts, FromTag c q

variable {c}

theorem tagsL_append (r : Rd) (a b : List (T V (Evs V))) : tagsL r (a ++ b) = tagsL r a ++ tagsL r b := by
  induction a with
  | nil => rfl
  | cons t ts ih => simp [tagsL, ih]

theorem AllTags.append {r : Rd} {a b : List (T V (Evs V))} (h1 : AllTags c r a) (h2 : AllTags c r b) : AllTags c r (a ++ b) := by
  intro q hq
  rw [tagsL_append, List.mem_append] at hq
  exact hq.elim (h1 q) (h2 q)

theorem AllTags.nil {r : Rd} : AllTags c r [] := by intro q hq; cases hq

theorem tags_pre (r : Rd) (s : KS V) (t : T V (Evs V)) : tags r (t.pre s) = tags r t := by cases t <;> rfl

theorem AllTags.pre {r : Rd} {a : List (T V (Evs V))} (h : AllTags c r a) (s : KS V) : AllTags c r (a.map (T.pre s)) := by
  have : tagsL r (a.map (T.pre s)) = tagsL r a := by
    induction a with
    | nil => rfl
    | cons t ts ih => simp only [List.map_cons, tagsL, tags_pre]; rw [ih fun q hq => h q (List.mem_append_right _ hq)]
  intro q hq; rw [this] at hq; exact h q hq

theorem allTags_marker (r : Rd) : AllTags c r [markerE c] := by intro q hq; cases hq

theorem under_elN (r : Rd) (n : String) : under r (elN n) = r := by unfold under; rw [cross_elN]; rfl

theorem AllTags.elem {r : Rd} {k : List (KS V)} {ev : Evs V} {n : String} {as : List (String × V)} {cs : List (T V (Evs V))}
    (h1 : FromTag c (r, ev)) (h2 : AllTags c (under r n) cs) : AllTags c r [.elem k ev n as cs] := by
  intro q hq
  simp only [tagsL, tags, List.append_nil, List.mem_cons] at hq
  rcases hq with rfl | hq
  · exact h1
  · exact h2 q hq

theorem crossedE_tags {r g : Rd} {ts us : List (T V (Evs V))} (h : crossedE c r g ts = .ok us) (hg : AllTags c g ts) :
    AllTags c r us := by
  unfold crossedE at h
  split at h
  · rename_i hp
    cases E.pure_ok h
    have : r = g := by
      unfold place at hp
      split at hp
      · rename_i he; exact he.symm
      · split at hp
        · cases hp
        · split at hp <;> cases hp
    subst this; exact hg
  · cases h
  · cases E.pure_ok h
    refine AllTags.elem (.inl rfl) ?_
    have : under r (crN g) = g := by unfold under; rw [cross_crN]; rfl
    rw [this]
    exact hg.append (allTags_marker g)

theorem wrapE_tags {r : Rd} {fns : Ns} {sc : EScope V} {nd : Node} {ts us : List (T V (Evs V))}
    (h : wrapE c fns sc nd ts = .ok us) (ht : AllTags c r ts) : AllTags c r us := by
  obtain ⟨w, h1, h⟩ := E.bind_ok h
  cases E.pure_ok h
  have hw : w = [] ∨ ∃ k n as cs, w = [T.elem k () (elN n) as cs] := by
    unfold wrapN at h1
    split at h1
    · split at h1
      · unfold wrapX at h1
        split at h1
        · cases E.pure_ok h1; exact .inl rfl
        · obtain ⟨vs, _, h1⟩ := E.bind_ok h1
          cases E.pure_ok h1; exact .inr ⟨_, _, _, _, rfl⟩
      · cases E.pure_ok h1; exact .inl rfl
    · cases E.pure_ok h1; exact .inl rfl
  rcases hw with rfl | ⟨k, n, as, cs, rfl⟩
  · exact ht
  · refine AllTags.elem (.inl rfl) ?_
    rw [under_elN]; exact ht

theorem evPartsE_tags {r : Rd} {ev : Part V → R V (List (T V (Evs V)))} (he : ∀ q ts, ev q = .ok ts → AllTags c r ts) :
    ∀ (ps : List (Part V)) (ts : List (T V (Evs V))), evPartsE ev ps = .ok ts → AllTags c r ts
  | [], ts, h => by cases E.pure_ok h; exact AllTags.nil
  | q :: qs, ts, h => by
    obtain ⟨a, h1, h⟩ := E.bind_ok h
    obtain ⟨b, h2, h⟩ := E.bind_ok h
    cases E.pure_ok h
    exact ((he q a h1).pre _).append (evPartsE_tags he qs b h2)

/-- The three evaluation functions at one depth. -/
def TagsAt (c : CfgE V) (n : Nat) : Prop :=
  (∀ o q ts, evFragE c n o q = .ok ts → AllTags c o.rd ts) ∧
  (∀ o f fns sc i ns ts, evRunsE c n o f fns sc i ns = .ok ts → AllTags c o.rd ts) ∧
  (∀ o f fns sc nd ts, evNodeE c n o f fns sc nd = .ok ts → AllTags c o.rd ts)

theorem tagsAt : ∀ n, TagsAt c n
  | 0 => by
    refine ⟨fun o q ts h => ?_, fun o f fns sc i ns ts h => ?_, fun o f fns sc nd ts h => ?_⟩
    · rw [evFragE] at h; cases h
    · rw [evRunsE] at h; cases h
    · rw [evNodeE] at h; cases h
  | n + 1 => by
    obtain ⟨i1, i2, i3⟩ := tagsAt n
    refine ⟨fun o q ts h => ?_, fun o f fns sc i ns ts h => ?_, fun o f fns sc nd ts h => ?_⟩
    · rw [evFragE] at h
      obtain ⟨sc, _, h⟩ := E.bind_ok h
      exact i2 _ _ _ _ _ _ _ h
    · cases ns with
      | nil => rw [evRunsE] at h; cases E.pure_ok h; exact AllTags.nil
      | cons nd rest =>
        rw [evRunsE] at h
        split at h
        · obtain ⟨s, _, h⟩ := E.bind_ok h
          obtain ⟨tl, h2, h⟩ := E.bind_ok h
          cases E.pure_ok h
          exact fun q hq => i2 _ _ _ _ _ _ _ h2 q hq
        · obtain ⟨a, h1, h⟩ := E.bind_ok h
          obtain ⟨tl, h2, h⟩ := E.bind_ok h
          cases E.pure_ok h
          exact ((i3 _ _ _ _ _ _ h1).pre _).append (i2 _ _ _ _ _ _ _ h2)
    · have hblk : ∀ ts, (do
          let ps ← planX c.x f fns sc nd
          let ts ← evPartsE (fun q => do
            let ts ← evFragE c n (ownOf c.x o nd q) q
            crossedE c o.rd (ownOf c.x o nd q).rd ts) ps
          wrapE c fns sc nd (ts ++ [markerE c])) = Except.ok ts → AllTags c o.rd ts := by
        intro ts h
        obtain ⟨ps, _, h⟩ := E.bind_ok h
        obtain ⟨us, h2, h⟩ := E.bind_ok h
        refine wrapE_tags h ((evPartsE_tags (fun q vs hv => ?_) ps us h2).append (allTags_marker _))
        obtain ⟨ws, h3, hv⟩ := E.bind_ok hv
        exact crossedE_tags hv (i1 _ _ _ h3)
      cases nd with
      | comment d => rw [evNodeE] at h; cases E.pure_ok h; intro q hq; cases hq
      | element e =>
        rw [evNodeE] at h
        dsimp only at h
        split at h
        · obtain ⟨items, _, h⟩ := E.bind_ok h
          obtain ⟨ev, h2, h⟩ := E.bind_ok h
          obtain ⟨kids, h3, h⟩ := E.bind_ok h
          cases E.pure_ok h
          exact AllTags.elem (.inr ⟨_, _, _, h2⟩) (by rw [under_elN]; exact i1 _ _ _ h3)
        · obtain ⟨v, _, h⟩ := E.bind_ok h
          split at h
          · split at h
            · cases h
            · obtain ⟨items, _, h⟩ := E.bind_ok h
              obtain ⟨ev, h2, h⟩ := E.bind_ok h
              obtain ⟨kids, h3, h⟩ := E.bind_ok h
              cases E.pure_ok h
              exact (AllTags.elem (.inr ⟨_, _, _, h2⟩) (by rw [under_elN]; exact i1 _ _ _ h3)).append (allTags_marker _)
          · cases E.pure_ok h; exact allTags_marker _
        · exact hblk ts h
      | _ => (rw [evNodeE] at h; exact hblk ts h) <;> simp

/-- **The listeners of an evaluated template** (sec-custom-renderer-events,
    sec-custom-renderer-component-instantiation): what each element says about listeners is evaluated from a start
    tag, for the renderer of the content that the element is in, at any depth, in blocks, components, snippets and
    crossings. -/
theorem eval_tags {n : Nat} {r : Rd} {o : Own} {root : List Node} {sc : EScope V} {ts : List (T V (Evs V))}
    (h : evRootE c n r o root sc = .ok ts) : AllTags c r ts := by
  obtain ⟨us, h1, h⟩ := E.bind_ok h
  exact crossedE_tags h ((tagsAt n).1 _ _ _ h1)

/-- The names of the event attributes of an element are distinct. -/
theorem fromTag_nodup {q : Rd × Evs V} (h : FromTag c q) : q.2.names.Nodup := by
  have hn : (Evs.none : Evs V).names.Nodup := List.nodup_nil
  rcases h with h | ⟨dyn, sc, its, h⟩
  · rw [h]; exact hn
  · unfold evsIn at h
    split at h
    · rw [← E.pure_ok h]; exact hn
    · cases hm : spreadMode dyn its with
      | false => exact (late_tag h hm).2.1
      | true => exact (merged_tag h hm).2.1

end SvelteElements.Pkg22CustomRenderers05
