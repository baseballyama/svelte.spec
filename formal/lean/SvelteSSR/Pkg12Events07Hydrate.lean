/-
  Annex D.7 (SvelteSSR), work package 12-events-07: the attributes of an element after its hydration
  (event.replay.attributes-removed).

  * `hydrated_as_unrecorded`: hydration gives what it would give if the server had not recorded anything.
  * `no_recording_attribute`: no attribute named `onload` or `onerror` is left.
  * `attributes_removed`: the attributes are those of the element that client rendering creates.
  * `attributes_differ`: the same for each attribute that hydration applies, when the values of the server and
    the client differ.
-/
import SvelteSSR.Pkg12Events07Output

namespace SvelteSSR.Pkg12Events07

open SvelteSSR SvelteSSR.Pkg18SsrHydration05
open SvelteRender.BindEventsInt (loadErrorTags)

set_option autoImplicit false

/-! ## The merged attributes -/

theorem mem_upsert_or {l : List (Str × Val)} {a b : Str × Val} (h : b ∈ upsert l a) : b ∈ l ∨ b = a := by
  unfold upsert at h
  split at h
  · obtain ⟨c, hc, e⟩ := List.mem_map.mp h
    split at e
    · exact .inr e.symm
    · exact .inl (e ▸ hc)
  · rcases List.mem_append.mp h with h | h
    · exact .inl h
    · exact .inr (List.mem_singleton.mp h)

theorem mem_foldl_upsert {b : Str × Val} : ∀ (xs l : List (Str × Val)), b ∈ xs.foldl upsert l → b ∈ l ∨ b ∈ xs
  | [], _, h => .inl h
  | a :: xs, l, h => by
    rcases mem_foldl_upsert xs _ h with h | h
    · rcases mem_upsert_or h with h | rfl
      · exact .inl h
      · exact .inr List.mem_cons_self
    · exact .inr (List.mem_cons_of_mem _ h)

/-- Every value that the client applies is given by an attribute. -/
theorem mem_entries {hyd : Bool} {ρ : Env} {as : List Attr} {b : Str × Val} (h : b ∈ entries hyd ρ as) :
    ∃ a ∈ as, b ∈ a.vals ρ := by
  rcases mem_foldl_upsert _ _ h with h | h
  · cases h
  · obtain ⟨a, ha, hb⟩ := List.mem_flatMap.mp h
    exact ⟨a, (List.mem_filter.mp ha).1, hb⟩

theorem mem_upsert_cases {l : List (Str × Val)} {a b : Str × Val} (h : b ∈ upsert l a) : b = a ∨ b ∈ l ∧ b.1 ≠ a.1 := by
  unfold upsert at h
  split at h
  · obtain ⟨c, hc, e⟩ := List.mem_map.mp h
    split at e
    · exact .inl e.symm
    · rename_i hn
      subst e
      exact .inr ⟨hc, by simpa using hn⟩
  · rename_i hn
    rcases List.mem_append.mp h with h | h
    · refine .inr ⟨h, fun e => hn ?_⟩
      exact List.any_eq_true.mpr ⟨b, h, by simp [e]⟩
    · exact .inl (List.mem_singleton.mp h)

/-- What was there before does not change the values that are applied later. -/
theorem foldl_upsert_sub {b : Str × Val} : ∀ (xs l l' : List (Str × Val)), (∀ c ∈ l, c ∈ l') →
    b ∈ xs.foldl upsert l → b ∈ xs.foldl upsert l'
  | [], _, _, h, hb => h _ hb
  | a :: xs, l, l', h, hb => by
    refine foldl_upsert_sub xs (upsert l a) (upsert l' a) (fun c hc => ?_) hb
    rcases mem_upsert_cases hc with rfl | ⟨h1, h2⟩
    · exact mem_upsert _ _
    · exact mem_upsert_ne (h c h1) h2

theorem stat_split (l : List Attr) (h : hasSpread l = false) :
    hasSpread (l.filter isStat ++ l.filter fun a => !isStat a) = false := by
  simp only [hasSpread, List.any_eq_false, List.mem_append, List.mem_filter] at h ⊢
  rintro a (h1 | h1) <;> exact h a h1.1

/-- What hydration applies is what the client applies when it creates the element, without the attributes that
    hydration leaves to the server, also when names of the start tag differ only in case. -/
theorem entries_sub {ρ : Env} {is : List HItem} {b : Str × Val} (h : b ∈ entries true ρ (ordinary is)) :
    b ∈ entries false ρ (ordinary is) := by
  cases hs : hasSpread (written is) with
  | true =>
    have ho : ordinary is = written is := by simp [ordinary, hs]
    rw [ho] at h ⊢
    have : ((written is).filter fun a => !(true && a.trusted (written is))) =
        (written is).filter fun a => !(false && a.trusted (written is)) := by
      apply List.filter_congr
      intro a _
      cases a <;> simp [Attr.trusted, hs]
    unfold entries at h ⊢
    rw [this] at h; exact h
  | false =>
    have ho : ordinary is = (written is).filter isStat ++ (written is).filter fun a => !isStat a := by
      simp [ordinary, hs]
    have hs' := stat_split _ hs
    rw [ho] at h ⊢
    generalize hS : (written is).filter isStat = S at h hs' ⊢
    generalize hD : ((written is).filter fun a => !isStat a) = D at h hs' ⊢
    have h1 : ((S ++ D).filter fun a => !(true && a.trusted (S ++ D))) = D := by
      rw [List.filter_append]
      have e1 : (S.filter fun a => !(true && a.trusted (S ++ D))) = [] := by
        rw [List.filter_eq_nil_iff]; intro a ha
        rw [← hS] at ha
        have := (List.mem_filter.mp ha).2
        cases a <;> simp_all [Attr.trusted, isStat]
      have e2 : (D.filter fun a => !(true && a.trusted (S ++ D))) = D := by
        rw [List.filter_eq_self]; intro a ha
        rw [← hD] at ha
        have := (List.mem_filter.mp ha).2
        cases a <;> simp_all [Attr.trusted, isStat]
      rw [e1, e2, List.nil_append]
    have h2 : ((S ++ D).filter fun a => !(false && a.trusted (S ++ D))) = S ++ D := by
      rw [List.filter_eq_self]; intro a _; rfl
    unfold entries at h ⊢
    rw [h1] at h
    rw [h2, List.flatMap_append, List.foldl_append]
    exact foldl_upsert_sub _ [] _ (by simp) h

theorem lookup_absent (k : Str) : ∀ (l : List (Str × Str)), k ∉ l.map (·.1) → attrLookup k l = none
  | [], _ => rfl
  | (a, b) :: l, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [attrLookup, ite_eq_right (Ne.symm h.1), lookup_absent k l h.2]

theorem lookup_out (sp : Bool) (k : Str) (v : Val) : ∀ (l : List (Str × Val)), (l.map (·.1)).Nodup → (k, v) ∈ l →
    attrLookup k (l.filterMap fun a => (attrVal sp a.1 a.2).map fun s => (a.1, s)) = attrVal sp k v
  | [], _, h => by cases h
  | a :: l, hn, h => by
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp h with e | h
    · subst e
      have hx : k ∉ (l.filterMap fun a => (attrVal sp a.1 a.2).map fun s => (a.1, s)).map (·.1) := by
        intro hm
        obtain ⟨p, hp, e⟩ := List.mem_map.mp hm
        obtain ⟨b, hb, e2⟩ := List.mem_filterMap.mp hp
        cases hv : attrVal sp b.1 b.2 with
        | none => simp [hv] at e2
        | some s =>
          simp only [hv, Option.map_some, Option.some.injEq] at e2
          subst e2
          exact hn.1 (List.mem_map.mpr ⟨b, hb, e⟩)
      cases hv : attrVal sp k v with
      | none => simp only [List.filterMap_cons, hv, Option.map_none]; exact lookup_absent k _ hx
      | some s => simp [hv, attrLookup]
    · have ne : a.1 ≠ k := fun e => hn.1 (e ▸ List.mem_map_of_mem (f := (·.1)) h)
      have ih := lookup_out sp k v l hn.2 h
      cases hv : attrVal sp a.1 a.2 with
      | none => simpa [hv] using ih
      | some s => simpa [hv, attrLookup, ne] using ih

/-! ## An element whose attributes are all content attributes -/

/-- The tag is neither `input` nor `textarea`, as that of every load/error element. -/
def Plain (tag : Str) : Prop := tag ≠ inputTag ∧ tag ≠ textareaTag

theorem shown_plain {tag : Str} (h : Plain tag) (k : Str) (st : ElSt) : shown tag k st = .attr (attrLookup k st.attrs) := by
  simp [shown, hasValue, h.1, h.2]

theorem wants_plain {tag : Str} (h : Plain tag) (sp : Bool) (k : Str) (v : Val) :
    wants tag sp k v = .attr (attrVal sp k v) := by
  simp [wants, hasValue, h.1, h.2]

/-- **Hydration with the values that the server had gives the attributes of client rendering**, for an element
    that is neither an `input` nor a `textarea`: each attribute name has the same value on both, or none. -/
theorem hydrate_client (dev : Bool) (ρ : Env) {tag : Str} (ht : Plain tag) {as : List Attr}
    (hsub : ∀ b, b ∈ entries true ρ as → b ∈ entries false ρ as) (k : Str) : attrLookup k (applyAll true dev ρ tag as (srvEl ρ tag as)).1.attrs =
      attrLookup k (applyAll false dev ρ tag as {}).1.attrs := by
  have hsrv : (srvEl ρ tag as).attrs =
      (entries false ρ as).filterMap fun a => (attrVal (hasSpread as) a.1 a.2).map fun s => (a.1, s) := by
    simp [srvEl, ht.1, ht.2]
  have hnd := entries_nodup false ρ as
  have inj : ∀ st st' : ElSt, shown tag k st = shown tag k st' → attrLookup k st.attrs = attrLookup k st'.attrs := by
    intro st st' h
    rw [shown_plain ht, shown_plain ht] at h
    injection h
  by_cases hk : ∃ v, (k, v) ∈ entries false ρ as
  · obtain ⟨v, hv⟩ := hk
    have hc : attrLookup k (applyAll false dev ρ tag as {}).1.attrs = attrVal (hasSpread as) k v := by
      have := created dev ρ tag as k v hv
      rw [shown_plain ht, wants_plain ht] at this
      injection this
    have hs : attrLookup k (srvEl ρ tag as).attrs = attrVal (hasSpread as) k v := by
      rw [hsrv]; exact lookup_out _ k v _ hnd hv
    rw [hc]
    by_cases hk' : ∃ w, (k, w) ∈ entries true ρ as
    · obtain ⟨w, hw⟩ := hk'
      have hwv : w = v := by
        have h1 := hsub _ hw
        have uniq : ∀ (l : List (Str × Val)), (l.map (·.1)).Nodup → (k, w) ∈ l → (k, v) ∈ l → w = v := by
          intro l
          induction l with
          | nil => intro _ h; cases h
          | cons a l ih =>
            intro hn h1 h2
            simp only [List.map_cons, List.nodup_cons] at hn
            rcases List.mem_cons.mp h1 with e1 | h1 <;> rcases List.mem_cons.mp h2 with e2 | h2
            · rw [← e1] at e2; injection e2 with _ e; exact e.symm
            · exact absurd (List.mem_map_of_mem (f := (·.1)) h2) (by rw [← e1] at hn; exact hn.1)
            · exact absurd (List.mem_map_of_mem (f := (·.1)) h1) (by rw [← e2] at hn; exact hn.1)
            · exact ih hn.2 h1 h2
        exact uniq _ hnd h1 hv
      subst hwv
      have := repair dev ρ tag as (srvEl ρ tag as) k w hw
      split at this
      · rw [inj _ _ this, hs]
      · rw [shown_plain ht, wants_plain ht] at this
        injection this
    · have : k ∉ (entries true ρ as).map (·.1) := by
        intro hm
        obtain ⟨⟨k', w⟩, h1, h2⟩ := List.mem_map.mp hm
        exact hk' ⟨w, h2 ▸ h1⟩
      rw [← hs]
      apply inj
      rw [applyAll_shown, foldl_other _ _ _ _ k _ _ this]
  · have h1 : k ∉ (entries false ρ as).map (·.1) := by
      intro hm
      obtain ⟨⟨k', w⟩, h1, h2⟩ := List.mem_map.mp hm
      exact hk ⟨w, h2 ▸ h1⟩
    have h2 : k ∉ (entries true ρ as).map (·.1) := by
      intro hm
      obtain ⟨⟨k', w⟩, h1, h2⟩ := List.mem_map.mp hm
      exact hk ⟨w, h2 ▸ hsub _ h1⟩
    have e1 : attrLookup k (applyAll true dev ρ tag as (srvEl ρ tag as)).1.attrs = attrLookup k (srvEl ρ tag as).attrs := by
      apply inj; rw [applyAll_shown, foldl_other _ _ _ _ k _ _ h2]
    have e2 : attrLookup k (applyAll false dev ρ tag as {}).1.attrs = attrLookup k ({} : ElSt).attrs := by
      apply inj; rw [applyAll_shown, foldl_other _ _ _ _ k _ _ h1]
    rw [e1, e2, hsrv]
    apply lookup_absent
    intro hm
    obtain ⟨p, hp, e⟩ := List.mem_map.mp hm
    obtain ⟨b, hb, e2⟩ := List.mem_filterMap.mp hp
    cases hv : attrVal (hasSpread as) b.1 b.2 with
    | none => simp [hv] at e2
    | some s =>
      simp only [hv, Option.map_some, Option.some.injEq] at e2
      subst e2
      exact h1 (List.mem_map.mpr ⟨b, hb, e⟩)

/-! ## The recording attributes -/

theorem lowKey_name (k : Str) : String.ofList (lowKey k) = (String.ofList k).toLower := by
  apply String.toList_inj.mp
  simp [lowKey, String.toLower]

/-- No attribute that the server renders or the client applies has the name of a recording attribute. -/
theorem no_rec_entry {is : List HItem} (hc : ¬ Conflicting is) (hyd : Bool) (ρ : Env) {t : String}
    (ht : t = "load" ∨ t = "error") : recName t ∉ (entries hyd (view ρ) (ordinary is)).map (·.1) := by
  intro hm
  obtain ⟨b, hb, e⟩ := List.mem_map.mp hm
  obtain ⟨a, ha, hb⟩ := mem_entries hb
  cases a with
  | stat k s =>
    simp only [Attr.vals, List.mem_singleton] at hb
    subst hb
    simp only at e; subst e
    refine hc ⟨_, ha, .inl ⟨s, ?_⟩⟩
    rcases ht with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  | dyn k x =>
    simp only [Attr.vals, List.mem_singleton] at hb
    subst hb
    simp only at e; subst e
    refine hc ⟨_, ha, .inr ⟨x, ?_⟩⟩
    rcases ht with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  | spread n =>
    simp only [Attr.vals, view, List.mem_map, List.mem_filter] at hb
    obtain ⟨p, ⟨_, hp⟩, rfl⟩ := hb
    simp only at e
    have h1 : handlerName (String.ofList (lowKey p.1)) = true := by
      rw [e]; rcases ht with rfl | rfl <;> decide +kernel
    rw [lowKey_name, handlerName_lower] at h1
    simp [notSet, h1] at hp

theorem removeAttr_absent {k : Str} {l : List (Str × Str)} (h : k ∉ l.map (·.1)) : removeAttr l k = l := by
  unfold removeAttr
  rw [List.filter_eq_self]
  intro a ha
  simp only [ne_eq, decide_not, Bool.not_eq_true', decide_eq_false_iff_not]
  exact fun e => h (List.mem_map.mpr ⟨a, ha, e⟩)

theorem srvEl_names {ρ : Env} {tag : Str} {as : List Attr} {k : Str} (h : k ∉ (entries false ρ as).map (·.1)) :
    k ∉ (srvEl ρ tag as).attrs.map (·.1) := by
  have h0 : k ∉ ((entries false ρ as).filterMap fun a => (attrVal (hasSpread as) a.1 a.2).map fun s => (a.1, s)).map
      (·.1) := by
    intro hm
    obtain ⟨p, hp, e⟩ := List.mem_map.mp hm
    obtain ⟨b, hb, e2⟩ := List.mem_filterMap.mp hp
    cases hv : attrVal (hasSpread as) b.1 b.2 with
    | none => simp [hv] at e2
    | some s =>
      simp only [hv, Option.map_some, Option.some.injEq] at e2
      subst e2
      exact h (List.mem_map.mpr ⟨b, hb, e⟩)
  unfold srvEl
  simp only
  split
  · exact h0
  · split
    · intro hm
      obtain ⟨p, hp, e⟩ := List.mem_map.mp hm
      exact h0 (List.mem_map.mpr ⟨p, (List.mem_filter.mp hp).1, e⟩)
    · exact h0

theorem recAttrs_removed (Rc : String → Option Str) (tag : String) (is : List HItem) :
    removeAttr (removeAttr (recAttrs Rc tag is) (recName "load")) (recName "error") = [] := by
  unfold removeAttr
  rw [List.filter_filter, List.filter_eq_nil_iff]
  intro a ha
  obtain ⟨t, h1, h2⟩ := List.mem_filterMap.mp ha
  cases hf : Rc t with
  | none => simp [hf] at h2
  | some s =>
    simp only [hf, Option.map_some, Option.some.injEq] at h2
    subst h2
    rcases ((mem_replayed _ _ _).mp h1).2 with h | h <;> simp [h.1]

/-- Removing the recording attributes gives the element as the server renders it without recording. -/
theorem unrecord_server (Rc : String → Option Str) (σ : Env) (tag : String) {is : List HItem} (hc : ¬ Conflicting is) :
    unrecord tag is (serverEl Rc σ tag is) = srvEl (view σ) tag.toList (ordinary is) := by
  unfold unrecord serverEl
  cases h : replayed tag (is.map HItem.mark) with
  | nil => simp [recAttrs, h]
  | cons t ts =>
    have h1 := srvEl_names (tag := tag.toList) (no_rec_entry hc false σ (.inl rfl))
    have h2 := srvEl_names (tag := tag.toList) (no_rec_entry hc false σ (.inr rfl))
    have h3 : removeAttr (removeAttr ((srvEl (view σ) tag.toList (ordinary is)).attrs ++ recAttrs Rc tag is)
        (recName "load")) (recName "error") = (srvEl (view σ) tag.toList (ordinary is)).attrs := by
      have ha : ∀ (a b : List (Str × Str)) k, removeAttr (a ++ b) k = removeAttr a k ++ removeAttr b k :=
        fun a b k => List.filter_append ..
      rw [ha, ha, recAttrs_removed, removeAttr_absent h1, removeAttr_absent h2, List.append_nil]
    simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, h3]

/-- **Hydration as if nothing had been recorded** (event.replay.attributes-removed): for every start tag that
    is not conflicting, on any element, for any texts `Rc` of the recording attributes and any values of the
    server (`σ`) and the client (`ρ`), also when they differ, the state of the element after its hydration and
    the warnings are those that hydration gives for the server output without recording attributes. -/
theorem hydrated_as_unrecorded (Rc : String → Option Str) (dev : Bool) (σ ρ : Env) (tag : String) {is : List HItem}
    (hc : ¬ Conflicting is) :
    hydEl dev ρ tag is (serverEl Rc σ tag is) =
      applyAll true dev (view ρ) tag.toList (ordinary is) (srvEl (view σ) tag.toList (ordinary is)) := by
  rw [hydEl, unrecord_server Rc σ tag hc]

theorem load_plain {tag : String} (h : tag ∈ loadErrorTags) : Plain tag.toList := by
  have : ∀ t ∈ loadErrorTags, Plain t.toList := by unfold Plain; decide
  exact this tag h

/-- **No recording attribute after hydration** (event.replay.attributes-removed): a load/error element that is
    not conflicting has no attribute named `onload` or `onerror` after its hydration, whatever the values. -/
theorem no_recording_attribute (Rc : String → Option Str) (dev : Bool) (σ ρ : Env) {tag : String}
    (ht : tag ∈ loadErrorTags) {is : List HItem} (hc : ¬ Conflicting is) {t : String} (h : t = "load" ∨ t = "error") :
    attrLookup (recName t) (hydEl dev ρ tag is (serverEl Rc σ tag is)).1.attrs = none := by
  rw [hydrated_as_unrecorded Rc dev σ ρ tag hc]
  have hp := load_plain ht
  have : shown tag.toList (recName t) (applyAll true dev (view ρ) tag.toList (ordinary is)
      (srvEl (view σ) tag.toList (ordinary is))).1 = shown tag.toList (recName t) (srvEl (view σ) tag.toList (ordinary is)) := by
    rw [applyAll_shown, foldl_other _ _ _ _ _ _ _ (no_rec_entry hc true ρ h)]
  rw [shown_plain hp, shown_plain hp] at this
  injection this with this
  rw [this]
  exact lookup_absent _ _ (srvEl_names (no_rec_entry hc false σ h))

/-- **event.replay.attributes-removed**: a load/error element that is not conflicting, whatever its attributes,
    spread attributes, event attributes, `use:` directives and attach tags, whatever text the server recorded
    with, has after its hydration with the values that the server had the attributes that client rendering
    gives it: for each name `k` the same value, or none. No condition on the names of the start tag: some may
    differ only in case, such as `src={x} SRC={y}`. -/
theorem attributes_removed (Rc : String → Option Str) (dev : Bool) (ρ : Env) {tag : String} (ht : tag ∈ loadErrorTags)
    {is : List HItem} (hc : ¬ Conflicting is) (k : Str) :
    attrLookup k (hydEl dev ρ tag is (serverEl Rc ρ tag is)).1.attrs = attrLookup k (clientEl dev ρ tag is).attrs := by
  rw [hydrated_as_unrecorded Rc dev ρ ρ tag hc]
  exact hydrate_client dev (view ρ) (load_plain ht) (fun _ => entries_sub) k

/-- **event.replay.attributes-removed**, when the values of the server (`σ`) and the client (`ρ`) differ: every
    attribute that the client applies has the value that client rendering gives it, except for those that
    hydration must not apply again (`src`, `srcset`, and `href` of a `link`: attr.runtime.hydration-src). -/
theorem attributes_differ (Rc : String → Option Str) (dev : Bool) (σ ρ : Env) {tag : String} (ht : tag ∈ loadErrorTags)
    {is : List HItem} (hc : ¬ Conflicting is) {k : Str} {v : Val} (h : (k, v) ∈ entries true (view ρ) (ordinary is))
    (hk : keepsServerValue tag.toList k = false) :
    attrLookup k (hydEl dev ρ tag is (serverEl Rc σ tag is)).1.attrs = attrLookup k (clientEl dev ρ tag is).attrs := by
  rw [hydrated_as_unrecorded Rc dev σ ρ tag hc]
  have hp := load_plain ht
  have h1 := repair dev (view ρ) tag.toList (ordinary is) (srvEl (view σ) tag.toList (ordinary is)) k v h
  have h2 := created dev (view ρ) tag.toList (ordinary is) k v (entries_sub h)
  rw [hk, ite_eq_right (by simp), ← h2, shown_plain hp, shown_plain hp] at h1
  injection h1

/-- The requirement needs its restriction to elements that are not conflicting: the server output of a
    conflicting element loses the attribute of the user, `ONLOAD="x"`, at hydration. -/
example : let is := [HItem.attr (.stat "ONLOAD".toList "x".toList), .use]
    Conflicting is ∧ attrLookup "onload".toList (hydEl false ⟨fun _ => .undef, fun _ => []⟩ "img" is
      (serverEl (fun _ => none) ⟨fun _ => .undef, fun _ => []⟩ "img" is)).1.attrs = none := by
  refine ⟨⟨.stat (recName "load") "x".toList, List.mem_cons_self .., .inl ⟨_, .inl rfl⟩⟩, by decide +kernel⟩

end SvelteSSR.Pkg12Events07
