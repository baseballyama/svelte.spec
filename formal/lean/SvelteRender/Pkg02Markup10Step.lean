/-
  Annex D.6 (SvelteRender), work package 02-markup-10: what the application of one key of the merged object
  establishes (`Shows`, `step6_shows`) and which parts of the element it can change (`kslots`, `step6_frame`); and
  the induction principle over the reachable states (`current`): what a key establishes for its value, and no
  other key changes, holds for the value of the key in the last merged object after every application.
-/
import SvelteRender.Pkg02Markup10

namespace SvelteRender.Pkg02Markup10

open SvelteCore SvelteRender.Pkg02Markup09
open SvelteRender.BindEventsExt.Markup (Obj merge withRemoved oget ohas lastOf merge_last)
open SvelteRender.Unify.Spread (Keyed keyed_merge keyed_withRemoved keyed_lookup oget_withRemoved ohas_withRemoved
  ohas_merge has_of_oget oget_none_of_not_has oget_ne_none_of_has ohas_of_mem)

variable {V : Type} {C : SCtx V} {I : Idl} {T : Tag}

/-! ## Names -/

theorem run_value (ns : Ns) : runName ns "value" = "value" := by
  cases ns <;> first | rfl | decide +kernel

theorem akey_value (T : Tag) : akey T "value" = (false, "value") := by
  unfold akey domName; split <;> decide +kernel

theorem akey_selected (T : Tag) : akey T "selected" = (false, "selected") := by
  unfold akey domName; split <;> decide +kernel

/-! ## The parts that a key can change -/

/-- The parts of the element that the application of a key can change (sec-applyspreadattributes step 6). -/
def kslots (I : Idl) (T : Tag) (k : String) : List Slot :=
  if silent T k then []
  else if k = "class" ∨ k = "style" then [.attr (false, k)]
  else if k = "autofocus" then .queue :: propSlots I T "autofocus"
  else if k = "value" ∧ ctl T = true then
    (if T.own I then .value else .attr (false, "value")) :: propSlots I T "value"
  else if k = "checked" ∧ T.name = "input" then
    .checked :: .attr (akey T k) :: propSlots I T (runName T.ns k)
  else .attr (akey T k) :: propSlots I T (runName T.ns k)

theorem same_del {s : Slot} (d : Dom V) {k : Key} (h : s ≠ .attr k) :
    Same s d { d with attrs := del d.attrs k } := by
  cases s <;> simp only [Same]
  rename_i j
  rw [look_del, ite_eq_right (fun e => h (by rw [e]))]

theorem same_put {s : Slot} (d : Dom V) {k : Key} {t : String} (h : s ≠ .attr k) :
    Same s d { d with attrs := put d.attrs k t } := by
  cases s <;> simp only [Same]
  rename_i j
  rw [look_put, ite_eq_right (fun e => h (by rw [e]))]

theorem act_frame {k : String} {v pv : V} {d d' : Dom V} (h : act C I T k v pv d = .ok d') (hc : k ≠ "class")
    (hst : k ≠ "style") (hsl : silent T k = false) {s : Slot} (hs : s ∉ kslots I T k) : Same s d d' := by
  unfold act at h
  unfold kslots at hs
  simp only [hsl, Bool.false_eq_true, ↓reduceIte, hc, hst, or_self] at hs
  split at h
  · rename_i hk
    simp only [hk, ↓reduceIte, List.mem_cons, not_or] at hs
    split at h
    · obtain ⟨e, he, h⟩ := E.bind_ok h
      cases ok_eq h
      refine (setProp_frame he hs.2).trans ?_
      cases s <;> first | rfl | exact absurd rfl hs.1
    · cases ok_eq h; exact .refl _ _
  · rename_i hk
    simp only [hk, ↓reduceIte] at hs
    split at h
    · rename_i hv
      refine setProp_frame h ?_
      split at hs
      · exact fun hm => hs (List.mem_cons_of_mem _ hm)
      · rw [hv.1, run_value] at hs
        simp only [show ("value" : String) ≠ "checked" by decide, false_and, ↓reduceIte] at hs
        exact fun hm => hs (List.mem_cons_of_mem _ hm)
    · split at h
      · rename_i hv hsel
        rw [hsel.2, akey_selected] at hs
        simp only [show ("selected" : String) ≠ "value" by decide, show ("selected" : String) ≠ "checked" by decide,
          false_and, ↓reduceIte, List.mem_cons, not_or] at hs
        cases ok_eq h
        split
        · split
          · exact .refl _ _
          · exact same_setA d hs.1
        · exact same_delA d hs.1
      · have hprop : ∀ {p : String}, p = runName T.ns k → s ∉ propSlots I T p := by
          rintro p rfl hm
          split at hs
          · rename_i hv
            rw [hv.1, run_value] at hm
            exact hs (List.mem_cons_of_mem _ hm)
          · split at hs
            · exact hs (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
            · exact hs (List.mem_cons_of_mem _ hm)
        split at h
        · exact setProp_frame h (hprop rfl)
        · split at h
          · split at h
            · rename_i hv
              cases ok_eq h
              simp only [hv, and_self, ↓reduceIte, List.mem_cons, not_or] at hs
              unfold setValue
              split
              · rename_i ho; simp only [ho, ↓reduceIte] at hs
                cases s <;> first | rfl | exact absurd rfl hs.1
              · rename_i ho; simp only [ho, Bool.false_eq_true, ↓reduceIte] at hs
                exact same_setA d hs.1
            · rename_i hv
              rw [ite_eq_right hv] at hs
              split at h
              · rename_i hch
                cases ok_eq h
                rw [ite_eq_left hch] at hs
                simp only [List.mem_cons, not_or] at hs
                cases s <;> first | rfl | exact absurd rfl hs.1
              · rename_i hch
                cases ok_eq h
                rw [ite_eq_right hch] at hs
                simp only [List.mem_cons, not_or] at hs
                exact same_del d hs.1
          · split at h
            · exact setProp_frame h (hprop rfl)
            · rename_i hnv _ _ hnn _
              obtain ⟨t, -, h⟩ := E.bind_ok h
              cases ok_eq h
              have hv : ¬(k = "value" ∧ ctl T = true) := fun e => hnv ⟨e.1, by simpa using hnn⟩
              rw [ite_eq_right hv] at hs
              refine same_put d ?_
              split at hs <;> simp only [List.mem_cons, not_or] at hs
              · exact hs.2.1
              · exact hs.1

/-- **The application of a key changes only its parts.** -/
theorem step6_frame {prev : Obj V} {k : String} {v : V} {d d' : Dom V} (h : step6 C I T prev k v d = .ok d')
    {s : Slot} (hs : s ∉ kslots I T k) : Same s d d' := by
  unfold step6 at h
  split at h
  · cases ok_eq h; exact .refl _ _
  · rename_i hsf
    have hsl : silent T k = false := by
      cases hx : silent T k with
      | false => rfl
      | true => exact absurd (by simp [hx]) hsf
    split at h
    · rename_i hk
      subst hk
      simp only [kslots, hsl, Bool.false_eq_true, ↓reduceIte, true_or, List.mem_singleton] at hs
      obtain ⟨c, -, h⟩ := E.bind_ok h
      cases ok_eq h
      cases c with
      | none => exact same_delA d hs
      | some c => exact same_setA d hs
    · rename_i hc
      split at h
      · rename_i hk
        subst hk
        simp only [kslots, hsl, Bool.false_eq_true, ↓reduceIte, or_true, List.mem_singleton] at hs
        split at h
        · cases ok_eq h; exact same_delA d hs
        · obtain ⟨t, -, h⟩ := E.bind_ok h
          cases ok_eq h; exact same_setA d hs
      · rename_i hst
        split at h
        · rename_i ho
          refine setProp_frame h fun hm => hs ?_
          have hct : ctl T = false := by simp [ctl, ho.1]
          unfold kslots
          rw [ho.2.1] at hsl ⊢
          simp only [hsl, Bool.false_eq_true, ↓reduceIte, hct, and_false, run_value,
            show ("value" : String) ≠ "class" by decide, show ("value" : String) ≠ "style" by decide,
            show ("value" : String) ≠ "autofocus" by decide, show ("value" : String) ≠ "checked" by decide,
            or_self, false_and]
          exact List.mem_cons_of_mem _ hm
        · split at h
          · cases ok_eq h; exact .refl _ _
          · exact act_frame h hc hst hsl hs

/-! ## What a key shows -/

/-- What the element shows of the value `v` of the key `k` after its application. A silent key and a function
    show nothing; for an undefined or null `value` of an `input` or a `textarea` and `checked` of an `input` see
    `clear_value` and `clear_checked`; an undefined default shows nothing, because it is not applied when the key
    was absent. -/
def Shows (C : SCtx V) (I : Idl) (T : Tag) (k : String) (v : V) (d : Dom V) : Prop :=
  if silent T k || C.isFn v then True
  else if k = "class" then ∃ s, C.classOf (C.truthy v) v = .ok s ∧ look d.attrs (false, "class") = s
  else if k = "style" then
    if C.nullish v then look d.attrs (false, "style") = none
    else ∃ s, C.toStr v = .ok s ∧ look d.attrs (false, "style") = some s
  else if k = "autofocus" then on C v = true → Reflects C.toACtx I T "autofocus" C.true_ d
  else if k = "value" ∧ C.nullish v = false then Reflects C.toACtx I T "value" v d
  else if T.name = "option" ∧ k = "value" then Reflects C.toACtx I T "value" (C.ofString "") d
  else if T.name = "option" ∧ k = "selected" then (look d.attrs (false, "selected")).isSome = on C v
  else if isDefault T k then C.isUndefined v = false → Reflects C.toACtx I T (runName T.ns k) v d
  else if C.nullish v then
    (k = "value" ∧ ctl T = true) ∨ (k = "checked" ∧ T.name = "input") ∨ look d.attrs (akey T k) = none
  else if (C.string? v).isNone ∧ hasSetter I T (runName T.ns k) then Reflects C.toACtx I T (runName T.ns k) v d
  else ∃ s, C.toStr v = .ok s ∧ look d.attrs (akey T k) = some s

theorem act_shows {k : String} {v pv : V} {d d' : Dom V} (h : act C I T k v pv d = .ok d') (hc : k ≠ "class")
    (hst : k ≠ "style") (ho : ¬(T.name = "option" ∧ k = "value" ∧ C.nullish v = true)) : Shows C I T k v d' := by
  unfold act at h
  unfold Shows
  split
  · trivial
  split at h
  · rename_i hk
    rw [ite_eq_left hk]
    intro hon
    rw [ite_eq_left hon] at h
    obtain ⟨e, he, h⟩ := E.bind_ok h
    cases ok_eq h
    refine reflects_local "autofocus" C.true_ e _ (fun s hs => ?_) (setProp_reflects he)
    cases s <;> try rfl
    -- `queued` is no part that a property shows
    exfalso
    unfold propSlots at hs
    split at hs <;> first | (simp at hs; done) | (split at hs <;> simp at hs)
  · rename_i hk
    rw [ite_eq_right hk]
    split at h
    · rename_i hv
      rw [ite_eq_left hv]; exact setProp_reflects h
    · rename_i hv
      rw [ite_eq_right hv]
      have ho' : ¬(T.name = "option" ∧ k = "value") := fun e =>
        ho ⟨e.1, e.2, by cases hn : C.nullish v with
          | true => rfl
          | false => exact absurd ⟨e.2, hn⟩ hv⟩
      rw [ite_eq_right ho']
      split at h
      · rename_i hs
        rw [ite_eq_left hs]
        cases ok_eq h
        split
        · rename_i hon
          rw [hon]
          split
          · assumption
          · simp
        · rename_i hon; rw [show on C v = false by simpa using hon]; simp
      · rename_i hs
        rw [ite_eq_right hs]
        split at h
        · rename_i hd
          rw [ite_eq_left hd]
          exact fun _ => setProp_reflects h
        · rename_i hd
          rw [ite_eq_right hd]
          split at h
          · rename_i hn
            rw [ite_eq_left hn]
            split at h
            · rename_i hx; exact .inl hx
            · split at h
              · rename_i hx; exact .inr (.inl hx)
              · cases ok_eq h; exact .inr (.inr (by simp [look_del]))
          · rename_i hn
            rw [ite_eq_right hn]
            split at h
            · rename_i hx; rw [ite_eq_left hx]; exact setProp_reflects h
            · rename_i hx
              rw [ite_eq_right hx]
              obtain ⟨t, ht, h⟩ := E.bind_ok h
              cases ok_eq h
              exact ⟨t, ht, by simp [look_put]⟩

/-- **After its application a key shows its value**, also when the step is skipped because the value is SameValue
    to the previous one, if it showed that one before (sec-applyspreadattributes step 6). -/
theorem step6_shows (HL : SLaws C) {prev : Obj V} {k : String} {v : V} {d d' : Dom V}
    (h : step6 C I T prev k v d = .ok d') (hp : ∀ o, oget prev k = some o → Shows C I T k o d) :
    Shows C I T k v d' := by
  unfold step6 at h
  split at h
  · rename_i hs; unfold Shows; rw [ite_eq_left hs]; trivial
  rename_i hsf
  split at h
  · rename_i hk
    unfold Shows
    rw [ite_eq_right hsf, ite_eq_left hk]
    obtain ⟨c, hcl, h⟩ := E.bind_ok h
    cases ok_eq h
    refine ⟨c, hcl, ?_⟩
    cases c <;> simp
  rename_i hc
  split at h
  · rename_i hk
    unfold Shows
    rw [ite_eq_right hsf, ite_eq_right hc, ite_eq_left hk]
    split at h
    · rename_i hn; rw [ite_eq_left hn]; cases ok_eq h; simp
    · rename_i hn; rw [ite_eq_right hn]
      obtain ⟨t, ht, h⟩ := E.bind_ok h
      cases ok_eq h
      exact ⟨t, ht, by simp⟩
  rename_i hst
  split at h
  · rename_i ho
    unfold Shows
    have h1 : k ≠ "autofocus" := by rw [ho.2.1]; decide
    have h2 : ¬(k = "value" ∧ C.nullish v = false) := by simp [ho.2.2]
    rw [ite_eq_right hsf, ite_eq_right hc, ite_eq_right hst, ite_eq_right h1, ite_eq_right h2,
      ite_eq_left ⟨ho.1, ho.2.1⟩]
    exact setProp_reflects h
  rename_i ho
  split at h
  · rename_i hsk
    cases ok_eq h
    simp only [skips, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff] at hsk
    have he := HL.same_eq _ _ hsk.1
    cases hg : oget prev k with
    | some o =>
      have : o = v := by simpa [prevOf, hg] using he
      exact this ▸ hp o hg
    | none =>
      -- the key is new and undefined, and the element does not have the attribute
      have he : v = C.undefined := by simpa [prevOf, hg] using he.symm
      subst he
      have ha : look d.attrs (akey T k) = none := by
        have := hsk.2.resolve_right (fun e => oget_ne_none_of_has _ _ e.1 hg)
        rw [HL.isUndefined_undefined] at this
        simpa using this
      have hn := HL.nullish_undefined
      have hon : on C C.undefined = false := by simp [on, HL.truthy_nullish _ hn, HL.string_nullish _ hn]
      unfold Shows
      rw [ite_eq_right hsf, ite_eq_right hc, ite_eq_right hst]
      split
      · intro h1; rw [hon] at h1; cases h1
      · rw [ite_eq_right (by simp [hn]), ite_eq_right (fun e => ho ⟨e.1, e.2, hn⟩)]
        split
        · rename_i hs
          rw [hs.2, akey_selected] at ha
          rw [ha, hon]; rfl
        · split
          · intro h1; rw [HL.isUndefined_undefined] at h1; cases h1
          · exact .inr (.inr ha)
  · exact act_shows h hc hst ho

/-- What a key shows depends only on its parts. -/
theorem shows_local (k : String) (v : V) : Local (kslots I T k) (Shows C I T k v) := by
  intro d d' h hq
  unfold Shows at hq ⊢
  split
  · trivial
  rename_i hsf
  rw [ite_eq_right hsf] at hq
  have hsl : silent T k = false := by
    cases hx : silent T k with
    | false => rfl
    | true => exact absurd (by simp [hx]) hsf
  unfold kslots at h
  simp only [hsl, Bool.false_eq_true, ↓reduceIte] at h
  split
  · rename_i hk
    subst hk
    simp only [true_or, ↓reduceIte, List.mem_singleton, forall_eq] at h hq
    rw [show look d'.attrs _ = _ from h]; exact hq
  rename_i hc
  rw [ite_eq_right hc] at hq
  split
  · rename_i hk
    subst hk
    simp only [or_true, ↓reduceIte, List.mem_singleton, forall_eq] at h hq
    rw [show look d'.attrs _ = _ from h]; exact hq
  rename_i hst
  rw [ite_eq_right hst] at hq
  simp only [hc, hst, or_self, ↓reduceIte] at h
  split
  · rename_i hk
    rw [ite_eq_left hk] at hq h
    exact fun hon => reflects_local _ _ d d' (fun s hs => h s (List.mem_cons_of_mem _ hs)) (hq hon)
  rename_i hk
  rw [ite_eq_right hk] at hq h
  have hprop : ∀ s ∈ propSlots I T (runName T.ns k), Same s d d' := by
    intro s hs
    apply h
    split
    · rename_i hv; rw [hv.1, run_value] at hs; exact List.mem_cons_of_mem _ hs
    · split
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs)
      · exact List.mem_cons_of_mem _ hs
  split
  · rename_i hv
    rw [ite_eq_left hv] at hq
    rw [hv.1, run_value] at hprop
    exact reflects_local _ _ d d' hprop hq
  rename_i hv
  rw [ite_eq_right hv] at hq
  split
  · rename_i ho
    rw [ite_eq_left ho] at hq
    rw [ho.2, run_value] at hprop
    exact reflects_local _ _ d d' hprop hq
  rename_i ho
  rw [ite_eq_right ho] at hq
  have hattr : ¬(k = "value" ∧ ctl T = true) → look d'.attrs (akey T k) = look d.attrs (akey T k) := by
    intro hv
    apply h (.attr (akey T k))
    rw [ite_eq_right hv]
    split
    · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    · exact List.mem_cons_self ..
  split
  · rename_i hs
    rw [ite_eq_left hs] at hq
    have := hattr (by rw [hs.2]; simp)
    rw [hs.2, akey_selected] at this
    rw [this]; exact hq
  rename_i hs
  rw [ite_eq_right hs] at hq
  split
  · rename_i hd
    rw [ite_eq_left hd] at hq
    exact fun hu => reflects_local _ _ d d' hprop (hq hu)
  rename_i hd
  rw [ite_eq_right hd] at hq
  split
  · rename_i hn
    rw [ite_eq_left hn] at hq
    by_cases hx : k = "value" ∧ ctl T = true
    · exact .inl hx
    · rcases hq with hq | hq | hq
      · exact .inl hq
      · exact .inr (.inl hq)
      · exact .inr (.inr (by rw [hattr hx]; exact hq))
  · rename_i hn
    rw [ite_eq_right hn] at hq
    split
    · rename_i hx; rw [ite_eq_left hx] at hq; exact reflects_local _ _ d d' hprop hq
    · rename_i hx
      rw [ite_eq_right hx] at hq
      rw [hattr (fun e => hv ⟨e.1, by simpa using hn⟩)]; exact hq

/-! ## The merged object -/

theorem oget_filter (o : Obj V) {j k : String} (h : k ≠ j) : oget (o.filter fun p => !p.1 == j) k = oget o k := by
  induction o with
  | nil => rfl
  | cons p o ih =>
    by_cases hp : p.1 = j
    · have : (p.1 == k) = false := by simpa [hp] using Ne.symm h
      simp only [List.filter_cons, hp, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ih, oget]
      rw [← hp, this]; rfl
    · have : (!p.1 == j) = true := by simp [hp]
      simp only [List.filter_cons, this, ↓reduceIte, oget, ih]

/-- Step 5 changes only the order of the keys. -/
theorem order_oget (T : Tag) (next : Obj V) (k : String) : oget (order T next) k = oget next k := by
  unfold order
  split
  · rename_i t ht
    split
    · by_cases hk : k = "type"
      · subst hk; simp [oget, ht]
      · have : (("type" : String) == k) = false := by simpa using Ne.symm hk
        simp only [oget, this, Bool.false_eq_true, ↓reduceIte]
        exact oget_filter next hk
    · rfl
  · rfl

theorem order_keyed (T : Tag) {next : Obj V} (h : Keyed next) : Keyed (order T next) := by
  unfold order
  split
  · split
    · unfold Keyed at h ⊢
      simp only [List.map_cons, List.nodup_cons, List.mem_map, List.mem_filter, not_exists, not_and]
      refine ⟨fun p hp e => by simp [e] at hp, h.sublist ?_⟩
      exact List.Sublist.map _ (List.filter_sublist ..)
    · exact h
  · exact h

/-- The merged object of an application (steps 1 to 3). -/
abbrev nextOf (C : SCtx V) (prev items : Obj V) : Obj V := withRemoved C.null prev (merge items)

theorem next_keyed (C : SCtx V) (prev items : Obj V) : Keyed (nextOf C prev items) :=
  keyed_withRemoved _ _ _ (keyed_merge items)

/-- **The last one wins** (attr.spread.merge): a name that an attribute or a spread property has is in the merged
    object with the value of the last one in source order. -/
theorem next_last {prev items : Obj V} {k : String} {v : V} (h : lastOf items k = some v) :
    oget (nextOf C prev items) k = some v := by
  rw [oget_withRemoved]
  have := (merge_last items k).trans h
  rw [ite_eq_left (has_of_oget _ _ _ this), this]

theorem next_missing {prev items : Obj V} {k : String} (h : lastOf items k = none) :
    oget (nextOf C prev items) k = if ohas prev k && !k.startsWith "$$" then some C.null else none := by
  rw [oget_withRemoved]
  have h1 := (merge_last items k).trans h
  have : ohas (merge items) k = false := by
    cases hh : ohas (merge items) k with
    | false => rfl
    | true => exact absurd h1 (oget_ne_none_of_has _ _ hh)
  rw [this]; rfl

theorem apply_eq {prev items next : Obj V} {d d' : Dom V} (h : spreadApply C I T prev items d = .ok (next, d')) :
    next = nextOf C prev items ∧ run C I T prev (order T next) d = .ok d' := by
  unfold spreadApply at h
  obtain ⟨e, he, h⟩ := E.bind_ok h
  cases ok_eq h
  exact ⟨rfl, he⟩

/-! ## Runs -/

theorem run_cons {prev : Obj V} {p : String × V} {ps : Obj V} {d d' : Dom V}
    (h : run C I T prev (p :: ps) d = .ok d') :
    ∃ e, step6 C I T prev p.1 p.2 d = .ok e ∧ run C I T prev ps e = .ok d' := E.bind_ok h

/-- A property that every key keeps. -/
theorem run_keep {prev : Obj V} {P : Dom V → Prop} : ∀ {ps : Obj V} {d d' : Dom V},
    (∀ p ∈ ps, ∀ d d', step6 C I T prev p.1 p.2 d = .ok d' → P d → P d') → run C I T prev ps d = .ok d' → P d → P d'
  | [], _, _, _, h, hp => by cases ok_eq h; exact hp
  | p :: ps, d, d', hk, h, hp => by
    obtain ⟨e, h1, h2⟩ := run_cons h
    exact run_keep (fun q hq => hk q (List.mem_cons_of_mem _ hq)) h2 (hk p (List.mem_cons_self ..) d e h1 hp)

/-- No other key of an object can change the parts `S`. -/
def Others (I : Idl) (T : Tag) (k : String) (S : List Slot) (o : Obj V) : Prop :=
  ∀ p ∈ o, p.1 ≠ k → ∀ s ∈ S, s ∉ kslots I T p.1

theorem keep_local {prev : Obj V} {P : Dom V → Prop} {S : List Slot} (hl : Local S P) {j : String}
    (hs : ∀ s ∈ S, s ∉ kslots I T j) (v : V) (d d' : Dom V) (h : step6 C I T prev j v d = .ok d') (hp : P d) : P d' :=
  hl d d' (fun s hm => step6_frame h (hs s hm)) hp

/-- A run splits at a key: the element `e` before its step and `f` after it differ from the first and the last one
    only in parts that other keys can change. -/
theorem run_split {prev : Obj V} {k : String} {v : V} : ∀ {ps : Obj V} {d d' : Dom V}, Keyed ps →
    oget ps k = some v → run C I T prev ps d = .ok d' →
    ∃ e f, step6 C I T prev k v e = .ok f ∧
      (∀ s, (∀ p ∈ ps, p.1 ≠ k → s ∉ kslots I T p.1) → Same s d e ∧ Same s f d')
  | [], _, _, _, hg, _ => by cases hg
  | p :: ps, d, d', hk, hg, h => by
    obtain ⟨e, h1, h2⟩ := run_cons h
    simp only [Keyed, List.map_cons, List.nodup_cons] at hk
    by_cases hp : p.1 = k
    · have : p.2 = v := by simpa [oget, hp] using hg
      subst hp this
      refine ⟨d, e, h1, fun s hs => ⟨.refl _ _, ?_⟩⟩
      refine run_keep (P := Same s e) (fun q hq a b hab ha => ha.trans (step6_frame hab (hs q ?_ ?_))) h2 (.refl _ _)
      · exact List.mem_cons_of_mem _ hq
      · exact fun he => hk.1 (List.mem_map.mpr ⟨q, hq, he⟩)
    · have hg : oget ps k = some v := by simpa [oget, hp] using hg
      obtain ⟨a, b, h3, h4⟩ := run_split hk.2 hg h2
      refine ⟨a, b, h3, fun s hs => ?_⟩
      obtain ⟨h5, h6⟩ := h4 s fun q hq => hs q (List.mem_cons_of_mem _ hq)
      exact ⟨(step6_frame h1 (hs p (List.mem_cons_self ..) hp)).trans h5, h6⟩

theorem mem_order {T : Tag} {next : Obj V} {p : String × V} (h : p ∈ order T next) : p ∈ next := by
  unfold order at h
  split at h
  · rename_i t ht
    split at h
    · rcases List.mem_cons.mp h with rfl | h
      · rename_i hx; clear h hx
        induction next with
        | nil => cases ht
        | cons q o ih =>
          simp only [oget] at ht
          split at ht
          · rename_i hq
            cases ht
            exact List.mem_cons.mpr (.inl (by rw [← beq_iff_eq.mp hq]))
          · exact List.mem_cons_of_mem _ (ih ht)
      · exact (List.mem_filter.mp h).1
    · exact h
  · exact h

/-- **An application splits at a key** of the merged object. -/
theorem apply_split {prev items next : Obj V} {d d' : Dom V} (h : spreadApply C I T prev items d = .ok (next, d'))
    {k : String} {v : V} (hk : oget next k = some v) :
    ∃ e f, step6 C I T prev k v e = .ok f ∧
      (∀ s, (∀ p ∈ next, p.1 ≠ k → s ∉ kslots I T p.1) → Same s d e ∧ Same s f d') := by
  obtain ⟨hn, hr⟩ := apply_eq h
  obtain ⟨e, f, h1, h2⟩ := run_split (order_keyed T (hn ▸ next_keyed C prev items)) ((order_oget T next k).trans hk) hr
  exact ⟨e, f, h1, fun s hs => h2 s fun p hp => hs p (mem_order hp)⟩

/-- A key that is not in the merged object changes nothing. -/
theorem apply_absent {prev items next : Obj V} {d d' : Dom V} (h : spreadApply C I T prev items d = .ok (next, d'))
    {k : String} (hk : oget next k = none) {s : Slot} (hs : ∀ p ∈ next, p.1 ≠ k → s ∉ kslots I T p.1) :
    Same s d d' := by
  obtain ⟨hn, hr⟩ := apply_eq h
  refine run_keep (P := Same s d) (fun p hp a b hab ha => ha.trans (step6_frame hab (hs p (mem_order hp) ?_))) hr
    (.refl _ _)
  intro he
  exact oget_ne_none_of_has _ _ (ohas_of_mem _ _ (mem_order hp)) (he ▸ hk)

/-! ## The induction principle -/

/-- No other attribute or spread property that the element ever had can change the parts `S`. -/
def Alone (I : Idl) (T : Tag) (k : String) (S : List Slot) (h : List (Obj V)) : Prop :=
  ∀ items ∈ h, Others I T k S items

variable {text : String} {S : List Slot} {h : List (Obj V)} {prev : Obj V} {d : Dom V}

/-- Every key of the previous merged object comes from an attribute or a spread property. -/
theorem prev_from (hR : Reach C I T text S h prev d) : ∀ p ∈ prev, ∃ items ∈ h, ∃ q ∈ items, q.1 = p.1 := by
  induction hR with
  | init => intro p hp; cases hp
  | apply hR ha ih =>
    intro p hp
    cases (apply_eq ha).1
    rcases ohas_withRemoved _ _ _ _ (ohas_of_mem _ p hp) with h1 | h1
    · obtain ⟨q, hq, he⟩ := List.mem_map.mp (ohas_merge _ _ h1)
      exact ⟨_, List.mem_cons_self .., q, hq, he⟩
    · simp only [ohas, List.any_eq_true, beq_iff_eq] at h1
      obtain ⟨q, hq, he⟩ := h1
      obtain ⟨i, hi, r, hr, her⟩ := ih q hq
      exact ⟨i, List.mem_cons_of_mem _ hi, r, hr, her.trans he⟩
  | edit _ _ _ ih => exact ih

theorem alone_next {k : String} {S' : List Slot} (hR : Reach C I T text S h prev d) (ha : Alone I T k S' h) :
    ∀ p ∈ prev, p.1 ≠ k → ∀ s ∈ S', s ∉ kslots I T p.1 := by
  intro p hp hne s hs
  obtain ⟨i, hi, q, hq, he⟩ := prev_from hR p hp
  exact he ▸ ha i hi q hq (he ▸ hne) s hs

/-- **What a key establishes holds always for its value in the last merged object**: `Q v` follows from the
    application of the value `v` when `Q` held for the previous value of the key, or `P` when it had none; `Q` and
    `P` depend only on the parts `S`, which no other key and no edit changes; and `P` holds for the new element. -/
theorem current {k : String} {Q : V → Dom V → Prop} {P : Dom V → Prop}
    (est : ∀ prev v d d', step6 C I T prev k v d = .ok d' → (∀ o, oget prev k = some o → Q o d) →
      (oget prev k = none → P d) → Q v d')
    (hl : ∀ v, Local S (Q v)) (hp : Local S P) (h0 : P { text := text })
    (hd : k.startsWith "$$" = false) (hR : Reach C I T text S h prev d) (ha : Alone I T k S h) :
    (∀ v, oget prev k = some v → Q v d) ∧ (oget prev k = none → P d) := by
  induction hR with
  | init => exact ⟨fun _ h => (nomatch h), fun _ => h0⟩
  | @apply h prev d items next d' hR hap ih =>
    have ih := ih fun i hi => ha i (List.mem_cons_of_mem _ hi)
    have hR' := Reach.apply hR hap
    have ho := alone_next hR' ha
    refine ⟨fun v hv => ?_, fun hn => ?_⟩
    · obtain ⟨e, f, h1, h2⟩ := apply_split hap hv
      have hs := fun s hs => h2 s fun p hp hne => ho p hp hne s hs
      exact hl v _ _ (fun s hm => (hs s hm).2) (est prev v e f h1
        (fun o h => hl o _ _ (fun s hm => (hs s hm).1) (ih.1 o h))
        (fun h => hp _ _ (fun s hm => (hs s hm).1) (ih.2 h)))
    · have hprev : oget prev k = none := by
        rw [(apply_eq hap).1, oget_withRemoved] at hn
        split at hn
        · rename_i hh; exact absurd hn (oget_ne_none_of_has _ _ hh)
        · split at hn
          · cases hn
          · rename_i hh
            simp only [hd, Bool.not_false, Bool.and_true, Bool.not_eq_true] at hh
            exact oget_none_of_not_has _ _ hh
      exact hp _ _ (fun s hs => apply_absent hap hn fun p hp hne => ho p hp hne s hs) (ih.2 hprev)
  | @edit h prev d x hR hx ih =>
    have ih := ih ha
    have hs : ∀ s ∈ S, Same s d (edit x d) := fun s hs => edit_frame x _ (fun e => hx (e ▸ hs))
    exact ⟨fun v hv => hl v _ _ hs (ih.1 v hv), fun hn => hp _ _ hs (ih.2 hn)⟩

end SvelteRender.Pkg02Markup10
