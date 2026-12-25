/-
  Annex D.7 (SvelteSSR), package 18-ssr-hydration-05: what applying the attributes of an element
  gives (hydrate.attribute.repair, attr.runtime.hydration-src), and when it warns.
-/
import SvelteSSR.Pkg18SsrHydration05

namespace SvelteSSR.Pkg18SsrHydration05

set_option autoImplicit false

/-! ## What an element shows for an attribute -/

/-- What an element shows for an attribute name: the content attribute, the `value` property of an
    `input` or a `textarea`, or the `checked` property of an `input` (attr.runtime.value-property, attr.runtime.checked-property). -/
inductive Shown where
  | attr (v : Option Str)
  | value (v : Str)
  | checked (b : Bool)
deriving Repr, DecidableEq

/-- What the element `tag` in the state `st` shows for the name `k`. -/
def shown (tag k : Str) (st : ElSt) : Shown :=
  if hasValue tag ∧ k = valueKey then .value st.value
  else if tag = inputTag ∧ k = checkedKey then .checked st.checked
  else .attr (attrLookup k st.attrs)

/-- What the client value `v` of the attribute `k` is to show (sec-applyattribute): the property is
    set, to the empty String and to false for `undefined` and `null`; otherwise the content attribute
    of `attrVal`, none for `undefined` and `null`. `sp`: the element has a spread attribute. -/
def wants (tag : Str) (sp : Bool) (k : Str) (v : Val) : Shown :=
  if hasValue tag ∧ k = valueKey then .value v.text
  else if tag = inputTag ∧ k = checkedKey then .checked v.truthy
  else .attr (attrVal sp k v)

theorem lookup_remove (k j : Str) : ∀ (l : List (Str × Str)),
    attrLookup j (removeAttr l k) = if k = j then none else attrLookup j l
  | [] => by simp [removeAttr, attrLookup]
  | (a, b) :: l => by
    have ih := lookup_remove k j l
    unfold removeAttr at ih ⊢
    by_cases h1 : a = k
    · subst h1
      simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false, ih, attrLookup]
      split <;> rfl
    · simp only [List.filter_cons, ne_eq, h1, not_false_eq_true, decide_true, ite_true, attrLookup, ih]
      by_cases h2 : a = j
      · subst h2; simp [Ne.symm h1]
      · simp [h2]

/-- The names of `keepsServerValue` are not `value` or `checked`. -/
theorem keeps_ne {tag k : Str} (h : keepsServerValue tag k = true) : k ≠ valueKey ∧ k ≠ checkedKey := by
  constructor <;> rintro rfl <;>
    simp [keepsServerValue, valueKey, checkedKey] at h

section one
variable (hyd dev : Bool) (tag : Str) (sp : Bool)

theorem applyOne_other (x : ElSt × List Warn) (a : Str × Val) (k : Str) (h : a.1 ≠ k) :
    shown tag k (applyOne hyd dev tag sp x a).1 = shown tag k x.1 := by
  unfold applyOne
  split
  · rename_i e; unfold shown; rw [e.2] at h
    simp [Ne.symm h]
  · split
    · rename_i e; unfold shown; rw [e.2] at h
      simp [Ne.symm h]
    · split
      · rfl
      · split <;> simp only [shown, attrLookup_setAttrIn, lookup_remove, h, ite_false]

theorem applyOne_self (x : ElSt × List Warn) (a : Str × Val) (h : (hyd && keepsServerValue tag a.1) = false) :
    shown tag a.1 (applyOne hyd dev tag sp x a).1 = wants tag sp a.1 a.2 := by
  unfold applyOne shown wants
  split
  · rfl
  · split
    · rfl
    · rw [h]
      simp only [Bool.false_eq_true, ite_false]
      split <;> rename_i e <;> simp only [attrLookup_setAttrIn, lookup_remove, ite_true, e]

theorem applyOne_keep (x : ElSt × List Warn) (a : Str × Val) (h : keepsServerValue tag a.1 = true) :
    (applyOne true dev tag sp x a).1 = x.1 := by
  unfold applyOne
  simp [keeps_ne h, h]

/-- The warning of one attribute: in development mode, for an attribute whose server value is kept,
    when the values differ. -/
theorem applyOne_warn (x : ElSt × List Warn) (a : Str × Val) :
    (applyOne hyd dev tag sp x a).2 = x.2 ++
      if hyd ∧ dev ∧ keepsServerValue tag a.1 = true ∧ (attrLookup a.1 x.1.attrs).getD [] ≠ a.2.text then
        [.attributeChanged] else [] := by
  by_cases hk : keepsServerValue tag a.1 = true
  · have := keeps_ne hk
    unfold applyOne
    cases hyd
    · simp only [this, and_false, ite_false, Bool.false_and, Bool.false_eq_true, false_and, List.append_nil]
      split <;> rfl
    · cases dev
      · simp [this, hk]
      · by_cases he : (attrLookup a.1 x.1.attrs).getD [] = a.2.text <;> simp [this, hk, he]
  · have hn : ¬(hyd = true ∧ dev = true ∧ keepsServerValue tag a.1 = true ∧
        (attrLookup a.1 x.1.attrs).getD [] ≠ a.2.text) := fun h => hk h.2.2.1
    rw [ite_eq_right hn, List.append_nil]
    have hk' : (hyd && keepsServerValue tag a.1) = false := by simp [hk]
    unfold applyOne
    rw [hk']
    split
    · rfl
    · split
      · rfl
      · simp only [Bool.false_eq_true, ite_false]
        split <;> rfl

end one

/-! ## All attributes -/

section all
variable (hyd dev : Bool) (tag : Str) (sp : Bool)

theorem foldl_other (k : Str) : ∀ (l : List (Str × Val)) (x : ElSt × List Warn), k ∉ l.map (·.1) →
    shown tag k (l.foldl (applyOne hyd dev tag sp) x).1 = shown tag k x.1
  | [], _, _ => rfl
  | a :: l, x, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [List.foldl_cons, foldl_other k l _ h.2, applyOne_other _ _ _ _ _ _ _ (Ne.symm h.1)]

theorem foldl_self (k : Str) (v : Val) (hk : (hyd && keepsServerValue tag k) = false) :
    ∀ (l : List (Str × Val)) (x : ElSt × List Warn), (l.map (·.1)).Nodup → (k, v) ∈ l →
      shown tag k (l.foldl (applyOne hyd dev tag sp) x).1 = wants tag sp k v
  | [], _, _, h => by simp at h
  | a :: l, x, hn, h => by
    simp only [List.map_cons, List.nodup_cons] at hn
    rw [List.foldl_cons]
    rcases List.mem_cons.mp h with e | h
    · subst e
      rw [foldl_other _ _ _ _ _ l _ hn.1]
      exact applyOne_self hyd dev tag sp x (k, v) hk
    · exact foldl_self k v hk l _ hn.2 h

theorem foldl_keep (k : Str) (hk : keepsServerValue tag k = true) :
    ∀ (l : List (Str × Val)) (x : ElSt × List Warn),
      shown tag k (l.foldl (applyOne true dev tag sp) x).1 = shown tag k x.1
  | [], _ => rfl
  | a :: l, x => by
    rw [List.foldl_cons, foldl_keep k hk l]
    by_cases e : a.1 = k
    · rw [applyOne_keep dev tag sp x a (e ▸ hk)]
    · exact applyOne_other _ _ _ _ _ _ _ e

/-- `keepsServerValue` reads a content attribute. -/
theorem shown_keeps {k : Str} (hk : keepsServerValue tag k = true) (st : ElSt) :
    shown tag k st = .attr (attrLookup k st.attrs) := by
  simp [shown, keeps_ne hk]

theorem foldl_warn : ∀ (l : List (Str × Val)) (x : ElSt × List Warn) (w : Warn),
    (l.map (·.1)).Nodup →
    (w ∈ (l.foldl (applyOne true dev tag sp) x).2 ↔ w ∈ x.2 ∨ (w = .attributeChanged ∧ dev = true ∧
      ∃ k v, (k, v) ∈ l ∧ keepsServerValue tag k = true ∧ (attrLookup k x.1.attrs).getD [] ≠ v.text))
  | [], x, w, _ => by simp
  | a :: l, x, w, hn => by
    simp only [List.map_cons, List.nodup_cons] at hn
    rw [List.foldl_cons, foldl_warn l _ w hn.2, applyOne_warn]
    have key : ∀ k v, (k, v) ∈ l → keepsServerValue tag k = true →
        attrLookup k (applyOne true dev tag sp x a).1.attrs = attrLookup k x.1.attrs := by
      intro k v hm hk
      have ne : a.1 ≠ k := fun e => hn.1 (e ▸ List.mem_map_of_mem (f := (·.1)) hm)
      have := applyOne_other true dev tag sp x a k ne
      rw [shown_keeps tag hk, shown_keeps tag hk] at this
      injection this
    constructor
    · rintro (h | ⟨e, d, k, v, hm, hk, hd⟩)
      · rcases List.mem_append.mp h with h | h
        · exact .inl h
        · split at h
          · rename_i c
            exact .inr ⟨by simpa using h, c.2.1, a.1, a.2, List.mem_cons_self, c.2.2.1, c.2.2.2⟩
          · simp at h
      · exact .inr ⟨e, d, k, v, List.mem_cons_of_mem _ hm, hk, by rw [← key k v hm hk]; exact hd⟩
    · rintro (h | ⟨e, d, k, v, hm, hk, hd⟩)
      · exact .inl (List.mem_append_left _ h)
      · rcases List.mem_cons.mp hm with e2 | hm
        · subst e2
          left; apply List.mem_append_right
          rw [ite_eq_left ⟨rfl, d, hk, hd⟩]; simp [e]
        · exact .inr ⟨e, d, k, v, hm, hk, by rw [key k v hm hk]; exact hd⟩

end all

/-! ## The merged object -/

theorem upsert_keys (l : List (Str × Val)) (a : Str × Val) :
    (upsert l a).map (·.1) = if a.1 ∈ l.map (·.1) then l.map (·.1) else l.map (·.1) ++ [a.1] := by
  have hc : (l.any fun b => b.1 == a.1) = true ↔ a.1 ∈ l.map (·.1) := by
    simp [List.any_eq_true, List.mem_map]
  unfold upsert
  by_cases h : a.1 ∈ l.map (·.1)
  · rw [ite_eq_left (hc.mpr h), ite_eq_left h, List.map_map]
    apply List.map_congr_left
    intro b _
    simp only [Function.comp]
    split <;> simp_all
  · rw [ite_eq_right (fun e => h (hc.mp e)), ite_eq_right h]; simp

theorem upsert_nodup {l : List (Str × Val)} (h : (l.map (·.1)).Nodup) (a : Str × Val) :
    ((upsert l a).map (·.1)).Nodup := by
  rw [upsert_keys]
  split
  · exact h
  · rename_i hn
    rw [List.nodup_append]
    exact ⟨h, by simp, fun x hx y hy e => hn (by simp at hy; subst hy; exact e ▸ hx)⟩

theorem foldl_upsert_nodup : ∀ (xs l : List (Str × Val)), (l.map (·.1)).Nodup →
    ((xs.foldl upsert l).map (·.1)).Nodup
  | [], _, h => h
  | a :: xs, _, h => foldl_upsert_nodup xs _ (upsert_nodup h a)

/-- Each name occurs once in the attributes that the client applies. -/
theorem entries_nodup (hyd : Bool) (ρ : Env) (as : List Attr) : ((entries hyd ρ as).map (·.1)).Nodup :=
  foldl_upsert_nodup _ [] (by simp)

theorem mem_upsert (l : List (Str × Val)) (a : Str × Val) : a ∈ upsert l a := by
  unfold upsert
  split
  · rename_i h
    obtain ⟨b, hb, e⟩ := List.any_eq_true.mp h
    exact List.mem_map.mpr ⟨b, hb, by simp [eq_of_beq e]⟩
  · simp

theorem mem_upsert_ne {l : List (Str × Val)} {a b : Str × Val} (h : b ∈ l) (ne : b.1 ≠ a.1) : b ∈ upsert l a := by
  unfold upsert
  split
  · exact List.mem_map.mpr ⟨b, h, by simp [ne]⟩
  · simp [h]

theorem foldl_upsert_mem {b : Str × Val} : ∀ (xs l : List (Str × Val)), b ∈ l → b.1 ∉ xs.map (·.1) →
    b ∈ xs.foldl upsert l
  | [], _, h, _ => h
  | a :: xs, _, h, hn => by
    simp only [List.map_cons, List.mem_cons, not_or] at hn
    exact foldl_upsert_mem xs _ (mem_upsert_ne h hn.1) hn.2

/-- **The last value of a name in source order is the one that the client applies** (attr.spread.merge):
    the value `v` that the attribute `a` gives the name `k`, when neither the rest of `a` (an object may
    not have a name twice, but the model allows it) nor a later attribute has that name, and `a` is not
    a static attribute that hydration trusts. -/
theorem entries_mem (hyd : Bool) (ρ : Env) (pre post : List Attr) (a : Attr) (xs ys : List (Str × Val))
    (k : Str) (v : Val) (hv : a.vals ρ = xs ++ (k, v) :: ys) (h1 : k ∉ ys.map (·.1))
    (h2 : ∀ b ∈ post, k ∉ (b.vals ρ).map (·.1)) (ht : (hyd && a.trusted (pre ++ a :: post)) = false) :
    (k, v) ∈ entries hyd ρ (pre ++ a :: post) := by
  unfold entries
  simp only [List.filter_append, List.filter_cons, ht, Bool.not_false, ite_true, List.flatMap_append,
    List.flatMap_cons, hv, List.foldl_append, List.foldl_cons]
  refine foldl_upsert_mem _ _ (foldl_upsert_mem _ _ (mem_upsert _ _) h1) ?_
  intro hm
  obtain ⟨c, hc, e⟩ := List.mem_map.mp hm
  obtain ⟨b, hb, hb2⟩ := List.mem_flatMap.mp hc
  exact h2 b (List.mem_filter.mp hb).1 (List.mem_map.mpr ⟨c, hb2, e⟩)

/-! ## The element after all its attributes were applied -/

theorem drops_input {tag : Str} {as : List Attr} (h : dropsDefaults tag as = true) : tag = inputTag := by
  simp only [dropsDefaults, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1

theorem applyAll_shown (hyd dev : Bool) (ρ : Env) (tag : Str) (as : List Attr) (st : ElSt) (k : Str) :
    shown tag k (applyAll hyd dev ρ tag as st).1 =
      shown tag k ((entries hyd ρ as).foldl (applyOne hyd dev tag (hasSpread as)) (st, [])).1 := by
  unfold applyAll
  simp only
  split
  · rename_i h
    have ht := drops_input (Bool.and_eq_true _ _ ▸ h).2
    unfold shown
    simp only [ht, hasValue, true_or, true_and, lookup_remove]
    split
    · rfl
    · split
      · rfl
      · rename_i h1 h2; simp [Ne.symm h1, Ne.symm h2]
  · rfl

theorem applyAll_warn (dev : Bool) (ρ : Env) (tag : Str) (as : List Attr) (st : ElSt) (w : Warn) :
    w ∈ (applyAll true dev ρ tag as st).2 ↔ w = .attributeChanged ∧ dev = true ∧
      ∃ k v, (k, v) ∈ entries true ρ as ∧ keepsServerValue tag k = true ∧ (attrLookup k st.attrs).getD [] ≠ v.text := by
  have e : (applyAll true dev ρ tag as st).2 =
      ((entries true ρ as).foldl (applyOne true dev tag (hasSpread as)) (st, [])).2 := by
    unfold applyAll; simp only; split <;> rfl
  rw [e, foldl_warn _ _ _ _ _ _ (entries_nodup true ρ as)]
  simp

/-- **hydrate.attribute.repair** for one element, whatever the state `st` that the server gave it: after
    the client has applied its attributes, the element shows the client value of each of them, whether
    it is set as a content attribute or as a property, except for those of attr.runtime.hydration-src,
    for which it shows what the server rendered. -/
theorem repair (dev : Bool) (ρ : Env) (tag : Str) (as : List Attr) (st : ElSt) (k : Str) (v : Val)
    (h : (k, v) ∈ entries true ρ as) :
    shown tag k (applyAll true dev ρ tag as st).1 =
      if keepsServerValue tag k then shown tag k st else wants tag (hasSpread as) k v := by
  rw [applyAll_shown]
  split
  · rename_i hk; exact foldl_keep dev tag _ k hk _ _
  · rename_i hk
    exact foldl_self true dev tag _ k v (by simpa using hk) _ _ (entries_nodup true ρ as) h

/-- An element that `mount` creates shows the client value of every attribute (sec-applyattribute). -/
theorem created (dev : Bool) (ρ : Env) (tag : Str) (as : List Attr) (k : Str) (v : Val)
    (h : (k, v) ∈ entries false ρ as) :
    shown tag k (applyAll false dev ρ tag as {}).1 = wants tag (hasSpread as) k v := by
  rw [applyAll_shown]
  exact foldl_self false dev tag _ k v rfl _ _ (entries_nodup false ρ as) h

end SvelteSSR.Pkg18SsrHydration05
