/-
  Annex D.6 (SvelteRender), work package 02-markup-10: the requirements of sec-spread-attributes and
  attr.class.spread, on the states that ApplySpreadAttributes reaches (`Reach`), for all JavaScript operations
  (`SCtx`, `SLaws`) and all interfaces of the DOM (`Idl`).

  In every theorem `items :: h` are the evaluated attributes and spread properties of all applications so far, the
  last one first; `Alone I T k S (items :: h)` says that no other name among them can change the parts `S` of the
  element (as `title` and `TITLE` can), and `S` in `Reach` that no script or user changes them.
-/
import SvelteRender.Pkg02Markup10Step
import SvelteRender.Reactive

namespace SvelteRender.Pkg02Markup10

open SvelteCore SvelteRender.Pkg02Markup09
open SvelteRender.BindEventsExt.Markup (Obj merge withRemoved oget ohas lastOf merge_last)
open SvelteRender.Unify.Spread (has_of_oget oget_ne_none_of_has ohas_of_mem oget_none_of_not_has)

variable {V : Type} {C : SCtx V} {I : Idl} {T : Tag} {text : String} {S : List Slot} {h : List (Obj V)}
  {items prev next : Obj V} {d d' : Dom V}

/-! ## The items in source order (steps 1 and 2) -/

theorem itemsValue_append {f : Js → R V (Obj V)} {sc : Scope V} : ∀ {a b : List SItem} {r : Obj V},
    itemsValue C f sc (a ++ b) = .ok r →
    ∃ ra rb, itemsValue C f sc a = .ok ra ∧ itemsValue C f sc b = .ok rb ∧ r = ra ++ rb
  | [], b, r, h => ⟨[], r, rfl, h, rfl⟩
  | .attr n v :: a, b, r, h => by
    simp only [List.cons_append, itemsValue] at h ⊢
    obtain ⟨w, hw, h⟩ := E.bind_ok h
    obtain ⟨r', h', h⟩ := E.bind_ok h
    cases ok_eq h
    obtain ⟨ra, rb, h1, h2, rfl⟩ := itemsValue_append h'
    exact ⟨(n, w) :: ra, rb, by rw [hw, h1]; rfl, h2, rfl⟩
  | .spread e :: a, b, r, h => by
    simp only [List.cons_append, itemsValue] at h ⊢
    obtain ⟨w, hw, h⟩ := E.bind_ok h
    obtain ⟨r', h', h⟩ := E.bind_ok h
    cases ok_eq h
    obtain ⟨ra, rb, h1, h2, rfl⟩ := itemsValue_append h'
    exact ⟨w ++ ra, rb, by rw [hw, h1]; rfl, h2, by simp⟩

theorem lastOf_append (a b : Obj V) (k : String) : lastOf (a ++ b) k = (lastOf b k).or (lastOf a k) := by
  unfold lastOf
  rw [List.foldl_append]
  generalize List.foldl _ none a = r
  suffices ∀ (r r' : Option V), List.foldl (fun r (p : String × V) => if (p.1 == k) = true then some p.2 else r) (r'.or r) b =
      (List.foldl (fun r (p : String × V) => if (p.1 == k) = true then some p.2 else r) r' b).or r from this r none
  induction b with
  | nil => intro r r'; rfl
  | cons p b ih =>
    intro r r'
    simp only [List.foldl_cons]
    split
    · exact ih r (some p.2)
    · exact ih r r'

/-- The names that an attribute or a spread attribute gives. -/
theorem lastOf_none {o : Obj V} {k : String} (h : ∀ p ∈ o, p.1 ≠ k) : lastOf o k = none := by
  rw [← merge_last]
  refine oget_none_of_not_has _ _ ?_
  cases hh : ohas (merge o) k with
  | false => rfl
  | true =>
    obtain ⟨p, hp, he⟩ := List.mem_map.mp (Unify.Spread.ohas_merge o k hh)
    exact absurd he (h p hp)

/-- **The last one in source order wins** (attr.spread.merge): the value of a name is the one of the last attribute
    or spread attribute of the start tag that has the name. For an attribute it is EvaluateAttributeValue of its
    value; for a spread attribute, the property of the object. What comes before it does not matter. -/
theorem source_last {f : Js → R V (Obj V)} {sc : Scope V} {pre post : List SItem} {i : SItem} {k : String}
    (h : itemsValue C f sc (pre ++ i :: post) = .ok items)
    (hp : ∀ r, itemsValue C f sc post = .ok r → ∀ p ∈ r, p.1 ≠ k) :
    ∃ o, itemsValue C f sc [i] = .ok o ∧ (∀ v, lastOf o k = some v → lastOf items k = some v) ∧
      (∀ n a, i = .attr n a → ∃ w, attrValue C.toRCtx sc a = .ok w ∧ o = [(n, w)] ∧
        (n = k → lastOf items k = some w)) := by
  obtain ⟨r1, r2, -, h2, rfl⟩ := itemsValue_append h
  obtain ⟨o, r3, h3, h4, rfl⟩ := itemsValue_append (a := [i]) h2
  have hl : ∀ v, lastOf o k = some v → lastOf (r1 ++ (o ++ r3)) k = some v := by
    intro v hv
    rw [lastOf_append, lastOf_append, lastOf_none (hp r3 h4), hv]; rfl
  refine ⟨o, h3, hl, ?_⟩
  rintro n a rfl
  simp only [itemsValue] at h3
  obtain ⟨w, hw, h3⟩ := E.bind_ok h3
  cases h3
  exact ⟨w, hw, rfl, fun hn => hl w (by simp [lastOf, hn])⟩

/-! ## Every property shows its last value -/

/-- The previous merged object of a state is that of its last application. -/
theorem reach_next (hR : Reach C I T text S h next d) : ∀ {items t}, h = items :: t →
    ∃ prev, next = nextOf C prev items := by
  induction hR with
  | init => intro _ _ e; cases e
  | apply _ ha _ => intro _ _ e; cases e; exact ⟨_, (apply_eq ha).1⟩
  | edit _ _ _ ih => intro _ _ e; exact ih e

theorem reach_last (hR : Reach C I T text S (items :: h) next d) {k : String} {v : V}
    (hv : lastOf items k = some v) : oget next k = some v := by
  obtain ⟨prev, rfl⟩ := reach_next hR rfl
  exact next_last hv

theorem reach_missing (hR : Reach C I T text S (items :: h) next d) {k : String} (hv : lastOf items k = none) :
    oget next k = some C.null ∨ oget next k = none := by
  obtain ⟨prev, rfl⟩ := reach_next hR rfl
  rw [next_missing hv]
  split
  · exact .inl rfl
  · exact .inr rfl

/-- **Spread properties are applied as attributes, and the last one wins** (attr.spread.merge, attr.spread.update):
    after every application the element shows, for every name of its attributes and spread objects, the value of the
    last one in source order (`Shows`): a String as the content attribute of the name; undefined and null as its
    absence; any other value as the property of the name if the element has a setter for it, and otherwise as the
    content attribute with ToString of the value; `class`, `style`, `value`, `selected`, `autofocus`,
    `defaultValue` and `defaultChecked` in their own way. Event handlers are listeners, not attributes. -/
theorem spread_shows (HL : SLaws C) {k : String} {v : V} (hv : lastOf items k = some v)
    (hR : Reach C I T text (kslots I T k) (items :: h) next d) (ha : Alone I T k (kslots I T k) (items :: h)) :
    Shows C I T k v d := by
  by_cases hd : k.startsWith "$$" = true
  · unfold Shows; simp [silent, hd]
  · exact (current (P := fun _ => True) (fun prev w d d' h1 h2 _ => step6_shows HL h1 h2) (shows_local k)
      (fun _ _ _ h => h) trivial (by simpa using hd) hR ha).1 v (reach_last hR hv)

/-- The ordinary case of `spread_shows`: a String value of a name that is not treated specially is the content
    attribute, whether or not the element has a property of the name; a function is not applied. -/
theorem spread_string (HL : SLaws C) {k s : String} {v : V} (hv : lastOf items k = some v)
    (hs : C.string? v = some s) (hsl : silent T k = false) (hd : isDefault T k = false)
    (hk : k ∉ ["class", "style", "autofocus", "value", "selected"])
    (hR : Reach C I T text (kslots I T k) (items :: h) next d) (ha : Alone I T k (kslots I T k) (items :: h)) :
    look d.attrs (akey T k) = some s := by
  have h1 := spread_shows HL hv hR ha
  have hf : C.isFn v = false := by
    cases hx : C.isFn v with
    | false => rfl
    | true => rw [HL.fn_string v hx] at hs; cases hs
  have hn : C.nullish v = false := by
    cases hx : C.nullish v with
    | false => rfl
    | true => rw [HL.string_nullish v hx] at hs; cases hs
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
  unfold Shows at h1
  simp only [hsl, hf, hd, hn, hs, hk, Bool.or_self, Bool.false_eq_true, ↓reduceIte, false_and, and_false,
    Option.isNone_some] at h1
  obtain ⟨t, h2, h3⟩ := h1
  rw [HL.str_string v s hs] at h2
  cases h2; exact h3

/-! ## Properties that disappear (attr.spread.removed) -/

/-- The names whose undefined and null values remove the content attribute of the name: not `autofocus` (its change
    is implementation-defined, Annex E), the `value` of an `option` (html.option.value), of an `input` and of a
    `textarea`, `checked` of an `input` (attr.spread.input-clear), and the defaults (step 6.l). -/
def Removable (T : Tag) (k : String) : Prop :=
  k ≠ "autofocus" ∧ ¬(k = "value" ∧ (T.name = "option" ∨ ctl T = true)) ∧ ¬(k = "checked" ∧ T.name = "input") ∧
    isDefault T k = false

theorem akey_class (T : Tag) : akey T "class" = (false, "class") := by
  unfold akey domName; split <;> decide +kernel

theorem akey_style (T : Tag) : akey T "style" = (false, "style") := by
  unfold akey domName; split <;> decide +kernel

theorem on_nullish (HL : SLaws C) {v : V} (hn : C.nullish v = true) : on C v = false := by
  simp [on, HL.truthy_nullish _ hn, HL.string_nullish _ hn]

/-- The step of such a name for undefined and null: it is skipped, or it removes the content attribute of the name
    and changes nothing else. -/
theorem step6_null (HL : SLaws C) {k : String} {v : V} (hr : Removable T k) (hn : C.nullish v = true)
    (h : step6 C I T prev k v d = .ok d') :
    (d' = d ∧ (silent T k = true ∨ skips C T prev k v d = true)) ∨
      (look d'.attrs (akey T k) = none ∧ ∀ s, s ≠ .attr (akey T k) → Same s d d') := by
  obtain ⟨h1, h2, h3, h4⟩ := hr
  have hon := on_nullish HL hn
  unfold step6 at h
  rw [HL.fn_nullish v hn, Bool.or_false] at h
  split at h
  · rename_i hs; cases ok_eq h; exact .inl ⟨rfl, .inl hs⟩
  split at h
  · rename_i hk
    rw [HL.class_nullish _ v hn] at h
    cases ok_eq h
    rw [hk, akey_class]
    exact .inr ⟨by simp, fun s hs => same_delA d hs⟩
  split at h
  · rename_i hk
    cases ok_eq h
    rw [hk, akey_style]
    exact .inr ⟨by simp, fun s hs => same_delA d hs⟩
  rw [ite_eq_right (fun e => h2 ⟨e.2.1, .inl e.1⟩)] at h
  split at h
  · rename_i hs; cases ok_eq h; exact .inl ⟨rfl, .inr hs⟩
  unfold act at h
  rw [ite_eq_right h1, ite_eq_right (by simp [hn])] at h
  split at h
  · rename_i hs
    rw [hon] at h
    cases ok_eq h
    rw [hs.2, akey_selected]
    exact .inr ⟨by simp, fun s hs => same_delA d hs⟩
  rw [ite_eq_right (by simp [h4])] at h
  rw [ite_eq_right (fun e => h2 ⟨e.1, .inr e.2⟩)] at h
  cases ok_eq h
  exact .inr ⟨by simp [look_del], fun s hs => same_del d hs⟩

/-- What depends only on one content attribute. -/
theorem attr_local (k : Key) (p : Option String → Prop) : Local [.attr k] (fun d : Dom V => p (look d.attrs k)) := by
  intro d d' h hq
  have : look d'.attrs k = look d.attrs k := h _ (List.mem_singleton_self _)
  show p _
  rw [this]; exact hq

/-- **A property that is not in the merged object has no attribute** (attr.spread.removed): after an application in
    which no attribute and no spread object has the name `k`, the element has no content attribute of that name,
    whatever the earlier applications gave it. So when a property disappears, its attribute is removed; it is the
    same when its value becomes undefined or null. -/
theorem spread_removed (HL : SLaws C) {k : String} (hd : k.startsWith "$$" = false) (hr : Removable T k)
    (hv : lastOf items k = none ∨ ∃ v, lastOf items k = some v ∧ C.nullish v = true)
    (hsl : silent T k = false)
    (hR : Reach C I T text [.attr (akey T k)] (items :: h) next d) (ha : Alone I T k [.attr (akey T k)] (items :: h)) :
    look d.attrs (akey T k) = none := by
  have h1 := current (Q := fun v d => C.nullish v = true → look d.attrs (akey T k) = none)
    (P := fun d => look d.attrs (akey T k) = none)
    (fun prev w d d' h1 h2 h3 hn => by
      rcases step6_null HL hr hn h1 with ⟨rfl, hs | hs⟩ | ⟨h4, -⟩
      · rw [hsl] at hs; cases hs
      · simp only [skips, Bool.and_eq_true] at hs
        have he := HL.same_eq _ _ hs.1
        cases hg : oget prev k with
        | none => exact h3 hg
        | some o => exact h2 o hg (by rw [show o = w by simpa [prevOf, hg] using he]; exact hn)
      · exact h4)
    (fun v => attr_local _ (fun o => C.nullish v = true → o = none)) (attr_local _ (· = none))
    rfl hd hR ha
  rcases hv with hv | ⟨v, hv, hn⟩
  · rcases reach_missing hR hv with h2 | h2
    · exact h1.1 _ h2 HL.nullish_null
    · exact h1.2 h2
  · exact h1.1 _ (reach_last hR hv) hn

/-! ## Functions and `$$` names (attr.spread.skipped) -/

/-- **A name that starts with `$$` and a function are skipped** (attr.spread.skipped): their step leaves every element
    as it is, in every state and for every previous merged object. (A function whose name starts with `on` is an
    event handler.) -/
theorem step6_skipped {k : String} {v : V} (hk : k.startsWith "$$" = true ∨ C.isFn v = true) :
    step6 C I T prev k v d = .ok d := by
  unfold step6
  rw [ite_eq_left]
  · rfl
  · rcases hk with hk | hk <;> simp [silent, hk]

/-- **Where a content attribute comes from** (attr.spread.skipped): if an element has a content attribute that no
    script set, then some attribute or spread property that it had in some application, whose name can set it, does
    not start with `$$` and had there a value that is not a function (or its name is one of those that set an
    attribute when they disappear, such as the `value` of an `option`). -/
theorem attr_from_items (HL : SLaws C) {key : Key} (hR : Reach C I T text [.attr key] h next d)
    (hk : look d.attrs key ≠ none) :
    ∃ items ∈ h, ∃ p ∈ items, .attr key ∈ kslots I T p.1 ∧ p.1.startsWith "$$" = false ∧
      (C.isFn p.2 = false ∨ ¬ Removable T p.1) := by
  refine Classical.byContradiction fun hc0 => hk ?_
  have hc : ∀ items ∈ h, ∀ p ∈ items, .attr key ∈ kslots I T p.1 → C.isFn p.2 = true ∧ Removable T p.1 := by
    intro items hi p hp hs
    refine Classical.byContradiction fun hn => hc0 ⟨items, hi, p, hp, hs, ?_, ?_⟩
    · cases hx : p.1.startsWith "$$" with
      | false => rfl
      | true => simp [kslots, silent, hx] at hs
    · cases hx : C.isFn p.2 with
      | false => exact .inl rfl
      | true => exact .inr fun hr => hn ⟨hx, hr⟩
  clear hk hc0
  induction hR with
  | init => rfl
  | @edit h prev d x _ hx ih =>
    have h1 : Same (.attr key) d (edit x d) := edit_frame x _ (fun e => hx (e ▸ List.mem_singleton_self _))
    rw [show look (edit x d).attrs key = look d.attrs key from h1]; exact ih hc
  | @apply h prev d items next d' hR hap ih =>
    have h0 := ih fun i hi => hc i (List.mem_cons_of_mem _ hi)
    obtain ⟨hn, hr⟩ := apply_eq hap
    refine run_keep (P := fun d => look d.attrs key = none) (fun p hp a b hab ha => ?_) hr h0
    by_cases hs : .attr key ∈ kslots I T p.1
    · -- the value is the last one of the items, a function, or null
      have hp := mem_order hp
      have hg : oget next p.1 = some p.2 := Unify.Spread.keyed_lookup next (hn ▸ next_keyed C prev items) _ _ hp
      have hR' := Reach.apply hR hap
      obtain ⟨i, hi, q, hq, he⟩ := prev_from hR' p hp
      have hrm : Removable T p.1 := he ▸ (hc i hi q hq (he ▸ hs)).2
      cases hl : lastOf items p.1 with
      | some v =>
        have : p.2 = v := Option.some.inj (hg.symm.trans (reach_last hR' hl))
        -- the last value is one of the items
        have hm : ∃ q ∈ items, q.1 = p.1 ∧ q.2 = v := by
          clear hc hn hr hap hR' hg hs hi hq ih hab
          have : ∀ (l : Obj V) (r : Option V), l.foldl (fun r (q : String × V) => if (q.1 == p.1) = true then some q.2 else r) r = some v →
              r = some v ∨ ∃ q ∈ l, q.1 = p.1 ∧ q.2 = v := by
            intro l
            induction l with
            | nil => intro r h; exact .inl h
            | cons q l ih =>
              intro r h
              rcases ih _ h with h | ⟨q', h1, h2⟩
              · dsimp only at h
                split at h
                · rename_i hq; cases h; exact .inr ⟨q, List.mem_cons_self .., by simpa using hq, rfl⟩
                · exact .inl h
              · exact .inr ⟨q', List.mem_cons_of_mem _ h1, h2⟩
          rcases this items none hl with h | h
          · cases h
          · exact h
        obtain ⟨q, hq, h1, h2⟩ := hm
        have hf := (hc items (List.mem_cons_self ..) q hq (h1 ▸ hs)).1
        rw [step6_skipped (.inr (by rw [this, ← h2]; exact hf))] at hab
        cases hab; exact ha
      | none =>
        have hnull : p.2 = C.null := by
          rcases reach_missing hR' hl with h1 | h1
          · exact Option.some.inj (hg.symm.trans h1)
          · rw [hg] at h1; cases h1
        rcases step6_null HL hrm (hnull ▸ HL.nullish_null) hab with ⟨rfl, -⟩ | ⟨h1, h2⟩
        · exact ha
        · by_cases hk : key = akey T p.1
          · rw [hk]; exact h1
          · rw [show look b.attrs key = look a.attrs key from h2 (.attr key) (fun e => hk (Slot.attr.inj e))]; exact ha
    · rw [show look b.attrs key = look a.attrs key from step6_frame hab hs]; exact ha

/-! ## `value` (attr.spread.value) -/

theorem silent_value (h : T.name ≠ "select") : silent T "value" = false := by
  have h1 : ("value" : String).startsWith "$$" = false := by decide +kernel
  have h2 : Unify.Spread.evKey "value" = false := by decide +kernel
  have h3 : Unify.Spread.otherOnKey "value" = false := by decide +kernel
  simp [silent, h1, h2, h3, h]

/-- **A spread `value` sets the `value` property** (attr.spread.value): after every application the property has been
    assigned the last value (`Reflects`), unless that is undefined or null; for an `input` or a `textarea` whose
    value is a state of its own, the value is ToString of it, sanitized. (For a `select` see html.select.spread.) -/
theorem spread_value (HL : SLaws C) {v : V} (hsel : T.name ≠ "select") (hv : lastOf items "value" = some v)
    (hf : C.isFn v = false) (hn : C.nullish v = false)
    (hR : Reach C I T text (propSlots I T "value") (items :: h) next d)
    (ha : Alone I T "value" (propSlots I T "value") (items :: h)) :
    Reflects C.toACtx I T "value" v d ∧
      (I.kind T.ns T.name "value" = .value → T.own I = true →
        ∃ s, C.toStr v = .ok s ∧ d.valueOf I T = I.sanitize T.type s) := by
  have h1 := (current (Q := fun v d => C.isFn v = false → C.nullish v = false → Reflects C.toACtx I T "value" v d)
    (P := fun _ => True)
    (fun prev w d d' h1 h2 _ hf hn => by
      unfold step6 at h1
      simp only [silent_value hsel, hf, hn, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        show ("value" : String) ≠ "class" by decide, show ("value" : String) ≠ "style" by decide, and_false] at h1
      split at h1
      · rename_i hs
        cases ok_eq h1
        simp only [skips, Bool.and_eq_true] at hs
        have he := HL.same_eq _ _ hs.1
        cases hg : oget prev "value" with
        | none =>
          have : w = C.undefined := by simpa [prevOf, hg] using he.symm
          rw [this, HL.nullish_undefined] at hn; cases hn
        | some o =>
          have : o = w := by simpa [prevOf, hg] using he
          exact this ▸ h2 o hg (this ▸ hf) (this ▸ hn)
      · unfold act at h1
        rw [ite_eq_right (by decide), ite_eq_left ⟨rfl, hn⟩] at h1
        exact setProp_reflects h1)
    (fun v d d' hs hq hf hn => reflects_local _ v d d' hs (hq hf hn)) (fun _ _ _ h => h) trivial
    (by decide +kernel) hR ha).1 v (reach_last hR hv) hf hn
  refine ⟨h1, fun hk ho => ?_⟩
  simp only [Reflects, hk] at h1
  obtain ⟨s, h2, h3, -⟩ := h1
  exact ⟨s, h2, by simp [Dom.valueOf, h3 ho]⟩

/-- **… rather than the `value` attribute** (attr.spread.value): an `input` or a `textarea` whose value is a state of
    its own never gets a content attribute `value` from the values of its `value`, in any sequence of applications;
    only another name (such as `defaultValue`) can set it. -/
theorem value_no_attribute (hc : ctl T = true) (hk : I.kind T.ns T.name "value" = .value) (ho : T.own I = true)
    (hR : Reach C I T text [.attr (false, "value")] h next d) (ha : Alone I T "value" [.attr (false, "value")] h) :
    look d.attrs (false, "value") = none := by
  have h1 := current (Q := fun _ d => look d.attrs (false, "value") = none)
    (P := fun d => look d.attrs (false, "value") = none)
    (fun prev w d d' h1 h2 h3 => by
      have h4 : look d.attrs (false, "value") = none := by
        cases hg : oget prev "value" with
        | none => exact h3 hg
        | some o => exact h2 o hg
      rw [show look d'.attrs _ = _ from step6_frame h1 (s := .attr (false, "value")) ?_]
      · exact h4
      · unfold kslots
        split
        · simp
        · simp [propSlots, hk, ho, hc])
    (fun _ => attr_local _ (· = none)) (attr_local _ (· = none))
    rfl (by decide +kernel) hR ha
  cases hg : oget next "value" with
  | none => exact h1.2 hg
  | some o => exact h1.1 o hg

/-! ## `value` and `checked` of an `input` that become undefined or null (attr.spread.input-clear) -/

/-- The part that holds the default value of a control. -/
def defaultSlot (T : Tag) : Slot := if T.name == "textarea" then .text else .attr (false, "value")

theorem default_same {a b : Dom V} (h : Same (defaultSlot T) a b) : b.defaultOf T = a.defaultOf T := by
  unfold defaultSlot at h
  unfold Dom.defaultOf
  split at h <;> rename_i ht
  · simp only [ht, ↓reduceIte]; exact h
  · simp only [ht, Bool.false_eq_true, ↓reduceIte]
    rw [show look b.attrs _ = _ from h]

/-- The step for an undefined or null `value` of an `input` or a `textarea` whose value is a state of its own: unless
    it is skipped, it sets the value to the empty String, or to the default value when the previous value was
    undefined, and changes nothing else, so the default value stays. -/
theorem clear_value (HL : SLaws C) {v : V} (hc : ctl T = true) (ho : T.own I = true) (hn : C.nullish v = true)
    (hs : skips C T prev "value" v d = false) (h : step6 C I T prev "value" v d = .ok d') :
    d' = { d with value := some (if C.isUndefined (prevOf C prev "value") then d.defaultOf T else "") } := by
  have hsel : T.name ≠ "select" := by
    intro e; rw [ctl, e] at hc; exact absurd hc (by decide)
  have hopt : T.name ≠ "option" := by
    intro e; rw [ctl, e] at hc; exact absurd hc (by decide)
  unfold step6 at h
  have hd : isDefault T "value" = false := by simp [isDefault, run_value]
  simp only [silent_value hsel, HL.fn_nullish v hn, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hs, hopt, false_and,
    show ("value" : String) ≠ "class" by decide, show ("value" : String) ≠ "style" by decide] at h
  unfold act at h
  rw [ite_eq_right (by decide), ite_eq_right (by simp [hn]), ite_eq_right (by simp [hopt]),
    ite_eq_right (by simp [hd]), ite_eq_left hn, ite_eq_left ⟨rfl, hc⟩] at h
  cases ok_eq h
  simp [setValue, ho]

/-- **A `value` that becomes undefined or null clears the control** (attr.spread.input-clear): in an application whose
    merged object has an undefined or null `value` that is not SameValue to the previous one,
    * the value is then the empty String if the previous merged object had a value that was not undefined, and
      otherwise the default value that the control has when the key is applied (`e`);
    * the step leaves the default value unchanged; when no other name of the merged object can change it, it is
      after the application what it was before.
    `spread_removed` covers a `value` that disappears: the merged object then has null for it. -/
theorem input_clear_value (HL : SLaws C) {v : V} (hc : ctl T = true) (ho : T.own I = true)
    (hp : spreadApply C I T prev items d = .ok (next, d')) (hv : oget next "value" = some v)
    (hn : C.nullish v = true) (hs : C.sameValue (prevOf C prev "value") v = false)
    (ha : Others I T "value" [.value] next) :
    ∃ e : Dom V, Same .value d e ∧
      d'.valueOf I T = I.sanitize T.type (if C.isUndefined (prevOf C prev "value") then e.defaultOf T else "") ∧
      (Others I T "value" [defaultSlot T] next → e.defaultOf T = d.defaultOf T ∧ d'.defaultOf T = d.defaultOf T) := by
  obtain ⟨e, f, h1, h2⟩ := apply_split hp hv
  have h3 := clear_value HL hc ho hn (by simp [skips, hs]) h1
  have h4 := h2 .value fun p hp hne => ha p hp hne _ (List.mem_singleton_self _)
  refine ⟨e, h4.1, ?_, fun hd => ?_⟩
  · unfold Dom.valueOf
    rw [show d'.value = f.value from h4.2, h3]; rfl
  · have h5 := h2 (defaultSlot T) fun p hp hne => hd p hp hne _ (List.mem_singleton_self _)
    have h6 : f.defaultOf T = e.defaultOf T := by rw [h3]; rfl
    exact ⟨default_same h5.1, by rw [default_same h5.2, h6, default_same h5.1]⟩

theorem silent_checked : silent T "checked" = false := by
  have h1 : ("checked" : String).startsWith "$$" = false := by decide +kernel
  have h2 : Unify.Spread.evKey "checked" = false := by decide +kernel
  have h3 : Unify.Spread.otherOnKey "checked" = false := by decide +kernel
  have h4 : ∀ ns, runName ns "checked" ≠ "defaultValue" := by
    intro ns; cases ns <;> decide +kernel
  simp [silent, h1, h2, h3, h4]

theorem default_checked_key : isDefault T "checked" = false := by
  have h4 : ∀ ns, runName ns "checked" = "checked" := by
    intro ns; cases ns <;> first | rfl | decide +kernel
  simp [isDefault, h4]

/-- The same for the step of `checked` of an `input`. -/
theorem clear_checked (HL : SLaws C) {v : V} (ht : T.name = "input") (hn : C.nullish v = true)
    (hs : skips C T prev "checked" v d = false) (h : step6 C I T prev "checked" v d = .ok d') :
    d' = { d with checked := some (C.isUndefined (prevOf C prev "checked") && d.defaultCheckedOf) } := by
  unfold step6 at h
  simp only [silent_checked, HL.fn_nullish v hn, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hs, ht, false_and,
    show ("checked" : String) ≠ "class" by decide, show ("checked" : String) ≠ "style" by decide,
    show ("input" : String) ≠ "option" by decide] at h
  unfold act at h
  rw [ite_eq_right (by decide), ite_eq_right (by simp), ite_eq_right (by simp [ht]),
    ite_eq_right (by simp [default_checked_key]), ite_eq_left hn, ite_eq_right (by simp), ite_eq_left ⟨rfl, ht⟩] at h
  exact (ok_eq h).symm

/-- **A `checked` that becomes undefined or null clears the checkedness** (attr.spread.input-clear): it is then false if
    the previous merged object had a value that was not undefined, and otherwise the default checkedness; the step
    leaves the default checkedness unchanged. -/
theorem input_clear_checked (HL : SLaws C) {v : V} (ht : T.name = "input")
    (hp : spreadApply C I T prev items d = .ok (next, d')) (hv : oget next "checked" = some v)
    (hn : C.nullish v = true) (hs : C.sameValue (prevOf C prev "checked") v = false)
    (ha : Others I T "checked" [.checked] next) :
    ∃ e : Dom V, Same .checked d e ∧
      d'.checkedOf = (C.isUndefined (prevOf C prev "checked") && e.defaultCheckedOf) ∧
      (Others I T "checked" [.attr (false, "checked")] next →
        e.defaultCheckedOf = d.defaultCheckedOf ∧ d'.defaultCheckedOf = d.defaultCheckedOf) := by
  obtain ⟨e, f, h1, h2⟩ := apply_split hp hv
  have h3 := clear_checked HL ht hn (by simp [skips, hs]) h1
  have h4 := h2 .checked fun p hp hne => ha p hp hne _ (List.mem_singleton_self _)
  refine ⟨e, h4.1, ?_, fun hd => ?_⟩
  · unfold Dom.checkedOf
    rw [show d'.checked = f.checked from h4.2, h3]; rfl
  · have h5 := h2 (.attr (false, "checked")) fun p hp hne => hd p hp hne _ (List.mem_singleton_self _)
    have h6 : f.defaultCheckedOf = e.defaultCheckedOf := by rw [h3]; rfl
    have h7 : ∀ {a b : Dom V}, Same (.attr (false, "checked")) a b → b.defaultCheckedOf = a.defaultCheckedOf := by
      intro a b h; unfold Dom.defaultCheckedOf; rw [show look b.attrs _ = _ from h]
    exact ⟨h7 h5.1, by rw [h7 h5.2, h6, h7 h5.1]⟩

/-- The step of `value` or `checked` for a value that the previous merged object has too: it changes nothing, also
    when the value is undefined and the element has the attribute of the name (step 6.c). For an `option` step 6.j is
    performed. -/
theorem step6_unchanged {k : String} {v o : V} (hk : k = "value" ∨ k = "checked") (ht : T.name ≠ "option")
    (hg : oget prev k = some o) (hs : C.sameValue o v = true) : step6 C I T prev k v d = .ok d := by
  have h1 : skips C T prev k v d = true := by
    have h2 : ohas prev k = true := has_of_oget _ _ _ hg
    have h3 : (k == "value" || k == "checked") = true := by rcases hk with rfl | rfl <;> decide
    simp [skips, prevOf, hg, hs, h2, h3]
  unfold step6
  split
  · rfl
  · have h4 : k ≠ "class" := by rcases hk with rfl | rfl <;> decide
    have h5 : k ≠ "style" := by rcases hk with rfl | rfl <;> decide
    simp only [h4, h5, ht, false_and, ↓reduceIte]
    rfl

/-- **An unchanged `value` or `checked` is not applied again** (attr.spread.input-clear): when both merged objects have
    the property with SameValue values (undefined and null included), the value and the checkedness of the control
    are after the application what they were, whatever the user or a script made of them, and so are the default
    value and the default checkedness, unless another name of the merged object can change them. -/
theorem input_unchanged {v o : V} (hc : ctl T = true) (hp : spreadApply C I T prev items d = .ok (next, d')) :
    (oget next "value" = some v → oget prev "value" = some o → C.sameValue o v = true →
      Others I T "value" [.value, defaultSlot T] next →
      d'.value = d.value ∧ d'.defaultOf T = d.defaultOf T ∧ d'.valueOf I T = d.valueOf I T) ∧
    (oget next "checked" = some v → oget prev "checked" = some o → C.sameValue o v = true →
      Others I T "checked" [.checked, .attr (false, "checked")] next →
      d'.checked = d.checked ∧ d'.defaultCheckedOf = d.defaultCheckedOf ∧ d'.checkedOf = d.checkedOf) := by
  have hopt : T.name ≠ "option" := by
    intro e; rw [ctl, e] at hc; exact absurd hc (by decide)
  constructor
  · intro hv hg hs ha
    obtain ⟨e, f, h1, h2⟩ := apply_split hp hv
    rw [step6_unchanged (.inl rfl) hopt hg hs] at h1
    cases ok_eq h1
    have h3 := h2 .value fun p hp hne => ha p hp hne _ (by simp)
    have h4 := h2 (defaultSlot T) fun p hp hne => ha p hp hne _ (by simp)
    have h5 : d'.value = d.value := (show d'.value = e.value from h3.2).trans h3.1
    have h6 : d'.defaultOf T = d.defaultOf T := (default_same h4.2).trans (default_same h4.1)
    exact ⟨h5, h6, by unfold Dom.valueOf; rw [h5, h6]⟩
  · intro hv hg hs ha
    obtain ⟨e, f, h1, h2⟩ := apply_split hp hv
    rw [step6_unchanged (.inr rfl) hopt hg hs] at h1
    cases ok_eq h1
    have h3 := h2 .checked fun p hp hne => ha p hp hne _ (by simp)
    have h4 := h2 (.attr (false, "checked")) fun p hp hne => ha p hp hne _ (by simp)
    have h5 : d'.checked = d.checked := (show d'.checked = e.checked from h3.2).trans h3.1
    have h6 : d'.defaultCheckedOf = d.defaultCheckedOf := by
      unfold Dom.defaultCheckedOf
      rw [show look d'.attrs _ = look e.attrs _ from h4.2, show look e.attrs _ = look d.attrs _ from h4.1]
    exact ⟨h5, h6, by unfold Dom.checkedOf; rw [h5, h6]⟩

/-- The step for an undefined or null `value` that had no value before (the previous merged object has none, or
    undefined), on a control whose value nobody has set: it is the default value, also when the step is skipped
    because the value is undefined too, and the default stays. -/
theorem clear_value_new (HL : SLaws C) {v : V} (hc : ctl T = true) (ho : T.own I = true) (hn : C.nullish v = true)
    (hp : C.isUndefined (prevOf C prev "value") = true) (h : step6 C I T prev "value" v d = .ok d') :
    (d'.value = some (d.defaultOf T) ∨ d'.value = d.value) ∧ d'.defaultOf T = d.defaultOf T := by
  cases hs : skips C T prev "value" v d with
  | false =>
    have h1 := clear_value HL hc ho hn hs h
    rw [ite_eq_left hp] at h1
    subst h1
    exact ⟨.inl rfl, rfl⟩
  | true =>
    have hsel : T.name ≠ "select" := by
      intro e; rw [ctl, e] at hc; exact absurd hc (by decide)
    have hopt : T.name ≠ "option" := by
      intro e; rw [ctl, e] at hc; exact absurd hc (by decide)
    unfold step6 at h
    simp only [silent_value hsel, HL.fn_nullish v hn, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hs, hopt, false_and,
      show ("value" : String) ≠ "class" by decide, show ("value" : String) ≠ "style" by decide] at h
    cases ok_eq h
    exact ⟨.inr rfl, rfl⟩

/-- **At its creation a control with an undefined or null `value` has its default value** (attr.spread.input-clear):
    in the first application there is no previous value, so the value is the default value (`e` is the control when
    the key is applied); if no other name of the merged object changes the default, it is the one of the element.
    With `input_clear_value` this covers every application whose value is not SameValue to the previous one;
    `input_unchanged` is about the others. -/
theorem input_create_value (HL : SLaws C) {v : V} (hc : ctl T = true) (ho : T.own I = true)
    (hp : spreadApply C I T [] items d = .ok (next, d')) (h0 : d.value = none) (hv : oget next "value" = some v)
    (hn : C.nullish v = true) (ha : Others I T "value" [.value] next) :
    (∃ e : Dom V, d'.valueOf I T = I.sanitize T.type (e.defaultOf T) ∧
      (e = d' ∨ ∃ f, step6 C I T [] "value" v e = .ok f)) ∧
      (Others I T "value" [defaultSlot T] next →
        d'.valueOf I T = I.sanitize T.type (d.defaultOf T) ∧ d'.defaultOf T = d.defaultOf T) := by
  obtain ⟨e, f, h1, h2⟩ := apply_split hp hv
  obtain ⟨h3, h4⟩ := clear_value_new (prev := []) HL hc ho hn HL.isUndefined_undefined h1
  have h5 := h2 .value fun p hp hne => ha p hp hne _ (List.mem_singleton_self _)
  have he : e.value = none := (show e.value = d.value from h5.1).trans h0
  have hf : d'.value = f.value := h5.2
  have h6 : Others I T "value" [defaultSlot T] next → e.defaultOf T = d.defaultOf T ∧ d'.defaultOf T = f.defaultOf T :=
    fun hd => by
      have h7 := h2 (defaultSlot T) fun p hp hne => hd p hp hne _ (List.mem_singleton_self _)
      exact ⟨default_same h7.1, default_same h7.2⟩
  rcases h3 with h3 | h3
  · have h8 : d'.valueOf I T = I.sanitize T.type (e.defaultOf T) := by
      unfold Dom.valueOf; rw [hf, h3]; rfl
    exact ⟨⟨e, h8, .inr ⟨f, h1⟩⟩, fun hd => ⟨by rw [h8, (h6 hd).1], by rw [(h6 hd).2, h4, (h6 hd).1]⟩⟩
  · have h8 : d'.valueOf I T = I.sanitize T.type (d'.defaultOf T) := by
      unfold Dom.valueOf; rw [hf, h3, he]; rfl
    exact ⟨⟨d', h8, .inl rfl⟩, fun hd => ⟨by rw [h8, (h6 hd).2, h4, (h6 hd).1], by rw [(h6 hd).2, h4, (h6 hd).1]⟩⟩

/-- The same for `checked` of an `input`: at the creation it has its default checkedness. -/
theorem input_create_checked (HL : SLaws C) {v : V} (ht : T.name = "input")
    (hp : spreadApply C I T [] items d = .ok (next, d')) (h0 : d.checked = none) (hv : oget next "checked" = some v)
    (hn : C.nullish v = true) (ha : Others I T "checked" [.checked] next)
    (hd : Others I T "checked" [.attr (false, "checked")] next) :
    d'.checkedOf = d.defaultCheckedOf ∧ d'.defaultCheckedOf = d.defaultCheckedOf := by
  obtain ⟨e, f, h1, h2⟩ := apply_split hp hv
  have h5 := h2 .checked fun p hp hne => ha p hp hne _ (List.mem_singleton_self _)
  have h6 := h2 (.attr (false, "checked")) fun p hp hne => hd p hp hne _ (List.mem_singleton_self _)
  have h7 : ∀ {a b : Dom V}, Same (.attr (false, "checked")) a b → b.defaultCheckedOf = a.defaultCheckedOf := by
    intro a b h; unfold Dom.defaultCheckedOf; rw [show look b.attrs _ = _ from h]
  have he : e.checked = none := (show e.checked = d.checked from h5.1).trans h0
  have hf : d'.checked = f.checked := h5.2
  have h3 : (f.checked = some e.defaultCheckedOf ∨ f.checked = e.checked) ∧ f.defaultCheckedOf = e.defaultCheckedOf := by
    cases hs : skips C T [] "checked" v e with
    | false =>
      have h8 := clear_checked HL ht hn hs h1
      rw [show C.isUndefined (prevOf C [] "checked") = true from HL.isUndefined_undefined, Bool.true_and] at h8
      subst h8; exact ⟨.inl rfl, rfl⟩
    | true =>
      unfold step6 at h1
      simp only [silent_checked, HL.fn_nullish v hn, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hs, ht, false_and,
        show ("checked" : String) ≠ "class" by decide, show ("checked" : String) ≠ "style" by decide,
        show ("input" : String) ≠ "option" by decide] at h1
      cases ok_eq h1; exact ⟨.inr rfl, rfl⟩
  have hdef : d'.defaultCheckedOf = d.defaultCheckedOf := by rw [h7 h6.2, h3.2, h7 h6.1]
  refine ⟨?_, hdef⟩
  unfold Dom.checkedOf
  rcases h3.1 with h8 | h8
  · rw [hf, h8, ← h7 h6.1]; rfl
  · rw [hf, h8, he, ← hdef]; rfl

/-! ## Boolean attribute names -/

/-- The names whose value, when it is no String, is assigned to the property of the name: the element has a setter of
    the name, and steps 6.b, 6.f and 6.h do not treat it. -/
def ByProperty (I : Idl) (T : Tag) (k : String) : Prop :=
  silent T k = false ∧ k ∉ ["class", "style", "autofocus", "value"] ∧ ¬(T.name = "option" ∧ k = "selected") ∧
    hasSetter I T (runName T.ns k) = true

/-- **A boolean name with a value that is no String is applied through the property** (attr.spread.boolean), after every
    application: `Reflects` says what the assignment gives; when the property reflects the content attribute of the
    name as a boolean attribute, the attribute is present exactly if the value is truthy, so `false` removes it and
    `true` adds it, and so do undefined and null, for which the attribute is removed. This holds for
    every name that is applied through its property. -/
theorem spread_boolean (HL : SLaws C) {k : String} {v : V} (hk : ByProperty I T k) (hv : lastOf items k = some v)
    (hf : C.isFn v = false) (hstr : C.string? v = none) :
    (Reach C I T text (propSlots I T (runName T.ns k)) (items :: h) next d →
        Alone I T k (propSlots I T (runName T.ns k)) (items :: h) →
        C.nullish v = false → Reflects C.toACtx I T (runName T.ns k) v d) ∧
      (∀ a, I.kind T.ns T.name (runName T.ns k) = .bool a → akey T k = (false, a) → isDefault T k = false →
        ¬(k = "checked" ∧ T.name = "input") →
        Reach C I T text [.attr (false, a)] (items :: h) next d →
          Alone I T k [.attr (false, a)] (items :: h) → (look d.attrs (false, a)).isSome = C.truthy v) := by
  obtain ⟨hsl, hne, hsel, hset⟩ := hk
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hne
  obtain ⟨n1, n2, n3, n4⟩ := hne
  have hd : k.startsWith "$$" = false := by
    simp only [silent, Bool.or_eq_false_iff] at hsl; exact hsl.1.1.1
  -- the step for a value that is not skipped
  have hact : ∀ {prev : Obj V} {w : V} {d d' : Dom V}, step6 C I T prev k w d = .ok d' → C.isFn w = false →
      C.string? w = none → (d' = d ∧ C.sameValue (prevOf C prev k) w = true) ∨
        (C.nullish w = false ∧ setProp C.toACtx I T (runName T.ns k) w d = .ok d') ∨ C.nullish w = true := by
    intro prev w d d' h1 hf hs
    cases hn : C.nullish w with
    | true => exact .inr (.inr rfl)
    | false =>
      unfold step6 at h1
      rw [hsl, hf] at h1
      simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, n1, n2, n4, false_and, and_false] at h1
      split at h1
      · rename_i hx
        simp only [skips, Bool.and_eq_true] at hx
        exact .inl ⟨(ok_eq h1).symm, hx.1⟩
      · unfold act at h1
        simp only [n3, n4, hsel, hn, hs, hset, Option.isNone_none, and_self, false_and, Bool.false_eq_true, ↓reduceIte,
          ite_self] at h1
        exact .inr (.inl ⟨rfl, h1⟩)
  constructor
  · intro hR ha hn
    refine (current (Q := fun v d => C.isFn v = false → C.string? v = none → C.nullish v = false →
        Reflects C.toACtx I T (runName T.ns k) v d) (P := fun _ => True)
      (fun prev w d d' h1 h2 _ hf hs hn => ?_)
      (fun v d d' hs hq h1 h2 h3 => reflects_local _ v d d' hs (hq h1 h2 h3)) (fun _ _ _ h => h) trivial hd hR ha).1 v
      (reach_last hR hv) hf hstr hn
    rcases hact h1 hf hs with ⟨rfl, he⟩ | ⟨-, h3⟩ | h3
    · have he := HL.same_eq _ _ he
      cases hg : oget prev k with
      | none =>
        have : w = C.undefined := by simpa [prevOf, hg] using he.symm
        rw [this, HL.nullish_undefined] at hn; cases hn
      | some o =>
        have : o = w := by simpa [prevOf, hg] using he
        subst this; exact h2 o hg hf hs hn
    · exact setProp_reflects h3
    · rw [hn] at h3; cases h3
  · intro a hkind hak hdef hchk hR ha
    have hrm : Removable T k := ⟨n3, fun e => n4 e.1, hchk, hdef⟩
    refine (current (Q := fun v d => C.isFn v = false → C.string? v = none →
        (look d.attrs (false, a)).isSome = C.truthy v) (P := fun d => look d.attrs (false, a) = none)
      (fun prev w d d' h1 h2 h3 hf hs => ?_)
      (fun v => attr_local _ (fun o => C.isFn v = false → C.string? v = none → o.isSome = C.truthy v))
      (attr_local _ (· = none))
      rfl hd hR ha).1 v (reach_last hR hv) hf hstr
    have hsame : d' = d → C.sameValue (prevOf C prev k) w = true →
        (look d'.attrs (false, a)).isSome = C.truthy w := by
      rintro rfl he
      have he := HL.same_eq _ _ he
      cases hg : oget prev k with
      | none =>
        have : w = C.undefined := by simpa [prevOf, hg] using he.symm
        rw [h3 hg, this, HL.truthy_nullish _ HL.nullish_undefined]; rfl
      | some o =>
        have : o = w := by simpa [prevOf, hg] using he
        subst this; exact h2 o hg hf hs
    rcases hact h1 hf hs with ⟨h4, he⟩ | ⟨-, h4⟩ | hn
    · exact hsame h4 he
    · have := setProp_reflects h4
      simpa only [Reflects, hkind] using this
    · rcases step6_null HL hrm hn h1 with ⟨h4, h5 | h5⟩ | ⟨h4, -⟩
      · rw [hsl] at h5; cases h5
      · simp only [skips, Bool.and_eq_true] at h5
        exact hsame h4 h5.1
      · rw [hak] at h4
        rw [h4, HL.truthy_nullish _ hn]; rfl

/-- `selected` of an `option` and `autofocus` (attr.spread.boolean, attr.spread.boolean-string; steps 6.h and 6.f): the
    attribute `selected` is present exactly if the last value is truthy or a String, and an `autofocus` with such a
    value sets the property `autofocus` to true. -/
theorem spread_selected (HL : SLaws C) {v : V} (hf : C.isFn v = false) :
    (T.name = "option" → lastOf items "selected" = some v →
      Reach C I T text (kslots I T "selected") (items :: h) next d →
      Alone I T "selected" (kslots I T "selected") (items :: h) →
      (look d.attrs (false, "selected")).isSome = (C.truthy v || (C.string? v).isSome)) ∧
    (T.name ≠ "select" → lastOf items "autofocus" = some v →
      Reach C I T text (kslots I T "autofocus") (items :: h) next d →
      Alone I T "autofocus" (kslots I T "autofocus") (items :: h) →
      (C.truthy v || (C.string? v).isSome) = true → Reflects C.toACtx I T "autofocus" C.true_ d) := by
  constructor
  · intro ht hv hR ha
    have h1 := spread_shows HL hv hR ha
    have hs : silent T "selected" = false := by
      have h1 : ("selected" : String).startsWith "$$" = false := by decide +kernel
      have h2 : Unify.Spread.evKey "selected" = false := by decide +kernel
      have h3 : Unify.Spread.otherOnKey "selected" = false := by decide +kernel
      simp [silent, h1, h2, h3, ht]
    simpa [Shows, hs, hf, ht, on] using h1
  · intro ht hv hR ha hon
    have h1 := spread_shows HL hv hR ha
    have hs : silent T "autofocus" = false := by
      have h1 : ("autofocus" : String).startsWith "$$" = false := by decide +kernel
      have h2 : Unify.Spread.evKey "autofocus" = false := by decide +kernel
      have h3 : Unify.Spread.otherOnKey "autofocus" = false := by decide +kernel
      simp [silent, h1, h2, h3, ht]
    simp only [Shows, hs, hf, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      show ("autofocus" : String) ≠ "class" by decide, show ("autofocus" : String) ≠ "style" by decide] at h1
    exact h1 hon

/-- A boolean attribute name is not silent, not a default, and not `class`, `style` or `value`. -/
theorem boolean_key {k : String} (hb : domName T.ns k ∈ booleanNames) :
    silent T k = false ∧ isDefault T k = false ∧ k ≠ "class" ∧ k ≠ "style" ∧ k ≠ "value" ∧
      k.startsWith "$$" = false := by
  have h0 : ∀ b ∈ booleanNames, ¬ "on".toList <+: b.toList ∧ ¬ "$$".toList <+: b.toList ∧
      (aliases.lookup b).getD b ∉ ["defaultValue", "defaultChecked"] ∧
      b ∉ ["class", "style", "value", "defaultValue", "defaultChecked"] := by decide
  obtain ⟨h1, h2, h3, h4⟩ := h0 _ hb
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h3 h4
  have hlist : (domName T.ns k).toList = if T.ns = .html then k.toList.map Char.toLower else k.toList := by
    unfold domName; split
    · exact lower_list k
    · rfl
  have hrun : runName T.ns k ≠ "defaultValue" ∧ runName T.ns k ≠ "defaultChecked" := by
    unfold runName
    unfold domName at h3 h4
    split
    · rename_i hns; rw [ite_eq_left hns] at h3; exact h3
    · rename_i hns; rw [ite_eq_right hns] at h4; exact h4.2.2.2
  have hne : ∀ n : String, n.toLower = n → domName T.ns k ≠ n → k ≠ n := by
    rintro n hl hd rfl
    apply hd; unfold domName; split
    · exact hl
    · rfl
  have hv : k ≠ "value" := hne _ (by decide +kernel) h4.2.2.1
  have hd : k.startsWith "$$" = false := by
    cases hx : k.startsWith "$$" with
    | false => rfl
    | true =>
      refine absurd ?_ h2
      obtain ⟨t, ht⟩ := starts_iff.mp hx
      rw [hlist, ← ht]
      split
      · exact ⟨t.map Char.toLower, by rw [List.map_append]; rfl⟩
      · exact ⟨t, rfl⟩
  have hev : Unify.Spread.evKey k = false := by
    cases hx : Unify.Spread.evKey k with
    | false => rfl
    | true =>
      refine absurd ?_ h1
      obtain ⟨t, ht⟩ := starts_iff.mp hx
      rw [hlist, ← ht]
      split
      · exact ⟨t.map Char.toLower, by rw [List.map_append]; rfl⟩
      · exact ⟨t, rfl⟩
  refine ⟨?_, by simp [isDefault, hrun], hne _ (by decide +kernel) h4.1, hne _ (by decide +kernel) h4.2.1, hv, hd⟩
  have hoc : Unify.Spread.otherOnKey k = false := by
    cases hx : Unify.Spread.otherOnKey k with
    | false => rfl
    | true =>
      exfalso
      simp only [Unify.Spread.otherOnKey, Bool.and_eq_true] at hx
      have hx := hx.2
      unfold BindEventsExt.Markup.otherCaseOn at hx
      split at hx
      · rename_i a b t ht
        by_cases hns : T.ns = .html
        · apply h1
          rw [hlist, ite_eq_left hns, ht]
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hx
          rcases hx.1 with ⟨rfl | rfl, rfl | rfl⟩ <;> exact ⟨t.map Char.toLower, rfl⟩
        · -- in SVG and MathML the name is one of the boolean names, in lower case
          have hb' : k ∈ booleanNames := by simpa [domName, hns] using hb
          have : ∀ b ∈ booleanNames, BindEventsExt.Markup.otherCaseOn b = false := by decide
          have := this k hb'
          unfold BindEventsExt.Markup.otherCaseOn at this
          rw [ht] at this
          simp only [this] at hx; cases hx
      · cases hx
  simp [silent, hd, hev, hoc, hv, hrun]

/-- **A boolean name with a String value makes the attribute present** (attr.spread.boolean-string), after every
    application, also for the empty String, for every attribute or spread property whose name (in any case, on an
    element in the HTML namespace) is a boolean attribute name, `selected` and `autofocus` included. With
    `source_last` this is also so for the attributes that are no spread attributes, such as `disabled=""`
    (`static_text`). -/
theorem spread_boolean_string (HL : SLaws C) {k s : String} {v : V} (hb : domName T.ns k ∈ booleanNames)
    (hauto : I.kind T.ns T.name "autofocus" = .bool "autofocus") (hv : lastOf items k = some v)
    (hs : C.string? v = some s) (hR : Reach C I T text [.attr (akey T k)] (items :: h) next d)
    (ha : Alone I T k [.attr (akey T k)] (items :: h)) :
    (look d.attrs (akey T k)).isSome = true ∧ akey T k = (false, domName T.ns k) := by
  obtain ⟨hsl, hd, n1, n2, n4, hdd⟩ := boolean_key hb
  have hak : akey T k = (false, domName T.ns k) := by
    have : ∀ b ∈ booleanNames, ¬ "xlink:".toList <+: b.toList := by decide
    have := this _ hb
    unfold akey
    cases hx : (domName T.ns k).startsWith "xlink:" with
    | false => rfl
    | true => exact absurd (starts_iff.mp hx) this
  refine ⟨?_, hak⟩
  refine (current (Q := fun v d => ∀ s, C.string? v = some s → (look d.attrs (akey T k)).isSome = true)
    (P := fun _ => True) (fun prev w d d' h1 h2 _ s hs => ?_)
    (fun v => attr_local _ (fun o => ∀ s, C.string? v = some s → o.isSome = true))
    (fun _ _ _ h => h) trivial hdd hR ha).1 v (reach_last hR hv) s hs
  have hf : C.isFn w = false := by
    cases hx : C.isFn w with
    | false => rfl
    | true => rw [HL.fn_string w hx] at hs; cases hs
  have hn : C.nullish w = false := by
    cases hx : C.nullish w with
    | false => rfl
    | true => rw [HL.string_nullish w hx] at hs; cases hs
  have hon : on C w = true := by simp [on, hs]
  unfold step6 at h1
  rw [hsl, hf] at h1
  simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, n1, n2, n4, false_and, and_false] at h1
  split at h1
  · rename_i hx
    cases ok_eq h1
    simp only [skips, Bool.and_eq_true] at hx
    have he := HL.same_eq _ _ hx.1
    cases hg : oget prev k with
    | none =>
      have : w = C.undefined := by simpa [prevOf, hg] using he.symm
      rw [this, HL.nullish_undefined] at hn; cases hn
    | some o =>
      have : o = w := by simpa [prevOf, hg] using he
      subst this; exact h2 o hg s hs
  · unfold act at h1
    split at h1
    · rename_i hk
      obtain ⟨e, he, h1⟩ := E.bind_ok h1
      cases ok_eq h1
      have h4 := setProp_reflects he
      simp only [Reflects, hauto, HL.truthy_true] at h4
      have : domName T.ns "autofocus" = "autofocus" := by unfold domName; split <;> decide +kernel
      rw [hak, hk, this]; exact h4
    · rw [ite_eq_right (fun e => n4 e.1)] at h1
      split at h1
      · rename_i hk
        cases ok_eq h1
        rw [hk.2, akey_selected]
        split
        · assumption
        · simp
      · simp only [hd, hn, hs, Option.isNone_some, false_and, Bool.false_eq_true, ↓reduceIte] at h1
        obtain ⟨t, -, h1⟩ := E.bind_ok h1
        cases ok_eq h1
        simp [look_put]

/-- An attribute with a text-only value next to a spread attribute is a property of the merged object with that String
    (attr.spread.boolean-string: `disabled=""`), when no later one has its name. -/
theorem static_text (HL : SLaws C) {f : Js → R V (Obj V)} {sc : Scope V} {pre post : List SItem} {k s : String}
    (h : itemsValue C f sc (pre ++ .attr k (.text s) :: post) = .ok items)
    (hp : ∀ r, itemsValue C f sc post = .ok r → ∀ p ∈ r, p.1 ≠ k) :
    ∃ v, lastOf items k = some v ∧ C.string? v = some s := by
  obtain ⟨o, -, -, h1⟩ := source_last h hp
  obtain ⟨w, hw, -, h2⟩ := h1 _ _ rfl
  cases hw
  exact ⟨_, h2 rfl, HL.string_ofString s⟩

/-! ## `class` (attr.class.spread) -/

/-- **A spread `class` is converted with ToClassValue when it is truthy** (attr.class.spread), after every application:
    the class attribute is ToClassAttribute of ToClassValue of the last value (`classOf true`), and absent when that
    is the empty String; a falsy value is not converted with ToClassValue (`classOf false`). -/
theorem spread_class (HL : SLaws C) {v : V} (hv : lastOf items "class" = some v) (hf : C.isFn v = false)
    (hR : Reach C I T text [.attr (false, "class")] (items :: h) next d)
    (ha : Alone I T "class" [.attr (false, "class")] (items :: h)) :
    (C.truthy v = true → ∃ s, C.classOf true v = .ok s ∧ look d.attrs (false, "class") = s) ∧
      (C.truthy v = false → ∃ s, C.classOf false v = .ok s ∧ look d.attrs (false, "class") = s) := by
  have hs : silent T "class" = false := by
    have h1 : ("class" : String).startsWith "$$" = false := by decide +kernel
    have h2 : Unify.Spread.evKey "class" = false := by decide +kernel
    have h3 : Unify.Spread.otherOnKey "class" = false := by decide +kernel
    have h4 : ∀ ns, runName ns "class" ≠ "defaultValue" := by intro ns; cases ns <;> decide +kernel
    simp [silent, h1, h2, h3, h4]
  have hk : kslots I T "class" = [.attr (false, "class")] := by simp [kslots, hs]
  have h1 := spread_shows HL hv (hk ▸ hR) (hk ▸ ha)
  simp only [Shows, hs, hf, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h1
  exact ⟨fun ht => by rwa [ht] at h1, fun ht => by rwa [ht] at h1⟩

/-- `classOf` of the rendering operations of a JavaScript oracle: for an object that is no function, `classOf true` is
    Clsx of the object (sec-toclassvalue), or no class when that is the empty String; for other values both are
    ToString of the value, and no class for undefined, null and the empty String (sec-toclassattribute). -/
theorem class_convert {H : Type} (O : JsOracle V H) (En : Env V H) (v : V) :
    (O.typeOf v = .object → O.isCallable En.heap v = false →
      (ctxOf O En).classOf true v = (runO En (clsx O (host []) 16 v)).map fun s => if s = "" then none else some s) ∧
    (O.typeOf v ≠ .object → (ctxOf O En).classOf true v = (ctxOf O En).classOf false v) := by
  constructor
  · intro h1 h2
    have ho : (JsType.object == JsType.object) = true := rfl
    simp only [ctxOf, runO, h1, host, StateT.run, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get,
      StateT.get, pure, Except.pure, StateT.pure, h2, ho, Bool.not_false, Bool.and_self, ↓reduceIte]
    generalize clsx O _ 16 v En.heap = r
    cases r with
    | error e => rfl
    | ok r => rfl
  · intro h1
    have : (O.typeOf v == .object) = false := by
      cases hx : O.typeOf v <;> first | rfl | exact absurd hx h1
    simp only [ctxOf, this, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-! ## Updates (attr.spread.update) -/

theorem itemsRd_eval (C : SCtx V) (site : Js → Rd V (R V V)) (spreadSite : Js → Rd V (R V (Obj V))) (sc : Scope V)
    (o : SvelteReactivity.Sig → V) : ∀ is : List SItem,
    (itemsRd C site spreadSite is).eval o =
      itemsValue { C with eval := fun _ e => (site e).eval o } (fun e => (spreadSite e).eval o) sc is
  | [] => rfl
  | .attr n v :: is => by
    simp only [itemsRd, Pkg02Markup08.rdBind_eval, valueRd_eval C.toRCtx site sc o v, itemsValue]
    show _ = (attrValue _ sc v >>= _)
    cases attrValue (withEval C.toRCtx fun _ e => (site e).eval o) sc v with
    | error e => rfl
    | ok w =>
      simp only [Pkg02Markup08.rdBind_eval, itemsRd_eval C site spreadSite sc o is]
      show _ = (itemsValue _ _ sc is >>= _)
      cases itemsValue { C with eval := fun _ e => (site e).eval o } (fun e => (spreadSite e).eval o) sc is <;> rfl
  | .spread e :: is => by
    simp only [itemsRd, Pkg02Markup08.rdBind_eval, itemsValue]
    cases (spreadSite e).eval o with
    | error e => rfl
    | ok w =>
      simp only [Pkg02Markup08.rdBind_eval, itemsRd_eval C site spreadSite sc o is]
      show _ = (itemsValue _ _ sc is >>= _)
      cases itemsValue { C with eval := fun _ e => (site e).eval o } (fun e => (spreadSite e).eval o) sc is <;> rfl

/-- **A change of the state recomputes and applies the merged object** (attr.spread.update): let effect `x` be the
    `render` effect of the start tag `is`, and let a flush of a reachable state of the reactivity machine end
    normally, whatever was written before it. Then the items that the last run of `x` evaluated are those of the
    current values of the signals, also the properties of a spread object that is reactive itself. And when each run
    of the effect applies the items it evaluated, with the last run last, the element shows for every name the last
    value in the current state. -/
theorem spread_effect [Inhabited V] [DecidableEq V] (HL : SLaws C) {G : SvelteReactivity.Graph V} (hg : G.Acyclic)
    (hrm : G.Std) (site : Js → Rd V (R V V)) (spreadSite : Js → Rd V (R V (Obj V))) (sc : Scope V) (is : List SItem)
    {st st' : SvelteReactivity.St V} (hr : SvelteReactivity.Reachable G st) (n : Nat)
    (hf : SvelteReactivity.flush G n st = .ok st') {x : Nat} (hx : x < G.nEff)
    (he : G.eff x = (itemsRd C site spreadSite is).toEff) (hs : served st' x = true)
    (hrun : (itemsRd C site spreadSite is).eval (SvelteReactivity.oracle (st'.effDeps x)) = .ok items) :
    itemsValue { C with eval := fun _ e => (site e).eval (SvelteReactivity.trueVal G st'.src) }
        (fun e => (spreadSite e).eval (SvelteReactivity.trueVal G st'.src)) sc is = .ok items ∧
      ∀ k v, lastOf items k = some v → Reach C I T text (kslots I T k) (items :: h) next d →
        Alone I T k (kslots I T k) (items :: h) → Shows C I T k v d := by
  refine ⟨?_, fun k v hv hR ha => spread_shows HL hv hR ha⟩
  rw [← itemsRd_eval, ← effect_output_current hg hrm hr n hf hx he hs]
  exact hrun

end SvelteRender.Pkg02Markup10
