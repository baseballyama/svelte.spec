/-
  Annex D.12 (SvelteElements), package "19-custom-elements-03": theorems on the props definition,
  the observed attributes, PropNameForAttribute and ConvertHostValue
  (ce.compile.no-inference-unlisted, ce.class.observed-attributes, ce.attr.name-default,
  ce.attr.name-configured, ce.attr.type-*, ce.prop.set-boolean, ce.prop.set-no-conversion).
-/
import SvelteElements.Pkg19CustomElements03

namespace SvelteElements.Pkg19CustomElements03

open SvelteElements SvelteElements.CE SvelteElements.CE.Full SvelteElements.CE.Ext

variable {V : Type}

/-! ## Facts of ECMA-262, as hypotheses -/

/-- What the theorems use of String.prototype.toLowerCase (ECMA-262, Unicode Default Case
    Conversion): on a String of ASCII characters it is the ASCII lowercasing that DOM applies to
    attribute names (`CE.lower`), and its result has no ASCII capital letter. -/
structure LowerLaws (low : String → String) : Prop where
  ascii : ∀ s : String, (∀ c ∈ s.toList, c.toNat < 128) → low s = lower s
  stable : ∀ s, lower (low s) = low s

theorem toLower_toLower (c : Char) : c.toLower.toLower = c.toLower := by
  have out : ∀ c : Char, ¬ (c.val ≥ 'A'.val ∧ c.val ≤ 'Z'.val) → c.toLower = c :=
    fun c h => dite_eq_right h
  by_cases h : c.val ≥ 'A'.val ∧ c.val ≤ 'Z'.val
  · apply out
    have e : c.toLower.val = c.val + ('a'.val - 'A'.val) := by
      unfold Char.toLower; rw [dite_eq_left h]
    rw [e]
    rintro ⟨_, h4⟩
    have h5 : 65 ≤ c.val.toNat := h.1
    have h6 : c.val.toNat ≤ 90 := h.2
    have h7 : (c.val + ('a'.val - 'A'.val)).toNat ≤ 90 := h4
    rw [UInt32.toNat_add] at h7
    have h8 : ('a'.val - 'A'.val).toNat = 32 := rfl
    omega
  · rw [out c h, out c h]

theorem lower_lower (s : String) : lower (lower s) = lower s := by
  simp only [lower, String.toLower]
  rw [← String.toList_inj]
  simp only [String.toList_map, List.map_map]
  apply List.map_congr_left
  intro c _
  exact toLower_toLower c

/-- `LowerLaws` is satisfiable. -/
theorem lowerLaws_lower : LowerLaws lower := ⟨fun _ _ => rfl, lower_lower⟩

/-! ## The props definition -/

/-- The record of a property of the `props` configuration (sec-props-definition step 2). -/
def recordOf (bools : String → Bool) (p : ConfigProp) : PropDef :=
  { name := p.name, attr := p.attr, reflect := p.reflect,
    type := match p.type with
      | some t => some t
      | none => if bools p.name then some .boolean else none }

theorem propsDefinition_eq (config : List ConfigProp) (declared : List String)
    (bools : String → Bool) :
    propsDefinition config declared bools =
      config.map (recordOf bools) ++
        (declared.filter fun n => !(config.any (·.name == n))).map fun n =>
          { name := n, attr := none, reflect := false, type := none } := by
  unfold propsDefinition recordOf
  simp only [List.any_map]
  rfl

/-- ce.compile.no-inference-unlisted: a declared prop that the `props` configuration does not list
    has a record without type, whatever bindings are Boolean literals (`bools`, which holds the
    Boolean fallbacks), and ConvertHostValue gives its attribute values as Strings. -/
theorem unlisted_no_type (config : List ConfigProp) (declared : List String)
    (bools : String → Bool) (n : String) (hn : n ∈ declared) (hc : ∀ p ∈ config, p.name ≠ n) :
    defOf (propsDefinition config declared bools) n =
        some { name := n, attr := none, reflect := false, type := none } ∧
      ∀ (O : Oracle V) (s : String),
        toProp O (defOf (propsDefinition config declared bools) n) (some s) = .ok (O.str s) := by
  have h : defOf (propsDefinition config declared bools) n =
      some { name := n, attr := none, reflect := false, type := none } := by
    rw [propsDefinition_eq]
    unfold defOf
    rw [List.find?_append]
    have h1 : (config.map (recordOf bools)).find? (·.name == n) = none := by
      simp only [List.find?_eq_none, List.mem_map]
      rintro _ ⟨p, hp, rfl⟩
      simpa [recordOf] using hc p hp
    rw [h1]
    simp only [Option.none_or]
    have h2 : n ∈ declared.filter fun n => !(config.any (·.name == n)) := by
      simp only [List.mem_filter, hn, true_and, Bool.not_eq_true', List.any_eq_false]
      intro p hp
      simpa using hc p hp
    generalize declared.filter (fun n => !(config.any (·.name == n))) = l at h2
    induction l with
    | nil => simp at h2
    | cons m l ih =>
      simp only [List.map_cons, List.find?_cons]
      by_cases e : m = n
      · subst e; simp
      · simp only [beq_eq_false_iff_ne.mpr e]
        exact ih (List.mem_of_ne_of_mem (Ne.symm e) h2)
  refine ⟨h, fun O s => ?_⟩
  rw [h]; rfl

/-- ce.compile.boolean-inference, the contrast of `unlisted_no_type`: the same Boolean binding does
    give a type to a prop that the configuration lists without type. -/
theorem listed_inferred (p : ConfigProp) (config : List ConfigProp) (declared : List String)
    (bools : String → Bool) (ht : p.type = none) (hb : bools p.name = true) :
    (defOf (propsDefinition (p :: config) declared bools) p.name).bind (·.type) = some .boolean := by
  rw [propsDefinition_eq]
  simp [defOf, recordOf, ht, hb]

/-- ce.class.observed-attributes: the observed attributes are, in this order, for each property of
    the `props` configuration in source order its configured `attribute` or else its name, and then
    the names of the declared props that the configuration does not list, in declaration order; all
    of them after String.prototype.toLowerCase (`low`, any function). -/
theorem observed_eq (low : String → String) (config : List ConfigProp) (declared : List String)
    (bools : String → Bool) :
    observedL low (propsDefinition config declared bools) =
      (config.map fun p => low (match p.attr with | some a => a | none => p.name)) ++
        (declared.filter fun n => ∀ p ∈ config, p.name ≠ n).map low := by
  rw [propsDefinition_eq]
  unfold observedL
  rw [List.map_append, List.map_map, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro p _
    cases h : p.attr <;> simp [observedName, recordOf, h]
  · have : (declared.filter fun n => !(config.any (·.name == n))) =
        declared.filter fun n => ∀ p ∈ config, p.name ≠ n := by
      apply List.filter_congr
      intro n _
      rw [Bool.eq_iff_iff]
      simp
    rw [this]
    rfl

/-! ## PropNameForAttribute -/

/-- The attribute named `a` (as DOM holds it) is the attribute of the record `d` of the props
    definition `defs` and of no record before it (ce.attr.name-default, ce.attr.name-configured):
    `d` is the record of its name; its configured `attribute` is `a`, or it has none and
    String.prototype.toLowerCase of its name is `a`; and `a` is not the attribute of a record before
    `d`. When several props claim the same attribute, it sets the first of them only
    (sec-propnameforattribute step 1). A configured name must have no letter that `low` changes (with an ASCII
    capital the behavior is implementation-defined, sec-annex-e-custom-elements-list). -/
structure AttrOf (low : String → String) (defs : List PropDef) (a : String) (d : PropDef) : Prop where
  mem : d ∈ defs
  record : defOf defs d.name = some d
  attr : d.attr = some a ∨ (d.attr = none ∧ low d.name = a)
  first : ∀ e ∈ defs.takeWhile (·.name != d.name), ¬ (e.attr = some a ∨ (e.attr = none ∧ low e.name = a))
  lowercase : ∀ b, d.attr = some b → low b = b

theorem matchesL_iff (low : String → String) (d : PropDef) (a : String) :
    matchesL low d a = true ↔ (d.attr = some a ∨ (d.attr = none ∧ low d.name = a)) := by
  unfold matchesL
  cases d.attr <;> simp

/-- PropNameForAttribute gives the name of the record of the prop `n` when that record has the
    attribute and no record before it has (sec-propnameforattribute step 1). -/
theorem propNameL_at (low : String → String) (a n : String) (d : PropDef) :
    ∀ defs : List PropDef, defOf defs n = some d → matchesL low d a = true →
      (∀ e ∈ defs.takeWhile (·.name != n), matchesL low e a = false) → propNameL low defs a = n
  | [], h, _, _ => by simp [defOf] at h
  | e :: es, h, hm, hu => by
    unfold defOf at h
    simp only [List.find?_cons] at h
    unfold propNameL
    by_cases en : e.name = n
    · simp only [en, beq_self_eq_true, Option.some.injEq] at h
      rw [h, hm, ← h]; exact en
    · simp only [beq_eq_false_iff_ne.mpr en] at h
      have hb : (e.name != n) = true := by simpa using en
      simp only [List.takeWhile_cons, hb, ↓reduceIte, List.mem_cons] at hu
      rw [hu e (.inl rfl)]
      exact propNameL_at low a n d es h hm fun e' he' => hu e' (.inr he')

theorem propNameL_none (low : String → String) (a : String) :
    ∀ defs : List PropDef, (∀ e ∈ defs, matchesL low e a = false) → propNameL low defs a = a
  | [], _ => rfl
  | e :: es, h => by
    unfold propNameL
    rw [h e (by simp)]
    exact propNameL_none low a es (fun e' he' => h e' (by simp [he']))

/-- PropNameForAttribute gives the name of a record or the attribute name (sec-propnameforattribute). -/
theorem propNameL_cases (low : String → String) (a : String) :
    ∀ defs : List PropDef, propNameL low defs a = a ∨ ∃ d ∈ defs, d.name = propNameL low defs a
  | [] => .inl rfl
  | e :: es => by
    unfold propNameL
    split
    · exact .inr ⟨e, by simp, rfl⟩
    · rcases propNameL_cases low a es with h | ⟨d, hd, h⟩
      · exact .inl h
      · exact .inr ⟨d, by simp [hd], h⟩

/-- ce.attr.name-default, ce.attr.name-configured: PropNameForAttribute maps the attribute of a prop
    to the name of the prop, and the attribute is in `observedAttributes`. -/
theorem attrOf_spec {low : String → String} {defs : List PropDef} {a : String} {d : PropDef}
    (h : AttrOf low defs a d) :
    propNameL low defs a = d.name ∧ (observedL low defs).contains a = true := by
  refine ⟨propNameL_at low a d.name d defs h.record ((matchesL_iff _ _ _).mpr h.attr)
    (fun e he => Bool.eq_false_iff.mpr fun hm => h.first e he ((matchesL_iff _ _ _).mp hm)), ?_⟩
  rw [List.contains_iff_mem]
  refine List.mem_map.mpr ⟨d, h.mem, ?_⟩
  unfold observedName
  rcases h.attr with ha | ⟨ha, hl⟩
  · rw [ha]; exact h.lowercase a ha
  · rw [ha]; exact hl

/-- `AttrOf` holds for the observed name of every record when prop names are distinct, observed
    attributes are distinct and `low` does not change the configured names. -/
theorem attrOf_of_nodup (low : String → String) (defs : List PropDef)
    (hn : (defs.map PropDef.name).Nodup) (ho : (observedL low defs).Nodup)
    (hl : ∀ d ∈ defs, ∀ b, d.attr = some b → low b = b) (d : PropDef) (hd : d ∈ defs) :
    AttrOf low defs (observedName low d) d := by
  have hobs : ∀ e ∈ defs, ∀ a, (e.attr = some a ∨ (e.attr = none ∧ low e.name = a)) →
      observedName low e = a := by
    intro e he a h
    unfold observedName
    rcases h with h | ⟨h, h'⟩
    · rw [h]; exact hl e he a h
    · rw [h]; exact h'
  refine ⟨hd, ?_, ?_, ?_, hl d hd⟩
  · unfold defOf
    clear ho hl hobs
    induction defs with
    | nil => simp at hd
    | cons e es ih =>
      simp only [List.map_cons, List.nodup_cons] at hn
      rcases List.mem_cons.mp hd with rfl | h'
      · simp
      · have hne : e.name ≠ d.name := fun x => hn.1 (x ▸ List.mem_map_of_mem h')
        simp only [List.find?_cons, beq_eq_false_iff_ne.mpr hne]
        exact ih hn.2 h'
  · unfold observedName
    cases h : d.attr with
    | none => exact .inr ⟨rfl, rfl⟩
    | some b => exact .inl (by simp [hl d hd b h])
  · intro e he' h
    have he : e ∈ defs := (List.takeWhile_sublist _).mem he'
    have hne : e.name ≠ d.name := by
      have := List.all_eq_true.mp List.all_takeWhile e he'
      simpa using this
    refine hne ?_
    have h1 := hobs e he _ h
    clear hobs hl hn he' hne
    induction defs with
    | nil => simp at hd
    | cons c cs ih =>
      simp only [observedL, List.map_cons, List.nodup_cons] at ho
      rcases List.mem_cons.mp hd with rfl | hd' <;> rcases List.mem_cons.mp he with rfl | he'
      · rfl
      · exact absurd (h1 ▸ List.mem_map_of_mem he') ho.1
      · exact absurd (h1 ▸ List.mem_map_of_mem hd') ho.1
      · exact ih ho.2 hd' he'

/-- ce.attr.name-default ("the attribute `camelprop` (and, in an HTML document, `camelProp` written
    in markup)"): the name that DOM gives to an attribute that a program or the parser writes with
    the name of the prop is String.prototype.toLowerCase of that name, for a name of ASCII
    characters; and the lowercased name of any prop is kept by DOM. -/
theorem written_name {low : String → String} (L : LowerLaws low) (n : String) :
    lower (low n) = low n ∧ ((∀ c ∈ n.toList, c.toNat < 128) → lower n = low n) :=
  ⟨L.stable n, fun h => (L.ascii n h).symm⟩

/-- ce.attr.name-configured, second sentence: when a prop has a configured `attribute`, its own
    lowercased name is not in `observedAttributes`, unless it is the attribute of a record (a
    configured name equal to it, or another prop). -/
theorem own_name_not_observed (low : String → String) (defs : List PropDef) (d : PropDef)
    (ho : ∀ e ∈ defs, e.name ≠ d.name → observedName low e ≠ low d.name)
    (hc : ∀ e ∈ defs, e.name = d.name → ∃ a, e.attr = some a ∧ low a ≠ low d.name) :
    (observedL low defs).contains (low d.name) = false := by
  rw [Bool.eq_false_iff]
  intro h
  rw [List.contains_iff_mem] at h
  obtain ⟨e, he, h'⟩ := List.mem_map.mp h
  by_cases hn : e.name = d.name
  · obtain ⟨a, ha, hne⟩ := hc e he hn
    exact hne (by simpa [observedName, ha] using h')
  · exact ho e he hn h'

/-! ## ConvertHostValue -/

/-- ce.attr.type-string: an attribute value of a prop of type `"String"` or without type is the
    prop value, null after a removal. -/
theorem toProp_string (O : Oracle V) (d : PropDef) (ht : d.type = none ∨ d.type = some .string) :
    (∀ s, toProp O (some d) (some s) = .ok (O.str s)) ∧ toProp O (some d) none = .ok O.null := by
  rcases ht with ht | ht <;> simp [toProp, ht] <;> exact ⟨fun _ => rfl, rfl⟩

/-- ce.attr.type-number: ToNumber of the attribute value, null after a removal. -/
theorem toProp_number (O : Oracle V) (d : PropDef) (ht : d.type = some .number) :
    (∀ s, toProp O (some d) (some s) = .ok (O.toNumber s)) ∧ toProp O (some d) none = .ok O.null := by
  simp [toProp, ht]; exact ⟨fun _ => rfl, rfl⟩

/-- ce.attr.type-boolean: true for every attribute value, false after a removal. -/
theorem toProp_boolean (O : Oracle V) (d : PropDef) (ht : d.type = some .boolean) :
    (∀ s, toProp O (some d) (some s) = .ok (O.bool true)) ∧
      toProp O (some d) none = .ok (O.bool false) := by
  simp [toProp, ht]; exact ⟨rfl, rfl⟩

/-- ce.attr.type-json: JSON.parse of the attribute value (with its exceptions), except that the
    empty String is not parsed; null after a removal. -/
theorem toProp_json (O : Oracle V) (d : PropDef) (ht : d.type = some .array ∨ d.type = some .object) :
    (∀ s, s ≠ "" → toProp O (some d) (some s) = O.jsonParse s) ∧
      toProp O (some d) (some "") = .ok (O.str "") ∧ toProp O (some d) none = .ok O.null := by
  rcases ht with ht | ht <;> refine ⟨fun s hs => ?_, ?_, ?_⟩ <;> simp [toProp, ht] <;> try rfl
  all_goals
    split
    · contradiction
    · rename_i h; exact absurd (Option.some.inj h) hs
    · rename_i h; rw [Option.some.inj h]

/-- ce.prop.set-boolean: a value that is not a Boolean, set on a prop of type `"Boolean"`, becomes
    false for undefined and null and true for any other value. -/
theorem coerce_boolean (O : Oracle V) (d : PropDef) (ht : d.type = some .boolean) (v : V)
    (hv : O.asBool v = none) : coerce O (some d) v = O.bool (!O.isNullish v) := by
  simp [coerce, ht, hv]

/-- ce.prop.set-no-conversion: a value set on a prop of another type or without type is kept. -/
theorem coerce_other (O : Oracle V) (d : PropDef) (ht : d.type ≠ some .boolean) (v : V) :
    coerce O (some d) v = v := by
  simp [coerce, ht]

end SvelteElements.Pkg19CustomElements03
