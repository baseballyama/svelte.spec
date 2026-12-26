/-
  Annex D.6 (SvelteRender), work package 02-markup-09: which step of ApplyAttribute an attribute reaches
  (`route`, sec-attribute-runtime-client, sec-applyattribute) and under which name (sec-attribute-value-evaluation):
  attr.runtime.static-name-exact, attr.runtime.case, attr.runtime.alias-case, attr.runtime.event-uppercase,
  attr.runtime.event-not-attribute.
-/
import SvelteRender.Pkg02Markup09Frame

namespace SvelteRender.Pkg02Markup09

open SvelteCore

/-! ## Strings -/

theorem toList_inj {s t : String} (h : s.toList = t.toList) : s = t := by
  have := congrArg String.ofList h; simpa using this

theorem starts_iff {s p : String} : s.startsWith p = true ↔ p.toList <+: s.toList := String.startsWith_string_iff

theorem lower_list (s : String) : s.toLower.toList = s.toList.map Char.toLower := by
  unfold String.toLower; rw [String.toList_map]

theorem char_lower_toNat (c : Char) :
    c.toLower.toNat = if 65 ≤ c.toNat ∧ c.toNat ≤ 90 then c.toNat + 32 else c.toNat := by
  unfold Char.toLower
  split
  · rename_i hx
    have h1 : 65 ≤ c.toNat := UInt32.le_iff_toNat_le.mp hx.1
    have h2 : c.toNat ≤ 90 := UInt32.le_iff_toNat_le.mp hx.2
    rw [ite_eq_left ⟨h1, h2⟩]
    show (c.val + 32).toNat = _
    rw [UInt32.toNat_add]
    show (c.toNat + 32) % 4294967296 = _
    omega
  · rename_i hx
    rw [ite_eq_right (fun h => hx ⟨UInt32.le_iff_toNat_le.mpr h.1, UInt32.le_iff_toNat_le.mpr h.2⟩)]

theorem char_lower_idem (c : Char) : c.toLower.toLower = c.toLower := by
  apply Char.toNat_inj.mp
  rw [char_lower_toNat c.toLower, char_lower_toNat c]
  repeat' split
  all_goals omega

/-- ASCII lowercase is idempotent. -/
theorem lower_idem (s : String) : s.toLower.toLower = s.toLower := by
  apply toList_inj
  rw [lower_list, lower_list, List.map_map]
  exact List.map_congr_left fun c _ => char_lower_idem c

/-- A name that starts with `on` still does so in lower case. -/
theorem lower_on {s : String} (h : s.startsWith "on" = true) : s.toLower.startsWith "on" = true := by
  rw [starts_iff] at h ⊢
  rw [lower_list]
  obtain ⟨t, ht⟩ := h
  exact ⟨t.map Char.toLower, by rw [← ht, List.map_append]; rfl⟩

theorem not_starts {s p : String} (h : s.startsWith p = false) : ¬ p.toList <+: s.toList := by
  intro h'; rw [starts_iff.mpr h'] at h; cases h

/-! ## Names -/

/-- The names of the property attribute names, none of which starts with `on` or `xlink:`. -/
theorem propNames_plain : ∀ p ∈ propNames, p.startsWith "on" = false ∧ p.startsWith "xlink:" = false ∧
    p ≠ "class" ∧ p ≠ "style" := by
  have h : ∀ p ∈ propNames, ¬ "on".toList <+: p.toList ∧ ¬ "xlink:".toList <+: p.toList ∧
      p ≠ "class" ∧ p ≠ "style" := by decide
  intro p hp
  obtain ⟨h1, h2, h3⟩ := h p hp
  refine ⟨?_, ?_, h3⟩
  · cases h : p.startsWith "on" with
    | false => rfl
    | true => exact absurd (starts_iff.mp h) h1
  · cases h : p.startsWith "xlink:" with
    | false => rfl
    | true => exact absurd (starts_iff.mp h) h2

theorem lookup_mem {l : List (String × String)} {a b : String} (h : l.lookup a = some b) : (a, b) ∈ l := by
  induction l with
  | nil => cases h
  | cons p l ih =>
    simp only [List.lookup] at h
    split at h
    · rename_i e; cases h; cases (beq_iff_eq.mp e); exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h)

/-- A runtime name that is not the property of the alias table is the name in the DOM. -/
theorem runName_cases (ns : Ns) (n : String) :
    runName ns n = domName ns n ∨ (ns = .html ∧ (n.toLower, runName ns n) ∈ aliases ∧ runName ns n ∈ propNames) := by
  unfold runName domName
  by_cases h : ns = .html
  · simp only [h, ↓reduceIte]
    cases hl : aliases.lookup n.toLower with
    | none => exact .inl rfl
    | some p =>
      have hm := lookup_mem hl
      refine .inr ⟨trivial, hm, ?_⟩
      unfold propNames
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, hm, rfl⟩))
  · simp [h]

/-- The names that steps 4 to 10 of ApplyAttribute treat are property attribute names. -/
theorem routeOf_other {T : Tag} {p : String} (h : p ∉ propNames) :
    routeOf T p = if p.startsWith "xlink:" then .xlink p else .plain p := by
  have hne : ∀ q ∈ propNames, p ≠ q := fun q hq e => h (e ▸ hq)
  unfold routeOf
  simp only [hne "autofocus" (by decide), hne "muted" (by decide), hne "value" (by decide), hne "checked" (by decide),
    hne "selected" (by decide), hne "defaultValue" (by decide), hne "defaultChecked" (by decide), h, ↓reduceIte]

/-- **The name of an attribute that is set as a content attribute** (attr.runtime.case, steps 11 to 14 of
    ApplyAttribute): if an attribute written `n` is applied under the name `m` with `setAttribute` or
    `setAttributeNS`, then `m` is `n` in ASCII lower case on an element that is neither an SVG nor a MathML
    element, and `n` itself, with its case, on those. (A static attribute has this name by `templateKey`.) -/
theorem route_name {T : Tag} {n m : String} {v : AVal} (h : route T (n, v) = .plain m ∨ route T (n, v) = .xlink m) :
    m = (if T.ns = .html then n.toLower else n) := by
  have key : ∀ p, routeOf T p = .plain m ∨ routeOf T p = .xlink m → m = p ∧ p ∉ propNames := by
    intro p hp
    by_cases hm : p ∈ propNames
    · exfalso
      unfold routeOf at hp
      simp only [hm, ↓reduceIte] at hp
      repeat' split at hp
      all_goals simp at hp
    · rw [routeOf_other hm] at hp
      refine ⟨?_, hm⟩
      split at hp <;> rcases hp with hp | hp <;> cases hp <;> rfl
  unfold route at h
  dsimp only at h
  repeat' split at h
  all_goals try (rcases h with h | h <;> cases h; done)
  obtain ⟨rfl, hm⟩ := key _ h
  rcases runName_cases T.ns n with h' | ⟨-, -, h'⟩
  · exact h'
  · exact absurd h' hm

/-- The route of an attribute whose value is not static: an attribute that is neither an event attribute nor
    `class` or `style`, on an element that is not a custom element (sec-applyattribute steps 1 to 3). -/
theorem route_dyn {T : Tag} {n : String} {v : AVal} (hv : isStatic v = false) (he : isEvent n v = false)
    (hc : T.custom = false) (hn : runName T.ns n ≠ "class" ∧ runName T.ns n ≠ "style") :
    route T (n, v) = routeOf T (runName T.ns n) := by
  unfold route
  simp only [hn.1, hn.2, hv, he, hc, or_self, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- An attribute whose value is not static and whose name is no property attribute name is set as a content
    attribute (or through a property setter, step 13), in the XLink namespace if its name starts with `xlink:`. -/
theorem route_plain {T : Tag} {n : String} {v : AVal} (hv : isStatic v = false) (he : isEvent n v = false)
    (hc : T.custom = false) (hn : runName T.ns n ≠ "class" ∧ runName T.ns n ≠ "style")
    (hp : runName T.ns n ∉ propNames) :
    route T (n, v) = if (domName T.ns n).startsWith "xlink:" then .xlink (domName T.ns n)
      else .plain (domName T.ns n) := by
  have hd : runName T.ns n = domName T.ns n := by
    rcases runName_cases T.ns n with h | ⟨-, -, h⟩
    · exact h
    · exact absurd h hp
  rw [route_dyn hv he hc hn, routeOf_other hp, hd]

/-! ## Static attributes -/

/-- **A static attribute is applied through a special case only when its name is written exactly so**
    (attr.runtime.static-name-exact): on an element that is not a custom element, a static attribute that is
    not `class` or `style` is set as a content attribute unless its name is written exactly `autofocus`,
    `muted`, `defaultValue` or `defaultChecked`, or it is the `value` of a `textarea`, or it is an attribute of
    a `select` whose name is `defaultValue` in any case. -/
theorem static_name_exact {T : Tag} {n : String} {v : AVal} (hv : isStatic v = true) (hc : T.custom = false)
    (hn : runName T.ns n ≠ "class" ∧ runName T.ns n ≠ "style") :
    route T (n, v) = .template ↔ ¬ (n = "autofocus" ∨ n = "muted" ∨ n = "defaultValue" ∨ n = "defaultChecked" ∨
      (T.name = "textarea" ∧ runName T.ns n = "value") ∨
      (T.ns = .html ∧ T.name = "select" ∧ n.toLower = "defaultvalue")) := by
  have h0 : ∀ p, routeOf T p ≠ .template := by
    intro p h; unfold routeOf at h; repeat' split at h
    all_goals cases h
  have h1 : route T (n, v) = .template ↔ asContent T n = true := by
    unfold route
    simp only [hn.1, hn.2, hv, hc, or_self, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro h
      split at h
      · assumption
      · split at h
        · cases h
        · exact absurd h (h0 _)
    · intro h; simp [h]
  rw [h1]
  simp only [asContent, hc, exactNames, Bool.and_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true, List.contains_iff_mem, List.mem_cons,
    List.not_mem_nil]
  grind

/-- A static attribute of a `select` whose name is `defaultValue` in any case is applied as a `defaultValue`
    attribute, which determines the selection (html.select.default-value), and not as a content attribute
    (attr.runtime.static-name-exact). -/
theorem static_select_default {T : Tag} {n : String} {v : AVal} (hc : T.custom = false) (hv : isEvent n v = false)
    (ht : T.ns = .html) (hs : T.name = "select") (hn : n.toLower = "defaultvalue") :
    route T (n, v) = .select := by
  have hr : runName T.ns n = "defaultValue" := by unfold runName; simp only [ht, hn, ↓reduceIte]; decide
  unfold route
  rw [hr]
  have ha : asContent T n = false := by simp [asContent, ht, hs, hn]
  simp only [ha, hv, hc, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  simp [routeOf, hs]

/-- The static attributes that are written exactly so reach the special cases (attr.runtime.static-name-exact). -/
theorem static_exact_route {T : Tag} {n : String} {v : AVal} (hc : T.custom = false) (hv : isStatic v = true)
    (hn : n ∈ exactNames) (hs : runName T.ns n = n) : route T (n, v) = routeOf T n := by
  have hne : n ≠ "class" ∧ n ≠ "style" := by
    have : ∀ n ∈ exactNames, n ≠ "class" ∧ n ≠ "style" := by decide
    exact this n hn
  have he : isEvent n v = false := by cases v <;> simp_all [isStatic, isEvent]
  have ha : asContent T n = false := by
    unfold asContent; simp only [List.contains_iff_mem.mpr hn, Bool.not_true, Bool.and_false, Bool.false_and]
  unfold route
  simp only [hs, hne.1, hne.2, or_self, ha, he, hc, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

/-! ## Boolean and alias names in another case -/

/-- **The case of a name does not matter on an element that is neither an SVG nor a MathML element**
    (attr.runtime.alias-case, attr.runtime.case): two names with the same lowercase, with values that are
    not static, reach the same step, unless one of them starts with `on` and makes an event attribute. -/
theorem case_insensitive {T : Tag} (ht : T.ns = .html) {n m : String} (h : n.toLower = m.toLower) {v : AVal}
    (hv : isStatic v = false) (hn : isEvent n v = false) (hm : isEvent m v = false) :
    route T (n, v) = route T (m, v) := by
  have hr : runName T.ns n = runName T.ns m := by unfold runName; simp [ht, h]
  unfold route
  simp only [hr, hv, hn, hm, Bool.false_and]

/-- A name whose lowercase does not start with `on` is no event attribute (sec-iseventattribute). -/
theorem not_event {n : String} {v : AVal} (h : n.toLower.startsWith "on" = false) : isEvent n v = false := by
  cases h' : n.startsWith "on" with
  | false => simp [isEvent, h']
  | true => rw [lower_on h'] at h; cases h

/-- The lowercased names of the alias table and the boolean attribute names (sec-attribute-value-evaluation). -/
def tableNames : List String := booleanNames ++ aliases.map (·.1)

theorem table_facts : ∀ b ∈ tableNames, ¬ "on".toList <+: b.toList ∧
    (aliases.lookup b).getD b ∈ propNames := by decide

theorem table_event {n : String} {v : AVal} (hb : n.toLower ∈ tableNames) : isEvent n v = false := by
  refine not_event ?_
  cases h : n.toLower.startsWith "on" with
  | false => rfl
  | true => exact absurd (starts_iff.mp h) (table_facts _ hb).1

/-- **A boolean attribute name or a name of the alias table in another case is that attribute**
    (attr.runtime.alias-case): on an element in the HTML namespace, an attribute whose value is an expression
    (or several chunks) and whose lowercased name is in one of the tables is applied exactly as the
    attribute with the lowercased name, and, for names other than `autofocus`, `selected` and the defaults of a
    `select`, through the property that the tables give. -/
theorem alias_case {T : Tag} (ht : T.ns = .html) (hc : T.custom = false) {n : String} {v : AVal}
    (hv : isStatic v = false) (hb : n.toLower ∈ tableNames) :
    route T (n, v) = route T (n.toLower, v) ∧
      route T (n, v) = routeOf T ((aliases.lookup n.toLower).getD n.toLower) := by
  have he : isEvent n v = false := table_event hb
  have he' : isEvent n.toLower v = false := table_event (by rw [lower_idem]; exact hb)
  refine ⟨case_insensitive ht (lower_idem n).symm hv he he', ?_⟩
  have hr : runName T.ns n = (aliases.lookup n.toLower).getD n.toLower := by unfold runName; simp [ht]
  have hp := propNames_plain _ (table_facts _ hb).2
  rw [← hr] at hp ⊢
  exact route_dyn hv he hc hp.2.2

/-- The step for a name of the tables performs the assignment of its property (step 10 of ApplyAttribute, and
    the steps 5 and 7, which assign the property too), except for `autofocus`, `selected`, `defaultValue` and
    `defaultChecked`, which have steps of their own. -/
theorem boolean_apply {V : Type} (C : ACtx V) (I : Idl) {T : Tag} (ht : T.ns = .html) (hc : T.custom = false)
    {n : String} {v : AVal} (hv : isStatic v = false) (hb : n.toLower ∈ booleanNames)
    (hn : n.toLower ≠ "autofocus" ∧ n.toLower ≠ "selected") (w : V) (d : Dom V) :
    apply C I T (route T (n, v)) w d = setProp C I T ((aliases.lookup n.toLower).getD n.toLower) w d ∧
      (route T (n, v)).dynamic = true ∧
      slots I T (route T (n, v)) = propSlots I T ((aliases.lookup n.toLower).getD n.toLower) := by
  rw [(alias_case ht hc hv (List.mem_append_left _ hb)).2]
  have key : ∀ b ∈ booleanNames, b ≠ "autofocus" ∧ b ≠ "selected" →
      (b = "muted" ∨ b = "checked" ∨ ((aliases.lookup b).getD b ∈ propNames ∧
        ∀ q ∈ ["autofocus", "muted", "value", "checked", "selected", "defaultValue", "defaultChecked"],
          (aliases.lookup b).getD b ≠ q)) := by decide
  rcases key _ hb hn with h | h | ⟨h, hq⟩
  · rw [h]; exact ⟨rfl, rfl, rfl⟩
  · rw [h]; exact ⟨rfl, rfl, rfl⟩
  · have : routeOf T ((aliases.lookup n.toLower).getD n.toLower) =
        .prop ((aliases.lookup n.toLower).getD n.toLower) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hq
      obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hq
      simp only [routeOf, a1, a2, a3, a4, a5, a6, a7, h, ↓reduceIte]
    rw [this]; exact ⟨rfl, rfl, rfl⟩

/-! ## Names that start with `on` -/

/-- An attribute whose name as written starts with `on`, the name `on` itself included, and whose value is an
    expression, is an event attribute: it is no attribute of the DOM (attr.runtime.event-not-attribute). -/
theorem event_route {T : Tag} {n : String} {e : Js} (hn : n.startsWith "on" = true) :
    route T (n, .expr e) = .event := by
  have hne : runName T.ns n ≠ "class" ∧ runName T.ns n ≠ "style" := by
    have hd : ∀ p : String, p.startsWith "on" = true → p ≠ "class" ∧ p ≠ "style" := by
      intro p hp
      have hp := starts_iff.mp hp
      constructor <;> rintro rfl <;> exact absurd hp (by decide)
    rcases runName_cases T.ns n with h | ⟨-, -, h⟩
    · rw [h]; unfold domName; split
      · exact hd _ (lower_on hn)
      · exact hd _ hn
    · exact (propNames_plain _ h).2.2
  unfold route
  simp [hne.1, hne.2, isStatic, isEvent, hn]

/-- **A name that starts with `on` in another case is an ordinary attribute** (attr.runtime.event-uppercase): on
    an element in the HTML namespace it is applied with steps 12 to 14 of ApplyAttribute under its lowercased
    name. -/
theorem event_uppercase {T : Tag} (ht : T.ns = .html) (hc : T.custom = false) {n : String} {v : AVal}
    (hv : isStatic v = false) (hn : n.startsWith "on" = false) (hl : n.toLower.startsWith "on" = true) :
    route T (n, v) = .plain n.toLower := by
  have he : isEvent n v = false := by simp [isEvent, hn]
  have hd : domName T.ns n = n.toLower := by simp [domName, ht]
  have hp : runName T.ns n ∉ propNames ∧ runName T.ns n ≠ "class" ∧ runName T.ns n ≠ "style" := by
    have hr : runName T.ns n = n.toLower := by
      rcases runName_cases T.ns n with h | ⟨-, h, h'⟩
      · rw [h, hd]
      · have : ∀ q ∈ aliases, ¬ "on".toList <+: q.1.toList := by decide
        exact absurd (starts_iff.mp hl) (this _ h)
    rw [hr]
    have hl := starts_iff.mp hl
    refine ⟨fun h => ?_, ?_, ?_⟩
    · have := (propNames_plain _ h).1; exact not_starts this hl
    · intro h; rw [h] at hl; exact absurd hl (by decide)
    · intro h; rw [h] at hl; exact absurd hl (by decide)
  rw [route_plain hv he hc hp.2 hp.1, hd]
  split
  · rename_i hx
    obtain ⟨a, ha⟩ := starts_iff.mp hx
    obtain ⟨b, hb⟩ := starts_iff.mp hl
    rw [← ha] at hb; simp at hb
  · rfl

end SvelteRender.Pkg02Markup09
