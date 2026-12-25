/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-03": the requirements of
  sec-custom-renderer-nodes, sec-custom-renderer-attributes and sec-custom-renderer-constructs of this
  package, on the functions that the subcommand `elements-pkg-22-custom-renderers-03` runs.

  * the attribute items of an element and its start tag: `attr_value_as_is`, `attr_text`, `attr_concat`,
    `attr_bare`, `attr_spread`, `attr_style_static`, `attr_names`;
  * the attribute calls of a mount or an update: `set_iff`, `nullish_never_set`, `nullish_removed`,
    `changed_set`, `once_per_name`, `set_from_markup`;
  * the creations: `mount_creates`, `update_creates`, `created_markup`, `comments_only_with_option`,
    `text_of_run`;
  * `svelte:element`: `dyn_name`, `changed_is_new`, `old_removed`, `same_is_kept`;
  * whole runs: `run_ref`, `run_shows`, `any_renderer`.
-/
import SvelteElements.Pkg22CustomRenderers03Shows

namespace SvelteElements.Pkg22CustomRenderers03

open SvelteCore SvelteRender SvelteRender.Unify SvelteRender.BindEventsExt
open SvelteRender.Rows (Deep ChildFrag deep_trans)
open SvelteElements (NewKind Prog Store Rec Kind)
open SvelteRender.BindEventsExt.Markup (oget ohas oset merge lastOf otherCaseOn merge_last)

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {V : Type} (cfg : Cfg V)

/-! ## The items of a start tag -/

theorem last_append (k : String) (a b : List (String × V)) :
    lastOf (a ++ b) k = (lastOf b k).or (lastOf a k) := by
  have h : ∀ (b : List (String × V)) (r : Option V),
      b.foldl (fun r p => if p.1 == k then some p.2 else r) r = (lastOf b k).or r := by
    intro b
    induction b with
    | nil => intro r; simp [lastOf]
    | cons p b ih =>
      intro r
      simp only [lastOf, List.foldl_cons]
      rw [ih, ih]
      by_cases e : p.1 = k <;> cases lastOf b k <;> simp [e]
  unfold lastOf
  rw [List.foldl_append]
  exact h b _

theorem last_none {k : String} {b : List (String × V)} (h : k ∉ b.map (·.1)) : lastOf b k = none := by
  induction b with
  | nil => rfl
  | cons p b ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have := last_append k [p] b
    rw [List.singleton_append] at this
    rw [this, ih h.2]
    simp [lastOf, Ne.symm h.1]

theorem last_mem {k : String} {b : List (String × V)} {v : V} (h : lastOf b k = some v) : k ∈ b.map (·.1) := by
  by_cases hm : k ∈ b.map (·.1)
  · exact hm
  · rw [last_none hm] at h; cases h

theorem raw_split {sp : Bool} {sc : EScope V} (it : AttrItem) (l₂ : List AttrItem) :
    ∀ (l₁ : List AttrItem) (raw : List (String × V)), rawVals cfg sp sc (l₁ ++ it :: l₂) = .ok raw →
      ∃ a v b, raw = a ++ (v ++ b) ∧ itemVals cfg sp sc it = .ok v ∧ rawVals cfg sp sc l₂ = .ok b
  | [], raw, h => by
    obtain ⟨v, h1, h⟩ := E.bind_ok h
    obtain ⟨b, h2, h⟩ := E.bind_ok h
    cases E.pure_ok h
    exact ⟨[], v, b, rfl, h1, h2⟩
  | i :: l₁, raw, h => by
    obtain ⟨v, _, h⟩ := E.bind_ok h
    obtain ⟨b, h2, h⟩ := E.bind_ok h
    cases E.pure_ok h
    obtain ⟨a, v', b', rfl, h3, h4⟩ := raw_split it l₂ l₁ b h2
    exact ⟨v ++ a, v', b', by simp, h3, h4⟩

/-- Whether the items are those of an element with a spread, or of `svelte:element`. -/
def spreadMode (dyn : Bool) (its : List AttrItem) : Bool := dyn || its.any isSpread

theorem classItem_key {sp : Bool} {sc : EScope V} {its : List AttrItem} {raw c : List (String × V)}
    (h : classItem cfg sp sc its raw = .ok c) : ∀ p ∈ c, p.1 = "class" := by
  unfold classItem at h
  obtain ⟨d, _, h⟩ := E.bind_ok h
  split at h
  · cases hl : lastOf raw "class" <;> simp only [hl] at h <;> obtain ⟨b, _, h⟩ := E.bind_ok h <;>
      (cases E.pure_ok h; intro p hp; simp at hp; subst hp; rfl)
  · cases E.pure_ok h; simp

theorem styleItem_key {sp : Bool} {sc : EScope V} {its : List AttrItem} {raw c : List (String × V)}
    (h : styleItem cfg sp sc its raw = .ok c) : ∀ p ∈ c, p.1 = "style" := by
  unfold styleItem at h
  obtain ⟨d, _, h⟩ := E.bind_ok h
  split at h
  · split at h
    · obtain ⟨b, _, h⟩ := E.bind_ok h
      cases E.pure_ok h; intro p hp; simp at hp; subst hp; rfl
    · obtain ⟨b, _, h⟩ := E.bind_ok h
      cases E.pure_ok h; intro p hp; simp at hp; subst hp; rfl
  · split at h
    · split at h
      · split at h
        · cases E.pure_ok h; intro p hp; simp at hp; subst hp; rfl
        · obtain ⟨b, _, h⟩ := E.bind_ok h
          cases E.pure_ok h; intro p hp; simp at hp; subst hp; rfl
      · cases E.pure_ok h; simp
    · cases E.pure_ok h; simp

theorem oget_fix (o : List (String × V)) (k : String) :
    oget ((o.filter fun p => keyOK p.1).map (fixAuto cfg)) k =
      if keyOK k then (oget o k).map fun v => (fixAuto cfg (k, v)).2 else none := by
  have h1 : ∀ p : String × V, (fixAuto cfg p).1 = p.1 := by intro p; unfold fixAuto; split <;> rfl
  induction o with
  | nil => simp [oget]
  | cons p o ih =>
    by_cases hp : keyOK p.1 = true
    · rw [List.filter_cons_of_pos (p := fun p : String × V => keyOK p.1) hp, List.map_cons]
      simp only [oget, h1, ih]
      by_cases e : p.1 = k
      · subst e; simp [hp]
      · simp [e]
    · rw [List.filter_cons_of_neg (p := fun p : String × V => keyOK p.1) hp, ih]
      by_cases e : p.1 = k
      · subst e; simp [hp]
      · simp [oget, e]

/-- The parts of a successful `elemItems`. -/
theorem elem_parts {dyn : Bool} {sc : EScope V} {its : List AttrItem} {items : List (String × V)}
    (h : elemItems cfg dyn sc its = .ok items) :
    ∃ raw sp c s, rawVals cfg (spreadMode dyn its) sc its = .ok raw ∧
      rawVals cfg (spreadMode dyn its) sc (its.filter isSpread) = .ok sp ∧
      classItem cfg (spreadMode dyn its) sc its raw = .ok c ∧
      styleItem cfg (sp.any (·.1 == "style")) sc its raw = .ok s ∧
      ∀ k, oget items k = if spreadMode dyn its then
          (if keyOK k then (lastOf (raw ++ (c ++ s)) k).map fun v => (fixAuto cfg (k, v)).2 else none)
        else lastOf (raw ++ (c ++ s)) k := by
  unfold elemItems at h
  obtain ⟨raw, h1, h⟩ := E.bind_ok h
  obtain ⟨sp, h2, h⟩ := E.bind_ok h
  obtain ⟨c, h3, h⟩ := E.bind_ok h
  obtain ⟨s, h4, h⟩ := E.bind_ok h
  have h := E.pure_ok h
  subst h
  refine ⟨raw, sp, c, s, h1, h2, h3, h4, fun k => ?_⟩
  unfold spreadMode
  split
  · rw [oget_fix, merge_last]
  · rw [merge_last]

/-- The items after `it` give no value for the name `k` (attr.spread.merge: the last one wins). -/
def NoLater (dyn : Bool) (sc : EScope V) (its l₂ : List AttrItem) (k : String) : Prop :=
  ∀ b, rawVals cfg (spreadMode dyn its) sc l₂ = .ok b → k ∉ b.map (·.1)

/-- What an item of a start tag gives is the attribute item of its name, unchanged. -/
theorem item_value {dyn : Bool} {sc : EScope V} {its l₁ l₂ : List AttrItem} {it : AttrItem}
    {items : List (String × V)} (h : elemItems cfg dyn sc its = .ok items) (hi : its = l₁ ++ it :: l₂)
    {k : String} (hn : NoLater cfg dyn sc its l₂ k) (hc : k ≠ "class") (hs : k ≠ "style")
    (hk : spreadMode dyn its = true → keyOK k = true ∧ (k = "autofocus" → cfg.autofocusRm = false)) :
    ∃ vs, itemVals cfg (spreadMode dyn its) sc it = .ok vs ∧ ∀ v, lastOf vs k = some v → oget items k = some v := by
  obtain ⟨raw, sp, c, s, h1, _, h3, h4, hg⟩ := elem_parts cfg h
  have h1' := h1
  rw [hi] at h1'
  rw [← hi] at h1'
  obtain ⟨a, vs, b, rfl, h5, h6⟩ : ∃ a v b, raw = a ++ (v ++ b) ∧
      itemVals cfg (spreadMode dyn its) sc it = .ok v ∧ rawVals cfg (spreadMode dyn its) sc l₂ = .ok b := by
    have : ∀ m, rawVals cfg m sc its = .ok raw → ∃ a v b, raw = a ++ (v ++ b) ∧
        itemVals cfg m sc it = .ok v ∧ rawVals cfg m sc l₂ = .ok b := by
      intro m hm; rw [hi] at hm; exact raw_split cfg it l₂ l₁ raw hm
    exact this _ h1
  refine ⟨vs, h5, fun v hv => ?_⟩
  have hl : lastOf (a ++ (vs ++ b) ++ (c ++ s)) k = some v := by
    rw [last_append, last_none, last_append, last_append, last_none (hn b h6), hv]
    · rfl
    · intro hm
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
      rcases List.mem_append.mp hp with hp | hp
      · exact hc (classItem_key cfg h3 p hp)
      · exact hs (styleItem_key cfg h4 p hp)
  rw [hg, hl]
  split
  · rename_i hm
    obtain ⟨h7, h8⟩ := hk hm
    have : (fixAuto cfg (k, v)).2 = v := by
      unfold fixAuto
      by_cases e : k = "autofocus"
      · simp [h8 e]
      · simp [e]
    simp [h7, this]
  · rfl

/-- An attribute that is not an event attribute, `class` or `style`, that no later item of the start tag
    overrides, and whose name is an attribute for an element with a spread. -/
structure PlainAttr (dyn : Bool) (sc : EScope V) (its : List AttrItem) (a : Attribute) : Prop where
  split : ∃ l₁ l₂, its = l₁ ++ .attribute a :: l₂ ∧ NoLater cfg dyn sc its l₂ a.name
  notEvent : (!spreadMode dyn its && isEvent a) = false
  notClass : a.name ≠ "class"
  notStyle : a.name ≠ "style"
  key : spreadMode dyn its = true → keyOK a.name = true ∧ (a.name = "autofocus" → cfg.autofocusRm = false)

theorem plain_value {dyn : Bool} {sc : EScope V} {its : List AttrItem} {a : Attribute}
    {items : List (String × V)} (h : elemItems cfg dyn sc its = .ok items) (hp : PlainAttr cfg dyn sc its a) :
    ∃ v, attrVal cfg (spreadMode dyn its) a.name sc (Lower.avalOf a.value) = .ok v ∧ oget items a.name = some v := by
  obtain ⟨l₁, l₂, hi, hn⟩ := hp.split
  obtain ⟨vs, h1, h2⟩ := item_value cfg h hi hn hp.notClass hp.notStyle hp.key
  simp only [itemVals, hp.notEvent, Bool.false_eq_true, ite_false] at h1
  obtain ⟨v, h3, h1⟩ := E.bind_ok h1
  cases E.pure_ok h1
  exact ⟨v, h3, h2 v (by simp [lastOf])⟩

/-- **The value of a single expression tag is passed as it is** (renderer.attr.value-as-is,
    renderer.attr.text-value, renderer.attr.name-case): when the value of an attribute is one expression
    tag, quoted or not, the item under the name as written is the value of the expression, of any
    type. -/
theorem attr_value_as_is {dyn : Bool} {sc : EScope V} {its : List AttrItem} {a : Attribute}
    {items : List (String × V)} (h : elemItems cfg dyn sc its = .ok items) (hp : PlainAttr cfg dyn sc its a)
    {e : Js} (he : a.value.singleExpression? = some e) :
    ∃ v, cfg.C.eval (vals sc) e = .ok v ∧ oget items a.name = some v := by
  obtain ⟨v, h1, h2⟩ := plain_value cfg h hp
  have : Lower.avalOf a.value = .expr e := by
    cases hv : a.value with
    | boolean => rw [hv] at he; cases he
    | expression e' s sp => rw [hv] at he; cases he; rfl
    | chunks q cs =>
      rw [hv] at he
      match cs, he with
      | [.expression e' s], he => cases he; rfl
  rw [this] at h1
  exact ⟨v, h1, h2⟩

/-- **A text value is that String** (renderer.attr.text-value). -/
theorem attr_text {dyn : Bool} {sc : EScope V} {its : List AttrItem} {a : Attribute}
    {items : List (String × V)} (h : elemItems cfg dyn sc its = .ok items) (hp : PlainAttr cfg dyn sc its a)
    {q : Quote} {raw data : String} {sp : Span} (hv : a.value = .chunks q [.text raw data sp]) :
    oget items a.name = some (cfg.C.ofString data) := by
  obtain ⟨v, h1, h2⟩ := plain_value cfg h hp
  rw [hv] at h1
  cases E.pure_ok h1
  exact h2

/-- The String of a chunk of a mixed value: its text, or the String of the value of its expression. -/
def chunkStr (sc : EScope V) : Chunk → R V String
  | .text _ data _ => pure data
  | .expression e _ => do
    let v ← cfg.C.eval (vals sc) e
    cfg.C.text v

/-- **A mixed value is the concatenation** (renderer.attr.text-value): of the texts and the Strings of
    the values of the expression tags, in order, as one String. -/
theorem attr_concat {dyn : Bool} {sc : EScope V} {its : List AttrItem} {a : Attribute}
    {items : List (String × V)} (h : elemItems cfg dyn sc its = .ok items) (hp : PlainAttr cfg dyn sc its a)
    {q : Quote} {c₁ c₂ : Chunk} {cs : List Chunk} (hv : a.value = .chunks q (c₁ :: c₂ :: cs)) :
    ∃ ss : List String, (c₁ :: c₂ :: cs).map (chunkStr cfg sc) = ss.map .ok ∧
      oget items a.name = some (cfg.C.ofString (ss.foldr (· ++ ·) "")) := by
  obtain ⟨v, h1, h2⟩ := plain_value cfg h hp
  have ht : ∀ (l : List Chunk) (s : String), textRun cfg.C (vals sc) (l.map fun c => match c with
      | .text _ data _ => .text data
      | .expression e _ => .expr e) = .ok s → ∃ ss : List String, l.map (chunkStr cfg sc) = ss.map .ok ∧
        s = ss.foldr (· ++ ·) "" := by
    intro l
    induction l with
    | nil => intro s hs; cases E.pure_ok hs; exact ⟨[], rfl, rfl⟩
    | cons c l ih =>
      intro s hs
      cases c with
      | text r d sp =>
        obtain ⟨r, h3, hs⟩ := E.bind_ok hs
        cases E.pure_ok hs
        obtain ⟨ss, h4, rfl⟩ := ih r h3
        exact ⟨d :: ss, by simp only [List.map_cons, h4]; rfl, rfl⟩
      | expression e sp =>
        obtain ⟨v, h5, hs⟩ := E.bind_ok hs
        obtain ⟨t, h6, hs⟩ := E.bind_ok hs
        obtain ⟨r, h3, hs⟩ := E.bind_ok hs
        cases E.pure_ok hs
        obtain ⟨ss, h4, rfl⟩ := ih r h3
        refine ⟨t :: ss, ?_, rfl⟩
        have : chunkStr cfg sc (.expression e sp) = .ok t := by
          show (cfg.C.eval (vals sc) e >>= cfg.C.text) = _
          rw [h5]; exact h6
        simp only [List.map_cons, h4, this]
  have hav : Lower.avalOf a.value = .concat ((c₁ :: c₂ :: cs).map fun c => match c with
      | .text _ data _ => .text data
      | .expression e _ => .expr e) := by rw [hv]; cases c₁ <;> rfl
  rw [hav] at h1
  obtain ⟨s, h3, h1⟩ := E.bind_ok h1
  cases E.pure_ok h1
  obtain ⟨ss, h4, h5⟩ := ht _ s h3
  exact ⟨ss, h4, by rw [h2, h5]⟩

/-- **An attribute without a value** (renderer.attr.boolean): its item is the empty String or `true`,
    whatever the implementation chooses for the name and the element (Annex E). -/
theorem attr_bare {dyn : Bool} {sc : EScope V} {its : List AttrItem} {a : Attribute}
    {items : List (String × V)} (h : elemItems cfg dyn sc its = .ok items) (hp : PlainAttr cfg dyn sc its a)
    (hv : a.value = .boolean) :
    oget items a.name = some (cfg.C.ofString "") ∨ oget items a.name = some cfg.C.true_ := by
  obtain ⟨v, h1, h2⟩ := plain_value cfg h hp
  rw [hv] at h1
  cases E.pure_ok h1
  rw [h2]
  split
  · exact .inr rfl
  · exact .inl rfl

/-- **A property of a spread object is an attribute under its key, with its value as it is**
    (renderer.attr.name-case, renderer.attr.value-as-is), of any type. -/
theorem attr_spread {dyn : Bool} {sc : EScope V} {its l₁ l₂ : List AttrItem} {e : Js} {sp : Span}
    {items : List (String × V)} (h : elemItems cfg dyn sc its = .ok items) (hi : its = l₁ ++ .spread e sp :: l₂)
    {o : V} {es : List (String × V)} (ho : cfg.C.eval (vals sc) e = .ok o) (hes : cfg.entries o = .ok es)
    {k : String} {v : V} (hkv : lastOf es k = some v) (hn : NoLater cfg dyn sc its l₂ k) (hc : k ≠ "class")
    (hs : k ≠ "style") (hk : keyOK k = true) (ha : k = "autofocus" → cfg.autofocusRm = false) :
    oget items k = some v := by
  obtain ⟨vs, h1, h2⟩ := item_value cfg h hi hn hc hs fun _ => ⟨hk, ha⟩
  have : itemVals cfg (spreadMode dyn its) sc (.spread e sp) = .ok es := by
    show (cfg.C.eval (vals sc) e >>= cfg.entries) = _
    rw [ho]; exact hes
  rw [this] at h1
  cases h1
  exact h2 v hkv

/-- Strings of the implementation are Strings, and are not nullish. -/
structure StrLaw : Prop where
  string : ∀ s, cfg.C.string? (cfg.C.ofString s) = some s
  nullish : ∀ s, cfg.C.nullish (cfg.C.ofString s) = false

/-- **A static style attribute is an ordinary text attribute** (renderer.attr.style-static): without a
    `style:` directive, a `style` attribute that is text (and that no later item overrides) gives the
    item with exactly that text, also when it is empty. -/
theorem attr_style_static (L : StrLaw cfg) {dyn : Bool} {sc : EScope V} {its l₁ l₂ : List AttrItem}
    {a : Attribute} {items : List (String × V)} (h : elemItems cfg dyn sc its = .ok items)
    (hi : its = l₁ ++ .attribute a :: l₂) (hn : NoLater cfg dyn sc its l₂ "style") (hs : a.name = "style")
    {q : Quote} {raw data : String} {sp : Span} (hv : a.value = .chunks q [.text raw data sp])
    (hd : its.any (isDir .style) = false) : oget items "style" = some (cfg.C.ofString data) := by
  obtain ⟨r, spv, c, s, h1, _, h3, h4, hg⟩ := elem_parts cfg h
  obtain ⟨x, vs, b, rfl, h5, h6⟩ : ∃ a' v b, r = a' ++ (v ++ b) ∧
      itemVals cfg (spreadMode dyn its) sc (.attribute a) = .ok v ∧ rawVals cfg (spreadMode dyn its) sc l₂ = .ok b := by
    have : ∀ m, rawVals cfg m sc its = .ok r → ∃ a' v b, r = a' ++ (v ++ b) ∧
        itemVals cfg m sc (.attribute a) = .ok v ∧ rawVals cfg m sc l₂ = .ok b := by
      intro m hm; rw [hi] at hm; exact raw_split cfg _ l₂ l₁ r hm
    exact this _ h1
  have hev : isEvent a = false := by simp [isEvent, hs]
  have hvs : vs = [("style", cfg.C.ofString data)] := by
    simp only [itemVals, hev, Bool.and_false, Bool.false_eq_true, ite_false, hv, hs] at h5
    cases h5; rfl
  subst hvs
  have hl : lastOf (x ++ ([("style", cfg.C.ofString data)] ++ b)) "style" = some (cfg.C.ofString data) := by
    rw [last_append, last_append, last_none (hn b h6)]; simp [lastOf]
  have hall : lastOf (x ++ ([("style", cfg.C.ofString data)] ++ b) ++ (c ++ s)) "style" =
      some (cfg.C.ofString data) := by
    have hc : lastOf c "style" = none := last_none fun hm => by
      obtain ⟨p, hp, he⟩ := List.mem_map.mp hm
      rw [classItem_key cfg h3 p hp] at he; exact absurd he (by decide)
    have hs' : lastOf s "style" = none ∨ lastOf s "style" = some (cfg.C.ofString data) := by
      unfold styleItem at h4
      obtain ⟨d, _, h4⟩ := E.bind_ok h4
      rw [hd] at h4
      simp only [Bool.false_eq_true, ite_false] at h4
      split at h4
      · rw [hl] at h4
        simp only [L.string, Option.isSome_some, ite_true] at h4
        cases E.pure_ok h4; exact .inr (by simp [lastOf])
      · cases E.pure_ok h4; exact .inl rfl
    rw [last_append, last_append, hc, hl]
    rcases hs' with e | e <;> rw [e] <;> rfl
  rw [hg, hall]
  split
  · simp [fixAuto]
    decide +kernel
  · rfl

theorem kind_eq {a b : DirectiveKind} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem dirs_mem {sc : EScope V} : ∀ (its : List AttrItem) (d : List (String × Bool)), classDirs cfg sc its = .ok d →
    d ≠ [] → ∃ dd : Directive, AttrItem.directive dd ∈ its ∧ dd.kind = .class_
  | [], d, h, hd => by cases E.pure_ok h; exact absurd rfl hd
  | it :: its, d, h, hd => by
    cases it with
    | directive dd =>
      obtain ⟨r, h1, h⟩ := E.bind_ok h
      split at h
      · rename_i hk; exact ⟨dd, List.mem_cons_self, kind_eq hk⟩
      · cases E.pure_ok h
        obtain ⟨x, h2, h3⟩ := dirs_mem its _ h1 hd
        exact ⟨x, List.mem_cons_of_mem _ h2, h3⟩
    | _ => obtain ⟨x, h2, h3⟩ := dirs_mem its d h hd; exact ⟨x, List.mem_cons_of_mem _ h2, h3⟩

theorem raw_names {sp : Bool} {sc : EScope V} {k : String} : ∀ (its : List AttrItem) (raw : List (String × V)),
    rawVals cfg sp sc its = .ok raw → k ∈ raw.map (·.1) →
      (∃ a, AttrItem.attribute a ∈ its ∧ a.name = k) ∨ ∃ e s o es, AttrItem.spread e s ∈ its ∧
        cfg.C.eval (vals sc) e = .ok o ∧ cfg.entries o = .ok es ∧ k ∈ es.map (·.1)
  | [], raw, h, hk => by cases E.pure_ok h; simp at hk
  | it :: its, raw, h, hk => by
    obtain ⟨v, h1, h⟩ := E.bind_ok h
    obtain ⟨b, h2, h⟩ := E.bind_ok h
    cases E.pure_ok h
    rw [List.map_append] at hk
    rcases List.mem_append.mp hk with hk | hk
    · cases it with
      | «attribute» a =>
        simp only [itemVals] at h1
        split at h1
        · cases E.pure_ok h1; simp at hk
        · obtain ⟨w, _, h1⟩ := E.bind_ok h1
          cases E.pure_ok h1
          simp at hk
          exact .inl ⟨a, List.mem_cons_self, hk.symm⟩
      | spread e s =>
        obtain ⟨o, h3, h4⟩ := E.bind_ok h1
        exact .inr ⟨e, s, o, v, List.mem_cons_self, h3, h4, hk⟩
      | directive d => cases E.pure_ok h1; simp at hk
      | attach e s => cases E.pure_ok h1; simp at hk
    · rcases raw_names its b h2 hk with ⟨a, h, e⟩ | ⟨e, s, o, es, h, h'⟩
      · exact .inl ⟨a, List.mem_cons_of_mem _ h, e⟩
      · exact .inr ⟨e, s, o, es, List.mem_cons_of_mem _ h, h'⟩

/-- **Where the names come from** (renderer.attr.name-case): the name of every item is the name of an
    attribute of the start tag as written, a key of a spread object, or `class` or `style` when the
    element has such a directive. No name is changed. -/
theorem attr_names {dyn : Bool} {sc : EScope V} {its : List AttrItem} {items : List (String × V)}
    (h : elemItems cfg dyn sc its = .ok items) {k : String} {v : V} (hm : (k, v) ∈ items) :
    (∃ a, AttrItem.attribute a ∈ its ∧ a.name = k) ∨
      (∃ e s o es, AttrItem.spread e s ∈ its ∧ cfg.C.eval (vals sc) e = .ok o ∧ cfg.entries o = .ok es ∧
        k ∈ es.map (·.1)) ∨
      ∃ d, AttrItem.directive d ∈ its ∧ ((k = "class" ∧ d.kind = .class_) ∨ (k = "style" ∧ d.kind = .style)) := by
  have hko := oget_of_mem (elemItems_keyed cfg h) hm
  obtain ⟨raw, sp, c, s, h1, _, h3, h4, hg⟩ := elem_parts cfg h
  have hl : ∃ w, lastOf (raw ++ (c ++ s)) k = some w := by
    rw [hg] at hko
    split at hko
    · split at hko
      · cases hh : lastOf (raw ++ (c ++ s)) k with
        | none => rw [hh] at hko; cases hko
        | some w => exact ⟨w, rfl⟩
      · cases hko
    · exact ⟨v, hko⟩
  obtain ⟨w, hl⟩ := hl
  have hraw : k ∈ raw.map (·.1) → _ := fun hk => raw_names cfg its raw h1 hk
  have hmem := last_mem hl
  simp only [List.map_append, List.mem_append] at hmem
  rcases hmem with hk | hk | hk
  · exact (hraw hk).imp_right .inl
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hk
    have hpc := classItem_key cfg h3 p hp
    unfold classItem at h3
    obtain ⟨d, h5, h3⟩ := E.bind_ok h3
    split at h3
    · rename_i hor
      rw [Bool.or_eq_true] at hor
      rcases hor with hor | hor
      · refine (hraw ?_).imp_right .inl
        obtain ⟨q, hq, hqk⟩ := List.any_eq_true.mp hor
        exact List.mem_map.mpr ⟨q, hq, by rw [hpc]; exact eq_of_beq hqk⟩
      · obtain ⟨dd, h6, h7⟩ := dirs_mem cfg its d h5 (by intro e; simp [e] at hor)
        exact .inr (.inr ⟨dd, h6, .inl ⟨hpc, h7⟩⟩)
    · cases E.pure_ok h3; simp at hp
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hk
    have hpc := styleItem_key cfg h4 p hp
    unfold styleItem at h4
    obtain ⟨d, _, h4⟩ := E.bind_ok h4
    split at h4
    · rename_i hany
      obtain ⟨it, hit, hk'⟩ := List.any_eq_true.mp hany
      cases it with
      | directive dd => exact .inr (.inr ⟨dd, hit, .inr ⟨hpc, kind_eq hk'⟩⟩)
      | _ => simp [isDir] at hk'
    · split at h4
      · split at h4
        · rename_i hh
          refine (hraw ?_).imp_right .inl
          rw [hpc]; exact last_mem hh
        · cases E.pure_ok h4; simp at hp
      · cases E.pure_ok h4; simp at hp

/-! ## Mounted states -/

/-- **The state between two updates** (sec-renderer-objects): the parent `p` has the children `pre` that
    are not of the component, then the nodes of the mounted trees, which the store shows; they are
    distinct and were created before; nothing exists from `len` on. With `lay = []` it is the state
    before the mount. -/
structure Mounted (st : Store Nat V) (p : Nat) (r : Rec Nat V) (pre : List Nat) (lay : List (T V Nat)) (len : Nat) :
    Prop where
  parent : st p = some { r with children := pre ++ lay.map T.at }
  kind : r.kind.type = .element ∨ r.kind.type = .fragment
  lt : p < len
  lays : LaysL cfg st p lay
  nodup : (posL lay).Nodup
  below : ∀ y ∈ posL lay, y < len
  notIn : p ∉ posL lay
  pre : ∀ y ∈ pre, y < len ∧ y ∉ posL lay
  free : Free st len

/-- A target without content of the component. -/
theorem mounted_target {st : Store Nat V} {p len : Nat} {r : Rec Nat V} (h : st p = some r)
    (hk : r.kind.type = .element ∨ r.kind.type = .fragment) (hl : p < len) (hc : ∀ y ∈ r.children, y < len)
    (hf : Free st len) : Mounted cfg st p r r.children [] len :=
  ⟨by rw [h]; cases r; simp, hk, hl, trivial, by simp [posL], by simp [posL], by simp [posL],
    fun y hy => ⟨hc y hy, by simp [posL]⟩, hf⟩

/-- **One update keeps the state** and shows the new trees; the nodes that are not of the component and
    not the parent are unchanged. -/
theorem step_ref (hs : SameOK cfg) {st : Store Nat V} {p len : Nat} {r : Rec Nat V} {pre : List Nat}
    {lay : List (T V Nat)} (h : Mounted cfg st p r pre lay len) (ts : List (T V Unit)) (hw : WfL ts) :
    ∃ st', run (updL cfg p lay ts len).calls st len = some (st', (updL cfg p lay ts len).len) ∧
      Mounted cfg st' p r pre (updL cfg p lay ts len).lay (updL cfg p lay ts len).len := by
  obtain ⟨st', h1, h2, h3, _, h5⟩ := updL_ref cfg hs ts p lay pre [] len st _ hw h.parent h.kind h.lt
    (by simp) h.lays h.nodup h.below h.notIn (fun y hy => (h.pre y hy).2) h.free
  obtain ⟨a1, a2, a3⟩ := updL_pos cfg ts p lay len h.nodup h.below
  have hlt := h.lt
  refine ⟨st', h1, by simpa using h2, h.kind, by omega, h3, a2, fun y hy => ?_, fun hp => ?_, fun y hy => ⟨?_, fun hp => ?_⟩, h5⟩
  · rcases a3 y hy with h' | h'
    · have := h.below y h'; omega
    · exact h'.2
  · rcases a3 p hp with h' | h'
    · exact h.notIn h'
    · omega
  · have := (h.pre y hy).1; omega
  · rcases a3 y hp with h' | h'
    · exact (h.pre y hy).2 h'
    · have := (h.pre y hy).1; omega

/-- **A whole run on the store** (sec-custom-renderer-rendering): the calls of a mount and any updates are
    valid, and leave the parent with the trees of the last step after the children it had. -/
theorem run_ref (hs : SameOK cfg) {p : Nat} {r : Rec Nat V} {pre : List Nat} :
    ∀ (steps : List (List (T V Unit))) (st : Store Nat V) (lay : List (T V Nat)) (len : Nat),
      Mounted cfg st p r pre lay len → (∀ t ∈ steps, WfL t) →
      ∃ st', run (runUI cfg p lay steps len).calls st len = some (st', (runUI cfg p lay steps len).len) ∧
        Mounted cfg st' p r pre (runUI cfg p lay steps len).lay (runUI cfg p lay steps len).len ∧
        eraseL (runUI cfg p lay steps len).lay = (steps.getLast?).getD (eraseL lay)
  | [], st, lay, len, h, _ => ⟨st, rfl, h, rfl⟩
  | t :: ts, st, lay, len, h, hw => by
    obtain ⟨st1, h1, h2⟩ := step_ref cfg hs h t (hw t List.mem_cons_self)
    obtain ⟨st2, h3, h4, h5⟩ := run_ref hs ts st1 _ _ h2 fun t ht => hw t (List.mem_cons_of_mem _ ht)
    refine ⟨st2, ?_, h4, ?_⟩
    · simp only [runUI]; rw [run_append, h1]; exact h3
    · simp only [runUI]; rw [h5, erase_updL, List.getLast?_cons]; cases ts.getLast? <;> rfl

theorem entL_erase : ∀ (ts : List (T V Nat)), entL (eraseL ts) = entL ts := by
  intro ts
  exact (entAux ts)
where
  entTx : ∀ (t : T V Nat), entT (erase t) = entT t
    | .text _ _ _ => rfl
    | .comment _ _ _ _ => rfl
    | .elem _ _ n as cs => by simp [erase, entT, entAux cs]
  entAux : ∀ (ts : List (T V Nat)), entL (eraseL ts) = entL ts
    | [] => rfl
    | t :: ts => by simp [eraseL, entL, entTx t, entAux ts]

/-! ## Views -/

mutual
/-- A tree that a renderer holds is the tree of the template: the same texts, comments, element names and
    nesting, and for each attribute name the value of the item that is not nullish. -/
def Same {P : Type} : ATree V → T V P → Prop
  | .text s, .text _ _ s' => s = s'
  | .comment d, .comment _ _ _ d' => d = d'
  | .elem n as cs, .elem _ _ n' its ks => n = n' ∧ (∀ j, getAttr j as = want cfg its j) ∧ SameL cs ks
  | _, _ => False
/-- `Same` for lists. -/
def SameL {P : Type} : List (ATree V) → List (T V P) → Prop
  | [], [] => True
  | a :: as, t :: ts => Same a t ∧ SameL as ts
  | _, _ => False
end

mutual
theorem lays_view (st : Store Nat V) : ∀ (t : T V Nat) (par : Nat), Lays cfg st par t →
    ∃ d, ∀ f, d ≤ f → ∃ a, st.view f t.at = some a ∧ Same cfg a t
  | .text _ x s, par, h => by
    refine ⟨1, fun f hf => ⟨.text s, ?_, by simp [Same]⟩⟩
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    simp only [Lays] at h; simp [T.at, Store.view, h]
  | .comment _ x m s, par, h => by
    refine ⟨1, fun f hf => ⟨.comment s, ?_, by simp [Same]⟩⟩
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    simp only [Lays] at h; simp [T.at, Store.view, h]
  | .elem _ x n its cs, par, h => by
    simp only [Lays] at h
    obtain ⟨⟨as0, h1, h2⟩, h3⟩ := h
    obtain ⟨d, hd⟩ := laysL_view st cs x h3
    refine ⟨d + 1, fun f hf => ?_⟩
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    obtain ⟨as, h4, h5⟩ := hd f (by omega)
    exact ⟨.elem n as0 as, by simp [T.at, Store.view, h1, h4], by simp only [Same]; exact ⟨trivial, h2, h5⟩⟩
theorem laysL_view (st : Store Nat V) : ∀ (ts : List (T V Nat)) (par : Nat), LaysL cfg st par ts →
    ∃ d, ∀ f, d ≤ f → ∃ as, (ts.map T.at).mapM (st.view f) = some as ∧ SameL cfg as ts
  | [], par, _ => ⟨0, fun f _ => ⟨[], by simp, by simp [SameL]⟩⟩
  | t :: ts, par, h => by
    simp only [LaysL] at h
    obtain ⟨d1, h1⟩ := lays_view st t par h.1
    obtain ⟨d2, h2⟩ := laysL_view st ts par h.2
    refine ⟨max d1 d2, fun f hf => ?_⟩
    obtain ⟨a, ha1, ha2⟩ := h1 f (by omega)
    obtain ⟨as, hb1, hb2⟩ := h2 f (by omega)
    exact ⟨a :: as, by simp [List.mapM_cons, ha1, hb1], by simp only [SameL]; exact ⟨ha2, hb2⟩⟩
end

/-! ## Runs of a component -/

/-- The steps of a run: the tree of the component in each of the scopes. -/
def Steps (n : Nat) (root : List Node) (scs : List (EScope V)) (steps : List (List (T V Unit))) : Prop :=
  scs.map (evRoot cfg n root) = steps.map .ok ∧ ∀ sc ∈ scs, ∀ p ∈ sc, ∃ v, p.2 = EBind.val v

theorem steps_mem {n : Nat} {root : List Node} {scs : List (EScope V)} {steps : List (List (T V Unit))}
    (h : Steps cfg n root scs steps) {t : List (T V Unit)} (ht : t ∈ steps) :
    ∃ sc, (∀ p ∈ sc, ∃ v, p.2 = EBind.val v) ∧ evRoot cfg n root sc = .ok t := by
  have : (.ok t : R V _) ∈ scs.map (evRoot cfg n root) := by rw [h.1]; exact List.mem_map_of_mem ht
  obtain ⟨sc, hsc, he⟩ := List.mem_map.mp this
  exact ⟨sc, h.2 sc hsc, he⟩

/-- **A run of a component shows its markup** (renderer.tree.elements, renderer.tree.comments,
    renderer.attr.value-as-is, renderer.attr.update, renderer.construct.svelte-element): for every
    component, a mount and any number of updates, in the scopes `scs`: the calls are valid; after them
    the parent has, after the children it had, the nodes of a tree that shows the markup in the last
    scope; and what the renderer holds at these nodes is that tree. -/
theorem run_shows (hs : SameOK cfg) {n : Nat} {root : List Node} {scs : List (EScope V)}
    {steps : List (List (T V Unit))} (hst : Steps cfg n root scs steps) (hne : steps ≠ [])
    {st : Store Nat V} {p len : Nat} {r : Rec Nat V} (h0 : st p = some r)
    (hk : r.kind.type = .element ∨ r.kind.type = .fragment) (hl : p < len) (hc : ∀ y ∈ r.children, y < len)
    (hf : Free st len) :
    ∃ st' lay, run (runUI cfg p [] steps len).calls st len = some (st', (runUI cfg p [] steps len).len) ∧
      lay = (runUI cfg p [] steps len).lay ∧ some (eraseL lay) = steps.getLast? ∧
      st' p = some { r with children := r.children ++ lay.map T.at } ∧
      Shows cfg (sources cfg root) root (entL lay) ∧
      ∃ d, ∀ f, d ≤ f → ∃ as, (lay.map T.at).mapM (st'.view f) = some as ∧ SameL cfg as lay := by
  have hw : ∀ t ∈ steps, WfL t := fun t ht => by
    obtain ⟨sc, h1, h2⟩ := steps_mem cfg hst ht; exact ev_keyed cfg n root sc t h1 h2
  obtain ⟨st', h1, h2, h3⟩ := run_ref cfg hs steps st [] len (mounted_target cfg h0 hk hl hc hf) hw
  obtain ⟨t, ht⟩ : ∃ t, steps.getLast? = some t := by
    cases h : steps.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp h) hne
    | some t => exact ⟨t, rfl⟩
  rw [ht] at h3
  obtain ⟨sc, h4, h5⟩ := steps_mem cfg hst (List.mem_of_getLast? ht)
  refine ⟨st', _, h1, rfl, by rw [ht]; exact congrArg some h3, h2.parent, ?_, laysL_view cfg st' _ p h2.lays⟩
  rw [← entL_erase, h3]
  exact ev_shows cfg n root sc t h4 h5

/-- **The same holds for every renderer** that satisfies the contract of sec-renderer-objects: the
    program that creates a fragment and renders the component in it runs with the renderer, and the
    renderer holds at the nodes of the last tree what `run_shows` says. -/
theorem any_renderer (hs : SameOK cfg) {n : Nat} {root : List Node} {scs : List (EScope V)}
    {steps : List (List (T V Unit))} (hst : Steps cfg n root scs steps) (hne : steps ≠ [])
    {S N : Type} [DecidableEq N] (R : Renderer V S N) (L : Lawful R) (s : S) (hi : L.inv s) :
    ∃ s' env lay, exec R (.create .fragment (toProg (runUI cfg 0 [] steps 1).calls .done)) s [] = some (s', env) ∧
      lay = (runUI cfg 0 [] steps 1).lay ∧ some (eraseL lay) = steps.getLast? ∧
      Shows cfg (sources cfg root) root (entL lay) ∧
      ∃ d, ∀ f, d ≤ f → ∃ as, SameL cfg as lay ∧
        ∀ nodes : List N, (lay.map T.at).map (env[·]?) = nodes.map some →
          nodes.mapM ((L.abs s').view f) = some as := by
  have hB : (Store.empty.alloc 0 .fragment : Store Nat V) 0 = some ⟨.fragment, [], none⟩ := by simp [Store.alloc]
  obtain ⟨st', lay, h1, h2, h3, h4, h5, d, h6⟩ := run_shows cfg hs hst hne hB (.inr rfl) (Nat.lt_succ_self 0)
    (by simp) (fun y hy => by simp [Store.alloc, Store.empty, show y ≠ 0 by omega])
  have hp : execRef (.create .fragment (toProg (runUI cfg 0 [] steps 1).calls .done)) Store.empty 0 =
      some (st', (runUI cfg 0 [] steps 1).len) := by
    simp only [execRef, NewKind.kind, Nat.zero_add]
    rw [execRef_toProg]
    rw [h1]; rfl
  obtain ⟨s', env, he, _, _, hv⟩ := renderer_independence R L _ s hi st' _ hp
  refine ⟨s', env, lay, he, h2, h3, h5, d, fun f hf => ?_⟩
  obtain ⟨as, h7, h8⟩ := h6 f hf
  refine ⟨as, h8, fun nodes hn => ?_⟩
  rw [← h7]
  have : ∀ (xs : List Nat) (nodes : List N), xs.map (env[·]?) = nodes.map some →
      nodes.mapM ((L.abs s').view f) = xs.mapM (st'.view f) := by
    intro xs
    induction xs with
    | nil => intro nodes h; cases nodes with | nil => rfl | cons _ _ => simp at h
    | cons x xs ih =>
      intro nodes h
      cases nodes with
      | nil => simp at h
      | cons m nodes =>
        simp only [List.map_cons, List.cons.injEq] at h
        rw [List.mapM_cons, List.mapM_cons, hv x m h.1 f, ih nodes h.2]
  exact this _ nodes hn

/-! ## What is created -/

/-- The creation of an element or a comment. -/
def Entry.kind : Entry V → NewKind
  | .elem n _ => .element n
  | .comment d => .comment d

/-- Whether a creation is not a text. -/
def notText : NewKind → Bool
  | .text _ => false
  | _ => true

mutual
theorem kindsT_ent {P : Type} : ∀ (t : T V P), (kindsT t).filter notText = (entT t).map Entry.kind
  | .text _ _ _ => rfl
  | .comment _ _ m _ => by cases m <;> rfl
  | .elem _ _ n as cs => by simp [kindsT, entT, notText, Entry.kind, List.filter_cons, kindsL_ent cs]
theorem kindsL_ent {P : Type} : ∀ (ts : List (T V P)), (kindsL ts).filter notText = (entL ts).map Entry.kind
  | [] => rfl
  | t :: ts => by simp [kindsL, entL, kindsT_ent t, kindsL_ent ts]
end

/-- **The creations of a mount** (renderer.tree.elements, renderer.tree.comments, renderer.tree.markers):
    apart from texts and markers, the mount creates exactly the elements and comments that the markup
    shows, once each and in document order, each element with its name as written (or the value of
    `this`) and each comment with its data; the markers are comments. -/
theorem mount_creates {n : Nat} {root : List Node} {sc : EScope V} {ts : List (T V Unit)}
    (hsc : ∀ q ∈ sc, ∃ v, q.2 = EBind.val v) (he : evRoot cfg n root sc = .ok ts) (p len : Nat) :
    (∃ es, Shows cfg (sources cfg root) root es ∧
      (made (updL cfg p [] ts len).calls).filter notText = es.map Entry.kind) ∧
      ∀ k ∈ marked (updL cfg p [] ts len).calls, ∃ d, k = .comment d :=
  ⟨⟨entL ts, ev_shows cfg n root sc ts hsc he, by rw [made_mount, kindsL_ent]⟩, marks_updL cfg ts p [] len⟩

mutual
theorem newT_sub (b : Nat) : ∀ (t : T V Nat), (newT b t).Sublist (kindsT t)
  | .text _ x s => by simp only [newT, kindsT]; split <;> simp
  | .comment _ x m d => by
    simp only [newT, kindsT]; cases m
    · by_cases h : b ≤ x <;> simp [h]
    · simp
  | .elem _ x n as cs => by
    simp only [newT, kindsT]; split
    · exact (newL_sub b cs).cons_cons _
    · exact (newL_sub b cs).cons _
theorem newL_sub (b : Nat) : ∀ (ts : List (T V Nat)), (newL b ts).Sublist (kindsL ts)
  | [] => List.Sublist.refl _
  | t :: ts => (newT_sub b t).append (newL_sub b ts)
end

/-- **The creations of an update**: from a mounted state, an update to the tree of the component in a scope
    creates, apart from texts and markers, a part of the elements and comments that the markup shows,
    in document order: those that did not exist (`made_updL`). -/
theorem update_creates {n : Nat} {root : List Node} {sc : EScope V} {ts : List (T V Unit)}
    (hsc : ∀ q ∈ sc, ∃ v, q.2 = EBind.val v) (he : evRoot cfg n root sc = .ok ts)
    {st : Store Nat V} {p len : Nat} {r : Rec Nat V} {pre : List Nat} {lay : List (T V Nat)}
    (h : Mounted cfg st p r pre lay len) :
    (∃ es, Shows cfg (sources cfg root) root es ∧
      made (updL cfg p lay ts len).calls = newL len (updL cfg p lay ts len).lay ∧
      ((made (updL cfg p lay ts len).calls).filter notText).Sublist (es.map Entry.kind)) ∧
      ∀ k ∈ marked (updL cfg p lay ts len).calls, ∃ d, k = .comment d := by
  refine ⟨⟨entL (updL cfg p lay ts len).lay, ?_, made_updL cfg ts p lay len h.nodup h.below, ?_⟩, marks_updL cfg ts p lay len⟩
  · rw [← entL_erase, erase_updL]; exact ev_shows cfg n root sc ts hsc he
  · rw [made_updL cfg ts p lay len h.nodup h.below, ← kindsL_ent]
    exact (newL_sub len _).filter _

/-! ## The markup of an element and of a comment -/

/-- An element of a tree and the markup: `e` is a regular element with that name, or a `svelte:element`
    whose `this` expression has that String as its value; the items are those of its start tag in a scope of
    the template. -/
def FromMarkup (S : List (List Node)) (name : String) (items : List (String × V)) (e : Element) : Prop :=
  InSrc S (.element e) ∧
    ((e.form = .regular ∧ name = e.name ∧ ∃ sc, elemItems cfg false sc e.attributes = .ok items) ∨
      (e.form = .special .element ∧ ∃ sc v, dynTag cfg sc e.attributes = .ok v ∧ cfg.C.truthy v = true ∧ cfg.C.string? v = some name ∧
        elemItems cfg true sc (e.attributes.filter notThis) = .ok items))

theorem fragOK_tail {S : List (List Node)} {n : Node} {ns : List Node} (h : FragOK S (n :: ns)) : FragOK S ns :=
  fun m hm ht => h m (List.mem_cons_of_mem _ hm) ht

mutual
/-- **Every element comes from the markup** (renderer.tree.elements, renderer.construct.svelte-element,
    renderer.attr.name-case), with its name and the items of its start tag. -/
theorem shows_elem {root : List Node} : ∀ {ns : List Node} {es : List (Entry V)},
    Shows cfg (sources cfg root) ns es → FragOK (sources cfg root) ns → ∀ name items, Entry.elem name items ∈ es →
      ∃ e, FromMarkup cfg (sources cfg root) name items e
  | _, _, .nil, _, name, items, h => by simp at h
  | _, _, .skip _ _ _ _ h1, hf, name, items, h => shows_elem h1 (fragOK_tail hf) name items h
  | _, _, .comment _ _ _ _ h1, hf, name, items, h => by simp at h; exact shows_elem h1 (fragOK_tail hf) name items h
  | _, _, .elem e _ sc its a b hr hi h1 h2, hf, name, items, h => by
    have hin := hf _ List.mem_cons_self rfl
    simp only [List.mem_cons, Entry.elem.injEq, List.mem_append] at h
    rcases h with ⟨rfl, rfl⟩ | h | h
    · exact ⟨e, hin, .inl ⟨hr, rfl, sc, hi⟩⟩
    · exact shows_elem h1 (child_ok hin (.element e)) name items h
    · exact shows_elem h2 (fragOK_tail hf) name items h
  | _, _, .dyn e _ sc v t its a b hr hv htr hst hi h1 h2, hf, name, items, h => by
    have hin := hf _ List.mem_cons_self rfl
    simp only [List.mem_cons, Entry.elem.injEq, List.mem_append] at h
    rcases h with ⟨rfl, rfl⟩ | h | h
    · exact ⟨e, hin, .inr ⟨hr, sc, v, hv, htr, hst, hi⟩⟩
    · exact shows_elem h1 (child_ok hin (.element e)) name items h
    · exact shows_elem h2 (fragOK_tail hf) name items h
  | _, _, .dynNone _ _ _ _ _ _ _ _ h1, hf, name, items, h => shows_elem h1 (fragOK_tail hf) name items h
  | _, _, .parts n _ bs a b hb hp h1 h2, hf, name, items, h => by
    have hin := hf _ List.mem_cons_self (sg_text (isBlk_sg true hb))
    rcases List.mem_append.mp h with h | h
    · exact showsL_elem h1 (fun x hx => partBody_ok cfg hin (hp x hx)) name items h
    · exact shows_elem h2 (fragOK_tail hf) name items h
theorem showsL_elem {root : List Node} : ∀ {bs : List (List Node)} {es : List (Entry V)},
    ShowsL cfg (sources cfg root) bs es → (∀ b ∈ bs, FragOK (sources cfg root) b) → ∀ name items,
      Entry.elem name items ∈ es → ∃ e, FromMarkup cfg (sources cfg root) name items e
  | _, _, .nil, _, name, items, h => by simp at h
  | _, _, .cons _ _ _ _ h1 h2, hf, name, items, h => by
    rcases List.mem_append.mp h with h | h
    · exact shows_elem h1 (hf _ List.mem_cons_self) name items h
    · exact showsL_elem h2 (fun b hb => hf b (List.mem_cons_of_mem _ hb)) name items h
end

mutual
/-- **Comments only with `preserveComments`** (renderer.tree.comments): every comment of a tree that is not
    a marker is a comment of the markup with its data, and the option is true. -/
theorem shows_comment {root : List Node} : ∀ {ns : List Node} {es : List (Entry V)},
    Shows cfg (sources cfg root) ns es → FragOK (sources cfg root) ns → ∀ d, Entry.comment d ∈ es →
      cfg.preserveComments = true ∧ ∃ c, InSrc (sources cfg root) (.comment c) ∧ c.data = d
  | _, _, .nil, _, d, h => by simp at h
  | _, _, .skip _ _ _ _ h1, hf, d, h => shows_comment h1 (fragOK_tail hf) d h
  | _, _, .comment c _ _ hp h1, hf, d, h => by
    simp only [List.mem_cons, Entry.comment.injEq] at h
    rcases h with rfl | h
    · exact ⟨hp, c, hf _ List.mem_cons_self rfl, rfl⟩
    · exact shows_comment h1 (fragOK_tail hf) d h
  | _, _, .elem e _ _ _ _ _ _ _ h1 h2, hf, d, h => by
    simp only [List.mem_cons, reduceCtorEq, false_or, List.mem_append] at h
    rcases h with h | h
    · exact shows_comment h1 (child_ok (hf _ List.mem_cons_self rfl) (.element e)) d h
    · exact shows_comment h2 (fragOK_tail hf) d h
  | _, _, .dyn e _ _ _ _ _ _ _ _ _ _ _ _ h1 h2, hf, d, h => by
    simp only [List.mem_cons, reduceCtorEq, false_or, List.mem_append] at h
    rcases h with h | h
    · exact shows_comment h1 (child_ok (hf _ List.mem_cons_self rfl) (.element e)) d h
    · exact shows_comment h2 (fragOK_tail hf) d h
  | _, _, .dynNone _ _ _ _ _ _ _ _ h1, hf, d, h => shows_comment h1 (fragOK_tail hf) d h
  | _, _, .parts n _ bs a b hb hp h1 h2, hf, d, h => by
    have hin := hf _ List.mem_cons_self (sg_text (isBlk_sg true hb))
    rcases List.mem_append.mp h with h | h
    · exact showsL_comment h1 (fun x hx => partBody_ok cfg hin (hp x hx)) d h
    · exact shows_comment h2 (fragOK_tail hf) d h
theorem showsL_comment {root : List Node} : ∀ {bs : List (List Node)} {es : List (Entry V)},
    ShowsL cfg (sources cfg root) bs es → (∀ b ∈ bs, FragOK (sources cfg root) b) → ∀ d, Entry.comment d ∈ es →
      cfg.preserveComments = true ∧ ∃ c, InSrc (sources cfg root) (.comment c) ∧ c.data = d
  | _, _, .nil, _, d, h => by simp at h
  | _, _, .cons _ _ _ _ h1 h2, hf, d, h => by
    rcases List.mem_append.mp h with h | h
    · exact shows_comment h1 (hf _ List.mem_cons_self) d h
    · exact showsL_comment h2 (fun b hb => hf b (List.mem_cons_of_mem _ hb)) d h
end

theorem root_ok {root : List Node} : FragOK (sources cfg root) root :=
  fun _ hm _ => ⟨root, List.mem_cons_self, .mem hm⟩

mutual
theorem elsT_ent : ∀ (t : T V Nat) (e : El V), e ∈ elsT t → Entry.elem e.name e.items ∈ entT t
  | .text _ _ _, e, h => by simp [elsT] at h
  | .comment _ _ _ _, e, h => by simp [elsT] at h
  | .elem k x n as cs, e, h => by
    simp only [elsT, List.mem_cons] at h
    rcases h with rfl | h
    · simp [entT]
    · simp [entT, elsL_ent cs e h]
theorem elsL_ent : ∀ (ts : List (T V Nat)) (e : El V), e ∈ elsL ts → Entry.elem e.name e.items ∈ entL ts
  | [], e, h => by simp [elsL] at h
  | t :: ts, e, h => by
    simp only [elsL, List.mem_append] at h
    simp only [entL, List.mem_append]
    exact h.imp (elsT_ent t e) (elsL_ent ts e)
end

/-- **The elements that a run creates come from the markup** (renderer.tree.elements,
    renderer.tree.comments): every `createElement(name)` of an update, which is not a marker, is for a
    regular element whose name as written is `name`, or for a `svelte:element` whose value is; every
    `createComment(d)` that is not a marker is for a comment of the markup with the data `d`, and
    `preserveComments` is true. -/
theorem created_markup {n : Nat} {root : List Node} {sc : EScope V} {ts : List (T V Unit)}
    (hsc : ∀ q ∈ sc, ∃ v, q.2 = EBind.val v) (he : evRoot cfg n root sc = .ok ts)
    {st : Store Nat V} {p len : Nat} {r : Rec Nat V} {pre : List Nat} {lay : List (T V Nat)}
    (h : Mounted cfg st p r pre lay len) :
    (∀ name, NewKind.element name ∈ made (updL cfg p lay ts len).calls →
      ∃ items e, FromMarkup cfg (sources cfg root) name items e) ∧
    ∀ d, NewKind.comment d ∈ made (updL cfg p lay ts len).calls →
      cfg.preserveComments = true ∧ ∃ c, InSrc (sources cfg root) (.comment c) ∧ c.data = d := by
  obtain ⟨⟨es, h1, _, h2⟩, _⟩ := update_creates cfg hsc he h
  constructor
  · intro name hn
    obtain ⟨en, h3, h4⟩ := List.mem_map.mp (h2.subset (List.mem_filter.mpr ⟨hn, rfl⟩))
    cases en with
    | elem n' items => cases h4; exact ⟨items, shows_elem cfg h1 (root_ok cfg) _ _ h3⟩
    | comment d => cases h4
  · intro d hn
    obtain ⟨en, h3, h4⟩ := List.mem_map.mp (h2.subset (List.mem_filter.mpr ⟨hn, rfl⟩))
    cases en with
    | elem n' items => cases h4
    | comment d' => cases h4; exact shows_comment cfg h1 (root_ok cfg) _ h3

/-! ## Attribute calls of an update -/

theorem mem_attrsOn (x : Nat) (cs : List (Call V)) (o : AOp V) : o ∈ attrsOn x cs ↔ o.call x ∈ cs := by
  unfold attrsOn
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨c, hc, h⟩
    cases c <;> simp only [Call.attrOn, reduceCtorEq] at h
    · split at h <;> cases h; rename_i e; subst e; exact hc
    · split at h <;> cases h; rename_i e; subst e; exact hc
  · intro h
    refine ⟨_, h, ?_⟩
    cases o <;> simp [AOp.call, Call.attrOn]

/-- The items that an element had before an update: those of the mounted element with its variable, or none
    for a new element. -/
def before (lay : List (T V Nat)) (x : Nat) : List (String × V) :=
  match (elsL lay).find? (·.x == x) with
  | some e => e.items
  | none => []

theorem els_nodup : ∀ (ts : List (T V Nat)), (posL ts).Nodup → ((elsL ts).map (·.x)).Nodup := by
  intro ts h
  exact h.sublist (sub ts)
where
  subT : ∀ (t : T V Nat), ((elsT t).map (·.x)).Sublist (posT t)
    | .text _ _ _ => by simp [elsT]
    | .comment _ _ _ _ => by simp [elsT]
    | .elem _ x n as cs => by simp only [elsT, List.map_cons, posT]; exact (sub cs).cons_cons _
  sub : ∀ (ts : List (T V Nat)), ((elsL ts).map (·.x)).Sublist (posL ts)
    | [] => by simp [elsL]
    | t :: ts => by simp only [elsL, List.map_append, posL]; exact (subT t).append (sub ts)

theorem before_mem {lay : List (T V Nat)} (hnd : (posL lay).Nodup) {e : El V} (he : e ∈ elsL lay) :
    before lay e.x = e.items := by
  have hn := els_nodup lay hnd
  unfold before
  generalize elsL lay = l at he hn
  induction l with
  | nil => simp at he
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp he with rfl | he
    · simp
    · have : a.x ≠ e.x := fun h => hn.1 (h ▸ List.mem_map_of_mem he)
      simp only [List.find?_cons, beq_eq_false_iff_ne.mpr this]
      exact ih he hn.2

theorem before_new {lay : List (T V Nat)} {len x : Nat} (hb : ∀ y ∈ posL lay, y < len) (hx : len ≤ x) :
    before lay x = [] := by
  unfold before
  rw [List.find?_eq_none.mpr]
  intro e he h
  have := hb _ (elsL_pos lay e he)
  simp at h; omega

/-- **The attribute calls of every element** (renderer.attr.update): an element of the tree after an
    update gets exactly the calls that take it from the items it had (`before`) to the items it has. -/
theorem calls_of_element {st : Store Nat V} {p len : Nat} {r : Rec Nat V} {pre : List Nat} {lay : List (T V Nat)}
    (h : Mounted cfg st p r pre lay len) (ts : List (T V Unit)) {e : El V}
    (he : e ∈ elsL (updL cfg p lay ts len).lay) :
    attrsOn e.x (updL cfg p lay ts len).calls = ops cfg (before lay e.x) e.items := by
  rcases attrs_updL cfg ts p lay len h.nodup h.below e he with ⟨h1, h2⟩ | ⟨e0, h1, h2, _, _, h3⟩
  · rw [before_new h.below h1]; exact h2
  · rw [← h2, before_mem h.nodup h1, h2]; exact h3

/-- **When `setAttribute` is called** (renderer.attr.update, renderer.attr.value-as-is,
    renderer.attr.name-case): on the variable `x` with the name `k` and the value `v` exactly when an
    element of the new tree with that variable has the item `(k, v)`, the value is not nullish, and the
    element did not have the same value before. -/
theorem set_iff {st : Store Nat V} {p len : Nat} {r : Rec Nat V} {pre : List Nat} {lay : List (T V Nat)}
    (h : Mounted cfg st p r pre lay len) (ts : List (T V Unit)) (x : Nat) (k : String) (v : V) :
    Call.setAttr x k v ∈ (updL cfg p lay ts len).calls ↔
      ∃ e ∈ elsL (updL cfg p lay ts len).lay, e.x = x ∧ (k, v) ∈ e.items ∧ cfg.C.nullish v = false ∧
        ∀ v0, want cfg (before lay x) k = some v0 → cfg.same v0 v = false := by
  constructor
  · intro hc
    have hc : AOp.set k v ∈ attrsOn x (updL cfg p lay ts len).calls := (mem_attrsOn x _ _).mpr hc
    by_cases hx : x ∈ (elsL (updL cfg p lay ts len).lay).map (·.x)
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      rw [calls_of_element cfg h ts he] at hc
      exact ⟨e, he, rfl, (ops_set cfg _ _ _ _).mp hc⟩
    · rw [only_updL cfg ts p lay len x hx] at hc; simp at hc
  · rintro ⟨e, he, rfl, hh⟩
    refine (mem_attrsOn e.x _ (.set k v)).mp ?_
    rw [calls_of_element cfg h ts he]
    exact (ops_set cfg _ _ _ _).mpr hh

/-- **`setAttribute` is never called with a nullish value** (renderer.attr.nullish), in a mount or an
    update. -/
theorem nullish_never_set {st : Store Nat V} {p len : Nat} {r : Rec Nat V} {pre : List Nat} {lay : List (T V Nat)}
    (h : Mounted cfg st p r pre lay len) (ts : List (T V Unit)) {x : Nat} {k : String} {v : V}
    (hc : Call.setAttr x k v ∈ (updL cfg p lay ts len).calls) : cfg.C.nullish v = false := by
  obtain ⟨_, _, _, _, hn, _⟩ := (set_iff cfg h ts x k v).mp hc
  exact hn

/-- **An attribute that becomes nullish or is gone is removed, instead of set** (renderer.attr.nullish,
    renderer.attr.update): when an element had the attribute `k` and its item is now nullish or absent
    (an attribute, or a property of a spread), `removeAttribute` is called for it, and `setAttribute` is
    not. -/
theorem nullish_removed {st : Store Nat V} {p len : Nat} {r : Rec Nat V} {pre : List Nat} {lay : List (T V Nat)}
    (h : Mounted cfg st p r pre lay len) (ts : List (T V Unit)) (hw : WfL ts) {e : El V}
    (he : e ∈ elsL (updL cfg p lay ts len).lay) {k : String} {v0 : V}
    (h0 : want cfg (before lay e.x) k = some v0) (h1 : want cfg e.items k = none) :
    Call.remAttr e.x k ∈ (updL cfg p lay ts len).calls ∧
      ∀ v, Call.setAttr e.x k v ∉ (updL cfg p lay ts len).calls := by
  have hk : Keyed e.items := by
    have hw' : WfL (updL cfg p lay ts len).lay := by
      apply wfL_iff
      intro n as hm
      rw [← entL_erase, erase_updL] at hm
      exact wf_ent ts hw n as hm
    exact wf_ent _ hw' _ _ (elsL_ent _ e he)
  constructor
  · refine (mem_attrsOn e.x _ (.rem k)).mp ?_
    rw [calls_of_element cfg h ts he]
    exact ops_rem cfg _ _ k v0 h0 h1
  · intro v hc
    have hc : AOp.set k v ∈ attrsOn e.x (updL cfg p lay ts len).calls := (mem_attrsOn e.x _ _).mpr hc
    rw [calls_of_element cfg h ts he] at hc
    obtain ⟨hm, hn, _⟩ := (ops_set cfg _ _ _ _).mp hc
    rw [want, oget_of_mem hk hm] at h1
    simp [Option.filter, hn] at h1
where
  wf_entT {P : Type} : ∀ (t : T V P), Wf t → ∀ n as, Entry.elem n as ∈ entT t → Keyed as
    | .text _ _ _, _, n, as, hm => by simp [entT] at hm
    | .comment _ _ m _, _, n, as, hm => by cases m <;> simp [entT] at hm
    | .elem _ _ _ its cs, h, n, as, hm => by
      simp only [entT, List.mem_cons, Entry.elem.injEq] at hm
      rcases hm with ⟨_, rfl⟩ | hm
      · exact h.1
      · exact wf_ent cs h.2 n as hm
  wf_ent {P : Type} : ∀ (ts : List (T V P)), WfL ts → ∀ n as, Entry.elem n as ∈ entL ts → Keyed as
    | [], _, n, as, hm => by simp [entL] at hm
    | t :: ts, h, n, as, hm => by
      simp only [entL, List.mem_append] at hm
      exact hm.elim (wf_entT t h.1 n as) (wf_ent ts h.2 n as)

/-- **A changed value is set, and passed as it is** (renderer.attr.update, renderer.attr.value-as-is,
    renderer.attr.nullish for `false`): when an element has the item `(k, v)`, whose value is not nullish,
    and had no attribute `k` or one with another value, `setAttribute(x, k, v)` is called. -/
theorem changed_set (hs : SameOK cfg) {st : Store Nat V} {p len : Nat} {r : Rec Nat V} {pre : List Nat}
    {lay : List (T V Nat)} (h : Mounted cfg st p r pre lay len) (ts : List (T V Unit)) {e : El V}
    (he : e ∈ elsL (updL cfg p lay ts len).lay) {k : String} {v : V} (hi : oget e.items k = some v)
    (hn : cfg.C.nullish v = false) (hc : want cfg (before lay e.x) k ≠ some v) :
    Call.setAttr e.x k v ∈ (updL cfg p lay ts len).calls := by
  refine (set_iff cfg h ts e.x k v).mpr ⟨e, he, rfl, mem_of_oget hi, hn, fun v0 h0 => ?_⟩
  cases hq : cfg.same v0 v with
  | false => rfl
  | true => rw [hs v0 v hq] at h0; exact absurd h0 hc

/-- **Every `setAttribute` call comes from the markup** (renderer.attr.name-case,
    renderer.attr.value-as-is): when an update to the tree of a component calls `setAttribute(x, k, v)`,
    there is an element of the markup such that `(k, v)` is one of the items of its start tag, whose
    names are as `attr_names` says and whose values are as `attr_value_as_is`, `attr_text`,
    `attr_concat`, `attr_bare` and `attr_spread` say. -/
theorem set_from_markup {n : Nat} {root : List Node} {sc : EScope V} {ts : List (T V Unit)}
    (hsc : ∀ q ∈ sc, ∃ v, q.2 = EBind.val v) (he : evRoot cfg n root sc = .ok ts)
    {st : Store Nat V} {p len : Nat} {r : Rec Nat V} {pre : List Nat} {lay : List (T V Nat)}
    (h : Mounted cfg st p r pre lay len) {x : Nat} {k : String} {v : V}
    (hc : Call.setAttr x k v ∈ (updL cfg p lay ts len).calls) :
    ∃ name items e, FromMarkup cfg (sources cfg root) name items e ∧ (k, v) ∈ items := by
  obtain ⟨e, h1, _, h2, _⟩ := (set_iff cfg h ts x k v).mp hc
  have h3 := elsL_ent _ e h1
  rw [← entL_erase, erase_updL] at h3
  obtain ⟨el, h4⟩ := shows_elem cfg (ev_shows cfg n root sc ts hsc he) (root_ok cfg) _ _ h3
  exact ⟨e.name, e.items, el, h4, h2⟩

/-- **The tree of one element** (renderer.tree.elements, renderer.attr.value-as-is): an element in the scope
    `sc` is one node with its name as written and the items of its start tag in the same scope. -/
theorem elem_tree {n : Nat} {f : FCtx} {fns : Ns} {sc : EScope V} {e : Element} {ts : List (T V Unit)}
    (hf : e.form = .regular) (he : evNode cfg (n + 1) f fns sc (.element e) = .ok ts) :
    ∃ items kids, elemItems cfg false sc e.attributes = .ok items ∧ ts = [.elem [] () e.name items kids] := by
  simp only [evNode, hf] at he
  obtain ⟨items, h1, he⟩ := E.bind_ok he
  obtain ⟨kids, _, he⟩ := E.bind_ok he
  exact ⟨items, kids, h1, (E.pure_ok he).symm⟩

/-! ## svelte:element -/

/-- **The name of the element of `svelte:element`** (renderer.construct.svelte-element): when the value of
    `this` is the String `t`, the only element that it shows itself has exactly the name `t`, keyed by
    it. -/
theorem dyn_name {n : Nat} {f : FCtx} {fns : Ns} {sc : EScope V} {e : Element} {ts : List (T V Unit)}
    (hf : e.form = .special .element) (he : evNode cfg (n + 1) f fns sc (.element e) = .ok ts) :
    ∃ v, dynTag cfg sc e.attributes = .ok v ∧
      ((cfg.C.truthy v = false ∧ ts = [marker cfg]) ∨
        (cfg.C.truthy v = true ∧ ∃ t items kids, cfg.C.string? v = some t ∧
          elemItems cfg true sc (e.attributes.filter notThis) = .ok items ∧
          ts = [.elem [.tag t] () t items kids, marker cfg])) := by
  simp only [evNode, hf] at he
  obtain ⟨v, h1, he⟩ := E.bind_ok he
  refine ⟨v, h1, ?_⟩
  split at he
  · rename_i hv
    split at he
    · cases he
    · rename_i t ht
      obtain ⟨items, h2, he⟩ := E.bind_ok he
      obtain ⟨kids, _, he⟩ := E.bind_ok he
      exact .inr ⟨hv, t, items, kids, ht, h2, (E.pure_ok he).symm⟩
  · rename_i hv; exact .inl ⟨by simpa using hv, (E.pure_ok he).symm⟩

/-- The tag expression of `this={e}` and `this="{e}"` is `e`. -/
theorem dynTag_expr {sc : EScope V} {its : List AttrItem} {e : Js}
    (h : (attrNamed "this" its).bind AttrValue.singleExpression? = some e) :
    dynTag cfg sc its = cfg.C.eval (vals sc) e := by
  unfold dynTag
  cases hv : attrNamed "this" its with
  | none => rw [hv] at h; cases h
  | some a =>
    rw [hv] at h
    cases a with
    | boolean => cases h
    | expression e' s sp => cases h; rfl
    | chunks q cs =>
      match cs, h with
      | [.expression e' s], h => cases h; rfl

/-- The tag expression of a text value `this="t"` is the String `t`. -/
theorem dynTag_text {sc : EScope V} {its : List AttrItem} {q : Quote} {raw data : String} {sp : Span} {cs : List Chunk}
    (h : attrNamed "this" its = some (.chunks q (.text raw data sp :: cs))) :
    dynTag cfg sc its = .ok (cfg.C.ofString data) := by
  unfold dynTag; rw [h]; rfl

/-- **A changed `this` gives a new element** (renderer.construct.svelte-element): when no mounted element at
    the same place of the template has the name of `e`, `e` is a new node: `createElement` made it in
    this update. For the element of `svelte:element` this is the case when the value of `this` is
    another String than before, since that is its name (`dyn_name`). -/
theorem changed_is_new {st : Store Nat V} {p len : Nat} {r : Rec Nat V} {pre : List Nat} {lay : List (T V Nat)}
    (h : Mounted cfg st p r pre lay len) (ts : List (T V Unit)) {e : El V}
    (he : e ∈ elsL (updL cfg p lay ts len).lay)
    (hne : ∀ e0 ∈ elsL lay, keyEq cfg e0.key e.key = true → e0.name ≠ e.name) : len ≤ e.x := by
  rcases attrs_updL cfg ts p lay len h.nodup h.below e he with ⟨h1, _⟩ | ⟨e0, h1, _, h2, h3, _⟩
  · exact h1
  · exact absurd h3 (hne e0 h1 h2)

/-- **The old element is removed** (renderer.construct.svelte-element): a mounted child that no new child can
    keep, such as the element of `svelte:element` when the value of `this` changed, is removed with
    `remove`, and is not a node of the new tree. -/
theorem old_removed (o : T V Nat) : ∀ (ts : List (T V Unit)) (p : Nat) (a b : List (T V Nat)) (len : Nat),
    (∀ t ∈ ts, compat cfg o t = false) → (posL (a ++ o :: b)).Nodup → (∀ y ∈ posL (a ++ o :: b), y < len) →
      Call.remove o.at ∈ (updL cfg p (a ++ o :: b) ts len).calls ∧
        o.at ∉ posL (updL cfg p (a ++ o :: b) ts len).lay
  | [], p, a, b, len, _, _, _ => by simp [updL, posL]
  | t :: ts, p, a, b, len, hc, hnd, hlt => by
    have hto := hc t List.mem_cons_self
    obtain ⟨a', b', h1⟩ : ∃ a' b', (pick cfg t (a ++ o :: b)).2 = a' ++ o :: b' := by
      clear hnd hlt
      induction a with
      | nil => exact ⟨[], (pick cfg t b).2, by simp [pick, hto]⟩
      | cons u a ih =>
        by_cases h : compat cfg u t = true
        · exact ⟨a, b, by simp [pick, h]⟩
        · obtain ⟨a', b', h1⟩ := ih; exact ⟨u :: a', b', by simp [pick, h, h1]⟩
    have hp := pick_perm cfg t (a ++ o :: b)
    have hnd' := hp.nodup_iff.mp hnd
    rw [List.nodup_append] at hnd'
    have hm := fun y => hp.mem_iff (a := y)
    have hl1 := fun y hy => hlt y ((hm y).mpr (List.mem_append_left _ hy))
    obtain ⟨hge, _, hpos⟩ := updT_pos cfg t p (pick cfg t (a ++ o :: b)).1 len hnd'.1 hl1
    have hin : o.at ∈ posL (pick cfg t (a ++ o :: b)).2 := by
      rw [h1, posL_append]; simp only [posL, List.mem_append]; exact .inr (.inl (at_mem o))
    obtain ⟨h2, h3⟩ := old_removed o ts p a' b' (updT cfg p (pick cfg t (a ++ o :: b)).1 t len).len
      (fun t ht => hc t (List.mem_cons_of_mem _ ht)) (by rw [← h1]; exact hnd'.2.1)
      (by rw [← h1]; intro y hy; have := hlt y ((hm y).mpr (List.mem_append_right _ hy)); omega)
    rw [← h1] at h2 h3
    simp only [updL, posL, List.mem_append, not_or]
    refine ⟨.inr h2, fun h => ?_, h3⟩
    rcases hpos _ h with h | h
    · exact hnd'.2.2 _ h _ hin rfl
    · have := hlt _ ((hm _).mpr (List.mem_append_right _ hin)); omega

/-- **An unchanged node is kept** (renderer.construct.svelte-element: recreated when the value changes, and
    only then): in the children of any node, a mounted child `o` at the place of the new child `t` and of the
    same kind and name keeps its variable. The children of a tree have different keys (`ev_sep`). -/
theorem same_is_kept (L : KeyLaw cfg) {p len : Nat} {lay : List (T V Nat)} {ts : List (T V Unit)}
    (hl : lay.Pairwise (Apart cfg)) (ht : ts.Pairwise (Apart cfg)) {i j : Nat} {o : T V Nat} {t : T V Unit}
    (ho : lay[i]? = some o) (htj : ts[j]? = some t) (hc : compat cfg o t = true) :
    ((updL cfg p lay ts len).lay[j]?).map T.at = some o.at := by
  obtain ⟨a, b, rfl, rfl⟩ : ∃ a b, lay = a ++ o :: b ∧ a.length = i := by
    obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp ho
    exact ⟨lay.take i, lay.drop (i + 1), by rw [← he, List.getElem_cons_drop, List.take_append_drop],
      by simp; omega⟩
  obtain ⟨ts₁, ts₂, rfl, rfl⟩ : ∃ a b, ts = a ++ t :: b ∧ a.length = j := by
    obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp htj
    exact ⟨ts.take j, ts.drop (j + 1), by rw [← he, List.getElem_cons_drop, List.take_append_drop],
      by simp; omega⟩
  have key : ∀ {u : T V Nat} {s : T V Unit}, compat cfg u s = true → samePl cfg u.keyOf s.keyOf = true := by
    intro u s h; simp only [compat, Bool.and_eq_true] at h; exact key_pl cfg h.1
  refine kept cfg p t o hc ts₁ ts₂ a b len (fun u hu => ?_) fun s hs => ?_
  · cases h : compat cfg u t with
    | false => rfl
    | true =>
      have h1 := key_trans cfg L _ _ _ (key h) (key_symm cfg L _ _ (key hc))
      have h2 := (List.pairwise_append.mp hl).2.2 u hu o List.mem_cons_self
      unfold Apart at h2
      rw [h2] at h1; cases h1
  · cases h : compat cfg o s with
    | false => rfl
    | true =>
      have h1 := key_trans cfg L _ _ _ (key_symm cfg L _ _ (key h)) (key hc)
      have h2 := (List.pairwise_append.mp ht).2.2 s hs t List.mem_cons_self
      unfold Apart at h2
      rw [h2] at h1; cases h1

/-! ## Texts -/

/-- The text of a run of the markup (sec-expression-tag-runtime): a run is at least one text or expression
    tag; every expression tag of the run occurs in the sources, and every text in it is not empty (or is
    an empty text of the abstract syntax, which the parser does not produce). -/
def TextOfRun (S : List (List Node)) (s : String) : Prop :=
  ∃ (l : List Node) (sc : EScope V), l ≠ [] ∧ textRun cfg.C (vals sc) (runParts l) = .ok s ∧
    ∀ n ∈ l, (∃ e, n = .expressionTag e ∧ InSrc S n) ∨
      ∃ t : Text, n = .text t ∧ (t.data ≠ "" ∨ ∃ t' : Text, InSrc S (.text t') ∧ t'.data = "")

/-- Every text of a list is not empty, or the sources have an empty text. -/
def TextsOK (S : List (List Node)) (ns : List Node) : Prop :=
  ∀ t : Text, Node.text t ∈ ns → t.data ≠ "" ∨ ∃ t' : Text, InSrc S (.text t') ∧ t'.data = ""

theorem ofList_ne {s : List Char} (h : s ≠ []) : String.ofList s ≠ "" := by
  intro e
  have := congrArg String.toList e
  simp at this; exact h this

theorem step5_texts (r : Bool) : ∀ (ns : List Node) (p : Option Markup.WNode) (t : Text),
    Node.text t ∈ step5N r p ns → t.data ≠ ""
  | [], p, t, h => by simp [step5N] at h
  | n :: ns, p, t, h => by
    simp only [step5N] at h
    split at h
    · rename_i s hs
      rcases List.mem_append.mp h with h | h
      · split at h
        · rename_i hk
          simp only [List.mem_singleton] at h
          obtain ⟨u, rfl, _⟩ := proj_text n s hs
          simp only [Unify.setText, Node.text.injEq] at h
          subst h
          refine ofList_ne fun e => ?_
          rw [e] at hk; simp [Markup.keepText] at hk
        · simp at h
      · exact step5_texts r ns _ t h
    · rename_i hs
      rcases List.mem_cons.mp h with rfl | h
      · exact absurd rfl (hs _)
      · exact step5_texts r ns _ t h

theorem clean_texts {S : List (List Node)} {f : FCtx} {fns : Ns} {ns : List Node}
    (hs : ∀ n ∈ ns, InSrc S n) : TextsOK S (cleanC cfg f fns ns) := by
  intro t ht
  unfold cleanC cleanN at ht
  split at ht
  · have h1 : ∀ w n, n ∈ step1N w ns → n ∈ ns := fun w n h => (List.mem_filter.mp h).1
    have orig : ∀ l : List Node, (∀ n ∈ l, n ∈ ns) → Node.text t ∈ l →
        t.data ≠ "" ∨ ∃ t' : Text, InSrc S (.text t') ∧ t'.data = "" := by
      intro l hl hm
      by_cases e : t.data = ""
      · exact .inr ⟨t, hs _ (hl _ hm), e⟩
      · exact .inl e
    unfold step7N at ht
    split at ht
    · rename_i n rest heq
      split at ht
      · rename_i s hp
        split at ht
        · split at ht
          · exact orig rest (fun m hm => h1 _ m (heq ▸ List.mem_cons_of_mem _ hm)) ht
          · rename_i hne
            rcases List.mem_cons.mp ht with h | h
            · obtain ⟨u, rfl, _⟩ := proj_text n s hp
              simp only [Unify.setText, Node.text.injEq] at h
              subst h
              exact .inl (ofList_ne hne)
            · exact orig rest (fun m hm => h1 _ m (heq ▸ List.mem_cons_of_mem _ hm)) h
        · exact orig _ (fun m hm => h1 _ m hm) ht
      · exact orig _ (fun m hm => h1 _ m hm) ht
    · simp at ht
  · exact .inl (step5_texts _ _ _ t ht)

mutual
/-- The texts of a tree. -/
def txtT {P : Type} : T V P → List String
  | .text _ _ s => [s]
  | .comment _ _ _ _ => []
  | .elem _ _ _ _ cs => txtL cs
/-- `txtT` for a list. -/
def txtL {P : Type} : List (T V P) → List String
  | [] => []
  | t :: ts => txtT t ++ txtL ts
end

theorem txtL_append {P : Type} (a b : List (T V P)) : txtL (a ++ b) = txtL a ++ txtL b := by
  induction a with
  | nil => rfl
  | cons t a ih => simp [txtL, ih]

theorem txtL_pre {P : Type} (k : KS V) (a : List (T V P)) : txtL (a.map (T.pre k)) = txtL a := by
  induction a with
  | nil => rfl
  | cons t a ih =>
    have : txtT (T.pre k t) = txtT t := by cases t <;> rfl
    simp [txtL, ih, this]

/-- A fragment whose nodes, texts included, all occur in the sources. -/
def AllSrc (S : List (List Node)) (ns : List Node) : Prop := ∀ n ∈ ns, InSrc S n

theorem all_child {S : List (List Node)} {n : Node} {b : List Node} (h : InSrc S n) (hc : ChildFrag n b) :
    AllSrc S b := by
  obtain ⟨r, hr, hd⟩ := h
  exact fun m hm => ⟨r, hr, deep_trans hd hc (.mem hm)⟩

theorem partBody_all {root : List Node} {n : Node} {b : List Node} (h : InSrc (sources cfg root) n)
    (hb : PartBody cfg (sources cfg root) n b) : AllSrc (sources cfg root) b := by
  have nil : AllSrc (sources cfg root) [] := fun _ h => by simp at h
  cases hb with
  | ifThen b br hbr => exact all_child h (.ifBranch b br hbr)
  | ifElse b => cases ha : b.alternate with
    | none => exact nil
    | some a => exact all_child h (.ifElse b a ha)
  | eachBody b => exact all_child h (.eachBody b)
  | eachElse b => cases ha : b.fallback with
    | none => exact nil
    | some a => exact all_child h (.eachElse b a ha)
  | key b => exact all_child h (.keyBody b)
  | pending b => cases ha : b.pending with
    | none => exact nil
    | some a => exact all_child h (.pending b a ha)
  | then_ b c hc => exact all_child h (.thenBody b c hc)
  | catch_ b c hc => exact all_child h (.catchBody b c hc)
  | render t b hs =>
    rcases hs with ⟨s, hs, rfl⟩ | ⟨e, he, _, rfl⟩
    · exact all_child hs (.snippetBody s)
    · intro m hm
      have : m ∈ e.children := by
        unfold implicitChildren at hm
        simp only at hm
        split at hm
        · simp at hm
        · exact (List.mem_filter.mp hm).1
      exact all_child he (.element e) m this
  | comp e c _ hl =>
    obtain ⟨k, hm⟩ := lookup_mem hl
    exact fun m hm' => ⟨c.body, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, hm, rfl⟩), .mem hm'⟩
  | boundary e _ => exact all_child h (.element e)

theorem parts_txt {S : List (List Node)} (ev : Part V → R V (List (T V Unit))) :
    ∀ (qs : List (Part V)) (ts : List (T V Unit)),
      (∀ q ∈ qs, ∀ t, ev q = .ok t → ∀ s ∈ txtL t, TextOfRun cfg S s) → evParts ev qs = .ok ts →
      ∀ s ∈ txtL ts, TextOfRun cfg S s
  | [], ts, _, he => by cases E.pure_ok he; intro s hs; simp [txtL] at hs
  | q :: qs, ts, h, he => by
    obtain ⟨a, h1, he⟩ := E.bind_ok he
    obtain ⟨b, h2, he⟩ := E.bind_ok he
    cases E.pure_ok he
    intro s hs
    rw [txtL_append, txtL_pre] at hs
    rcases List.mem_append.mp hs with hs | hs
    · exact h q List.mem_cons_self a h1 s hs
    · exact parts_txt ev qs b (fun q hq => h q (List.mem_cons_of_mem _ hq)) h2 s hs

theorem take_all : ∀ (l : List Node), ∀ n ∈ l.takeWhile isRun, isRun n = true ∧ n ∈ l
  | [], n, h => by simp at h
  | m :: l, n, h => by
    by_cases hm : isRun m = true
    · rw [List.takeWhile_cons_of_pos hm] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨hm, List.mem_cons_self⟩
      · exact ⟨(take_all l n h).1, List.mem_cons_of_mem _ (take_all l n h).2⟩
    · rw [List.takeWhile_cons_of_neg hm] at h; simp at h

theorem ev_txt (root : List Node) : ∀ n : Nat,
    (∀ (q : Part V) (ts : List (T V Unit)), AllSrc (sources cfg root) q.body → ScOK (sources cfg root) q.sc →
      evFrag cfg n q = .ok ts → ∀ s ∈ txtL ts, TextOfRun cfg (sources cfg root) s) ∧
    (∀ (f : FCtx) (fns : Ns) (sc : EScope V) (i : Nat) (ns : List Node) (ts : List (T V Unit)),
      FragOK (sources cfg root) ns → TextsOK (sources cfg root) ns → ScOK (sources cfg root) sc →
      evRuns cfg n f fns sc i ns = .ok ts → ∀ s ∈ txtL ts, TextOfRun cfg (sources cfg root) s) ∧
    ∀ (f : FCtx) (fns : Ns) (sc : EScope V) (nd : Node) (ts : List (T V Unit)),
      InSrc (sources cfg root) nd → ScOK (sources cfg root) sc → evNode cfg n f fns sc nd = .ok ts →
      ∀ s ∈ txtL ts, TextOfRun cfg (sources cfg root) s
  | 0 => by
    refine ⟨fun q ts _ _ h => ?_, fun f fns sc i ns ts _ _ _ h => ?_, fun f fns sc nd ts _ _ h => ?_⟩ <;> cases h
  | n + 1 => by
    obtain ⟨ihF, ihR, ihN⟩ := ev_txt root n
    refine ⟨fun q ts hq hs he => ?_, fun f fns sc i ns ts hf ht hs he => ?_, fun f fns sc nd ts hn hs he => ?_⟩
    · simp only [evFrag] at he
      obtain ⟨sc, h1, he⟩ := E.bind_ok he
      refine ihR _ _ _ _ _ _ (fun m hm ht => ?_) (clean_texts cfg hq)
        (fragSc_ok cfg (fun m hm _ => hq m hm) hs h1) he
      rcases clean_mem cfg hm with h | ⟨h, _⟩
      · rw [ht] at h; cases h
      · exact hq m h
    · cases ns with
      | nil => cases E.pure_ok he; intro s hs; simp [txtL] at hs
      | cons nd rest =>
        simp only [evRuns] at he
        split at he
        · rename_i hrun
          obtain ⟨s, h0, he⟩ := E.bind_ok he
          obtain ⟨tl, h1, he⟩ := E.bind_ok he
          cases E.pure_ok he
          intro s' hs'
          simp only [txtL, txtT, List.singleton_append, List.mem_cons] at hs'
          rcases hs' with rfl | hs'
          · refine ⟨_, sc, ?_, h0, fun m hm => ?_⟩
            · rw [List.takeWhile_cons_of_pos hrun]; simp
            · obtain ⟨h2, h3⟩ := take_all _ m hm
              cases m with
              | text t => exact .inr ⟨t, rfl, ht t h3⟩
              | expressionTag t => exact .inl ⟨t, rfl, hf _ h3 rfl⟩
              | _ => simp [isRun] at h2
          · have hsub : ∀ m ∈ (nd :: rest).dropWhile isRun, m ∈ nd :: rest := fun m hm =>
              (List.dropWhile_sublist _).subset hm
            exact ihR _ _ _ _ _ _ (fun m hm => hf m (hsub m hm)) (fun t h => ht t (hsub _ h)) hs h1 s' hs'
        · rename_i hrun
          obtain ⟨a, h1, he⟩ := E.bind_ok he
          obtain ⟨tl, h2, he⟩ := E.bind_ok he
          cases E.pure_ok he
          intro s hs'
          rw [txtL_append, txtL_pre] at hs'
          rcases List.mem_append.mp hs' with hs' | hs'
          · refine ihN _ _ _ _ _ (hf nd List.mem_cons_self ?_) hs h1 s hs'
            cases nd <;> first | rfl | (simp [isRun] at hrun)
          · exact ihR _ _ _ _ _ _ (fragOK_tail hf) (fun t h => ht t (List.mem_cons_of_mem _ h)) hs h2 s hs'
    · have hparts : ∀ (ps : List (Part V)) (ts : List (T V Unit)), plan cfg f fns sc nd = .ok ps →
          evParts (evFrag cfg n) ps = .ok ts → ∀ s ∈ txtL (ts ++ [marker cfg]), TextOfRun cfg (sources cfg root) s := by
        intro ps ts h1 h2 s hs'
        obtain ⟨_, hq⟩ := plan_ok cfg hn hs h1
        rw [txtL_append] at hs'
        simp only [marker, txtL, txtT, List.append_nil] at hs'
        exact parts_txt cfg (evFrag cfg n) ps ts
          (fun q hm t ht => ihF q t (partBody_all cfg hn (hq q hm).1) (hq q hm).2 ht) h2 s hs'
      simp only [evNode] at he
      split at he
      · cases E.pure_ok he; intro s hs; simp [txtL, txtT] at hs
      · rename_i e
        have hkids := all_child hn (.element e)
        split at he
        · obtain ⟨items, _, he⟩ := E.bind_ok he
          obtain ⟨kids, h2, he⟩ := E.bind_ok he
          cases E.pure_ok he
          simpa [txtL, txtT] using ihF _ _ hkids hs h2
        · obtain ⟨v, _, he⟩ := E.bind_ok he
          split at he
          · split at he
            · cases he
            · obtain ⟨items, _, he⟩ := E.bind_ok he
              obtain ⟨kids, h3, he⟩ := E.bind_ok he
              cases E.pure_ok he
              simpa [txtL, txtT, marker] using ihF _ _ hkids hs h3
          · cases E.pure_ok he; intro s hs; simp [txtL, txtT, marker] at hs
        · obtain ⟨ps, h1, he⟩ := E.bind_ok he
          obtain ⟨ts', h2, he⟩ := E.bind_ok he
          cases E.pure_ok he
          exact hparts ps ts' h1 h2
      · obtain ⟨ps, h1, he⟩ := E.bind_ok he
        obtain ⟨ts', h2, he⟩ := E.bind_ok he
        cases E.pure_ok he
        exact hparts ps ts' h1 h2

mutual
theorem kindsT_txt {P : Type} : ∀ (t : T V P) (s : String), NewKind.text s ∈ kindsT t → s ∈ txtT t
  | .text _ _ s', s, h => by simpa [kindsT, txtT] using h
  | .comment _ _ m _, s, h => by cases m <;> simp [kindsT] at h
  | .elem _ _ n as cs, s, h => by
    simp only [kindsT, List.mem_cons, reduceCtorEq, false_or] at h
    exact kindsL_txt cs s h
theorem kindsL_txt {P : Type} : ∀ (ts : List (T V P)) (s : String), NewKind.text s ∈ kindsL ts → s ∈ txtL ts
  | [], s, h => by simp [kindsL] at h
  | t :: ts, s, h => by
    simp only [kindsL, List.mem_append] at h
    simp only [txtL, List.mem_append]
    exact h.imp (kindsT_txt t s) (kindsL_txt ts s)
end

theorem kinds_erase : ∀ (ts : List (T V Nat)), kindsL (eraseL ts) = kindsL ts := go
where
  goT : ∀ (t : T V Nat), kindsT (erase t) = kindsT t
    | .text _ _ _ => rfl
    | .comment _ _ _ _ => rfl
    | .elem _ _ n as cs => by simp [erase, kindsT, go cs]
  go : ∀ (ts : List (T V Nat)), kindsL (eraseL ts) = kindsL ts
    | [] => rfl
    | t :: ts => by simp [eraseL, kindsL, goT t, go ts]

/-- **No text is a marker** (renderer.tree.markers): every text that an update creates is the text of a run
    of the markup, that is of at least one text or expression tag; so an empty text is created only where
    the markup has an expression tag, never to mark a position. -/
theorem text_of_run {n : Nat} {root : List Node} {sc : EScope V} {ts : List (T V Unit)}
    (hsc : ∀ q ∈ sc, ∃ v, q.2 = EBind.val v) (he : evRoot cfg n root sc = .ok ts)
    {st : Store Nat V} {p len : Nat} {r : Rec Nat V} {pre : List Nat} {lay : List (T V Nat)}
    (h : Mounted cfg st p r pre lay len) {s : String}
    (hc : NewKind.text s ∈ made (updL cfg p lay ts len).calls) : TextOfRun cfg (sources cfg root) s := by
  rw [made_updL cfg ts p lay len h.nodup h.below] at hc
  have h1 := (newL_sub len _).subset hc
  rw [← kinds_erase, erase_updL] at h1
  exact (ev_txt cfg root n).1 ⟨.br 0, {}, .rootLike, sc, root⟩ ts
    (fun m hm => ⟨root, List.mem_cons_self, .mem hm⟩)
    (fun q hq => by obtain ⟨v, h⟩ := hsc q hq; rw [h]; exact .val v) he s (kindsL_txt ts s h1)

end SvelteElements.Pkg22CustomRenderers03
