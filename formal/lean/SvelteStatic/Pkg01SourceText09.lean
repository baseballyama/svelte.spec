/-
  Annex D.3 (SvelteStatic), package 01-source-text-09: the attributes of `<svelte:options>`
  (sec-svelte-options-early-errors, sec-staticoptionvalue, sec-svelteoptionsrecord).

  * `optionsRecord` is SvelteOptionsRecord: it reads the items of the start tag in source order,
    then the content, and stops at the first error. The subcommand `pkg-01-source-text-09` runs it.
  * `ItemError` says, without reference to the algorithms, which items have which error: one
    constructor for each rule of sec-svelte-options-early-errors.
  * `check_order` (options.element.check-order) relates the two: the error of the element is that of
    the first item with an error, and the content is looked at only if no item has one.
  * `mem_checkOptionsElement_iff` relates `ItemError` to `Ctx.checkOptionsElement`, the rules of
    `check`, which list the errors of all items.
-/
import SvelteStatic.CodesRules
import SvelteStatic.Pkg01SourceText09Clean

namespace SvelteStatic.Pkg01SourceText09

open SvelteCore

/-! ## StaticOptionValue -/

/-- StaticOptionValue(attribute) (sec-staticoptionvalue) as a relation between the value of an
    attribute and a literal: steps 1 and 3 (**true**), 6 (the text), 7 (the literal), and 4 and 8
    (**null**). -/
inductive StaticValue (syn : JsSyntax) : AttrValue → JsLiteral → Prop
  | noValue : StaticValue syn .boolean (.boolean true)
  | empty {v} : v.chunkList = [] → StaticValue syn v (.boolean true)
  | text {v raw data sp} : v.chunkList = [.text raw data sp] → StaticValue syn v (.string data)
  | literal {v e sp l} : v.chunkList = [.expression e sp] → syn.bareShape e = .literal l →
      StaticValue syn v l
  | notLiteral {v e sp} : v.chunkList = [.expression e sp] → (∀ l, syn.bareShape e ≠ .literal l) →
      StaticValue syn v .null
  | several {v} : 1 < v.chunkList.length → StaticValue syn v .null

/-- How `Ctx.staticOptionValue` writes the literals; it separates the value **null** of a literal
    `null` from the **null** of a value that is not static. -/
def Shows : JsLiteral → Ctx.OptionValue → Prop
  | .string s, o => o = .str s
  | .boolean b, o => o = .bool b
  | .null, o => o = .nullLit ∨ o = .none
  | _, o => o = .other

/-- StaticOptionValue is defined for every value of an attribute, and `Ctx.staticOptionValue`
    computes it (sec-staticoptionvalue). -/
theorem staticValue_exists (x : Ctx) (v : AttrValue) :
    ∃ l, StaticValue x.syn v l ∧ Shows l (x.staticOptionValue v) := by
  unfold Ctx.staticOptionValue
  split
  · rename_i h; exact ⟨_, .empty h, rfl⟩
  · rename_i h; exact ⟨_, .text h, rfl⟩
  · rename_i e sp h
    split
    · rename_i hs; exact ⟨_, .literal h hs, rfl⟩
    · rename_i hs; exact ⟨_, .literal h hs, rfl⟩
    · rename_i hs; exact ⟨_, .literal h hs, .inl rfl⟩
    · rename_i l h1 h2 h3 hs
      refine ⟨l, .literal h hs, ?_⟩
      cases l with
      | string s => exact absurd rfl (h1 s)
      | boolean b => exact absurd rfl (h2 b)
      | null => exact absurd rfl h3
      | _ => rfl
    · rename_i hs; exact ⟨_, .notLiteral h hs, .inr rfl⟩
  · rename_i h1 h2 h3
    refine ⟨_, .several ?_, .inr rfl⟩
    match h : v.chunkList with
    | [] => exact absurd h h1
    | [.text r d s] => exact absurd h (h2 _ _ _)
    | [.expression e s] => exact absurd h (h3 _ _)
    | _ :: _ :: _ => simp

/-- An attribute has one StaticOptionValue (sec-staticoptionvalue). -/
theorem staticValue_unique {syn : JsSyntax} {v : AttrValue} {l l' : JsLiteral}
    (h : StaticValue syn v l) (h' : StaticValue syn v l') : l = l' := by
  cases h <;> cases h' <;> simp_all [AttrValue.chunkList]

/-- What a property of StaticOptionValue says about `Ctx.staticOptionValue`. -/
theorem staticValue_iff (x : Ctx) (v : AttrValue) (P : JsLiteral → Prop) :
    (∃ l, StaticValue x.syn v l ∧ P l) ↔ ∃ l, Shows l (x.staticOptionValue v) ∧
      StaticValue x.syn v l ∧ P l := by
  obtain ⟨l, h1, h2⟩ := staticValue_exists x v
  constructor
  · rintro ⟨l', h, hp⟩
    cases staticValue_unique h1 h
    exact ⟨l, h2, h1, hp⟩
  · rintro ⟨l', _, h, hp⟩; exact ⟨l', h, hp⟩

/-! ## The errors of one item of the start tag -/

/-- The nine names of options.element.unknown-attribute. -/
def optionNames : List String :=
  ["runes", "namespace", "css", "customElement", "customRenderer", "immutable", "accessors",
    "preserveWhitespace", "tag"]

/-- The four attributes whose value is a Boolean (options.element.boolean). -/
def booleanNames : List String := ["runes", "immutable", "accessors", "preserveWhitespace"]

/-- The five values of options.element.namespace-value. -/
def namespaceValues : List String :=
  ["html", "svg", "mathml", "http://www.w3.org/2000/svg", "http://www.w3.org/1998/Math/MathML"]

/-- The accepted values of `customRenderer` (options.element.custom-renderer-value): a single text,
    or a single expression tag whose expression is a string literal or `null`, with the value that
    they give. A boolean attribute has none. -/
inductive RendererValue (syn : JsSyntax) : AttrValue → Option String → Prop
  | text {v raw data sp} : v.chunkList = [.text raw data sp] → RendererValue syn v (some data)
  | string {v e sp s} : v.chunkList = [.expression e sp] → syn.bareShape e = .literal (.string s) →
      RendererValue syn v (some s)
  | null {v e sp} : v.chunkList = [.expression e sp] → syn.bareShape e = .literal .null →
      RendererValue syn v none

/-- The source position of an item of a start tag, where its error is reported. -/
def itemSpan : AttrItem → Span
  | .attribute a => a.span
  | .spread _ sp => sp
  | .directive d => d.span
  | .attach _ sp => sp

/-- `ItemError y it k`: the item `it` of the start tag of `<svelte:options>` has the error `k`
    (sec-svelte-options-early-errors; for the value of `customElement`, the error of
    ReadCustomElementOption, sec-readcustomelementoption). -/
inductive ItemError (y : XCtx) : AttrItem → AnyCode → Prop
  /-- options.element.attribute-kind -/
  | directive (d : Directive) : ItemError y (.directive d) (.base .svelte_options_invalid_attribute)
  /-- options.element.attribute-kind -/
  | spread (e : Js) (sp : Span) : ItemError y (.spread e sp) (.base .svelte_options_invalid_attribute)
  /-- options.element.attribute-kind -/
  | attach (e : Js) (sp : Span) : ItemError y (.attach e sp) (.base .svelte_options_invalid_attribute)
  /-- options.element.unknown-attribute -/
  | unknown {a : Attribute} : a.name ∉ optionNames →
      ItemError y (.attribute a) (.base .svelte_options_unknown_attribute)
  /-- options.element.tag -/
  | tag {a : Attribute} : a.name = "tag" →
      ItemError y (.attribute a) (.base .svelte_options_deprecated_tag)
  /-- options.element.boolean -/
  | boolean {a : Attribute} {l : JsLiteral} : a.name ∈ booleanNames → StaticValue y.x.syn a.value l →
      (∀ b, l ≠ .boolean b) → ItemError y (.attribute a) (.base .svelte_options_invalid_attribute_value)
  /-- options.element.namespace-value -/
  | namespace {a : Attribute} {l : JsLiteral} : a.name = "namespace" → StaticValue y.x.syn a.value l →
      (∀ s ∈ namespaceValues, l ≠ .string s) →
      ItemError y (.attribute a) (.base .svelte_options_invalid_attribute_value)
  /-- options.element.css-value -/
  | css {a : Attribute} {l : JsLiteral} : a.name = "css" → StaticValue y.x.syn a.value l →
      l ≠ .string "injected" → ItemError y (.attribute a) (.base .svelte_options_invalid_attribute_value)
  /-- options.element.custom-renderer-value -/
  | renderer {a : Attribute} : a.name = "customRenderer" → (∀ r, ¬RendererValue y.x.syn a.value r) →
      ItemError y (.attribute a) (.base .svelte_options_invalid_attribute_value)
  /-- sec-svelte-options-custom-element -/
  | element {a : Attribute} {k : XCode} : a.name = "customElement" → y.readCustomElement a = .error k →
      ItemError y (.attribute a) (.ext k)

/-- An item has at most one error: the kind, the name and the value of an item exclude each other
    (options.element.check-order, "its kind, then its name, then its value"). -/
theorem itemError_unique {y : XCtx} {it : AttrItem} {k k' : AnyCode}
    (h : ItemError y it k) (h' : ItemError y it k') : k = k' := by
  cases h <;> cases h' <;> simp_all [optionNames, booleanNames]

/-! ## SvelteOptionsRecord -/

/-- The options record of a component (sec-svelteoptionsrecord): a field is `none` when it is absent.
    `customElement` is what ReadCustomElementOption returns, and is present exactly when
    [[HasCustomElement]] is true. -/
structure Record where
  runes : Option Bool := none
  immutable : Option Bool := none
  accessors : Option Bool := none
  preserveWhitespace : Option Bool := none
  namespace_ : Option String := none
  css : Option String := none
  customElement : Option (Option (List JsProperty)) := none
  customRenderer : Option (Option String) := none

/-- A Boolean value of an option, or the error at `a` (sec-svelteoptionsrecord step 2.c). -/
def booleanOption (x : Ctx) (a : Attribute) (set : Bool → Record) : Except XDiagnostic Record :=
  match x.staticOptionValue a.value with
  | .bool b => .ok (set b)
  | _ => .error ⟨.base .svelte_options_invalid_attribute_value, a.span⟩

/-- The namespace that a String names (sec-svelteoptionsrecord steps 2.d.i to 2.d.iii):
    [[Namespace]], or nothing for a String that is not allowed. -/
def namespaceOf (s : String) : Option String :=
  if s = "http://www.w3.org/2000/svg" then some "svg"
  else if s = "http://www.w3.org/1998/Math/MathML" then some "mathml"
  else if s = "html" ∨ s = "svg" ∨ s = "mathml" then some s
  else none

/-- The allowed Strings are the five of options.element.namespace-value. -/
theorem namespaceOf_none_iff (s : String) : namespaceOf s = none ↔ s ∉ namespaceValues := by
  unfold namespaceOf namespaceValues
  by_cases h1 : s = "http://www.w3.org/2000/svg"
  · simp [h1]
  by_cases h2 : s = "http://www.w3.org/1998/Math/MathML"
  · simp [h2]
  by_cases h3 : s = "html" ∨ s = "svg" ∨ s = "mathml"
  · rcases h3 with h | h | h <;> simp [h]
  · rw [not_or, not_or] at h3; simp [h1, h2, h3]

/-- Step 2 of SvelteOptionsRecord for one item (sec-svelteoptionsrecord): the record with its field
    set, or the error. -/
def readItem (y : XCtx) (r : Record) : AttrItem → Except XDiagnostic Record
  | .attribute a =>
    let invalid : Except XDiagnostic Record :=
      .error ⟨.base .svelte_options_invalid_attribute_value, a.span⟩
    if a.name = "runes" then booleanOption y.x a (fun b => { r with runes := some b })
    else if a.name = "immutable" then booleanOption y.x a (fun b => { r with immutable := some b })
    else if a.name = "accessors" then booleanOption y.x a (fun b => { r with accessors := some b })
    else if a.name = "preserveWhitespace" then
      booleanOption y.x a (fun b => { r with preserveWhitespace := some b })
    else if a.name = "namespace" then
      match y.x.staticOptionValue a.value with
      | .str s => match namespaceOf s with
        | some n => .ok { r with namespace_ := some n }
        | none => invalid
      | _ => invalid
    else if a.name = "css" then
      match y.x.staticOptionValue a.value with
      | .str s => if s = "injected" then .ok { r with css := some s } else invalid
      | _ => invalid
    else if a.name = "customElement" then
      match y.readCustomElement a with
      | .ok cfg => .ok { r with customElement := some cfg }
      | .error k => .error ⟨.ext k, a.span⟩
    else if a.name = "customRenderer" then
      match a.value.chunkList with
      | [.text _ s _] => .ok { r with customRenderer := some (some s) }
      | [.expression e _] => match y.x.syn.bareShape e with
        | .literal (.string s) => .ok { r with customRenderer := some (some s) }
        | .literal .null => .ok { r with customRenderer := some none }
        | _ => invalid
      | _ => invalid
    else if a.name = "tag" then .error ⟨.base .svelte_options_deprecated_tag, a.span⟩
    else .error ⟨.base .svelte_options_unknown_attribute, a.span⟩
  | .spread _ sp | .attach _ sp => .error ⟨.base .svelte_options_invalid_attribute, sp⟩
  | .directive d => .error ⟨.base .svelte_options_invalid_attribute, d.span⟩

/-- Step 2 of SvelteOptionsRecord: the items in source order, up to the first error
    (sec-svelteoptionsrecord, options.element.check-order). -/
def readItems (y : XCtx) : Record → List AttrItem → Except XDiagnostic Record
  | r, [] => .ok r
  | r, it :: its => match readItem y r it with
    | .ok r' => readItems y r' its
    | .error d => .error d

/-- **SvelteOptionsRecord(element)** (sec-svelteoptionsrecord): the attributes, then the content. -/
def optionsRecord (y : XCtx) (e : Element) : Except XDiagnostic Record :=
  match readItems y {} e.attributes with
  | .error d => .error d
  | .ok r => if e.children.isEmpty then .ok r
    else .error ⟨.base .svelte_meta_invalid_content, e.span⟩

/-! ## The first error -/

theorem shows_bool {l : JsLiteral} {b : Bool} (h : Shows l (.bool b)) : l = .boolean b := by
  cases l <;> simp_all [Shows]

theorem shows_str {l : JsLiteral} {s : String} (h : Shows l (.str s)) : l = .string s := by
  cases l <;> simp_all [Shows]

/-- The Boolean options: an error exactly when StaticOptionValue is not a Boolean
    (options.element.boolean). -/
theorem not_bool_iff (x : Ctx) (v : AttrValue) :
    (∃ l, StaticValue x.syn v l ∧ ∀ b, l ≠ .boolean b) ↔ ∀ b, x.staticOptionValue v ≠ .bool b := by
  obtain ⟨l, h1, h2⟩ := staticValue_exists x v
  constructor
  · rintro ⟨l', h, hl⟩ b hb
    cases staticValue_unique h1 h
    rw [hb] at h2
    exact hl b (shows_bool h2)
  · intro h
    refine ⟨l, h1, ?_⟩
    rintro b rfl
    exact h b h2

/-- The options with a String value: an error exactly when StaticOptionValue is none of the given
    Strings (options.element.namespace-value, options.element.css-value). -/
theorem not_str_iff (x : Ctx) (v : AttrValue) (ss : List String) :
    (∃ l, StaticValue x.syn v l ∧ ∀ s ∈ ss, l ≠ .string s) ↔
      ∀ s ∈ ss, x.staticOptionValue v ≠ .str s := by
  obtain ⟨l, h1, h2⟩ := staticValue_exists x v
  constructor
  · rintro ⟨l', h, hl⟩ s hs hb
    cases staticValue_unique h1 h
    rw [hb] at h2
    exact hl s hs (shows_str h2)
  · intro h
    refine ⟨l, h1, ?_⟩
    rintro s hs rfl
    exact h s hs h2

theorem booleanOption_ok (x : Ctx) (a : Attribute) (set : Bool → Record) :
    (∃ r, booleanOption x a set = .ok r) ↔
      ¬∃ l, StaticValue x.syn a.value l ∧ ∀ b, l ≠ .boolean b := by
  rw [not_bool_iff]
  unfold booleanOption
  split
  · rename_i b hb
    simp only [Except.ok.injEq, exists_eq', true_iff]
    exact fun h => h b hb
  · rename_i h
    simp only [reduceCtorEq, exists_false, false_iff, Classical.not_not]
    exact h

theorem booleanOption_error {x : Ctx} {a : Attribute} {set : Bool → Record} {d : XDiagnostic}
    (h : booleanOption x a set = .error d) :
    d = ⟨.base .svelte_options_invalid_attribute_value, a.span⟩ ∧
      ∃ l, StaticValue x.syn a.value l ∧ ∀ b, l ≠ .boolean b := by
  refine ⟨?_, ?_⟩
  · unfold booleanOption at h; split at h <;> cases h; rfl
  · apply Classical.byContradiction
    intro hn
    obtain ⟨r, hr⟩ := (booleanOption_ok x a set).mpr hn
    rw [hr] at h; cases h

/-- What `readItem_error_iff` says about a result `v` of step 2 for the item `it`. -/
abbrev Agrees (y : XCtx) (it : AttrItem) (v : Except XDiagnostic Record) : Prop :=
  (∀ d, v = .error d → ∃ k, ItemError y it k ∧ d = ⟨k, itemSpan it⟩) ∧
    ∀ r', v = .ok r' → ∀ k, ¬ItemError y it k

theorem ite_cases {α : Type} (P : α → Prop) {c : Prop} [Decidable c] {a b : α} (h1 : c → P a)
    (h2 : ¬c → P b) : P (if c then a else b) := by
  split
  · rename_i h; exact h1 h
  · rename_i h; exact h2 h

/-- **One item** (options.element.attribute-kind, options.element.unknown-attribute,
    options.element.tag, options.element.boolean, options.element.namespace-value,
    options.element.css-value, options.element.custom-renderer-value): whatever the record is so
    far, step 2 of SvelteOptionsRecord throws exactly the error that the rules give the item, at the
    item. -/
theorem readItem_error_iff (y : XCtx) (r : Record) (it : AttrItem) (d : XDiagnostic) :
    readItem y r it = .error d ↔ ∃ k, ItemError y it k ∧ d = ⟨k, itemSpan it⟩ := by
  have key : Agrees y it (readItem y r it) := by
    cases it with
    | spread e sp => exact ⟨fun d h => by cases h; exact ⟨_, .spread e sp, rfl⟩, fun _ h => by cases h⟩
    | attach e sp => exact ⟨fun d h => by cases h; exact ⟨_, .attach e sp, rfl⟩, fun _ h => by cases h⟩
    | directive e => exact ⟨fun d h => by cases h; exact ⟨_, .directive e, rfl⟩, fun _ h => by cases h⟩
    | «attribute» a =>
      have bool : ∀ {set : Bool → Record}, a.name ∈ booleanNames →
          Agrees y (.attribute a) (booleanOption y.x a set) := by
        intro set hn
        refine ⟨fun d h => ?_, fun r' h k hk => ?_⟩
        · obtain ⟨rfl, l, h1, h2⟩ := booleanOption_error h
          exact ⟨_, .boolean hn h1 h2, rfl⟩
        · have hno := (booleanOption_ok y.x a set).mp ⟨r', h⟩
          cases hk with
          | boolean _ h1 h2 => exact hno ⟨_, h1, h2⟩
          | unknown h1 => exact h1 (by simp only [booleanNames, List.mem_cons, List.not_mem_nil, or_false] at hn; rcases hn with h | h | h | h <;> simp [h, optionNames])
          | tag h1 => simp [h1, booleanNames] at hn
          | «namespace» h1 => simp [h1, booleanNames] at hn
          | css h1 => simp [h1, booleanNames] at hn
          | renderer h1 => simp [h1, booleanNames] at hn
          | element h1 => simp [h1, booleanNames] at hn
      unfold readItem
      dsimp only
      refine ite_cases (Agrees y (.attribute a)) (fun hn => ?_) (fun _ => ?_)
      · exact bool (by simp [hn, booleanNames])
      refine ite_cases (Agrees y (.attribute a)) (fun hn => ?_) (fun _ => ?_)
      · exact bool (by simp [hn, booleanNames])
      refine ite_cases (Agrees y (.attribute a)) (fun hn => ?_) (fun _ => ?_)
      · exact bool (by simp [hn, booleanNames])
      refine ite_cases (Agrees y (.attribute a)) (fun hn => ?_) (fun _ => ?_)
      · exact bool (by simp [hn, booleanNames])
      refine ite_cases (Agrees y (.attribute a)) (fun hn => ?_) (fun _ => ?_)
      · have bad : (∀ s ∈ namespaceValues, y.x.staticOptionValue a.value ≠ .str s) →
            ItemError y (.attribute a) (.base .svelte_options_invalid_attribute_value) := fun h => by
          obtain ⟨l, h1, h2⟩ := (not_str_iff y.x a.value namespaceValues).mpr h
          exact .namespace hn h1 h2
        have good : ∀ s ∈ namespaceValues, y.x.staticOptionValue a.value = .str s →
            ∀ k, ¬ItemError y (.attribute a) k := by
          intro s hs he k hk
          cases hk with
          | «namespace» _ h1 h2 => exact (not_str_iff y.x a.value _).mp ⟨_, h1, h2⟩ s hs he
          | unknown h1 => exact h1 (by simp [hn, optionNames])
          | boolean h1 => simp [hn, booleanNames] at h1
          | tag h1 | css h1 | renderer h1 | element h1 => rw [hn] at h1; simp at h1
        split
        · rename_i s he
          split
          · rename_i n hs
            have hm : s ∈ namespaceValues := Classical.byContradiction fun h => by
              rw [(namespaceOf_none_iff s).mpr h] at hs; cases hs
            exact ⟨fun d h => (by cases h), fun _ _ => good s hm he⟩
          · rename_i hs
            have no : ∀ s ∈ namespaceValues, y.x.staticOptionValue a.value ≠ .str s := by
              intro s' hs' he'
              rw [he] at he'; cases he'
              exact (namespaceOf_none_iff s).mp hs hs'
            exact ⟨fun d h => by cases h; exact ⟨_, bad no, rfl⟩, fun _ h => by cases h⟩
        · rename_i h1
          exact ⟨fun d h => by cases h; exact ⟨_, bad (fun s _ h => h1 s h), rfl⟩, fun _ h => by cases h⟩
      refine ite_cases (Agrees y (.attribute a)) (fun hn => ?_) (fun _ => ?_)
      · have bad : y.x.staticOptionValue a.value ≠ .str "injected" →
            ItemError y (.attribute a) (.base .svelte_options_invalid_attribute_value) := fun h => by
          obtain ⟨l, h1, h2⟩ := (not_str_iff y.x a.value ["injected"]).mpr (by simpa using h)
          exact .css hn h1 (h2 _ (by simp))
        split
        · rename_i s he
          split
          · rename_i hs
            refine ⟨fun d h => (by cases h), fun _ _ k hk => ?_⟩
            cases hk with
            | css _ h1 h2 =>
              exact (not_str_iff y.x a.value ["injected"]).mp ⟨_, h1, by simpa using h2⟩ s (by simp [hs]) he
            | unknown h1 => exact h1 (by simp [hn, optionNames])
            | boolean h1 => simp [hn, booleanNames] at h1
            | tag h1 | «namespace» h1 | renderer h1 | element h1 => rw [hn] at h1; simp at h1
          · rename_i hs
            exact ⟨fun d h => by cases h; exact ⟨_, bad (fun h => by rw [he] at h; cases h; exact hs rfl), rfl⟩,
              fun _ h => by cases h⟩
        · rename_i h1
          exact ⟨fun d h => by cases h; exact ⟨_, bad (h1 _), rfl⟩, fun _ h => by cases h⟩
      refine ite_cases (Agrees y (.attribute a)) (fun hn => ?_) (fun _ => ?_)
      · split
        · rename_i cfg he
          refine ⟨fun d h => (by cases h), fun _ _ k hk => ?_⟩
          cases hk with
          | element _ h1 => rw [he] at h1; cases h1
          | unknown h1 => exact h1 (by simp [hn, optionNames])
          | boolean h1 => simp [hn, booleanNames] at h1
          | tag h1 | «namespace» h1 | renderer h1 | css h1 => rw [hn] at h1; simp at h1
        · rename_i k he
          exact ⟨fun d h => by cases h; exact ⟨_, .element hn he, rfl⟩, fun _ h => by cases h⟩
      refine ite_cases (Agrees y (.attribute a)) (fun hn => ?_) (fun _ => ?_)
      · have good : ∀ {v}, RendererValue y.x.syn a.value v → ∀ k, ¬ItemError y (.attribute a) k := by
          intro v hv k hk
          cases hk with
          | renderer _ h1 => exact h1 _ hv
          | unknown h1 => exact h1 (by simp [hn, optionNames])
          | boolean h1 => simp [hn, booleanNames] at h1
          | tag h1 | «namespace» h1 | element h1 | css h1 => rw [hn] at h1; simp at h1
        split
        · rename_i hc; exact ⟨fun d h => (by cases h), fun _ _ => good (.text hc)⟩
        · rename_i hc
          split
          · rename_i hs; exact ⟨fun d h => (by cases h), fun _ _ => good (.string hc hs)⟩
          · rename_i hs; exact ⟨fun d h => (by cases h), fun _ _ => good (.null hc hs)⟩
          · rename_i h1 h2
            have bad : ∀ v, ¬RendererValue y.x.syn a.value v := by
              intro v hv
              cases hv with
              | text h => rw [hc] at h; cases h
              | string h hs => rw [hc] at h; cases h; exact h1 _ hs
              | null h hs => rw [hc] at h; cases h; exact h2 hs
            exact ⟨fun d h => by cases h; exact ⟨_, .renderer hn bad, rfl⟩, fun _ h => by cases h⟩
        · rename_i h1 h2
          have bad : ∀ v, ¬RendererValue y.x.syn a.value v := by
            intro v hv
            cases hv with
            | text h => exact h1 _ _ _ h
            | string h => exact h2 _ _ h
            | null h => exact h2 _ _ h
          exact ⟨fun d h => by cases h; exact ⟨_, .renderer hn bad, rfl⟩, fun _ h => by cases h⟩
      refine ite_cases (Agrees y (.attribute a)) (fun hn => ?_) (fun _ => ?_)
      · exact ⟨fun d h => by cases h; exact ⟨_, .tag hn, rfl⟩, fun _ h => by cases h⟩
      have bad : a.name ∉ optionNames := by simp_all [optionNames]
      exact ⟨fun d h => by cases h; exact ⟨_, .unknown bad, rfl⟩, fun _ h => by cases h⟩
  constructor
  · exact key.1 d
  · rintro ⟨k, hk, rfl⟩
    cases h : readItem y r it with
    | ok r' => exact absurd hk (key.2 r' h k)
    | error d =>
      obtain ⟨k', hk', rfl⟩ := key.1 d h
      rw [itemError_unique hk hk']

/-- The items up to the first error (options.element.check-order). -/
theorem readItems_error_iff (y : XCtx) (d : XDiagnostic) : ∀ (its : List AttrItem) (r : Record),
    readItems y r its = .error d ↔ ∃ pre it post k, its = pre ++ it :: post ∧
      (∀ i ∈ pre, ∀ k, ¬ItemError y i k) ∧ ItemError y it k ∧ d = ⟨k, itemSpan it⟩
  | [], r => by simp [readItems]
  | it :: its, r => by
    unfold readItems
    cases h : readItem y r it with
    | error d' =>
      obtain ⟨k, hk, rfl⟩ := (readItem_error_iff y r it d').mp h
      dsimp only
      constructor
      · intro he; cases he
        exact ⟨[], it, its, k, rfl, by simp, hk, rfl⟩
      · rintro ⟨pre, it', post, k', hs, hp, hk', rfl⟩
        cases pre with
        | nil => cases hs; rw [itemError_unique hk hk']
        | cons p pre => cases hs; exact absurd hk (hp _ List.mem_cons_self k)
    | ok r' =>
      have hno : ∀ k, ¬ItemError y it k := fun k hk => by
        rw [(readItem_error_iff y r it _).mpr ⟨k, hk, rfl⟩] at h; cases h
      dsimp only
      rw [readItems_error_iff y d its r']
      constructor
      · rintro ⟨pre, it', post, k, rfl, hp, hk, hd⟩
        refine ⟨it :: pre, it', post, k, rfl, ?_, hk, hd⟩
        intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · exact hno
        · exact hp i hi
      · rintro ⟨pre, it', post, k, hs, hp, hk, hd⟩
        cases pre with
        | nil => cases hs; exact absurd hk (hno k)
        | cons p pre =>
          cases hs
          exact ⟨pre, it', post, k, rfl, fun i hi => hp i (List.mem_cons_of_mem _ hi), hk, hd⟩

theorem readItems_ok_iff (y : XCtx) (its : List AttrItem) (r : Record) :
    (∃ r', readItems y r its = .ok r') ↔ ∀ i ∈ its, ∀ k, ¬ItemError y i k := by
  constructor
  · rintro ⟨r', h⟩ i hi k hk
    have : ∀ (l : List AttrItem) (r : Record) (r' : Record), readItems y r l = .ok r' → i ∉ l := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        intro r r' h hm
        unfold readItems at h
        split at h
        · rename_i r1 h1
          rcases List.mem_cons.mp hm with rfl | hm
          · rw [(readItem_error_iff y r i _).mpr ⟨k, hk, rfl⟩] at h1; cases h1
          · exact ih _ _ h hm
        · cases h
    exact this its r r' h hi
  · intro h
    cases he : readItems y r its with
    | ok r' => exact ⟨r', rfl⟩
    | error d =>
      obtain ⟨pre, it, post, k, rfl, -, hk, -⟩ := (readItems_error_iff y d its r).mp he
      exact absurd hk (h it (by simp) k)

/-- **The order of the checks** (options.element.check-order): SvelteOptionsRecord throws `d` exactly
    when `d` is the error of an item before which no item of the start tag has an error, or when
    no item has an error, the element has content, and `d` is `svelte_meta_invalid_content`. So the
    attributes are checked in source order, each completely before the next one, and the content
    after all of them. -/
theorem check_order (y : XCtx) (e : Element) (d : XDiagnostic) :
    optionsRecord y e = .error d ↔
      (∃ pre it post k, e.attributes = pre ++ it :: post ∧ (∀ i ∈ pre, ∀ k, ¬ItemError y i k) ∧
        ItemError y it k ∧ d = ⟨k, itemSpan it⟩) ∨
      ((∀ i ∈ e.attributes, ∀ k, ¬ItemError y i k) ∧ e.children ≠ [] ∧
        d = ⟨.base .svelte_meta_invalid_content, e.span⟩) := by
  unfold optionsRecord
  cases h : readItems y {} e.attributes with
  | error d' =>
    have h1 := (readItems_error_iff y d' e.attributes {}).mp h
    dsimp only
    constructor
    · intro he; cases he; exact .inl h1
    · rintro (h2 | ⟨h2, -⟩)
      · rw [← h, (readItems_error_iff y d e.attributes {}).mpr h2]
      · obtain ⟨r, hr⟩ := (readItems_ok_iff y e.attributes {}).mpr h2
        rw [hr] at h; cases h
  | ok r =>
    have h1 := (readItems_ok_iff y e.attributes {}).mp ⟨r, h⟩
    dsimp only
    constructor
    · intro he
      split at he
      · cases he
      · rename_i hc; cases he; exact .inr ⟨h1, by simpa using hc, rfl⟩
    · rintro (⟨pre, it, post, k, hs, -, hk, -⟩ | ⟨-, hc, rfl⟩)
      · exact absurd hk (h1 it (by rw [hs]; simp) k)
      · rw [ite_eq_right (by simpa using hc)]

/-- The element is accepted exactly when no item has an error and it has no content
    (sec-svelteoptionsrecord). -/
theorem record_ok_iff (y : XCtx) (e : Element) :
    (∃ r, optionsRecord y e = .ok r) ↔
      (∀ i ∈ e.attributes, ∀ k, ¬ItemError y i k) ∧ e.children = [] := by
  rw [← readItems_ok_iff y e.attributes {}]
  unfold optionsRecord
  cases readItems y {} e.attributes with
  | error d => simp
  | ok r => cases hc : e.children <;> simp

/-! ## The rules of `check` -/

/-- The error of an item, read off step 2 of SvelteOptionsRecord. -/
theorem itemError_iff_read (y : XCtx) (it : AttrItem) (k : AnyCode) :
    ItemError y it k ↔ readItem y {} it = .error ⟨k, itemSpan it⟩ := by
  rw [readItem_error_iff]
  constructor
  · exact fun h => ⟨k, h, rfl⟩
  · rintro ⟨k', h, he⟩; cases he; exact h

/-- The rule of `Ctx.invalidOptionValue` for `customRenderer`, by the value alone. -/
def rendererInvalid (syn : JsSyntax) : AttrValue → Bool
  | .boolean => true
  | v => match v.chunkList with
    | [.text ..] => false
    | [.expression e _] =>
      !(match syn.bareShape e with | .literal (.string _) | .literal .null => true | _ => false)
    | _ => true

theorem rendererInvalid_iff (syn : JsSyntax) (v : AttrValue) :
    rendererInvalid syn v = true ↔ ∀ r, ¬RendererValue syn v r := by
  have expr : ∀ (v : AttrValue) (e : Js) (sp : Span), v.chunkList = [.expression e sp] →
      ((!(match syn.bareShape e with | .literal (.string _) | .literal .null => true | _ => false)) = true ↔
        ∀ r, ¬RendererValue syn v r) := by
    intro v e sp hv
    split
    · rename_i s hs
      exact ⟨fun h => (by cases h), fun h => absurd (.string hv hs) (h _)⟩
    · rename_i hs
      exact ⟨fun h => (by cases h), fun h => absurd (.null hv hs) (h _)⟩
    · rename_i h1 h2
      refine ⟨fun _ r hr => ?_, fun _ => rfl⟩
      cases hr with
      | text h => rw [hv] at h; cases h
      | string h hs => rw [hv] at h; cases h; exact h1 _ hs
      | null h hs => rw [hv] at h; cases h; exact h2 hs
  have bad : ∀ (v : AttrValue), (∀ r d s, v.chunkList ≠ [.text r d s]) →
      (∀ e s, v.chunkList ≠ [.expression e s]) → (true = true ↔ ∀ r, ¬RendererValue syn v r) := by
    intro v h1 h2
    refine ⟨fun _ r hr => ?_, fun _ => rfl⟩
    cases hr with
    | text h => exact h1 _ _ _ h
    | string h => exact h2 _ _ h
    | null h => exact h2 _ _ h
  match v with
  | .boolean => exact bad .boolean (fun _ _ _ h => by cases h) (fun _ _ h => by cases h)
  | .expression e sh sp => exact expr _ e sp rfl
  | .chunks q [] => exact bad (.chunks q []) (fun _ _ _ h => by cases h) (fun _ _ h => by cases h)
  | .chunks q [.text r d s] =>
    exact ⟨fun h => (by cases h), fun h => absurd (.text rfl) (h (some d))⟩
  | .chunks q [.expression e sp] => exact expr _ e sp rfl
  | .chunks q (a :: b :: l) =>
    have h : rendererInvalid syn (.chunks q (a :: b :: l)) = true := by cases a <;> rfl
    rw [h]
    exact bad (.chunks q (a :: b :: l)) (fun _ _ _ h => by cases h) (fun _ _ h => by cases h)

/-- `Ctx.invalidOptionValue` decides the four rules for values. -/
theorem invalidOptionValue_iff (y : XCtx) (a : Attribute) :
    y.x.invalidOptionValue a = true ↔
      ItemError y (.attribute a) (.base .svelte_options_invalid_attribute_value) := by
  by_cases hr : a.name = "customRenderer"
  · have h : y.x.invalidOptionValue a = rendererInvalid y.x.syn a.value := by
      unfold Ctx.invalidOptionValue
      simp only [hr]
      rfl
    rw [h, rendererInvalid_iff]
    refine ⟨.renderer hr, fun h => ?_⟩
    cases h with
    | renderer _ h => exact h
    | boolean h => simp [hr, booleanNames] at h
    | «namespace» h | css h => rw [hr] at h; simp at h
  rw [itemError_iff_read]
  by_cases h0 : a.name ∈ optionNames
  · unfold Ctx.invalidOptionValue readItem booleanOption
    simp only [optionNames, List.mem_cons, List.not_mem_nil, or_false] at h0
    rcases h0 with h | h | h | h | h | h | h | h | h
    · simp only [h]
      cases y.x.staticOptionValue a.value <;> simp [itemSpan]
    · simp only [h]
      cases hv : y.x.staticOptionValue a.value with
      | str s =>
        have hm := namespaceOf_none_iff s
        cases hn : namespaceOf s with
        | some n =>
          have : s ∈ namespaceValues := Classical.byContradiction fun h => by
            rw [hm.mpr h] at hn; cases hn
          simp only [namespaceValues] at this
          have hc := List.contains_iff_mem.mpr this
          simp only [hc]; simp [hn]
        | none =>
          have := hm.mp hn
          simpa [namespaceValues, hn, itemSpan] using this
      | _ => simp [itemSpan]
    · simp only [h]
      cases hv : y.x.staticOptionValue a.value with
      | str s =>
        have hb : (Ctx.OptionValue.str s != .str "injected") = !(s == "injected") := rfl
        rw [hb]
        by_cases h1 : s = "injected"
        · subst h1; simp
        · simp [h1, itemSpan]
      | _ => simp [itemSpan]; rfl
    · simp only [h]
      cases hv : y.readCustomElement a <;> simp
    · exact absurd h hr
    · simp only [h]
      cases y.x.staticOptionValue a.value <;> simp [itemSpan]
    · simp only [h]
      cases y.x.staticOptionValue a.value <;> simp [itemSpan]
    · simp only [h]
      cases y.x.staticOptionValue a.value <;> simp [itemSpan]
    · simp [h]
  · unfold Ctx.invalidOptionValue readItem
    simp only [optionNames, List.mem_cons, List.not_mem_nil, or_false, not_or] at h0
    simp [h0]

/-- **`Ctx.checkOptionsElement` gives one of the four codes exactly for the items that have the
    error** (options.element.attribute-kind, options.element.unknown-attribute, options.element.tag,
    options.element.boolean, options.element.namespace-value, options.element.css-value,
    options.element.custom-renderer-value), at the item. -/
theorem mem_checkOptionsElement_iff (y : XCtx) (d : Diagnostic) (hw : watched d.code = true) :
    d ∈ y.x.checkOptionsElement ↔ ∃ e ∈ y.x.c.options, ∃ it ∈ e.attributes,
      ItemError y it (.base d.code) ∧ itemSpan it = d.span := by
  obtain ⟨k, sp⟩ := d
  dsimp only at hw ⊢
  unfold Ctx.checkOptionsElement
  simp only [List.mem_flatMap]
  refine exists_congr fun e => and_congr_right fun _ => exists_congr fun it => and_congr_right fun _ => ?_
  cases it with
  | spread ex s | attach ex s =>
    simp only [List.mem_singleton, diag, Diagnostic.mk.injEq, itemSpan]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨by constructor, rfl⟩
    · rintro ⟨h, rfl⟩; cases h; exact ⟨rfl, rfl⟩
  | directive dr =>
    simp only [List.mem_append, List.mem_singleton, diag, Diagnostic.mk.injEq, itemSpan]
    constructor
    · rintro ((h | h) | ⟨rfl, rfl⟩)
      · split at h
        · simp at h; rw [h.1] at hw; cases hw
        · cases h
      · split at h
        · simp at h; rw [h.1] at hw; cases hw
        · cases h
      · exact ⟨.directive _, rfl⟩
    · rintro ⟨h, rfl⟩; cases h; exact .inr ⟨rfl, rfl⟩
  | «attribute» a =>
    dsimp only [itemSpan]
    have one : ∀ {k' : Code}, ItemError y (.attribute a) (.base k') →
        ((⟨k, sp⟩ : Diagnostic) ∈ [diag k' a.span] ↔
          ItemError y (.attribute a) (.base k) ∧ a.span = sp) := by
      intro k' hk'
      simp only [List.mem_singleton, diag, Diagnostic.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨hk', rfl⟩
      · rintro ⟨h, rfl⟩; cases itemError_unique h hk'; exact ⟨rfl, rfl⟩
    split
    · rename_i h
      exact one (.unknown (by simpa [optionNames] using h))
    · split
      · rename_i h; exact one (.tag (by simpa using h))
      · split
        · rename_i h; exact one ((invalidOptionValue_iff y a).mp h)
        · rename_i h1 h2 h3
          simp only [List.not_mem_nil, false_iff, not_and]
          intro h
          exfalso
          cases h with
          | unknown h => exact h1 (by simpa [optionNames] using h)
          | tag h => exact h2 (by simpa using h)
          | boolean a1 a2 a3 => exact h3 ((invalidOptionValue_iff y a).mpr (.boolean a1 a2 a3))
          | «namespace» a1 a2 a3 => exact h3 ((invalidOptionValue_iff y a).mpr (.namespace a1 a2 a3))
          | css a1 a2 a3 => exact h3 ((invalidOptionValue_iff y a).mpr (.css a1 a2 a3))
          | renderer a1 a2 => exact h3 ((invalidOptionValue_iff y a).mpr (.renderer a1 a2))

end SvelteStatic.Pkg01SourceText09
