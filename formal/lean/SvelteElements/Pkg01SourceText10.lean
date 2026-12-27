/-
  Annex D.12 (SvelteElements), package 01-source-text-10: the values of the `customElement` attribute of
  `<svelte:options>` (sec-svelte-options-custom-element).

  * `TagNameMatch`: the language of TagNameRegExp, and `TagError`: the two errors of
    ValidateCustomElementTagName, both without reference to the algorithms;
  * `ValueError syn v k`: the value `v` has the error `k`, one constructor for each step of
    ReadCustomElementOption that throws;
  * `readCustomElement_error_iff`: `XCtx.readCustomElement`, which the static compile runs, throws
    exactly these errors;
  * `Pkg01SourceText10Reqs.lean` states the requirements for the diagnostics of a whole component.
-/
import SvelteElements.Pkg00Front07Ce

namespace SvelteElements.Pkg01SourceText10

open SvelteCore SvelteStatic
open SvelteElements.Pkg00Front07 (PlainObject ValidPropOption plain_iff validPropOption_iff)

/-! ## The tag names -/

/-- The ranges of code points of the class `C` of TagNameRegExp, as sec-validatecustomelementtagname
    writes them: `a-z`, `0-9`, `_`, `.`, U+00B7, U+00C0 to U+00D6, and so on, and `-`. -/
def nameRanges : List (Nat × Nat) :=
  [(0x61, 0x7A), (0x30, 0x39), (0x5F, 0x5F), (0x2E, 0x2E), (0xB7, 0xB7), (0xC0, 0xD6), (0xD8, 0xF6),
   (0xF8, 0x37D), (0x37F, 0x1FFF), (0x200C, 0x200D), (0x203F, 0x2040), (0x2070, 0x218F),
   (0x2C00, 0x2FEF), (0x3001, 0xD7FF), (0xF900, 0xFDCF), (0xFDF0, 0xFFFD), (0x10000, 0xEFFFF),
   (0x2D, 0x2D)]

/-- The class `C` of TagNameRegExp (sec-validatecustomelementtagname). -/
def NameChar (ch : Char) : Prop := ∃ r ∈ nameRanges, r.1 ≤ ch.toNat ∧ ch.toNat ≤ r.2

/-- `s` is matched in full by TagNameRegExp, `^[a-z]C*-C*$` (sec-validatecustomelementtagname): a
    lower-case ASCII letter, characters of `C`, a hyphen, and characters of `C`. -/
def TagNameMatch (s : String) : Prop :=
  ∃ ch before after, s.toList = ch :: (before ++ '-' :: after) ∧
    (0x61 ≤ ch.toNat ∧ ch.toNat ≤ 0x7A) ∧ (∀ x ∈ before, NameChar x) ∧ ∀ x ∈ after, NameChar x

/-- The reserved tag names (sec-validatecustomelementtagname step 4, options.ce.reserved). -/
def reservedNames : List String :=
  ["annotation-xml", "color-profile", "font-face", "font-face-src", "font-face-uri",
   "font-face-format", "font-face-name", "missing-glyph"]

/-- The errors of ValidateCustomElementTagName for a String. The empty String has none
    (options.ce.empty-tag). -/
inductive TagError (s : String) : XCode → Prop
  /-- step 3, options.ce.tagname -/
  | invalid : s ≠ "" → ¬TagNameMatch s → TagError s .svelte_options_invalid_tagname
  /-- step 4, options.ce.reserved -/
  | reserved : s ∈ reservedNames → TagError s .svelte_options_reserved_tagname

theorem isTagNameChar_iff (ch : Char) : XCtx.isTagNameChar ch = true ↔ NameChar ch := by
  have hc : ∀ d : Char, ch = d ↔ ch.toNat = d.toNat :=
    fun d => ⟨congrArg _, fun h => Char.toNat_inj.mp h⟩
  have hl : ∀ d e : Char, d ≤ e ↔ d.toNat ≤ e.toNat := fun d e => Iff.rfl
  unfold XCtx.isTagNameChar NameChar nameRanges
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, hc, hl, List.mem_cons,
    List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, Char.reduceToNat]
  omega

/-- `XCtx.matchesTagName` decides TagNameRegExp (options.ce.tagname). -/
theorem matchesTagName_iff (s : String) : XCtx.matchesTagName s = true ↔ TagNameMatch s := by
  have hyphen : NameChar '-' := ⟨(0x2D, 0x2D), by decide, by decide⟩
  unfold XCtx.matchesTagName TagNameMatch
  cases s.toList with
  | nil => simp
  | cons ch rest =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, isTagNameChar_iff,
      List.contains_iff_mem, List.cons.injEq]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      obtain ⟨p, q, rfl⟩ := List.append_of_mem h3
      exact ⟨ch, p, q, ⟨rfl, rfl⟩, h1, fun x hx => h2 x (by simp [hx]), fun x hx => h2 x (by simp [hx])⟩
    · rintro ⟨_, p, q, ⟨rfl, rfl⟩, h1, h2, h3⟩
      refine ⟨⟨h1, fun x hx => ?_⟩, by simp⟩
      rcases List.mem_append.mp hx with hx | hx
      · exact h2 x hx
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact hyphen
        · exact h3 x hx

/-- Every reserved name has the form of a tag name, so it never has the other error. -/
theorem reserved_match : ∀ s ∈ reservedNames, s ≠ "" ∧ TagNameMatch s := by
  have h : ∀ s ∈ reservedNames, s ≠ "" ∧ XCtx.matchesTagName s = true := by decide +kernel
  exact fun s hs => ⟨(h s hs).1, (matchesTagName_iff s).mp (h s hs).2⟩

/-- `XCtx.validateTagName` gives exactly the errors of `TagError`
    (sec-validatecustomelementtagname). -/
theorem validateTagName_some_iff (s : String) (k : XCode) :
    XCtx.validateTagName (some s) = some k ↔ TagError s k := by
  have hr : XCtx.reservedTagNames = reservedNames := rfl
  unfold XCtx.validateTagName
  dsimp only
  rw [hr]
  constructor
  · intro h
    split at h
    · cases h
    · rename_i hne
      split at h
      · rename_i hm
        cases h
        exact .invalid (by rintro rfl; exact hne rfl) (fun h => by rw [(matchesTagName_iff s).mpr h] at hm; cases hm)
      · split at h
        · rename_i hc; cases h; exact .reserved (by simpa using hc)
        · cases h
  · intro h
    cases h with
    | invalid hne hm =>
      have hm : XCtx.matchesTagName s = false :=
        Bool.eq_false_iff.mpr (mt (matchesTagName_iff s).mp hm)
      simp [hne, hm]
    | reserved hs =>
      obtain ⟨h1, h2⟩ := reserved_match s hs
      simp [h1, (matchesTagName_iff s).mpr h2, hs]

/-- A tag name is accepted exactly when it is empty (options.ce.empty-tag), or matched by TagNameRegExp
    and not reserved. -/
theorem no_tagError_iff (s : String) :
    (∀ k, ¬TagError s k) ↔ s = "" ∨ TagNameMatch s ∧ s ∉ reservedNames := by
  constructor
  · intro h
    by_cases h1 : s = ""
    · exact .inl h1
    · exact .inr ⟨Classical.byContradiction fun h2 => h _ (.invalid h1 h2), fun h2 => h _ (.reserved h2)⟩
  · rintro (rfl | ⟨h1, h2⟩) k hk
    · cases hk with
      | invalid h => exact h rfl
      | reserved h => exact (reserved_match _ h).1 rfl
    · cases hk with
      | invalid _ h => exact h h1
      | reserved h => exact h2 h

/-! ## The object literals -/

/-- `p` is the property of the object literal with the identifier key `k`: the first one that is
    written (sec-readcustomelementoption steps 9 to 12). -/
def Property (ps : List JsProperty) (k : String) (p : JsProperty) : Prop :=
  ∃ before after, ps = before ++ p :: after ∧ (p.form ≠ .spread ∧ p.key = .name k) ∧
    ∀ q ∈ before, ¬(q.form ≠ .spread ∧ q.key = .name k)

theorem key_beq (x : JsKey) (k : String) : (x == .name k) = true ↔ x = .name k := by
  cases x with
  | name n => rw [JsKey.name.injEq]; exact beq_iff_eq (a := n)
  | _ => exact iff_of_false (fun h => by cases h) (fun h => by cases h)

theorem propNamed_iff (k : String) (p : JsProperty) : ∀ ps : List JsProperty,
    XCtx.propNamed ps k = some p ↔ Property ps k p
  | [] => by simp [XCtx.propNamed, Property]
  | q :: ps => by
    have hq : (q.form != .spread && q.key == .name k) = true ↔ q.form ≠ .spread ∧ q.key = .name k := by
      rw [Bool.and_eq_true]
      exact and_congr (by cases q.form <;> decide) (key_beq _ _)
    have ih := propNamed_iff k p ps
    unfold XCtx.propNamed at ih ⊢
    by_cases h : q.form ≠ .spread ∧ q.key = .name k
    · rw [List.find?_cons_of_pos (l := ps) (p := fun p => p.form != .spread && p.key == .name k) (hq.mpr h)]
      constructor
      · intro he; cases he; exact ⟨[], ps, rfl, h, by simp⟩
      · rintro ⟨pre, post, he, h1, h2⟩
        cases pre with
        | nil => cases he; rfl
        | cons r pre => cases he; exact absurd h (h2 _ List.mem_cons_self)
    · rw [List.find?_cons_of_neg (l := ps) (p := fun p => p.form != .spread && p.key == .name k) (mt hq.mp h), ih]
      constructor
      · rintro ⟨pre, post, rfl, h1, h2⟩
        refine ⟨q :: pre, post, rfl, h1, fun r hr => ?_⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact h
        · exact h2 r hr
      · rintro ⟨pre, post, he, h1, h2⟩
        cases pre with
        | nil => cases he; exact absurd h1 h
        | cons r pre => cases he; exact ⟨pre, post, rfl, h1, fun r hr => h2 r (List.mem_cons_of_mem _ hr)⟩

theorem propNamed_none (ps : List JsProperty) (k : String) :
    XCtx.propNamed ps k = none ↔ ∀ p, ¬Property ps k p := by
  cases h : XCtx.propNamed ps k with
  | none => simp [← propNamed_iff, h]
  | some p => simp only [reduceCtorEq, false_iff]; exact fun hn => hn p ((propNamed_iff k p ps).mp h)

/-- The value of `tag` is accepted (sec-readcustomelementoption step 9): a string literal whose value
    has no `TagError`. The expressions of the properties are those of an ECMAScript tree: without the
    parentheses that enclose them. -/
def TagValue (syn : JsSyntax) (e : Js) : Prop :=
  ∃ s, syn.shape e = .literal (.string s) ∧ ∀ k, ¬TagError s k

/-- The value of `props` is accepted (step 10): an object literal with identifier keys, whose values are
    object literals with identifier keys, whose properties are `type`, `reflect` and `attribute`
    with a literal of the right kind (`ValidPropOption`). -/
def PropsValue (syn : JsSyntax) (e : Js) : Prop :=
  ∃ es, syn.shape e = .object es ∧ PlainObject es ∧
    ∀ p ∈ es, ∃ qs, syn.shape p.value = .object qs ∧ PlainObject qs ∧ ∀ q ∈ qs, ValidPropOption syn q

/-- The value of `shadow` is accepted (step 11): `"open"`, `"none"` or an object literal. -/
def ShadowValue (syn : JsSyntax) (e : Js) : Prop :=
  syn.shape e = .literal (.string "open") ∨ syn.shape e = .literal (.string "none") ∨
    ∃ qs, syn.shape e = .object qs

/-- The errors of an object literal (sec-readcustomelementoption steps 7 to 11), in the order of the
    steps: a step is reached when the ones before it do not throw. -/
inductive ObjectError (syn : JsSyntax) (ps : List JsProperty) : XCode → Prop
  /-- step 7, options.ce.object-shape: a spread element, or a key that is not an identifier name -/
  | shape {p} : p ∈ ps → (p.form = .spread ∨ ∀ n, p.key ≠ .name n) →
      ObjectError syn ps .svelte_options_invalid_customelement
  /-- step 9.a, options.ce.tagname -/
  | tagKind {p} : PlainObject ps → Property ps "tag" p →
      (∀ s, syn.shape p.value ≠ .literal (.string s)) → ObjectError syn ps .svelte_options_invalid_tagname
  /-- step 9.b, options.ce.tagname and options.ce.reserved -/
  | tag {p s k} : PlainObject ps → Property ps "tag" p → syn.shape p.value = .literal (.string s) →
      TagError s k → ObjectError syn ps k
  /-- step 10, options.ce.props -/
  | props {p} : PlainObject ps → (∀ q, Property ps "tag" q → TagValue syn q.value) →
      Property ps "props" p → ¬PropsValue syn p.value →
      ObjectError syn ps .svelte_options_invalid_customelement_props
  /-- step 11, options.ce.shadow -/
  | shadow {p} : PlainObject ps → (∀ q, Property ps "tag" q → TagValue syn q.value) →
      (∀ q, Property ps "props" q → PropsValue syn q.value) → Property ps "shadow" p →
      ¬ShadowValue syn p.value → ObjectError syn ps .svelte_options_invalid_customelement_shadow

/-- The value of the attribute is an expression: its first part is the expression tag of `e`
    (sec-readcustomelementoption steps 2 and 4). -/
def IsExpression (v : AttrValue) (e : Js) : Prop := ∃ sp, v.chunkList.head? = some (.expression e sp)

/-- The errors of the value of a `customElement` attribute (sec-readcustomelementoption). -/
inductive ValueError (syn : JsSyntax) : AttrValue → XCode → Prop
  /-- step 1, options.ce.boolean -/
  | noValue {v} : v = .boolean → ValueError syn v .svelte_options_invalid_customelement
  /-- step 3, options.ce.tagname-text-with-expression: a text with something after it -/
  | mixed {v raw d sp x rest} : v.chunkList = .text raw d sp :: x :: rest →
      ValueError syn v .svelte_options_invalid_tagname
  /-- step 3, options.ce.tagname and options.ce.reserved -/
  | text {v raw d sp k} : v.chunkList = [.text raw d sp] → TagError d k → ValueError syn v k
  /-- step 6, options.ce.non-object -/
  | nonObject {v e} : IsExpression v e → syn.bareShape e ≠ .literal .null →
      (∀ ps, syn.bareShape e ≠ .object ps) → ValueError syn v .svelte_options_invalid_customelement
  /-- steps 7 to 11 -/
  | object {v e ps k} : IsExpression v e → syn.bareShape e = .object ps → ObjectError syn ps k →
      ValueError syn v k

/-! ## The algorithm -/

/-- Step 9 of `XCtx.readCustomElement` (sec-readcustomelementoption). -/
def tagStep (y : XCtx) (ps : List JsProperty) : Option XCode :=
  match XCtx.propNamed ps "tag" with
  | some p => match y.propValueShape p with
    | .literal (.string s) => XCtx.validateTagName (some s)
    | _ => some .svelte_options_invalid_tagname
  | none => none

/-- Step 10 of `XCtx.readCustomElement` (sec-readcustomelementoption). -/
def propsStep (y : XCtx) (ps : List JsProperty) : Bool :=
  match XCtx.propNamed ps "props" with
  | some p => match y.propValueShape p with
    | .object entries => entries.all (fun q =>
        XCtx.plainProp q && match y.propValueShape q with
          | .object qs => qs.all (fun r => XCtx.plainProp r && y.validPropOption r)
          | _ => false)
    | _ => false
  | none => true

/-- Step 11 of `XCtx.readCustomElement` (sec-readcustomelementoption). -/
def shadowStep (y : XCtx) (ps : List JsProperty) : Bool :=
  match XCtx.propNamed ps "shadow" with
  | some p => match y.propValueShape p with
    | .literal (.string "open") | .literal (.string "none") | .object _ => true
    | _ => false
  | none => true

/-- Steps 7 to 14 (sec-readcustomelementoption). -/
def objectStep (y : XCtx) (ps : List JsProperty) : Except XCode (Option (List JsProperty)) :=
  if !ps.all XCtx.plainProp then .error .svelte_options_invalid_customelement else
  match tagStep y ps with
  | some c => .error c
  | none =>
    if !propsStep y ps then .error .svelte_options_invalid_customelement_props else
    if !shadowStep y ps then .error .svelte_options_invalid_customelement_shadow else .ok (some ps)

/-- `XCtx.readCustomElement`, with names for the steps of an object literal. -/
theorem readCustomElement_eq (y : XCtx) (a : Attribute) :
    y.readCustomElement a = match a.value with
      | .boolean => .error .svelte_options_invalid_customelement
      | v => match v.chunkList.head? with
        | none => .ok none
        | some (.text ..) =>
          match XCtx.validateTagName (match y.x.staticOptionValue v with
            | .str s => some s
            | _ => none) with
          | some c => .error c
          | none => .ok none
        | some (.expression e _) => match y.x.syn.bareShape e with
          | .literal .null => .ok none
          | .object ps => objectStep y ps
          | _ => .error .svelte_options_invalid_customelement := rfl

variable (y : XCtx) (ps : List JsProperty)

theorem tagStep_iff (k : XCode) : tagStep y ps = some k ↔ ∃ p, Property ps "tag" p ∧
    ((k = .svelte_options_invalid_tagname ∧ ∀ s, y.x.syn.shape p.value ≠ .literal (.string s)) ∨
      ∃ s, y.x.syn.shape p.value = .literal (.string s) ∧ TagError s k) := by
  simp only [← propNamed_iff]
  unfold tagStep XCtx.propValueShape
  cases XCtx.propNamed ps "tag" with
  | none => simp
  | some p =>
    simp only [Option.some.injEq, exists_eq_left']
    split
    · rename_i s hs
      rw [validateTagName_some_iff]
      simp [hs]
    · rename_i hs
      simp only [Option.some.injEq]
      constructor
      · exact fun h => .inl ⟨h.symm, hs⟩
      · rintro (⟨h, _⟩ | ⟨s, h, _⟩)
        · exact h.symm
        · exact absurd h (hs s)

theorem tagStep_none : tagStep y ps = none ↔ ∀ p, Property ps "tag" p → TagValue y.x.syn p.value := by
  constructor
  · intro h p hp
    have hno : ∀ k, tagStep y ps ≠ some k := by simp [h]
    by_cases hs : ∃ s, y.x.syn.shape p.value = .literal (.string s)
    · obtain ⟨s, hs⟩ := hs
      exact ⟨s, hs, fun k hk => hno k ((tagStep_iff y ps k).mpr ⟨p, hp, .inr ⟨s, hs, hk⟩⟩)⟩
    · exact absurd ((tagStep_iff y ps _).mpr ⟨p, hp, .inl ⟨rfl, not_exists.mp hs⟩⟩) (hno _)
  · intro h
    cases ht : tagStep y ps with
    | none => rfl
    | some k =>
      obtain ⟨p, hp, h'⟩ := (tagStep_iff y ps k).mp ht
      obtain ⟨s, hs, hv⟩ := h p hp
      rcases h' with ⟨_, h'⟩ | ⟨s', hs', hk⟩
      · exact absurd hs (h' s)
      · rw [hs] at hs'; cases hs'; exact absurd hk (hv k)

theorem propsStep_iff :
    propsStep y ps = true ↔ ∀ p, Property ps "props" p → PropsValue y.x.syn p.value := by
  simp only [← propNamed_iff]
  unfold propsStep PropsValue XCtx.propValueShape
  cases XCtx.propNamed ps "props" with
  | none => simp
  | some p =>
    simp only [Option.some.injEq, forall_eq']
    split
    · rename_i es hs
      rw [hs]
      simp only [ExprShape.object.injEq, exists_eq_left']
      rw [← plain_iff, List.all_eq_true, List.all_eq_true, ← forall_and]
      refine forall_congr' fun e => ?_
      rw [← imp_and]
      refine imp_congr_right fun _ => ?_
      rw [Bool.and_eq_true]
      refine and_congr_right fun _ => ?_
      split
      · rename_i qs hq
        rw [hq]
        simp only [ExprShape.object.injEq, exists_eq_left']
        rw [← plain_iff, List.all_eq_true, List.all_eq_true, ← forall_and]
        refine forall_congr' fun r => ?_
        rw [← imp_and, Bool.and_eq_true, validPropOption_iff]
      · rename_i hq
        simp only [Bool.false_eq_true, false_iff]
        rintro ⟨qs, h, _⟩; exact hq qs h
    · rename_i hs
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨es, h, _⟩; exact hs es h

theorem shadowStep_iff :
    shadowStep y ps = true ↔ ∀ p, Property ps "shadow" p → ShadowValue y.x.syn p.value := by
  simp only [← propNamed_iff]
  unfold shadowStep ShadowValue XCtx.propValueShape
  cases XCtx.propNamed ps "shadow" with
  | none => simp
  | some p =>
    simp only [Option.some.injEq, forall_eq']
    split
    · rename_i h; simp [h]
    · rename_i h; simp [h]
    · rename_i h; simp [h]
    · rename_i h1 h2 h3
      simp only [Bool.false_eq_true, false_iff]
      rintro (h | h | ⟨qs, h⟩)
      · exact h1 h
      · exact h2 h
      · exact h3 qs h

theorem not_plain_iff : ¬PlainObject ps ↔ ∃ p ∈ ps, p.form = .spread ∨ ∀ n, p.key ≠ .name n := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    refine h fun p hp => ⟨fun h1 => hn ⟨p, hp, .inl h1⟩, ?_⟩
    apply Classical.byContradiction
    exact fun h2 => hn ⟨p, hp, .inr fun n h3 => h2 ⟨n, h3⟩⟩
  · rintro ⟨p, hp, h⟩ hn
    obtain ⟨h1, n, h2⟩ := hn p hp
    rcases h with h | h
    · exact h1 h
    · exact h n h2

/-- The object literals: `objectStep` throws exactly the errors of `ObjectError`
    (sec-readcustomelementoption steps 7 to 14). -/
theorem objectStep_error_iff (k : XCode) :
    objectStep y ps = .error k ↔ ObjectError y.x.syn ps k := by
  have hplain := plain_iff ps
  have ht := tagStep_none y ps
  have hp := propsStep_iff y ps
  have hs := shadowStep_iff y ps
  constructor
  · intro h
    unfold objectStep at h
    split at h
    · rename_i h1
      cases h
      obtain ⟨p, hp, h2⟩ := (not_plain_iff ps).mp (fun h => by rw [hplain.mpr h] at h1; cases h1)
      exact .shape hp h2
    · rename_i h1
      have h1 : PlainObject ps := hplain.mp (by simpa using h1)
      split at h
      · rename_i c hc
        cases h
        obtain ⟨p, hp, ⟨rfl, h2⟩ | ⟨s, h2, h3⟩⟩ := (tagStep_iff y ps _).mp hc
        · exact .tagKind h1 hp h2
        · exact .tag h1 hp h2 h3
      · rename_i hc
        have h2 := ht.mp hc
        split at h
        · rename_i h3
          cases h
          have h3 : ¬(∀ p, Property ps "props" p → PropsValue y.x.syn p.value) := by
            rw [← hp]; simpa using h3
          simp only [Classical.not_forall] at h3
          obtain ⟨p, h4, h5⟩ := h3
          exact .props h1 h2 h4 h5
        · rename_i h3
          have h3 := hp.mp (by simpa using h3)
          split at h
          · rename_i h4
            cases h
            have h4 : ¬(∀ p, Property ps "shadow" p → ShadowValue y.x.syn p.value) := by
              rw [← hs]; simpa using h4
            simp only [Classical.not_forall] at h4
            obtain ⟨p, h5, h6⟩ := h4
            exact .shadow h1 h2 h3 h5 h6
          · cases h
  · intro h
    unfold objectStep
    cases h with
    | shape hm h =>
      have : ps.all XCtx.plainProp = false :=
        Bool.eq_false_iff.mpr (mt hplain.mp ((not_plain_iff ps).mpr ⟨_, hm, h⟩))
      simp [this]
    | tagKind h1 h2 h3 =>
      rw [hplain.mpr h1, (tagStep_iff y ps _).mpr ⟨_, h2, .inl ⟨rfl, h3⟩⟩]; rfl
    | tag h1 h2 h3 h4 =>
      rw [hplain.mpr h1, (tagStep_iff y ps _).mpr ⟨_, h2, .inr ⟨_, h3, h4⟩⟩]; rfl
    | props h1 h2 h3 h4 =>
      have : propsStep y ps = false := Bool.eq_false_iff.mpr (mt hp.mp fun h => h4 (h _ h3))
      rw [hplain.mpr h1, ht.mpr h2, this]; rfl
    | shadow h1 h2 h3 h4 h5 =>
      have : shadowStep y ps = false := Bool.eq_false_iff.mpr (mt hs.mp fun h => h5 (h _ h4))
      rw [hplain.mpr h1, ht.mpr h2, hp.mpr h3, this]; rfl

/-- **ReadCustomElementOption throws exactly the errors of `ValueError`**: `XCtx.readCustomElement` ends
    with the error `k` if and only if the value of the attribute has the error `k`, for every
    attribute and all answers of the ECMAScript parser (sec-readcustomelementoption). -/
theorem readCustomElement_error_iff (y : XCtx) (a : Attribute) (k : XCode) :
    y.readCustomElement a = .error k ↔ ValueError y.x.syn a.value k := by
  rw [readCustomElement_eq]
  split
  · rename_i hv
    constructor
    · intro h; cases h; exact .noValue hv
    · intro h
      cases h with
      | noValue => rfl
      | mixed h | text h => rw [hv] at h; cases h
      | nonObject h | object h => obtain ⟨sp, h⟩ := h; simp [hv, AttrValue.chunkList] at h
  · rename_i hne
    split
    · rename_i hc
      refine ⟨fun h => (by cases h), fun h => ?_⟩
      cases h with
      | noValue => rename_i hv; exact absurd hv hne
      | mixed h | text h => rw [h] at hc; cases hc
      | nonObject h | object h => obtain ⟨sp, h⟩ := h; rw [h] at hc; cases hc
    · rename_i raw d sp hc
      have hx : ∀ {e}, ¬IsExpression a.value e := by
        rintro e ⟨sp', h⟩; rw [h] at hc; cases hc
      cases hl : a.value.chunkList with
      | nil => rw [hl] at hc; cases hc
      | cons x l =>
        rw [hl] at hc
        simp only [List.head?_cons, Option.some.injEq] at hc
        subst hc
        cases l with
        | nil =>
          have hs : y.x.staticOptionValue a.value = .str d := by
            unfold Ctx.staticOptionValue; rw [hl]
          rw [hs]
          dsimp only
          constructor
          · intro h
            split at h
            · rename_i c hc; cases h; exact .text hl ((validateTagName_some_iff d _).mp hc)
            · cases h
          · intro h
            cases h with
            | noValue => rename_i hv; exact absurd hv hne
            | mixed h => rw [hl] at h; cases h
            | text h ht => rw [hl] at h; cases h; rw [(validateTagName_some_iff d k).mpr ht]
            | nonObject h | object h => exact absurd h hx
        | cons z l =>
          have hs : y.x.staticOptionValue a.value = .none := by
            unfold Ctx.staticOptionValue; rw [hl]
          rw [hs]
          constructor
          · intro h; cases h; exact .mixed hl
          · intro h
            cases h with
            | noValue => rename_i hv; exact absurd hv hne
            | mixed h => rfl
            | text h ht => rw [hl] at h; cases h
            | nonObject h | object h => exact absurd h hx
    · rename_i e sp hc
      have he : ∀ {e'}, IsExpression a.value e' → e' = e := by
        rintro e' ⟨sp', h⟩; rw [hc] at h; cases h; rfl
      split
      · rename_i hs
        refine ⟨fun h => (by cases h), fun h => ?_⟩
        cases h with
        | noValue => rename_i hv; exact absurd hv hne
        | mixed h | text h => rw [h] at hc; cases hc
        | nonObject h h1 => rw [he h] at h1; exact absurd hs h1
        | object h h1 => rw [he h, hs] at h1; cases h1
      · rename_i ps hs
        rw [objectStep_error_iff]
        refine ⟨.object ⟨sp, hc⟩ hs, fun h => ?_⟩
        cases h with
        | noValue => rename_i hv; exact absurd hv hne
        | mixed h | text h => rw [h] at hc; cases hc
        | nonObject h _ h1 => rw [he h] at h1; exact absurd hs (h1 ps)
        | object h h1 h2 => rw [he h, hs] at h1; cases h1; exact h2
      · rename_i h1 h2
        constructor
        · intro h; cases h; exact .nonObject ⟨sp, hc⟩ h1 h2
        · intro h
          cases h with
          | noValue => rename_i hv; exact absurd hv hne
          | mixed h | text h => rw [h] at hc; cases hc
          | nonObject => rfl
          | object h h3 => rw [he h] at h3; exact absurd h3 (h2 _)

/-- A value has at most one error (sec-readcustomelementoption: the first step that throws). -/
theorem valueError_unique {y : XCtx} {a : Attribute} {k k' : XCode} (h : ValueError y.x.syn a.value k)
    (h' : ValueError y.x.syn a.value k') : k = k' := by
  rw [← readCustomElement_error_iff] at h h'
  rw [h] at h'; cases h'; rfl

/-- The attribute is accepted exactly when its value has no error (sec-readcustomelementoption). -/
theorem valid_iff (y : XCtx) (a : Attribute) :
    Pkg00Front07.ValidValue y.x.syn a.value ↔ ∀ k, ¬ValueError y.x.syn a.value k := by
  rw [← Pkg00Front07.readCustomElement_iff]
  simp only [← readCustomElement_error_iff]
  cases y.readCustomElement a <;> simp

end SvelteElements.Pkg01SourceText10
