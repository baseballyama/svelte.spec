/-
  Annex D.4 (SvelteSyntax), work package 01-source-text-07: the requirements on the top-level `script`
  and `style` elements and on `<svelte:options>` (sec-script-element, sec-style-element,
  sec-component-syntax, sec-svelte-options-syntax).

  The theorems on rejected source texts are on `sourceCode` (command `source-code`): `t` is any position
  that the items of the component reach (`ItemsTo S X 0 t`), and the start tag is described by its text
  (`Head`). The theorems on accepted source texts are on `Build.construct`, which the same command runs.
-/
import SvelteSyntax.Pkg01SourceText07Source
import SvelteSyntax.Pkg01SourceText07Tree
import SvelteSyntax.Pkg00Front06Req

namespace SvelteSyntax.Pkg01SourceText07

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Build SvelteSyntax.Full
open SvelteSyntax.Pkg00Front01 (WhiteSpace WsAt WsRun)
open SvelteSyntax.Pkg02Markup01 (withRetry withRetry_other withRetry_js withRetry_rejected Rejected SlashOracle afterWs_eq)
open SvelteSyntax.Pkg17Styling01 (run wsRun_self ch componentItem ItemsTo styleEnd okE match_some match_none okE_ref styleStart style_item)
open SvelteSyntax.Pkg17Styling02 (cssCode cssCode_none_iff EndTag runB runB_eq)
open SvelteSyntax.Pkg00Front06 (EndTagAt FirstEnd firstEnd_iff scriptEnd_iff partsExt Family Inside contentOk isModule upTo
  program_iff Tokenized firstToken Items)
open SvelteSyntax.Pkg00Front05 (firstFrom scriptEnd lt_of_get)
open SvelteSyntax.Pkg02Markup03 (TagAt Source NodeCase nodeD item_case case_span)

variable {S : Array Nat} {X : Ext} {XTs : Option Ext} {D : DeclOracle} {F : SlashOracle}

/-! ## The content of a script ends at the first end tag -/

/-- **The answers of the ECMAScript parser for the content of a script** (sec-externalprogram step 1,
    source.script.end-tag): `@Program` matches from `i` only up to the first end tag, `</script`, optional white
    space and `>`, whatever the ECMAScript syntax around it is; the parser says whether the text before
    it is a *Module*. The command runs the model with these answers. -/
def bounded (S : Array Nat) (X : Ext) : Ext := fun x i =>
  if x = .program then
    (firstFrom (scriptEnd S) (S.size - i) i).filter fun k => X .program i == some k
  else X x i

/-- `@Program` of `bounded` (source.script.end-tag): the parser accepts the text up to `k`, and `k` is
    the first end tag. -/
theorem bounded_iff {i k : Nat} : bounded S X .program i = some k ↔ X .program i = some k ∧ FirstEnd S i k := by
  unfold bounded
  rw [ite_eq_left rfl, Option.filter_eq_some_iff, firstEnd_iff, beq_iff_eq, and_comm]

theorem bounded_other {x : External} (h : x ≠ .program) : bounded S X x = X x := by
  funext i; unfold bounded; rw [ite_eq_right h]

theorem bounded_sound (hX : ExtSound External.mayBeEmpty S X) : ExtSound External.mayBeEmpty S (bounded S X) := by
  intro x i j h
  by_cases hx : x = .program
  · subst hx; exact hX _ _ _ (bounded_iff.mp h).1
  · rw [bounded_other hx] at h; exact hX _ _ _ h

/-- The parser of the model of scripts (Pkg00Front06) already ends at the first end tag. -/
theorem bounded_parts {F : Family} {ts : Bool} : bounded S (partsExt F S ts X) = partsExt F S ts X := by
  funext x i
  by_cases hx : x = .program
  · subst hx
    cases h : partsExt F S ts X .program i with
    | some k => exact bounded_iff.mpr ⟨h, (program_iff.mp h).1⟩
    | none =>
      cases h' : bounded S (partsExt F S ts X) .program i with
      | none => rfl
      | some k => rw [(bounded_iff.mp h').1] at h; cases h
  · rw [bounded_other hx]

/-! ## Start tags with an error -/

/-- With [TS] true, the items before `t` match too, so that the retry of
    notation.syntax-error.ts-retry finds the same error at `t`. -/
def SameItems (S : Array Nat) (XTs : Option Ext) (t : Nat) : Prop :=
  ∀ XT, XTs = some XT → ExtSound External.mayBeEmpty S XT ∧ ItemsTo S XT 0 t

/-- An error that does not depend on the ECMAScript parser is the code of the component, whether [TS]
    is retried or not. -/
theorem source_same (hX : ExtSound External.mayBeEmpty S X) {tag : Tag} {t : Nat} {code : String}
    (ht : ItemsTo S X 0 t) (hT : SameItems S XTs t) (ho : Opens S tag t) (h : ∀ Y, tagCode S Y tag t = some code) :
    sourceCode S X XTs D F = some code := by
  rw [source_tag hX XTs D F ht ho (h X), withRetry_rejected]
  intro XT hXT
  obtain ⟨h1, h2⟩ := hT XT hXT
  exact (stuck h1 h2 ho.lt (tag_fails h1 ho (h XT))).2

attribute [local irreducible] runB

theorem runB_none {u : Nat} (h : ∀ p, ¬ NameAt S u p) : runB S 11 u = none := by
  rw [runB_name]
  cases hr : run S (.ref 11) u with
  | none => rfl
  | some p => exact absurd ((name_iff u p).mp hr) (h p)

theorem tagCode_end {tag : Tag} {t : Nat} (h : Head S tag t S.size) (Y : Ext) : tagCode S Y tag t = some "unexpected_eof" := by
  obtain ⟨n, hn⟩ := tagCode_head h
  have : runB S 11 S.size = none := runB_none fun p hp => by
    obtain ⟨c, hc, -⟩ := name_char hp; simp at hc
  unfold tagCode
  rw [hn, readAttrs_succ, this]
  simp

theorem tagCode_broken {tag : Tag} {t j : Nat} {code : String} (h : Head S tag t j) (hb : Broken S j code) (Y : Ext) :
    tagCode S Y tag t = some code := by
  obtain ⟨n, hn⟩ := tagCode_head h
  unfold tagCode
  rw [hn, broken_read hb]

theorem tagCode_stop {tag : Tag} {t u c : Nat} (h : Head S tag t u) (hc : S[u]? = some c) (hn : ¬ NameChar c) (h62 : c ≠ 62)
    (Y : Ext) : tagCode S Y tag t = some "expected_token" := by
  obtain ⟨n, h1⟩ := tagCode_head h
  unfold tagCode
  rw [h1, readAttrs_succ, runB_none (no_name_at hc hn)]
  simp only [ite_eq_right (Nat.not_le.mpr (lt_of_get hc)), hc, Option.some.injEq, ite_eq_right h62]

theorem tagCode_content {tag : Tag} {t u : Nat} (h : Head S tag t u) (hc : S[u]? = some 62) (Y : Ext) :
    tagCode S Y tag t = contentCode S Y tag (u + 1) := by
  obtain ⟨n, h1⟩ := tagCode_head h
  unfold tagCode
  rw [h1, readAttrs_succ, runB_none (no_name_at hc fun h => h.2.2.2.2.2 rfl)]
  simp only [ite_eq_right (Nat.not_le.mpr (lt_of_get hc)), ite_eq_left hc]

/-- **source.static-attribute.eof**, also source.script.eof and source.style.eof: where the source text ends in
    the start tag of a top-level `script` or `style` element, after its name or after any static attributes and
    white space, with no error before, the code is `unexpected_eof`. -/
theorem static_attribute_eof (hX : ExtSound External.mayBeEmpty S X) {tag : Tag} {t : Nat} (ht : ItemsTo S X 0 t)
    (h : Head S tag t S.size) : sourceCode S X XTs D F = some "unexpected_eof" := by
  rw [source_tag hX XTs D F ht h.1 (tagCode_end h X), withRetry_other XTs (by decide) (by decide)]

/-- **source.script.eof**: the source text ends in the start tag of a top-level `script` element, or right after
    its `>`. -/
theorem script_eof (hX : ExtSound External.mayBeEmpty S X) {t : Nat} (ht : ItemsTo S X 0 t)
    (h : Head S .script t S.size ∨ ∃ u, Head S .script t u ∧ S[u]? = some 62 ∧ u + 1 = S.size) :
    sourceCode S X XTs D F = some "unexpected_eof" := by
  rcases h with h | ⟨u, h, h1, h2⟩
  · exact static_attribute_eof hX ht h
  · have : tagCode S X .script t = some "unexpected_eof" := by
      rw [tagCode_content h h1]; unfold contentCode; simp [h2]
    rw [source_tag hX XTs D F ht h.1 this, withRetry_other XTs (by decide) (by decide)]

/-- **source.style.eof**: the source text ends in the start tag of a top-level `style` element. -/
theorem style_eof (hX : ExtSound External.mayBeEmpty S X) {t : Nat} (ht : ItemsTo S X 0 t) (h : Head S .style t S.size) :
    sourceCode S X XTs D F = some "unexpected_eof" := static_attribute_eof hX ht h

/-- **source.static-attribute.missing-value**: a static attribute name directly followed by `=`, and, after
    optional white space, by no value: the source text ends there or a `>` is there. -/
theorem static_missing_value (hX : ExtSound External.mayBeEmpty S X) {tag : Tag} {t i n v : Nat} (ht : ItemsTo S X 0 t)
    (h : Head S tag t i) (hn : NameAt S i n) (he : S[n]? = some 61) (hv : WsRun S (n + 1) v)
    (hw : v = S.size ∨ S[v]? = some 62) : sourceCode S X XTs D F = some "expected_attribute_value" := by
  have hno : ∀ w, ¬ ValueAt S v w := (no_value_iff v).mpr (by
    rintro ⟨c, hc, hb⟩
    rcases hw with rfl | hw
    · simp at hc
    · rw [hw] at hc; cases hc; exact hb.2 rfl)
  rw [source_tag hX XTs D F ht h.1 (tagCode_broken h (.noValue hn he hv hno) X), withRetry_other XTs (by decide) (by decide)]

/-- The hypothesis of `static_missing_value` is every way in which no `ComponentStaticAttributeValue`
    follows the `=`. -/
theorem missing_value_iff {a v : Nat} (hv : WsRun S a v) (ha : a ≤ S.size) :
    (∀ w, ¬ ValueAt S v w) ↔ (v = S.size ∨ S[v]? = some 62) := by
  rw [no_value_iff]
  have hb : v ≤ S.size := by
    rcases Nat.lt_or_ge S.size v with h | h
    · obtain ⟨c, hc, -⟩ := hv.2.1 S.size ha h; simp at hc
    · exact h
  constructor
  · intro h
    rcases Nat.lt_or_ge v S.size with h1 | h1
    · right
      by_cases h62 : S[v]? = some 62
      · exact h62
      · refine absurd ⟨S[v], by simp [h1], ?_, fun h => h62 (by simp [h1, h])⟩ h
        exact fun hw => hv.2.2 ⟨S[v], by simp [h1], hw⟩
    · left; omega
  · rintro (rfl | h) ⟨c, hc, hp⟩
    · simp at hc
    · rw [h] at hc; cases hc; exact hp.2 rfl

/-- **source.static-attribute.quote**: a quote right after the name, or right after the value, of a static
    attribute. -/
theorem static_quote (hX : ExtSound External.mayBeEmpty S X) {tag : Tag} {t i n : Nat} (ht : ItemsTo S X 0 t)
    (hT : SameItems S XTs t) (h : Head S tag t i) (hn : NameAt S i n)
    (hq : QuoteAt S n ∨ ∃ v w, S[n]? = some 61 ∧ WsRun S (n + 1) v ∧ ValueAt S v w ∧ QuoteAt S w) :
    sourceCode S X XTs D F = some "expected_token" := by
  refine source_same hX ht hT h.1 (tagCode_broken h ?_)
  rcases hq with hq | ⟨v, w, h1, h2, h3, h4⟩
  · exact .nameQuote hn hq
  · exact .valueQuote hn h1 h2 h3 h4

/-- **source.static-attribute.space-before-equals**: a static attribute name, white space, and `=`. The
    attribute has ended with its name, and no attribute and no `>` begins at the `=`. -/
theorem static_space_before_equals (hX : ExtSound External.mayBeEmpty S X) {tag : Tag} {t i n u : Nat} (ht : ItemsTo S X 0 t)
    (hT : SameItems S XTs t) (h : Head S tag t i) (hn : NameAt S i n) (hw : WsAt S n) (hu : WsRun S n u)
    (he : S[u]? = some 61) :
    (∀ p, ¬ NameAt S u p) ∧ sourceCode S X XTs D F = some "expected_token" := by
  have h61 : ¬ NameChar 61 := fun h => h.2.2.2.2.1 rfl
  obtain ⟨c, hc, hp⟩ := hw
  have h1 : AttrAt S i n := by
    rw [ws_table] at hp
    refine ⟨n, hn, .inl ⟨fun h => by rw [h] at hc; cases hc; omega, rfl⟩, ?_⟩
    rintro (h | h) <;> (rw [h] at hc; cases hc; omega)
  obtain ⟨ho, k, hk, ha⟩ := h
  have h2 : Head S tag t u := ⟨ho, k, hk, ha.trans (.cons h1 hu .nil)⟩
  exact ⟨no_name_at he h61, source_same hX ht hT ho (tagCode_stop h2 he h61 (by decide))⟩

/-- A `/` in the start tag, where an attribute or the `>` is expected. -/
theorem self_closing (hX : ExtSound External.mayBeEmpty S X) {tag : Tag} {t u : Nat} (ht : ItemsTo S X 0 t)
    (hT : SameItems S XTs t) (h : Head S tag t u) (h1 : S[u]? = some 47) :
    sourceCode S X XTs D F = some "expected_token" :=
  source_same hX ht hT h.1 (tagCode_stop h h1 (fun h => h.2.2.2.1 rfl) (by decide))

/-- **source.script.self-closing**: `<script`, any static attributes, and `/>`, whatever follows. -/
theorem script_self_closing (hX : ExtSound External.mayBeEmpty S X) {t u : Nat} (ht : ItemsTo S X 0 t)
    (hT : SameItems S XTs t) (h : Head S .script t u) (h1 : S[u]? = some 47) (_h2 : S[u + 1]? = some 62) :
    sourceCode S X XTs D F = some "expected_token" := self_closing hX ht hT h h1

/-- **source.style.self-closing**: `<style`, any static attributes, and `/>`, whatever follows. -/
theorem style_self_closing (hX : ExtSound External.mayBeEmpty S X) {t u : Nat} (ht : ItemsTo S X 0 t)
    (hT : SameItems S XTs t) (h : Head S .style t u) (h1 : S[u]? = some 47) (_h2 : S[u + 1]? = some 62) :
    sourceCode S X XTs D F = some "expected_token" := self_closing hX ht hT h h1

/-! ## Contents with an error -/

/-- **source.script.unclosed**: at least one code point follows the start tag of a top-level `script` element, and
    no `</script`, optional white space and `>` follows it anywhere: `</script foo>` is no end tag. -/
theorem script_unclosed (hX : ExtSound External.mayBeEmpty S X) {t u : Nat} (ht : ItemsTo S X 0 t)
    (h : Head S .script t u) (h1 : S[u]? = some 62) (h2 : u + 1 < S.size) (h3 : ∀ k, u + 1 ≤ k → ¬ EndTagAt S k) :
    sourceCode S X XTs D F = some "element_unclosed" := by
  have : tagCode S X .script t = some "element_unclosed" := by
    rw [tagCode_content h h1]
    unfold contentCode
    have hn : firstFrom (scriptEnd S) (S.size - (u + 1)) (u + 1) = none := by
      cases hr : firstFrom (scriptEnd S) (S.size - (u + 1)) (u + 1) with
      | none => rfl
      | some k => have := firstEnd_iff.mp hr; exact absurd this.2.1 (h3 k this.1)
    simp only [ite_eq_right (Nat.not_le.mpr h2), hn]; rfl
  rw [source_tag hX XTs D F ht h.1 this, withRetry_other XTs (by decide) (by decide)]

/-- **source.script.js-parse-error**: where the ECMAScript parser (TypeScript-extended when [TS] is true) does not accept
    the content, the text from the start tag up to the first end tag `k`, the code is `js_parse_error`. -/
theorem script_js_parse_error (hX : ExtSound External.mayBeEmpty S X) {t u k : Nat} (ht : ItemsTo S X 0 t)
    (h : Head S .script t u) (h1 : S[u]? = some 62) (hk : FirstEnd S (u + 1) k) (hp : X .program (u + 1) = none) :
    sourceCode S X XTs D F = some "js_parse_error" := by
  have : tagCode S X .script t = some "js_parse_error" := by
    rw [tagCode_content h h1]
    unfold contentCode
    have h2 := hk.1
    have h3 := hk.2.1.lt
    simp only [ite_eq_right (Nat.not_le.mpr (show u + 1 < S.size by omega)), firstEnd_iff.mpr hk, hp, Option.isNone_some,
      Bool.false_eq_true, ite_false, Option.isNone_none, ite_true]
  rw [source_tag hX XTs D F ht h.1 this, withRetry_js]

/-- **A script whose content the parser accepts is accepted** (source.script.js-parse-error, the other
    direction): the element matches, and the items of the component go on after its end tag. -/
theorem script_accepted {t u k g : Nat} (ht : ItemsTo S X 0 t) (h : Head S .script t u) (h1 : S[u]? = some 62)
    (hp : X .program (u + 1) = some k) (hk : EndTagAt S k) (hg : WsRun S (k + 8) g) (_h2 : S[g]? = some 62) :
    ItemsTo S X 0 (g + 1) := by
  obtain ⟨j, hj⟩ := (close_iff k).mpr hk
  have hjg : j = g + 1 := by
    unfold scriptClose at hj
    simp (disch := decide +kernel) only [Pkg17Styling01.run_seq', Pkg17Styling01.run_lit1, Pkg17Styling01.run_lit2] at hj
    obtain ⟨p, e1, hj⟩ := Option.bind_eq_some_iff.mp hj
    obtain ⟨q, e2, e3⟩ := Option.bind_eq_some_iff.mp hj
    unfold litStep at e1; split at e1 <;> cases e1
    cases ((Pkg17Styling01.ws_iff _ _).mp e2).unique hg
    exact (Pkg17Styling01.ch_some.mp e3).2
  subst hjg
  have hm : Match grammar S X componentItem t [] (some (g + 1, [])) :=
    .choiceOk ((script_iff t (g + 1) [] []).mpr ⟨rfl, u + 1, k, (start_iff _ _ _).mpr ⟨u, h, h1, rfl⟩, hp, hj⟩)
  have go : ∀ {a b c}, ItemsTo S X a b → Match grammar S X componentItem b [] (some (c, [])) → ItemsTo S X a c := by
    intro a b c h
    induction h with
    | refl => exact fun h => .step h .refl
    | step h1 _ ih => exact fun h => .step h1 (ih h)
  exact go ht hm

theorem content_css {c : Nat} {code : String} (h : cssCode S c = some code) (Y : Ext) :
    contentCode S Y .style c = some code := by unfold contentCode; simp only [h]

/-- **source.style.unclosed**: the content of a top-level `style` element is matched by `Css` up to the end of the
    source text, so that no `</style` follows it. The content can be empty. -/
theorem style_unclosed (hX : ExtSound External.mayBeEmpty S X) {t u : Nat} (ht : ItemsTo S X 0 t) (hT : SameItems S XTs t)
    (h : Head S .style t u) (h1 : S[u]? = some 62)
    (hc : Match grammar S X (.ref NT.Css) (u + 1) [] (some (S.size, []))) :
    sourceCode S X XTs D F = some "expected_token" := by
  have h2 : run S (.ref 130) (u + 1) = some S.size := (match_some (okE_ref rfl)).mp hc
  refine source_same hX ht hT h.1 fun Y => ?_
  rw [tagCode_content h h1]
  unfold contentCode
  rw [show cssCode S (u + 1) = none from cssCode_none_iff.mpr ⟨S.size, h2, .inl (Nat.le_refl _)⟩, runB_eq S rfl, h2]
  simp [Option.filter, litAt]

/-- **source.style.unclosed-invalid-content**: where the text after the start tag is not a well-formed style sheet, up to
    the end of the source text or up to a `</style`, it has a style sheet syntax error (`cssCode`, the code of
    sec-styling, command `css-code`), and that is the code of the component. -/
theorem style_invalid_content (hX : ExtSound External.mayBeEmpty S X) {t u : Nat} (ht : ItemsTo S X 0 t)
    (hT : SameItems S XTs t) (h : Head S .style t u) (h1 : S[u]? = some 62)
    (hc : ∀ e, Match grammar S X (.ref NT.Css) (u + 1) [] (some (e, [])) →
      e < S.size ∧ ¬ (∀ k, k < 7 → S[e + k]? = [60, 47, 115, 116, 121, 108, 101][k]?)) :
    ∃ code, cssCode S (u + 1) = some code ∧ sourceCode S X XTs D F = some code := by
  cases hr : cssCode S (u + 1) with
  | none =>
    obtain ⟨e, h2, h3⟩ := cssCode_none_iff.mp hr
    obtain ⟨h4, h5⟩ := hc e ((match_some (okE_ref rfl)).mpr h2)
    rcases h3 with h3 | h3
    · omega
    · exact absurd ((litAt_iff _ _).mp h3) h5
  | some code =>
    refine ⟨code, rfl, source_same hX ht hT h.1 fun Y => ?_⟩
    rw [tagCode_content h h1, content_css hr]

/-- **options.element.eof** (`OptionsCut`). -/
theorem options_eof (hX : ExtSound External.mayBeEmpty S X) (hL : Pkg15Components01.Letters S X) {t : Nat} (ht : ItemsTo S X 0 t)
    (ho : OptionsOpen S t) (h : OptionsCut S X t) : sourceCode S X XTs D F = some "unexpected_eof" :=
  source_options_cut hX hL XTs D F ht ho h

/-- **options.element.unclosed**: the start tag of a `<svelte:options>` element is matched up to a `>` at `u`, and the nodes
    after it reach the end of the source text, so that no end tag follows. Whatever these nodes are, and also when
    there is none, the code is `block_unclosed`. -/
theorem options_unclosed (hX : ExtSound External.mayBeEmpty S X) (hL : Pkg15Components01.Letters S X) {t u : Nat}
    (ht : ItemsTo S X 0 t) (ho : OptionsOpen S t) (h : Match grammar S X (.ref NT.StartTag) (t + 15) [] (some (u, [])))
    (hu : S[u]? = some 62) (hw : Match grammar S X (.ref NT.Fragment) (u + 1) [] (some (S.size, []))) :
    sourceCode S X XTs D F = some "block_unclosed" := source_options_open hX hL XTs D F ht ho h hu hw

/-- **options.element.unclosed**, an end tag with an error of its own: the content of the `<svelte:options>` element
    stops at an end tag at `w` that is not `</svelte:options`, ends with `>` and does not name a void element. The code
    is that of an end tag that closes nothing (html.autoclose.end-tag-error, html.autoclose.end-tag-error-autoclosed),
    not `block_unclosed`. -/
theorem options_other_end (hX : ExtSound External.mayBeEmpty S X) (hL : Pkg15Components01.Letters S X) {t u w : Nat}
    (ht : ItemsTo S X 0 t) (ho : OptionsOpen S t) (h : Match grammar S X (.ref NT.StartTag) (t + 15) [] (some (u, [])))
    (hu : S[u]? = some 62) (hw : Match grammar S X (.ref NT.Fragment) (u + 1) [] (some (w, [])))
    (he : litAt S false [60, 47] w = true) (hc : litAt S false closeText w = false)
    (hg : Pkg02Markup01.endTagClosed S w = true) (hv : Errors.isVoidName (Errors.endTagName S w) = false) :
    sourceCode S X XTs D F = some (if (lastAfter S X (u + 1)).any (·.tag == Errors.endTagName S w) then
      "element_invalid_closing_tag_autoclosed" else "element_invalid_closing_tag") := by
  rw [source_options_end hX hL XTs D F ht ho h hu hw he hc]
  unfold Pkg02Markup01.endTagCode
  rw [hg, hv]
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  split <;> exact congrArg some (Pkg02Markup01.withRetry_other XTs (by decide) (by decide))

/-! ## Scripts of an accepted component -/

section accepted
variable {C : Ctx} {c : Component}

/-- The start of a style element that the grammar reads (sec-style-element). -/
theorem start_style (t e : Nat) : run S styleStart t = some e ↔ run S (startE .style) t = some e := Iff.rfl

/-- **Every script of the component is a top-level `script` element, and is read from its text**
    (source.script.static-attributes, source.static-attribute.value-quotes, source.script.end-tag): it begins with
    `<script`; its attributes are those of the text of its start tag (`AttrsRead`: values are text, whatever they contain); and its
    content is the text from the `>` of the start tag at `u` up to the first end tag at `k`. -/
theorem script_source (h : construct C (bounded C.S X) = some c) {s : Script} (hs : s ∈ c.scripts) :
    ∃ i₀ u k, Head C.S .script s.span.start u ∧ WsRun C.S (s.span.start + 7) i₀ ∧ AttrsRead C i₀ u s.attributes ∧
      C.S[u]? = some 62 ∧ FirstEnd C.S (u + 1) k ∧ s.content = C.js .program (u + 1) k := by
  obtain ⟨root, cs, _, H, -, h1, -⟩ := component_items h
  obtain ⟨i, j, us, hk, hm, rfl⟩ := (h1 s).mp hs
  have hg := (H.good _ (H.part _ hm)).2
  obtain ⟨u, k, i₀, h2, h3, h4, h5, h6, -, h7, h8⟩ := script_tree hg.1 hk
  rw [h8]
  exact ⟨i₀, u, k, ⟨h2, i₀, h3, h5.attrs⟩, h3, h5, h4, (bounded_iff.mp h6).2, h7⟩

/-- Where the items of the component reach a `<script`, a script of the component begins. -/
theorem script_here (h : construct C X = some c) {t : Nat} (ht : ItemsTo C.S X 0 t) (ho : Opens C.S .script t) :
    ∃ s ∈ c.scripts, s.span.start = t := by
  obtain ⟨root, cs, _, H, hm, h1, -⟩ := component_items h
  obtain ⟨cs1, cs2, j, us, _, _, rfl, h2, -⟩ := item_at ht ho.lt hm
  have h7 : run C.S (.not (.ref 7)) t = none := by
    have := item_raw ho
    rw [Pkg17Styling01.run_not (by decide +kernel), ite_eq_right this]
  cases h2 with
  | choiceOk h3 =>
    obtain ⟨-, _, vs, rfl, -⟩ := Pkg02Markup03.ref_vis rule_script (by decide +kernel) h3
    have hmem : PNode.node 9 t j vs ∈ cs1 ++ [PNode.node 9 t j vs] ++ cs2 := by simp
    have hk := Pkg02Markup03.part_complete H.ok (H.part _ hmem)
    exact ⟨_, (h1 _).mpr ⟨t, j, vs, hk, hmem, rfl⟩, by rw [script_eq]⟩
  | choiceNext _ h3 =>
    cases h3 with
    | choiceOk h4 => have := (toRun (okE_ref rfl) h4).2; rw [no_style ho] at this; cases this
    | choiceNext _ h4 =>
      obtain ⟨p, _, _, _, h5, -⟩ := Pkg02Markup02.inv_seq_some h4
      have := (toRun (by decide +kernel) h5).2
      rw [h7] at this; cases this

/-- **source.script.end-tag, inside ECMAScript syntax**: with the model of the ECMAScript parser of Pkg00Front06, where
    the first end tag `k` is in a string literal, a template literal or a block comment of the content (`Inside`), the script ends there
    all the same: its content is rejected with `js_parse_error`, whatever follows the end tag. -/
theorem script_end_inside {F' : Family} {ts : Bool} (hX : ExtSound External.mayBeEmpty S (partsExt F' S ts X)) {t u k : Nat}
    (ht : ItemsTo S (partsExt F' S ts X) 0 t) (h : Head S .script t u) (h1 : S[u]? = some 62) (hk : FirstEnd S (u + 1) k)
    (hin : Inside (F' .module ts) S (u + 1) k) : sourceCode S (partsExt F' S ts X) XTs D F = some "js_parse_error" := by
  refine script_js_parse_error hX ht h h1 hk ?_
  cases hp : partsExt F' S ts X .program (u + 1) with
  | none => rfl
  | some k' =>
    have h2 := program_iff.mp hp
    cases h2.1.unique hk
    rw [Pkg00Front06.inside_fails hin (Nat.le_of_lt hk.2.1.lt)] at h2
    cases h2.2

/-- **source.script.js-parse-error, with the parser of Pkg00Front06**: the content of the script is a *Module* or
    has the code `js_parse_error`, and nothing else decides. -/
theorem script_module_iff {F' : Family} {ts : Bool} (hX : ExtSound External.mayBeEmpty S (partsExt F' S ts X)) {t u k : Nat}
    (ht : ItemsTo S (partsExt F' S ts X) 0 t) (h : Head S .script t u) (h1 : S[u]? = some 62) (hk : FirstEnd S (u + 1) k) :
    (contentOk (F' .module ts) (upTo S k) (u + 1) = false → sourceCode S (partsExt F' S ts X) XTs D F = some "js_parse_error") ∧
    (contentOk (F' .module ts) (upTo S k) (u + 1) = true → ∃ j, k < j ∧ ItemsTo S (partsExt F' S ts X) 0 j) := by
  constructor
  · intro h2
    refine script_js_parse_error hX ht h h1 hk ?_
    cases hp : partsExt F' S ts X .program (u + 1) with
    | none => rfl
    | some k' =>
      have h3 := program_iff.mp hp
      cases h3.1.unique hk
      rw [h2] at h3; cases h3.2
  · intro h2
    obtain ⟨g, hg, h62⟩ := hk.2.1.2
    exact ⟨g + 1, by have := hg.1; omega, script_accepted ht h h1 (program_iff.mpr ⟨hk, h2⟩) hk.2.1 hg h62⟩

/-- **source.script.export-undeclared**: let the content of a top-level `script` element, instance script or module script, be
    the tokens of a *ModuleItemList* with no early error but undeclared exported names. Then the component goes on after its end
    tag, whatever names its `export { x }` clauses mention; with an undeclared name it is no *Module* of ECMA-262. -/
theorem script_export_undeclared {F' : Family} {ts : Bool} {t u k : Nat} (ht : ItemsTo S (partsExt F' S ts X) 0 t)
    (h : Head S .script t u) (h1 : S[u]? = some 62) (hk : FirstEnd S (u + 1) k) {toks : List Pkg00Front05.Tok} {m : Items}
    (h2 : Tokenized (F' .module ts) (upTo S k) ⟨[], [], firstToken (upTo S k) (u + 1)⟩ toks)
    (h3 : (F' .module ts).moduleItems (upTo S k) toks = some m) (h4 : m.error = false) :
    (∃ j, k < j ∧ ItemsTo S (partsExt F' S ts X) 0 j) ∧
      ∀ x, x ∈ m.exported → x ∉ m.declared → isModule (F' .module ts) (upTo S k) (u + 1) = false := by
  obtain ⟨h5, h6, -⟩ := Pkg00Front06.undeclared_export (X := X) (S := S) hk h2 h3 h4
  obtain ⟨g, hg, h62⟩ := hk.2.1.2
  exact ⟨⟨g + 1, by have := hg.1; omega, script_accepted ht h h1 h5 hk.2.1 hg h62⟩, h6⟩

/-! ## The values of static attributes -/

theorem decoded_plain {a b : Nat} (h : 38 ∉ C.cps a b) : C.decoded true a b = C.str a b := by
  have := Pkg02Markup02.decode_append C.refs true (C.cps a b) [] h
  simp only [List.append_nil] at this
  simp only [Ctx.decoded, this, Ctx.str]
  rw [show decodeCharRefs C.refs true [] = [] by simp [decodeCharRefs], List.append_nil]

/-- **source.script.static-attributes, source.static-attribute.value-quotes**: what a static attribute of the tree is.
    Its value is a part of the source text, also when that part has braces: the value `v` to `j` (`ValueAt`), without its first and
    last code points when the first is a quote. Only character references are decoded; without `&` the value is that
    text itself. -/
theorem static_text {i j : Nat} {a : StaticAttribute} (h : AttrText C i j a) :
    ∃ n, NameAt C.S i n ∧ a.name = C.str i n ∧ ((C.S[n]? ≠ some 61 ∧ a.value = none) ∨
      (C.S[n]? = some 61 ∧ ∃ v p q, WsRun C.S (n + 1) v ∧ ValueAt C.S v j ∧
        (QuoteAt C.S v → p = v + 1 ∧ q = j - 1) ∧ (¬ QuoteAt C.S v → p = v ∧ q = j) ∧
        a.value = some (C.decoded true p q) ∧ (38 ∉ C.cps p q → a.value = some (C.str p q)))) := by
  cases h with
  | boolean h1 h2 h3 => subst h3; exact ⟨j, h1, rfl, .inl ⟨h2, rfl⟩⟩
  | @quoted n v h1 h2 h3 h4 h5 h6 =>
    subst h6
    exact ⟨n, h1, rfl, .inr ⟨h2, v, v + 1, j - 1, h3, h4, fun _ => ⟨rfl, rfl⟩, fun h => absurd h5 h, rfl, fun h => by rw [decoded_plain h]⟩⟩
  | @bare n v h1 h2 h3 h4 h5 h6 =>
    subst h6
    exact ⟨n, h1, rfl, .inr ⟨h2, v, v, j, h3, h4, fun h => absurd h h5, fun _ => ⟨rfl, rfl⟩, rfl, fun h => by rw [decoded_plain h]⟩⟩

/-- **source.static-attribute.value-quotes, mismatched quotes**: where the value begins with a quote that does not
    occur again in the source text, the value is the text up to white space or `>`, whatever its last code point is.
    (A later quote of the same kind, also after the `>` of the start tag, would end the value.) -/
theorem value_mismatched {S : Array Nat} {q v w : Nat} (hq : q = 34 ∨ q = 39) (hv : S[v]? = some q)
    (hl : ∀ k, v < k → S[k]? ≠ some q) : ValueAt S v w ↔ Longest BareChar S v w := by
  have h1 : ∀ q' x, (q' = 34 ∨ q' = 39) → ¬ Quoted q' S v x := by
    rintro q' x - ⟨h1, h2, h3, -⟩
    rw [hv] at h2; cases h2
    exact hl _ (by omega) h3
  unfold ValueAt
  constructor
  · rintro (h | h | h)
    · exact absurd h (h1 34 w (.inl rfl))
    · exact absurd h (h1 39 w (.inr rfl))
    · exact h.2.2.2
  · intro h
    refine .inr (.inr ⟨fun x => h1 34 x (.inl rfl), fun x => h1 39 x (.inr rfl), ?_, h⟩)
    rcases Nat.lt_or_ge v w with h2 | h2
    · exact h2
    · have : v = w := Nat.le_antisymm h.1 h2
      subst this
      refine absurd ⟨q, hv, ?_⟩ h.2.2
      rcases hq with rfl | rfl <;> exact ⟨by rw [ws_table]; omega, by omega⟩

theorem AttrAt.unique {S : Array Nat} {i j j' : Nat} (h : AttrAt S i j) (h' : AttrAt S i j') : j = j' := by
  have h1 := (attr_iff i j).mpr (.inl h)
  rw [(attr_iff i j').mpr (.inl h')] at h1
  cases h1; rfl

/-- An attribute of the text is in the list. -/
theorem attr_mem {a i u j : Nat} (h : AttrsTo C.S a i) (hj : AttrAt C.S i j) (hu : C.S[u]? = some 62) :
    ∀ {as}, AttrsRead C a u as → ∃ x ∈ as, AttrText C i j x := by
  have stop : ¬ ∃ j, AttrAt C.S u j := by
    rintro ⟨j, n, hn, -⟩; exact no_name_at hu (fun h => h.2.2.2.2.2 rfl) n hn
  induction h with
  | nil =>
    intro as h
    cases h with
    | nil => exact absurd ⟨_, hj⟩ stop
    | cons h1 h2 h3 h4 =>
      cases (h1.attr h2).unique hj
      exact ⟨_, List.mem_cons_self, h1⟩
  | cons h1 h2 _ ih =>
    intro as h
    cases h with
    | nil => exact absurd ⟨_, h1⟩ stop
    | cons h3 h4 h5 h6 =>
      cases (h3.attr h4).unique h1
      cases h5.unique h2
      obtain ⟨x, hx, h7⟩ := ih hj h6
      exact ⟨x, List.mem_cons_of_mem _ hx, h7⟩

/-- **source.static-attribute.value-quotes, from the source text**: `<script`, any static attributes, and an attribute with
    the name `n` whose value begins with a quote that does not occur again, and ends at `w`. The component has a script there with
    an attribute of that name, whose value is the text between the first and the last code point of the value. -/
theorem static_value_mismatched (h : construct C (bounded C.S X) = some c) {t i n v w q : Nat}
    (ht : ItemsTo C.S (bounded C.S X) 0 t) (hh : Head C.S .script t i) (hn : NameAt C.S i n) (he : C.S[n]? = some 61)
    (hv : WsRun C.S (n + 1) v) (hq : q = 34 ∨ q = 39) (hvq : C.S[v]? = some q) (hl : ∀ k, v < k → C.S[k]? ≠ some q)
    (hw : Longest BareChar C.S v w) (h38 : 38 ∉ C.cps (v + 1) (w - 1)) :
    ∃ s ∈ c.scripts, s.span.start = t ∧ ∃ a ∈ s.attributes, a.name = C.str i n ∧ a.value = some (C.str (v + 1) (w - 1)) := by
  obtain ⟨s, hs, rfl⟩ := script_here h ht hh.1
  obtain ⟨i₀, u, k, h1, h2, h3, h4, -, -⟩ := script_source h hs
  obtain ⟨-, i₁, h5, h6⟩ := hh
  cases h2.unique h5
  have hval := (value_mismatched hq hvq hl).mpr hw
  have hqw : ¬ QuoteAt C.S w := by
    rintro (h | h)
    · exact hw.2.2 ⟨34, h, by rw [ws_table]; omega, by omega⟩
    · exact hw.2.2 ⟨39, h, by rw [ws_table]; omega, by omega⟩
  obtain ⟨a, ha, h7⟩ := attr_mem h6 ⟨n, hn, .inr ⟨he, v, hv, hval⟩, hqw⟩ h4 h3
  refine ⟨s, hs, rfl, a, ha, ?_⟩
  obtain ⟨n', h8, h9, h10⟩ := static_text h7
  cases hn.unique h8
  refine ⟨h9, ?_⟩
  rcases h10 with ⟨h10, -⟩ | ⟨-, v', p, q', h11, -, h12, -, -, h13⟩
  · exact absurd he h10
  · cases hv.unique h11
    obtain ⟨rfl, rfl⟩ := h12 (by rcases hq with rfl | rfl; exact .inl hvq; exact .inr hvq)
    exact h13 h38

/-! ## Items that are not scripts or styles -/

/-- Where the items of the component reach a position at which neither `<script` nor `<style` begins, a node of the
    template or a `<svelte:options>` element begins there. -/
theorem node_here (h : construct C X = some c) {t : Nat} (ht : ItemsTo C.S X 0 t) (hs : t < C.S.size)
    (h1 : ∀ tag, ¬ Opens C.S tag t) : ∃ root j n, NodeCase C X root t j n ∧ (isOptions n = false → n ∈ c.fragment) := by
  obtain ⟨root, cs, _, H, hm, -, -⟩ := component_items h
  obtain ⟨cs1, cs2, j, us, _, _, rfl, h2, -⟩ := item_at ht hs hm
  cases h2 with
  | choiceOk h3 =>
    obtain ⟨-, _, _, h4, -⟩ := (script_iff _ _ _ _).mp h3.toMatch
    obtain ⟨_, ⟨h5, -⟩, -⟩ := (start_iff _ _ _).mp h4
    exact absurd h5 (h1 _)
  | choiceNext _ h3 =>
    cases h3 with
    | choiceOk h4 =>
      have h5 := (toRun (okE_ref rfl) h4).2
      rw [Pkg17Styling01.style_parts] at h5
      obtain ⟨_, h6, -⟩ := Option.bind_eq_some_iff.mp h5
      obtain ⟨_, ⟨h7, -⟩, -⟩ := (start_iff .style _ _).mp h6
      exact absurd h7 (h1 _)
    | choiceNext _ h4 =>
      obtain ⟨p, _, t1, t2, h5, h6, rfl⟩ := Pkg02Markup02.inv_seq_some h4
      have h7 : t1 = [] ∧ p = t := by
        obtain ⟨r', -, hr⟩ := Pkg02Markup02.inv_not h5
        split at hr <;> cases hr; exact ⟨rfl, rfl⟩
      obtain ⟨rfl, rfl⟩ := h7
      obtain ⟨-, _, vs, rfl, -⟩ := Pkg02Markup03.ref_vis (b := rule16) (by decide +kernel) (by decide +kernel) h6
      have hmem : PNode.node 16 p j vs ∈ cs1 ++ ([] ++ [PNode.node 16 p j vs]) ++ cs2 := by simp
      refine ⟨root, j, _, item_case H hmem rfl, fun ho => ?_⟩
      rw [H.fragment]
      exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩, by rw [ho]; rfl⟩

theorem form_ne {f : ElementForm} (h : f ≠ .options) : (f == .options) = false := by
  cases f <;> first | rfl | exact absurd rfl h

/-- The names `script` and `style` as code points. -/
def rawNames : List (List Nat) := [[115, 99, 114, 105, 112, 116], [115, 116, 121, 108, 101]]

theorem opens_tag {t : Nat} {tag : Tag} (h : Opens C.S tag t) : ∃ w ∈ rawNames, TagAt C.S t w := by
  have h0 : ∀ k (hk : k < tag.text.length), C.S[t + k]? = tag.text[k]? := h.1
  have hstop : ∀ {m}, (¬ ∃ c, C.S[m]? = some c ∧ TagChar c) → SvelteSyntax.Pkg15Components01.NameStop C.S m := by
    intro m hm
    rw [Pkg02Markup03.nameStop_iff]
    rintro ⟨d, hd, hp⟩
    refine hm ⟨d, hd, ?_⟩
    simp only [inRanges, Pkg02Markup02.nameEnds, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
      decide_eq_false_iff_not] at hp
    refine ⟨by rw [ws_table]; omega, by omega, by omega⟩
  cases tag with
  | script =>
    refine ⟨[115, 99, 114, 105, 112, 116], by simp [rawNames], h0 0 (by decide), by simp, (litAt_iff _ _).mpr fun k hk => ?_, by decide, hstop h.2⟩
    have := h0 (k + 1) (by simp [Tag.text] at hk ⊢; omega)
    rw [show t + 1 + k = t + (k + 1) by omega, this]; rfl
  | style =>
    refine ⟨[115, 116, 121, 108, 101], by simp [rawNames], h0 0 (by decide), by simp, (litAt_iff _ _).mpr fun k hk => ?_, by decide, hstop h.2⟩
    have := h0 (k + 1) (by simp [Tag.text] at hk ⊢; omega)
    rw [show t + 1 + k = t + (k + 1) by omega, this]; rfl

/-- **source.structure.case-sensitive**: at the top level of a component, a start tag whose name `w` is `script` or `style`
    in another case, such as `<SCRIPT>`, begins an element of the template with the name `w`, and no script or style of the component
    begins there. -/
theorem case_sensitive (h : construct C X = some c) {t : Nat} (ht : ItemsTo C.S X 0 t) {w : List Nat} (hw : TagAt C.S t w)
    (h1 : w.map lowerAscii ∈ rawNames) (h2 : w ∉ rawNames) :
    (∃ e, .element e ∈ c.fragment ∧ e.span.start = t ∧ e.name = cpsToString w) ∧
      (∀ s ∈ c.scripts, s.span.start ≠ t) ∧ ∀ s ∈ c.styles, s.span.start ≠ t := by
  have hno : ∀ tag, ¬ Opens C.S tag t := fun tag ho => by
    obtain ⟨w', h3, h4⟩ := opens_tag ho
    cases hw.unique h4; exact h2 h3
  obtain ⟨a, b, l, rfl, ha, hb⟩ : ∃ a b l, w = a :: b :: l ∧ lowerAscii a = 115 ∧ (lowerAscii b = 99 ∨ lowerAscii b = 116) := by
    simp only [rawNames, List.mem_cons, List.not_mem_nil, or_false] at h1
    match w, h1 with
    | [], h1 => simp at h1
    | [a], h1 => simp at h1
    | a :: b :: l, h1 =>
      simp only [List.map_cons, List.cons.injEq] at h1
      rcases h1 with h1 | h1
      · exact ⟨a, b, l, rfl, h1.1, .inl h1.2.1⟩
      · exact ⟨a, b, l, rfl, h1.1, .inr h1.2.1⟩
  have g1 : C.S[t + 1]? = some a := (Pkg09ControlFlow01.litAt_cons.mp hw.name).1
  have g2 : C.S[t + 1 + 1]? = some b := (Pkg09ControlFlow01.litAt_cons.mp (Pkg09ControlFlow01.litAt_cons.mp hw.name).2).1
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨root, j, n, h3, h4⟩ := node_here h ht (lt_of_get hw.lt) hno
    cases h3 with
    | text h => exact absurd hw.lt (Pkg02Markup03.text_start h).1
    | comment h =>
      have h1 := (Pkg09ControlFlow01.litAt_cons.mp (Pkg09ControlFlow01.litAt_cons.mp (Pkg02Markup03.comment_start h)).2).1
      rw [h1] at g1; cases g1; exact absurd ha (by decide)
    | expressionTag h => have := Pkg02Markup03.expression_start h; rw [hw.lt] at this; cases this
    | @regular e w' m hf hs hst =>
      cases hw.unique hst.tag
      exact ⟨e, h4 (by rw [isOptions, hf]; rfl), by rw [hs], hst.name⟩
    | @other e hf hs ho =>
      rcases ho with ⟨hf', w', hw', hn⟩ | ho
      · cases hw.unique hw'
        exact ⟨e, h4 (by rw [isOptions]; exact form_ne hf'), by rw [hs], hn⟩
      · have h1 := (Pkg09ControlFlow01.litAt_cons.mp (Pkg09ControlFlow01.litAt_cons.mp (Pkg09ControlFlow01.litAt_cons.mp ho).2).2).1
        rw [h1] at g2; cases g2; exact absurd hb (by decide)
    | tag _ _ h => rw [hw.lt] at h; cases h
    | block _ h => rw [hw.lt] at h; cases h
  · rintro s hs rfl
    obtain ⟨root, cs, _, H, -, h5, -⟩ := component_items h
    obtain ⟨i, j, us, hk, hm, rfl⟩ := (h5 s).mp hs
    obtain ⟨u, k, i₀, h6, -, -, -, -, -, -, h8⟩ := script_tree (H.good _ (H.part _ hm)).2.1 hk
    rw [h8] at hno
    exact hno _ h6
  · rintro s hs rfl
    obtain ⟨root, cs, _, H, -, -, h5⟩ := component_items h
    obtain ⟨i, j, us, hk, hm, rfl⟩ := (h5 s).mp hs
    obtain ⟨b, Γ, Γ', hb, hx⟩ := (H.good _ (H.part _ hm)).2.1
    have h6 : Match grammar C.S X (.ref 13) i Γ (some (j, Γ)) := by
      have := Match.ref hb hx.toMatch; simpa [strip] using this
    have h7 := (match_some (okE_ref rfl)).mp h6
    rw [Pkg17Styling01.style_parts] at h7
    obtain ⟨_, h8, -⟩ := Option.bind_eq_some_iff.mp h7
    obtain ⟨_, ⟨h9, -⟩, -⟩ := (start_iff .style _ _).mp h8
    exact hno _ h9

/-! ## The end tag of a style element -/

/-- **source.style.end-tag-gt**: let the content of a top-level `style` element end at `m`, where `</style` is, and let `g` be the position
    after optional white space. With a `>` at `g` the element ends after it. Otherwise, also at the end of the source text, the element ends right
    after `</style`; what follows, the white space included, are the next items of the component. -/
theorem style_end_tag {S : Array Nat} {t u m g : Nat} (ht : ItemsTo S X 0 t) (h : Head S .style t u) (h1 : S[u]? = some 62)
    (hc : Match grammar S X (.ref NT.Css) (u + 1) [] (some (m, [])))
    (he : ∀ k, k < 7 → S[m + k]? = [60, 47, 115, 116, 121, 108, 101][k]?) (hg : WsRun S (m + 7) g) :
    (S[g]? = some 62 → ItemsTo S X 0 (g + 1)) ∧ (S[g]? ≠ some 62 → ItemsTo S X 0 (m + 7) ∧ Match grammar S X (.ref 13) t [] (some (m + 7, []))) := by
  have h2 : run S (.ref 130) (u + 1) = some m := (match_some (okE_ref rfl)).mp hc
  have h3 : run S styleStart t = some (u + 1) := (start_iff .style _ _).mpr ⟨u, h, h1, rfl⟩
  have h4 : litStep S [60, 47, 115, 116, 121, 108, 101] false m = some (m + 7) := by
    simp [litStep, (litAt_iff [60, 47, 115, 116, 121, 108, 101] m).mpr he]
  have h5 : run S (.ref 13) t = some (if S[g]? = some 62 then g + 1 else m + 7) := by
    rw [Pkg17Styling01.style_parts, h3, Option.bind_some, h2, Option.bind_some]
    unfold styleEnd
    simp (disch := decide +kernel) only [Pkg17Styling01.run_seq', Pkg17Styling01.run_opt, Pkg17Styling01.run_lit1, Pkg17Styling01.run_lit2]
    rw [h4, Option.bind_some, (Pkg17Styling01.ws_iff _ _).mpr hg, Option.bind_some]
    unfold ch
    split <;> simp
  have go : ∀ {a b c}, ItemsTo S X a b → Match grammar S X componentItem b [] (some (c, [])) → ItemsTo S X a c := by
    intro a b c h
    induction h with
    | refl => exact fun h => .step h .refl
    | step h1 _ ih => exact fun h => .step h1 (ih h)
  have h6 := go ht (style_item (X := X) h3 _ h5)
  constructor
  · intro h7; rwa [ite_eq_left h7] at h6
  · intro h7
    rw [ite_eq_right h7] at h6 h5
    exact ⟨h6, (match_some (okE_ref rfl)).mpr h5⟩

/-- **source.style.end-tag-gt, the text after the end tag**: in an accepted component, where `</style` without `>` is followed by a
    code point other than `<` and `{`, white space or not, a text node of the template begins right after `</style`, and reaches to the next `<` or
    `{` or to the end of the source text. So `x` in `<style>p{}</stylex` is a text of the template. -/
theorem style_end_text (h : construct C X = some c) {t u m g d : Nat} (ht : ItemsTo C.S X 0 t) (hh : Head C.S .style t u)
    (h1 : C.S[u]? = some 62) (hc : Match grammar C.S X (.ref NT.Css) (u + 1) [] (some (m, [])))
    (he : ∀ k, k < 7 → C.S[m + k]? = [60, 47, 115, 116, 121, 108, 101][k]?) (hg : WsRun C.S (m + 7) g) (h2 : C.S[g]? ≠ some 62)
    (hd : C.S[m + 7]? = some d) (hd' : d ≠ 60 ∧ d ≠ 123) :
    ∃ j x, Longest (fun c => c ≠ 60 ∧ c ≠ 123) C.S (m + 7) j ∧ Node.text x ∈ c.fragment ∧ x.span = ⟨m + 7, j⟩ ∧ x.raw = C.str (m + 7) j := by
  have h3 := ((style_end_tag ht hh h1 hc he hg).2 h2).1
  have hno : ∀ tag, ¬ Opens C.S tag (m + 7) := fun tag ho => by
    have := ho.1 0 (by cases tag <;> decide)
    simp only [Nat.add_zero, hd] at this
    cases tag <;> cases this <;> exact hd'.1 rfl
  obtain ⟨root, j, n, h4, h5⟩ := node_here h h3 (lt_of_get hd) hno
  have lt60 : C.S[m + 7]? ≠ some 60 := by rw [hd]; simpa using hd'.1
  have lt123 : C.S[m + 7]? ≠ some 123 := by rw [hd]; simpa using hd'.2
  cases h4 with
  | text hx =>
    obtain ⟨b, Γ, Γ', hb, hx⟩ := hx
    rw [show grammar.rules[NT.Text]? = some rule17 by decide +kernel] at hb; cases hb
    have h6 := Pkg02Markup02.inv_plus hx
    have h7 := toRun (S := C.S) (X := X) (e := .seq (.cls true [(60, 60), (123, 123)]) (.star (.cls true [(60, 60), (123, 123)]))) (by decide +kernel) h6
    have h8 := h7.2
    rw [Pkg17Styling01.run_seq' (by decide +kernel), plus_cls] at h8
    refine ⟨j, _, (Longest.congr fun c => ?_).mp h8.2, h5 rfl, rfl, rfl⟩
    simp only [inRanges, List.any_cons, List.any_nil, Bool.or_false, bne_iff_ne, ne_eq, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq]
    omega
  | comment hx => exact absurd (Pkg09ControlFlow01.litAt_cons.mp (Pkg02Markup03.comment_start hx)).1 lt60
  | expressionTag hx => exact absurd (Pkg02Markup03.expression_start hx) lt123
  | regular _ _ hst => exact absurd hst.tag.lt lt60
  | other _ _ ho => exact absurd ho.lt lt60
  | tag _ _ h => exact absurd h lt123
  | block _ h => exact absurd h lt123

/-- **source.style.end-tag-gt, the style**: the element is a style of the component. -/
theorem style_here (h : construct C X = some c) {t : Nat} (ht : ItemsTo C.S X 0 t) (ho : Opens C.S .style t) :
    ∃ s ∈ c.styles, s.span.start = t ∧ Match grammar C.S X (.ref 13) t [] (some (s.span.stop, [])) := by
  obtain ⟨root, cs, _, H, hm, -, h1⟩ := component_items h
  obtain ⟨cs1, cs2, j, us, _, _, rfl, h2, -⟩ := item_at ht ho.lt hm
  have h7 : run C.S (.not (.ref 7)) t = none := by
    rw [Pkg17Styling01.run_not (by decide +kernel), ite_eq_right (item_raw ho)]
  cases h2 with
  | choiceOk h3 =>
    obtain ⟨-, _, _, h4, -⟩ := (script_iff _ _ _ _).mp h3.toMatch
    obtain ⟨_, ⟨h5, -⟩, -⟩ := (start_iff _ _ _).mp h4
    cases opens_unique ho h5
  | choiceNext _ h3 =>
    cases h3 with
    | choiceOk h4 =>
      have h8 := (toRun (okE_ref rfl) h4).2
      obtain ⟨-, _, vs, rfl, -⟩ := Pkg02Markup03.ref_vis (b := rule13) (by decide +kernel) (by decide +kernel) h4
      have hmem : PNode.node 13 t j vs ∈ cs1 ++ [PNode.node 13 t j vs] ++ cs2 := by simp
      have hk := Pkg02Markup03.part_complete H.ok (H.part _ hmem)
      have hsp : (style C (.node 13 t j vs) hk).span = ⟨t, j⟩ := by unfold style; rfl
      exact ⟨_, (h1 _).mpr ⟨t, j, vs, hk, hmem, rfl⟩, by rw [hsp], by rw [hsp]; exact (match_some (okE_ref rfl)).mpr h8⟩
    | choiceNext _ h4 =>
      obtain ⟨p, _, _, _, h5, -⟩ := Pkg02Markup02.inv_seq_some h4
      have := (toRun (by decide +kernel) h5).2
      rw [h7] at this; cases this

end accepted

end SvelteSyntax.Pkg01SourceText07
