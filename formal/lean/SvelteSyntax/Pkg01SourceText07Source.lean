/-
  Annex D.4 (SvelteSyntax), work package 01-source-text-07: the code of the first syntax error of a
  component whose first error is in a top-level `script`, `style` or `<svelte:options>` element
  (`sourceCode`, the definition that the command `source-code` runs).
-/
import SvelteSyntax.Pkg01SourceText07Options

namespace SvelteSyntax.Pkg01SourceText07

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Full
open SvelteSyntax.Pkg00Front01 (WhiteSpace WsAt WsRun)
open SvelteSyntax.Pkg02Markup01 (afterWs afterWs_eq match_ws fails_of_text fails_of_end withRetry Rejected
  SlashOracle withRetry_other withRetry_js)
open SvelteSyntax.Pkg17Styling01 (run wsRun_self componentItem ItemsTo ref_env)
open SvelteSyntax.Pkg17Styling02 (runB runB_eq)
open SvelteSyntax.Pkg09ControlFlow01 (seq_some lit_some ref_some ref_none lit_run lit_norun litAt_cons nameEnd_cases)
open SvelteSyntax.Pkg15Components01 (Letters compName_of)
open SvelteSyntax.Pkg00Front05 (lt_of_get)
open SvelteSyntax.ScriptCode (componentSyntaxCode)

variable {S : Array Nat} {X : Ext}

/-- The code of the first error in the top-level element at `t`, if a `script`, `style` or
    `<svelte:options>` element begins there. -/
def codeAt (S : Array Nat) (X : Ext) (t : Nat) : Option String :=
  if opens S .script t then tagCode S X .script t
  else if opens S .style t then tagCode S X .style t
  else if optionsOpen S t then optionsCode S X t else none

/-- The code of the element where the match of `Component` stops (sec-component-syntax). -/
def structureCode (S : Array Nat) (X : Ext) : Option String :=
  (ScriptCode.endOf S X (.ref goal) 0).bind (codeAt S X)

/-- **The code of the syntax error of a component** (sec-grammar-notation-syntax-errors), or `none`
    if there is none: that of `structureCode` where the first error is in a top-level `script`,
    `style` or `<svelte:options>` element, with the retry of notation.syntax-error.ts-retry, else
    that of `componentSyntaxCode`. -/
def sourceCode (S : Array Nat) (X : Ext) (XTs : Option Ext) (D : DeclOracle) (F : SlashOracle) : Option String :=
  (componentSyntaxCode S X XTs D F).map fun c =>
    match structureCode S X with
    | some c' => withRetry S X XTs c'
    | none => c

/-- `sourceCode` gives a code for the same source texts as the classifier of all syntax errors, so
    that it accepts the same components. -/
theorem sourceCode_isSome (XTs : Option Ext) (D : DeclOracle) (F : SlashOracle) :
    (sourceCode S X XTs D F).isSome = (Pkg02Markup01.markupSyntaxCode S X XTs D F).isSome := by
  simp [sourceCode, ScriptCode.componentSyntaxCode_isSome]

/-- The code of a component whose items are matched up to `t`, where no item matches. -/
theorem source_stuck (hX : ExtSound External.mayBeEmpty S X) (XTs : Option Ext) (D : DeclOracle) (F : SlashOracle)
    {t : Nat} {code : String} (ht : ItemsTo S X 0 t) (hs : t < S.size) (h : Match grammar S X componentItem t [] none)
    (hc : codeAt S X t = some code) : sourceCode S X XTs D F = some (withRetry S X XTs code) := by
  obtain ⟨h1, h2⟩ := stuck hX ht hs h
  have h3 := rejected_isSome hX h2 XTs D F
  unfold sourceCode structureCode
  rw [h1]
  simp only [Option.bind_some, hc]
  cases h4 : componentSyntaxCode S X XTs D F with
  | none => rw [h4] at h3; cases h3
  | some c => rfl

/-- **The first error in a top-level `script` or `style` element is the code of the component**
    (sec-script-element, sec-style-element), for every position `t` that the items of the component
    reach. -/
theorem source_tag (hX : ExtSound External.mayBeEmpty S X) (XTs : Option Ext) (D : DeclOracle) (F : SlashOracle)
    {tag : Tag} {t : Nat} {code : String} (ht : ItemsTo S X 0 t) (ho : Opens S tag t)
    (h : tagCode S X tag t = some code) : sourceCode S X XTs D F = some (withRetry S X XTs code) := by
  refine source_stuck hX XTs D F ht ho.lt (tag_fails hX ho h) ?_
  have h1 := (opens_iff tag t).mpr ho
  unfold codeAt
  cases tag with
  | script => rw [ite_eq_left h1, h]
  | style =>
    have h2 : ¬ opens S .script t = true := fun h2 => by cases opens_unique ho ((opens_iff _ _).mp h2)
    rw [ite_eq_right h2, ite_eq_left h1, h]

/-! ## The start tag of `<svelte:options>` in Match -/

theorem startTag_rule : grammar.rules[NT.StartTag]? =
    some (.seq (.star (.seq (.ref 0) (.ref NT.StartTagItem))) (.ref 0)) := by decide +kernel

theorem items_star {a i : Nat} (h : ItemsRead S X a i) {r : Option (Nat × Env)}
    (hr : Match grammar S X (.star (.seq (.ref 0) (.ref NT.StartTagItem))) i [] r) :
    Match grammar S X (.star (.seq (.ref 0) (.ref NT.StartTagItem))) a [] r := by
  induction h with
  | nil => exact hr
  | cons h1 h2 _ ih => exact .starStep (.seqOk (match_ws h1 []) h2) (ih hr)

/-- The start tag of the grammar ends before the `=` of an open value (sec-attributes-syntax). -/
theorem start_open (hX : ExtSound External.mayBeEmpty S X) {a i k n u : Nat} (hi : ItemsRead S X a i)
    (hk : WsRun S i k) (hk' : S[k]? ≠ some 123) (hn : NameAt S k n) (hu : WsRun S n u) (ho : OpenValue S X u) :
    Match grammar S X (.ref NT.StartTag) a [] (some (u, [])) := by
  obtain ⟨j, h1, h2⟩ := open_item hX hn hu ho hk'
  have h3 : Match grammar S X (.ref NT.StartTagItem) u [] none :=
    fails_of_text hX (cs := [61]) (fun o c h => by
      cases o with
      | zero => cases h; exact ho.1
      | succ o => simp at h) 40 (by decide +kernel) []
  exact .ref startTag_rule (.seqOk (items_star hi (.starStep (.seqOk (match_ws hk []) h1)
    (.starDone (.seqOk (match_ws h2 []) h3)))) (match_ws h2 []))

/-- An item of a start tag is not empty. -/
theorem item_progress (hX : ExtSound External.mayBeEmpty S X) {a k j : Nat} (h : WsRun S a k)
    (h1 : Match grammar S X (.ref NT.StartTagItem) k [] (some (j, []))) : a < j := by
  have h2 := h1.le hX rfl
  have h3 := h.1
  rcases Nat.lt_or_ge a j with h4 | h4
  · exact h4
  · have hj : j = a := by omega
    subst hj
    have hm : Match grammar S X (.seq (.ref 0) (.ref NT.StartTagItem)) j [] (some (j, [])) := .seqOk (match_ws h []) h1
    exact absurd (hm.nullable hX rfl) (grammar_wellFormed.noNullableRepetition _ _ startTag_rule).1.1

theorem quoteOpen_of (hX : ExtSound External.mayBeEmpty S X) {q p : Nat} (hq : q ≠ 123) (h : Chunks S X q p S.size) :
    ∀ n, S.size - p < n → quoteOpen S X q n p = true := by
  generalize he : S.size = e at h
  induction h with
  | nil =>
    intro n hn
    cases n with
    | zero => omega
    | succ n => unfold quoteOpen; rw [ite_eq_left (by omega)]
  | @char p c e h1 h2 h3 _ ih =>
    intro n hn
    have := lt_of_get h1
    cases n with
    | zero => omega
    | succ n =>
      unfold quoteOpen
      rw [ite_eq_right (by omega), ite_eq_right (by rw [h1]; simpa using h2), ite_eq_right (by rw [h1]; simpa using h3)]
      exact ih he n (by omega)
  | @expr p p' e h1 _ ih =>
    intro n hn
    have h123 : S[p]? = some 123 := by
      cases hc : decide (S[p]? = some 123) with
      | true => simpa using hc
      | false => cases h1.det (expr_none [] (by simpa using hc))
    have := lt_of_get h123
    have hlt : p < p' := by
      obtain ⟨-, Γ₁, h2⟩ := ref_some (b := rule64) (by decide +kernel) h1
      obtain ⟨a, Γa, h3, h4⟩ := seq_some h2
      obtain ⟨-, rfl, -⟩ := lit_some h3
      have := h4.le hX rfl
      simp at this; omega
    cases n with
    | zero => omega
    | succ n =>
      unfold quoteOpen
      rw [ite_eq_right (by omega), ite_eq_right (by rw [h123]; simpa using Ne.symm hq), ite_eq_left h123,
        endOf_of hX (by decide +kernel) (Nat.le_of_lt this) h1]
      exact ih he n (by omega)

theorem openValue_of (hX : ExtSound External.mayBeEmpty S X) {u : Nat} (h : OpenValue S X u) : openValue S X u = true := by
  obtain ⟨h1, v, hv, h2⟩ := h
  unfold openValue
  rw [h1, afterWs_eq hv]
  rcases h2 with rfl | ⟨q, hq, h3, h4⟩
  · simp
  · have h5 := quoteOpen_of hX (by rcases hq with rfl | rfl <;> decide) h4 (S.size + 1) (by omega)
    rcases hq with rfl | rfl <;> simp [h3, h5]

attribute [local irreducible] runB

/-- The reader finds the open value behind the items (options.element.eof). -/
theorem itemOpen_of (hX : ExtSound External.mayBeEmpty S X) {a i : Nat} (h : ItemsRead S X a i) (hi : i < S.size)
    (hv : ∀ n, itemOpen S X (n + 1) i = true) : ∀ n, S.size - a < n → itemOpen S X n a = true := by
  induction h with
  | nil =>
    intro n hn
    cases n with
    | zero => omega
    | succ n => exact hv n
  | @cons a k j i h1 h2 h3 ih =>
    intro n hn
    have h4 := item_progress hX h1 h2
    have h5 := h2.le hX rfl
    have h6 : ∀ {a i}, ItemsRead S X a i → a ≤ i := by
      intro a i h
      induction h with
      | nil => exact Nat.le_refl _
      | cons h1 h2 _ ih => have := item_progress hX h1 h2; omega
    have h7 := h6 h3
    cases n with
    | zero => omega
    | succ n =>
      unfold itemOpen
      split
      · rfl
      · rw [afterWs_eq h1, endOf_of hX (by decide +kernel) (by omega) h2]
        exact ih hi hv n (by omega)

/-- **`optionsCode` where the source text ends in the start tag** (options.element.eof). -/
theorem options_cut_code (hX : ExtSound External.mayBeEmpty S X) {t : Nat} (ht : t + 15 ≤ S.size) (h : OptionsCut S X t) :
    optionsCode S X t = some "unexpected_eof" := by
  unfold optionsCode
  cases h with
  | items h => rw [endOf_of hX (by decide +kernel) ht h]; simp only [ite_eq_left (Nat.le_refl _)]
  | @value i k n u h1 h2 h3 h4 h5 h6 =>
    rw [endOf_of hX (by decide +kernel) ht (start_open hX h1 h2 h3 h4 h5 h6)]
    have hu := lt_of_get h6.1
    have h7 : itemOpen S X (S.size + 1) (t + 15) = true := by
      have := h2.1; have := h4.1; have := h5.1
      refine itemOpen_of hX h1 (by omega) (fun n => ?_) _ (by omega)
      unfold itemOpen
      rw [afterWs_eq h2, runB_name, (name_iff _ _).mpr h4]
      simp only [Option.any_some, afterWs_eq h5, openValue_of hX h6, h3, ne_eq, not_false_eq_true, and_self, ite_true]
    simp only [ite_eq_right (Nat.not_le.mpr hu), h6.1, h7]
    simp

/-- **`optionsCode` where the content reaches the end of the source text** (options.element.unclosed). -/
theorem options_open_code (hX : ExtSound External.mayBeEmpty S X) {t u : Nat} (ht : t + 15 ≤ S.size)
    (h : Match grammar S X (.ref NT.StartTag) (t + 15) [] (some (u, []))) (hu : S[u]? = some 62)
    (hw : Match grammar S X (.ref NT.Fragment) (u + 1) [] (some (S.size, []))) :
    optionsCode S X t = some "block_unclosed" := by
  have h1 := lt_of_get hu
  unfold optionsCode
  rw [endOf_of hX (by decide +kernel) ht h]
  simp only [ite_eq_right (Nat.not_le.mpr h1), ite_eq_left hu]
  rw [endOf_of hX (by decide +kernel) h1 hw]
  simp

/-- **`optionsCode` where an end tag follows the content** (options.element.unclosed): the code of that end tag. -/
theorem options_end_code (hX : ExtSound External.mayBeEmpty S X) {t u w : Nat} (ht : t + 15 ≤ S.size)
    (h : Match grammar S X (.ref NT.StartTag) (t + 15) [] (some (u, []))) (hu : S[u]? = some 62)
    (hw : Match grammar S X (.ref NT.Fragment) (u + 1) [] (some (w, []))) (he : litAt S false [60, 47] w = true) :
    optionsCode S X t = some (Pkg02Markup01.endTagCode S w (lastAfter S X (u + 1))) := by
  have h1 := lt_of_get hu
  have h2 := lt_of_get (litAt_cons.mp he).1
  unfold optionsCode
  rw [endOf_of hX (by decide +kernel) ht h]
  simp only [ite_eq_right (Nat.not_le.mpr h1), ite_eq_left hu]
  rw [endOf_of hX (by decide +kernel) h1 hw]
  simp only [ite_eq_right (Nat.not_le.mpr h2), he, ite_true]

/-! ## No other item matches at `<svelte:options` -/

/-- The code points of `</svelte:options`. -/
def closeText : List Nat := [60, 47, 115, 118, 101, 108, 116, 101, 58, 111, 112, 116, 105, 111, 110, 115]

theorem OptionsOpen.get {t : Nat} (h : OptionsOpen S t) (o c : Nat) (hc : optionsText[o]? = some c) :
    S[t + o]? = some c := by
  have ho : o < optionsText.length := by
    rcases Nat.lt_or_ge o optionsText.length with h' | h'
    · exact h'
    · rw [List.getElem?_eq_none h'] at hc; cases hc
  rw [h.1 o ho, hc]

theorem OptionsOpen.lt {t : Nat} (h : OptionsOpen S t) : t + 14 < S.size := lt_of_get (h.get 14 115 rfl)

/-- **Where neither `/>` nor `>`, a content and an end tag follow the start tag of a
    `<svelte:options>` element, no item of the component matches** (sec-svelte-options-syntax,
    sec-component-syntax): the names of the other elements exclude `svelte:options`. -/
theorem options_none (hX : ExtSound External.mayBeEmpty S X) (hL : Letters S X) {t u : Nat} (ho : OptionsOpen S t)
    (h : Match grammar S X (.ref NT.StartTag) (t + 15) [] (some (u, []))) (h1 : litAt S false [47, 62] u = false)
    (h2 : S[u]? = some 62 → ∃ w, Match grammar S X (.ref NT.Fragment) (u + 1) [] (some (w, [])) ∧
      litAt S false closeText w = false) :
    Match grammar S X componentItem t [] none := by
  have known : ∀ {e : Expr}, Pkg02Markup01.evalKnown grammar (fun _ _ => false) (Pkg02Markup01.knownText optionsText false) 60 e 0 = some none →
      Match grammar S X e t [] none := fun h => fails_of_text hX (cs := optionsText) ho.get 60 h []
  have hl : litAt S false optionsText t = true := (litAt_iff _ _).mpr ho.1
  have h8 : Match grammar S X (.ref 8) (t + 15) [] none :=
    (Pkg17Styling01.match_none (Pkg17Styling01.okE_ref rfl)).mpr ((tagChar_none _).mpr ho.2)
  have x14 : Match grammar S X (.ref 14) t [] none := by
    refine .ref (r := none) (b := rule14) (by decide +kernel) (.seqOk (lit_run (cs := optionsText) hl)
      (.seqOk (Match.not (r := none) h8) (.seqOk h (.choiceNext (lit_norun h1) ?_))))
    by_cases hu : S[u]? = some 62
    · obtain ⟨w, h3, h4⟩ := h2 hu
      exact .seqOk (lit_run (cs := [62]) (by simp [litAt, hu])) (.seqOk h3 (.seqFail (lit_norun h4)))
    · exact .seqFail (lit_norun (by
        cases hc : litAt S false [62] u with
        | false => rfl
        | true => exact absurd (litAt_cons.mp hc).1 hu))
  have x125 : Match grammar S X (.ref 125) t [] none := by
    have h23 : ∃ p, Match grammar S X (.ref 23) (t + 15) [] (some p) := by
      rcases nameEnd_cases (S := S) (X := X) (t + 15) [] with ⟨h, -⟩ | ⟨-, p, hp⟩
      · exact h
      · cases h8.det hp
    obtain ⟨p, hp⟩ := h23
    refine .ref (r := none) (b := rule125) (by decide +kernel) (.seqFail (Match.and (r := none)
      (.seqOk (lit_run (cs := [60, 115, 118, 101, 108, 116, 101, 58]) ?_)
        (Match.not (r := some p) (.seqOk (lit_run (cs := [111, 112, 116, 105, 111, 110, 115]) ?_) hp)))))
    · exact (litAt_iff _ _).mpr fun k hk => by
        rw [ho.1 k (by simp [optionsText] at hk ⊢; omega)]
        exact List.getElem?_append_left (l₁ := [60, 115, 118, 101, 108, 116, 101, 58]) (l₂ := [111, 112, 116, 105, 111, 110, 115]) hk
    · refine (litAt_iff _ _).mpr fun k hk => ?_
      have := ho.1 (8 + k) (by simp [optionsText] at hk ⊢; omega)
      rw [show t + (8 + k) = t + 8 + k by omega] at this
      refine Eq.trans this ?_
      exact (List.getElem?_append_right (l₁ := [60, 115, 118, 101, 108, 116, 101, 58]) (l₂ := [111, 112, 116, 105, 111, 110, 115]) (i := 8 + k) (by simp)).trans (by simp)
  have x118 : Match grammar S X (.ref 118) t [] none :=
    .ref (r := none) (b := rule118) (by decide +kernel) (.choiceNext (known (by decide +kernel)) (.choiceNext (known (by decide +kernel))
      (.choiceNext (known (by decide +kernel)) (.choiceNext (known (by decide +kernel)) (.choiceNext (known (by decide +kernel))
      (.choiceNext (known (by decide +kernel)) (.choiceNext (known (by decide +kernel)) (.choiceNext (known (by decide +kernel))
      (.choiceNext (known (by decide +kernel)) x125)))))))))
  have x29 : Match grammar S X (.ref 29) (t + 1) [] none := by
    obtain ⟨r, hr⟩ := result hX (n := 29) (t := t + 1) (by decide +kernel) (by have := ho.lt; omega) []
    cases r with
    | none => exact hr
    | some p =>
      obtain ⟨m, hm⟩ := compName_of hL (k := p.1) (Γ₁ := p.2) hr
      have h3 := hm.not_svelte
      have h4 : litAt S false Pkg09ControlFlow01.kSvelte (t + 1) = true := (litAt_iff _ _).mpr fun k hk => by
        have := ho.1 (k + 1) (by simp [optionsText, Pkg09ControlFlow01.kSvelte] at hk ⊢; omega)
        rw [show t + 1 + k = t + (k + 1) by omega, this]
        exact List.getElem?_append_left (l₁ := Pkg09ControlFlow01.kSvelte) (l₂ := [111, 112, 116, 105, 111, 110, 115]) hk
      rw [h3] at h4; cases h4
  have x117 : Match grammar S X (.ref 117) t [] none :=
    .ref (r := none) (b := rule117) (by decide +kernel) (.seqOk (lit_run (cs := [60]) ((litAt_cons).mpr ⟨ho.get 0 60 rfl, rfl⟩))
      (.seqFail (Match.and (r := none) x29)))
  have x21 : Match grammar S X (.ref 21) t [] none :=
    .ref (r := none) (b := rule21) (by decide +kernel) (.choiceNext x14 (.choiceNext x118 (.choiceNext x117 (known (by decide +kernel)))))
  have x16 : Match grammar S X (.ref 16) t [] none :=
    .ref (r := none) (b := rule16) (by decide +kernel) (.choiceNext (known (by decide +kernel)) (.choiceNext (known (by decide +kernel))
      (.choiceNext x21 (.choiceNext (known (by decide +kernel)) (.choiceNext (known (by decide +kernel)) (known (by decide +kernel)))))))
  exact .choiceNext (known (by decide +kernel)) (.choiceNext (known (by decide +kernel))
    (.seqOk (Match.not (r := none) (known (by decide +kernel))) x16))

theorem codeAt_options {t : Nat} (ho : OptionsOpen S t) : codeAt S X t = optionsCode S X t := by
  have h2 := ho.get 2 118 rfl
  have h1 : ∀ tag, ¬ opens S tag t = true := fun tag h => by
    have h3 := ((opens_iff tag t).mp h).1 2 (by cases tag <;> decide)
    rw [h2] at h3
    cases tag <;> cases h3
  unfold codeAt
  rw [ite_eq_right (h1 _), ite_eq_right (h1 _), ite_eq_left]
  unfold optionsOpen
  rw [runB_eq S rfl, (litAt_iff _ _).mpr ho.1, (tagChar_none _).mpr ho.2]; rfl

/-- **The source text ends inside the start tag of a `<svelte:options>` element**
    (options.element.eof): for every position that the items of the component reach, the component is
    not matched and its code is `unexpected_eof`. -/
theorem source_options_cut (hX : ExtSound External.mayBeEmpty S X) (hL : Letters S X) (XTs : Option Ext) (D : DeclOracle)
    (F : SlashOracle) {t : Nat} (ht : ItemsTo S X 0 t) (ho : OptionsOpen S t) (h : OptionsCut S X t) :
    sourceCode S X XTs D F = some "unexpected_eof" := by
  have hlt := ho.lt
  have hn : Match grammar S X componentItem t [] none := by
    cases h with
    | items h => exact options_none hX hL ho h (by simp [litAt]) (by simp)
    | value h1 h2 h3 h4 h5 h6 =>
      exact options_none hX hL ho (start_open hX h1 h2 h3 h4 h5 h6) (by simp [litAt, h6.1]) (by simp [h6.1])
  rw [source_stuck hX XTs D F ht (by omega) hn (by rw [codeAt_options ho, options_cut_code hX (by omega) h]),
    withRetry_other XTs (by decide) (by decide)]

/-- **A `<svelte:options>` element whose content reaches the end of the source text**
    (options.element.unclosed): the code is `block_unclosed`, whatever the content is. -/
theorem source_options_open (hX : ExtSound External.mayBeEmpty S X) (hL : Letters S X) (XTs : Option Ext) (D : DeclOracle)
    (F : SlashOracle) {t u : Nat} (ht : ItemsTo S X 0 t) (ho : OptionsOpen S t)
    (h : Match grammar S X (.ref NT.StartTag) (t + 15) [] (some (u, []))) (hu : S[u]? = some 62)
    (hw : Match grammar S X (.ref NT.Fragment) (u + 1) [] (some (S.size, []))) :
    sourceCode S X XTs D F = some "block_unclosed" := by
  have hlt := ho.lt
  rw [source_stuck hX XTs D F ht (by omega) (options_none hX hL ho h (by simp [litAt, hu]) fun _ => ⟨_, hw, by simp [closeText, litAt]⟩)
      (by rw [codeAt_options ho, options_open_code hX (by omega) h hu hw]),
    withRetry_other XTs (by decide) (by decide)]

/-- **An end tag after the content of a `<svelte:options>` element that does not close it**
    (options.element.unclosed): the code is that of the end tag. -/
theorem source_options_end (hX : ExtSound External.mayBeEmpty S X) (hL : Letters S X) (XTs : Option Ext) (D : DeclOracle)
    (F : SlashOracle) {t u w : Nat} (ht : ItemsTo S X 0 t) (ho : OptionsOpen S t)
    (h : Match grammar S X (.ref NT.StartTag) (t + 15) [] (some (u, []))) (hu : S[u]? = some 62)
    (hw : Match grammar S X (.ref NT.Fragment) (u + 1) [] (some (w, []))) (he : litAt S false [60, 47] w = true)
    (hc : litAt S false closeText w = false) :
    sourceCode S X XTs D F = some (withRetry S X XTs (Pkg02Markup01.endTagCode S w (lastAfter S X (u + 1)))) := by
  have hlt := ho.lt
  exact source_stuck hX XTs D F ht (by omega) (options_none hX hL ho h (by simp [litAt, hu]) fun _ => ⟨_, hw, hc⟩)
    (by rw [codeAt_options ho, options_end_code hX (by omega) h hu hw he])

end SvelteSyntax.Pkg01SourceText07
