/-
  Annex D.4 (SvelteSyntax), work package 02-markup-01: the requirements of chapter 02 about syntax
  errors and their codes.

  Every statement about a code has the same form. The construct is given by a place that the match of
  the source text reaches (`Reaches`, a statement about Match alone) and by the text there; the
  position where the source text stops being matchable is the one that the text determines
  (`StopsAt`; at the end of the source text it is proved, `stops_end`); and `OneError` says that the
  grammar rejects the source text and that no other error comes before this one. The conclusion is
  the code of `syntaxCode`, the classifier that the command `syntax-code` runs, for every source
  text and all answers of the external nonterminals. Where a requirement says that a construct is a
  syntax error, a second theorem proves that its production does not match there.
-/
import SvelteSyntax.Pkg02Markup01Base

namespace SvelteSyntax.Pkg02Markup01

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.RowsFail SvelteSyntax.Pkg00Front01

variable {S : Array Nat} {X : Ext}

/-- **The source text has no other error before the one of the `n`th rule at `p`**
    (sec-grammar-notation-syntax-errors): the grammar rejects it, no declaration tag has an error
    (sec-externallexicaldeclaration), and no construct of an earlier rule is being read at `p`. That
    the grammar rejects the source text is assumed only for `p` at its end: a source text that stops
    being matchable before its end is rejected (`rejected_of_stops`). -/
structure OneError (S : Array Nat) (X : Ext) (D : DeclOracle) (p n : Nat) : Prop where
  rejected : p = S.size → Rejected S X
  noDecl : NoDeclError S X D
  before : Before S X p n

theorem OneError.rej {D : DeclOracle} {p n : Nat} (hX : ExtSound External.mayBeEmpty S X)
    (h : OneError S X D p n) (hs : StopsAt S X p) : Rejected S X := by
  obtain ⟨⟨y, hy⟩, -⟩ := id hs
  rcases Nat.lt_or_eq_of_le (hy.le hX) with hlt | he
  · exact rejected_of_stops hs hlt
  · exact h.rejected he

/-- `code_of_rule` for a failure given by its invocations and what was expected, and a rule that
    looks at nothing else. -/
theorem code_of_failure (hX : ExtSound External.mayBeEmpty S X) {XTs : Option Ext} {D : DeclOracle}
    {p n : Nat} (hs : StopsAt S X p) (h : OneError S X D p n) {r : FailureL → Option String}
    {c : String} (hr : (rules S X p)[n]? = some r) {s ex} (hf : FailsIn S X p s ex)
    (hc : ∀ L, r { fail := { expected := ex, stack := s }, last := L } = some c)
    (hu : ∀ y c', r y = some c' → c' = c) :
    syntaxCode S X XTs D = some (withRetry S X XTs c) := by
  obtain ⟨L, hf⟩ := hf
  exact code_of_rule hX h.noDecl hs (.inl (h.rej hX hs)) hr h.before ⟨_, hf, hc L⟩
    (fun y _ c' => hu y c')

/-! ## Repetitions up to a delimiter -/

/-- `(!e .)*` (the content of a comment and of a nested `script` or `style` element, sec-match
    step 10): it ends at the first position from `j` on where `e` matches, or at the end of the
    source text. `P` says where `e` matches. -/
theorem until_match {e : Expr} {Γ : Env} (P : Nat → Prop)
    (hP : ∀ m, P m → ∃ r, Match grammar S X e m Γ (some r))
    (hn : ∀ m, ¬ P m → Match grammar S X e m Γ none) (j : Nat) (hj : j ≤ S.size) :
    ∃ k, j ≤ k ∧ k ≤ S.size ∧ Match grammar S X (.star (.seq (.not e) .any)) j Γ (some (k, Γ)) ∧
      (∀ m, j ≤ m → m < k → ¬ P m) ∧ (P k ∨ k = S.size) := by
  by_cases h : P j
  · obtain ⟨r, hr⟩ := hP j h
    exact ⟨j, Nat.le_refl _, hj, .starDone (.seqFail (by simpa using Match.not hr)),
      fun m h1 h2 => absurd h2 (Nat.not_lt.mpr h1), .inl h⟩
  · have hnot : Match grammar S X (.not e) j Γ (some (j, Γ)) := by simpa using Match.not (hn j h)
    by_cases hlt : j < S.size
    · obtain ⟨k, h1, h2, h3, h4, h5⟩ := until_match P hP hn (j + 1) hlt
      have hany : Match grammar S X .any j Γ (some (j + 1, Γ)) := by
        have := @Match.any grammar S X j Γ
        simpa [anyStep, hlt] using this
      refine ⟨k, by omega, h2, .starStep (.seqOk hnot hany) h3, fun m hm1 hm2 => ?_, h5⟩
      rcases Nat.lt_or_eq_of_le hm1 with hm1 | rfl
      · exact h4 m hm1 hm2
      · exact h
    · have hany : Match grammar S X .any j Γ none := by
        have := @Match.any grammar S X j Γ
        simpa [anyStep, hlt] using this
      exact ⟨j, Nat.le_refl _, hj, .starDone (.seqOk hnot hany),
        fun m h1 h2 => absurd h2 (Nat.not_lt.mpr h1), .inr (by omega)⟩
termination_by S.size - j

theorem lit_dec (cps : List Nat) (Γ : Env) (m : Nat) :
    (litAt S false cps m = true → ∃ r, Match grammar S X (.lit cps false) m Γ (some r)) ∧
    (¬ litAt S false cps m = true → Match grammar S X (.lit cps false) m Γ none) :=
  ⟨fun h => ⟨_, match_lit h Γ⟩, fun h => match_lit_none (by simpa using h) Γ⟩

/-! ## Comments (markup.comment.unterminated) -/

theorem rule_comment : grammar.rules[NT.Comment]? = some rule18 := by decide +kernel
theorem rule_node : grammar.rules[NT.Node]? = some rule16 := by decide +kernel

/-- `<!--` at `i` lies in the source text. -/
theorem text_bound {i : Nat} {c : Nat} {cps : List Nat} (h : litAt S false (c :: cps) i = true) :
    i + (c :: cps).length ≤ S.size := by
  refine litAt_bound h ?_
  simp only [litAt] at h
  split at h
  · rename_i d hd; exact Nat.le_of_lt (Array.getElem?_eq_some_iff.mp hd).1
  · cases h

/-- **What a comment is** (markup.comment.unterminated, sec-comments-syntax): `Comment` matches at
    `i` exactly when the text there is `<!--` and `-->` occurs at or after `i + 4`, and it ends
    after the first such occurrence. So a comment without a closing `-->` is a syntax error, and
    `<!-->` is not a complete comment: its `-->` begins before `i + 4`. -/
theorem comment_iff (i : Nat) (Γ : Env) (r : Nat × Env) :
    Match grammar S X (.ref NT.Comment) i Γ (some r) ↔ hasAt S i "<!--" = true ∧
      ∃ k, i + 4 ≤ k ∧ hasAt S k "-->" = true ∧ (∀ m, i + 4 ≤ m → m < k → hasAt S m "-->" = false) ∧
        r = (k + 3, Γ) := by
  have e1 : ("<!--".toList.map Char.toNat) = [60, 33, 45, 45] := by decide
  have e2 : ("-->".toList.map Char.toNat) = [45, 45, 62] := by decide
  simp only [hasAt_eq, e1, e2]
  by_cases h : litAt S false [60, 33, 45, 45] i = true
  · have hb := text_bound h
    simp only [List.length_cons, List.length_nil] at hb
    have hl := match_lit (X := X) h Γ
    obtain ⟨k, h1, h2, h3, h4, h5⟩ := until_match (X := X)
      (fun m => litAt S false [45, 45, 62] m = true)
      (fun m => (lit_dec [45, 45, 62] Γ m).1) (fun m => (lit_dec [45, 45, 62] Γ m).2) (i + 4) (by omega)
    by_cases hk : litAt S false [45, 45, 62] k = true
    · have hm : Match grammar S X (.ref NT.Comment) i Γ (some (k + 3, Γ)) :=
        .ref rule_comment (.seqOk hl (.seqOk h3 (match_lit hk Γ)))
      constructor
      · intro hr
        have := hr.det hm
        cases this
        exact ⟨h, k, h1, hk, fun m a b => by simpa using h4 m a b, rfl⟩
      · rintro ⟨-, k', a, b, c, rfl⟩
        have : k' = k := by
          rcases Nat.lt_trichotomy k' k with hlt | he | hgt
          · exact absurd b (h4 k' a hlt)
          · exact he
          · rw [c k h1 hgt] at hk; cases hk
        rw [this]; exact hm
    · have hm : Match grammar S X (.ref NT.Comment) i Γ none :=
        .ref rule_comment (.seqOk hl (.seqOk h3 (match_lit_none (by simpa using hk) Γ)))
      constructor
      · intro hr; cases hr.det hm
      · rintro ⟨-, k', a, b, -, -⟩
        exfalso
        have hb := text_bound b
        simp only [List.length_cons, List.length_nil] at hb
        have hk2 : k = S.size := h5.resolve_left hk
        exact h4 k' a (by omega) b
  · constructor
    · intro hr
      have hm : Match grammar S X (.ref NT.Comment) i Γ none :=
        .ref rule_comment (.seqFail (match_lit_none (by simpa using h) Γ))
      cases hr.det hm
    · exact fun hh => absurd hh.1 h

/-- Match reaches `Comment` wherever it reaches a node that begins with `<` (sec-fragments-syntax). -/
theorem Reaches.comment {s i Δ} (hX : ExtSound External.mayBeEmpty S X)
    (h : Reaches S X s (.ref NT.Node) i Δ) (hi : S[i]? = some 60) :
    Reaches S X ((NT.Node, i) :: s) (.ref NT.Comment) i Δ :=
  ((h.call rule_node).right (fails_of_text hX (text_one hi) 10 (by decide +kernel) Δ)).left

/-- A path fails at the end of the source text in an unterminated comment. -/
theorem comment_fails {s i Δ} (h : Reaches S X s (.ref NT.Comment) i Δ) (ho : hasAt S i "<!--" = true)
    (hc : ∀ k, i + 4 ≤ k → hasAt S k "-->" = false) :
    FailsIn S X S.size ((NT.Comment, i) :: s) (.lit [45, 45, 62] 0) := by
  have e1 : ("<!--".toList.map Char.toNat) = [60, 33, 45, 45] := by decide
  have e2 : ("-->".toList.map Char.toNat) = [45, 45, 62] := by decide
  simp only [hasAt_eq, e1, e2] at ho hc
  have hb := text_bound ho
  simp only [List.length_cons, List.length_nil] at hb
  obtain ⟨k, h1, h2, h3, -, h5⟩ := until_match (X := X)
    (fun m => litAt S false [45, 45, 62] m = true)
    (fun m => (lit_dec [45, 45, 62] Δ m).1) (fun m => (lit_dec [45, 45, 62] Δ m).2) (i + 4) (by omega)
  have hk : k = S.size := h5.resolve_left (by simp [hc k h1])
  subst hk
  exact (((h.call rule_comment).next (match_lit ho Δ)).next h3).litFails
    (by rw [Array.getElem?_eq_none (Nat.le_refl _)]; simp)

/-- **markup.comment.unterminated** (also markup.error.expected-token): where Match reaches a
    comment `<!--` that has content (the source text does not end after `<!--`) and no `-->`
    follows, the source text has the syntax error `expected_token`, for every source text whatever
    else it contains (a declaration tag with an error aside). -/
theorem comment_unterminated (hX : ExtSound External.mayBeEmpty S X) (XTs : Option Ext)
    {D : DeclOracle} (hD : NoDeclError S X D) {s i Δ} (h : Reaches S X s (.ref NT.Comment) i Δ)
    (ho : hasAt S i "<!--" = true) (hc : ∀ k, i + 4 ≤ k → hasAt S k "-->" = false)
    (he : i + 4 ≠ S.size) :
    syntaxCode S X XTs D = some (withRetry S X XTs "expected_token") := by
  obtain ⟨L, hf⟩ := comment_fails h ho hc
  have hat : commentAt S { expected := .lit [45, 45, 62] 0, stack := (NT.Comment, i) :: s } = some i := by
    simp [commentAt, ho]
  refine code_of_rule hX hD (stops_end hX hf) (.inr ⟨Nat.le_refl _, _, hf, by simp [hat]⟩)
    (n := 0) rfl (fun y _ r hr => by simp at hr) ⟨_, hf, by simp [commentRule, hat, he]⟩ ?_
  intro y _ c' h'
  unfold commentRule at h'
  split at h' <;> simp_all

/-- **markup.comment.unterminated, markup.error.unexpected-eof**: where the source text ends
    immediately after the `<!--` of a comment, the code is `unexpected_eof` (unless an earlier
    comment is unterminated too, `Before` of the first rule). -/
theorem comment_at_end (hX : ExtSound External.mayBeEmpty S X) (XTs : Option Ext) {D : DeclOracle}
    (hD : NoDeclError S X D) {s i Δ} (h : Reaches S X s (.ref NT.Comment) i Δ)
    (ho : hasAt S i "<!--" = true) (he : i + 4 = S.size) (hb : Before S X S.size 1) :
    syntaxCode S X XTs D = some "unexpected_eof" := by
  obtain ⟨L, hf⟩ := comment_fails h ho (fun k hk => by
    cases hh : hasAt S k "-->" with
    | false => rfl
    | true =>
      rw [hasAt_eq] at hh
      have := text_bound (c := 45) (cps := [45, 62]) hh
      simp only [List.length_cons, List.length_nil] at this
      omega)
  have hat : commentAt S { expected := .lit [45, 45, 62] 0, stack := (NT.Comment, i) :: s } = some i := by
    simp [commentAt, ho]
  rw [← withRetry_other (S := S) (X := X) XTs (c := "unexpected_eof") (by decide) (by decide)]
  refine code_of_rule hX hD (stops_end hX hf) (.inr ⟨Nat.le_refl _, _, hf, by simp [hat]⟩)
    (n := 1) rfl hb ⟨_, hf, by simp [commentStartRule, hat, he]⟩ ?_
  intro y _ c' h'
  unfold commentStartRule at h'
  split at h' <;> simp_all

/-! ## The end of the source text (markup.error.unexpected-eof, markup.textarea.eof, attr.value.eof) -/

/-- **The source text ends inside** the match of the nonterminal `k` that began at `i`
    (markup.error.unexpected-eof): a path of the match of the source text fails at its end, inside
    that invocation. -/
def EndsInside (S : Array Nat) (X : Ext) (k i : Nat) : Prop :=
  ∃ s ex, FailsIn S X S.size s ex ∧ (k, i) ∈ s

/-- **markup.error.unexpected-eof** (start tags and attribute values), **attr.value.eof**: a
    source text that ends inside a start tag, an attribute, or an attribute value
    (`Errors.startTagParts`) has the code `unexpected_eof`. The errors that come before it are those
    of the first 16 rules: an unterminated comment, and inside the start tag a missing `}` or
    expression, an invalid shorthand and a `/` that ends nothing. -/
theorem ends_in_start_tag (hX : ExtSound External.mayBeEmpty S X) (XTs : Option Ext) {D : DeclOracle}
    {k i : Nat} (hk : k ∈ startTagParts) (he : EndsInside S X k i) (h : OneError S X D S.size 16) :
    syntaxCode S X XTs D = some "unexpected_eof" := by
  obtain ⟨s, ex, hf, hm⟩ := he
  rw [← withRetry_other (S := S) (X := X) XTs (c := "unexpected_eof") (by decide) (by decide)]
  have hs : StopsAt S X S.size := by obtain ⟨L, hf⟩ := hf; exact stops_end hX hf
  refine code_of_failure hX hs h (n := 16) rfl hf (fun L => ?_) (fun y c' h' => ?_)
  · have : (s.any fun (k, _) => startTagParts.contains k) = true :=
      List.any_eq_true.mpr ⟨(k, i), hm, by simpa using hk⟩
    simp only [startTagEofRule, Nat.le_refl, decide_true, Bool.true_and, this, Bool.or_true, ite_true]
  · unfold startTagEofRule at h'; split at h' <;> simp_all

/-- Match reaches the end of a start tag at the end of the source text: the source text ends inside
    that start tag (markup.error.unexpected-eof). -/
theorem startTag_ends {s i Δ Δ'} (h : Reaches S X s (.ref NT.StartTag) i Δ)
    (hm : Match grammar S X (.ref NT.StartTag) i Δ (some (S.size, Δ'))) :
    EndsInside S X NT.StartTag i := by
  have hr : grammar.rules[NT.StartTag]? = some rule55 := by decide +kernel
  have h' := h.call hr
  generalize hres : some (S.size, Δ') = r at hm
  cases hm with
  | @ref _ b _ _ r0 hk hm =>
    rw [hr] at hk; cases hk
    cases hm with
    | seqFail _ => cases hres
    | @seqOk _ _ _ _ j Γ₁ _ h1 h2 =>
      obtain ⟨j', rfl, hw⟩ := (optional_iff j Γ₁ r0).mp h2
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hres
      obtain ⟨rfl, -⟩ := hres
      exact ⟨_, _, (h'.next h1).wsFails hw, by simp⟩

/-- **markup.error.unexpected-eof**, immediately after `<`: a source text whose last code point is
    the `<` that begins a node has the code `unexpected_eof`, wherever the node is. -/
theorem ends_after_lt (hX : ExtSound External.mayBeEmpty S X) (XTs : Option Ext) {D : DeclOracle}
    {s i Δ} (hn : Reaches S X s (.ref NT.Node) i Δ) (hi : S[i]? = some 60) (he : i + 1 = S.size)
    (h : OneError S X D S.size 16) : syntaxCode S X XTs D = some "unexpected_eof" := by
  have hc := (hn.comment hX hi)
  have hst := hc.notStyle (by decide)
  have h2 : S[i + 1]? ≠ some 33 := by rw [he, Array.getElem?_eq_none (Nat.le_refl _)]; simp
  have hf := (hc.call rule_comment).first.fails (.lit (by
    unfold litStep litAt litAt; rw [hi]
    cases hs : S[i + 1]? with
    | none => simp
    | some d => rw [hs] at h2; have : d ≠ 33 := fun hh => h2 (hh ▸ rfl); simp [this]))
  rw [litK_one (by simpa [inStyle, show NT.Comment ≠ NT.StyleElement by decide] using hst) hi h2, he] at hf
  rw [← withRetry_other (S := S) (X := X) XTs (c := "unexpected_eof") (by decide) (by decide)]
  have hs : StopsAt S X S.size := by obtain ⟨L, hf⟩ := hf; exact stops_end hX hf
  refine code_of_failure hX hs h (n := 16) rfl hf (fun L => ?_) (fun y c' h' => ?_)
  ·     simp [startTagEofRule, cpAt_some hi, inside, ← he]
  · unfold startTagEofRule at h'; split at h' <;> simp_all

/-- **markup.textarea.eof, markup.error.unexpected-eof**: a source text that ends inside the content
    of a `textarea` element has the code `unexpected_eof`. (The rules of start tags and of
    `textarea` both apply when an expression chunk could begin there, with the same code.) -/
theorem ends_in_textarea (hX : ExtSound External.mayBeEmpty S X) (XTs : Option Ext) {D : DeclOracle}
    {i : Nat} (he : EndsInside S X NT.RegularElementTextareaContent i)
    (h : OneError S X D S.size 16) : syntaxCode S X XTs D = some "unexpected_eof" := by
  obtain ⟨s, ex, ⟨L, hf⟩, hm⟩ := he
  have hs : StopsAt S X S.size := stops_end hX hf
  have h1 : ∀ y c', startTagEofRule S S.size y = some c' → c' = "unexpected_eof" := by
    intro y c' h'; unfold startTagEofRule at h'; split at h' <;> simp_all
  have h2 : ∀ y c', textareaRule S S.size y = some c' → c' = "unexpected_eof" := by
    intro y c' h'; unfold textareaRule at h'; split at h' <;> simp_all
  rw [← withRetry_other (S := S) (X := X) XTs (c := "unexpected_eof") (by decide) (by decide)]
  by_cases hy : ∃ y, Fails S X S.size y ∧ startTagEofRule S S.size y ≠ none
  · obtain ⟨y, hy, hne⟩ := hy
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hne
    exact code_of_rule hX h.noDecl hs (.inl (h.rej hX hs)) (n := 16) rfl h.before
      ⟨y, hy, (h1 y c hc) ▸ hc⟩ (fun y _ => h1 y)
  · refine code_of_rule hX h.noDecl hs (.inl (h.rej hX hs)) (n := 17) rfl ?_ ⟨_, hf, ?_⟩ (fun y _ => h2 y)
    · intro y hy' r hr
      have hsplit : (rules S X S.size).take 17 =
          (rules S X S.size).take 16 ++ [startTagEofRule S S.size] := rfl
      rw [hsplit, List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | rfl
      · exact h.before y hy' r hr
      · exact Decidable.of_not_not fun hne => hy ⟨y, hy', hne⟩
    · have : (s.any fun (k, _) => k == NT.RegularElementTextareaContent) = true :=
        List.any_eq_true.mpr ⟨_, hm, by simp⟩
      simp only [textareaRule, Nat.le_refl, decide_true, Bool.true_and, this, ite_true]

theorem rule_textarea : grammar.rules[NT.RegularElementTextareaContent]? = some rule32 := by
  decide +kernel
theorem rule_valueExpression : grammar.rules[NT.AttributeValueExpression]? = some rule64 := by
  decide +kernel

/-- **Where the content of a `textarea` ends** (markup.textarea.eof, sec-raw-text-elements): the
    content that begins at `j` ends at the end tag, at a `{` that begins no expression tag, or at
    the end of the source text. So if it is not followed by an end tag, and its expression tags are
    complete, it reaches the end of the source text, and then the source text ends inside it. -/
theorem textarea_ends {s j k Δ Δ'} (h : Reaches S X s (.ref NT.RegularElementTextareaContent) j Δ)
    (hm : Match grammar S X (.ref NT.RegularElementTextareaContent) j Δ (some (k, Δ')))
    (hk : k ≤ S.size) :
    (∃ r, Match grammar S X (.ref NT.RegularElementTextareaEnd) k Δ (some r)) ∨
      (S[k]? = some 123 ∧ Match grammar S X (.ref NT.AttributeValueExpression) k Δ none) ∨
      (k = S.size ∧ EndsInside S X NT.RegularElementTextareaContent j) := by
  have h' := h.call rule_textarea
  generalize hres : some (k, Δ') = r at hm
  cases hm with
  | @ref _ b _ _ r0 hr hm =>
    rw [rule_textarea] at hr; cases hr
    cases r0 with
    | none => cases hres
    | some r0 =>
      obtain ⟨k0, Θ⟩ := r0
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hres
      obtain ⟨rfl, -⟩ := hres
      -- the operand of the repetition fails at `k`
      have hend : ∀ {i Γ r}, Match grammar S X rule32 i Γ r → ∀ {k Θ}, r = some (k, Θ) →
          Θ = Γ ∧ Match grammar S X (.choice (.ref 64) (.seq (.not (.ref 33)) (.cls true [(123, 123)])))
            k Γ none := by
        intro i Γ r hm
        generalize he : rule32 = e at hm
        induction hm with
        | starDone hn => cases he; intro k Θ hr; cases hr; exact ⟨rfl, hn⟩
        | @starStep _ _ _ j' Γ₁ _ h1 _ _ ih =>
          cases he
          intro k Θ hr
          obtain ⟨h2, h3⟩ := ih rfl hr
          have : Γ₁ = _ := (noCap_env h1 (by rfl) _ _ rfl)
          subst this
          exact ⟨h2, h3⟩
        | _ => cases he
      obtain ⟨rfl, hn⟩ := hend hm rfl
      have hreach := h'.starEnd hm
      cases hn with
      | choiceNext h1 h2 =>
        by_cases hsize : k = S.size
        · right; right
          refine ⟨hsize, ?_⟩
          subst hsize
          exact ⟨_, _, (hreach.left.call rule_valueExpression).first.litFails
            (by rw [Array.getElem?_eq_none (Nat.le_refl _)]; simp), by simp⟩
        · have hlt : k < S.size := by omega
          cases h2 with
          | seqFail h3 =>
            left
            generalize hnone' : (none : Option (Nat × Env)) = r at h3
            cases h3 with
            | @not _ _ _ r h4 =>
              cases r with
              | none => simp at hnone'
              | some r => exact ⟨_, h4⟩
          | seqOk h3 h4 =>
            right; left
            generalize hr3 : some _ = r3 at h3
            cases h3 with
            | @not _ _ _ r h5 =>
              cases r with
              | some r => simp at hr3
              | none =>
                simp only [Option.isSome_none, Bool.false_eq_true, ite_false, Option.some.injEq,
                  Prod.mk.injEq] at hr3
                obtain ⟨rfl, rfl⟩ := hr3
                refine ⟨?_, h1⟩
                generalize hr4 : (none : Option (Nat × Env)) = r4 at h4
                cases h4 with
                | cls =>
                  have he := Array.getElem?_eq_getElem hlt
                  rw [he]
                  unfold clsStep at hr4
                  rw [he] at hr4
                  simp only at hr4
                  split at hr4
                  · simp at hr4
                  · rename_i hc
                    simp only [inRanges, List.any_cons, List.any_nil, Bool.or_false, bne_iff_ne,
                      ne_eq, Decidable.not_not, Bool.and_eq_true,
                      decide_eq_true_eq] at hc
                    congr 1; omega

end SvelteSyntax.Pkg02Markup01
