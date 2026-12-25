/-
  Annex D.4 (SvelteSyntax), work package 10-template-tags-01: a source text whose first markup is a
  snippet block with a signature that is not matched stops being matchable there
  (snippet.syntax.type-parameters, sec-grammar-notation-syntax-errors).

  This discharges the hypothesis `SignatureStop` of the theorems on the codes for every source text
  that begins with text and such a snippet block, whatever follows it.

  See spec/93-annex-d-formal/04-syntax.md.
-/
import SvelteSyntax.Pkg10TemplateTags01Codes

namespace SvelteSyntax.Pkg10TemplateTags01

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.RowsFail
  SvelteSyntax.Full SvelteSyntax.Pkg00Front01

/-- The end `t` of a path at `q`, with the invocations `s`, fails before `k`, or at `k` inside the
    snippet block at `i`; and it is `@LexicalDeclaration` only at a `#`. -/
def Before (S : Array Nat) (X : Ext) (i k : Nat) (s : List (Nat × Nat)) (t : Expr) (q : Nat) (Δ : Env) :
    Prop :=
  (∀ stk p ex, TermFail grammar S X (s ++ stk) Δ t q p ex → p < k ∨ p = k ∧ (NT.SnippetBlock, i) ∈ s) ∧
  (t = .ext .lexicalDeclaration → S[q]? = some 35)

section
variable {S : Array Nat} {X : Ext} {Γ Γ' Δ : Env}

theorem Before.frame {i k : Nat} {s : List (Nat × Nat)} {t : Expr} {q : Nat} {f : Nat × Nat}
    (h : Before S X i k s t q Δ) : Before S X i k (s ++ [f]) t q Δ := by
  refine ⟨fun stk p ex ht => ?_, h.2⟩
  rw [List.append_assoc] at ht
  exact (h.1 _ _ _ ht).imp id fun h => ⟨h.1, List.mem_append_left _ h.2⟩

theorem before_of {i k : Nat} {s : List (Nat × Nat)} {t : Expr} {q : Nat}
    (h : ∀ stk p ex, ¬ TermFail grammar S X stk Δ t q p ex) (ht : t ≠ .ext .lexicalDeclaration) :
    Before S X i k s t q Δ :=
  ⟨fun stk _ _ h' => (h (s ++ stk) _ _ h').elim, fun h' => (ht h').elim⟩

/-- A path into a choice is in the first alternative, or, when that fails, in the second one
    (sec-match step 8). -/
theorem chain_choice {a b : Expr} {i q : Nat} {s : List (Nat × Nat)} {t : Expr}
    (h : Chain grammar S X (.choice a b) i Γ s t q Δ) : t = .choice a b ∨ Chain grammar S X a i Γ s t q Δ ∨
      (Match grammar S X a i Γ none ∧ Chain grammar S X b i Γ s t q Δ) := by
  cases h with
  | here => exact .inl rfl
  | choiceL h => exact .inr (.inl h)
  | choiceR hm h => exact .inr (.inr ⟨hm, h⟩)

/-- A path into a nonterminal is before `k` when every path into its definition is. -/
theorem before_ref {n : Nat} {b : Expr} (hb : grammar.rules[n]? = some b) {i k j : Nat}
    (hB : ∀ s t q Δ, Chain grammar S X b j Γ s t q Δ → Before S X i k s t q Δ) :
    ∀ s t q Δ, Chain grammar S X (.ref n) j Γ s t q Δ → Before S X i k s t q Δ := by
  intro s t q Δ h
  rcases chain_ref hb h with rfl | ⟨s', rfl, hc⟩
  · exact before_of (fun _ _ _ h => by cases h) (fun h => by cases h)
  · exact (hB _ _ _ _ hc).frame

theorem before_choice {a b : Expr} {i k j : Nat}
    (hA : ∀ s t q Δ, Chain grammar S X a j Γ s t q Δ → Before S X i k s t q Δ)
    (hB : Match grammar S X a j Γ none → ∀ s t q Δ, Chain grammar S X b j Γ s t q Δ → Before S X i k s t q Δ) :
    ∀ s t q Δ, Chain grammar S X (.choice a b) j Γ s t q Δ → Before S X i k s t q Δ := by
  intro s t q Δ h
  rcases chain_choice h with rfl | h | ⟨hm, h⟩
  · exact before_of (fun _ _ _ h => by cases h) (fun h => by cases h)
  · exact hA _ _ _ _ h
  · exact hB hm _ _ _ _ h

theorem before_seq {a b : Expr} {i k j j' : Nat} (hm : Match grammar S X a j Γ (some (j', Γ')))
    (hA : ∀ s t q Δ, Chain grammar S X a j Γ s t q Δ → Before S X i k s t q Δ)
    (hB : ∀ s t q Δ, Chain grammar S X b j' Γ' s t q Δ → Before S X i k s t q Δ) :
    ∀ s t q Δ, Chain grammar S X (.seq a b) j Γ s t q Δ → Before S X i k s t q Δ := by
  intro s t q Δ h
  rcases chain_seq h hm with rfl | h | h
  · exact before_of (fun _ _ _ h => by cases h) (fun h => by cases h)
  · exact hA _ _ _ _ h
  · exact hB _ _ _ _ h

theorem before_seq_none {a b : Expr} {i k j : Nat} (hm : Match grammar S X a j Γ none)
    (hA : ∀ s t q Δ, Chain grammar S X a j Γ s t q Δ → Before S X i k s t q Δ) :
    ∀ s t q Δ, Chain grammar S X (.seq a b) j Γ s t q Δ → Before S X i k s t q Δ := by
  intro s t q Δ h
  rcases chain_seq_none h hm with rfl | h
  · exact before_of (fun _ _ _ h => by cases h) (fun h => by cases h)
  · exact hA _ _ _ _ h

/-- A literal that begins with another code point fails where it is tried (sec-match step 1). -/
theorem lit_fail_first {d c : Nat} {ds : List Nat} {stk : List (Nat × Nat)} {i : Nat}
    (hi : S[i]? = some c) (hd : d ≠ c) (hl : litStep S (d :: ds) false i = none) :
    litK S stk (d :: ds) false i = 0 := by
  unfold litK
  split
  · rfl
  · obtain ⟨-, h2, -⟩ := litFailAt_first hl
    cases hk : litFailAt S (d :: ds) false i with
    | zero => rfl
    | succ n =>
      rw [hk] at h2
      have : (c == d) = false := beq_eq_false_iff_ne.mpr fun e => hd e.symm
      simp [litAt, hi, this] at h2

/-- **Where nothing of an expression can begin, its paths fail there** (sec-match): with the code
    point `c` at `j`, an expression for which `noStart` holds has failures at `j` only. -/
theorem noStart_before {c i j k : Nat} (hj : S[j]? = some c) (hk : j < k) (n : Nat) (e : Expr) (Γ : Env)
    (h : noStart c n e = true) :
    ∀ s t q Δ, Chain grammar S X e j Γ s t q Δ → Before S X i k s t q Δ := by
  have key : ∀ (refs : Nat → Bool), (∀ m Γ, refs m = true → Match grammar S X (.ref m) j Γ none ∧
      ∀ s t q Δ, Chain grammar S X (.ref m) j Γ s t q Δ → Before S X i k s t q Δ) →
      ∀ e Γ, noStartWith c refs e = true →
        ∀ s t q Δ, Chain grammar S X e j Γ s t q Δ → Before S X i k s t q Δ := by
    intro refs hr e
    induction e with
    | lit ds ci =>
      intro Γ h s t q Δ hc
      match ds, ci with
      | d :: ds, false =>
        cases hc
        refine ⟨fun stk p ex ht => ?_, fun h => by cases h⟩
        cases ht with
        | lit hl =>
          rw [lit_fail_first hj (by simpa [noStartWith] using h) hl]
          exact .inl hk
      | [], _ | _ :: _, true => simp [noStartWith] at h
    | cls neg rs =>
      intro Γ h s t q Δ hc
      cases hc
      refine ⟨fun stk p ex ht => ?_, fun h => by cases h⟩
      cases ht
      exact .inl hk
    | seq a b iha _ =>
      intro Γ h
      exact before_seq_none (noStartWith_sound hj (fun m Γ hm => (hr m Γ hm).1) a Γ h) (iha Γ h)
    | choice a b iha ihb =>
      intro Γ h
      simp only [noStartWith, Bool.and_eq_true] at h
      exact before_choice (iha Γ h.1) fun _ => ihb Γ h.2
    | capture x e ih =>
      intro Γ h s t q Δ hc
      cases hc with
      | here => exact before_of (fun _ _ _ h => by cases h) (fun h => by cases h)
      | capture hc => exact ih Γ h _ _ _ _ hc
    | plus e ih =>
      intro Γ h s t q Δ hc
      cases hc with
      | here => exact before_of (fun _ _ _ h => by cases h) (fun h => by cases h)
      | plus hc =>
        exact before_seq_none (noStartWith_sound hj (fun m Γ hm => (hr m Γ hm).1) e Γ h) (ih Γ h) _ _ _ _ hc
    | and e _ =>
      intro Γ h s t q Δ hc
      cases hc
      exact before_of (fun _ _ _ h => by cases h) (fun h => by cases h)
    | ref m => intro Γ h; exact (hr m Γ h).2
    | _ => intro Γ h; simp [noStartWith] at h
  induction n generalizing e Γ with
  | zero => exact key (fun _ => false) (fun _ _ h => by cases h) e Γ h
  | succ n ih =>
    refine key _ (fun m Γ hm => ?_) e Γ h
    split at hm
    · rename_i b hb
      exact ⟨Match.ref (r := none) hb (noStart_sound hj n b Γ hm), before_ref hb (ih b Γ hm)⟩
    · cases hm

/-! ## The alternatives before and after the snippet block -/

/-- A tag `{` with white space up to `h`: its paths are before `k` when those of the rest from `h`
    are (sec-match step 7). -/
theorem before_tag {i h k : Nat} (hX : ExtSound External.mayBeEmpty S X) (hi : S[i]? = some 123)
    (hh : WsRun S (i + 1) h) (hk : h < k) {e : Expr}
    (he : ∀ s t q Δ, Chain grammar S X e h Γ s t q Δ → Before S X i k s t q Δ) :
    ∀ s t q Δ, Chain grammar S X (.seq (.lit [123] false) (.seq (.ref NT.OptionalWhiteSpace) e)) i Γ s t q Δ →
      Before S X i k s t q Δ := by
  have m1 := lit1 (S := S) (X := X) (c := 123) (i := i) Γ
  simp only [hi, ite_true] at m1
  have m2 : Match grammar S X (.ref NT.OptionalWhiteSpace) (i + 1) Γ (some (h, Γ)) :=
    (optional_iff _ _ _).mpr ⟨h, rfl, hh⟩
  refine before_seq m1 (fun s t q Δ hc => ?_) (before_seq m2 (fun s t q Δ hc => ?_) he)
  · have := ends_lit (k := h) m1 hc
    exact ⟨fun stk p ex ht => .inl (by have := (this.1 _ _ _ ht).1; omega), this.2⟩
  · have := ws_ends (k := h) hX (.inl ⟨rfl, Nat.le_refl _⟩) m2 hc
    exact ⟨fun stk p ex ht => .inl (by have := (this.1 _ _ _ ht).1; omega), this.2⟩

/-- A block or special tag with another name fails within `#snippet` (sec-blocks-syntax,
    sec-special-tags-syntax). -/
theorem before_named {i h k n : Nat} {w : String} (hX : ExtSound External.mayBeEmpty S X)
    (hi : S[i]? = some 123) (hh : WsRun S (i + 1) h) (hk : h + 8 < k) (ho : opensWith n w = true)
    (hw : (cps w).length ≤ 8) (hn : ¬ TextAt S h w) :
    ∀ s t q Δ, Chain grammar S X (.ref n) i Γ s t q Δ → Before S X i k s t q Δ := by
  obtain ⟨e, hb⟩ : ∃ e, grammar.rules[n]? = some (.seq (.lit [123] false)
      (.seq (.ref NT.OptionalWhiteSpace) (.seq (.lit (cps w) false) e))) := by
    unfold opensWith at ho
    split at ho
    · rename_i b w c e hb
      simp only [Bool.and_eq_true, beq_iff_eq] at ho
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ho
      exact ⟨e, hb⟩
    · cases ho
  have m3 : Match grammar S X (.lit (cps w) false) h Γ none := by
    simpa [litStep_none hn] using
      Match.lit (g := grammar) (S := S) (X := X) (cps := cps w) (ci := false) (i := h) (Γ := Γ)
  refine before_ref hb (before_tag hX hi hh (by omega) (before_seq_none m3 fun s t q Δ hc => ?_))
  cases hc
  refine ⟨fun stk p ex ht => ?_, fun h => by cases h⟩
  cases ht with
  | lit hl =>
    left
    have : litK S ([] ++ stk) (cps w) false h ≤ 8 := by
      unfold litK; split
      · omega
      · have := (litFailAt_first hl).1; omega
    omega

/-- An element that begins with a literal `<`... fails where another code point stands
    (sec-elements-syntax). -/
theorem before_lt {i j k n c : Nat} (hj : S[j]? = some c) (hc : c ≠ 60) (hk : j < k)
    (hb : ∃ ds e, grammar.rules[n]? = some (.seq (.lit (60 :: ds) false) e)) :
    Match grammar S X (.ref n) j Γ none ∧
      ∀ s t q Δ, Chain grammar S X (.ref n) j Γ s t q Δ → Before S X i k s t q Δ := by
  obtain ⟨ds, e, hb⟩ := hb
  have hl : litStep S (60 :: ds) false j = none := by
    have : (c == 60) = false := beq_eq_false_iff_ne.mpr hc
    simp [litStep, litAt, hj, this]
  have m : Match grammar S X (.lit (60 :: ds) false) j Γ none := by
    simpa [hl] using Match.lit (g := grammar) (S := S) (X := X) (cps := 60 :: ds) (ci := false) (i := j) (Γ := Γ)
  refine ⟨Match.ref (r := none) hb (.seqFail m), before_ref hb (before_seq_none m fun s t q Δ hc' => ?_)⟩
  cases hc'
  refine ⟨fun stk p ex ht => ?_, fun h => by cases h⟩
  cases ht with
  | lit hl => rw [lit_fail_first hj (fun e => hc e.symm) hl]; exact .inl hk

/-- The operand of the repetition of `Component` (sec-component-syntax). -/
theorem topItem_eq : topItem = .choice (.ref NT.ScriptElement) (.choice (.ref NT.StyleElement)
    (.seq (.not (.ref 7)) (.ref NT.Node))) := by decide +kernel

theorem lt_rules : ∀ n, n ∈ [NT.ScriptElement, NT.StyleElement, 7] →
    ∃ ds e, grammar.rules[n]? = some (.seq (.lit (60 :: ds) false) e) := by
  intro n hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl
  · exact ⟨[115, 99, 114, 105, 112, 116], match rule9 with | .seq _ e => e | e => e, by decide +kernel⟩
  · exact ⟨[115, 116, 121, 108, 101], match rule13 with | .seq _ e => e | e => e, by decide +kernel⟩
  · exact ⟨[], match rule7 with | .seq _ e => e | e => e, by decide +kernel⟩

theorem not_none {e : Expr} {j : Nat} (h : Match grammar S X e j Γ none) :
    Match grammar S X (.not e) j Γ (some (j, Γ)) := by
  simpa using Match.not h

/-- Where no `<` stands, an item of the top level of a component is a node (sec-component-syntax),
    with the paths of `Node` and others that fail there. -/
theorem before_item {i j k c : Nat} (hj : S[j]? = some c) (hc : c ≠ 60) (hk : j < k)
    (hN : ∀ s t q Δ, Chain grammar S X (.ref NT.Node) j Γ s t q Δ → Before S X i k s t q Δ) :
    (∀ s t q Δ, Chain grammar S X topItem j Γ s t q Δ → Before S X i k s t q Δ) ∧
    ∀ r, Match grammar S X (.ref NT.Node) j Γ r → Match grammar S X topItem j Γ r := by
  obtain ⟨a1, a2⟩ := before_lt (S := S) (X := X) (Γ := Γ) (i := i) hj hc hk (lt_rules NT.ScriptElement (by simp))
  obtain ⟨b1, b2⟩ := before_lt (S := S) (X := X) (Γ := Γ) (i := i) hj hc hk (lt_rules NT.StyleElement (by simp))
  obtain ⟨c1, -⟩ := before_lt (S := S) (X := X) (Γ := Γ) (i := i) hj hc hk (lt_rules 7 (by simp))
  rw [topItem_eq]
  constructor
  · refine before_choice a2 fun _ => before_choice b2 fun _ => before_seq (not_none c1) ?_ hN
    intro s t q Δ h
    cases h
    refine before_of (fun _ _ _ h => ?_) (fun h => by cases h)
    cases h with
    | not h => cases h.det c1
  · intro r hr
    exact .choiceNext a1 (.choiceNext b1 (.seqOk (not_none c1) hr))

/-- The code points of `Text` (sec-text-syntax). -/
theorem text_rule : grammar.rules[NT.Text]? = some (.plus (.cls true [(60, 60), (123, 123)])) := by
  decide +kernel

/-- **The first markup of the source text is a snippet block whose signature is not matched**
    (snippet.syntax.type-parameters): the text before `i` has no `<` and no `{`, a snippet block
    opens at `i`, and its signature is at `k`. Then the source text stops being matchable in that
    signature, whatever follows, and no declaration tag gives a code. -/
theorem signature_first (hX : ExtSound External.mayBeEmpty S X) (hU : UnicodeBy S X) {P : Parser}
    (hD : DeclarationsBy S X P) {i k : Nat} (htext : ∀ m, m < i → S[m]? ≠ some 60 ∧ S[m]? ≠ some 123)
    (ho : ∀ Γ, ∃ N, SnippetOpen S X Γ i k N) (hx : X .snippetParameters k = none) :
    SignatureStop S X i k ∧ ∀ D q, DeclFails grammar S X (.ref goal) 0 [] q →
      Int.declFailCodeInt S X D q = none := by
  obtain ⟨N, hN⟩ := ho []
  have hends := snippet_ends hX hU hN hx
  obtain ⟨hi, h, a, b, hh, htxt, ⟨h4, h4'⟩, h5, h6⟩ := hN
  have l1 : (cps "#snippet").length = 8 := by decide
  have hab := (name_ends hX hU h5.toMatch).1
  have hk : h + 8 < k := by have := h6.1; omega
  have h35 : S[h]? = some 35 := by
    have := htxt.head (by decide)
    rw [this]; rfl
  have hik : i < k := by have := hh.1; omega
  -- the alternatives of `Node` at `i`
  have other : ∀ w, w ∈ ["#if", "#each", "#await", "#key", "@html", "@render", "@const", "@debug"] →
      ¬ TextAt S h w ∧ (cps w).length ≤ 8 := by
    intro w hw
    have key : ∀ w, (cps w)[0]? ≠ some 35 ∨ (cps w)[1]? ≠ some 115 → 1 < (cps w).length → ¬ TextAt S h w := by
      intro w h1 hl ht
      have e0 := htxt.agree ht 0 (by decide) (by omega)
      have e1 := htxt.agree ht 1 (by decide) hl
      rcases h1 with h1 | h1
      · exact h1 (by rw [List.getElem?_eq_getElem (by omega), ← e0]; rfl)
      · exact h1 (by rw [List.getElem?_eq_getElem hl, ← e1]; rfl)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨key _ (by decide) (by decide), by decide⟩
  have named : ∀ {n w}, opensWith n w = true →
      w ∈ ["#if", "#each", "#await", "#key", "@html", "@render", "@const", "@debug"] →
      Match grammar S X (.ref n) i [] none ∧
        ∀ s t q Δ, Chain grammar S X (.ref n) i [] s t q Δ → Before S X i k s t q Δ := by
    intro n w h1 h2
    exact ⟨tag_fails h1 hi hh (other w h2).1, before_named hX hi hh hk h1 (other w h2).2 (other w h2).1⟩
  obtain ⟨if1, if2⟩ := named (n := NT.IfBlock) (w := "#if") (by decide +kernel) (by simp)
  obtain ⟨ea1, ea2⟩ := named (n := NT.EachBlock) (w := "#each") (by decide +kernel) (by simp)
  obtain ⟨aw1, aw2⟩ := named (n := NT.AwaitBlock) (w := "#await") (by decide +kernel) (by simp)
  obtain ⟨ke1, ke2⟩ := named (n := NT.KeyBlock) (w := "#key") (by decide +kernel) (by simp)
  obtain ⟨ht1, ht2⟩ := named (n := NT.HtmlTag) (w := "@html") (by decide +kernel) (by simp)
  obtain ⟨re1, re2⟩ := named (n := NT.RenderTag) (w := "@render") (by decide +kernel) (by simp)
  obtain ⟨co1, co2⟩ := named (n := NT.ConstTag) (w := "@const") (by decide +kernel) (by simp)
  obtain ⟨de1, de2⟩ := named (n := NT.DebugTag) (w := "@debug") (by decide +kernel) (by simp)
  obtain ⟨sn1, -, sn2, -⟩ := hends
  -- the snippet block
  have sn3 : ∀ s t q Δ, Chain grammar S X (.ref NT.SnippetBlock) i [] s t q Δ → Before S X i k s t q Δ := by
    intro s t q Δ hc
    have he := sn1 s t q Δ hc
    refine ⟨fun stk p ex ht => ?_, he.2⟩
    rcases Nat.lt_or_eq_of_le (he.1 _ _ _ ht).1 with h | h
    · exact .inl h
    · refine .inr ⟨h, ?_⟩
      cases hc with
      | here => cases ht
      | call _ _ => simp
  -- the declaration tag
  have hxd : X .lexicalDeclaration h = none := by
    cases hc : X .lexicalDeclaration h with
    | none => rfl
    | some d =>
      rw [hD, externalLexicalDeclaration_iff] at hc
      rcases hc.1 with h | h | h <;> have := h.1.head (by decide) <;> rw [h35] at this <;>
        exact absurd this (by decide)
  have hrun : WsRun S h h := ⟨Nat.le_refl _, fun m h1 h2 => by omega, hh.2.2⟩
  have dcl : Match grammar S X (.ref NT.DeclarationTag) i [] none ∧
      ∀ s t q Δ, Chain grammar S X (.ref NT.DeclarationTag) i [] s t q Δ → Before S X i k s t q Δ := by
    have hb : grammar.rules[NT.DeclarationTag]? = some (.seq (.lit [123] false)
        (.seq (.ref NT.OptionalWhiteSpace) (.seq (.ext .lexicalDeclaration)
          (seqOf [.ws, .text "}"])))) := by decide +kernel
    have m1 := lit1 (S := S) (X := X) (c := 123) (i := i) []
    simp only [hi, ite_true] at m1
    have m3 := Match.ext (g := grammar) (S := S) (X := X) (x := .lexicalDeclaration) (i := h) (Γ := [])
    rw [hxd] at m3
    refine ⟨Match.ref (r := none) hb (.seqOk m1 (.seqOk ((optional_iff _ _ _).mpr ⟨h, rfl, hh⟩)
      (.seqFail m3))), before_ref hb (before_tag hX hi hh (by omega) (before_seq_none m3 ?_))⟩
    intro s t q Δ hc
    cases hc
    refine ⟨fun stk p ex ht => ?_, fun _ => h35⟩
    cases ht
    rw [show parserExternal .lexicalDeclaration = true from rfl, extFailPos_run hrun]
    exact .inl (by simp only [ite_true]; omega)
  -- the expression tag
  have exp : Match grammar S X (.ref NT.ExpressionTag) i [] none ∧
      ∀ s t q Δ, Chain grammar S X (.ref NT.ExpressionTag) i [] s t q Δ → Before S X i k s t q Δ := by
    have hb : grammar.rules[NT.ExpressionTag]? = some (.seq (.lit [123] false)
        (.seq (.ref NT.OptionalWhiteSpace) (.seq (.not (.ref NT.ExpressionTagReservedStart))
          (seqOf [.ext .expression, .ws, .text "}"])))) := by decide +kernel
    have m1 := lit1 (S := S) (X := X) (c := 123) (i := i) []
    simp only [hi, ite_true] at m1
    obtain ⟨p, hp⟩ := (reserved_match (S := S) (X := X) h []).1 (.inl h35)
    have m3 : Match grammar S X (.not (.ref NT.ExpressionTagReservedStart)) h [] none := by
      simpa using Match.not hp
    refine ⟨Match.ref (r := none) hb (.seqOk m1 (.seqOk ((optional_iff _ _ _).mpr ⟨h, rfl, hh⟩)
      (.seqFail m3))), before_ref hb (before_tag hX hi hh (by omega) (before_seq_none m3 ?_))⟩
    intro s t q Δ hc
    cases hc
    refine ⟨fun stk p ex ht => ?_, fun h => by cases h⟩
    cases ht
    exact .inl (by omega)
  -- `Node` at the snippet block
  have blk1 : Match grammar S X (.ref NT.Block) i [] none :=
    Match.ref (r := none) block_rule (.choiceNext if1 (.choiceNext ea1 (.choiceNext aw1 (.choiceNext ke1 sn2))))
  have spe1 : Match grammar S X (.ref NT.SpecialTag) i [] none :=
    Match.ref (r := none) special_rule (.choiceNext ht1 (.choiceNext re1 (.choiceNext co1 (.choiceNext de1 dcl.1))))
  have nod1 : Match grammar S X (.ref NT.Node) i [] none :=
    Match.ref (r := none) node_rule (.choiceNext (noStart_sound hi 4 _ _ (by decide +kernel))
      (.choiceNext (noStart_sound hi 4 _ _ (by decide +kernel)) (.choiceNext
        (noStart_sound hi 5 _ _ (by decide +kernel)) (.choiceNext blk1 (.choiceNext spe1 exp.1)))))
  have nod2 : ∀ s t q Δ, Chain grammar S X (.ref NT.Node) i [] s t q Δ → Before S X i k s t q Δ :=
    before_ref node_rule (before_choice (noStart_before hi hik 4 _ _ (by decide +kernel)) fun _ =>
      before_choice (noStart_before hi hik 4 _ _ (by decide +kernel)) fun _ =>
      before_choice (noStart_before hi hik 5 _ _ (by decide +kernel)) fun _ =>
      before_choice (before_ref block_rule (before_choice if2 fun _ => before_choice ea2 fun _ =>
        before_choice aw2 fun _ => before_choice ke2 fun _ => sn3)) fun _ =>
      before_choice (before_ref special_rule (before_choice ht2 fun _ => before_choice re2 fun _ =>
        before_choice co2 fun _ => before_choice de2 fun _ => dcl.2)) fun _ => exp.2)
  obtain ⟨it1, it2⟩ := before_item (Γ := []) hi (by decide) hik nod2
  have it3 := it2 _ nod1
  -- the top level from the snippet block
  have top : ∀ s t q Δ, Chain grammar S X (.star topItem) i [] s t q Δ → Before S X i k s t q Δ := by
    intro s t q Δ hc
    cases hc with
    | here => exact before_of (fun _ _ _ h => by cases h) (fun h => by cases h)
    | starIn hc => exact it1 _ _ _ _ hc
    | starNext hm _ => cases hm.det it3
  have reach : Chain grammar S X (.star topItem) i [] [(NT.Block, i), (NT.Node, i)] (.ref NT.SnippetBlock) i [] := by
    obtain ⟨a1, -⟩ := before_lt (S := S) (X := X) (Γ := []) (i := i) hi (by decide) hik (lt_rules NT.ScriptElement (by simp))
    obtain ⟨b1, -⟩ := before_lt (S := S) (X := X) (Γ := []) (i := i) hi (by decide) hik (lt_rules NT.StyleElement (by simp))
    obtain ⟨c1, -⟩ := before_lt (S := S) (X := X) (Γ := []) (i := i) hi (by decide) hik (lt_rules 7 (by simp))
    refine .starIn ?_
    rw [topItem_eq]
    refine .choiceR a1 (.choiceR b1 (.seqR (not_none c1) ?_))
    refine Chain.call (s := [(NT.Block, i)]) node_rule (.choiceR (noStart_sound hi 4 _ _ (by decide +kernel))
      (.choiceR (noStart_sound hi 4 _ _ (by decide +kernel)) (.choiceR
        (noStart_sound hi 5 _ _ (by decide +kernel)) (.choiceL ?_))))
    exact Chain.call (s := []) block_rule (.choiceR if1 (.choiceR ea1 (.choiceR aw1 (.choiceR ke1 .here))))
  -- the text before it
  have all : (∀ s t q Δ, Chain grammar S X (.star topItem) 0 [] s t q Δ → Before S X i k s t q Δ) ∧
      ∃ s, Chain grammar S X (.star topItem) 0 [] s (.ref NT.SnippetBlock) i [] := by
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exact ⟨top, _, reach⟩
    · have hlt : ∀ m, m < i → ∃ c, S[m]? = some c ∧ c ≠ 60 ∧ c ≠ 123 := by
        intro m hm
        have h1 := lt_size hi
        have h2 := htext m hm
        rw [Array.getElem?_eq_getElem (by omega)] at h2
        exact ⟨_, Array.getElem?_eq_getElem (by omega), fun e => h2.1 (by rw [e]), fun e => h2.2 (by rw [e])⟩
      have hcls : ∀ m, m < i → Match grammar S X (.cls true [(60, 60), (123, 123)]) m [] (some (m + 1, [])) := by
        intro m hm
        obtain ⟨c, h1, h2, h3⟩ := hlt m hm
        have : clsStep S true [(60, 60), (123, 123)] m = some (m + 1) := by
          have : inRanges c [(60, 60), (123, 123)] = false := by
            simp only [inRanges, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff,
              Bool.and_eq_false_iff, decide_eq_false_iff_not]
            omega
          simp [clsStep, h1, this]
        simpa [this] using Match.cls (g := grammar) (S := S) (X := X) (neg := true)
          (rs := [(60, 60), (123, 123)]) (i := m) (Γ := [])
      have hstar : ∀ n m, i - m = n → m ≤ i →
          Match grammar S X (.star (.cls true [(60, 60), (123, 123)])) m [] (some (i, [])) := by
        intro n
        induction n with
        | zero =>
          intro m h1 h2
          obtain rfl : m = i := by omega
          have : clsStep S true [(60, 60), (123, 123)] m = none := by
            simp [clsStep, hi, inRanges]
          exact .starDone (by
            simpa [this] using Match.cls (g := grammar) (S := S) (X := X) (neg := true)
              (rs := [(60, 60), (123, 123)]) (i := m) (Γ := []))
        | succ n ih =>
          intro m h1 h2
          exact .starStep (hcls m (by omega)) (ih (m + 1) (by omega) (by omega))
      have htx : Match grammar S X (.ref NT.Text) 0 [] (some (i, [])) :=
        Match.ref (r := some (i, [])) text_rule (.plus (.seqOk (hcls 0 hpos) (hstar _ 1 rfl hpos)))
      have hnod : Match grammar S X (.ref NT.Node) 0 [] (some (i, [])) :=
        Match.ref (r := some (i, [])) node_rule (.choiceOk htx)
      have point : ∀ {m Γ s t q Δ}, m ≤ i → Chain grammar S X (.cls true [(60, 60), (123, 123)]) m Γ s t q Δ →
          Before S X i k s t q Δ := by
        intro m Γ s t q Δ hm hc
        cases hc
        refine ⟨fun stk p ex ht => ?_, fun h => by cases h⟩
        cases ht
        exact .inl (by omega)
      obtain ⟨c, h1, h2, h3⟩ := hlt 0 hpos
      obtain ⟨jt1, jt2⟩ := before_item (S := S) (X := X) (Γ := []) (i := i) (k := k) h1 h2 (by omega) (by
        refine before_ref node_rule (before_choice (before_ref text_rule fun s t q Δ hc => ?_) fun hm => ?_)
        · cases hc with
          | here => exact before_of (fun _ _ _ h => by cases h) (fun h => by cases h)
          | plus hc =>
            refine before_seq (hcls 0 hpos) (fun _ _ _ _ h => point (Nat.zero_le _) h) ?_ _ _ _ _ hc
            intro s t q Δ hc
            rcases chain_star hX hc (hstar _ 1 rfl hpos) with rfl | ⟨q₀, Γ₀, -, h2, hc⟩
            · exact before_of (fun _ _ _ h => by cases h) (fun h => by cases h)
            · exact point h2 hc
        · cases hm.det htx)
      have jt3 := jt2 _ hnod
      refine ⟨fun s t q Δ hc => ?_, _, .starNext jt3 reach⟩
      cases hc with
      | here => exact before_of (fun _ _ _ h => by cases h) (fun h => by cases h)
      | starIn hc => exact jt1 _ _ _ _ hc
      | starNext hm hc => cases hm.det jt3; exact top _ _ _ _ hc
  obtain ⟨all1, s₀, all2⟩ := all
  have all3 := before_ref (n := goal) component_rule all1
  refine ⟨⟨ho, ⟨_, _, .call (k := goal) component_rule all2⟩, ?_⟩, ?_⟩
  · rintro p y ⟨t, q, Δ, hc, ht⟩
    rcases (all3 _ _ _ _ hc).1 [] p y.expected (by rwa [List.append_nil]) with h | ⟨h, h'⟩
    · exact ⟨Nat.le_of_lt h, fun e => by omega⟩
    · exact ⟨Nat.le_of_eq h, fun _ => h'⟩
  · rintro D q ⟨s, Δ, hc, -⟩
    have hq := (all3 _ _ _ _ hc).2 rfl
    have hw : ∀ w : String, (cps w)[0]? ≠ some 35 → 0 < (cps w).length → hasAt S q w = false := by
      intro w h1 h2
      cases hh : hasAt S q w with
      | false => rfl
      | true =>
        have := ((hasAt_iff S q w).mp hh).head h2
        rw [hq] at this
        exact absurd (by rw [List.getElem?_eq_getElem h2, ← this]) h1
    unfold Int.declFailCodeInt
    have w1 : Int.declStepOneInt S X q = false := by
      simp [Int.declStepOneInt, Int.wordAtInt, hw "var" (by decide) (by decide), hw "interface" (by decide) (by decide),
        hw "enum" (by decide) (by decide)]
    have w2 : Int.declWordInt S X q = false := by
      simp [Int.declWordInt, Int.wordAtInt, hw "let" (by decide) (by decide), hw "const" (by decide) (by decide),
        hw "type" (by decide) (by decide)]
    simp [w1, w2]

end

end SvelteSyntax.Pkg10TemplateTags01
