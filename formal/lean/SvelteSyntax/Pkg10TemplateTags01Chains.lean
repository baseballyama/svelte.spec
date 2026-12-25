/-
  Annex D.4 (SvelteSyntax), work package 10-template-tags-01: the paths of the match through the
  opening tag of a snippet block whose signature `@SnippetParameters` does not match
  (snippet.syntax.type-parameters, sec-grammar-notation-syntax-errors).

  `snippet_ends` says where the paths of `SnippetBlock` fail: none after the signature, and there
  only the signature itself and the terminals that could have continued the name or the white space
  before it. `first_ends` says the same for the whole source text, when it begins with the snippet
  block. `frames_reach` gives the nonterminals around a snippet block.

  See spec/93-annex-d-formal/04-syntax.md.
-/
import SvelteSyntax.Pkg10TemplateTags01Trace
import SvelteSyntax.Pkg10TemplateTags01Ast

namespace SvelteSyntax.Pkg10TemplateTags01

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.RowsFail
  SvelteSyntax.Pkg00Front01

/-! ## Paths in general -/

section
variable {g : Grammar} {S : Array Nat} {X : Ext} {Γ Γ' Δ : Env}

/-- A path into a sequence is in its first operand, or, after a match of that, in the second one
    (sec-match step 7). -/
theorem chain_seq {a b : Expr} {i j q : Nat} {s : List (Nat × Nat)} {t : Expr}
    (h : Chain g S X (.seq a b) i Γ s t q Δ) (ha : Match g S X a i Γ (some (j, Γ'))) :
    t = .seq a b ∨ Chain g S X a i Γ s t q Δ ∨ Chain g S X b j Γ' s t q Δ := by
  cases h with
  | here => exact .inl rfl
  | seqL h => exact .inr (.inl h)
  | seqR hm h => cases hm.det ha; exact .inr (.inr h)

/-- A path into a sequence whose first operand fails stays in it (sec-match step 7). -/
theorem chain_seq_none {a b : Expr} {i q : Nat} {s : List (Nat × Nat)} {t : Expr}
    (h : Chain g S X (.seq a b) i Γ s t q Δ) (ha : Match g S X a i Γ none) :
    t = .seq a b ∨ Chain g S X a i Γ s t q Δ := by
  cases h with
  | here => exact .inl rfl
  | seqL h => exact .inr h
  | seqR hm _ => cases hm.det ha

/-- A path into a nonterminal goes into its definition (sec-match step 3). -/
theorem chain_ref {n : Nat} {b : Expr} (hb : g.rules[n]? = some b) {i q : Nat}
    {s : List (Nat × Nat)} {t : Expr} (h : Chain g S X (.ref n) i Γ s t q Δ) :
    t = .ref n ∨ ∃ s', s = s' ++ [(n, i)] ∧ Chain g S X b i Γ s' t q Δ := by
  cases h with
  | here => exact .inl rfl
  | call hb' h => rw [hb] at hb'; cases hb'; exact .inr ⟨_, rfl, h⟩

/-- A path into a repetition that ends at `b` is in one of its matches, or in the attempt after the
    last one (sec-match step 10). -/
theorem chain_star (hX : ExtSound External.mayBeEmpty S X) {e : Expr} {i b q : Nat}
    {s : List (Nat × Nat)} {t : Expr} (h : Chain g S X (.star e) i Γ s t q Δ)
    (hm : Match g S X (.star e) i Γ (some (b, Γ'))) :
    t = .star e ∨ ∃ q₀ Γ₀, i ≤ q₀ ∧ q₀ ≤ b ∧ Chain g S X e q₀ Γ₀ s t q Δ := by
  generalize he : Expr.star e = e' at h
  induction h with
  | here => exact .inl rfl
  | starIn h => cases he; exact .inr ⟨_, _, Nat.le_refl _, Match.le hX hm rfl, h⟩
  | @starNext _ i₀ _ j₀ _ _ _ _ _ hm' _ ih =>
    cases he
    have h1 : i₀ ≤ j₀ := Match.le hX hm' rfl
    cases hm with
    | starDone h => cases h.det hm'
    | starStep h h' =>
      cases h.det hm'
      rcases ih h' rfl with h | ⟨q₀, Γ₀, h2, h3, h4⟩
      · exact .inl h
      · exact .inr ⟨q₀, Γ₀, Nat.le_trans h1 h2, h3, h4⟩
  | _ => cases he

/-- Two paths that follow each other are a path (sec-match). -/
theorem chain_trans {e : Expr} {i : Nat} {s₁ : List (Nat × Nat)} {t : Expr} {q : Nat}
    (h : Chain g S X e i Γ s₁ t q Δ) : ∀ {s₂ t' q' Δ'}, Chain g S X t q Δ s₂ t' q' Δ' →
      Chain g S X e i Γ (s₂ ++ s₁) t' q' Δ' := by
  induction h with
  | here => intro _ _ _ _ h; rwa [List.append_nil]
  | capture _ ih => intro _ _ _ _ h; exact .capture (ih h)
  | seqL _ ih => intro _ _ _ _ h; exact .seqL (ih h)
  | seqR hm _ ih => intro _ _ _ _ h; exact .seqR hm (ih h)
  | choiceL _ ih => intro _ _ _ _ h; exact .choiceL (ih h)
  | choiceR hm _ ih => intro _ _ _ _ h; exact .choiceR hm (ih h)
  | opt _ ih => intro _ _ _ _ h; exact .opt (ih h)
  | starIn _ ih => intro _ _ _ _ h; exact .starIn (ih h)
  | starNext hm _ ih => intro _ _ _ _ h; exact .starNext hm (ih h)
  | plus _ ih => intro _ _ _ _ h; exact .plus (ih h)
  | call hb _ ih => intro _ _ _ _ h; rw [← List.append_assoc]; exact .call hb (ih h)

/-- A path passes through each of its frames (sec-match step 3): it is a path to the nonterminal of
    the frame, and then one in its definition. -/
theorem chain_split {e : Expr} {i : Nat} {s : List (Nat × Nat)} {t : Expr} {q : Nat}
    (h : Chain g S X e i Γ s t q Δ) : ∀ {s' rest n p}, s = s' ++ (n, p) :: rest →
      ∃ Γ₁ b, g.rules[n]? = some b ∧ Chain g S X e i Γ rest (.ref n) p Γ₁ ∧
        Chain g S X b p Γ₁ s' t q Δ := by
  induction h with
  | here => intro s' rest n p h; simp at h
  | capture _ ih => intro _ _ _ _ h; obtain ⟨Γ₁, b, h1, h2, h3⟩ := ih h; exact ⟨Γ₁, b, h1, .capture h2, h3⟩
  | seqL _ ih => intro _ _ _ _ h; obtain ⟨Γ₁, b, h1, h2, h3⟩ := ih h; exact ⟨Γ₁, b, h1, .seqL h2, h3⟩
  | seqR hm _ ih => intro _ _ _ _ h; obtain ⟨Γ₁, b, h1, h2, h3⟩ := ih h; exact ⟨Γ₁, b, h1, .seqR hm h2, h3⟩
  | choiceL _ ih => intro _ _ _ _ h; obtain ⟨Γ₁, b, h1, h2, h3⟩ := ih h; exact ⟨Γ₁, b, h1, .choiceL h2, h3⟩
  | choiceR hm _ ih =>
    intro _ _ _ _ h; obtain ⟨Γ₁, b, h1, h2, h3⟩ := ih h; exact ⟨Γ₁, b, h1, .choiceR hm h2, h3⟩
  | opt _ ih => intro _ _ _ _ h; obtain ⟨Γ₁, b, h1, h2, h3⟩ := ih h; exact ⟨Γ₁, b, h1, .opt h2, h3⟩
  | starIn _ ih => intro _ _ _ _ h; obtain ⟨Γ₁, b, h1, h2, h3⟩ := ih h; exact ⟨Γ₁, b, h1, .starIn h2, h3⟩
  | starNext hm _ ih =>
    intro _ _ _ _ h; obtain ⟨Γ₁, b, h1, h2, h3⟩ := ih h; exact ⟨Γ₁, b, h1, .starNext hm h2, h3⟩
  | plus _ ih => intro _ _ _ _ h; obtain ⟨Γ₁, b, h1, h2, h3⟩ := ih h; exact ⟨Γ₁, b, h1, .plus h2, h3⟩
  | @call k b i Γ s₀ t q Δ hb hc ih =>
    intro s' rest n p h
    rcases List.eq_nil_or_concat rest with rfl | ⟨r, x, rfl⟩
    · obtain ⟨ha, hx⟩ := List.append_inj' h rfl
      cases hx; subst ha
      exact ⟨Γ, b, hb, .here, hc⟩
    · rw [show s' ++ (n, p) :: r.concat x = (s' ++ (n, p) :: r) ++ [x] by simp] at h
      obtain ⟨ha, hx⟩ := List.append_inj' h rfl
      cases hx
      obtain ⟨Γ₁, b', h1, h2, h3⟩ := ih ha
      exact ⟨Γ₁, b', h1, by rw [List.concat_eq_append]; exact .call hb h2, h3⟩

end

/-! ## The nonterminals around a snippet block -/

/-- The nonterminals whose definition leads to `SnippetBlock` (sec-snippet-block-syntax): the
    component, the fragments and contents, the elements and the blocks. -/
def around : List Nat :=
  [6, 14, 15, 16, 21, 25, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 65, 66, 67, 68, 69, 71, 75, 77,
    79, 80, 82, 83, 87, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129]

/-- Whether `e` mentions a nonterminal of `around` outside a lookahead (sec-match). -/
def mentions : Expr → Bool
  | .ref n => around.contains n
  | .seq a b | .choice a b => mentions a || mentions b
  | .capture _ e | .opt e | .star e | .plus e => mentions e
  | _ => false

theorem around_closed : ∀ n b, grammar.rules[n]? = some b → mentions b = true → n ∈ around := by
  have h : ((List.range grammar.rules.size).all fun n => match grammar.rules[n]? with
      | some b => !mentions b || around.contains n
      | none => true) = true := by decide +kernel
  intro n b hb hm
  have hn : n < grammar.rules.size := (Array.getElem?_eq_some_iff.mp hb).1
  have := List.all_eq_true.mp h n (List.mem_range.mpr hn)
  simpa [hb, hm] using this

/-- **The frames around a snippet block** (sec-snippet-block-syntax): every nonterminal on a path to
    a snippet block is one of `around`. In particular the path is in no tag, attribute, text or
    style sheet. -/
theorem frames_reach {S : Array Nat} {X : Ext} {e : Expr} {i : Nat} {Γ Δ : Env}
    {s : List (Nat × Nat)} {t : Expr} {q : Nat} (h : Chain grammar S X e i Γ s t q Δ)
    (ht : mentions t = true) : mentions e = true ∧ ∀ f ∈ s, f.1 ∈ around := by
  induction h with
  | here => exact ⟨ht, by simp⟩
  | capture _ ih | opt _ ih | starIn _ ih | starNext _ _ ih => exact ih ht
  | seqL _ ih | choiceL _ ih => exact ⟨by simp [mentions, (ih ht).1], (ih ht).2⟩
  | seqR _ _ ih | choiceR _ _ ih => exact ⟨by simp [mentions, (ih ht).1], (ih ht).2⟩
  | plus _ ih =>
    refine ⟨?_, (ih ht).2⟩
    have := (ih ht).1
    simpa [mentions] using this
  | @call k _ i₀ _ _ _ _ _ hb _ ih =>
    have hk := around_closed _ _ hb (ih ht).1
    refine ⟨by simpa [mentions] using hk, fun f hf => ?_⟩
    rcases List.mem_append.mp hf with hf | hf
    · exact (ih ht).2 f hf
    · rw [List.mem_singleton.mp hf]; exact hk

/-! ## The paths of the opening tag -/

/-- A failure at the signature `k` of a snippet block (sec-grammar-notation-syntax-errors): what was
    expected is the signature, or a terminal that could have continued the white space or the name
    before `k`; the invocations `s` in the snippet block are those of white space and of the
    name. -/
def InSignature (k : Nat) (s : List (Nat × Nat)) (ex : Expected) : Prop :=
  (ex = .ext .snippetParameters k ∨ (∃ x j, ex = .ext x j ∧ parserExternal x = false) ∨ ex = .cls ∨
    ∃ cs, ex = .lit cs 0) ∧ ∀ f ∈ s, f.1 ∈ [0, 2, 3, 4, 87] ∧ (f.1 = 2 ∨ f.1 = 3 → f.2 < k)

/-- The end `t` of a path at `q`, with the invocations `s`, fails at the latest at `k`, and there as
    `InSignature` says; and it is `@LexicalDeclaration` only at a `#`. -/
def Ends (S : Array Nat) (X : Ext) (k : Nat) (s : List (Nat × Nat)) (t : Expr) (q : Nat) (Δ : Env) :
    Prop :=
  (∀ stk p ex, TermFail grammar S X (s ++ stk) Δ t q p ex → p ≤ k ∧
    (p = k → InSignature k s ex)) ∧
  (t = .ext .lexicalDeclaration → S[q]? = some 35)

/-- Whether `e` is a choice of terminals of one code point that is none of the marks `#`, `:`, `/`
    and `@` (the terminals of `Identifier`, sec-identifier-syntax). -/
def single : Expr → Bool
  | .ext x => x == .unicodeIDStart || x == .unicodeIDContinue
  | .lit [c] false => !(c == 35 || c == 58 || c == 47 || c == 64)
  | .choice a b => single a && single b
  | _ => false

/-- Whether `c` is one of the marks `#`, `:`, `/` and `@` that follow the `{` of a tag
    (sec-blocks-syntax-errors). -/
def mark (c : Nat) : Bool := c == 35 || c == 58 || c == 47 || c == 64

section
variable {S : Array Nat} {X : Ext} {Γ Γ' Δ : Env}

theorem single_chain {e : Expr} {i : Nat} {s : List (Nat × Nat)} {t : Expr} {q : Nat}
    (h : Chain grammar S X e i Γ s t q Δ) (hs : single e = true) :
    s = [] ∧ q = i ∧ single t = true := by
  induction h with
  | here => exact ⟨rfl, rfl, hs⟩
  | choiceL _ ih => exact ih (by simp only [single, Bool.and_eq_true] at hs; exact hs.1)
  | choiceR _ _ ih => exact ih (by simp only [single, Bool.and_eq_true] at hs; exact hs.2)
  | _ => simp [single] at hs

theorem single_fail {t : Expr} {q p : Nat} {ex : Expected} {stk : List (Nat × Nat)}
    (ht : single t = true) (h : TermFail grammar S X stk Δ t q p ex) : p = q ∧
      ((∃ x j, ex = .ext x j ∧ parserExternal x = false) ∨ ex = .cls ∨ ∃ cs, ex = .lit cs 0) := by
  cases h with
  | @lit cps ci q hl =>
    match cps, ci with
    | [c], false =>
      have h0 : litK S stk [c] false q = 0 := by
        unfold litK; split
        · rfl
        · have := (litFailAt_first hl).1; simp only [List.length_cons, List.length_nil] at this; omega
      rw [h0]; exact ⟨rfl, .inr (.inr ⟨_, rfl⟩)⟩
    | [], _ | _ :: _ :: _, _ | [_], true => simp [single] at ht
  | @ext x q _ =>
    have hx : parserExternal x = false := by revert ht; cases x <;> decide
    rw [hx]; exact ⟨rfl, .inl ⟨x, q, rfl, hx⟩⟩
  | _ => simp [single] at ht

theorem single_match (hU : UnicodeBy S X) {e : Expr} {i j : Nat}
    (h : Match grammar S X e i Γ (some (j, Γ'))) (hs : single e = true) :
    j = i + 1 ∧ mark (cpAt S i) = false := by
  generalize hr : some (j, Γ') = r at h
  induction h with
  | @lit cps ci i _ =>
    match cps, ci with
    | [c], false =>
      by_cases hc : S[i]? = some c
      · simp only [litStep, litAt, hc] at hr
        have hc' : cpAt S i = c := by simp [cpAt, hc]
        simp only [Bool.false_eq_true, ite_false, beq_self_eq_true, Bool.true_and, ite_true,
          List.length_cons, List.length_nil, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
        refine ⟨hr.1, ?_⟩
        rw [hc']; simpa [single, mark] using hs
      · have : litStep S [c] false i = none := by
          cases hS : S[i]? with
          | none => simp [litStep, litAt, hS]
          | some d =>
            have : (d == c) = false := beq_eq_false_iff_ne.mpr fun e => hc (by rw [hS, e])
            simp [litStep, litAt, hS, this]
        rw [this] at hr; cases hr
    | [], _ | _ :: _ :: _, _ | [_], true => simp [single] at hs
  | @ext x i _ =>
    cases hx : X x i with
    | none => rw [hx] at hr; cases hr
    | some j' =>
      rw [hx] at hr
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, -⟩ := hr
      have key : ∀ c, (c < 128 → isAsciiLetter c = true ∨ (48 ≤ c ∧ c ≤ 57) ∨ c = 95) →
          mark c = false := by
        intro c h
        by_cases hc : c < 128
        · have := h hc
          simp only [isAsciiLetter, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
          simp only [mark, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
          omega
        · simp only [mark, Bool.or_eq_false_iff, beq_eq_false_iff_ne]; omega
      cases x with
      | unicodeIDStart =>
        obtain ⟨h1, h2⟩ := (hU i j).1 hx
        exact ⟨h1, key _ fun h => .inl (h2 h)⟩
      | unicodeIDContinue =>
        obtain ⟨h1, h2⟩ := (hU i j).2 hx
        exact ⟨h1, key _ h2⟩
      | _ => exact absurd hs (by decide)
  | choiceOk _ ih => exact ih (by simp only [single, Bool.and_eq_true] at hs; exact hs.1) hr
  | choiceNext _ _ _ ih => exact ih (by simp only [single, Bool.and_eq_true] at hs; exact hs.2) hr
  | _ => simp [single] at hs

/-- The definition of `Identifier` (sec-identifier-syntax). -/
theorem identifier_rule : ∃ e₁ e₃ e₄, grammar.rules[NT.Identifier]? = some (.seq (.not e₁)
      (.seq (.ref NT.IdentifierStart) (.star (.ref NT.IdentifierPart)))) ∧
    grammar.rules[NT.IdentifierStart]? = some e₃ ∧ grammar.rules[NT.IdentifierPart]? = some e₄ ∧
    single e₃ = true ∧ single e₄ = true :=
  ⟨.seq (.ref 5) (.not (.ref 4)), rule3, rule4, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

theorem ends_of {k : Nat} {s : List (Nat × Nat)} {t : Expr} {q : Nat}
    (h : ∀ stk p ex, ¬ TermFail grammar S X stk Δ t q p ex) (ht : t ≠ .ext .lexicalDeclaration) :
    Ends S X k s t q Δ :=
  ⟨fun stk _ _ h' => (h (s ++ stk) _ _ h').elim, fun h' => (ht h').elim⟩

/-- The invocation of `SnippetBlock` around a path adds no failure (sec-match step 3). -/
theorem Ends.frame {k i : Nat} {s : List (Nat × Nat)} {t : Expr} {q : Nat} (h : Ends S X k s t q Δ) :
    Ends S X k (s ++ [(NT.SnippetBlock, i)]) t q Δ := by
  refine ⟨fun stk p ex ht => ?_, h.2⟩
  rw [List.append_assoc] at ht
  obtain ⟨h1, h2⟩ := h.1 _ _ _ ht
  refine ⟨h1, fun hp => ⟨(h2 hp).1, fun f hf => ?_⟩⟩
  rcases List.mem_append.mp hf with hf | hf
  · exact (h2 hp).2 f hf
  · rw [List.mem_singleton.mp hf]; exact ⟨by simp, fun h => absurd h (show ¬ (_ = 2 ∨ _ = 3) by simp only; decide)⟩

theorem ends_seq {k : Nat} {s : List (Nat × Nat)} {a b : Expr} {q : Nat} :
    Ends S X k s (.seq a b) q Δ := ends_of (fun _ _ _ h => by cases h) (fun h => by cases h)

theorem ends_ref {k : Nat} {s : List (Nat × Nat)} {n q : Nat} :
    Ends S X k s (.ref n) q Δ := ends_of (fun _ _ _ h => by cases h) (fun h => by cases h)

theorem ends_star {k : Nat} {s : List (Nat × Nat)} {a : Expr} {q : Nat} :
    Ends S X k s (.star a) q Δ := ends_of (fun _ _ _ h => by cases h) (fun h => by cases h)

/-- A literal that matches ends no failing path (sec-match step 1). -/
theorem ends_lit {k : Nat} {s : List (Nat × Nat)} {cs : List Nat} {i j q : Nat} {t : Expr}
    (hm : Match grammar S X (.lit cs false) i Γ (some (j, Γ')))
    (h : Chain grammar S X (.lit cs false) i Γ s t q Δ) : Ends S X k s t q Δ := by
  cases h
  refine ends_of (fun _ _ _ h => ?_) (fun h => by cases h)
  cases h with
  | lit hl =>
    generalize hr : some (j, Γ') = r at hm
    cases hm; rw [hl] at hr; cases hr

/-- The paths of white space (sec-white-space) fail at the end of the run at the latest. -/
theorem ws_ends (hX : ExtSound External.mayBeEmpty S X) {n i b k : Nat} {s : List (Nat × Nat)}
    {t : Expr} {q : Nat} (hn : n = NT.OptionalWhiteSpace ∧ b ≤ k ∨ n = NT.RequiredWhiteSpace ∧ b < k)
    (hm : Match grammar S X (.ref n) i Γ (some (b, Γ')))
    (h : Chain grammar S X (.ref n) i Γ s t q Δ) : Ends S X k s t q Δ := by
  have hcls : ∀ {neg rs q₀ Γ₀ s t q Δ}, q₀ ≤ k → (q₀ = k → ∀ f ∈ s, f.1 = 0) →
      Chain grammar S X (.cls neg rs) q₀ Γ₀ [] t q Δ → Ends S X k s t q Δ := by
    intro neg rs q₀ Γ₀ s t q Δ h1 h2 h
    cases h
    refine ⟨fun stk p ex h => ?_, fun h => by cases h⟩
    cases h
    exact ⟨h1, fun hk => ⟨.inr (.inr (.inl rfl)), fun f hf => by rw [h2 hk f hf]; simp⟩⟩
  have hnil : ∀ {neg rs q₀ Γ₀ s t q Δ}, Chain grammar S X (.cls neg rs) q₀ Γ₀ s t q Δ → s = [] := by
    intro neg rs q₀ Γ₀ s t q Δ h; cases h; rfl
  rcases hn with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
  · rcases chain_ref optional_rule h with rfl | ⟨s', rfl, hc⟩
    · exact ends_ref
    · have hm' : ∃ Γ₁, Match grammar S X rule0 i Γ (some (b, Γ₁)) := by
        obtain ⟨j, hj, hr⟩ := (optional_iff _ _ _).mp hm
        cases hj
        obtain ⟨j', h1, h2⟩ := star_run (S := S) (X := X) i Γ
        rw [← h1.unique hr]; exact ⟨_, h2⟩
      obtain ⟨Γ₁, hm'⟩ := hm'
      rcases chain_star hX hc hm' with rfl | ⟨q₀, Γ₀, _, h2, hc⟩
      · exact ends_star
      · obtain rfl := hnil hc
        exact hcls (by omega) (fun _ f hf => by simp at hf; rw [hf]) hc
  · rcases chain_ref required_rule h with rfl | ⟨s', rfl, hc⟩
    · exact ends_ref
    · have hrun : i < b ∧ WsRun S i b := by
        rcases (required_iff _ _ _).mp hm with ⟨j, hj, h1, h2⟩ | ⟨hj, _⟩
        · cases hj; exact ⟨h1, h2⟩
        · cases hj
      have hw : WsAt S i := hrun.2.lt_iff.mp hrun.1
      cases hc with
      | here => exact ends_of (fun _ _ _ h => by cases h) (fun h => by cases h)
      | plus hc =>
        rcases chain_seq hc (cls_ws Γ hw) with rfl | hc | hc
        · exact ends_seq
        · obtain rfl := hnil hc
          exact hcls (by omega) (fun e => by omega) hc
        · obtain ⟨j', h1, h2⟩ := star_run (S := S) (X := X) (i + 1) Γ
          have : j' = b := by
            refine WsRun.unique (i := i) ⟨by have := h1.1; omega, fun m h3 h4 => ?_, h1.2.2⟩ hrun.2
            rcases Nat.lt_or_eq_of_le h3 with h5 | rfl
            · exact h1.2.1 m h5 h4
            · exact hw
          subst this
          rcases chain_star hX hc h2 with rfl | ⟨q₀, Γ₀, _, h2, hc⟩
          · exact ends_star
          · obtain rfl := hnil hc
            exact hcls (by omega) (fun e => by omega) hc

/-- A negative lookahead that matches: its operand fails, and nothing is read (sec-match step 13). -/
theorem not_inv {e : Expr} {i : Nat} {p : Nat × Env} (h : Match grammar S X (.not e) i Γ (some p)) :
    p = (i, Γ) ∧ Match grammar S X e i Γ none := by
  generalize hr : some p = r at h
  cases h with
  | @not _ _ _ r h =>
    cases r with
    | none => simp at hr; exact ⟨hr, h⟩
    | some r => simp at hr

/-- The code points of a name are none of the marks `#`, `:`, `/` and `@`, the name is not empty, and
    its paths fail at its end at the latest (sec-identifier-syntax). -/
theorem name_ends (hX : ExtSound External.mayBeEmpty S X) (hU : UnicodeBy S X) {a b : Nat}
    (hm : Match grammar S X (.ref NT.Identifier) a Γ (some (b, Γ'))) :
    a < b ∧ (∀ m, a ≤ m → m < b → mark (cpAt S m) = false) ∧
    ∀ k s t q Δ, b ≤ k → Chain grammar S X (.ref NT.Identifier) a Γ s t q Δ → Ends S X k s t q Δ := by
  obtain ⟨e₁, e₃, e₄, r2, r3, r4, s3, s4⟩ := identifier_rule
  have single_ref : ∀ {n e}, grammar.rules[n]? = some e → single e = true → ∀ {i j Γ Γ'},
      Match grammar S X (.ref n) i Γ (some (j, Γ')) → j = i + 1 ∧ mark (cpAt S i) = false := by
    intro n e hn hs i j Γ Γ' h
    generalize hr : some (j, Γ') = r at h
    generalize he : Expr.ref n = e' at h
    cases h with
    | @ref _ _ _ _ r hb h =>
      cases he; rw [hn] at hb; cases hb
      cases r with
      | none => cases hr
      | some r => cases hr; exact single_match hU h hs
    | _ => cases he
  -- the code points of the repetition of IdentifierPart
  have hstar : ∀ {i Γ₀ r}, Match grammar S X (.star (.ref NT.IdentifierPart)) i Γ₀ r →
      ∀ b Γ', r = some (b, Γ') → i ≤ b ∧ ∀ m, i ≤ m → m < b → mark (cpAt S m) = false := by
    intro i Γ₀ r h
    generalize he : Expr.star (.ref NT.IdentifierPart) = e at h
    induction h with
    | starDone _ => intro b Γ' h; cases h; exact ⟨Nat.le_refl _, fun m h1 h2 => by omega⟩
    | starStep h _ _ ih =>
      cases he
      intro b Γ' hr
      obtain ⟨rfl, h1⟩ := single_ref r4 s4 h
      obtain ⟨h2, h3⟩ := ih rfl b Γ' hr
      refine ⟨by omega, fun m h4 h5 => ?_⟩
      rcases Nat.lt_or_eq_of_le h4 with h6 | rfl
      · exact h3 m h6 h5
      · exact h1
    | _ => cases he
  generalize hr : some (b, Γ') = r at hm
  generalize he : Expr.ref NT.Identifier = e' at hm
  cases hm with
  | @ref _ _ _ _ r hb hm =>
    cases he; rw [r2] at hb; cases hb
    cases r with
    | none => cases hr
    | some r =>
      cases hr
      cases hm with
      | seqOk hn hm =>
        obtain ⟨hp, hn'⟩ := not_inv hn
        cases hp
        cases hm with
        | seqOk h3 h4 =>
          obtain ⟨rfl, h5⟩ := single_ref r3 s3 h3
          obtain ⟨h6, h7⟩ := hstar h4 _ _ rfl
          refine ⟨by omega, fun m h8 h9 => ?_, fun k s t q Δ hk hc => ?_⟩
          · rcases Nat.lt_or_eq_of_le h8 with h10 | rfl
            · exact h7 m h10 h9
            · exact h5
          · rcases chain_ref r2 hc with rfl | ⟨s₁, rfl, hd⟩
            · exact ends_ref
            · rcases chain_seq hd hn with rfl | hd | hd
              · exact ends_seq
              · cases hd
                refine ends_of (fun _ _ _ h => ?_) (fun h => by cases h)
                cases h with
                | not h => cases h.det hn'
              · rcases chain_seq hd h3 with rfl | hd | hd
                · exact ends_seq
                · rcases chain_ref r3 hd with rfl | ⟨s₂, rfl, hl⟩
                  · exact ends_ref
                  · obtain ⟨rfl, rfl, ht⟩ := single_chain hl s3
                    refine ⟨fun stk p ex h => ?_, fun h => by subst h; exact absurd ht (by decide)⟩
                    obtain ⟨rfl, -⟩ := single_fail ht h
                    exact ⟨by omega, fun e => by omega⟩
                · rcases chain_star hX hd h4 with rfl | ⟨q₀, Γ₀, h11, h12, hl⟩
                  · exact ends_star
                  · rcases chain_ref r4 hl with rfl | ⟨s₂, rfl, hr⟩
                    · exact ends_ref
                    · obtain ⟨rfl, rfl, ht⟩ := single_chain hr s4
                      refine ⟨fun stk p ex h => ?_, fun h => by subst h; exact absurd ht (by decide)⟩
                      obtain ⟨rfl, h13⟩ := single_fail ht h
                      refine ⟨by omega, fun e => ⟨.inr h13, fun f hf => ?_⟩⟩
                      simp only [List.nil_append, List.singleton_append, List.mem_cons,
                        List.not_mem_nil, or_false] at hf
                      rcases hf with rfl | rfl
                      · exact ⟨by simp, fun h => absurd h (show ¬ (_ = 2 ∨ _ = 3) by simp only; decide)⟩
                      · exact ⟨by simp, fun _ => by simp only; omega⟩
  | _ => cases he

/-- Where the ECMAScript parser reads its first token (sec-white-space): the end of the run. -/
theorem extFailPos_run {a m : Nat} (h : WsRun S a m) : extFailPos S a = m :=
  ctx_skipWs { S := S, ts := false, refs := [], topLevel := fun _ => [] } h

/-- `SvelteSyntax.Generated.rule87` (sec-snippet-block-syntax) up to the signature. -/
theorem snippet_rule : ∃ e, grammar.rules[NT.SnippetBlock]? = some (.seq (.lit (cps "{") false)
    (.seq (.ref NT.OptionalWhiteSpace) (.seq (.lit (cps "#snippet") false)
      (.seq (.ref NT.RequiredWhiteSpace) (.seq (.ref NT.Identifier) (.seq (.ref NT.OptionalWhiteSpace)
        (.seq (.ext .snippetParameters) e))))))) :=
  ⟨.seq (.ref 0) (.seq (.lit [125] false) (.seq (.ref 15) (.ref 88))), by decide +kernel⟩

/-- **The paths of a snippet block whose signature is not matched** (snippet.syntax.type-parameters,
    sec-grammar-notation-syntax-errors): with the signature at `k`, none fails after `k`, and at
    `k` only `@SnippetParameters` fails, and the terminals that could have continued the name or
    the white space before it. The path to the signature is one of them, and
    `SnippetBlock` fails. The code points from the
    white space before the name to `k` are none of the marks `#`, `:`, `/` and `@`. -/
theorem snippet_ends (hX : ExtSound External.mayBeEmpty S X) (hU : UnicodeBy S X) {i k : Nat}
    {N : Forest} (ho : SnippetOpen S X Γ i k N) (hx : X .snippetParameters k = none) :
    (∀ s t q Δ, Chain grammar S X (.ref NT.SnippetBlock) i Γ s t q Δ → Ends S X k s t q Δ) ∧
    Chain grammar S X (.ref NT.SnippetBlock) i Γ [(NT.SnippetBlock, i)] (.ext .snippetParameters) k Γ ∧
    Match grammar S X (.ref NT.SnippetBlock) i Γ none ∧
    ∃ a, a < k ∧ i + 1 < a ∧ isWs (cpAt S a) = true ∧
      ∀ m, a ≤ m → m < k → mark (cpAt S m) = false := by
  obtain ⟨h1, h, a, b, h2, h3, ⟨h4, h4'⟩, h5, h6⟩ := ho
  obtain ⟨e, hr⟩ := snippet_rule
  have lit : ∀ {s i j}, TextAt S i s → j = i + (cps s).length →
      Match grammar S X (.lit (cps s) false) i Γ (some (j, Γ)) := by
    intro s i j ht hj
    have := (litStep_iff s i j).mpr ⟨ht, hj⟩
    simpa [this] using Match.lit (g := grammar) (S := S) (X := X) (cps := cps s) (ci := false) (i := i) (Γ := Γ)
  have m1 := lit (j := i + 1) ((text_brace i).mpr h1) rfl
  have m2 : Match grammar S X (.ref NT.OptionalWhiteSpace) (i + 1) Γ (some (h, Γ)) :=
    (optional_iff _ _ _).mpr ⟨h, rfl, h2⟩
  have m3 := lit (j := h + (cps "#snippet").length) h3 rfl
  have m4 : Match grammar S X (.ref NT.RequiredWhiteSpace) (h + (cps "#snippet").length) Γ (some (a, Γ)) :=
    (required_iff _ _ _).mpr (.inl ⟨a, rfl, h4', h4⟩)
  have m5 : Match grammar S X (.ref NT.Identifier) a Γ (some (b, Γ)) := h5.toMatch
  have m6 : Match grammar S X (.ref NT.OptionalWhiteSpace) b Γ (some (k, Γ)) :=
    (optional_iff _ _ _).mpr ⟨k, rfl, h6⟩
  obtain ⟨n1, n2, n3⟩ := name_ends hX hU m5
  have l1 : (cps "#snippet").length = 8 := by decide
  have l2 := h2.1
  have l3 := h6.1
  have hk : ¬ WsAt S k := h6.2.2
  have m7 : Match grammar S X (.ext .snippetParameters) k Γ none := by
    simpa [hx] using Match.ext (g := grammar) (S := S) (X := X) (x := .snippetParameters) (i := k) (Γ := Γ)
  refine ⟨fun s t q Δ hc => ?_, .call hr (.seqR m1 (.seqR m2 (.seqR m3 (.seqR m4 (.seqR m5
    (.seqR m6 (.seqL .here))))))), Match.ref (r := none) hr (.seqOk m1 (.seqOk m2 (.seqOk m3
    (.seqOk m4 (.seqOk m5 (.seqOk m6 (.seqFail m7))))))), a - 1, by omega, by omega, ?_, fun m h7 h8 => ?_⟩
  · rcases chain_ref hr hc with rfl | ⟨s', rfl, c⟩
    · exact ends_ref
    · refine Ends.frame ?_
      rcases chain_seq c m1 with rfl | c | c
      · exact ends_seq
      · exact ends_lit m1 c
      rcases chain_seq c m2 with rfl | c | c
      · exact ends_seq
      · exact ws_ends hX (.inl ⟨rfl, by omega⟩) m2 c
      rcases chain_seq c m3 with rfl | c | c
      · exact ends_seq
      · exact ends_lit m3 c
      rcases chain_seq c m4 with rfl | c | c
      · exact ends_seq
      · exact ws_ends hX (.inr ⟨rfl, by omega⟩) m4 c
      rcases chain_seq c m5 with rfl | c | c
      · exact ends_seq
      · exact n3 k _ _ _ _ l3 c
      rcases chain_seq c m6 with rfl | c | c
      · exact ends_seq
      · exact ws_ends hX (.inl ⟨rfl, Nat.le_refl _⟩) m6 c
      rcases chain_seq_none c m7 with rfl | c
      · exact ends_seq
      · cases c
        refine ⟨fun stk p ex h => ?_, fun h => by cases h⟩
        cases h
        have hr : WsRun S k k := ⟨Nat.le_refl _, fun m h1 h2 => by omega, hk⟩
        rw [show parserExternal .snippetParameters = true from rfl, extFailPos_run hr]
        exact ⟨Nat.le_refl _, fun _ => ⟨.inl rfl, by simp⟩⟩
  · have := h4.2.1 (a - 1) (by omega) (by omega)
    exact (wsAt_iff _ _).mp this
  · have ws : ∀ c, isWs c = true → mark c = false := by
      intro c hc
      cases hm : mark c with
      | false => rfl
      | true =>
        simp only [mark, Bool.or_eq_true, beq_iff_eq] at hm
        rcases hm with ((rfl | rfl) | rfl) | rfl <;> exact absurd hc (by decide)
    by_cases h9 : m < a
    · obtain rfl : m = a - 1 := by omega
      exact ws _ ((wsAt_iff _ _).mp (h4.2.1 _ (by omega) (by omega)))
    · by_cases h10 : m < b
      · exact n2 m (by omega) h10
      · exact ws _ ((wsAt_iff _ _).mp (h6.2.1 _ (by omega) (by omega)))

end

end SvelteSyntax.Pkg10TemplateTags01
