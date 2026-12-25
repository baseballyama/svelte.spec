/-
  Annex D.4 (SvelteSyntax), work package 02-markup-01: from the paths of Match to the code that the
  classifier `syntaxCode` reports (sec-grammar-notation-syntax-errors).

  * `Reaches S X s t q Δ`: the match of the source text reaches the expression `t` at `q`, inside the
    invocations `s`; `Reaches.fails` turns the failure of a terminal there into a failure of the
    source text (`FailsIn`);
  * `code_of_rule`: where the source text stops being matchable, if the construct of a rule is being
    read there and the construct of no earlier rule is (`Before`), the code of the source text is
    the code of that rule. This is the reading of sec-grammar-notation-syntax-errors: "the code is
    determined by the construct being read where the source text stops being matchable", and "when a
    source text contains more than one error condition", the first of the reading strategy;
  * the text at a position (`hasAt`, `WsRun`) and the results of the terminals there.
-/
import SvelteSyntax.Pkg02Markup01Eval
import SvelteSyntax.Pkg00Front01

namespace SvelteSyntax.Pkg02Markup01

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.RowsFail SvelteSyntax.Pkg00Front01

variable {S : Array Nat} {X : Ext}

/-! ## Reaching a construct -/

/-- `Reaches S X s t q Δ`: in the match of the source text (Match(`Component`, 0, ∅),
    sec-grammar-notation-goal), Match reaches the expression `t` at the position `q` in the
    environment `Δ`, inside the nonterminal invocations `s` (innermost first, each with its start). -/
def Reaches (S : Array Nat) (X : Ext) (s : List (Nat × Nat)) (t : Expr) (q : Nat) (Δ : Env) : Prop :=
  ∃ es, Reads S X es s t q Δ

/-- `FailsIn S X p s ex`: a path of the match of the source text fails at `p` inside the
    invocations `s`, where `ex` was expected (sec-grammar-notation-syntax-errors). -/
def FailsIn (S : Array Nat) (X : Ext) (p : Nat) (s : List (Nat × Nat)) (ex : Expected) : Prop :=
  ∃ L, Fails S X p { fail := { expected := ex, stack := s }, last := L }

theorem Reaches.step {s t q Δ s' t' q' Δ'} (h : Reaches S X s t q Δ) {fs}
    (hp : Path grammar S X s t q Δ fs s' t' q' Δ') : Reaches S X s' t' q' Δ' := by
  obtain ⟨es, h⟩ := h
  exact h.trans hp

/-- The definition of a nonterminal is reached where the nonterminal is (sec-match step 3). -/
theorem Reaches.call {s k q Δ b} (h : Reaches S X s (.ref k) q Δ) (hb : grammar.rules[k]? = some b) :
    Reaches S X ((k, q) :: s) b q Δ := h.step (.call hb .here)

theorem Reaches.fails {s t q Δ p ex} (h : Reaches S X s t q Δ)
    (ht : TermFail grammar S X s Δ t q p ex) : FailsIn S X p s ex := by
  obtain ⟨es, h⟩ := h
  exact ⟨lastOf none es, es, t, q, Δ, h, ht, rfl⟩

/-- After the first part of a sequence matched, Match reaches the rest (sec-match step 7). -/
theorem Reaches.next {s a b q Δ j Δ'} (h : Reaches S X s (.seq a b) q Δ)
    (ha : Match grammar S X a q Δ (some (j, Δ'))) : Reaches S X s b j Δ' := by
  obtain ⟨es, he⟩ := Match.toMatchE ha _ _ rfl s
  exact h.step (.seqR he .here)

theorem Reaches.first {s a b q Δ} (h : Reaches S X s (.seq a b) q Δ) : Reaches S X s a q Δ :=
  h.step (.seqL .here)

theorem Reaches.left {s a b q Δ} (h : Reaches S X s (.choice a b) q Δ) : Reaches S X s a q Δ :=
  h.step (.choiceL .here)

/-- After the first alternative failed, Match reaches the second (sec-match step 8). -/
theorem Reaches.right {s a b q Δ} (h : Reaches S X s (.choice a b) q Δ)
    (ha : Match grammar S X a q Δ none) : Reaches S X s b q Δ := h.step (.choiceR ha .here)

/-- A repetition reaches its operand where the repetitions before it end (sec-match step 10). -/
theorem Reaches.starEnd {s a q Δ j Δ'} (h : Reaches S X s (.star a) q Δ)
    (hm : Match grammar S X (.star a) q Δ (some (j, Δ'))) : Reaches S X s a j Δ' := by
  obtain ⟨es, he⟩ := Match.toMatchE hm _ _ rfl s
  suffices ∀ {stk e i Γ k Θ fs}, MatchE grammar S X stk e i Γ k Θ fs → ∀ a, e = .star a →
      ∃ gs, Path grammar S X stk (.star a) i Γ gs stk a k Θ by
    obtain ⟨gs, hp⟩ := this he a rfl
    exact h.step hp
  intro stk e i Γ k Θ fs hm
  induction hm with
  | starDone _ => intro a ha; cases ha; exact ⟨_, .starIn .here⟩
  | starStep h1 _ _ ih => intro a ha; cases ha; obtain ⟨gs, hp⟩ := ih _ rfl; exact ⟨_, .starNext h1 hp⟩
  | _ => intro a ha; cases ha

/-! ## No markup inside a top-level style element -/

/-- The nonterminals of an expression (sec-grammar-notation-expressions). -/
def refsOf : Expr → List Nat
  | .ref k => [k]
  | .capture _ e | .opt e | .star e | .plus e | .and e | .not e => refsOf e
  | .seq a b | .choice a b => refsOf a ++ refsOf b
  | _ => []

/-- The nonterminals that occur in a top-level `style` element (sec-style-element): the white space,
    the restricted attributes, and the productions of the style sheet. -/
def styleNTs : List Nat := [0, 1, 8, 10, 11, 12] ++ (List.range 50).map (· + 130)

/-- `styleNTs` is closed under the productions, and contains those of `StyleElement`. -/
theorem styleNTs_closed : ∀ k ∈ NT.StyleElement :: styleNTs, ∀ b, grammar.rules[k]? = some b →
    ∀ m ∈ refsOf b, m ∈ styleNTs := by
  have h : ((NT.StyleElement :: styleNTs).all fun k => ((grammar.rules[k]?.map refsOf).getD []).all
      styleNTs.contains) = true := by decide +kernel
  intro k hk b hb m hm
  have := List.all_eq_true.mp h k hk
  rw [hb] at this
  have := List.all_eq_true.mp this m hm
  simpa using this

theorem Path.style {stk e i Γ es s t q Δ} (h : Path grammar S X stk e i Γ es s t q Δ) :
    (inStyle stk = true → ∀ m ∈ refsOf e, m ∈ styleNTs) →
      inStyle s = true → ∀ m ∈ refsOf t, m ∈ styleNTs := by
  induction h with
  | here => exact id
  | capture _ ih | opt _ ih | starIn _ ih => exact ih
  | starNext _ _ ih => exact ih
  | plus _ ih => intro h; exact ih (fun hs m hm => h hs m (by simpa [refsOf] using hm))
  | seqL _ ih | choiceL _ ih =>
    intro h; exact ih (fun hs m hm => h hs m (List.mem_append_left _ hm))
  | seqR _ _ ih | choiceR _ _ ih =>
    intro h; exact ih (fun hs m hm => h hs m (List.mem_append_right _ hm))
  | @call stk k b i _ _ _ _ _ _ hk _ ih =>
    intro h
    refine ih (fun hs m hm => ?_)
    refine styleNTs_closed k ?_ b hk m hm
    simp only [inStyle, List.any_cons, Bool.or_eq_true, beq_iff_eq] at hs
    rcases hs with hs | hs
    · exact hs ▸ List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (h hs k (by simp [refsOf]))

/-- **Markup is not read inside a top-level `style` element** (sec-style-element): where Match
    reaches a nonterminal that is not one of the style sheet, no invocation around it is that of
    `StyleElement`, so a literal is recorded where it stops matching (`litFailAt`). -/
theorem Reaches.notStyle {s k q Δ} (h : Reaches S X s (.ref k) q Δ) (hk : k ∉ styleNTs) :
    inStyle s = false := by
  obtain ⟨es, h⟩ := h
  cases hs : inStyle s with
  | false => rfl
  | true =>
    refine absurd (h.style (fun h => ?_) hs k (by simp [refsOf])) hk
    cases h

/-! ## The code of the source text -/

/-- The source text is rejected by the grammar (notation.grammar.whole-input): Match(`Component`, 0, ∅)
    does not match all of it. -/
def Rejected (S : Array Nat) (X : Ext) : Prop :=
  ¬ ∃ Γ, Match grammar S X (.ref goal) 0 [] (some (S.size, Γ))

/-- The match of the source text tries `ScriptElement` where the last node ends, so if it reaches the
    end of the source text, a path fails there (sec-component-syntax). -/
theorem fails_end_of_match {Γ : Env} (h : Match grammar S X (.ref goal) 0 [] (some (S.size, Γ))) :
    ∃ q y, S.size ≤ q ∧ Fails S X q y := by
  have r6 : grammar.rules[goal]? = some rule6 := by decide +kernel
  have r9 : grammar.rules[9]? = some rule9 := by decide +kernel
  have h0 : Reaches S X [] (.ref goal) 0 [] := ⟨[], .here⟩
  generalize hr : some (S.size, Γ) = r at h
  cases h with
  | @ref _ b _ _ r0 hk hm =>
    rw [r6] at hk; cases hk
    cases r0 with
    | none => cases hr
    | some q =>
      obtain ⟨j, Θ⟩ := q
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, -⟩ := hr
      have hp := ((((h0.call r6).starEnd hm).left).call r9).first
      have hn : litAt S false [60, 115, 99, 114, 105, 112, 116] S.size = false := by simp [litAt]
      obtain ⟨es, hp⟩ := hp
      have ht : litStep S [60, 115, 99, 114, 105, 112, 116] false S.size = none := by
        unfold litStep; rw [hn]; rfl
      have hf := TermFail.lit (g := grammar) (X := X) (stk := [(9, S.size), (goal, 0)]) (Δ := Θ) ht
      exact ⟨_, { fail := { expected := _, stack := [(9, S.size), (goal, 0)] }, last := lastOf none es },
        Nat.le_add_right _ _, es, _, _, _, hp, hf, rfl⟩

/-- **A source text that stops being matchable before its end is rejected**
    (sec-grammar-notation-syntax-errors, notation.grammar.whole-input). So the theorems about an
    error before the end of the source text conclude that it is an error, and do not assume it. -/
theorem rejected_of_stops {p : Nat} (hs : StopsAt S X p) (hp : p < S.size) : Rejected S X := by
  rintro ⟨Γ, hm⟩
  obtain ⟨q, y, hq, hy⟩ := fails_end_of_match hm
  exact absurd (Nat.le_trans hq (hs.2 _ y hy)) (Nat.not_le.mpr hp)

/-- No declaration tag has an error (sec-externallexicaldeclaration, decl.invalid-type): wherever
    the match of the source text reaches `@LexicalDeclaration` and it fails, the failure has no code
    of its own. Such an error is reported before any error after it. -/
def NoDeclError (S : Array Nat) (X : Ext) (D : DeclOracle) : Prop :=
  ∀ s q Δ, Reaches S X s (.ext .lexicalDeclaration) q Δ → X .lexicalDeclaration q = none →
    Int.declFailCodeInt S X D q = none

/-- **No construct of an earlier rule is being read at `p`**: none of the first `n` rules of
    chapter 02 applies to a path of Match that fails at `p`. The order is that of the reading
    strategy of sec-source-text (`rules`). A source text with exactly one error condition satisfies
    it (sec-grammar-notation-syntax-errors). -/
def Before (S : Array Nat) (X : Ext) (p n : Nat) : Prop :=
  ∀ y, Fails S X p y → ∀ r ∈ (rules S X p).take n, r y = none

theorem Before.of_le {p m n : Nat} (h : Before S X p n) (hm : m ≤ n) : Before S X p m := by
  intro y hy r hr
  refine h y hy r ?_
  rw [← Nat.min_eq_left hm, ← List.take_take] at hr
  exact List.mem_of_mem_take hr

/-- The code after the retry of notation.syntax-error.ts-retry (`Full.tsRetry`), with the fuel of
    `syntaxCode`. -/
def withRetry (S : Array Nat) (X : Ext) (XTs : Option Ext) (c : String) : String :=
  tsRetry S X XTs (fuel S.size) c

/-- With [TS] true there is no retry. -/
theorem withRetry_none (c : String) : withRetry S X none c = c := rfl

/-- The retry changes only `expected_token` and `js_parse_error` (notation.syntax-error.ts-retry). -/
theorem withRetry_other (XTs : Option Ext) {c : String} (h1 : c ≠ "expected_token")
    (h2 : c ≠ "js_parse_error") : withRetry S X XTs c = c := by
  unfold withRetry tsRetry
  cases XTs with
  | none => rfl
  | some XT => simp [h1, h2]

/-- `js_parse_error` is not changed by the retry (notation.syntax-error.ts-retry). -/
theorem withRetry_js (XTs : Option Ext) : withRetry S X XTs "js_parse_error" = "js_parse_error" := by
  unfold withRetry tsRetry
  cases XTs with
  | none => rfl
  | some XT =>
    generalize interp grammar S XT (fuel S.size) (.ref goal) 0 [] = r
    simp only
    split
    · split
      · split <;> rfl
      · rfl
    · rfl

/-- **The retry applies only if the source text matches with [TS] true**
    (notation.syntax-error.ts-retry): if the grammar does not match the whole source text with the
    answers of the external nonterminals for [TS] true either, the code is unchanged. -/
theorem withRetry_rejected {XTs : Option Ext} (h : ∀ XT, XTs = some XT → Rejected S XT) (c : String) :
    withRetry S X XTs c = c := by
  unfold withRetry tsRetry
  cases XTs with
  | none => rfl
  | some XT =>
    simp only
    split
    · split
      · rename_i j Γ ts hi
        split
        · rename_i hj
          simp only [Bool.and_eq_true, beq_iff_eq] at hj
          obtain ⟨rfl, -⟩ := hj
          have := interp_sound_match hi
          exact absurd ⟨Γ, by simpa [strip] using this⟩ (h XT rfl)
        · rfl
      · rfl
    · rfl

theorem commentOpen_iff (hX : ExtSound External.mayBeEmpty S X) {p : Nat} (hs : StopsAt S X p) :
    commentOpen S (runL S X (fuel S.size)).2 = true ↔
      S.size ≤ p ∧ ∃ y, Fails S X p y ∧ (commentAt S y.fail).isSome := by
  simp only [commentOpen, farthest_eq S X hX hs, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    mem_fails_iff S X hX hs]

/-- `declCodeInt` finds no code when no declaration has an error (`NoDeclError`). -/
theorem declCode_none (hX : ExtSound External.mayBeEmpty S X) {D : DeclOracle}
    (hD : NoDeclError S X D) : Int.declCodeInt S X D (runL S X (fuel S.size)).2.decls = none := by
  unfold Int.declCodeInt
  rw [List.findSome?_eq_none_iff]
  intro q hq
  rcases (runL_step S X hX).decls q hq with h | ⟨es, s, Δ, h1, h2⟩
  · cases h
  · exact hD s q Δ ⟨es, h1⟩ h2

/-- The rules give the code `c` when the first rule that applies to a failure gives it. -/
theorem findSome_rules {fs : List FailureL} {c : String} :
    ∀ (l : List (FailureL → Option String)) (n : Nat) (r : FailureL → Option String),
      l[n]? = some r → (∀ y ∈ fs, ∀ r' ∈ l.take n, r' y = none) → (∃ y ∈ fs, r y = some c) →
      (∀ y ∈ fs, ∀ c', r y = some c' → c' = c) → l.findSome? (fun r => fs.findSome? r) = some c := by
  intro l
  induction l with
  | nil => intro n r h; simp at h
  | cons r0 l ih =>
    intro n r hr hb hy hu
    cases n with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hr
      subst hr
      have : fs.findSome? r0 = some c := by
        obtain ⟨y, hy, hc⟩ := hy
        cases hf : fs.findSome? r0 with
        | none => rw [List.findSome?_eq_none_iff] at hf; rw [hf y hy] at hc; cases hc
        | some c' =>
          obtain ⟨z, hz, hc'⟩ := List.exists_of_findSome?_eq_some hf
          rw [hu z hz c' hc']
      simp [this]
    | succ n =>
      simp only [List.getElem?_cons_succ] at hr
      have h0 : fs.findSome? r0 = none := by
        rw [List.findSome?_eq_none_iff]
        intro y hy
        exact hb y hy r0 (by simp)
      simp only [List.findSome?_cons, h0]
      exact ih n r hr (fun y hy r' hr' => hb y hy r' (by simp [hr'])) hy hu

/-- **The code of the construct being read where the source text stops being matchable**
    (sec-grammar-notation-syntax-errors). The source text is rejected by the grammar, or a comment
    in it is unterminated; no declaration tag has an error; it stops being matchable at `p`; no
    construct of a rule before the `n`th is being read there; the `n`th rule gives the code `c` for
    a path that fails there, and no other code for any other such path. Then `syntaxCode` is `c`,
    with the retry of notation.syntax-error.ts-retry. -/
theorem code_of_rule (hX : ExtSound External.mayBeEmpty S X) {XTs : Option Ext} {D : DeclOracle}
    (hD : NoDeclError S X D) {p : Nat} (hs : StopsAt S X p)
    (hrej : Rejected S X ∨ (S.size ≤ p ∧ ∃ y, Fails S X p y ∧ (commentAt S y.fail).isSome))
    {n : Nat} {r : FailureL → Option String} {c : String} (hr : (rules S X p)[n]? = some r)
    (hb : Before S X p n) (hy : ∃ y, Fails S X p y ∧ r y = some c)
    (hu : ∀ y, Fails S X p y → ∀ c', r y = some c' → c' = c) :
    syntaxCode S X XTs D = some (withRetry S X XTs c) := by
  have hpos := farthest_eq S X hX hs
  have hmem := mem_fails_iff S X hX hs
  have hdecl := declCode_none hX hD
  have hco := commentOpen_iff hX hs
  obtain ⟨r0, hr0, hm⟩ := runL_result S X hX
  have hmc : markupCode S X p (runL S X (fuel S.size)).2.fails = some c := by
    refine findSome_rules _ n r hr (fun y h => hb y ((hmem y).mp h)) ?_
      (fun y h => hu y ((hmem y).mp h))
    obtain ⟨y, hy, hc⟩ := hy
    exact ⟨y, (hmem y).mpr hy, hc⟩
  unfold syntaxCode syntaxCodeWith
  generalize runL S X (fuel S.size) = R at *
  obtain ⟨r1, fl⟩ := R
  simp only at hr0 hpos hdecl hmc hco ⊢
  subst hr0
  have hacc : (acceptedL S.size (some r0) && !commentOpen S fl) = false := by
    rcases hrej with hrej | hrej
    · cases r0 with
      | none => rfl
      | some j =>
        have : acceptedL S.size (some (some j)) = false := by
          simp only [acceptedL, beq_eq_false_iff_ne, ne_eq]
          intro hj
          exact hrej ⟨j.2.1, by simpa [hj] using hm⟩
        simp [this]
    · simp [hco.mpr hrej]
  simp only [hacc, Bool.false_eq_true, ite_false, withRetry, classifyMarkup, hdecl, hpos, hmc]

/-- `syntaxCode` reports an error exactly when the grammar rejects the source text or a comment that
    Match reaches is unterminated (sec-grammar-notation-syntax-errors, notation.grammar.whole-input,
    markup.comment.unterminated). -/
theorem syntaxCode_none_iff (hX : ExtSound External.mayBeEmpty S X) (XTs : Option Ext)
    (D : DeclOracle) :
    syntaxCode S X XTs D = none ↔ ¬ Rejected S X ∧
      ∀ y, Fails S X S.size y → commentAt S y.fail = none := by
  obtain ⟨r0, hr0, hm⟩ := runL_result S X hX
  have hstep := runL_step S X hX
  have hco : commentOpen S (runL S X (fuel S.size)).2 = false ↔
      ∀ y, Fails S X S.size y → commentAt S y.fail = none := by
    constructor
    · intro h y hy
      have hs := stops_end hX hy
      cases hc : commentAt S y.fail with
      | none => rfl
      | some s =>
        have := (commentOpen_iff hX hs).mpr ⟨Nat.le_refl _, y, hy, by simp [hc]⟩
        rw [h] at this; cases this
    · intro h
      cases hc : commentOpen S (runL S X (fuel S.size)).2 with
      | false => rfl
      | true =>
        simp only [commentOpen, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hc
        obtain ⟨h1, y, hy, h2⟩ := hc
        rcases hstep.only y hy with ⟨h', -⟩ | h'
        · cases h'
        · have := Fails.le hX h'
          have he : (runL S X (fuel S.size)).2.pos = S.size := by omega
          rw [he] at h'
          rw [h y h'] at h2; cases h2
  unfold syntaxCode syntaxCodeWith
  rw [← hco]
  generalize runL S X (fuel S.size) = R at *
  obtain ⟨r1, fl⟩ := R
  simp only at hr0 ⊢
  subst hr0
  have hacc : acceptedL S.size (some r0) = true ↔ ¬ Rejected S X := by
    unfold Rejected
    rw [Classical.not_not]
    constructor
    · intro h
      cases r0 with
      | none => cases h
      | some j =>
        simp only [acceptedL, beq_iff_eq] at h
        exact ⟨j.2.1, by simpa [h] using hm⟩
    · rintro ⟨Γ, h⟩
      have := hm.det h
      cases r0 with
      | none => simp at this
      | some j => simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at this; simp [acceptedL, this.1]
  rw [← hacc]
  cases acceptedL S.size (some r0) <;> cases commentOpen S fl <;> simp

/-! ## The text at a position -/

/-- `hasAt` compares the text as step 1 of Match does (sec-match). -/
theorem hasAt_eq (i : Nat) (s : String) :
    hasAt S i s = litAt S false (s.toList.map Char.toNat) i := by
  have hc : ∀ c ∈ s.toList.map Char.toNat, c < 0x110000 := by
    intro c hc
    obtain ⟨d, -, rfl⟩ := List.mem_map.mp hc
    have := d.valid
    simp only [UInt32.isValidChar, Nat.isValidChar] at this
    show d.val.toNat < _
    omega
  unfold hasAt
  generalize s.toList.map Char.toNat = l at hc
  suffices ∀ n, (l.zipIdx n).all (fun (c, k) => cpAt S (i + k) == c) = litAt S false l (i + n) by
    simpa using this 0
  induction l with
  | nil => intro n; rfl
  | cons c cs ih =>
    intro n
    have h := ih (fun d hd => hc d (List.mem_cons_of_mem _ hd)) (n + 1)
    simp only [List.zipIdx_cons, List.all_cons, litAt, Bool.false_eq_true, ite_false]
    rw [h]
    have hlt := hc c (List.mem_cons_self ..)
    unfold cpAt
    cases S[i + n]? with
    | none =>
      have : (0x110000 == c) = false := by simp only [beq_eq_false_iff_ne]; omega
      simp [this]
    | some d => simp [Nat.add_assoc]

theorem cpAt_some {i c : Nat} (h : S[i]? = some c) : cpAt S i = c := by simp [cpAt, h]

theorem cpAt_eq {i c : Nat} (hc : c < 0x110000) : cpAt S i = c ↔ S[i]? = some c := by
  unfold cpAt
  cases S[i]? with
  | none => simp only [Option.getD_none, reduceCtorEq, iff_false]; omega
  | some d => simp

theorem cpAt_end {i : Nat} (h : S.size ≤ i) : cpAt S i = 0x110000 := by
  simp [cpAt, Array.getElem?_eq_none h]

/-- A literal that matches (sec-match step 1). -/
theorem match_lit {cps : List Nat} {i : Nat} (h : litAt S false cps i = true) (Γ : Env) :
    Match grammar S X (.lit cps false) i Γ (some (i + cps.length, Γ)) := by
  have := @Match.lit grammar S X cps false i Γ
  simpa [litStep, h] using this

/-- A literal that does not match (sec-match step 1). -/
theorem match_lit_none {cps : List Nat} {i : Nat} (h : litAt S false cps i = false) (Γ : Env) :
    Match grammar S X (.lit cps false) i Γ none := by
  have := @Match.lit grammar S X cps false i Γ
  simpa [litStep, h] using this

theorem litAt_one {c i : Nat} : litAt S false [c] i = true ↔ S[i]? = some c := by
  cases h : S[i]? <;> simp [litAt, h]

/-- One code point that matches (sec-match step 1). -/
theorem match_one {c i : Nat} (h : S[i]? = some c) (Γ : Env) :
    Match grammar S X (.lit [c] false) i Γ (some (i + 1, Γ)) := match_lit (litAt_one.mpr h) Γ

theorem match_one_none {c i : Nat} (h : S[i]? ≠ some c) (Γ : Env) :
    Match grammar S X (.lit [c] false) i Γ none :=
  match_lit_none (by cases h' : litAt S false [c] i with | false => rfl | true => exact absurd (litAt_one.mp h') h) Γ

/-- A literal whose first code point differs is recorded where it was tried (`litFailAt`). -/
theorem litK_zero {stk : List (Nat × Nat)} {c : Nat} {cps : List Nat} {i : Nat} (h : S[i]? ≠ some c) :
    litK S stk (c :: cps) false i = 0 := by
  unfold litK
  split
  · rfl
  · have : litAt S false [c] i = false := by
      cases h' : litAt S false [c] i with
      | false => rfl
      | true => exact absurd (litAt_one.mp h') h
    unfold litFailAt
    rw [List.length_cons, List.range_succ_eq_map]
    simp [this]

/-- A literal whose first code point matches and whose second differs is recorded at the second. -/
theorem litK_one {stk : List (Nat × Nat)} (hst : inStyle stk = false) {c d : Nat} {cps : List Nat}
    {i : Nat} (h : S[i]? = some c) (h' : S[i + 1]? ≠ some d) :
    litK S stk (c :: d :: cps) false i = 1 := by
  unfold litK
  rw [hst]
  have h1 : litAt S false [c] i = true := litAt_one.mpr h
  have h2 : litAt S false [c, d] i = false := by
    cases hs : S[i + 1]? with
    | none => simp [litAt, h, hs]
    | some e => rw [hs] at h'; have : e ≠ d := fun he => h' (he ▸ rfl); simp [litAt, h, hs, this]
  unfold litFailAt
  simp only [Bool.false_eq_true, ite_false, List.length_cons]
  rw [List.range_succ_eq_map, List.range_succ_eq_map]
  simp [h1, h2]

/-- A literal whose first code point differs does not match. -/
theorem litStep_none {c : Nat} {cps : List Nat} {i : Nat} (h : S[i]? ≠ some c) :
    litStep S (c :: cps) false i = none := by
  unfold litStep litAt
  cases hs : S[i]? with
  | none => simp
  | some e => rw [hs] at h; have : e ≠ c := fun he => h (he ▸ rfl); simp [this]

/-- The path that fails at the first code point of a literal. -/
theorem Reaches.litFails {s : List (Nat × Nat)} {c : Nat} {cps : List Nat} {q : Nat} {Δ : Env}
    (h : Reaches S X s (.lit (c :: cps) false) q Δ) (hc : S[q]? ≠ some c) :
    FailsIn S X q s (.lit (c :: cps) 0) := by
  have := TermFail.lit (g := grammar) (X := X) (stk := s) (Δ := Δ) (litStep_none (cps := cps) hc)
  rw [litK_zero hc] at this
  exact h.fails this

/-! ## White space -/

theorem isWs_iff (c : Nat) : isWs c = true ↔ WhiteSpace c := by
  rw [← inRanges_iff]
  simp only [isWs, inRanges, wsRanges, rule0, List.any_cons, List.any_nil, Bool.or_false,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  omega

theorem wsAt_iff {i : Nat} : WsAt S i ↔ isWs (cpAt S i) = true := by
  rw [isWs_iff]
  unfold WsAt cpAt
  cases h : S[i]? with
  | none =>
    simp only [reduceCtorEq, false_and, exists_false, Option.getD_none, false_iff]
    intro h; cases h; omega
  | some c => simp

/-- `afterWs` is the end of the run of white space (sec-white-space). -/
theorem afterWs_eq {i j : Nat} (h : WsRun S i j) : afterWs S i = j := by
  unfold afterWs
  suffices ∀ n i, WsRun S i j → j - i ≤ n → skipWsFrom S n i = j by
    refine this S.size i h ?_
    rcases Nat.lt_or_ge i j with hlt | hge
    · obtain ⟨c, hc, -⟩ := h.2.1 (j - 1) (by omega) (by omega)
      have := (Array.getElem?_eq_some_iff.mp hc).1
      omega
    · omega
  intro n
  induction n with
  | zero => intro i h hn; have := h.1; simp only [skipWsFrom]; omega
  | succ n ih =>
    intro i h hn
    simp only [skipWsFrom]
    by_cases hw : WsAt S i
    · rw [ite_eq_left (wsAt_iff.mp hw)]
      have hlt := h.lt_iff.mpr hw
      exact ih (i + 1) ⟨hlt, fun k h1 h2 => h.2.1 k (by omega) h2, h.2.2⟩ (by omega)
    · rw [ite_eq_right (fun hh => hw (wsAt_iff.mpr hh))]
      have := h.lt_iff
      have := h.1
      have : ¬ i < j := fun hh => hw (h.lt_iff.mp hh)
      omega

/-- Match of `_` is the run of white space (`Pkg00Front01.optional_iff`). -/
theorem match_ws {i j : Nat} (h : WsRun S i j) (Γ : Env) :
    Match grammar S X (.ref 0) i Γ (some (j, Γ)) := (optional_iff i Γ _).mpr ⟨j, rfl, h⟩

/-- `_` stops where the white space ends, so a path fails there (sec-white-space-syntax). -/
theorem Reaches.wsFails {s : List (Nat × Nat)} {i j : Nat} {Δ : Env}
    (h : Reaches S X s (.ref 0) i Δ) (hw : WsRun S i j) : FailsIn S X j ((0, i) :: s) .cls := by
  have h1 := (h.call optional_rule)
  have hm : Match grammar S X rule0 i Δ (some (j, Δ)) := by
    have := match_ws (X := X) hw Δ
    generalize hr : some (j, Δ) = r at this
    cases this with
    | @ref _ b _ _ r0 hk hm =>
      rw [optional_rule] at hk; cases hk
      cases r0 with
      | none => cases hr
      | some p =>
        obtain ⟨p1, p2⟩ := p
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, -⟩ := hr
        obtain ⟨k, hk, hm'⟩ := star_run (S := S) (X := X) i Δ
        have := hm.det hm'
        cases this
        exact hm'
  have h2 := h1.starEnd hm
  refine h2.fails (.cls ?_)
  have := hw.2.2
  cases hc : clsStep S false wsRanges j with
  | none => exact hc
  | some k =>
    exfalso
    have hm := cls_not (X := X) Δ this
    have hm' := @Match.cls grammar S X false wsRanges j Δ
    rw [hc] at hm'
    have := hm.det hm'
    cases this

/-- A code point that is not white space begins and ends an empty run. -/
theorem wsRun_empty {i c : Nat} (h : S[i]? = some c) (hc : isWs c = false) : WsRun S i i := by
  refine ⟨Nat.le_refl _, fun k h1 h2 => absurd h2 (Nat.not_lt.mpr h1), ?_⟩
  rw [wsAt_iff, cpAt_some h, hc]
  simp

/-- `tagAt` at the marker of a tag (sec-blocks-syntax-errors): the text is `{`, white space, and one
    of `#`, `:`, `/` and `@`, where a `/` does not begin a JavaScript comment. -/
theorem tagAt_eq {t u c : Nat} (ht : S[t]? = some 123) (hw : WsRun S (t + 1) u) (hu : S[u]? = some c)
    (hc : c ∈ [35, 58, 64] ∨ (c = 47 ∧ S[u + 1]? ≠ some 47 ∧ S[u + 1]? ≠ some 42)) :
    tagAt S u = some (t, u) := by
  have hm : (c == 35 || c == 58 || c == 47 || c == 64) = true := by
    rcases hc with hc | hc
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;> rfl
    · simp [hc.1]
  have hcm : (cpAt S u == 47 && (cpAt S (u + 1) == 47 || cpAt S (u + 1) == 42)) = false := by
    rw [cpAt_some hu]
    rcases hc with hc | ⟨rfl, h1, h2⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;> rfl
    · have h1 : cpAt S (u + 1) ≠ 47 := fun h => h1 ((cpAt_eq (by omega)).mp h)
      have h2 : cpAt S (u + 1) ≠ 42 := fun h => h2 ((cpAt_eq (by omega)).mp h)
      simp [h1, h2]
  have hb : ∀ n i, t + 1 ≤ i → i ≤ u → i - (t + 1) ≤ n → backWhile S isWs n i = t + 1 := by
    intro n
    induction n with
    | zero => intro i h1 h2 h3; simp only [backWhile]; omega
    | succ n ih =>
      intro i h1 h2 h3
      simp only [backWhile]
      by_cases he : i = t + 1
      · subst he
        have : isWs (cpAt S t) = false := by rw [cpAt_some ht]; decide
        simp [this]
      · have hw' := wsAt_iff.mp (hw.2.1 (i - 1) (by omega) (by omega))
        rw [ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨by omega, hw'⟩)]
        exact ih _ (by omega) (by omega) (by omega)
  have hsz := (Array.getElem?_eq_some_iff.mp hu).1
  have hle := hw.1
  have := hb S.size u hle (Nat.le_refl _) (by omega)
  unfold tagAt
  simp only [cpAt_some hu, hm, this, Nat.add_sub_cancel, cpAt_some ht, Bool.true_and,
    show (decide (t + 1 ≥ 1) && (123 : Nat) == 123) = true by simp, ite_true, Option.bind_some]
  rw [← cpAt_some hu, hcm]
  simp

/-! ## Environments and the shape of what is reached -/

/-- An expression whose captures are all inside nonterminals (sec-grammar-notation-semantics). -/
def noCap : Expr → Bool
  | .capture _ _ => false
  | .opt e | .star e | .plus e | .and e | .not e => noCap e
  | .seq a b | .choice a b => noCap a && noCap b
  | _ => true

/-- Such an expression leaves the environment unchanged (sec-match step 3: the bindings of a
    nonterminal are dropped). -/
theorem noCap_env {e : Expr} {i : Nat} {Γ : Env} {r : Option (Nat × Env)}
    (h : Match grammar S X e i Γ r) : noCap e = true → ∀ j Δ, r = some (j, Δ) → Δ = Γ := by
  have hmap : ∀ {o : Option Nat} {Γ : Env} {j Δ}, o.map (·, Γ) = some (j, Δ) → Δ = Γ := by
    intro o Γ j Δ h
    cases o with
    | none => cases h
    | some k => cases h; rfl
  induction h with
  | lit | cls | any | ext | backref => intro _ j Δ hr; exact hmap hr
  | @ref _ _ _ _ r _ _ _ =>
    intro _ j Δ hr
    cases r with
    | none => cases hr
    | some r => cases hr; rfl
  | capture _ _ => intro h; cases h
  | seqFail _ _ => intro _ j Δ hr; cases hr
  | seqOk _ _ ih1 ih2 =>
    intro h j Δ hr
    have h := Bool.and_eq_true_iff.mp h
    rw [ih2 h.2 _ _ hr, ih1 h.1 _ _ rfl]
  | starStep _ _ ih1 ih2 => intro h j Δ hr; rw [ih2 h _ _ hr, ih1 h _ _ rfl]
  | choiceOk _ ih => intro h j Δ hr; exact ih (Bool.and_eq_true_iff.mp h).1 _ _ hr
  | choiceNext _ _ _ ih => intro h j Δ hr; exact ih (Bool.and_eq_true_iff.mp h).2 _ _ hr
  | optOk _ ih => intro h j Δ hr; exact ih h _ _ hr
  | optNone _ _ | starDone _ _ => intro _ j Δ hr; cases hr; rfl
  | plus _ ih =>
    intro h j Δ hr
    exact ih (Bool.and_eq_true_iff.mpr ⟨h, h⟩) _ _ hr
  | @and _ _ _ r _ _ =>
    intro _ j Δ hr
    cases r with
    | none => cases hr
    | some r => cases hr; rfl
  | @not _ _ _ r _ _ =>
    intro _ j Δ hr
    cases r with
    | none => cases hr; rfl
    | some r => cases hr

/-- The expressions that a path of Match can reach inside the definition `e` without entering a
    nonterminal or a lookahead (sec-match). -/
def subs : Expr → List Expr
  | .capture x e => .capture x e :: subs e
  | .opt e => .opt e :: subs e
  | .star e => .star e :: subs e
  | .plus e => .plus e :: .seq e (.star e) :: .star e :: subs e
  | .seq a b => .seq a b :: (subs a ++ subs b)
  | .choice a b => .choice a b :: (subs a ++ subs b)
  | e => [e]

theorem subs_self (e : Expr) : e ∈ subs e := by cases e <;> simp [subs]

theorem Path.shape {stk e i Γ es s t q Δ} (h : Path grammar S X stk e i Γ es s t q Δ) :
    (s = stk ∧ t ∈ subs e) ∨
      ∃ k i r b, s = (k, i) :: r ∧ grammar.rules[k]? = some b ∧ t ∈ subs b := by
  induction h with
  | here => exact .inl ⟨rfl, subs_self _⟩
  | capture _ ih | opt _ ih | starIn _ ih | seqL _ ih | choiceL _ ih | seqR _ _ ih | choiceR _ _ ih =>
    rcases ih with ⟨h1, h2⟩ | h
    · exact .inl ⟨h1, by simp [subs, h2]⟩
    · exact .inr h
  | starNext _ _ ih => exact ih
  | plus _ ih =>
    rcases ih with ⟨h1, h2⟩ | h
    · refine .inl ⟨h1, ?_⟩
      simp only [subs, List.mem_cons, List.mem_append] at h2 ⊢
      rcases h2 with h2 | h2 | h2 | h2 <;> simp [h2]
    · exact .inr h
  | call hk _ ih =>
    rcases ih with ⟨h1, h2⟩ | h
    · exact .inr ⟨_, _, _, _, h1, hk, h2⟩
    · exact .inr h

/-- Everything that Match reaches inside an invocation is part of the definition of its
    nonterminal (sec-match step 3). -/
theorem Reaches.shape {k i s t q Δ} (h : Reaches S X ((k, i) :: s) t q Δ) :
    ∃ b, grammar.rules[k]? = some b ∧ t ∈ subs b := by
  obtain ⟨es, h⟩ := h
  rcases h.shape with ⟨h, -⟩ | ⟨k', i', r, b, h, h1, h2⟩
  · cases h
  · cases h; exact ⟨b, h1, h2⟩

end SvelteSyntax.Pkg02Markup01
