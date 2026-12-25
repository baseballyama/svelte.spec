/-
  Annex D.4 (SvelteSyntax), work package 00-front-05: "parsing an Expression at i"
  (sec-external-nonterminals-parse-expression) as an algorithm on code points.

  The other models take the answer of `@Expression` as given. Here it is computed: white space and comments
  (`Trivia`), the scan of the tokens with one token of lookahead (`run`), and the comma expression
  (`operands`). What is left to ECMA-262 is `Automaton`: which text is a token after the tokens read so
  far, whether that token can continue an *AssignmentExpression*, and the tree (or the early error) of a
  sequence of tokens that is left. It is a parameter, never an axiom.

  `Run` and `Operands` are the relational form of the algorithm, and `parse_iff` says that the two agree.
-/
import SvelteSyntax.Pkg00Front04Command

namespace SvelteSyntax.Pkg00Front05

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.Pkg00Front01 SvelteSyntax.Pkg09ControlFlow01

variable {S T : Array Nat} {i j k q e f r n : Nat} {c : Option Nat}

/-! ## White space and comments -/

/-- An ECMAScript *LineTerminator* (ECMA-262 12.3). -/
def isLineEnd (c : Nat) : Bool := c == 10 || c == 13 || c == 8232 || c == 8233

/-- **An ECMAScript *Comment*** from `a` to `e` (ECMA-262 12.4): `//` up to a line terminator or the end of the
    text, or `/*` up to the first `*/`. There is no other condition on the code points in it, so `}`,
    `]` and quotes can occur (notation.external.expression.comments, notation.external.pattern.comments). -/
inductive Comment (S : Array Nat) (a : Nat) : Nat → Prop
  | line {e : Nat} : S[a]? = some 47 → S[a + 1]? = some 47 → a + 2 ≤ e →
      (∀ k, a + 2 ≤ k → k < e → ∃ c, S[k]? = some c ∧ isLineEnd c = false) →
      (∀ c, S[e]? = some c → isLineEnd c = true) → Comment S a e
  | block {e : Nat} : S[a]? = some 47 → S[a + 1]? = some 42 → a + 2 ≤ e → S[e]? = some 42 → S[e + 1]? = some 47 →
      (∀ k, a + 2 ≤ k → k < e → ¬ (S[k]? = some 42 ∧ S[k + 1]? = some 47)) → Comment S a (e + 2)

/-- The text at `a` begins a comment that is not closed (ECMA-262 12.4). -/
def OpenComment (S : Array Nat) (a : Nat) : Prop :=
  S[a]? = some 47 ∧ S[a + 1]? = some 42 ∧ ∀ k, a + 2 ≤ k → ¬ (S[k]? = some 42 ∧ S[k + 1]? = some 47)

/-- The end of a line comment from the position `k` in it. -/
def lineEnd (S : Array Nat) : Nat → Nat → Nat
  | 0, k => k
  | n + 1, k => match S[k]? with
    | some c => if isLineEnd c then k else lineEnd S n (k + 1)
    | none => k

/-- The end of a block comment from the position `k` in it, if it is closed. -/
def blockEnd (S : Array Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | n + 1, k => if S[k]? = some 42 ∧ S[k + 1]? = some 47 then some (k + 2)
    else if k < S.size then blockEnd S n (k + 1) else none

/-- The comment at `k`: `none` if there is none, `some none` if it is not closed, or its end. -/
def commentAt (S : Array Nat) (k : Nat) : Option (Option Nat) :=
  if S[k]? = some 47 then
    if S[k + 1]? = some 47 then some (some (lineEnd S S.size (k + 2)))
    else if S[k + 1]? = some 42 then some (blockEnd S (S.size + 1) (k + 2))
    else none
  else none

theorem lt_of_get {c : Nat} (h : S[i]? = some c) : i < S.size := (Array.getElem?_eq_some_iff.mp h).1

theorem lineEnd_spec : ∀ (n k : Nat), S.size - k ≤ n → k ≤ lineEnd S n k ∧
    (∀ m, k ≤ m → m < lineEnd S n k → ∃ c, S[m]? = some c ∧ isLineEnd c = false) ∧
    (∀ c, S[lineEnd S n k]? = some c → isLineEnd c = true) := by
  intro n
  induction n with
  | zero =>
    intro k h
    refine ⟨Nat.le_refl _, fun m h1 h2 => ?_, fun c hc => ?_⟩
    · unfold lineEnd at h2; omega
    · unfold lineEnd at hc; have := lt_of_get hc; omega
  | succ n ih =>
    intro k h
    unfold lineEnd
    cases hk : S[k]? with
    | none => exact ⟨Nat.le_refl _, fun m h1 h2 => (by simp only at h2; omega), fun c hc => by simp only [hk] at hc; cases hc⟩
    | some d =>
      simp only
      split
      · rename_i hd
        exact ⟨Nat.le_refl _, fun m h1 h2 => by omega, fun c hc => by rw [hk] at hc; cases hc; exact hd⟩
      · rename_i hd
        obtain ⟨h1, h2, h3⟩ := ih (k + 1) (by omega)
        refine ⟨by omega, fun m h4 h5 => ?_, h3⟩
        rcases Nat.lt_or_eq_of_le h4 with h6 | rfl
        · exact h2 m h6 h5
        · exact ⟨d, hk, by simpa using hd⟩

theorem blockEnd_spec : ∀ (n k : Nat), S.size - k < n →
    (∀ e, blockEnd S n k = some e → ∃ m, e = m + 2 ∧ k ≤ m ∧ S[m]? = some 42 ∧ S[m + 1]? = some 47 ∧
      ∀ l, k ≤ l → l < m → ¬ (S[l]? = some 42 ∧ S[l + 1]? = some 47)) ∧
    (blockEnd S n k = none → ∀ l, k ≤ l → ¬ (S[l]? = some 42 ∧ S[l + 1]? = some 47)) := by
  intro n
  induction n with
  | zero => intro k h; omega
  | succ n ih =>
    intro k h
    unfold blockEnd
    split
    · rename_i hk
      exact ⟨fun e he => by cases he; exact ⟨k, rfl, Nat.le_refl _, hk.1, hk.2, fun l h1 h2 => by omega⟩, fun h => by cases h⟩
    · rename_i hk
      split
      · obtain ⟨h1, h2⟩ := ih (k + 1) (by omega)
        constructor
        · intro e he
          obtain ⟨m, h3, h4, h5, h6, h7⟩ := h1 e he
          refine ⟨m, h3, by omega, h5, h6, fun l h8 h9 => ?_⟩
          rcases Nat.lt_or_eq_of_le h8 with h | rfl
          · exact h7 l h h9
          · exact hk
        · intro hn l h8
          rcases Nat.lt_or_eq_of_le h8 with h | rfl
          · exact h2 hn l h
          · exact hk
      · rename_i hs
        exact ⟨fun e he => (nomatch he), fun _ l h1 h2 => (by have := lt_of_get h2.1; omega)⟩

theorem Comment.unique {a e e' : Nat} (h : Comment S a e) (h' : Comment S a e') : e = e' := by
  cases h with
  | line h1 h2 h3 h4 h5 =>
    cases h' with
    | line g1 g2 g3 g4 g5 =>
      rcases Nat.lt_trichotomy e e' with h | h | h
      · obtain ⟨c, hc, hl⟩ := g4 e h3 h; rw [h5 c hc] at hl; cases hl
      · exact h
      · obtain ⟨c, hc, hl⟩ := h4 e' g3 h; rw [g5 c hc] at hl; cases hl
    | block g1 g2 => rw [h2] at g2; cases g2
  | @block e h1 h2 h3 h4 h5 h6 =>
    cases h' with
    | line g1 g2 => rw [h2] at g2; cases g2
    | @block e' g1 g2 g3 g4 g5 g6 =>
      rcases Nat.lt_trichotomy e e' with h | h | h
      · exact absurd ⟨h4, h5⟩ (g6 e h3 h)
      · rw [h]
      · exact absurd ⟨g4, g5⟩ (h6 e' g3 h)

/-- `commentAt` finds the comments of ECMA-262. -/
theorem commentAt_iff : commentAt S k = some (some e) ↔ Comment S k e := by
  have hl := lineEnd_spec (S := S) S.size (k + 2) (by omega)
  have hb := blockEnd_spec (S := S) (S.size + 1) (k + 2) (by omega)
  constructor
  · intro h
    unfold commentAt at h
    split at h
    · rename_i h1
      split at h
      · rename_i h2; cases h; exact .line h1 h2 hl.1 hl.2.1 hl.2.2
      · split at h
        · rename_i h2
          obtain ⟨m, rfl, g1, g2, g3, g4⟩ := hb.1 e (by simpa using h)
          exact .block h1 h2 g1 g2 g3 g4
        · cases h
    · cases h
  · intro h
    have h' := h
    unfold commentAt
    cases h with
    | line h1 h2 _ _ _ =>
      rw [ite_eq_left h1, ite_eq_left h2, h'.unique (.line h1 h2 hl.1 hl.2.1 hl.2.2)]
    | @block m h1 h2 g1 g2 g3 g4 =>
      rw [ite_eq_left h1, ite_eq_right (by rw [h2]; simp), ite_eq_left h2]
      cases he : blockEnd S (S.size + 1) (k + 2) with
      | none => exact absurd ⟨g2, g3⟩ (hb.2 he m g1)
      | some e' =>
        obtain ⟨m', rfl, a1, a2, a3, a4⟩ := hb.1 e' he
        rw [h'.unique (.block h1 h2 a1 a2 a3 a4)]

theorem commentAt_open : commentAt S k = some none ↔ OpenComment S k := by
  have hb := blockEnd_spec (S := S) (S.size + 1) (k + 2) (by omega)
  unfold commentAt OpenComment
  constructor
  · intro h
    split at h
    · rename_i h1
      split at h
      · cases h
      · split at h
        · rename_i h2; exact ⟨h1, h2, hb.2 (by simpa using h)⟩
        · cases h
    · cases h
  · rintro ⟨h1, h2, h3⟩
    rw [ite_eq_left h1, ite_eq_right (by rw [h2]; simp), ite_eq_left h2]
    cases he : blockEnd S (S.size + 1) (k + 2) with
    | none => rfl
    | some e' =>
      obtain ⟨m', rfl, a1, a2, a3, a4⟩ := hb.1 e' he
      exact absurd ⟨a2, a3⟩ (h3 m' a1)

theorem Comment.lt (h : Comment S i e) : i + 2 ≤ e := by cases h <;> omega

theorem Comment.not_ws (h : Comment S i e) : ¬ WsAt S i := by
  have h47 : S[i]? = some 47 := by cases h <;> assumption
  rintro ⟨c, hc, hw⟩
  rw [h47] at hc; cases hc
  exact absurd (isWs_iff.mpr hw) (by decide)

/-- **White space and comments** (sec-external-nonterminals-parse-expression step 1): `Trivia S i j c` when
    the longest sequence of white space, line terminators and comments from `i` ends at `j`; `c` is the
    end of the last comment in it, if there is one. -/
inductive Trivia (S : Array Nat) : Nat → Nat → Option Nat → Prop
  | done {i : Nat} : ¬ WsAt S i → commentAt S i = none → Trivia S i i none
  | space {i j : Nat} {c : Option Nat} : WsAt S i → Trivia S (i + 1) j c → Trivia S i j c
  | comment {i e j : Nat} {c : Option Nat} : Comment S i e → Trivia S e j c → Trivia S i j (some (c.getD e))

/-- The result of skipping white space and comments. -/
inductive Skipped where
  | next (q : Nat) (comment : Option Nat)
  | unclosed (start : Nat)
deriving Repr, DecidableEq

/-- Skip white space and comments from `k`; `c` is the end of the last comment so far. -/
def skipTrivia (S : Array Nat) : Nat → Nat → Option Nat → Skipped
  | 0, k, c => .next k c
  | n + 1, k, c =>
    if isWs (cpAt S k) then skipTrivia S n (k + 1) c
    else match commentAt S k with
      | none => .next k c
      | some none => .unclosed k
      | some (some e) => skipTrivia S n e (some e)

theorem skipTrivia_iff : ∀ (n k : Nat) (c₀ : Option Nat), S.size - k < n →
    ∀ j c, skipTrivia S n k c₀ = .next j c ↔ ∃ c', Trivia S k j c' ∧ c = c'.or c₀ := by
  intro n
  induction n with
  | zero => intro k c₀ h; omega
  | succ n ih =>
    intro k c₀ h j c
    unfold skipTrivia
    split
    · rename_i hw
      have hw' := isWs_cpAt.mp hw
      have hlt : k < S.size := by obtain ⟨_, h, _⟩ := hw'; exact lt_of_get h
      rw [ih (k + 1) c₀ (by omega)]
      constructor
      · rintro ⟨c', h1, h2⟩; exact ⟨c', .space hw' h1, h2⟩
      · rintro ⟨c', h1, h2⟩
        cases h1 with
        | done h3 => exact absurd hw' h3
        | space _ h3 => exact ⟨c', h3, h2⟩
        | comment h3 => exact absurd hw' h3.not_ws
    · rename_i hw
      have hw' : ¬ WsAt S k := fun h => hw (isWs_cpAt.mpr h)
      cases hc : commentAt S k with
      | none =>
        simp only [Skipped.next.injEq]
        constructor
        · rintro ⟨rfl, rfl⟩; exact ⟨none, .done hw' hc, rfl⟩
        · rintro ⟨c', h1, h2⟩
          cases h1 with
          | done => exact ⟨rfl, by simpa using h2.symm⟩
          | space h3 => exact absurd h3 hw'
          | comment h3 => rw [commentAt_iff.mpr h3] at hc; cases hc
      | some o =>
        cases o with
        | none =>
          simp only [reduceCtorEq, false_iff]
          rintro ⟨c', h1, h2⟩
          cases h1 with
          | done _ h3 => rw [hc] at h3; cases h3
          | space h3 => exact hw' h3
          | comment h3 => rw [commentAt_iff.mpr h3] at hc; cases hc
        | some e =>
          have he := commentAt_iff.mp hc
          have h2 := he.lt
          have hlt : k < S.size := by cases he <;> exact lt_of_get ‹_›
          simp only
          rw [ih e (some e) (by omega)]
          constructor
          · rintro ⟨c', h3, h4⟩
            refine ⟨_, .comment he h3, ?_⟩
            rw [h4]; cases c' <;> rfl
          · rintro ⟨c', h1, h4⟩
            cases h1 with
            | done _ h3 => rw [hc] at h3; cases h3
            | space h3 => exact absurd h3 hw'
            | @comment _ e' _ c'' h3 h5 =>
              cases h3.unique he
              refine ⟨c'', h5, ?_⟩
              rw [h4]; cases c'' <;> rfl

/-- The function that the parser runs is `Trivia`. -/
theorem trivia_iff : skipTrivia S (S.size + 1) k none = .next j c ↔ Trivia S k j c := by
  rw [skipTrivia_iff _ _ _ (by omega)]
  constructor
  · rintro ⟨c', h, rfl⟩; simpa using h
  · intro h; exact ⟨c, h, by simp⟩

theorem Trivia.unique {j' : Nat} {c' : Option Nat} (h : Trivia S k j c) (h' : Trivia S k j' c') : j = j' ∧ c = c' := by
  have h1 := trivia_iff.mpr h
  rw [trivia_iff.mpr h'] at h1
  cases h1; exact ⟨rfl, rfl⟩

/-- What follows white space and comments: no white space, and no comment. -/
theorem Trivia.end (h : Trivia S k j c) : ¬ WsAt S j ∧ commentAt S j = none := by
  induction h with
  | done h1 h2 => exact ⟨h1, h2⟩
  | space _ _ ih => exact ih
  | comment _ _ ih => exact ih

/-- Where white space and comments end, there are none (`Trivia` is the longest sequence). -/
theorem Trivia.refl (h : Trivia S k j c) : Trivia S j j none := .done h.end.1 h.end.2

theorem Trivia.le (h : Trivia S k j c) : k ≤ j ∧ (∀ e, c = some e → k + 2 ≤ e ∧ e ≤ j) := by
  induction h with
  | done => exact ⟨Nat.le_refl _, by simp⟩
  | space _ _ ih => exact ⟨by omega, fun e he => by have := ih.2 e he; omega⟩
  | @comment i e j c h _ ih =>
    have := h.lt
    refine ⟨by omega, ?_⟩
    rintro _ ⟨⟩
    cases c with
    | none => simp; omega
    | some e' => have := ih.2 e' rfl; simp; omega

/-- After the last comment there is only white space (sec-external-nonterminals-parse-expression: "the end of
    the last comment that occurs between the expression and the following token"). -/
theorem Trivia.run (h : Trivia S k j c) : WsRun S (c.getD k) j := by
  induction h with
  | done h1 h2 => exact ⟨Nat.le_refl _, fun m a b => by simp at a; omega, h1⟩
  | @space i j c hw h ih =>
    cases c with
    | some e => exact ih
    | none =>
      simp only [Option.getD_none] at ih ⊢
      refine ⟨by have := ih.1; omega, fun m a b => ?_, ih.2.2⟩
      rcases Nat.lt_or_eq_of_le a with h | rfl
      · exact ih.2.1 m h b
      · exact hw
  | @comment i e j c h _ ih => cases c <;> exact ih

theorem Trivia.size (h : Trivia S k j c) (hk : k ≤ S.size) : j ≤ S.size := by
  induction h with
  | done => exact hk
  | space h _ ih => obtain ⟨_, h, _⟩ := h; have := lt_of_get h; exact ih (by omega)
  | @comment i e j c h _ ih =>
    apply ih
    cases h with
    | line h1 h2 h3 h4 h5 =>
      rcases Nat.lt_or_eq_of_le h3 with h | rfl
      · obtain ⟨c, hc, _⟩ := h4 (e - 1) (by omega) (by omega); have := lt_of_get hc; omega
      · have := lt_of_get h2; omega
    | block h1 h2 h3 h4 h5 => have := lt_of_get h5; omega

/-- White space alone is trivia. -/
theorem Trivia.of_run (h : WsRun S i j) (hc : commentAt S j = none) : Trivia S i j none := by
  obtain ⟨h1, h2, h3⟩ := h
  generalize hd : j - i = d
  induction d generalizing i with
  | zero => obtain rfl : i = j := by omega
            exact .done h3 hc
  | succ d ih => exact .space (h2 i (Nat.le_refl _) (by omega)) (ih (by omega) (fun k a b => h2 k (by omega) b) (by omega))

/-- White space before white space and comments. -/
theorem Trivia.before (h : WsRun S i k) (h' : Trivia S k j c) : Trivia S i j c := by
  obtain ⟨h1, h2, h3⟩ := h
  generalize hd : k - i = d
  induction d generalizing i with
  | zero => obtain rfl : i = k := by omega
            exact h'
  | succ d ih => exact .space (h2 i (Nat.le_refl _) (by omega)) (ih (by omega) (fun k a b => h2 k (by omega) b) (by omega))

/-- The position of the next token after `k`: after white space and comments. `none` when a comment is not closed. -/
def tok (S : Array Nat) (k : Nat) : Option Nat :=
  match skipTrivia S (S.size + 1) k none with
  | .next q _ => some q
  | .unclosed _ => none

theorem tok_iff : tok S k = some q ↔ ∃ c, Trivia S k q c := by
  unfold tok
  cases h : skipTrivia S (S.size + 1) k none with
  | next q' c =>
    have := trivia_iff.mp h
    simp only [Option.some.injEq]
    exact ⟨by rintro rfl; exact ⟨c, this⟩, fun ⟨c', h'⟩ => (this.unique h').1⟩
  | unclosed =>
    simp only [reduceCtorEq, false_iff]
    rintro ⟨c, h'⟩
    rw [trivia_iff.mpr h'] at h; cases h

theorem tok_le (h : tok S k = some q) : k ≤ q := by obtain ⟨_, h⟩ := tok_iff.mp h; exact h.le.1

/-- **A comment is recognized wherever a token can begin, whatever it contains**: the next token after the start
    of the comment is the next token after its end (notation.external.expression.comments,
    notation.external.pattern.comments). -/
theorem tok_comment (h : Comment S k e) : tok S k = tok S e := by
  apply Option.ext
  intro q
  rw [tok_iff, tok_iff]
  constructor
  · rintro ⟨c, h1⟩
    cases h1 with
    | done _ h2 => rw [commentAt_iff.mpr h] at h2; cases h2
    | space h2 => exact absurd h2 h.not_ws
    | comment h2 h3 => cases h.unique h2; exact ⟨_, h3⟩
  · rintro ⟨c, h1⟩; exact ⟨_, .comment h h1⟩

/-- White space is skipped too. -/
theorem tok_space (h : WsAt S k) : tok S k = tok S (k + 1) := by
  apply Option.ext
  intro q
  rw [tok_iff, tok_iff]
  constructor
  · rintro ⟨c, h1⟩
    cases h1 with
    | done h2 => exact absurd h h2
    | space _ h2 => exact ⟨_, h2⟩
    | comment h2 => exact absurd h h2.not_ws
  · rintro ⟨c, h1⟩; exact ⟨_, .space h h1⟩

/-! ## The ECMAScript parser -/

/-- A token, by its range. -/
abbrev Tok := Nat × Nat

/-- What an expression is, as far as the clause looks at it (sec-externaleachblockexpression,
    sec-externalpattern): parenthesized, a comma expression, a TypeScript `as` expression with the start of
    its type, an assignment with the start of its right operand, or something else. -/
inductive Shape where
  | paren
  | sequence
  | asType (typeStart : Nat)
  | assignment (right : Nat)
  | other
deriving Repr, DecidableEq

/-- An expression: its shape, its range and its parts in source order. The part of an `asType` is its operand, before its type;
    that of a `paren` is the expression between the parentheses. -/
inductive Node where
  | mk (shape : Shape) (start stop : Nat) (parts : List Node)
deriving Repr

def Node.shape : Node → Shape | .mk s _ _ _ => s
def Node.start : Node → Nat | .mk _ a _ _ => a
def Node.stop : Node → Nat | .mk _ _ b _ => b
def Node.parts : Node → List Node | .mk _ _ _ l => l

/-- One token of ECMA-262, read at a position, or the position of what cannot be tokenized. -/
inductive Lex where
  | token (stop : Nat)
  | invalid (pos : Nat)
deriving Repr, DecidableEq

/-- **What the parser takes from ECMA-262** for *AssignmentExpression*, for one goal symbol and one [TS]
    (sec-external-nonterminals-ecmascript-parser), as functions of the text and of the tokens read so far:

    * `lex`: the token at a position (which token it is can depend on what is before it: `/` is a division or
      the start of a regular expression);
    * `continues`: whether some *AssignmentExpression* begins with the tokens read and that token;
    * `finish`: the expression that the tokens are (its shape and its parts; its range is that of the tokens), or
      the position of the error: they are not a complete expression, or an early error of ECMA-262 is
      detected in it. -/
structure Automaton where
  lex : Array Nat → List Tok → Nat → Lex
  continues : Array Nat → List Tok → Tok → Bool
  finish : Array Nat → List Tok → Except Nat Node

/-- The result of parsing: the expression, its end (with the comments after it,
    sec-external-nonterminals-parse-expression) and the start of the following token; or the position of the
    failure. -/
inductive Outcome where
  | parsed (node : Node) (stop next : Nat)
  | failed (pos : Nat)
deriving Repr

/-- The expression that the tokens `toks` are, the last of which ends at `k`: its range is that of the tokens. -/
def spanned (toks : List Tok) (k : Nat) (n : Node) : Node := .mk n.shape ((toks.head?.map (·.1)).getD k) k n.parts

/-- The end of the scan at the token at `q`, which is not part of the expression. -/
def conclude (A : Automaton) (T : Array Nat) (toks : List Tok) (k q : Nat) (c : Option Nat) : Outcome :=
  if toks.isEmpty then .failed q
  else match A.finish T toks with
    | .ok n => .parsed (spanned toks k n) (c.getD k) q
    | .error p => .failed p

/-- **Step 2 of parsing an expression** (sec-external-nonterminals-parse-expression), for an *AssignmentExpression*,
    with the tokens `toks` read so far, the last one up to `k`: skip white space and comments, read the next
    token, and stop before the first one that cannot continue the expression. A comment that is not closed and a
    text that is not a token are failures, also after a complete expression. -/
def run (A : Automaton) (T : Array Nat) : Nat → List Tok → Nat → Outcome
  | 0, _, k => .failed k
  | n + 1, toks, k =>
    match skipTrivia T (T.size + 1) k none with
    | .unclosed p => .failed p
    | .next q c =>
      if T.size ≤ q then conclude A T toks k q c
      else match A.lex T toks q with
        | .invalid p => .failed p
        | .token e =>
          if q < e ∧ e ≤ T.size then
            if A.continues T toks (q, e) then run A T n (toks ++ [(q, e)]) e else conclude A T toks k q c
          else .failed q

/-- An *AssignmentExpression* at `i` in the text `T`. -/
def assign (A : Automaton) (T : Array Nat) (i : Nat) : Outcome := run A T (T.size + 1) [] i

/-- What is at `q` is not part of the expression: the end of the text, or a token that cannot continue it. -/
inductive Ends (A : Automaton) (T : Array Nat) (toks : List Tok) (q : Nat) : Prop
  | eof : T.size ≤ q → Ends A T toks q
  | token {e : Nat} : q < e → e ≤ T.size → A.lex T toks q = .token e → A.continues T toks (q, e) = false → Ends A T toks q

/-- `Run A T toks k n f r`: with the tokens `toks` read up to `k`, the parser reads tokens, each of which continues the
    expression, up to the first one that does not, at `r`; the expression is `n`, with the end `f`. -/
inductive Run (A : Automaton) (T : Array Nat) : List Tok → Nat → Node → Nat → Nat → Prop
  | stop {toks : List Tok} {k q : Nat} {c : Option Nat} {n : Node} : toks ≠ [] → Trivia T k q c → Ends A T toks q →
      A.finish T toks = .ok n → Run A T toks k (spanned toks k n) (c.getD k) q
  | step {toks : List Tok} {k q e f r : Nat} {c : Option Nat} {n : Node} : Trivia T k q c → q < e → e ≤ T.size →
      A.lex T toks q = .token e → A.continues T toks (q, e) = true → Run A T (toks ++ [(q, e)]) e n f r →
      Run A T toks k n f r

variable {A : Automaton} {toks : List Tok} {m : Node}

theorem conclude_iff : conclude A T toks k q c = .parsed m f r ↔
    toks ≠ [] ∧ (∃ n, A.finish T toks = .ok n ∧ m = spanned toks k n) ∧ f = c.getD k ∧ r = q := by
  unfold conclude
  cases toks with
  | nil => simp
  | cons t ts =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
    cases A.finish T (t :: ts) with
    | error p => simp
    | ok n =>
      simp only [Outcome.parsed.injEq, Except.ok.injEq, exists_eq_left']
      exact ⟨fun ⟨a, b, c⟩ => ⟨a.symm, b.symm, c.symm⟩, fun ⟨a, b, c⟩ => ⟨a.symm, b.symm, c.symm⟩⟩

/-- **The scan is `Run`**, with a fuel that suffices. -/
theorem run_iff : ∀ (n : Nat) (toks : List Tok) (k : Nat), T.size - k < n →
    (run A T n toks k = .parsed m f r ↔ Run A T toks k m f r) := by
  intro n
  induction n with
  | zero => intro toks k h; omega
  | succ n ih =>
    intro toks k hn
    unfold run
    cases hs : skipTrivia T (T.size + 1) k none with
    | unclosed p =>
      simp only [reduceCtorEq, false_iff]
      intro h
      cases h with
      | stop _ h => rw [trivia_iff.mpr h] at hs; cases hs
      | step h => rw [trivia_iff.mpr h] at hs; cases hs
    | next q c =>
      have ht := trivia_iff.mp hs
      have hle := ht.le.1
      simp only
      split
      · rename_i hq
        rw [conclude_iff]
        constructor
        · rintro ⟨h1, ⟨_, h2, rfl⟩, rfl, rfl⟩; exact .stop h1 ht (.eof hq) h2
        · intro h
          cases h with
          | stop h1 h2 _ h3 => obtain ⟨rfl, rfl⟩ := ht.unique h2; exact ⟨h1, ⟨_, h3, rfl⟩, rfl, rfl⟩
          | step h2 h3 h4 => obtain ⟨rfl, rfl⟩ := ht.unique h2; omega
      · rename_i hq
        cases hl : A.lex T toks q with
        | invalid p =>
          simp only [reduceCtorEq, false_iff]
          intro h
          cases h with
          | stop _ h2 h3 =>
            obtain ⟨rfl, rfl⟩ := ht.unique h2
            cases h3 with
            | eof h => exact hq h
            | token _ _ h => rw [hl] at h; cases h
          | step h2 _ _ h => obtain ⟨rfl, rfl⟩ := ht.unique h2; rw [hl] at h; cases h
        | token e =>
          simp only
          split
          · rename_i he
            split
            · rename_i hc
              rw [ih _ _ (by omega)]
              constructor
              · intro h; exact .step ht he.1 he.2 hl hc h
              · intro h
                cases h with
                | stop _ h2 h3 =>
                  obtain ⟨rfl, rfl⟩ := ht.unique h2
                  cases h3 with
                  | eof h => exact absurd h hq
                  | token _ _ h h' => rw [hl] at h; cases h; rw [hc] at h'; cases h'
                | step h2 _ _ h _ h' => obtain ⟨rfl, rfl⟩ := ht.unique h2; rw [hl] at h; cases h; exact h'
            · rename_i hc
              rw [conclude_iff]
              constructor
              · rintro ⟨h1, ⟨_, h2, rfl⟩, rfl, rfl⟩; exact .stop h1 ht (.token he.1 he.2 hl (by simpa using hc)) h2
              · intro h
                cases h with
                | stop h1 h2 _ h3 => obtain ⟨rfl, rfl⟩ := ht.unique h2; exact ⟨h1, ⟨_, h3, rfl⟩, rfl, rfl⟩
                | step h2 _ _ h h' => obtain ⟨rfl, rfl⟩ := ht.unique h2; rw [hl] at h; cases h; exact absurd h' hc
          · rename_i he
            simp only [reduceCtorEq, false_iff]
            intro h
            cases h with
            | stop _ h2 h3 =>
              obtain ⟨rfl, rfl⟩ := ht.unique h2
              cases h3 with
              | eof h => exact hq h
              | token h1 h3 h => rw [hl] at h; cases h; exact he ⟨h1, h3⟩
            | step h2 h1 h3 h => obtain ⟨rfl, rfl⟩ := ht.unique h2; rw [hl] at h; cases h; exact he ⟨h1, h3⟩

theorem assign_iff : assign A T i = .parsed m f r ↔ Run A T [] i m f r := run_iff _ _ _ (by omega)

/-- The bounds of a parse: it does not go back, and an expression is not empty. -/
theorem Run.bounds (h : Run A T toks k m f r) (hk : k ≤ T.size) :
    k ≤ f ∧ f ≤ r ∧ r ≤ T.size ∧ (toks = [] → k < f) ∧ WsRun T f r := by
  induction h with
  | @stop toks k q c n h1 h2 =>
    refine ⟨?_, h2.run.1, h2.size hk, fun h => absurd h h1, h2.run⟩
    cases c with
    | none => exact Nat.le_refl _
    | some e => have := h2.le.2 e rfl; simp; omega
  | step h1 h2 h3 _ _ _ ih =>
    have := h1.le.1
    obtain ⟨a, b, c, d, e⟩ := ih h3
    exact ⟨by omega, b, c, fun _ => by omega, e⟩

/-- **The range of the expression, and its end** (sec-external-nonterminals-parse-expression): the expression begins
    after white space and comments and ends with its last token; the end of the parse is the larger of
    that end and the end `c` of the last comment before the following token. -/
theorem Run.range (h : Run A T toks k m f r) : k ≤ m.stop ∧ (∃ c, Trivia T m.stop r c ∧ f = c.getD m.stop) ∧
    (toks = [] → m.start < m.stop ∧ ∃ c, Trivia T k m.start c) ∧ ∀ t ts, toks = t :: ts → m.start = t.1 := by
  induction h with
  | stop h1 h2 => exact ⟨Nat.le_refl _, ⟨_, h2, rfl⟩, fun h => absurd h h1, by rintro t ts rfl; rfl⟩
  | @step toks k q e f r c n h1 h2 h3 h4 h5 h6 ih =>
    have := h1.le.1
    obtain ⟨a, b, -, d⟩ := ih
    refine ⟨by omega, b, ?_, ?_⟩
    · rintro rfl
      have := d _ _ (List.nil_append _)
      rw [this]; exact ⟨by simp only; omega, _, h1⟩
    · rintro t ts rfl; exact d t _ rfl

/-- White space and comments before the expression make no difference
    (sec-external-nonterminals-parse-expression step 1). -/
theorem Run.before (h : Trivia T i j c) : Run A T [] i m f r ↔ Run A T [] j m f r := by
  constructor
  · intro h'
    cases h' with
    | stop h1 => exact absurd rfl h1
    | step h1 h2 h3 h4 h5 h6 => obtain ⟨rfl, -⟩ := h.unique h1; exact .step h.refl h2 h3 h4 h5 h6
  · intro h'
    cases h' with
    | stop h1 => exact absurd rfl h1
    | step h1 h2 h3 h4 h5 h6 => obtain ⟨rfl, -⟩ := h.refl.unique h1; exact .step h h2 h3 h4 h5 h6

/-! ## Expression -/

/-- *Expression* (ECMA-262 13.16): *AssignmentExpression*s with `,` between them. The results are the operands, the
    end of the last one and the start of the token after it. -/
def operands (A : Automaton) (T : Array Nat) : Nat → Nat → Except Nat (List Node × Nat × Nat)
  | 0, i => .error i
  | n + 1, i =>
    match assign A T i with
    | .failed p => .error p
    | .parsed m f r =>
      if T[r]? = some 44 then
        match operands A T n (r + 1) with
        | .ok (ms, f', r') => .ok (m :: ms, f', r')
        | .error p => .error p
      else .ok ([m], f, r)

/-- The operands of an *Expression* at `i`, its end and the following token. -/
inductive Operands (A : Automaton) (T : Array Nat) : Nat → List Node → Nat → Nat → Prop
  | last {i f r : Nat} {m : Node} : Run A T [] i m f r → T[r]? ≠ some 44 → Operands A T i [m] f r
  | cons {i f r f' r' : Nat} {m : Node} {ms : List Node} : Run A T [] i m f r → T[r]? = some 44 → Operands A T (r + 1) ms f' r' →
      Operands A T i (m :: ms) f' r'

/-- The expression that operands are: one operand itself, or a comma expression
    (notation.external.expression.sequence). -/
def sequenceOf : List Node → Node
  | [m] => m
  | ms => .mk .sequence ((ms.head?.map (·.start)).getD 0) ((ms.getLast?.map (·.stop)).getD 0) ms

/-- **Parsing an Expression at `i` in `T`** (sec-external-nonterminals-parse-expression). -/
def parse (A : Automaton) (T : Array Nat) (i : Nat) : Outcome :=
  match operands A T (T.size + 1) i with
  | .ok (ms, f, r) => .parsed (sequenceOf ms) f r
  | .error p => .failed p

/-- An expression is read at `i` in `T`: its operands are read, and `m` is what they are. -/
structure Parsed (A : Automaton) (T : Array Nat) (i : Nat) (m : Node) (f r : Nat) : Prop where
  read : ∃ ms, Operands A T i ms f r ∧ m = sequenceOf ms

variable {ms : List Node}

theorem operands_iff : ∀ (n i : Nat), i ≤ T.size → T.size - i < n →
    (operands A T n i = .ok (ms, f, r) ↔ Operands A T i ms f r) := by
  intro n
  induction n generalizing ms f r with
  | zero => intro i _ h; omega
  | succ n ih =>
    intro i hi hn
    unfold operands
    cases ha : assign A T i with
    | failed p =>
      simp only [reduceCtorEq, false_iff]
      intro h
      cases h with
      | last h => rw [assign_iff.mpr h] at ha; cases ha
      | cons h => rw [assign_iff.mpr h] at ha; cases ha
    | parsed m f₁ r₁ =>
      have hr := assign_iff.mp ha
      have hb := hr.bounds hi
      simp only
      split
      · rename_i h44
        have hlt := lt_of_get h44
        have key := fun ms f r => ih (ms := ms) (f := f) (r := r) (r₁ + 1) (by omega) (by omega)
        cases ho : operands A T n (r₁ + 1) with
        | error p =>
          simp only [reduceCtorEq, false_iff]
          intro h
          cases h with
          | last h h' => rw [assign_iff.mpr h] at ha; cases ha; exact h' h44
          | cons h _ h' => rw [assign_iff.mpr h] at ha; cases ha; rw [(key _ _ _).mpr h'] at ho; cases ho
        | ok p =>
          obtain ⟨ms', f', r'⟩ := p
          simp only [Except.ok.injEq, Prod.mk.injEq]
          constructor
          · rintro ⟨rfl, rfl, rfl⟩; exact .cons hr h44 ((key _ _ _).mp ho)
          · intro h
            cases h with
            | last h h' => rw [assign_iff.mpr h] at ha; cases ha; exact absurd h44 h'
            | cons h _ h' =>
              rw [assign_iff.mpr h] at ha; cases ha
              rw [(key _ _ _).mpr h'] at ho; cases ho; exact ⟨rfl, rfl, rfl⟩
      · rename_i h44
        simp only [Except.ok.injEq, Prod.mk.injEq]
        constructor
        · rintro ⟨rfl, rfl, rfl⟩; exact .last hr h44
        · intro h
          cases h with
          | last h h' => rw [assign_iff.mpr h] at ha; cases ha; exact ⟨rfl, rfl, rfl⟩
          | cons h h' => rw [assign_iff.mpr h] at ha; cases ha; exact absurd h' h44

/-- **The function that the model runs is `Parsed`.** -/
theorem parse_iff (hi : i ≤ T.size) : parse A T i = .parsed m f r ↔ Parsed A T i m f r := by
  unfold parse
  cases h : operands A T (T.size + 1) i with
  | error p =>
    simp only [reduceCtorEq, false_iff]
    rintro ⟨ms, h', -⟩
    rw [(operands_iff _ _ hi (by omega)).mpr h'] at h; cases h
  | ok p =>
    obtain ⟨ms, f', r'⟩ := p
    have h' := (operands_iff _ _ hi (by omega)).mp h
    simp only [Outcome.parsed.injEq]
    constructor
    · rintro ⟨rfl, rfl, rfl⟩; exact ⟨ms, h', rfl⟩
    · rintro ⟨ms', h2, rfl⟩
      rw [(operands_iff _ _ hi (by omega)).mpr h2] at h; cases h; exact ⟨rfl, rfl, rfl⟩

theorem Operands.bounds (h : Operands A T i ms f r) (hi : i ≤ T.size) :
    i < f ∧ f ≤ r ∧ r ≤ T.size ∧ WsRun T f r ∧ T[r]? ≠ some 44 := by
  induction h with
  | last h h' => obtain ⟨a, b, c, d, e⟩ := h.bounds hi; exact ⟨d rfl, b, c, e, h'⟩
  | cons h h' _ ih =>
    obtain ⟨a, b, c, d, e⟩ := h.bounds hi
    have := ih (by have := lt_of_get h'; omega)
    exact ⟨by omega, this.2⟩

theorem Parsed.bounds (h : Parsed A T i m f r) (hi : i ≤ T.size) :
    i < f ∧ f ≤ r ∧ r ≤ T.size ∧ WsRun T f r ∧ T[r]? ≠ some 44 := by
  obtain ⟨ms, h, -⟩ := h; exact h.bounds hi

theorem Operands.before (h : Trivia T i j c) : Operands A T i ms f r ↔ Operands A T j ms f r := by
  constructor <;> intro h' <;> cases h' with
  | last h1 h2 => first | exact .last ((Run.before h).mp h1) h2 | exact .last ((Run.before h).mpr h1) h2
  | cons h1 h2 h3 => first | exact .cons ((Run.before h).mp h1) h2 h3 | exact .cons ((Run.before h).mpr h1) h2 h3

/-- **Comments before the expression** (notation.external.expression.comments): the parse at `i` is the parse
    after the white space and comments. -/
theorem Parsed.before (h : Trivia T i j c) : Parsed A T i m f r ↔ Parsed A T j m f r := by
  constructor <;> rintro ⟨ms, h1, h2⟩
  · exact ⟨ms, (Operands.before h).mp h1, h2⟩
  · exact ⟨ms, (Operands.before h).mpr h1, h2⟩

theorem Parsed.unique {m' : Node} {f' r' : Nat} (hi : i ≤ T.size) (h : Parsed A T i m f r) (h' : Parsed A T i m' f' r') :
    m = m' ∧ f = f' ∧ r = r' := by
  have h1 := (parse_iff hi).mpr h
  rw [(parse_iff hi).mpr h'] at h1; cases h1; exact ⟨rfl, rfl, rfl⟩

/-! ## The token after the expression -/

/-- The tokens `toks'` are read after `toks`, each after white space and comments and each a continuation
    (sec-external-nonterminals-parse-expression step 2). -/
inductive Tokens (A : Automaton) (T : Array Nat) : List Tok → Nat → List Tok → Nat → Prop
  | refl {toks : List Tok} {k : Nat} : Tokens A T toks k toks k
  | step {toks toks' : List Tok} {k q e k' : Nat} {c : Option Nat} : Trivia T k q c → q < e → e ≤ T.size →
      A.lex T toks q = .token e → A.continues T toks (q, e) = true → Tokens A T (toks ++ [(q, e)]) e toks' k' →
      Tokens A T toks k toks' k'

/-- A parse goes through the tokens that are read. -/
theorem Tokens.run {toks' : List Tok} {k' : Nat} (h : Tokens A T toks k toks' k') :
    Run A T toks k m f r ↔ Run A T toks' k' m f r := by
  induction h with
  | refl => exact Iff.rfl
  | step h1 h2 h3 h4 h5 _ ih =>
    rw [← ih]
    constructor
    · intro h
      cases h with
      | stop _ g1 g2 =>
        obtain ⟨rfl, rfl⟩ := h1.unique g1
        cases g2 with
        | eof h => omega
        | token _ _ h h' => rw [h4] at h; cases h; rw [h5] at h'; cases h'
      | step g1 _ _ h _ h' => obtain ⟨rfl, rfl⟩ := h1.unique g1; rw [h4] at h; cases h; exact h'
    · exact .step h1 h2 h3 h4 h5

/-- What makes the token after the tokens read invalid (sec-external-nonterminals-parse-expression: "the token
    immediately following the expression cannot be tokenized"): a comment that is not closed, or a text that is
    no token. -/
inductive BadNext (A : Automaton) (T : Array Nat) (toks : List Tok) (k : Nat) : Prop
  | comment : tok T k = none → BadNext A T toks k
  | token {q p : Nat} {c : Option Nat} : Trivia T k q c → q < T.size → A.lex T toks q = .invalid p → BadNext A T toks k

theorem BadNext.no_run (h : BadNext A T toks k) : ¬ Run A T toks k m f r := by
  intro h'
  cases h with
  | comment h =>
    cases h' with
    | stop _ g => rw [tok_iff.mpr ⟨_, g⟩] at h; cases h
    | step g => rw [tok_iff.mpr ⟨_, g⟩] at h; cases h
  | token h1 h2 h3 =>
    cases h' with
    | stop _ g1 g2 =>
      obtain ⟨rfl, rfl⟩ := h1.unique g1
      cases g2 with
      | eof h => omega
      | token _ _ h => rw [h3] at h; cases h
    | step g1 _ _ h => obtain ⟨rfl, rfl⟩ := h1.unique g1; rw [h3] at h; cases h

/-- **notation.external.expression.next-token**, for the parser: when the tokens after `i` are read up to `k` (also when
    they are a complete expression, whatever `finish` says), and what follows is no token, there is no
    expression at `i`. It can also be in a later operand of a comma expression. -/
theorem bad_next : ∀ {i : Nat}, (∃ toks k, Tokens A T [] i toks k ∧ BadNext A T toks k) → ¬ Parsed A T i m f r := by
  rintro i ⟨toks, k, h1, h2⟩ ⟨ms, h3, -⟩
  cases h3 with
  | last h => exact h2.no_run (h1.run.mp h)
  | cons h => exact h2.no_run (h1.run.mp h)

theorem bad_next_operand (h : Run A T [] i m f r) (h44 : T[r]? = some 44) (hn : ∀ m f' r', ¬ Parsed A T (r + 1) m f' r') :
    ∀ m f' r', ¬ Parsed A T i m f' r' := by
  rintro m' f' r' ⟨ms, h3, -⟩
  cases h3 with
  | last h' h'' =>
    have h1 := assign_iff.mpr h
    rw [assign_iff.mpr h'] at h1; cases h1; exact h'' h44
  | cons h' _ h'' =>
    have h1 := assign_iff.mpr h
    rw [assign_iff.mpr h'] at h1; cases h1; exact hn _ _ _ ⟨_, h'', rfl⟩

end SvelteSyntax.Pkg00Front05
