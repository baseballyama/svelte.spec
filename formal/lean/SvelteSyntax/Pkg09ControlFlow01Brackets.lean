/-
  Annex D.4 (SvelteSyntax), work package 09-control-flow-01: how bracket matching ends
  (sec-bracket-matching), as a relation on the text that does not mention error codes
  (`Brackets`), and its agreement with the function `bracketScan` that gives the codes of
  `@Pattern` and `@SnippetParameters`. It says what "a bracket that is not closed before the end of
  the source text" and "brackets that do not match" are in block.eof-in-tag, each.pattern and
  await.pattern.
-/
import SvelteSyntax.Pkg09ControlFlow01Pattern

namespace SvelteSyntax.Pkg09ControlFlow01

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full

/-- How bracket matching ends (sec-bracket-matching): at the bracket at `k` that closes the first
    one; at a closing bracket that is not the partner of the open one; at the end of the text with
    a bracket open; or at the end of the text inside a string or template literal. -/
inductive BracketEnd where
  | closed (k : Nat) | mismatch | unclosed | inLiteral
deriving DecidableEq, Repr

/-- The result of bracket matching for each end (sec-bracket-matching steps 1, 3 and 4). -/
def BracketEnd.result : BracketEnd → BracketResult
  | .closed k => .close k
  | .mismatch => .fail "expected_token"
  | .unclosed => .fail "unexpected_eof"
  | .inLiteral => .fail "unterminated_string_constant"

/-- A frame that is a bracket, not a literal. -/
def isBracket : BracketFrame → Bool
  | .bracket _ | .angle => true
  | .quote _ | .template => false

/-- `Brackets S k stk o`: from the position `k`, with the open brackets and literals `stk` (innermost
    first), bracket matching ends with `o` (sec-bracket-matching). -/
inductive Brackets (S : Array Nat) : Nat → List BracketFrame → BracketEnd → Prop
  | unclosed {k f rest} : S[k]? = none → isBracket f = true → Brackets S k (f :: rest) .unclosed
  | inLiteral {k f rest} : S[k]? = none → isBracket f = false → Brackets S k (f :: rest) .inLiteral
  /-- `\` in a literal escapes the next code point -/
  | escape {k f rest o} : isBracket f = false → S[k]? = some 92 → Brackets S (k + 2) (f :: rest) o →
      Brackets S k (f :: rest) o
  | endQuote {k q rest o} : S[k]? = some q → q ≠ 92 → Brackets S (k + 1) rest o →
      Brackets S k (.quote q :: rest) o
  | inQuote {k q c rest o} : S[k]? = some c → c ≠ 92 → c ≠ q → Brackets S (k + 1) (.quote q :: rest) o →
      Brackets S k (.quote q :: rest) o
  | endTemplate {k rest o} : S[k]? = some 96 → Brackets S (k + 1) rest o → Brackets S k (.template :: rest) o
  /-- `${` in a template literal -/
  | hole {k rest o} : S[k]? = some 36 → S[k + 1]? = some 123 →
      Brackets S (k + 2) (.bracket 123 :: .template :: rest) o → Brackets S k (.template :: rest) o
  | inTemplate {k c rest o} : S[k]? = some c → c ≠ 92 → c ≠ 96 → ¬ (c = 36 ∧ S[k + 1]? = some 123) →
      Brackets S (k + 1) (.template :: rest) o → Brackets S k (.template :: rest) o
  | quote {k q f rest o} : isBracket f = true → S[k]? = some q → q = 34 ∨ q = 39 →
      Brackets S (k + 1) (.quote q :: f :: rest) o → Brackets S k (f :: rest) o
  | template {k f rest o} : isBracket f = true → S[k]? = some 96 →
      Brackets S (k + 1) (.template :: f :: rest) o → Brackets S k (f :: rest) o
  | opening {k b c rest o} : S[k]? = some c → c = 123 ∨ c = 40 ∨ c = 91 →
      Brackets S (k + 1) (.bracket c :: .bracket b :: rest) o → Brackets S k (.bracket b :: rest) o
  | mismatch {k b c rest} : S[k]? = some c → c = 125 ∨ c = 41 ∨ c = 93 → c ≠ closingOf b →
      Brackets S k (.bracket b :: rest) .mismatch
  /-- the partner of the first bracket -/
  | last {k b c} : S[k]? = some c → c = 125 ∨ c = 41 ∨ c = 93 → c = closingOf b →
      Brackets S k [.bracket b] (.closed k)
  | closing {k b c f rest o} : S[k]? = some c → c = 125 ∨ c = 41 ∨ c = 93 → c = closingOf b →
      Brackets S (k + 1) (f :: rest) o → Brackets S k (.bracket b :: f :: rest) o
  | other {k b c rest o} : S[k]? = some c → (∀ d ∈ [34, 39, 96, 123, 40, 91, 125, 41, 93], c ≠ d) →
      Brackets S (k + 1) (.bracket b :: rest) o → Brackets S k (.bracket b :: rest) o
  /-- the single pair `<>` of type parameters, where a `>` immediately preceded by `=` is not a bracket -/
  | openAngle {k rest o} : S[k]? = some 60 → Brackets S (k + 1) (.angle :: .angle :: rest) o →
      Brackets S k (.angle :: rest) o
  | lastAngle {k} : S[k]? = some 62 → ¬ (0 < k ∧ S[k - 1]? = some 61) → Brackets S k [.angle] (.closed k)
  | closeAngle {k f rest o} : S[k]? = some 62 → ¬ (0 < k ∧ S[k - 1]? = some 61) →
      Brackets S (k + 1) (f :: rest) o → Brackets S k (.angle :: f :: rest) o
  | otherAngle {k c rest o} : S[k]? = some c → (∀ d ∈ [34, 39, 96, 60], c ≠ d) →
      (c = 62 → 0 < k ∧ S[k - 1]? = some 61) → Brackets S (k + 1) (.angle :: rest) o →
      Brackets S k (.angle :: rest) o

/-- **`bracketScan` finds the end that the text determines** (sec-bracket-matching). -/
theorem Brackets.scan {S : Array Nat} {k : Nat} {stk : List BracketFrame} {o : BracketEnd}
    (x : Brackets S k stk o) : ∀ fuel, S.size - k < fuel → bracketScan S fuel k stk = o.result := by
  have lt : ∀ {k c}, S[k]? = some c → k < S.size := fun h => (Array.getElem?_eq_some_iff.mp h).1
  induction x with
  | unclosed h hf =>
    intro fuel hn
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
    rename_i f _
    cases f <;> first | (cases hf; done) | simp [bracketScan, h, BracketEnd.result]
  | inLiteral h hf =>
    intro fuel hn
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
    rename_i f _
    cases f <;> first | (cases hf; done) | simp [bracketScan, h, BracketEnd.result]
  | @escape k f rest o hf h _ ih =>
    intro fuel hn
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
    have := lt h
    rw [← ih n (by omega)]
    cases f <;> first | (cases hf; done) | simp [bracketScan, h]
  | endQuote h hq _ ih =>
    intro fuel hn
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
    have := lt h
    rw [← ih n (by omega)]
    simp [bracketScan, h, hq]
  | inQuote h h1 h2 _ ih =>
    intro fuel hn
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
    have := lt h
    rw [← ih n (by omega)]
    simp [bracketScan, h, h1, h2]
  | endTemplate h _ ih =>
    intro fuel hn
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
    have := lt h
    rw [← ih n (by omega)]
    simp [bracketScan, h]
  | hole h h' _ ih =>
    intro fuel hn
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
    have := lt h
    rw [← ih n (by omega)]
    simp [bracketScan, h, h']
  | inTemplate h h1 h2 h3 _ ih =>
    intro fuel hn
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
    have := lt h
    rw [← ih n (by omega)]
    simp only [not_and] at h3
    simp [bracketScan, h, h1, h2]
    intro h4 h5; exact absurd h5 (h3 h4)
  | @quote k q f rest o hf h hq _ ih =>
    intro fuel hn
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
    have := lt h
    rw [← ih n (by omega)]
    cases f <;> first | (cases hf; done) | (rcases hq with rfl | rfl <;> simp [bracketScan, h])
  | @template k f rest o hf h _ ih =>
    intro fuel hn
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
    have := lt h
    rw [← ih n (by omega)]
    cases f <;> first | (cases hf; done) | simp [bracketScan, h]
  | opening h hc _ ih =>
    intro fuel hn
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
    have := lt h
    rw [← ih n (by omega)]
    rcases hc with rfl | rfl | rfl <;> simp [bracketScan, h]
  | mismatch h hc hne =>
    intro fuel hn
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
    exact bracketScan_mismatch S n _ _ _ _ h hc hne
  | last h hc heq =>
    intro fuel hn
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
    rcases hc with rfl | rfl | rfl <;> simp [bracketScan, h, ← heq, BracketEnd.result]
  | closing h hc heq _ ih =>
    intro fuel hn
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
    have := lt h
    rw [← ih n (by omega)]
    rcases hc with rfl | rfl | rfl <;> simp [bracketScan, h, ← heq]
  | other h hc _ ih =>
    intro fuel hn
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
    have := lt h
    rw [← ih n (by omega)]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc
    simp [bracketScan, h, hc]
  | openAngle h _ ih =>
    intro fuel hn
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
    have := lt h
    rw [← ih n (by omega)]
    simp [bracketScan, h]
  | lastAngle h h1 =>
    intro fuel hn
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
    simp only [not_and] at h1
    simp [bracketScan, h, BracketEnd.result]
    intro h2 h3; exact absurd h3 (h1 (by omega))
  | closeAngle h h1 _ ih =>
    intro fuel hn
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
    have := lt h
    rw [← ih n (by omega)]
    simp only [not_and] at h1
    simp [bracketScan, h]
    intro h2 h3; exact absurd h3 (h1 (by omega))
  | @otherAngle k c rest o h hc h1 _ ih =>
    intro fuel hn
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
    have := lt h
    rw [← ih n (by omega)]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc
    simp [bracketScan, h, hc]
    intro h2 h3
    obtain ⟨h4, h5⟩ := h1 h2
    rcases h3 with h3 | h3
    · omega
    · exact absurd h5 h3

/-- **Bracket matching ends in one of the four ways** (sec-bracket-matching): the cases of
    `Brackets` are all the cases. -/
theorem Brackets.total (S : Array Nat) : ∀ (n k : Nat) (stk : List BracketFrame), S.size - k ≤ n → stk ≠ [] →
    (∀ f ∈ stk.getLast?, isBracket f = true) → ∃ o, Brackets S k stk o := by
  intro n
  induction n with
  | zero =>
    intro k stk hn hs _
    have hk : S[k]? = none := by simp; omega
    cases stk with
    | nil => exact absurd rfl hs
    | cons f rest => cases hf : isBracket f with
      | true => exact ⟨_, .unclosed hk hf⟩
      | false => exact ⟨_, .inLiteral hk hf⟩
  | succ n ih =>
    intro k stk hn hs hl
    cases stk with
    | nil => exact absurd rfl hs
    | cons f rest =>
    cases hk : S[k]? with
    | none => cases hf : isBracket f with
      | true => exact ⟨_, .unclosed hk hf⟩
      | false => exact ⟨_, .inLiteral hk hf⟩
    | some c =>
      have hlt : k < S.size := (Array.getElem?_eq_some_iff.mp hk).1
      have push : ∀ g, ∀ f' ∈ (g :: f :: rest).getLast?, isBracket f' = true := by
        intro g; rw [List.getLast?_cons_cons]; exact hl
      have go : ∀ (j : Nat) (s : List BracketFrame), k < j → s ≠ [] → (∀ f ∈ s.getLast?, isBracket f = true) →
          ∃ o, Brackets S j s o := fun j s h1 h2 h3 => ih j s (by omega) h2 h3
      -- the frames below a literal or a bracket that is closed
      have pop : ∀ g r, rest = g :: r → ∃ o, Brackets S (k + 1) (g :: r) o := by
        intro g r hr; subst hr
        refine go _ _ (by omega) (by simp) ?_
        rw [List.getLast?_cons_cons] at hl; exact hl
      have low : isBracket f = false → ∃ g r, rest = g :: r := by
        intro hf
        cases rest with
        | nil => have := hl f (by simp); rw [hf] at this; cases this
        | cons g r => exact ⟨g, r, rfl⟩
      cases hf : isBracket f with
      | false =>
        obtain ⟨g, r, hr⟩ := low hf
        by_cases h92 : c = 92
        · subst h92; obtain ⟨o, h⟩ := go (k + 2) _ (by omega) hs hl; exact ⟨o, .escape hf hk h⟩
        cases f with
        | bracket _ => cases hf
        | angle => cases hf
        | quote q =>
          by_cases hq : c = q
          · subst hq; obtain ⟨o, h⟩ := pop g r hr; subst hr; exact ⟨o, .endQuote hk h92 h⟩
          · obtain ⟨o, h⟩ := go (k + 1) _ (by omega) hs hl; exact ⟨o, .inQuote hk h92 hq h⟩
        | template =>
          by_cases h96 : c = 96
          · subst h96; obtain ⟨o, h⟩ := pop g r hr; subst hr; exact ⟨o, .endTemplate hk h⟩
          by_cases hh : c = 36 ∧ S[k + 1]? = some 123
          · obtain ⟨o, h⟩ := go (k + 2) _ (by omega) (by simp) (push (.bracket 123))
            exact ⟨o, .hole (hh.1 ▸ hk) hh.2 h⟩
          · obtain ⟨o, h⟩ := go (k + 1) _ (by omega) hs hl; exact ⟨o, .inTemplate hk h92 h96 hh h⟩
      | true =>
        by_cases hq : c = 34 ∨ c = 39
        · obtain ⟨o, h⟩ := go (k + 1) _ (by omega) (by simp) (push (.quote c)); exact ⟨o, .quote hf hk hq h⟩
        by_cases h96 : c = 96
        · subst h96; obtain ⟨o, h⟩ := go (k + 1) _ (by omega) (by simp) (push .template); exact ⟨o, .template hf hk h⟩
        cases f with
        | quote _ => cases hf
        | template => cases hf
        | bracket b =>
          by_cases ho : c = 123 ∨ c = 40 ∨ c = 91
          · obtain ⟨o, h⟩ := go (k + 1) _ (by omega) (by simp) (push (.bracket c)); exact ⟨o, .opening hk ho h⟩
          by_cases hc : c = 125 ∨ c = 41 ∨ c = 93
          · by_cases he : c = closingOf b
            · cases rest with
              | nil => exact ⟨_, .last hk hc he⟩
              | cons g r => obtain ⟨o, h⟩ := pop g r rfl; exact ⟨o, .closing hk hc he h⟩
            · exact ⟨_, .mismatch hk hc he⟩
          · obtain ⟨o, h⟩ := go (k + 1) _ (by omega) hs hl
            refine ⟨o, .other hk ?_ h⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
            omega
        | angle =>
          by_cases ho : c = 60
          · subst ho; obtain ⟨o, h⟩ := go (k + 1) _ (by omega) (by simp) (push .angle); exact ⟨o, .openAngle hk h⟩
          by_cases hc : c = 62 ∧ ¬ (0 < k ∧ S[k - 1]? = some 61)
          · obtain ⟨rfl, hc⟩ := hc
            cases rest with
            | nil => exact ⟨_, .lastAngle hk hc⟩
            | cons g r => obtain ⟨o, h⟩ := pop g r rfl; exact ⟨o, .closeAngle hk hc h⟩
          · obtain ⟨o, h⟩ := go (k + 1) _ (by omega) hs hl
            refine ⟨o, .otherAngle hk ?_ (fun h1 => ?_) h⟩
            · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega
            · exact Decidable.byContradiction fun h2 => hc ⟨h1, h2⟩

/-- The end of bracket matching from the bracket at `i` (sec-bracket-matching): the bracket is `{` or
    `[`, and matching goes on behind it. -/
structure BracketAt (S : Array Nat) (i : Nat) (o : BracketEnd) : Prop where
  read : ∃ d, S[i]? = some d ∧ (d = 123 ∨ d = 91) ∧ Brackets S (i + 1) [.bracket d] o

/-- A text that begins with `{` or `[` has an end of bracket matching (sec-bracket-matching). -/
theorem BracketAt.exists {S : Array Nat} {i d : Nat} (h : S[i]? = some d) (hd : d = 123 ∨ d = 91) :
    ∃ o, BracketAt S i o := by
  obtain ⟨o, ho⟩ := Brackets.total S _ (i + 1) [.bracket d] (Nat.le_refl _) (by simp)
    (by simp [isBracket])
  exact ⟨o, ⟨d, h, hd, ho⟩⟩

/-- The code of a pattern whose brackets do not match, are not closed at the end of the text, or are
    closed (sec-externalpattern step 3, sec-bracket-matching). -/
def BracketEnd.code : BracketEnd → String
  | .closed _ => "js_parse_error"
  | .mismatch => "expected_token"
  | .unclosed => "unexpected_eof"
  | .inLiteral => "unterminated_string_constant"

/-- **The code of a bracketed text that `@Pattern` does not read, from the text**
    (sec-externalpattern, sec-bracket-matching). -/
theorem BracketAt.pattern {S : Array Nat} {X : Ext} {i : Nat} {o : BracketEnd} (x : BracketAt S i o) :
    PatternCode S X i o.code := by
  obtain ⟨d, h, hd, hb⟩ := x.read
  have hs := hb.scan (S.size + 1) (by omega)
  cases o with
  | closed k => exact .invalid h hd hs
  | mismatch => exact .bracket h hd hs
  | unclosed => exact .bracket h hd hs
  | inLiteral => exact .bracket h hd hs

end SvelteSyntax.Pkg09ControlFlow01
