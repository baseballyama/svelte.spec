/-
  Annex D.4 (SvelteSyntax), work package 17-styling-01: css.syntax.strings-and-urls.

  `Inside S q i j` describes, code point by code point, the text of a string or of a URL from a
  position inside it to the position after its end (sec-style-sheet-syntax-values). The theorems
  show that the productions of the generated grammar read exactly that (`inside_iff`), that a value
  does not end before `j` (`string_url_value`), and that the letters of `url(` match in either case
  (`urlOpen_iff`).
-/
import SvelteSyntax.Pkg17Styling01Items

namespace SvelteSyntax.Pkg17Styling01

open SvelteSyntax SvelteCore Generated Pkg00Front01

section
variable {S : Array Nat}

/-- Where a position inside a string or a URL is (sec-style-sheet-syntax-values): in a URL, in a
    string of the given quote inside a URL, or in a string of the given quote. -/
inductive Where where
  | url
  | urlString (quote : Nat)
  | string (quote : Nat)

/-- `Inside S q i j`: from `i`, at `q`, the string or the URL ends before `j`
    (sec-style-sheet-syntax-values). An escape is `\` with any code point. In a URL, `)` ends it,
    also inside a string of the URL (then the text goes on in that string); in a string, the quote
    ends it, and `url(` opens a URL which a `)` closes without closing the string. No other code
    point has a meaning; in particular `;`, `{`, `}` and `/*` have none. -/
inductive Inside (S : Array Nat) : Where → Nat → Nat → Prop
  | urlEnd {i} : S[i]? = some 41 → Inside S .url i (i + 1)
  | urlChar {i j c} : S[i]? = some c → c ∉ [34, 39, 41, 92] → Inside S .url (i + 1) j → Inside S .url i j
  | urlEscape {i j c} : S[i]? = some 92 → S[i + 1]? = some c → Inside S .url (i + 2) j → Inside S .url i j
  | urlQuote {i j q} : q = 39 ∨ q = 34 → S[i]? = some q → Inside S (.urlString q) (i + 1) j → Inside S .url i j
  | stringChar {i j c q} : S[i]? = some c → c ∉ [q, 41, 92] → Inside S (.urlString q) (i + 1) j →
      Inside S (.urlString q) i j
  | stringEscape {i j c q} : S[i]? = some 92 → S[i + 1]? = some c → Inside S (.urlString q) (i + 2) j →
      Inside S (.urlString q) i j
  | stringQuote {i j q} : S[i]? = some q → Inside S .url (i + 1) j → Inside S (.urlString q) i j
  | stringParen {i j q} : S[i]? = some 41 → Inside S (.string q) (i + 1) j → Inside S (.urlString q) i j
  | end_ {i q} : S[i]? = some q → Inside S (.string q) i (i + 1)
  | char {i j c q} : run S (.ref 148) i = none → S[i]? = some c → c ∉ [q, 92] → Inside S (.string q) (i + 1) j →
      Inside S (.string q) i j
  | escape {i j c q} : run S (.ref 148) i = none → S[i]? = some 92 → S[i + 1]? = some c →
      Inside S (.string q) (i + 2) j → Inside S (.string q) i j
  | openUrl {i j k q} : run S (.ref 148) i = some k → Inside S (.urlString q) k j → Inside S (.string q) i j

/-- The nonterminal that reads the rest of the string or URL (sec-style-sheet-syntax-values). -/
def Where.nt : Where → Nat
  | .url => 149
  | .urlString q => if q = 39 then 150 else 151
  | .string q => if q = 39 then 152 else 153

/-- The quotes of CSS strings are `'` and `"` (sec-style-sheet-syntax-values). -/
def Where.ok : Where → Prop
  | .url => True
  | .urlString q => q = 39 ∨ q = 34
  | .string q => q = 39 ∨ q = 34

theorem esc_at {i c : Nat} (h : S[i]? = some 92) (h' : S[i + 1]? = some c) : run S (.ref 144) i = some (i + 2) := by
  rw [r144, ch_eq h]; exact any_eq h'

theorem esc_no {i : Nat} (h : S[i]? ≠ some 92) : run S (.ref 144) i = none := by
  rw [r144, ch_none.mpr h]; rfl

theorem esc_some {i j : Nat} (h : run S (.ref 144) i = some j) : S[i]? = some 92 ∧ ∃ c, S[i + 1]? = some c ∧ j = i + 2 := by
  rw [r144] at h
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨h1, rfl⟩ := ch_some.mp hp
  refine ⟨h1, ?_⟩
  cases hc : S[i + 1]? with
  | none => rw [any_end hc] at h; cases h
  | some c => rw [any_eq hc] at h; cases h; exact ⟨c, rfl, rfl⟩

theorem cls_neg {i c : Nat} {l : List Nat} (h : S[i]? = some c) (hc : c ∉ l) :
    clsStep S true (l.map fun d => (d, d)) i = some (i + 1) := by
  refine cls_some.mpr ⟨c, h, ?_, rfl⟩
  have : inRanges c (l.map fun d => (d, d)) = false := by
    simp only [inRanges, List.any_eq_false, List.mem_map, Bool.and_eq_true, decide_eq_true_eq, not_and]
    rintro _ ⟨d, hd, rfl⟩ h1 h2
    exact hc ((show c = d by simp only at h1 h2; omega) ▸ hd)
  rw [this]; rfl

theorem cls_neg_some {i j : Nat} {l : List Nat} (h : clsStep S true (l.map fun d => (d, d)) i = some j) :
    ∃ c, S[i]? = some c ∧ c ∉ l ∧ j = i + 1 := by
  obtain ⟨c, hc, h1, rfl⟩ := cls_some.mp h
  refine ⟨c, hc, fun hm => ?_, rfl⟩
  have : inRanges c (l.map fun d => (d, d)) = true := by
    simp only [inRanges, List.any_eq_true, List.mem_map, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨(c, c), ⟨c, hm, rfl⟩, Nat.le_refl _, Nat.le_refl _⟩
  rw [this] at h1; cases h1

/-- No `url(` begins at a quote (sec-style-sheet-syntax-values). -/
theorem plain_quote {i c : Nat} (h : S[i]? = some c) (hc : c = 39 ∨ c = 34) : run S (.ref 148) i = none := by
  rw [r148]
  have h1 : litStep S [117] true i = none := by
    cases h1 : litStep S [117] true i with
    | none => rfl
    | some j =>
      obtain ⟨d, hd, hl, _⟩ := litci_some.mp h1
      rw [h] at hd; cases hd
      clear h1
      rcases hc with rfl | rfl <;> exact absurd hl (by decide)
  rw [h1, ch_none.mpr (by rw [h]; rcases hc with rfl | rfl <;> simp)]; rfl

theorem plain_lt {i j : Nat} (h : run S (.ref 148) i = some j) : i < j := by
  rw [r148] at h
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
  have : i < p := by
    rcases Option.or_eq_some_iff.mp hp with hp | ⟨_, hp⟩
    · obtain ⟨_, _, _, rfl⟩ := litci_some.mp hp; omega
    · obtain ⟨q, hq, hp⟩ := Option.bind_eq_some_iff.mp hp
      obtain ⟨_, rfl⟩ := ch_some.mp hq
      obtain ⟨_, _, _, rfl⟩ := litci_some.mp hp; omega
  unfold litStep at h; split at h
  · cases h; omega
  · cases h

/-- **The productions of strings and URLs read exactly `Inside`** (css.syntax.strings-and-urls):
    `CssValueInUrl`, `CssValueInUrlSingle`, `CssValueInUrlDouble`, `CssValueInSingle` and
    `CssValueInDouble`, for every text. -/
theorem inside_iff {q : Where} (hq : q.ok) (i j : Nat) : run S (.ref q.nt) i = some j ↔ Inside S q i j := by
  -- one step of each state, as an equation
  have eUrl : ∀ i, run S (.ref 149) i = match run S op149 i with
      | some k => run S (.ref 149) k
      | none => (ch S 41 i).or (((ch S 39 i).bind fun i => run S (.ref 150) i).or ((ch S 34 i).bind fun i => run S (.ref 151) i)) := by
    intro i
    rw [r149, run_star (by decide +kernel)]
    cases run S op149 i with
    | none => rfl
    | some k => simp only [r149 k]
  have eS : ∀ i, run S (.ref 150) i = match run S op150 i with
      | some k => run S (.ref 150) k
      | none => ((ch S 39 i).bind fun i => run S (.ref 149) i).or ((ch S 41 i).bind fun i => run S (.ref 152) i) := by
    intro i
    rw [r150, run_star (by decide +kernel)]
    cases run S op150 i with
    | none => rfl
    | some k => simp only [r150 k]
  have eD : ∀ i, run S (.ref 151) i = match run S op151 i with
      | some k => run S (.ref 151) k
      | none => ((ch S 34 i).bind fun i => run S (.ref 149) i).or ((ch S 41 i).bind fun i => run S (.ref 153) i) := by
    intro i
    rw [r151, run_star (by decide +kernel)]
    cases run S op151 i with
    | none => rfl
    | some k => simp only [r151 k]
  have fS : ∀ i, run S (.ref 152) i = match run S op152 i with
      | some k => run S (.ref 152) k
      | none => (ch S 39 i).or ((run S (.ref 148) i).bind fun i => run S (.ref 150) i) := by
    intro i
    rw [r152, run_star (by decide +kernel)]
    cases run S op152 i with
    | none => rfl
    | some k => simp only [r152 k]
  have fD : ∀ i, run S (.ref 153) i = match run S op153 i with
      | some k => run S (.ref 153) k
      | none => (ch S 34 i).or ((run S (.ref 148) i).bind fun i => run S (.ref 151) i) := by
    intro i
    rw [r153, run_star (by decide +kernel)]
    cases run S op153 i with
    | none => rfl
    | some k => simp only [r153 k]
  have op_char : ∀ (l : List Nat) i c, S[i]? = some c → c ∉ l → c ≠ 92 →
      (run S (.ref 144) i).or (clsStep S true (l.map fun d => (d, d)) i) = some (i + 1) := by
    intro l i c h h1 h2
    rw [esc_no (by rw [h]; simpa using h2), cls_neg h h1]; rfl
  have op_esc : ∀ (l : List Nat) i c, S[i]? = some 92 → S[i + 1]? = some c →
      (run S (.ref 144) i).or (clsStep S true (l.map fun d => (d, d)) i) = some (i + 2) := by
    intro l i c h h1; rw [esc_at h h1]; rfl
  have op_none : ∀ (l : List Nat) i c, S[i]? = some c → c ∈ l → c ≠ 92 →
      (run S (.ref 144) i).or (clsStep S true (l.map fun d => (d, d)) i) = none := by
    intro l i c h h1 h2
    rw [esc_no (by rw [h]; simpa using h2)]
    cases h3 : clsStep S true (l.map fun d => (d, d)) i with
    | none => rfl
    | some k => obtain ⟨d, hd, h4, _⟩ := cls_neg_some h3; rw [h] at hd; cases hd; exact absurd h1 h4
  have op_some : ∀ (l : List Nat) i k,
      (run S (.ref 144) i).or (clsStep S true (l.map fun d => (d, d)) i) = some k →
      (∃ c, S[i]? = some 92 ∧ S[i + 1]? = some c ∧ k = i + 2) ∨ (∃ c, S[i]? = some c ∧ c ∉ l ∧ k = i + 1) := by
    intro l i k h
    rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩
    · obtain ⟨h1, c, h2, h3⟩ := esc_some h; exact .inl ⟨c, h1, h2, h3⟩
    · obtain ⟨c, h1, h2, h3⟩ := cls_neg_some h; exact .inr ⟨c, h1, h2, h3⟩
  have o1 : ∀ i, run S op149 i = _ := op149_eq
  have o2 : ∀ i, run S op150 i = _ := op150_eq
  have o3 : ∀ i, run S op151 i = _ := op151_eq
  have o4 : ∀ i, run S op152 i = _ := op152_eq
  have o5 : ∀ i, run S op153 i = _ := op153_eq
  constructor
  · intro h
    have key : ∀ n (q : Where) i, q.ok → S.size + 1 - i = n → run S (.ref q.nt) i = some j → Inside S q i j := by
      intro n
      induction n using Nat.strongRecOn with
      | _ n ih =>
      intro q i hq hn h
      have hlt : ∀ {c}, S[i]? = some c → i < S.size := fun h => lt_of_getElem? h
      cases q with
      | url =>
        rw [show Where.url.nt = 149 from rfl, eUrl] at h
        split at h
        · rename_i k hk
          rw [o1] at hk
          rcases op_some [34, 39, 41, 92] i k hk with ⟨c, h1, h2, rfl⟩ | ⟨c, h1, h2, rfl⟩
          · have := hlt h1; exact .urlEscape h1 h2 (ih _ (by omega) .url _ trivial rfl h)
          · have := hlt h1; exact .urlChar h1 h2 (ih _ (by omega) .url _ trivial rfl h)
        · rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩
          · obtain ⟨h1, rfl⟩ := ch_some.mp h; exact .urlEnd h1
          · rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩
            · obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
              obtain ⟨h1, rfl⟩ := ch_some.mp hp
              have := hlt h1; exact .urlQuote (.inl rfl) h1 (ih _ (by omega) (.urlString 39) _ (.inl rfl) rfl h)
            · obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
              obtain ⟨h1, rfl⟩ := ch_some.mp hp
              have := hlt h1; exact .urlQuote (.inr rfl) h1 (ih _ (by omega) (.urlString 34) _ (.inr rfl) rfl h)
      | urlString q =>
        rcases hq with rfl | rfl
        · rw [show (Where.urlString 39).nt = 150 from rfl, eS] at h
          split at h
          · rename_i k hk
            rw [o2] at hk
            rcases op_some [39, 41, 92] i k hk with ⟨c, h1, h2, rfl⟩ | ⟨c, h1, h2, rfl⟩
            · have := hlt h1; exact .stringEscape h1 h2 (ih _ (by omega) (.urlString 39) _ (.inl rfl) rfl h)
            · have := hlt h1; exact .stringChar h1 h2 (ih _ (by omega) (.urlString 39) _ (.inl rfl) rfl h)
          · rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩
            · obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
              obtain ⟨h1, rfl⟩ := ch_some.mp hp
              have := hlt h1; exact .stringQuote h1 (ih _ (by omega) .url _ trivial rfl h)
            · obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
              obtain ⟨h1, rfl⟩ := ch_some.mp hp
              have := hlt h1; exact .stringParen h1 (ih _ (by omega) (.string 39) _ (.inl rfl) rfl h)
        · rw [show (Where.urlString 34).nt = 151 from rfl, eD] at h
          split at h
          · rename_i k hk
            rw [o3] at hk
            rcases op_some [34, 41, 92] i k hk with ⟨c, h1, h2, rfl⟩ | ⟨c, h1, h2, rfl⟩
            · have := hlt h1; exact .stringEscape h1 h2 (ih _ (by omega) (.urlString 34) _ (.inr rfl) rfl h)
            · have := hlt h1; exact .stringChar h1 h2 (ih _ (by omega) (.urlString 34) _ (.inr rfl) rfl h)
          · rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩
            · obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
              obtain ⟨h1, rfl⟩ := ch_some.mp hp
              have := hlt h1; exact .stringQuote h1 (ih _ (by omega) .url _ trivial rfl h)
            · obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
              obtain ⟨h1, rfl⟩ := ch_some.mp hp
              have := hlt h1; exact .stringParen h1 (ih _ (by omega) (.string 34) _ (.inr rfl) rfl h)
      | string q =>
        rcases hq with rfl | rfl
        · rw [show (Where.string 39).nt = 152 from rfl, fS] at h
          split at h
          · rename_i k hk
            rw [o4] at hk
            obtain ⟨p, hp, hk⟩ := Option.bind_eq_some_iff.mp hk
            split at hp
            case isFalse => cases hp
            rename_i hu; cases hp
            rcases op_some [39, 92] i k hk with ⟨c, h1, h2, rfl⟩ | ⟨c, h1, h2, rfl⟩
            · have := hlt h1; exact .escape hu h1 h2 (ih _ (by omega) (.string 39) _ (.inl rfl) rfl h)
            · have := hlt h1; exact .char hu h1 h2 (ih _ (by omega) (.string 39) _ (.inl rfl) rfl h)
          · rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩
            · obtain ⟨h1, rfl⟩ := ch_some.mp h; exact .end_ h1
            · obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
              have h1 := plain_lt hp
              have h2 : i < S.size := by
                rcases Nat.lt_or_ge i S.size with h | h
                · exact h
                · have hn : S[i]? = none := Array.getElem?_eq_none h
                  rw [r148] at hp; simp [litStep, litAt, hn, ch] at hp
              exact .openUrl hp (ih _ (by omega) (.urlString 39) _ (.inl rfl) rfl h)
        · rw [show (Where.string 34).nt = 153 from rfl, fD] at h
          split at h
          · rename_i k hk
            rw [o5] at hk
            obtain ⟨p, hp, hk⟩ := Option.bind_eq_some_iff.mp hk
            split at hp
            case isFalse => cases hp
            rename_i hu; cases hp
            rcases op_some [34, 92] i k hk with ⟨c, h1, h2, rfl⟩ | ⟨c, h1, h2, rfl⟩
            · have := hlt h1; exact .escape hu h1 h2 (ih _ (by omega) (.string 34) _ (.inr rfl) rfl h)
            · have := hlt h1; exact .char hu h1 h2 (ih _ (by omega) (.string 34) _ (.inr rfl) rfl h)
          · rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩
            · obtain ⟨h1, rfl⟩ := ch_some.mp h; exact .end_ h1
            · obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
              have h1 := plain_lt hp
              have h2 : i < S.size := by
                rcases Nat.lt_or_ge i S.size with h | h
                · exact h
                · have hn : S[i]? = none := Array.getElem?_eq_none h
                  rw [r148] at hp; simp [litStep, litAt, hn, ch] at hp
              exact .openUrl hp (ih _ (by omega) (.urlString 34) _ (.inr rfl) rfl h)
    exact key _ q i hq rfl h
  · intro h
    induction h with
    | urlEnd h =>
      rw [show Where.url.nt = 149 from rfl, eUrl, o1, show clsStep S true [(34, 34), (39, 39), (41, 41), (92, 92)] _ = clsStep S true ([34, 39, 41, 92].map fun d => (d, d)) _ from rfl, op_none _ _ _ h (by decide) (by decide)]
      simp [ch_eq h]
    | urlChar h h1 _ ih =>
      rw [show Where.url.nt = 149 from rfl, eUrl, o1, show clsStep S true [(34, 34), (39, 39), (41, 41), (92, 92)] _ = clsStep S true ([34, 39, 41, 92].map fun d => (d, d)) _ from rfl, op_char _ _ _ h h1 (by simp at h1; omega)]
      exact ih trivial
    | urlEscape h h1 _ ih =>
      rw [show Where.url.nt = 149 from rfl, eUrl, o1, show clsStep S true [(34, 34), (39, 39), (41, 41), (92, 92)] _ = clsStep S true ([34, 39, 41, 92].map fun d => (d, d)) _ from rfl, op_esc _ _ _ h h1]
      exact ih trivial
    | urlQuote hq' h _ ih =>
      have ih := ih hq'
      rw [show Where.url.nt = 149 from rfl, eUrl, o1, show clsStep S true [(34, 34), (39, 39), (41, 41), (92, 92)] _ = clsStep S true ([34, 39, 41, 92].map fun d => (d, d)) _ from rfl, op_none _ _ _ h (by rcases hq' with rfl | rfl <;> decide) (by rcases hq' with rfl | rfl <;> decide)]
      rcases hq' with rfl | rfl
      · simp only [Where.nt, ite_true] at ih; simp [ch, h, ih]
      · simp only [Where.nt] at ih; simp [ch, h]; exact ih
    | stringChar h h1 _ ih =>
      have ih := ih hq
      rcases hq with rfl | rfl
      · rw [show (Where.urlString 39).nt = 150 from rfl] at ih ⊢
        rw [eS, o2, show clsStep S true [(39, 39), (41, 41), (92, 92)] _ = clsStep S true ([39, 41, 92].map fun d => (d, d)) _ from rfl, op_char _ _ _ h h1 (by simp at h1; omega)]
        exact ih
      · rw [show (Where.urlString 34).nt = 151 from rfl] at ih ⊢
        rw [eD, o3, show clsStep S true [(34, 34), (41, 41), (92, 92)] _ = clsStep S true ([34, 41, 92].map fun d => (d, d)) _ from rfl, op_char _ _ _ h h1 (by simp at h1; omega)]
        exact ih
    | stringEscape h h1 _ ih =>
      have ih := ih hq
      rcases hq with rfl | rfl
      · rw [show (Where.urlString 39).nt = 150 from rfl] at ih ⊢
        rw [eS, o2, show clsStep S true [(39, 39), (41, 41), (92, 92)] _ = clsStep S true ([39, 41, 92].map fun d => (d, d)) _ from rfl, op_esc _ _ _ h h1]
        exact ih
      · rw [show (Where.urlString 34).nt = 151 from rfl] at ih ⊢
        rw [eD, o3, show clsStep S true [(34, 34), (41, 41), (92, 92)] _ = clsStep S true ([34, 41, 92].map fun d => (d, d)) _ from rfl, op_esc _ _ _ h h1]
        exact ih
    | stringQuote h _ ih =>
      have ih := ih trivial
      rw [show Where.url.nt = 149 from rfl] at ih
      rcases hq with rfl | rfl
      · rw [show (Where.urlString 39).nt = 150 from rfl]
        rw [eS, o2, show clsStep S true [(39, 39), (41, 41), (92, 92)] _ = clsStep S true ([39, 41, 92].map fun d => (d, d)) _ from rfl, op_none _ _ _ h (by decide) (by decide)]
        simp [ch, h, ih]
      · rw [show (Where.urlString 34).nt = 151 from rfl]
        rw [eD, o3, show clsStep S true [(34, 34), (41, 41), (92, 92)] _ = clsStep S true ([34, 41, 92].map fun d => (d, d)) _ from rfl, op_none _ _ _ h (by decide) (by decide)]
        simp [ch, h, ih]
    | stringParen h _ ih =>
      have ih := ih hq
      rcases hq with rfl | rfl
      · rw [show (Where.string 39).nt = 152 from rfl] at ih
        rw [show (Where.urlString 39).nt = 150 from rfl]
        rw [eS, o2, show clsStep S true [(39, 39), (41, 41), (92, 92)] _ = clsStep S true ([39, 41, 92].map fun d => (d, d)) _ from rfl, op_none _ _ _ h (by decide) (by decide)]
        simp [ch, h, ih]
      · rw [show (Where.string 34).nt = 153 from rfl] at ih
        rw [show (Where.urlString 34).nt = 151 from rfl]
        rw [eD, o3, show clsStep S true [(34, 34), (41, 41), (92, 92)] _ = clsStep S true ([34, 41, 92].map fun d => (d, d)) _ from rfl, op_none _ _ _ h (by decide) (by decide)]
        simp [ch, h, ih]
    | end_ h =>
      have hu := plain_quote h hq
      rcases hq with rfl | rfl
      · rw [show (Where.string 39).nt = 152 from rfl]
        rw [fS, o4, hu]; simp only [ite_true, Option.bind_some]
        rw [show clsStep S true [(39, 39), (92, 92)] _ = clsStep S true ([39, 92].map fun d => (d, d)) _ from rfl, op_none _ _ _ h (by decide) (by decide)]
        simp [ch, h]
      · rw [show (Where.string 34).nt = 153 from rfl]
        rw [fD, o5, hu]; simp only [ite_true, Option.bind_some]
        rw [show clsStep S true [(34, 34), (92, 92)] _ = clsStep S true ([34, 92].map fun d => (d, d)) _ from rfl, op_none _ _ _ h (by decide) (by decide)]
        simp [ch, h]
    | char hu h h1 _ ih =>
      have ih := ih hq
      rcases hq with rfl | rfl
      · rw [show (Where.string 39).nt = 152 from rfl] at ih ⊢
        rw [fS, o4, hu]; simp only [ite_true, Option.bind_some]
        rw [show clsStep S true [(39, 39), (92, 92)] _ = clsStep S true ([39, 92].map fun d => (d, d)) _ from rfl, op_char _ _ _ h h1 (by simp at h1; omega)]
        exact ih
      · rw [show (Where.string 34).nt = 153 from rfl] at ih ⊢
        rw [fD, o5, hu]; simp only [ite_true, Option.bind_some]
        rw [show clsStep S true [(34, 34), (92, 92)] _ = clsStep S true ([34, 92].map fun d => (d, d)) _ from rfl, op_char _ _ _ h h1 (by simp at h1; omega)]
        exact ih
    | escape hu h h1 _ ih =>
      have ih := ih hq
      rcases hq with rfl | rfl
      · rw [show (Where.string 39).nt = 152 from rfl] at ih ⊢
        rw [fS, o4, hu]; simp only [ite_true, Option.bind_some]
        rw [show clsStep S true [(39, 39), (92, 92)] _ = clsStep S true ([39, 92].map fun d => (d, d)) _ from rfl, op_esc _ _ _ h h1]
        exact ih
      · rw [show (Where.string 34).nt = 153 from rfl] at ih ⊢
        rw [fD, o5, hu]; simp only [ite_true, Option.bind_some]
        rw [show clsStep S true [(34, 34), (92, 92)] _ = clsStep S true ([34, 92].map fun d => (d, d)) _ from rfl, op_esc _ _ _ h h1]
        exact ih
    | openUrl hu _ ih =>
      have ih := ih hq
      rcases hq with rfl | rfl
      · rw [show (Where.urlString 39).nt = 150 from rfl] at ih
        rw [show (Where.string 39).nt = 152 from rfl]
        have : ch S 39 _ = none := ch_none.mpr fun h => by rw [plain_quote h (.inl rfl)] at hu; cases hu
        rw [fS, o4, hu]; simp [this, ih]
      · rw [show (Where.urlString 34).nt = 151 from rfl] at ih
        rw [show (Where.string 34).nt = 153 from rfl]
        have : ch S 34 _ = none := ch_none.mpr fun h => by rw [plain_quote h (.inr rfl)] at hu; cases hu
        rw [fD, o5, hu]; simp [this, ih]

/-! ## Strings and URLs in values -/

/-- A string or a URL goes from `i` to `j` (sec-style-sheet-syntax-values): a quote and the rest of
    the string, or `url(` (`CssValueUrlOpen`, `urlOpen_iff`) and the rest of the URL. -/
inductive StringOrUrl (S : Array Nat) : Nat → Nat → Prop
  | string {i j q} : q = 39 ∨ q = 34 → S[i]? = some q → Inside S (.string q) (i + 1) j → StringOrUrl S i j
  | url {i k j} : run S (.ref NT.CssValueUrlOpen) i = some k → Inside S .url k j → StringOrUrl S i j

/-- **One item of a value is a whole string or URL** (css.syntax.strings-and-urls), for every text. -/
theorem excursion_iff (i j : Nat) : run S (.ref NT.CssValueExcursion) i = some j ↔ StringOrUrl S i j := by
  rw [show NT.CssValueExcursion = 146 from rfl, r146]
  constructor
  · intro h
    rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩
    · obtain ⟨k, hk, h⟩ := Option.bind_eq_some_iff.mp h
      exact .url hk ((inside_iff (q := .url) trivial _ _).mp h)
    · rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩
      · obtain ⟨k, hk, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨h1, rfl⟩ := ch_some.mp hk
        exact .string (.inl rfl) h1 ((inside_iff (q := .string 39) (.inl rfl) _ _).mp h)
      · obtain ⟨k, hk, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨h1, rfl⟩ := ch_some.mp hk
        exact .string (.inr rfl) h1 ((inside_iff (q := .string 34) (.inr rfl) _ _).mp h)
  · intro h
    cases h with
    | string hq h h' =>
      have h2 := (inside_iff (q := .string _) hq _ _).mpr h'
      have hu : run S (.ref 147) i = none := by
        refine url_none h ?_ ?_ ?_ <;> (rcases hq with rfl | rfl <;> decide)
      rcases hq with rfl | rfl
      · rw [show (Where.string 39).nt = 152 from rfl] at h2; simp [hu, ch, h, h2]
      · rw [show (Where.string 34).nt = 153 from rfl] at h2; simp [hu, ch, h, h2]
    | url h h' =>
      have h2 := (inside_iff (q := .url) trivial _ _).mpr h'
      rw [show Where.url.nt = 149 from rfl] at h2
      rw [show NT.CssValueUrlOpen = 147 from rfl] at h
      simp [h, h2]

/-- A string or a URL is one item of the value (css.syntax.strings-and-urls). -/
theorem stringUrl_item {i j : Nat} (h : StringOrUrl S i j) : run S (.ref 143) i = some j := by
  have := (excursion_iff i j).mpr h
  rw [show NT.CssValueExcursion = 146 from rfl] at this
  rw [r143, this]; rfl

/-- **`;`, `{` and `}` inside a string or inside `url(...)` do not end a value**
    (css.syntax.strings-and-urls), for every text: if the items of the value that begins at `a`
    reach the start `i` of a string or URL that goes to `j`, then the value ends where the value
    read from `j` ends, so never between `i` and `j`, whatever is there. -/
theorem string_url_value {a i j : Nat} (hs : Steps (run S (.ref NT.CssValueItem)) a i) (h : StringOrUrl S i j) :
    run S (.ref NT.CssValue) a = run S (.ref NT.CssValue) j ∧
      ∀ v, run S (.ref NT.CssValue) a = some v → ¬ (i ≤ v ∧ v < j) := by
  have e : run S (.ref NT.CssValue) a = run S (.ref NT.CssValue) j := by
    rw [show NT.CssValue = 142 from rfl, v_steps hs, v_step (stringUrl_item h)]
  refine ⟨e, fun v hv hb => ?_⟩
  rw [e] at hv
  have := run_le (by decide +kernel) hv
  omega

/-- A string without escapes and without `url(` (css.syntax.strings-and-urls): between two equal
    quotes, any code points except that quote and `\`. -/
theorem plain_string {q i j : Nat} (hq : q = 39 ∨ q = 34) (h : S[i]? = some q) (hij : i < j) (h' : S[j]? = some q)
    (hb : ∀ k, i < k → k < j → S[k]? ≠ some q ∧ S[k]? ≠ some 92 ∧ run S (.ref NT.CssValueUrlOpenPlain) k = none) :
    StringOrUrl S i (j + 1) := by
  refine .string hq h ?_
  have key : ∀ n k, j - k = n → i < k → k ≤ j → Inside S (.string q) k (j + 1) := by
    intro n
    induction n with
    | zero => intro k hn h1 h2; obtain rfl : k = j := by omega
              exact .end_ h'
    | succ n ih =>
      intro k hn h1 h2
      obtain ⟨a, b, c⟩ := hb k h1 (by omega)
      have hs := lt_of_getElem? h'
      have hk : S[k]? = some S[k] := Array.getElem?_eq_getElem (by omega)
      refine .char c hk ?_ (ih (k + 1) (by omega) (by omega) (by omega))
      rw [hk] at a b
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun h => a (by rw [h]), fun h => b (by rw [h])⟩
  exact key _ (i + 1) rfl (by omega) (by omega)

/-- **`url(` in every spelling** (css.syntax.strings-and-urls): the letters are matched ASCII
    case-insensitively (`lowerAscii`), the `u` may be written `\u`, and comments may stand between
    the letters and before the `(`. -/
theorem urlOpen_iff (i k : Nat) : run S (.ref NT.CssValueUrlOpen) i = some k ↔
    ∃ u r l p c₁ c₂ c₃, (u = i ∨ (S[i]? = some 92 ∧ u = i + 1)) ∧
      (∃ c, S[u]? = some c ∧ lowerAscii c = 117) ∧ run S (.star (.ref NT.CssComment)) (u + 1) = some r ∧
      (S[r]? = some c₁ ∧ lowerAscii c₁ = 114) ∧ run S (.star (.ref NT.CssComment)) (r + 1) = some l ∧
      (S[l]? = some c₂ ∧ lowerAscii c₂ = 108) ∧ run S (.star (.ref NT.CssComment)) (l + 1) = some p ∧
      (S[p]? = some c₃ ∧ c₃ = 40) ∧ k = p + 1 := by
  rw [show NT.CssValueUrlOpen = 147 from rfl, show NT.CssComment = 134 from rfl, r147]
  have l117 : lowerAscii 117 = 117 := by decide
  have l114 : lowerAscii 114 = 114 := by decide
  have l108 : lowerAscii 108 = 108 := by decide
  constructor
  · intro h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e3, rfl⟩ := ch_some.mp h
    obtain ⟨c1, e1, e1', rfl⟩ := litci_some.mp hb
    obtain ⟨c2, e2, e2', rfl⟩ := litci_some.mp hd
    rcases Option.or_eq_some_iff.mp ha with ha | ⟨_, ha⟩
    · obtain ⟨c, e, e', rfl⟩ := litci_some.mp ha
      exact ⟨i, r, l, p, c1, c2, 40, .inl rfl, ⟨c, e, e'.trans l117⟩, hr, ⟨e1, e1'.trans l114⟩, hl, ⟨e2, e2'.trans l108⟩, hp, ⟨e3, rfl⟩, rfl⟩
    · obtain ⟨u, hu, ha⟩ := Option.bind_eq_some_iff.mp ha
      obtain ⟨hb, rfl⟩ := ch_some.mp hu
      obtain ⟨c, e, e', rfl⟩ := litci_some.mp ha
      exact ⟨i + 1, r, l, p, c1, c2, 40, .inr ⟨hb, rfl⟩, ⟨c, e, e'.trans l117⟩, hr, ⟨e1, e1'.trans l114⟩, hl, ⟨e2, e2'.trans l108⟩, hp, ⟨e3, rfl⟩, rfl⟩
  · rintro ⟨u, r, l, p, c1, c2, c3, hu, ⟨c, e, e'⟩, hr, ⟨e1, e1'⟩, hl, ⟨e2, e2'⟩, hp, ⟨e3, rfl⟩, rfl⟩
    have h0 : (litStep S [117] true i).or ((ch S 92 i).bind fun i => litStep S [117] true i) = some (u + 1) := by
      rcases hu with rfl | ⟨hb, rfl⟩
      · rw [litci_some.mpr ⟨c, e, e'.trans l117.symm, rfl⟩]; rfl
      · have : litStep S [117] true i = none := by
          cases h : litStep S [117] true i with
          | none => rfl
          | some j => obtain ⟨d, hd, hd', _⟩ := litci_some.mp h; rw [hb] at hd; cases hd; exact absurd hd' (by decide)
        rw [this, ch_eq hb]
        exact litci_some.mpr ⟨c, e, e'.trans l117.symm, rfl⟩
    rw [h0]
    simp only [Option.bind_some, hr, litci_some.mpr ⟨c1, e1, e1'.trans l114.symm, rfl⟩, hl,
      litci_some.mpr ⟨c2, e2, e2'.trans l108.symm, rfl⟩, hp]
    exact ch_eq e3

end

end SvelteSyntax.Pkg17Styling01
