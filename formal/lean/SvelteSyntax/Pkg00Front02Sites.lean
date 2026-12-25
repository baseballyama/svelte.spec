/-
  Annex D.4 (SvelteSyntax), work package 00-front-02: where identifiers are used. The productions of
  the generated grammar that use `Identifier` (the index of an each block, the name of a snippet,
  the shorthand attribute; sec-identifier-syntax) have the results of `Identifier` at the position of
  the name, so the theorems of `Pkg00Front02.lean` decide which names they accept. An identifier
  pattern belongs to the external nonterminal `@Pattern`: `pattern_site` is about its matches, for
  answers that follow sec-externalpattern, and `pattern_reserved` about the code of its failure. `interp_identifier` and `accepts_iff` carry the theorems to the interpreter and to the
  command `svelte-model identifier`.
-/
import SvelteSyntax.Pkg00Front02

namespace SvelteSyntax.Pkg00Front02

open SvelteSyntax SvelteCore Generated Pkg00Front01

/-! ## The productions that use `Identifier` -/

/-- Whether the nonterminal `n` occurs in a parsing expression
    (sec-grammar-notation-expressions). -/
def mentions (n : Nat) : Expr → Bool
  | .ref m => m == n
  | .capture _ e | .opt e | .star e | .plus e | .and e | .not e => mentions n e
  | .seq a b | .choice a b => mentions n a || mentions n b
  | .lit .. | .cls .. | .any | .ext _ | .backref _ => false

/-- **The uses of `Identifier`** (sec-identifier-syntax): of all productions of the grammar, exactly
    those of the shorthand attribute, the index of an each block and the snippet block. -/
theorem identifier_uses :
    ((List.range grammar.rules.size).filter fun n =>
      (grammar.rules[n]?.map (mentions NT.Identifier)).getD false) =
      [NT.AttributeShorthand, NT.EachBlockIndex, NT.SnippetBlock] := by decide +kernel

/-- What follows the name in the production `SnippetBlock` (sec-snippet-block-syntax). -/
def snippetRest : Expr :=
  .seq (.ref NT.OptionalWhiteSpace) (.seq (.ext .snippetParameters)
    (.seq (.ref NT.OptionalWhiteSpace) (.seq (.lit (codes "}") false)
      (.seq (.ref NT.Fragment) (.ref NT.SnippetBlockClose)))))

/-- The three productions that use `Identifier`, as the generated grammar defines them
    (sec-attributes-syntax, sec-each-block-syntax, sec-snippet-block-syntax). -/
theorem site_rules :
    grammar.rules[NT.AttributeShorthand]? = some (.seq (.lit [0x7B] false)
      (.seq (.ref NT.OptionalWhiteSpace) (.seq (.ref NT.Identifier)
        (.seq (.ref NT.OptionalWhiteSpace) (.lit [0x7D] false))))) ∧
    grammar.rules[NT.EachBlockIndex]? = some (.seq (.ref NT.OptionalWhiteSpace)
      (.seq (.lit [0x2C] false) (.seq (.ref NT.OptionalWhiteSpace) (.ref NT.Identifier)))) ∧
    grammar.rules[NT.SnippetBlock]? = some (.seq (.lit [0x7B] false)
      (.seq (.ref NT.OptionalWhiteSpace) (.seq (.lit (codes "#snippet") false)
        (.seq (.ref NT.RequiredWhiteSpace) (.seq (.ref NT.Identifier) snippetRest))))) := by
  decide +kernel

section
variable {U : Unicode} {S : Array Nat} {X : Ext}

/-- A sequence whose first part matches has exactly the results of the rest (sec-match step 7). -/
theorem seq_iff {e₁ e₂ : Expr} {i j : Nat} {Γ Γ₁ : Env}
    (h₁ : Match grammar S X e₁ i Γ (some (j, Γ₁))) (r : Option (Nat × Env)) :
    Match grammar S X (.seq e₁ e₂) i Γ r ↔ Match grammar S X e₂ j Γ₁ r := by
  constructor
  · intro h
    cases h with
    | seqFail h' => cases h'.det h₁
    | seqOk h' ht => cases h'.det h₁; exact ht
  · exact .seqOk h₁

/-- A nonterminal has the results of its definition, with the environment of the caller (sec-match
    step 3). -/
theorem ref_iff {n : Nat} {b : Expr} (hb : grammar.rules[n]? = some b) (i : Nat) (Γ : Env)
    (r : Option (Nat × Env)) :
    Match grammar S X (.ref n) i Γ r ↔
      ∃ r', Match grammar S X b i Γ r' ∧ r = r'.map fun p => (p.1, Γ) := by
  constructor
  · intro h
    cases h with
    | ref hb' h => rw [hb] at hb'; cases hb'; exact ⟨_, h, rfl⟩
  · rintro ⟨r', h, rfl⟩
    exact .ref hb h

/-- A literal matches where its code points stand (sec-match step 1). -/
theorem match_lit {w : List Nat} {i : Nat} (h : At S i w) (Γ : Env) :
    Match grammar S X (.lit w false) i Γ (some (i + w.length, Γ)) := by
  have hm := Match.lit (g := grammar) (S := S) (X := X) (cps := w) (ci := false) (i := i) (Γ := Γ)
  unfold litStep at hm
  rwa [(litAt_iff w i).mpr h] at hm

/-- A literal of one code point matches where that code point is (sec-match step 1). -/
theorem match_char {c i : Nat} (h : S[i]? = some c) (Γ : Env) :
    Match grammar S X (.lit [c] false) i Γ (some (i + 1, Γ)) :=
  match_lit (w := [c]) ⟨h, trivial⟩ Γ

/-- `_` matches the longest run of white space (sec-white-space-syntax). -/
theorem match_ws {i j : Nat} (h : WsRun S i j) (Γ : Env) :
    Match grammar S X (.ref NT.OptionalWhiteSpace) i Γ (some (j, Γ)) :=
  (optional_iff i Γ _).mpr ⟨j, rfl, h⟩

/-- Match of `Identifier` leaves the environment as it is (sec-match step 3). -/
theorem identifier_env {i j : Nat} {Γ Γ' : Env}
    (h : Match grammar S X (.ref NT.Identifier) i Γ (some (j, Γ'))) : Γ' = Γ := by
  obtain ⟨r', _, he⟩ := (ref_iff identifier_rules.1.2 i Γ _).mp h
  cases r' <;> cases he
  rfl

/-- **The index of an each block** (sec-each-block-syntax, notation.identifier.*): with the name at
    `p` after white space, `,` and white space, `EachBlockIndex` has exactly the results of
    `Identifier` at `p`. -/
theorem index_site {i a p : Nat} (h1 : WsRun S i a) (h2 : S[a]? = some 0x2C)
    (h3 : WsRun S (a + 1) p) (Γ : Env) (r : Option (Nat × Env)) :
    Match grammar S X (.ref NT.EachBlockIndex) i Γ r ↔
      Match grammar S X (.ref NT.Identifier) p Γ r := by
  rw [ref_iff site_rules.2.1]
  have key : ∀ r', Match grammar S X (.seq (.ref NT.OptionalWhiteSpace) (.seq (.lit [0x2C] false)
      (.seq (.ref NT.OptionalWhiteSpace) (.ref NT.Identifier)))) i Γ r' ↔
      Match grammar S X (.ref NT.Identifier) p Γ r' := by
    intro r'
    rw [seq_iff (match_ws h1 Γ), seq_iff (match_char h2 Γ),
      seq_iff (match_ws h3 Γ)]
  have env : ∀ r', Match grammar S X (.ref NT.Identifier) p Γ r' →
      r'.map (fun p => (p.1, Γ)) = r' := by
    intro r' h
    rcases r' with _ | ⟨j, Γ'⟩
    · rfl
    · rw [identifier_env h]; rfl
  constructor
  · rintro ⟨r', h, rfl⟩
    have := (key r').mp h
    rwa [env r' this]
  · exact fun h => ⟨r, (key r).mpr h, (env r h).symm⟩

/-- **The shorthand attribute** (sec-attributes-syntax, notation.identifier.*): with the name at `p`
    after `{` and white space, `AttributeShorthand` matches exactly if `Identifier` matches at `p` and
    `}` follows after white space. -/
theorem shorthand_site {i p : Nat} (h1 : S[i]? = some 0x7B) (h2 : WsRun S (i + 1) p) (Γ : Env)
    (k : Nat) :
    Match grammar S X (.ref NT.AttributeShorthand) i Γ (some (k, Γ)) ↔
      ∃ j q, Match grammar S X (.ref NT.Identifier) p Γ (some (j, Γ)) ∧ WsRun S j q ∧
        S[q]? = some 0x7D ∧ k = q + 1 := by
  have key : ∀ r', Match grammar S X (.seq (.lit [0x7B] false) (.seq (.ref NT.OptionalWhiteSpace)
      (.seq (.ref NT.Identifier) (.seq (.ref NT.OptionalWhiteSpace) (.lit [0x7D] false))))) i Γ r' ↔
      Match grammar S X (.seq (.ref NT.Identifier)
        (.seq (.ref NT.OptionalWhiteSpace) (.lit [0x7D] false))) p Γ r' := by
    intro r'
    rw [seq_iff (match_char h1 Γ), seq_iff (match_ws h2 Γ)]
  rw [ref_iff site_rules.1]
  constructor
  · rintro ⟨r', h, he⟩
    have h := (key r').mp h
    rcases r' with _ | ⟨k', Γ'⟩
    · cases he
    · cases he
      cases h with
      | seqOk hi ht =>
        cases identifier_env hi
        cases ht with
        | seqOk hw hl =>
          obtain ⟨q, hq, hr⟩ := (optional_iff _ _ _).mp hw
          cases hq
          have hd := hl.det (match_lit1 0x7D _ _)
          split at hd
          · rename_i hc
            cases hd
            exact ⟨_, _, hi, hr, hc, rfl⟩
          · cases hd
  · rintro ⟨j, q, hi, hr, hc, rfl⟩
    exact ⟨some (q + 1, Γ), (key _).mpr (.seqOk hi (.seqOk (match_ws hr Γ)
      (match_char hc Γ))), rfl⟩

/-- **The name of a snippet** (sec-snippet-block-syntax, notation.identifier.*): with the name at `p`
    after `{`, white space, `#snippet` and white space, `SnippetBlock` fails if `Identifier` fails at
    `p`, and otherwise has the results of the rest of the production after the name. -/
theorem snippet_site {i a p : Nat} (h1 : S[i]? = some 0x7B) (h2 : WsRun S (i + 1) a)
    (h3 : At S a (codes "#snippet")) (h4 : WsRun S (a + 8) p) (h5 : a + 8 < p) (Γ : Env) :
    (Match grammar S X (.ref NT.Identifier) p Γ none →
      ∀ r, Match grammar S X (.ref NT.SnippetBlock) i Γ r ↔ r = none) ∧
    (∀ j, Match grammar S X (.ref NT.Identifier) p Γ (some (j, Γ)) →
      ∀ r, Match grammar S X (.ref NT.SnippetBlock) i Γ r ↔
        ∃ r', Match grammar S X snippetRest j Γ r' ∧ r = r'.map fun p => (p.1, Γ)) := by
  have key : ∀ r', Match grammar S X (.seq (.lit [0x7B] false) (.seq (.ref NT.OptionalWhiteSpace)
      (.seq (.lit (codes "#snippet") false) (.seq (.ref NT.RequiredWhiteSpace)
        (.seq (.ref NT.Identifier) snippetRest))))) i Γ r' ↔
      Match grammar S X (.seq (.ref NT.Identifier) snippetRest) p Γ r' := by
    intro r'
    have hl : (codes "#snippet").length = 8 := by decide
    have hs := match_lit (X := X) h3 Γ
    rw [hl] at hs
    rw [seq_iff (match_char h1 Γ), seq_iff (match_ws h2 Γ), seq_iff hs,
      seq_iff ((required_iff _ Γ _).mpr (.inl ⟨p, rfl, h5, h4⟩))]
  constructor
  · intro hn r
    have hm : Match grammar S X (.ref NT.SnippetBlock) i Γ none :=
      (ref_iff site_rules.2.2 i Γ _).mpr ⟨none, (key _).mpr (.seqFail hn), rfl⟩
    exact ⟨fun h => h.det hm, fun h => h ▸ hm⟩
  · intro j hj r
    rw [ref_iff site_rules.2.2]
    constructor
    · rintro ⟨r', h, rfl⟩
      exact ⟨r', (seq_iff hj r').mp ((key r').mp h), rfl⟩
    · rintro ⟨r', h, rfl⟩
      exact ⟨r', (key r').mpr ((seq_iff hj r').mpr h), rfl⟩

/-- **No use of `Identifier` accepts a template reserved word** (notation.identifier.reserved): where
    the whole name at `p` is a template reserved word, the index of an each block, the shorthand
    attribute and the snippet block with that name do not match. -/
theorem reserved_sites (hX : U.Answers S X) {p : Nat} {w : List Nat} (hw : U.NameAt S p w)
    (hr : Reserved w) (Γ : Env) :
    (∀ i a, WsRun S i a → S[a]? = some 0x2C → WsRun S (a + 1) p →
      ∀ r, Match grammar S X (.ref NT.EachBlockIndex) i Γ r ↔ r = none) ∧
    (∀ i, S[i]? = some 0x7B → WsRun S (i + 1) p →
      ∀ k, ¬ Match grammar S X (.ref NT.AttributeShorthand) i Γ (some (k, Γ))) ∧
    (∀ i a, S[i]? = some 0x7B → WsRun S (i + 1) a → At S a (codes "#snippet") →
      WsRun S (a + 8) p → a + 8 < p →
      ∀ r, Match grammar S X (.ref NT.SnippetBlock) i Γ r ↔ r = none) := by
  have hn := match_name hX hw Γ
  rw [ite_eq_left hr] at hn
  refine ⟨fun i a h1 h2 h3 r => ?_, fun i h1 h2 k h => ?_, fun i a h1 h2 h3 h4 h5 =>
    (snippet_site h1 h2 h3 h4 h5 Γ).1 hn⟩
  · rw [index_site h1 h2 h3]
    exact ⟨fun h => h.det hn, fun h => h ▸ hn⟩
  · obtain ⟨j, q, hj, _⟩ := (shorthand_site h1 h2 Γ k).mp h
    cases hj.det hn

/-- **Every other name is accepted by the uses of `Identifier`** (notation.identifier.start to
    notation.identifier.case-sensitive): where the whole name at `p` is not a template reserved word,
    the index of an each block ends after it, the shorthand attribute matches if `}` follows, and the
    snippet block continues after it. -/
theorem accepted_sites (hX : U.Answers S X) {p : Nat} {w : List Nat} (hw : U.NameAt S p w)
    (hr : ¬ Reserved w) (Γ : Env) :
    (∀ i a, WsRun S i a → S[a]? = some 0x2C → WsRun S (a + 1) p →
      ∀ r, Match grammar S X (.ref NT.EachBlockIndex) i Γ r ↔ r = some (p + w.length, Γ)) ∧
    (∀ i q, S[i]? = some 0x7B → WsRun S (i + 1) p → WsRun S (p + w.length) q →
      S[q]? = some 0x7D →
      ∀ r, Match grammar S X (.ref NT.AttributeShorthand) i Γ r ↔ r = some (q + 1, Γ)) ∧
    (∀ i a, S[i]? = some 0x7B → WsRun S (i + 1) a → At S a (codes "#snippet") →
      WsRun S (a + 8) p → a + 8 < p →
      ∀ r, Match grammar S X (.ref NT.SnippetBlock) i Γ r ↔
        ∃ r', Match grammar S X snippetRest (p + w.length) Γ r' ∧
          r = r'.map fun p => (p.1, Γ)) := by
  have hn := match_name hX hw Γ
  rw [ite_eq_right hr] at hn
  refine ⟨fun i a h1 h2 h3 r => ?_, fun i q h1 h2 h3 h4 r => ?_, fun i a h1 h2 h3 h4 h5 =>
    (snippet_site h1 h2 h3 h4 h5 Γ).2 _ hn⟩
  · rw [index_site h1 h2 h3]
    exact ⟨fun h => h.det hn, fun h => h ▸ hn⟩
  · have hm := (shorthand_site h1 h2 Γ (q + 1)).mpr ⟨_, q, hn, h3, h4, rfl⟩
    exact ⟨fun h => h.det hm, fun h => h ▸ hm⟩

/-- The hypotheses of the three uses hold: `{ in }`, `, in` and `{#snippet in` have the template
    reserved word `in` at the position of the name (notation.identifier.reserved). -/
example : ∃ U : Unicode,
    (U.NameAt (codes "{ in }").toArray 2 (codes "in") ∧
      WsRun (codes "{ in }").toArray 1 2) ∧
    (U.NameAt (codes ", in").toArray 2 (codes "in") ∧
      WsRun (codes ", in").toArray 0 0 ∧ WsRun (codes ", in").toArray 1 2) ∧
    (U.NameAt (codes "{#snippet in").toArray 10 (codes "in") ∧
      WsRun (codes "{#snippet in").toArray 1 1 ∧ At (codes "{#snippet in").toArray 1 (codes "#snippet") ∧
      WsRun (codes "{#snippet in").toArray 9 10) := by
  have ws : ∀ (S : Array Nat) (i j c : Nat), S[j]? = some c → ¬ WhiteSpace c → i ≤ j →
      (∀ k, i ≤ k → k < j → S[k]? = some 0x20) → WsRun S i j := by
    intro S i j c hj hc hle h
    refine ⟨hle, fun k h1 h2 => ⟨_, h k h1 h2, .space⟩, ?_⟩
    rintro ⟨d, hd, hw⟩
    rw [hj] at hd
    cases hd
    exact hc hw
  have nw : ∀ c, inRanges c wsRanges = false → ¬ WhiteSpace c := by
    intro c h hw
    rw [(inRanges_iff c).mpr hw] at h
    exact absurd h (by decide)
  have one : ∀ (S : Array Nat) (i : Nat), S[i]? = some 0x20 →
      ∀ k, i ≤ k → k < i + 1 → S[k]? = some 0x20 := by
    intro S i h k h1 h2
    have : k = i := by omega
    exact this ▸ h
  have zero : ∀ (S : Array Nat) (i : Nat), ∀ k, i ≤ k → k < i → S[k]? = some 0x20 :=
    fun _ _ _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1)
  have hin : Reserved (codes "in") := by decide +kernel
  have stop : ∀ (S : Array Nat) (i : Nat),
      (S[i]? = none ∨ S[i]? = some 0x20) → ¬ (Unicode.ofLists [] []).PartAt S i := by
    rintro S i h ⟨c, hc, hp⟩
    rcases h with h | h
    · rw [h] at hc; cases hc
    · rw [h] at hc
      cases hc
      rcases hp with h | h | h | h
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
  have at' : ∀ (s : Array Nat) (w : List Nat) (i : Nat), litAt s false w i = true → At s i w :=
    fun s w i h => (litAt_iff w i).mp h
  refine ⟨.ofLists [] [], ⟨⟨at' _ _ _ (by decide), Unicode.idName_reserved hin,
      stop _ _ (.inr (by decide))⟩, ws _ 1 2 105 (by decide) (nw _ (by decide)) (by decide)
        (one _ _ (by decide))⟩,
    ⟨⟨at' _ _ _ (by decide), Unicode.idName_reserved hin, stop _ _ (.inl (by decide))⟩,
      ws _ 0 0 44 (by decide) (nw _ (by decide)) (by decide) (zero _ _),
      ws _ 1 2 105 (by decide) (nw _ (by decide)) (by decide) (one _ _ (by decide))⟩,
    ⟨⟨at' _ _ _ (by decide), Unicode.idName_reserved hin, stop _ _ (.inl (by decide))⟩,
      ws _ 1 1 35 (by decide) (nw _ (by decide)) (by decide) (zero _ _), at' _ _ _ (by decide),
      ws _ 9 10 105 (by decide) (nw _ (by decide)) (by decide) (one _ _ (by decide))⟩⟩

/-! ## The interpreter -/

/-- **The interpreter on `Identifier`** (sec-identifier-syntax): with the fuel of the commands or
    more, its result is the result of Match, so `identifier_iff` describes it. -/
theorem interp_identifier (hX : ExtSound External.mayBeEmpty S X) {i : Nat} (hi : i ≤ S.size)
    (Γ : Env) {m : Nat} (hm : fuel S.size ≤ m) (r : Option (Nat × Env)) :
    Match grammar S X (.ref NT.Identifier) i Γ r ↔
      ∃ r', interp grammar S X m (.ref NT.Identifier) i Γ = some r' ∧ strip r' = r := by
  constructor
  · intro h
    cases hr : interp grammar S X m (.ref NT.Identifier) i Γ with
    | none => exact absurd hr (interp_fuel S X hX (by decide +kernel) hi Γ hm)
    | some r' => exact ⟨r', rfl, (interp_sound_match hr).det h⟩
  · rintro ⟨r', h, rfl⟩
    exact interp_sound_match h

/-! ## Identifier patterns -/

/-- The classifier of syntax errors reads an IdentifierPart as sec-identifier-syntax defines it
    (sec-externalpattern step 1). -/
theorem isIdentifierPartAt_iff (hX : U.Answers S X) (q : Nat) :
    Errors.isIdentifierPartAt S X q = true ↔ U.PartAt S q := by
  unfold Errors.isIdentifierPartAt Unicode.PartAt Errors.cpAt
  rw [hX.2 q]
  cases hc : S[q]? with
  | none => simp
  | some c =>
    simp only [Option.getD_some, onePoint, hc, Option.some.injEq, exists_eq_left', Unicode.Part]
    by_cases h : c < 128
    · simp only [h, ite_true, U.asciiContinue c h, Bool.or_eq_true, beq_iff_eq,
        Bool.and_eq_true, decide_eq_true_eq]
      cases Errors.isAsciiLetter c <;> simp <;> omega
    · simp only [h, ite_false, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
      have hv := U.validContinue c
      cases hp : U.idContinue c with
      | true =>
        have := hv hp
        simp
        omega
      | false => simp; omega

/-- The classifier of syntax errors reads an IdentifierStart as sec-identifier-syntax defines it
    (sec-externalpattern step 1). -/
theorem isIdentifierStartAt_iff (hX : U.Answers S X) (q : Nat) :
    Errors.isIdentifierStartAt S X q = true ↔ ∃ c, S[q]? = some c ∧ U.Start c := by
  unfold Errors.isIdentifierStartAt Errors.cpAt
  rw [hX.1 q]
  cases hc : S[q]? with
  | none => simp
  | some c =>
    simp only [Option.getD_some, onePoint, hc, Option.some.injEq, exists_eq_left', Unicode.Start]
    by_cases h : c < 128
    · simp only [h, ite_true, U.asciiStart c h, Bool.or_eq_true, beq_iff_eq, or_assoc]
    · simp only [h, ite_false, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
      have hv := U.validStart c
      cases hp : U.idStart c with
      | true =>
        have := hv hp
        simp
        omega
      | false => simp; omega

/-- The repetition of `identifierEnd` ends after the code points that continue the name
    (sec-externalpattern step 1.a). -/
theorem identifierEnd_go (hX : U.Answers S X) (cs : List Nat) (q n : Nat) (h : At S q cs)
    (hp : ∀ d ∈ cs, U.Part d) (hn : ¬ U.PartAt S (q + cs.length)) (hl : cs.length ≤ n) :
    Errors.identifierEnd.go S X n q = q + cs.length := by
  induction cs generalizing q n with
  | nil =>
    cases n with
    | zero => rfl
    | succ n =>
      have : ¬ Errors.isIdentifierPartAt S X q = true :=
        fun h => hn ((isIdentifierPartAt_iff hX q).mp h)
      simp [Errors.identifierEnd.go, this]
  | cons c cs ih =>
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp only [List.length_cons] at hl; omega⟩
    have : Errors.isIdentifierPartAt S X q = true :=
      (isIdentifierPartAt_iff hX q).mpr ⟨c, h.1, hp c (.head _)⟩
    have he : q + (c :: cs).length = q + 1 + cs.length := by simp only [List.length_cons]; omega
    rw [he] at hn ⊢
    rw [Errors.identifierEnd.go, this]
    exact ih (q + 1) n h.2 (fun d hd => hp d (.tail _ hd)) hn (Nat.le_of_succ_le_succ hl)

/-- **An identifier pattern** (sec-externalpattern step 1): the name that the classifier of syntax
    errors reads at `i` is the whole name of sec-identifier-syntax, and there is none exactly where
    no code point that can start an identifier is. -/
theorem identifierEnd_iff (hX : U.Answers S X) (i : Nat) :
    (∀ w, U.NameAt S i w → Errors.identifierEnd S X i = some (i + w.length)) ∧
    ((¬ ∃ c, S[i]? = some c ∧ U.Start c) → Errors.identifierEnd S X i = none) := by
  constructor
  · rintro w ⟨ha, ⟨c, cs, rfl, hs, hp⟩, hn⟩
    have h1 : Errors.isIdentifierStartAt S X i = true :=
      (isIdentifierStartAt_iff hX i).mpr ⟨c, ha.1, hs⟩
    have he : i + (c :: cs).length = i + 1 + cs.length := by simp only [List.length_cons]; omega
    have hl : cs.length ≤ S.size := by
      have hk : cs.length < (c :: cs).length := by simp
      have := (Array.getElem?_eq_some_iff.mp (ha.get hk)).1
      omega
    rw [he] at hn ⊢
    unfold Errors.identifierEnd
    rw [h1]
    simp only [ite_true]
    rw [identifierEnd_go hX cs (i + 1) S.size ha.2 hp hn hl]
  · intro h
    have h1 : ¬ Errors.isIdentifierStartAt S X i = true :=
      fun hh => h ((isIdentifierStartAt_iff hX i).mp hh)
    unfold Errors.identifierEnd
    simp [h1]

/-- **A template reserved word is not an identifier pattern** (notation.identifier.reserved,
    sec-externalpattern step 1.b): where `@Pattern` fails at a name, the syntax error is that of a
    template reserved word exactly if the whole name is one. -/
theorem pattern_reserved (hX : U.Answers S X) (hs : ExtSound External.mayBeEmpty S X) (ts : Bool)
    {i : Nat} {w : List Nat} (hw : U.NameAt S i w) :
    Errors.extCode S X ts .pattern i = "unexpected_reserved_word" ↔ Reserved w := by
  have hi : i ≤ S.size := by
    obtain ⟨c, cs, rfl, _, _⟩ := hw.2.1
    exact Nat.le_of_lt (Array.getElem?_eq_some_iff.mp hw.1.1).1
  have hm := match_word (S := S) (X := X) i []
  have hne : ¬ "js_parse_error" = "unexpected_reserved_word" := by decide
  unfold Errors.extCode
  simp only [(identifierEnd_iff hX i).1 w hw]
  cases hr : interp grammar S X (fuel S.size) (.ref NT.IdentifierReservedWord) i [] with
  | none => exact absurd hr (interp_fuel S X hs (by decide +kernel) hi [] (Nat.le_refl _))
  | some r =>
    have hd := (interp_sound_match hr).det hm
    have hf := find_word hw
    cases r with
    | none =>
      simp only [hne, false_iff]
      intro hres
      rw [hf.1 hres] at hd
      simp [strip] at hd
    | some p =>
      obtain ⟨j, Γ', t⟩ := p
      cases hv : words.find? (litAt S false · i) with
      | none => rw [hv] at hd; simp [strip] at hd
      | some v =>
        rw [hv] at hd
        simp only [strip, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hd
        obtain ⟨rfl, _⟩ := hd
        by_cases hres : Reserved w
        · rw [hf.1 hres] at hv
          cases hv
          simp [hres]
        · have := (hf.2 hres v hv).2.2
          have hlt : ¬ v.length = w.length := by omega
          simp [hlt, hres]

/-- What steps 1 and 4 of ExternalPattern (sec-externalpattern) say about the answers of the external
    nonterminal `@Pattern` at a name, for the grammar parameter `[TS]` = `ts`. Where
    `IdentifierStart IdentifierPart*` matches and ends at `e`, `@Pattern` fails if the code points
    `S[i, e)` are a template reserved word, and otherwise ends at `e`, unless `[TS]` is true and a type
    annotation follows (the first code point after the white space following `e` is `:`). Nothing is
    said about the other positions, nor about the end of a type annotation. -/
def PatternAnswers (S : Array Nat) (X : Ext) (ts : Bool) : Prop :=
  ∀ i e Γ, Match grammar S X (.seq (.ref NT.IdentifierStart) (.star (.ref NT.IdentifierPart))) i Γ
      (some (e, Γ)) →
    (Reserved (slice S i e) → X .pattern i = none) ∧
    (¬ Reserved (slice S i e) → (ts = true → ∀ q, WsRun S e q → S[q]? ≠ some 0x3A) →
      X .pattern i = some e)

/-- `IdentifierStart IdentifierPart*` matches the whole name at `i`, template reserved word or not
    (sec-externalpattern step 1.a). -/
theorem match_whole (hX : U.Answers S X) {i : Nat} {w : List Nat} (hw : U.NameAt S i w) (Γ : Env) :
    Match grammar S X (.seq (.ref NT.IdentifierStart) (.star (.ref NT.IdentifierPart))) i Γ
      (some (i + w.length, Γ)) := by
  obtain ⟨c, ds, rfl, hs, _⟩ := hw.2.1
  obtain ⟨cs, h1, h2, h3, h4⟩ := star_part hX (i + 1) Γ
  have hl : i + (c :: cs).length = i + 1 + cs.length := by simp only [List.length_cons]; omega
  have hcs : U.NameAt S i (c :: cs) :=
    ⟨⟨hw.1.1, h1⟩, ⟨c, cs, rfl, hs, h2⟩, by rwa [hl]⟩
  have := hw.unique hcs
  cases this
  rw [hl]
  exact .seqOk ((match_start hX i Γ).1 ⟨c, hw.1.1, hs⟩) h4

/-- **An identifier pattern is an `Identifier`** (notation.identifier.*, sec-externalpattern): where a
    name stands and no type annotation follows it, `@Pattern` has exactly the results of
    `Identifier`, so the names that it accepts are those of `accepted_iff`. With a type annotation it
    still fails at a template reserved word. -/
theorem pattern_site (hX : U.Answers S X) {ts : Bool} (hP : PatternAnswers S X ts) {i : Nat}
    {w : List Nat} (hw : U.NameAt S i w) (Γ : Env) :
    ((ts = true → ∀ q, WsRun S (i + w.length) q → S[q]? ≠ some 0x3A) →
      ∀ r, Match grammar S X (.ext .pattern) i Γ r ↔
        Match grammar S X (.ref NT.Identifier) i Γ r) ∧
    (Reserved w → ∀ r, Match grammar S X (.ext .pattern) i Γ r ↔ r = none) := by
  have ha := hP i _ Γ (match_whole hX hw Γ)
  rw [(at_iff_slice w i hw.2.1.ne_nil).mp hw.1] at ha
  have hm := match_name hX hw Γ
  have he := Match.ext (g := grammar) (S := S) (X := X) (x := .pattern) (i := i) (Γ := Γ)
  by_cases hr : Reserved w
  · rw [ite_eq_left hr] at hm
    rw [ha.1 hr] at he
    exact ⟨fun _ r => ⟨fun h => h.det he ▸ hm, fun h => h.det hm ▸ he⟩,
      fun _ r => ⟨fun h => h.det he, fun h => h ▸ he⟩⟩
  · rw [ite_eq_right hr] at hm
    refine ⟨fun hc r => ?_, fun h => absurd h hr⟩
    rw [ha.2 hr hc] at he
    exact ⟨fun h => h.det he ▸ hm, fun h => h.det hm ▸ he⟩

/-- Answers that satisfy both `Answers` and `PatternAnswers` exist for every source text and all
    properties, with and without `[TS]` (sec-externalpattern), so `pattern_site` is not vacuous. -/
theorem patternAnswers_exists (U : Unicode) (S : Array Nat) (ts : Bool) :
    ∃ X, U.Answers S X ∧ PatternAnswers S X ts := by
  let X : Ext := fun x i => match x with
    | .pattern => match Errors.identifierEnd S (U.ext S) i with
      | some e => if Reserved (slice S i e) then none else some e
      | none => none
    | x => U.ext S x i
  have hX : U.Answers S X := ⟨fun _ => rfl, fun _ => rfl⟩
  refine ⟨X, hX, fun i e Γ h => ?_⟩
  have hstart : ∃ c, S[i]? = some c ∧ U.Start c := by
    refine Classical.byContradiction fun hn => ?_
    cases h with
    | seqOk h _ => cases h.det ((match_start hX i Γ).2 hn)
  obtain ⟨c, hc, hs⟩ := hstart
  obtain ⟨cs, hw⟩ := nameAt_exists hX hc hs
  cases h.det (match_whole hX hw Γ)
  have hp : X .pattern i = if Reserved (slice S i (i + (c :: cs).length)) then none
      else some (i + (c :: cs).length) := by
    show (match Errors.identifierEnd S (U.ext S) i with
      | some e => if Reserved (slice S i e) then none else some e
      | none => none) = _
    rw [(identifierEnd_iff (U.ext_answers S) i).1 _ hw]
  rw [hp]
  exact ⟨fun hr => ite_eq_left hr, fun hr _ => ite_eq_right hr⟩

end

/-! ## The command -/

/-- The end of the match of `Identifier` at the start of the source text given by the UTF-16 code
    units `us`, as the interpreter finds it, for the properties `U` (sec-identifier-syntax). -/
def stopOf (U : Unicode) (us : List Nat) : Option Nat :=
  let S := (utf16ToCps us).toArray
  match interp grammar S (U.ext S) (fuel S.size) (.ref NT.Identifier) 0 [] with
  | some (some (j, _, _)) => some j
  | _ => none

/-- Whether the source text given by the UTF-16 code units `us` is one identifier
    (sec-identifier-syntax). -/
def accepts (U : Unicode) (us : List Nat) : Bool := stopOf U us == some (utf16ToCps us).length

/-- **What the command `identifier` writes** (notation.identifier.*): `stopOf` is the end of the match
    of `Identifier`, and `accepts` says whether the code points of the source text are an accepted
    name, for all properties `U` and every source text. -/
theorem accepts_iff (U : Unicode) (us : List Nat) :
    (∀ j, stopOf U us = some j ↔ Match grammar (utf16ToCps us).toArray
      (U.ext (utf16ToCps us).toArray) (.ref NT.Identifier) 0 [] (some (j, []))) ∧
    (accepts U us = true ↔ Accepted U (utf16ToCps us)) := by
  have key : ∀ j, stopOf U us = some j ↔ Match grammar (utf16ToCps us).toArray
      (U.ext (utf16ToCps us).toArray) (.ref NT.Identifier) 0 [] (some (j, [])) := by
    intro j
    rw [interp_identifier (U.ext_sound _) (Nat.zero_le _) [] (Nat.le_refl _)]
    unfold stopOf
    constructor
    · intro h
      dsimp only at h
      split at h
      · rename_i j' Γ' ts hr
        cases h
        have := identifier_env (interp_sound_match hr)
        subst this
        exact ⟨_, hr, rfl⟩
      · cases h
    · rintro ⟨r', hr, he⟩
      rcases r' with _ | ⟨j', Γ', ts⟩
      · cases he
      · cases he
        dsimp only
        rw [hr]
  refine ⟨key, ?_⟩
  simp only [accepts, beq_iff_eq]
  rw [key, accepted_iff]
  constructor
  · intro h
    rcases (identifier_iff (U.ext_answers _) _ _ _).mp h with ⟨w, hw, hr, he⟩ | ⟨he, _⟩
    · simp only [Option.some.injEq, Prod.mk.injEq, and_true] at he
      have := hw.1.eq (at_self _) (by omega)
      subst this
      exact ⟨hw.2.1, hr⟩
    · cases he
  · intro h
    have := (((accepted_iff _).mpr h) _ _ 0 [] (U.ext_answers _) (at_self _) (partAt_end U _) _).mpr rfl
    simpa using this

end SvelteSyntax.Pkg00Front02
