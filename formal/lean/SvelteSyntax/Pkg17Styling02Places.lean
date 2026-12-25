/-
  Annex D.4 (SvelteSyntax), work package 17-styling-02: the places of a style sheet at which something is
  required, as a relation.

  `Reads S P p P' p'` states, production by production, what is read when the construct `P` is read at
  `p`: `At S c P p` is what the reader comes to when it reads the content that begins at `c` from left to
  right. Both are stated with Match on the generated grammar (`run`, `match_some` of `Pkg17Styling01`) and
  the code points of the text, not with the reader. `reads_next` and `next_reads` prove that the reader
  takes these steps, and `cssStop_iff` that it stops exactly at a place of `At` where nothing can be read.
-/
import SvelteSyntax.Pkg17Styling02Steps

namespace SvelteSyntax.Pkg17Styling02

open SvelteSyntax SvelteCore Generated Pkg00Front01 Pkg17Styling01

set_option linter.unusedSimpArgs false

/-! ## The reader ends -/

section
variable {S : Array Nat}

theorem rank_lt (P : Place) : P.rank ≤ 14 := by cases P <;> simp [Place.rank]

theorem nt_fwd {n i j : Nat} (h : run S (.ref n) i = some j) (hn : n = 154 ∨ n = 172) :
    i < j ∧ i < S.size := by
  rcases hn with rfl | rfl <;> exact run_in (by decide +kernel) h

/-- **The reader goes forward** (sec-style-sheet-syntax-errors): a step goes to a later position inside
    the text, or stays or goes forward to a place of a lower rank. -/
theorem next_lt {P P' : Place} {p p' : Nat} (h : next S (rn S) P p = .go P' p') :
    bound S P' p' < bound S P p := by
  have hb := rank_lt P
  have hb' := rank_lt P'
  suffices (p ≤ p' ∧ P'.rank < P.rank) ∨ (p < S.size ∧ p < p') by unfold bound; omega
  have w0 := skip_le (S := S) (n := 0) (by decide)
  have w133 := skip_le (S := S) (n := 133) (by decide)
  have w140 := skip_le (S := S) (n := 140) (by decide)
  have id' : ∀ {i j}, rn S 178 i = some j → i < j ∧ i < S.size := fun h => fwd h (by decide)
  have va : ∀ {i j}, rn S 142 i = some j → i ≤ j := fun h => run_le (okE_ref rfl) h
  have av : ∀ {p v}, afterValue S (rn S) v = .go P' p' → p ≤ v → P' = .value ∧ p ≤ p' := by
    intro p v h hv
    unfold afterValue at h
    split at h
    · cases h; exact ⟨rfl, hv⟩
    · split at h <;> cases h
  cases P <;> rw [next] at h
  case sheet =>
    split at h
    · rename_i e he
      split at h <;> cases h
      exact .inl ⟨run_le (okE_ref rfl) he, by decide⟩
    · cases h
  case item => split at h <;> cases h <;> exact .inl ⟨Nat.le_refl _, by decide⟩
  case atRule =>
    split at h
    · cases h; exact .inl ⟨by omega, by decide⟩
    · rename_i j hj
      have := id' hj
      split at h
      · cases h; exact .inl ⟨by omega, by decide⟩
      · rename_i k hk
        have := va hk
        split at h
        · cases h; exact .inr ⟨by omega, by omega⟩
        · split at h <;> cases h
  case rule =>
    split at h
    · cases h; exact .inl ⟨Nat.le_refl _, by decide⟩
    · rename_i j hj
      have := nt_fwd hj (.inl rfl)
      cases h; exact .inr ⟨this.2, this.1⟩
  case block => cases h; exact .inl ⟨by have := w133 (p + 1); omega, by decide⟩
  case rest =>
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h; exact .inl ⟨Nat.le_refl _, by decide⟩
          · rename_i q hq
            have := fwd hq (by decide)
            cases h; exact .inr ⟨this.2, by have := w133 q; omega⟩
  case blockItem =>
    split at h
    · cases h; exact .inl ⟨Nat.le_refl _, by decide⟩
    · split at h
      · cases h; exact .inl ⟨Nat.le_refl _, by decide⟩
      · split at h <;> cases h <;> exact .inl ⟨Nat.le_refl _, by decide⟩
  case declaration =>
    have h1 : p ≤ skip (rn S) 0 (skip (rn S) 140 p) := Nat.le_trans (w140 p) (w0 _)
    generalize skip (rn S) 0 (skip (rn S) 140 p) = b at h h1
    have h2 : p ≤ if S[b]? = some 58 then b + 1 else b := by split <;> omega
    simp only at h
    generalize (if S[b]? = some 58 then b + 1 else b) = d at h h2
    split at h
    · obtain ⟨rfl, h3⟩ := av h h2; exact .inl ⟨h3, by decide⟩
    · split at h
      · cases h
      · obtain ⟨rfl, h3⟩ := av h (Nat.le_trans h2 (w133 d)); exact .inl ⟨h3, by decide⟩
  case value =>
    split at h
    · rename_i q hq
      have := fwd hq (by decide)
      cases h; exact .inr ⟨this.2, this.1⟩
    · split at h
      · cases h
      · split at h <;> cases h
  case complex a =>
    split at h
    · cases h
    · split at h
      · rename_i s hs
        have := leadAt_fwd hs
        cases h; exact .inl ⟨by omega, by cases a <;> decide⟩
      · split at h <;> cases h
        exact .inl ⟨Nat.le_refl _, by cases a <;> decide⟩
  case lead a =>
    split at h
    · rename_i s hs
      have := leadAt_fwd hs
      cases h; exact .inr ⟨this.2, this.1⟩
    · split at h
      · cases h
      · split at h <;> cases h
        exact .inl ⟨Nat.le_refl _, by cases a <;> decide⟩
  case simple a =>
    split at h
    · rename_i r hr
      have := simpleAt_fwd hr
      split at h <;> cases h <;> exact .inr ⟨this.2, this.1⟩
    · split at h
      · cases h; exact .inl ⟨by omega, by cases a <;> decide⟩
      · split at h
        · cases h; exact .inl ⟨by omega, by cases a <;> decide⟩
        · split at h
          · cases h; exact .inl ⟨by split <;> omega, by cases a <;> decide⟩
          · split at h
            · cases h; exact .inl ⟨by omega, by cases a <;> decide⟩
            · split at h
              · cases h; exact .inl ⟨by omega, by cases a <;> decide⟩
              · rename_i k hk
                have := id' hk
                cases h; exact .inl ⟨by omega, by cases a <;> decide⟩
  case after a =>
    have hq : p ≤ skip (rn S) (comb a) p := skip_le (by cases a <;> decide) p
    simp only at h
    generalize skip (rn S) (comb a) p = q at h hq
    split at h
    · cases h; exact .inl ⟨Nat.le_refl _, by cases a <;> decide⟩
    · split at h
      · cases h; exact .inl ⟨hq, by cases a <;> decide⟩
      · split at h
        · rename_i hm
          have h1 := lt_of_getElem? hm
          have h2 := w133 p
          have h3 := w133 (skip (rn S) 133 p + 1)
          cases h; exact .inr ⟨by omega, by omega⟩
        · split at h
          · cases h
          · split at h
            · cases h
            · split at h
              · cases h
              · split at h <;> cases h
                exact .inl ⟨hq, by cases a <;> decide⟩
  case «attribute» =>
    have h1 := w0 (p + 1)
    simp only at h
    generalize skip (rn S) 0 (p + 1) = i at h h1
    split at h
    · cases h; exact .inl ⟨by omega, by decide⟩
    · rename_i j hj
      have := id' hj
      split at h
      · cases h
      · have h2 := w0 j
        generalize skip (rn S) 0 j = k at h h2
        split at h
        · cases h; exact .inl ⟨by omega, by decide⟩
        · rename_i m hm
          have h3 := fwd hm (by decide)
          have h4 := w0 m
          generalize skip (rn S) 0 m = v at h h4
          split at h
          · cases h
          · rename_i w hw
            have h5 : v ≤ w := run_le (okE_ref rfl) hw
            have h6 := w0 w
            split at h <;> cases h
            exact .inl ⟨by omega, by decide⟩
  case flags =>
    split at h
    · rename_i h1
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp h1
      obtain ⟨c, hc, _⟩ := cls_some.mp hj
      cases h; exact .inr ⟨lt_of_getElem? hc, by omega⟩
    · simp only at h
      split at h
      · cases h
      · split at h <;> cases h
  case arguments => cases h; exact .inl ⟨by have := w133 (p + 1); omega, by decide⟩
  case identifier =>
    split at h
    · cases h
    · split at h <;> cases h

/-- Enough steps are enough (sec-style-sheet-syntax-errors). -/
theorem follow_enough : ∀ (n : Nat) (P : Place) (p : Nat), bound S P p ≤ n →
    follow S (rn S) n P p = follow S (rn S) (bound S P p) P p := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro P p h
    have hb : 0 < bound S P p := Nat.succ_pos _
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, bound S P p = b + 1 := ⟨bound S P p - 1, by omega⟩
    rw [hb]
    unfold follow
    cases hn : next S (rn S) P p with
    | ok => rfl
    | stop => rfl
    | go P' p' =>
      have := next_lt hn
      simp only
      rw [ih n (by omega) P' p' (by omega)]
      rcases Nat.lt_or_ge b (n + 1) with h1 | h1
      · rw [ih b h1 P' p' (by omega)]
      · omega

/-- The reason at which the reader stops from a place (sec-style-sheet-syntax-errors). -/
noncomputable def stopAt (S : Array Nat) (P : Place) (p : Nat) : Option (Reason × Nat) :=
  follow S (rn S) (bound S P p) P p

theorem cssStop_eq (S : Array Nat) (c : Nat) : cssStop S c = stopAt S .sheet c := follow_run S _ _ _

/-- The reader takes one step after the other (sec-style-sheet-syntax-errors). -/
theorem stopAt_eq (P : Place) (p : Nat) : stopAt S P p =
    match next S (rn S) P p with
    | .ok => none
    | .stop r q => some (r, q)
    | .go P' p' => stopAt S P' p' := by
  unfold stopAt
  obtain ⟨b, hb⟩ : ∃ b, bound S P p = b + 1 := ⟨_, rfl⟩
  rw [hb]
  conv => lhs; unfold follow
  cases hn : next S (rn S) P p with
  | ok => rfl
  | stop => rfl
  | go P' p' =>
    have := next_lt hn
    exact follow_enough b P' p' (by omega)

/-- **The reader finds a reason exactly where the grammar cannot read the construct** (sec-match,
    css.syntax.accept). -/
theorem stopAt_none_iff : ∀ (n : Nat) (P : Place) (p : Nat), bound S P p = n → Pre S P p →
    (stopAt S P p = none ↔ ¬ Fails S P p) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro P p hn hp
    have h := next_agrees P p hp
    rw [stopAt_eq]
    cases hs : next S (rn S) P p with
    | ok => rw [hs] at h; simpa [Agrees] using h
    | stop r q => rw [hs] at h; simpa [Agrees] using h
    | go P' p' =>
      rw [hs] at h
      simp only
      rw [ih _ (hn ▸ next_lt hs) P' p' rfl h.2, h.1]

end

/-! ## What is read where -/

/-- `--` begins at `p`: the property of a custom property (sec-style-sheet-syntax-rules). -/
def Custom (S : Array Nat) (p : Nat) : Prop := litAt S false [45, 45] p = true

/-- The value of the declaration at `p` begins at `d`: after its property, white space and an optional `:`
    (`CssDeclaration`, sec-style-sheet-syntax-rules). -/
def ValueStart (S : Array Nat) (p d : Nat) : Prop :=
  ∃ a b, run S (.ref NT.CssDeclarationProperty) p = some a ∧
    run S (.ref NT.OptionalWhiteSpace) a = some b ∧ OptColon S b d

/-- The code point at `p` ends a value: `;`, `{` or `}` (sec-style-sheet-syntax-values). -/
def EndsValue (S : Array Nat) (p : Nat) : Prop :=
  S[p]? = some 59 ∨ S[p]? = some 123 ∨ S[p]? = some 125

/-- The part of the value of the declaration at `p` that begins at `v`: the value itself for a custom
    property, and otherwise its first item, after white space and comments
    (`CssDeclaration`, sec-style-sheet-syntax-rules). -/
def DeclValue (S : Array Nat) (p v : Nat) : Prop :=
  (Custom S p ∧ ValueStart S p v) ∨
    (¬ Custom S p ∧ ∃ d, ValueStart S p d ∧ run S (.ref NT.CssSeparator) d = some v ∧ ¬ EndsValue S v)

/-- A comment begins at `p` and has no end (sec-style-sheet-syntax-top). -/
def CommentOpen (S : Array Nat) (p : Nat) : Prop :=
  litAt S false [47, 42] p = true ∧ run S (.ref NT.CssComment) p = none

/-- `,` or the end of the selector list is at `p`: `{` in a rule, `)` in arguments
    (sec-style-sheet-syntax-selectors). -/
def ListEnd (S : Array Nat) (args : Bool) (p : Nat) : Prop := S[p]? = some 44 ∨ S[p]? = some (term args)

/-- The name of the pseudo-class or pseudo-element selector at `p` ends at `r`
    (`CssPseudoClassSelector`, `CssPseudoElementSelector`, sec-style-sheet-syntax-selectors). -/
def PseudoName (S : Array Nat) (p r : Nat) : Prop :=
  S[p]? = some 58 ∧ ((S[p + 1]? = some 58 ∧ run S (.ref NT.CssIdentifier) (p + 2) = some r) ∨
    (S[p + 1]? ≠ some 58 ∧ run S (.ref NT.CssIdentifier) (p + 1) = some r))

/-- A type selector is required at `p`: a simple selector is, and the text there begins neither with `&`,
    `*`, `#`, `.`, `:` or `[` nor with a percentage or, in arguments, an An+B expression
    (`CssSimpleSelector`, sec-style-sheet-syntax-selectors, css.syntax.expected-identifier). -/
def TypeRequired (S : Array Nat) (args : Bool) (p : Nat) : Prop :=
  (∀ c ∈ [38, 42, 35, 46, 58, 91], S[p]? ≠ some c) ∧ run S (.ref NT.CssPercentage) p = none ∧
    (args = true → run S (.ref NT.CssNth) p = none)

/-- After the simple selector that ends at `p`, a combinator, if there is one, ends at `q`
    (`CssCombinator`, `CssPseudoCombinator`, sec-style-sheet-syntax-selectors). -/
def CombinatorTo (S : Array Nat) (args : Bool) (p q : Nat) : Prop :=
  run S (.ref (comb args)) p = some q ∨ (run S (.ref (comb args)) p = none ∧ q = p)

/-- The complex selector is over at `p`, after a simple selector: neither a simple selector nor a combinator
    and a simple selector follow; the combinator, if there is one, ends at `q`
    (sec-style-sheet-syntax-selectors). -/
def Over (S : Array Nat) (args : Bool) (p q : Nat) : Prop :=
  run S (simpleE args) p = none ∧ CombinatorTo S args p q ∧ run S (simpleE args) q = none

/-- The name of the attribute selector at `p` ends at `j` (`CssAttributeSelector`,
    sec-style-sheet-syntax-selectors). -/
def AttrName (S : Array Nat) (p j : Nat) : Prop :=
  ∃ i, run S (.ref NT.OptionalWhiteSpace) (p + 1) = some i ∧ run S (.ref NT.CssIdentifier) i = some j

/-- The value of the attribute selector at `p` begins at `v`: after its name, a matcher and white space
    (`CssAttributeSelector`, sec-style-sheet-syntax-selectors). -/
def AttrValue (S : Array Nat) (p v : Nat) : Prop :=
  ∃ j k m, AttrName S p j ∧ S[j]? ≠ some 92 ∧ run S (.ref NT.OptionalWhiteSpace) j = some k ∧
    run S (.ref NT.CssAttributeSelectorMatcher) k = some m ∧ run S (.ref NT.OptionalWhiteSpace) m = some v

/-- An unquoted attribute value from `v` to `w` that is cut off by the end of the text, or by a `\` before
    it (sec-style-sheet-syntax-selectors, css.syntax.unexpected-eof). -/
def CutUnquoted (S : Array Nat) (v w : Nat) : Prop :=
  (S[v]? ≠ some 34 ∧ S[v]? ≠ some 39) ∧ (S.size ≤ w ∨ S[w]? = some 92)

/-- **What is read when a construct is read** (sec-style-sheet-syntax): `Reads S P p P' p'` if, while `P` is
    read at `p`, `P'` is read at `p'`. One constructor for each part of a production. -/
inductive Reads (S : Array Nat) : Place → Nat → Place → Nat → Prop
  /-- `Css` reads the items up to `e`; if the content does not end there, the next item is read. -/
  | item {p e} : run S (.ref NT.Css) p = some e → e < S.size → ¬ EndTag S e → Reads S .sheet p .item e
  | topAtRule {p} : S[p]? = some 64 → Reads S .item p .atRule p
  | topRule {p} : S[p]? ≠ some 64 → Reads S .item p .rule p
  /-- `@` and an identifier. -/
  | atName {p} : Reads S .atRule p .identifier (p + 1)
  /-- The prelude of an at-rule. -/
  | prelude {p j} : run S (.ref NT.CssIdentifier) (p + 1) = some j → Reads S .atRule p .value j
  | atBlock {p j k} : run S (.ref NT.CssIdentifier) (p + 1) = some j → run S (.ref NT.CssValue) j = some k →
      S[k]? = some 123 → Reads S .atRule p .block k
  | selectorList {p} : Reads S .rule p (.complex false) p
  | ruleBlock {p j} : run S (.ref NT.CssSelectorList) p = some j → Reads S .rule p .block j
  /-- `{` and a separator. -/
  | opened {p e} : run S (.ref NT.CssSeparator) (p + 1) = some e → Reads S .block p .rest e
  | blockItem {p} : S[p]? ≠ some 125 → ¬ CommentOpen S p → p < S.size → Reads S .rest p .blockItem p
  /-- An item of a block and a separator. -/
  | nextItem {p q e} : S[p]? ≠ some 125 → ¬ CommentOpen S p → run S (.ref NT.CssBlockItem) p = some q →
      run S (.ref NT.CssSeparator) q = some e → Reads S .rest p .rest e
  | nestedAtRule {p} : S[p]? = some 64 → Reads S .blockItem p .atRule p
  /-- The value from the start of the item, which decides whether it is a rule. -/
  | lookahead {p} : S[p]? ≠ some 64 → Reads S .blockItem p .value p
  | nestedRule {p k} : S[p]? ≠ some 64 → run S (.ref NT.CssValue) p = some k → S[k]? = some 123 →
      Reads S .blockItem p .rule p
  | declaration {p k} : S[p]? ≠ some 64 → run S (.ref NT.CssValue) p = some k → S[k]? ≠ some 123 →
      Reads S .blockItem p .declaration p
  | declValue {p v} : DeclValue S p v → Reads S .declaration p .value v
  | valueItem {p q} : run S (.ref NT.CssValueItem) p = some q → Reads S .value p .value q
  /-- A combinator with which the complex selector begins. -/
  | leading {a p s} : ¬ CommentOpen S p → run S (leadE a) p = some s → Reads S (.complex a) p (.lead a) s
  | compound {a p} : ¬ CommentOpen S p → run S (leadE a) p = none → p < S.size →
      Reads S (.complex a) p (.simple a) p
  | leadingNext {a p s} : run S (leadE a) p = some s → Reads S (.lead a) p (.lead a) s
  | leadingCompound {a p} : run S (leadE a) p = none → ¬ ListEnd S a p → p < S.size →
      Reads S (.lead a) p (.simple a) p
  | idName {a p} : S[p]? = some 35 → Reads S (.simple a) p .identifier (p + 1)
  | className {a p} : S[p]? = some 46 → Reads S (.simple a) p .identifier (p + 1)
  | pseudoElementName {a p} : S[p]? = some 58 → S[p + 1]? = some 58 →
      Reads S (.simple a) p .identifier (p + 2)
  | pseudoClassName {a p} : S[p]? = some 58 → S[p + 1]? ≠ some 58 →
      Reads S (.simple a) p .identifier (p + 1)
  | attrSelector {a p} : S[p]? = some 91 → Reads S (.simple a) p .attribute p
  | typeName {a p} : TypeRequired S a p → Reads S (.simple a) p .identifier p
  /-- The name after the namespace prefix `*|`. -/
  | anyNamespace {a p} : S[p]? = some 42 → S[p + 1]? = some 124 → S[p + 2]? ≠ some 42 →
      Reads S (.simple a) p .identifier (p + 2)
  /-- The name after a namespace prefix that is an identifier. -/
  | namespaced {a p k} : TypeRequired S a p → run S (.ref NT.CssIdentifier) p = some k → S[k]? = some 124 →
      S[k + 1]? ≠ some 42 → Reads S (.simple a) p .identifier (k + 1)
  | arguments {a p r} : PseudoName S p r → S[r]? = some 40 → Reads S (.simple a) p .arguments r
  | afterSimple {a p r} : run S (simpleE a) p = some r → ¬ (PseudoName S p r ∧ S[r]? = some 40) →
      Reads S (.simple a) p (.after a) r
  | nextSimple {a p r} : run S (simpleE a) p = some r → Reads S (.after a) p (.simple a) p
  | nextCompound {a p q r} : run S (simpleE a) p = none → run S (.ref (comb a)) p = some q →
      run S (simpleE a) q = some r → Reads S (.after a) p (.simple a) q
  /-- `,` and the next complex selector. -/
  | nextComplex {a p q m e} : Over S a p q → run S (.ref NT.CssSeparator) p = some m → S[m]? = some 44 →
      run S (.ref NT.CssSeparator) (m + 1) = some e → Reads S (.after a) p (.complex a) e
  /-- Neither `,` nor the end of the list follows: another compound selector is required. -/
  | compoundRequired {a p q m} : Over S a p q → run S (.ref NT.CssSeparator) p = some m →
      ¬ ListEnd S a m → ¬ CommentOpen S m → ¬ ListEnd S a q → q < S.size →
      Reads S (.after a) p (.simple a) q
  /-- `[`, white space and a name. -/
  | attrName {p i} : run S (.ref NT.OptionalWhiteSpace) (p + 1) = some i → Reads S .attribute p .identifier i
  | attrFlags {p j k} : AttrName S p j → S[j]? ≠ some 92 → run S (.ref NT.OptionalWhiteSpace) j = some k →
      run S (.ref NT.CssAttributeSelectorMatcher) k = none → Reads S .attribute p .flags k
  | attrValueFlags {p v w f} : AttrValue S p v → run S (.ref NT.CssAttributeSelectorValue) v = some w →
      ¬ CutUnquoted S v w → run S (.ref NT.OptionalWhiteSpace) w = some f → Reads S .attribute p .flags f
  | flag {p j} : clsStep S false [(65, 90), (97, 122)] p = some j → Reads S .flags p .flags j
  /-- `(`, a separator and a complex selector. -/
  | argumentList {p e} : run S (.ref NT.CssSeparator) (p + 1) = some e →
      Reads S .arguments p (.complex true) e

/-- **Where the reader of the content that begins at `c` comes to** (sec-style-sheet-syntax-errors: "reading
    from left to right as the productions of this clause do"). -/
inductive At (S : Array Nat) (c : Nat) : Place → Nat → Prop
  | start : At S c .sheet c
  | step {P p P' p'} : At S c P p → Reads S P p P' p' → At S c P' p'

/-! ## The reader takes the steps of `Reads` -/

section
variable {S : Array Nat}

theorem skip_of {n i j : Nat} (h : run S (.ref n) i = some j) : skip (rn S) n i = j := by
  simp [skip, h]

theorem commentOpen_iff {p : Nat} : openComment S (rn S) p = true ↔ CommentOpen S p := openComment_iff p

theorem optColon_iff {b d : Nat} : OptColon S b d ↔ d = if S[b]? = some 58 then b + 1 else b := by
  unfold OptColon; split <;> simp_all

theorem valueStart_iff {p d : Nat} : ValueStart S p d ↔
    d = if S[skip (rn S) 0 (skip (rn S) 140 p)]? = some 58 then skip (rn S) 0 (skip (rn S) 140 p) + 1
      else skip (rn S) 0 (skip (rn S) 140 p) := by
  unfold ValueStart
  constructor
  · rintro ⟨a, b, h1, h2, h3⟩
    rw [skip_of (n := 140) h1, skip_of (n := 0) h2]; exact optColon_iff.mp h3
  · intro h; exact ⟨_, _, prop_skip140 p, ws_skip _, optColon_iff.mpr h⟩

theorem pseudoName_iff {p r : Nat} : pseudoName S (rn S) p = some r ↔ PseudoName S p r := by
  unfold pseudoName PseudoName
  split
  · rename_i h; split <;> simp_all
  · rename_i h; simp [h]

theorem combTo_iff {a : Bool} {p q : Nat} : CombinatorTo S a p q ↔ q = skip (rn S) (comb a) p := by
  unfold CombinatorTo skip
  cases h : run S (.ref (comb a)) p <;> simp [h, eq_comm]

theorem over_iff {a : Bool} {p q : Nat} : Over S a p q ↔ simpleAt (rn S) a p = none ∧
    q = skip (rn S) (comb a) p ∧ simpleAt (rn S) a (skip (rn S) (comb a) p) = none := by
  unfold Over
  rw [combTo_iff, simple_eq, simple_eq]
  constructor
  · rintro ⟨h1, rfl, h2⟩; exact ⟨h1, rfl, h2⟩
  · rintro ⟨h1, rfl, h2⟩; exact ⟨h1, rfl, h2⟩

/-- What a construct begins with where the reader comes to it (sec-style-sheet-syntax). -/
theorem reads_pre {P P' : Place} {p p' : Nat} (h : Reads S P p P' p') : Pre S P' p' := by
  cases h <;> try trivial
  case opened h => exact sep_idem h
  case nextItem h => exact sep_idem h
  case ruleBlock h1 =>
    rw [show NT.CssSelectorList = 154 from rfl, r154] at h1
    obtain ⟨_, _, h3⟩ := Option.bind_eq_some_iff.mp h1
    obtain ⟨_, _, h4⟩ := Option.bind_eq_some_iff.mp h3
    obtain ⟨_, _, h5⟩ := Option.bind_eq_some_iff.mp h4
    obtain ⟨_, h6, h7⟩ := Option.map_eq_some_iff.mp h5
    subst h7
    exact (ch_some.mp h6).1

theorem at_pre {c : Nat} {P : Place} {p : Nat} (h : At S c P p) : Pre S P p := by
  cases h with
  | start => trivial
  | step _ h => exact reads_pre h

/-- A type selector is required where the simple selector is none of the others
    (sec-style-sheet-syntax-selectors). -/
theorem typeRequired_simple {a : Bool} {p : Nat} (h : TypeRequired S a p) :
    simpleAt (rn S) a p = run S (.ref 162) p := by
  obtain ⟨h1, h2, h3⟩ := h
  have hc : ∀ c ∈ [38, 42, 35, 46, 58, 91], ch S c p = none := fun c hc => ch_none.mpr (h1 c hc)
  have hl : litStep S [58, 58] false p = none := by
    cases hl : litStep S [58, 58] false p with
    | none => rfl
    | some j => exact absurd (lit2_some.mp hl).1 (h1 58 (by decide))
  have h2 : run S (.ref 168) p = none := h2
  have hs : run S (.ref 159) p = run S (.ref 162) p := by
    rw [r159, r160, r161, r164, r165, r166, r167, r169, h2, hl, hc 38 (by decide), hc 42 (by decide),
      hc 35 (by decide), hc 46 (by decide), hc 58 (by decide), hc 91 (by decide)]
    simp
  cases a
  · simp [simpleAt, hs]
  · have h3 : run S (.ref 176) p = none := h3 rfl
    simp [simpleAt, hs, h3]

/-- **Every step of the reader is a step of `Reads`** (sec-style-sheet-syntax-errors). -/
theorem next_reads {P P' : Place} {p p' : Nat} (h : next S (rn S) P p = .go P' p') :
    Reads S P p P' p' := by
  have av : ∀ {v}, afterValue S (rn S) v = .go P' p' → P' = .value ∧ p' = v := by
    intro v h
    unfold afterValue at h
    split at h
    · cases h; exact ⟨rfl, rfl⟩
    · split at h <;> cases h
  cases P <;> rw [next] at h
  case sheet =>
    split at h
    · rename_i e he
      split at h <;> cases h
      rename_i h1
      simp only [not_or, Nat.not_le] at h1
      exact .item he h1.1 h1.2
    · cases h
  case item =>
    split at h <;> cases h
    · rename_i h1; exact .topAtRule h1
    · rename_i h1; exact .topRule h1
  case atRule =>
    split at h
    · cases h; exact .atName
    · rename_i j hj
      split at h
      · cases h; exact .prelude hj
      · rename_i k hk
        split at h
        · rename_i h1; cases h; exact .atBlock hj hk h1
        · split at h <;> cases h
  case rule =>
    split at h
    · cases h; exact .selectorList
    · rename_i j hj; cases h; exact .ruleBlock hj
  case block => cases h; exact .opened (sep_skip _)
  case rest =>
    split at h
    · cases h
    · rename_i h1
      split at h
      · cases h
      · rename_i h2
        rw [commentOpen_iff] at h2
        split at h
        · cases h
        · rename_i h3
          split at h
          · cases h; exact .blockItem h1 h2 (by omega)
          · rename_i q hq; cases h; exact .nextItem h1 h2 hq (sep_skip _)
  case blockItem =>
    split at h
    · rename_i h1; cases h; exact .nestedAtRule h1
    · rename_i h1
      split at h
      · cases h; exact .lookahead h1
      · rename_i k hk
        split at h <;> cases h
        · rename_i h2; exact .nestedRule h1 hk h2
        · rename_i h2; exact .declaration h1 hk h2
  case declaration =>
    simp only at h
    have hv := (valueStart_iff (S := S) (p := p)).mpr rfl
    generalize (if S[skip (rn S) 0 (skip (rn S) 140 p)]? = some 58 then skip (rn S) 0 (skip (rn S) 140 p) + 1
      else skip (rn S) 0 (skip (rn S) 140 p)) = d at h hv
    split at h
    · rename_i h1
      obtain ⟨rfl, rfl⟩ := av h
      exact .declValue (.inl ⟨h1, hv⟩)
    · rename_i h1
      split at h
      · cases h
      · rename_i h2
        obtain ⟨rfl, rfl⟩ := av h
        exact .declValue (.inr ⟨h1, d, hv, sep_skip _, h2⟩)
  case value =>
    split at h
    · rename_i q hq; cases h; exact .valueItem hq
    · split at h
      · cases h
      · split at h <;> cases h
  case complex a =>
    split at h
    · cases h
    · rename_i h1
      rw [commentOpen_iff] at h1
      split at h
      · rename_i s hs; cases h; exact .leading h1 (by rw [lead_eq]; exact hs)
      · rename_i hs
        split at h <;> cases h
        exact .compound h1 (by rw [lead_eq]; exact hs) (by omega)
  case lead a =>
    split at h
    · rename_i s hs; cases h; exact .leadingNext (by rw [lead_eq]; exact hs)
    · rename_i hs
      split at h
      · cases h
      · rename_i h1
        split at h <;> cases h
        exact .leadingCompound (by rw [lead_eq]; exact hs) h1 (by omega)
  case simple a =>
    split at h
    · rename_i r hr
      split at h
      · rename_i h1; cases h; exact .arguments (pseudoName_iff.mp h1.1) h1.2
      · rename_i h1; cases h
        exact .afterSimple (by rw [simple_eq]; exact hr) (by rw [← pseudoName_iff]; exact h1)
    · rename_i h0
      have h0' : run S (.ref 159) p = none ∧ (a = true → run S (.ref 176) p = none) := by
        cases a <;> simp [simpleAt] at h0
        · exact ⟨h0, by simp⟩
        · exact ⟨h0.2, fun _ => h0.1⟩
      obtain ⟨h159, hnth⟩ := h0'
      rw [r159] at h159
      simp only [Option.or_eq_none_iff] at h159
      obtain ⟨h38, h42, -, -, -, -, -, hpc, hid⟩ := h159
      split at h
      · rename_i h1
        cases h
        rw [r161, ch_eq h1, Option.bind_some, r163] at h42
        cases h2 : ch S 124 (p + 1) with
        | none => simp [h2] at h42
        | some j =>
          have h3 := ch_some.mp h2
          obtain ⟨h3, rfl⟩ := h3
          rw [h2] at h42
          simp only [Option.bind_some, Option.or_eq_none_iff] at h42
          exact .anyNamespace h1 h3 (ch_none.mp h42.1.1)
      · rename_i h1
        split at h
        · rename_i h2
          cases h
          rcases h2 with h2 | h2
          · exact .idName h2
          · exact .className h2
        · rename_i h2
          split at h
          · rename_i h3
            cases h
            split
            · rename_i h4; exact .pseudoElementName h3 h4
            · rename_i h4; exact .pseudoClassName h3 h4
          · rename_i h3
            split at h
            · rename_i h4; cases h; exact .attrSelector h4
            · rename_i h4
              have ht : TypeRequired S a p := by
                refine ⟨fun c hc => ?_, hpc, hnth⟩
                rw [r160, ch_none] at h38
                simp only [not_or] at h2
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
                rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
                · exact h38
                · exact h1
                · exact h2.1
                · exact h2.2
                · exact h3
                · exact h4
              split at h
              · cases h; exact .typeName ht
              · rename_i k hk
                cases h
                have hk' : run S (.ref 178) p = some k := hk
                rw [r162, hk', Option.bind_some, r163] at hid
                cases h2 : ch S 124 k with
                | none => simp [h2] at hid
                | some j =>
                  obtain ⟨h3, rfl⟩ := ch_some.mp h2
                  rw [h2] at hid
                  simp only [Option.bind_some, Option.or_eq_none_iff] at hid
                  exact .namespaced ht hk h3 (ch_none.mp hid.1.1)
  case after a =>
    simp only at h
    split at h
    · rename_i h1
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp h1
      cases h; exact .nextSimple (r := r) (by rw [simple_eq]; exact hr)
    · rename_i h1
      have h1 : simpleAt (rn S) a p = none := by simpa using h1
      split at h
      · rename_i h2
        obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp h2
        cases h
        refine .nextCompound (r := r) (by rw [simple_eq]; exact h1) ?_ (by rw [simple_eq]; exact hr)
        cases hc : rn S (comb a) p with
        | none => simp [skip, hc, h1] at h2
        | some q => simp [skip, hc]
      · rename_i h2
        have h2 : simpleAt (rn S) a (skip (rn S) (comb a) p) = none := by simpa using h2
        have ho : Over S a p (skip (rn S) (comb a) p) := over_iff.mpr ⟨h1, rfl, h2⟩
        split at h
        · rename_i h3; cases h; exact .nextComplex ho (sep_skip _) h3 (sep_skip _)
        · rename_i h3
          split at h
          · cases h
          · rename_i h4
            split at h
            · cases h
            · rename_i h5
              rw [commentOpen_iff] at h5
              split at h
              · cases h
              · rename_i h6
                split at h <;> cases h
                exact .compoundRequired ho (sep_skip _) (fun h => h.elim h3 h4) h5 h6 (by omega)
  case «attribute» =>
    simp only at h
    split at h
    · cases h; exact .attrName (ws_skip _)
    · rename_i j hj
      have hn : AttrName S p j := ⟨_, ws_skip _, hj⟩
      split at h
      · cases h
      · rename_i h1
        split at h
        · rename_i hm; cases h; exact .attrFlags hn h1 (ws_skip _) hm
        · rename_i m hm
          split at h
          · cases h
          · rename_i w hw
            split at h <;> cases h
            rename_i h2
            exact .attrValueFlags ⟨j, _, m, hn, h1, ws_skip _, hm, ws_skip _⟩ hw h2 (ws_skip _)
  case flags =>
    split at h
    · rename_i h1
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp h1
      obtain ⟨_, _, _, rfl⟩ := cls_some.mp hj
      cases h; exact .flag hj
    · simp only at h
      split at h
      · cases h
      · split at h <;> cases h
  case arguments => cases h; exact .argumentList (sep_skip _)
  case identifier =>
    split at h
    · cases h
    · split at h <;> cases h

/-- A selector that begins with one of these code points is read by one production only
    (`CssSimpleSelector`, sec-style-sheet-syntax-selectors). -/
theorem simpleAt_only {a : Bool} {p c : Nat} (h : S[p]? = some c) (hc : c ∈ [35, 42, 46, 58, 91])
    (h' : (c = 35 → run S (.ref 178) (p + 1) = none) ∧ (c = 46 → run S (.ref 178) (p + 1) = none) ∧
      (c = 42 → run S (.ref 161) p = none) ∧ (c = 91 → run S (.ref 169) p = none) ∧
      (c = 58 → run S (.ref 178) (if S[p + 1]? = some 58 then p + 2 else p + 1) = none)) :
    simpleAt (rn S) a p = none := by
  obtain ⟨g35, g46, g42, g91, g58⟩ := h'
  have hst : run S (.star (.cls false [(48, 57)])) p = some p := by
    rw [run_star (by decide +kernel), run_cls]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp [clsStep, h, inRanges]
  have hn : run S (.ref 176) p = none := by
    rw [r176]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;>
      simp [run_cls, clsStep, h, inRanges, litStep, litAt, hst, lowerAscii]
  have hid : run S (.ref 178) p = none := ident_none h (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide)
  have hs : run S (.ref 159) p = none := by
    rw [r159, r160, r164, r165, r168, r162, hid]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · rw [r161, r166, r167, r169]
      simp [ch, h, litStep, litAt, clsStep, inRanges, run_cls, g35 rfl]
    · rw [r166, r167, r169, g42 rfl]
      simp [ch, h, litStep, litAt, clsStep, inRanges, run_cls]
    · rw [r161, r166, r167, r169]
      simp [ch, h, litStep, litAt, clsStep, inRanges, run_cls, g46 rfl]
    · have g := g58 rfl
      rw [r161, r166, r167, r169]
      have h58 : run S (.ref 178) (p + 1) = none := by
        split at g
        · rename_i h2; exact ident_none h2 (by decide)
        · exact g
      have hl : ((litStep S [58, 58] false p).bind fun i => run S (.ref 178) i) = none := by
        cases hl : litStep S [58, 58] false p with
        | none => rfl
        | some j =>
          obtain ⟨_, h2, rfl⟩ := lit2_some.mp hl
          rw [ite_eq_left h2] at g; exact g
      have hl' : ((litStep S [58, 58] false p).bind fun i => (run S (.ref 178) i).bind fun i =>
          (run S (.ref 172) i).or (some i)) = none := by
        rw [← Option.bind_assoc, hl]; rfl
      rw [hl']
      simp [ch, h, clsStep, inRanges, run_cls, h58]
    · rw [r161, r166, r167, g91 rfl]
      simp [ch, h, litStep, litAt, clsStep, inRanges, run_cls]
  cases a <;> simp [simpleAt, hn, hs]

theorem afterValue_go {v : Nat} (h : run S (.ref 142) v = none) : afterValue S (rn S) v = .go .value v := by
  simp [afterValue, h]

/-- **The reader takes every step of `Reads` to a construct that cannot be read**
    (sec-style-sheet-syntax-errors). -/
theorem reads_next {P P' : Place} {p p' : Nat} (h : Reads S P p P' p') (hf : Fails S P' p') :
    next S (rn S) P p = .go P' p' := by
  cases h with
  | item h1 h2 h3 =>
    have h1 : rn S 130 p = some p' := h1
    rw [next, h1]
    simp only
    rw [ite_eq_right (by rintro (h | h); omega; exact h3 h)]
  | topAtRule h => rw [next, ite_eq_left h]
  | topRule h => rw [next, ite_eq_right h]
  | atName =>
    have hf : rn S 178 (p + 1) = none := hf
    rw [next, hf]
  | prelude h1 =>
    have h1 : rn S 178 (p + 1) = some p' := h1
    have hf : rn S 142 p' = none := hf
    rw [next, h1]; simp only [hf]
  | atBlock h1 h2 h3 =>
    rename_i j
    have h1 : rn S 178 (p + 1) = some j := h1
    have h2 : rn S 142 j = some p' := h2
    rw [next, h1]; simp only [h2, h3, ite_true]
  | selectorList =>
    have hf : rn S 154 p = none := (list_none p).mpr hf
    rw [next, hf]
  | ruleBlock h1 =>
    have h1 : rn S 154 p = some p' := h1
    rw [next, h1]
  | opened h1 => rw [next, skip_of (n := 133) h1]
  | blockItem h1 h2 h3 =>
    have hf : rn S 138 p = none := hf
    rw [next, ite_eq_right h1, ite_eq_right (by rw [commentOpen_iff]; exact h2), ite_eq_right (by omega), hf]
  | nextItem h1 h2 h3 h4 =>
    rename_i q
    have h3 : rn S 138 p = some q := h3
    rw [next, ite_eq_right h1, ite_eq_right (by rw [commentOpen_iff]; exact h2),
      ite_eq_right (by have := (fwd h3 (by decide)).2; omega), h3]
    simp only [skip_of (n := 133) h4]
  | nestedAtRule h => rw [next, ite_eq_left h]
  | lookahead h =>
    have hf : rn S 142 p = none := hf
    rw [next, ite_eq_right h, hf]
  | nestedRule h1 h2 h3 =>
    rename_i k
    have h2 : rn S 142 p = some k := h2
    rw [next, ite_eq_right h1, h2]; simp only [h3, ite_true]
  | declaration h1 h2 h3 =>
    rename_i k
    have h2 : rn S 142 p = some k := h2
    rw [next, ite_eq_right h1, h2]; simp only [h3, ite_false]
  | declValue h1 =>
    rw [next]
    simp only
    rcases h1 with ⟨h1, h2⟩ | ⟨h1, d, h2, h3, h4⟩
    · unfold Custom at h1
      rw [ite_eq_left h1, ← valueStart_iff.mp h2]; exact afterValue_go hf
    · unfold Custom at h1
      unfold EndsValue at h4
      rw [ite_eq_right h1, ← valueStart_iff.mp h2, skip_of (n := 133) h3, ite_eq_right h4]; exact afterValue_go hf
  | valueItem h1 =>
    have h1 : rn S 143 p = some p' := h1
    rw [next, h1]
  | leading h1 h2 =>
    rw [lead_eq] at h2
    rw [next, ite_eq_right (by rw [commentOpen_iff]; exact h1), h2]
  | compound h1 h2 h3 =>
    rw [lead_eq] at h2
    rw [next, ite_eq_right (by rw [commentOpen_iff]; exact h1), h2]
    simp only
    rw [ite_eq_right (by omega)]
  | leadingNext h2 => rw [lead_eq] at h2; rw [next, h2]
  | leadingCompound h2 h1 h3 =>
    rw [lead_eq] at h2
    unfold ListEnd at h1
    rw [next, h2]
    simp only
    rw [ite_eq_right h1, ite_eq_right (by omega)]
  | idName h =>
    have hf : run S (.ref 178) (p + 1) = none := hf
    rw [next, simpleAt_only h (by decide) (by simp [hf])]
    simp [h]
  | className h =>
    have hf : run S (.ref 178) (p + 1) = none := hf
    rw [next, simpleAt_only h (by decide) (by simp [hf])]
    simp [h]
  | pseudoElementName h h2 =>
    have hf : run S (.ref 178) (p + 2) = none := hf
    rw [next, simpleAt_only h (by decide) (by simp [hf, h2])]
    simp [h, h2]
  | pseudoClassName h h2 =>
    have hf : run S (.ref 178) (p + 1) = none := hf
    rw [next, simpleAt_only h (by decide) (by simp [hf, h2])]
    simp [h, h2]
  | attrSelector h =>
    have hf : run S (.ref 169) p = none := hf
    rw [next, simpleAt_only h (by decide) (by simp [hf])]
    simp [h]
  | typeName h =>
    have hf : run S (.ref 178) p = none := hf
    have hc := h.1
    rw [next, typeRequired_simple h, r162, hf]
    simp [hc 42 (by decide), hc 35 (by decide), hc 46 (by decide), hc 58 (by decide), hc 91 (by decide), hf]
  | anyNamespace h h2 h3 =>
    have hf : run S (.ref 178) (p + 2) = none := hf
    have h4 : run S (.ref 161) p = none := by
      rw [r161, ch_eq h, Option.bind_some, r163, ch_eq h2]
      simp [ch_none.mpr h3, hf]
    rw [next, simpleAt_only h (by decide) (by simp [h4])]
    simp [h]
  | namespaced h h1 h2 h3 =>
    rename_i k
    have hf : run S (.ref 178) (k + 1) = none := hf
    have h1 : run S (.ref 178) p = some k := h1
    have hc := h.1
    have h4 : run S (.ref 162) p = none := by
      rw [r162, h1, Option.bind_some, r163, ch_eq h2]
      simp [ch_none.mpr h3, hf]
    rw [next, typeRequired_simple h, h4]
    simp [hc 42 (by decide), hc 35 (by decide), hc 46 (by decide), hc 58 (by decide), hc 91 (by decide), h1]
  | arguments h h1 =>
    have hf : run S (.ref 172) p' = none := hf
    have h2 := pseudo_simple (a := by assumption) (pseudoName_iff.mpr h)
    rw [hf] at h2
    rw [next, h2]
    simp [pseudoName_iff.mpr h, h1]
  | afterSimple h h1 =>
    rw [simple_eq] at h
    rw [next, h]
    simp only
    rw [ite_eq_right (by rw [pseudoName_iff]; exact h1)]
  | nextSimple h =>
    rw [simple_eq] at h
    rw [next]; simp [h]
  | nextCompound h h1 h2 =>
    rw [simple_eq] at h h2
    rw [next]; simp [h, skip_of h1, h2]
  | nextComplex h h1 h2 h3 =>
    obtain ⟨g1, _, g2⟩ := over_iff.mp h
    rw [next]
    simp only [g1, g2, Option.isSome_none, Bool.false_eq_true, ite_false, skip_of (n := 133) h1, h2, ite_true,
      skip_of (n := 133) h3]
  | compoundRequired h h1 h2 h3 h4 h5 =>
    obtain ⟨g1, g3, g2⟩ := over_iff.mp h
    rw [next]
    have h2a : S[_]? ≠ some 44 := fun h => h2 (.inl h)
    have h2b : S[_]? ≠ some (term _) := fun h => h2 (.inr h)
    have h3 : ¬ openComment S (rn S) _ = true := fun h => h3 (commentOpen_iff.mp h)
    unfold ListEnd at h4
    simp only [g1, ← g3, Option.isSome_none, Bool.false_eq_true, ite_false, skip_of (n := 133) h1, h2a, h2b, h3]
    rw [← g3] at g2
    simp only [g2, Option.isSome_none, Bool.false_eq_true, ite_false]
    rw [ite_eq_right h4, ite_eq_right (by omega)]
  | attrName h =>
    have hf : rn S 178 p' = none := hf
    rw [next]
    simp only [skip_of (n := 0) h, hf]
  | attrFlags h h1 h2 h3 =>
    rename_i j
    obtain ⟨i, h4, h5⟩ := h
    have h5 : rn S 178 i = some j := h5
    have h3 : rn S 170 p' = none := h3
    rw [next]
    simp only [skip_of (n := 0) h4, h5, h1, ite_false, skip_of (n := 0) h2, h3]
  | attrValueFlags h h1 h2 h3 =>
    rename_i v w
    obtain ⟨j, k, m, ⟨i, h4, h5⟩, h6, h7, h8, h9⟩ := h
    have h5 : rn S 178 i = some j := h5
    have h8 : rn S 170 k = some m := h8
    have h1 : rn S 171 v = some w := h1
    unfold CutUnquoted at h2
    rw [next]
    simp only [skip_of (n := 0) h4, h5, h6, ite_false, skip_of (n := 0) h7, h8, skip_of (n := 0) h9, h1]
    rw [ite_eq_right h2, skip_of (n := 0) h3]
  | flag h =>
    obtain ⟨_, _, _, h1⟩ := cls_some.mp h
    rw [next, h]; simp [h1]
  | argumentList h => rw [next, skip_of (n := 133) h]

/-- **A construct that cannot be read, where the reader comes to it, is where the content stops**
    (sec-style-sheet-syntax-errors). -/
theorem at_stop {c : Nat} {P : Place} {p : Nat} (h : At S c P p) (hf : Fails S P p) :
    Fails S .sheet c ∧ stopAt S .sheet c = stopAt S P p := by
  induction h with
  | start => exact ⟨hf, rfl⟩
  | step h1 h2 ih =>
    have hn := reads_next h2 hf
    have ha := next_agrees _ _ (at_pre h1)
    rw [hn] at ha
    obtain ⟨g1, g2⟩ := ih (ha.1.mpr hf)
    refine ⟨g1, g2.trans ?_⟩
    rw [stopAt_eq, hn]

/-- The reader stops at a place that it comes to (sec-style-sheet-syntax-errors). -/
theorem stop_at {c : Nat} {r : Reason} {q : Nat} : ∀ (n : Nat) (P : Place) (p : Nat), bound S P p = n →
    At S c P p → stopAt S P p = some (r, q) → ∃ P' p', At S c P' p' ∧ next S (rn S) P' p' = .stop r q := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro P p hn ha h
    rw [stopAt_eq] at h
    cases hs : next S (rn S) P p with
    | ok => rw [hs] at h; cases h
    | stop r' q' => rw [hs] at h; cases h; exact ⟨P, p, ha, hs⟩
    | go P' p' =>
      rw [hs] at h
      exact ih _ (hn ▸ next_lt hs) P' p' rfl (.step ha (next_reads hs)) h

/-- **The reader stops exactly at a place that it comes to and where one step stops**
    (sec-style-sheet-syntax-errors). -/
theorem cssStop_iff (c : Nat) (r : Reason) (q : Nat) : cssStop S c = some (r, q) ↔
    ∃ P p, At S c P p ∧ next S (rn S) P p = .stop r q := by
  rw [cssStop_eq]
  constructor
  · exact stop_at _ .sheet c rfl .start
  · rintro ⟨P, p, ha, hs⟩
    have hf := next_agrees P p (at_pre ha)
    rw [hs] at hf
    rw [(at_stop ha hf).2, stopAt_eq, hs]

/-- **The reader finds a reason exactly when `Css` does not read the content** up to `</style` or up to the
    end of the text (css.syntax.accept), for every text and every position of the content. -/
theorem cssStop_none_iff (c : Nat) : cssStop S c = none ↔
    ∃ e, run S (.ref NT.Css) c = some e ∧ (S.size ≤ e ∨ EndTag S e) := by
  rw [cssStop_eq, stopAt_none_iff _ .sheet c rfl trivial]
  obtain ⟨e, he⟩ : ∃ e, run S (.ref 130) c = some e := by
    rw [r130]
    obtain ⟨q, hq⟩ := topSep_some (S := S) c
    rw [hq]; exact star_some (by decide +kernel) q
  have he : run S (.ref NT.Css) c = some e := he
  constructor
  · intro h
    refine ⟨e, he, ?_⟩
    rcases Nat.lt_or_ge e S.size with h1 | h1
    · exact .inr (Classical.byContradiction fun h2 => h ⟨e, he, h1, h2⟩)
    · exact .inl h1
  · rintro ⟨e', h1, h2⟩ ⟨e'', h3, h4, h5⟩
    rw [h1] at h3; cases h3
    exact h2.elim (by omega) h5

end

end SvelteSyntax.Pkg17Styling02
