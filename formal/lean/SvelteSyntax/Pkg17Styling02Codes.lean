/-
  Annex D.4 (SvelteSyntax), work package 17-styling-02: the codes of the syntax errors of a style sheet
  (sec-style-sheet-syntax-errors), for every text and every position `c` at which the content of a `style`
  element begins.

  The theorems are about `cssCode`, which `svelte-model css-code` runs. `At S c P p` (`Pkg17Styling02Places`)
  says that the construct `P` is read at `p` when the content is read from left to right as the
  productions of the clause do. Each requirement is an equivalence: the code is the one of the requirement
  exactly when the reader comes to a place at which its condition holds. So the conditions of two
  requirements with different codes exclude each other, whatever their order.

  - css.syntax.expected-identifier: `expected_identifier`, `identifier_place_iff`, `identifier_digit`,
    `empty_selector`, `compound_inside`, `identifier_at_end`;
  - css.syntax.trailing-combinator: `trailing_combinator`, `lead_place`;
  - css.syntax.empty-declaration: `empty_declaration`;
  - css.syntax.expected-token-eof: `expected_token_eof`, `expected_token`;
  - css.syntax.unexpected-eof: `unexpected_eof`, `compound_at_end`, `backslash_last`;
  - css.syntax.expected-token: `expected_token_missing`, `expected_token`, `closing_only_at_end`.
-/
import SvelteSyntax.Pkg17Styling02Places
import SvelteSyntax.Pkg17Styling01Values

namespace SvelteSyntax.Pkg17Styling02

open SvelteSyntax SvelteCore Generated Pkg00Front01 Pkg17Styling01

set_option linter.unusedSimpArgs false

/-- **Where and why the content stops** (sec-style-sheet-syntax-errors): one constructor for each case of the
    requirements of the clause. -/
inductive Stops (S : Array Nat) (c : Nat) : Reason → Nat → Prop
  /-- An identifier is required and none is there. -/
  | identifier {p} : At S c .identifier p → run S (.ref NT.CssIdentifier) p = none → S[p]? ≠ some 92 →
      Stops S c .identifier p
  /-- `,` or the end of the list follows a combinator with which the complex selector begins. -/
  | trailingLead {a p} : At S c (.lead a) p → run S (leadE a) p = none → ListEnd S a p → Stops S c .trailing p
  /-- `,` or the end of the list follows a combinator after a compound selector. -/
  | trailing {a p q m} : At S c (.after a) p → Over S a p q → run S (.ref NT.CssSeparator) p = some m →
      ¬ ListEnd S a m → ¬ CommentOpen S m → ListEnd S a q → Stops S c .trailing q
  /-- Only white space and comments are between the start of the value and its end. -/
  | emptyDeclaration {p d m} : At S c .declaration p → ¬ Custom S p → ValueStart S p d →
      run S (.ref NT.CssSeparator) d = some m → EndsValue S m → Stops S c .emptyDeclaration m
  | commentRest {p} : At S c .rest p → CommentOpen S p → Stops S c .comment p
  | commentValue {p} : At S c .value p → CommentOpen S p → Stops S c .comment p
  | commentComplex {a p} : At S c (.complex a) p → CommentOpen S p → Stops S c .comment p
  | commentAfter {a p q m} : At S c (.after a) p → Over S a p q → run S (.ref NT.CssSeparator) p = some m →
      CommentOpen S m → Stops S c .comment m
  | brace {p} : At S c .rest p → S.size ≤ p → Stops S c .brace p
  | endedValue {p} : At S c .value p → run S (.ref NT.CssValueItem) p = none → ¬ EndsValue S p →
      ¬ CommentOpen S p → Stops S c .ended p
  | endedComplex {a p} : At S c (.complex a) p → S.size ≤ p → Stops S c .ended p
  | endedLead {a p} : At S c (.lead a) p → S.size ≤ p → Stops S c .ended p
  | endedAfter {a p q m} : At S c (.after a) p → Over S a p q → run S (.ref NT.CssSeparator) p = some m →
      ¬ ListEnd S a m → ¬ CommentOpen S m → S.size ≤ q → Stops S c .ended q
  | endedName {p j} : At S c .attribute p → AttrName S p j → S[j]? = some 92 → Stops S c .ended j
  | endedQuoted {p v} : At S c .attribute p → AttrValue S p v →
      run S (.ref NT.CssAttributeSelectorValue) v = none → Stops S c .ended v
  | endedUnquoted {p v w} : At S c .attribute p → AttrValue S p v →
      run S (.ref NT.CssAttributeSelectorValue) v = some w → CutUnquoted S v w → Stops S c .ended w
  | endedEscape {p} : At S c .identifier p → run S (.ref NT.CssIdentifier) p = none → S[p]? = some 92 →
      Stops S c .ended p
  | semicolonAt {p j k} : At S c .atRule p → run S (.ref NT.CssIdentifier) (p + 1) = some j →
      run S (.ref NT.CssValue) j = some k → S[k]? = some 125 → Stops S c .semicolon k
  | semicolonDecl {p v k} : At S c .declaration p → DeclValue S p v → run S (.ref NT.CssValue) v = some k →
      S[k]? = some 123 → Stops S c .semicolon k
  | bracketEnd {p e} : At S c .flags p → clsStep S false [(65, 90), (97, 122)] p = none →
      run S (.ref NT.OptionalWhiteSpace) p = some e → S.size ≤ e → Stops S c .bracketEnd e
  | bracket {p e} : At S c .flags p → clsStep S false [(65, 90), (97, 122)] p = none →
      run S (.ref NT.OptionalWhiteSpace) p = some e → e < S.size → S[e]? ≠ some 93 → Stops S c .bracket e

section
variable {S : Array Nat} {c : Nat}

theorem at_end_none {p : Nat} (h : S.size ≤ p) : S[p]? = none := Array.getElem?_eq_none h

theorem not_commentOpen_end {p : Nat} (h : S.size ≤ p) : ¬ CommentOpen S p := fun h' => by
  have := litAt_first h'.1; rw [at_end_none h] at this; cases this

theorem not_listEnd_end {a : Bool} {p : Nat} (h : S.size ≤ p) : ¬ ListEnd S a p := by
  unfold ListEnd; rw [at_end_none h]; simp

theorem commentOpen_not_listEnd {a : Bool} {p : Nat} (h : CommentOpen S p) : ¬ ListEnd S a p := by
  unfold ListEnd; rw [litAt_first h.1]; cases a <;> simp [term]

theorem listEnd_lead {a : Bool} {p : Nat} (h : ListEnd S a p) : run S (leadE a) p = none := by
  rw [lead_eq]
  rcases h with h | h
  · exact leadAt_none h (by decide)
  · exact leadAt_none h (by cases a <;> decide)

theorem listEnd_simple {a : Bool} {p : Nat} (h : ListEnd S a p) : run S (simpleE a) p = none := by
  rw [simple_eq]
  rcases h with h | h
  · exact simpleAt_none h (by decide)
  · exact simpleAt_none h (by cases a <;> decide)

theorem lead_end {a : Bool} {p : Nat} (h : S.size ≤ p) : leadAt (rn S) a p = none := by
  cases hs : leadAt (rn S) a p with
  | none => rfl
  | some j => have := (leadAt_fwd hs).2; omega

/-- **The reader stops at `q` for the reason `r` exactly when `Stops` holds**
    (sec-style-sheet-syntax-errors), for every text. -/
theorem cssStop_stops (r : Reason) (q : Nat) : cssStop S c = some (r, q) ↔ Stops S c r q := by
  rw [cssStop_iff]
  constructor
  · rintro ⟨P, p, ha, h⟩
    cases P <;> rw [next] at h
    case sheet => split at h; split at h <;> cases h; cases h
    case item => split at h <;> cases h
    case atRule =>
      split at h
      · cases h
      · rename_i j hj
        split at h
        · cases h
        · rename_i k hk
          split at h
          · cases h
          · rename_i h1
            split at h <;> cases h
            rename_i h2
            refine .semicolonAt ha hj hk ?_
            rcases value_end hk with h3 | h3 | h3
            · exact absurd h3 h2
            · exact absurd h3 h1
            · exact h3
    case rule => split at h <;> cases h
    case block => cases h
    case rest =>
      split at h
      · cases h
      · split at h
        · rename_i h1; cases h; exact .commentRest ha (commentOpen_iff.mp h1)
        · split at h
          · rename_i h1; cases h; exact .brace ha h1
          · split at h <;> cases h
    case blockItem =>
      split at h
      · cases h
      · split at h
        · cases h
        · split at h <;> cases h
    case declaration =>
      simp only at h
      have hv := (valueStart_iff (S := S) (p := p)).mpr rfl
      generalize (if S[skip (rn S) 0 (skip (rn S) 140 p)]? = some 58 then
        skip (rn S) 0 (skip (rn S) 140 p) + 1 else skip (rn S) 0 (skip (rn S) 140 p)) = d at h hv
      have av : ∀ {v}, DeclValue S p v → afterValue S (rn S) v = .stop r q → Stops S c r q := by
        intro v hd h
        unfold afterValue at h
        split at h
        · cases h
        · rename_i k hk
          split at h <;> cases h
          rename_i h1; exact .semicolonDecl ha hd hk h1
      split at h
      · rename_i h1; exact av (.inl ⟨h1, hv⟩) h
      · rename_i h1
        split at h
        · rename_i h2; cases h; exact .emptyDeclaration ha h1 hv (sep_skip _) h2
        · rename_i h2; exact av (.inr ⟨h1, d, hv, sep_skip _, h2⟩) h
    case value =>
      split at h
      · cases h
      · rename_i h0
        split at h
        · cases h
        · rename_i h1
          split at h <;> cases h
          · rename_i h2; exact .commentValue ha (commentOpen_iff.mp h2)
          · rename_i h2; exact .endedValue ha h0 h1 (fun h => h2 (commentOpen_iff.mpr h))
    case complex a =>
      split at h
      · rename_i h1; cases h; exact .commentComplex ha (commentOpen_iff.mp h1)
      · split at h
        · cases h
        · split at h <;> cases h
          rename_i h2; exact .endedComplex ha h2
    case lead a =>
      split at h
      · cases h
      · rename_i h0
        split at h
        · rename_i h1; cases h; exact .trailingLead ha (by rw [lead_eq]; exact h0) h1
        · split at h <;> cases h
          rename_i h2; exact .endedLead ha h2
    case simple a =>
      split at h
      · split at h <;> cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · split at h
              · cases h
              · split at h <;> cases h
    case after a =>
      simp only at h
      split at h
      · cases h
      · rename_i h1
        have h1 : simpleAt (rn S) a p = none := by simpa using h1
        split at h
        · cases h
        · rename_i h2
          have h2 : simpleAt (rn S) a (skip (rn S) (comb a) p) = none := by simpa using h2
          have ho : Over S a p (skip (rn S) (comb a) p) := over_iff.mpr ⟨h1, rfl, h2⟩
          split at h
          · cases h
          · rename_i h3
            split at h
            · cases h
            · rename_i h4
              have hl : ¬ ListEnd S a (skip (rn S) 133 p) := fun h => h.elim h3 h4
              split at h
              · rename_i h5; cases h; exact .commentAfter ha ho (sep_skip _) (commentOpen_iff.mp h5)
              · rename_i h5
                have h5 := fun h => h5 (commentOpen_iff.mpr h)
                split at h
                · rename_i h6; cases h; exact .trailing ha ho (sep_skip _) hl h5 h6
                · split at h <;> cases h
                  rename_i h7; exact .endedAfter ha ho (sep_skip _) hl h5 h7
    case «attribute» =>
      simp only at h
      split at h
      · cases h
      · rename_i j hj
        have hn : AttrName S p j := ⟨_, ws_skip _, hj⟩
        split at h
        · rename_i h1; cases h; exact .endedName ha hn h1
        · rename_i h1
          split at h
          · cases h
          · rename_i m hm
            have hv : AttrValue S p (skip (rn S) 0 m) := ⟨j, _, m, hn, h1, ws_skip _, hm, ws_skip _⟩
            split at h
            · rename_i h2; cases h; exact .endedQuoted ha hv h2
            · rename_i w hw
              split at h <;> cases h
              rename_i h2; exact .endedUnquoted ha hv hw h2
    case flags =>
      split at h
      · cases h
      · rename_i h1
        have h1 : clsStep S false [(65, 90), (97, 122)] p = none := by simpa using h1
        simp only at h
        split at h
        · cases h
        · rename_i h2
          split at h <;> cases h
          · rename_i h3; exact .bracketEnd ha h1 (ws_skip _) h3
          · rename_i h3; exact .bracket ha h1 (ws_skip _) (by omega) h2
    case arguments => cases h
    case identifier =>
      split at h
      · cases h
      · rename_i h1
        have h1 : run S (.ref 178) p = none := by simpa using h1
        split at h <;> cases h
        · rename_i h2; exact .endedEscape ha h1 h2
        · rename_i h2; exact .identifier ha h1 h2
  · have aft : ∀ {a p q m}, Over S a p q → run S (.ref NT.CssSeparator) p = some m → ¬ ListEnd S a m →
        next S (rn S) (.after a) p = if openComment S (rn S) m = true then .stop .comment m
          else if S[q]? = some 44 ∨ S[q]? = some (term a) then .stop .trailing q else if S.size ≤ q then .stop .ended q
          else .go (.simple a) q := by
      intro a p q m ho hm hl
      obtain ⟨g1, g3, g2⟩ := over_iff.mp ho
      have h2a : S[m]? ≠ some 44 := fun h => hl (.inl h)
      have h2b : S[m]? ≠ some (term a) := fun h => hl (.inr h)
      rw [← g3] at g2
      rw [next]
      simp only [g1, ← g3, g2, Option.isSome_none, Bool.false_eq_true, ite_false, skip_of (n := 133) hm, h2a, h2b]
    have dv : ∀ {p v k}, DeclValue S p v → run S (.ref NT.CssValue) v = some k → S[k]? = some 123 →
        next S (rn S) .declaration p = .stop .semicolon k := by
      intro p v k h1 h2 h3
      have h2 : rn S 142 v = some k := h2
      have ha : afterValue S (rn S) v = .stop .semicolon k := by simp only [afterValue, h2, h3, ite_true]
      rw [next]
      simp only
      rcases h1 with ⟨h1, h4⟩ | ⟨h1, d, h4, h5, h6⟩
      · unfold Custom at h1
        rw [ite_eq_left h1, ← valueStart_iff.mp h4]; exact ha
      · unfold Custom at h1
        unfold EndsValue at h6
        rw [ite_eq_right h1, ← valueStart_iff.mp h4, skip_of (n := 133) h5, ite_eq_right h6]; exact ha
    have idn : ∀ {p}, run S (.ref NT.CssIdentifier) p = none → next S (rn S) .identifier p =
        if S[p]? = some 92 then .stop .ended p else .stop .identifier p := by
      intro p h
      have h : rn S 178 p = none := h
      rw [next, h]; rfl
    have fl : ∀ {p e}, clsStep S false [(65, 90), (97, 122)] p = none →
        run S (.ref NT.OptionalWhiteSpace) p = some e → S[e]? ≠ some 93 → next S (rn S) .flags p =
        if S.size ≤ e then .stop .bracketEnd e else .stop .bracket e := by
      intro p e h1 h2 h3
      rw [next]
      simp only [h1, Option.isSome_none, Bool.false_eq_true, ite_false, skip_of (n := 0) h2, h3]
    have atv : ∀ {p v}, AttrValue S p v → next S (rn S) .attribute p =
        match rn S 171 v with
        | none => .stop .ended v
        | some w => if (S[v]? ≠ some 34 ∧ S[v]? ≠ some 39) ∧ (S.size ≤ w ∨ S[w]? = some 92) then .stop .ended w else .go .flags (skip (rn S) 0 w) := by
      rintro p v ⟨j, k, m, ⟨i, h4, h5⟩, h6, h7, h8, h9⟩
      have h5 : rn S 178 i = some j := h5
      have h8 : rn S 170 k = some m := h8
      rw [next]
      simp only [skip_of (n := 0) h4, h5, h6, ite_false, skip_of (n := 0) h7, h8, skip_of (n := 0) h9]
      rfl
    intro h
    cases h with
    | identifier ha h1 h2 => exact ⟨_, _, ha, by rw [idn h1, ite_eq_right h2]⟩
    | trailingLead ha h1 h2 =>
      refine ⟨_, _, ha, ?_⟩
      rw [lead_eq] at h1
      unfold ListEnd at h2
      rw [next, h1]; simp only; rw [ite_eq_left h2]
    | trailing ha h1 h2 h3 h4 h5 =>
      unfold ListEnd at h5
      exact ⟨_, _, ha, by rw [aft h1 h2 h3, ite_eq_right (fun h => h4 (commentOpen_iff.mp h)), ite_eq_left h5]⟩
    | emptyDeclaration ha h1 h2 h3 h4 =>
      refine ⟨_, _, ha, ?_⟩
      unfold Custom at h1
      unfold EndsValue at h4
      rw [next]
      simp only
      rw [ite_eq_right h1, ← valueStart_iff.mp h2, skip_of (n := 133) h3, ite_eq_left h4]
    | commentRest ha h1 =>
      refine ⟨_, _, ha, ?_⟩
      rw [next, ite_eq_right (by rw [litAt_first h1.1]; simp), ite_eq_left (commentOpen_iff.mpr h1)]
    | commentValue ha h1 =>
      refine ⟨_, _, ha, ?_⟩
      have hs := (lit2_some (i := q)).mp (show litStep S [47, 42] false q = some (q + 2) by
        simp [litStep, h1.1])
      have h0 : rn S 143 q = none := (vn_cmt hs.1 hs.2.1 h1.2).1
      rw [next, h0]
      simp only
      rw [ite_eq_right (by rw [hs.1]; simp), ite_eq_left (commentOpen_iff.mpr h1)]
    | commentComplex ha h1 => exact ⟨_, _, ha, by rw [next, ite_eq_left (commentOpen_iff.mpr h1)]⟩
    | commentAfter ha h1 h2 h3 =>
      exact ⟨_, _, ha, by rw [aft h1 h2 (commentOpen_not_listEnd h3), ite_eq_left (commentOpen_iff.mpr h3)]⟩
    | brace ha h1 =>
      refine ⟨_, _, ha, ?_⟩
      rw [next, ite_eq_right (by rw [at_end_none h1]; simp),
        ite_eq_right (fun h => not_commentOpen_end h1 (commentOpen_iff.mp h)), ite_eq_left h1]
    | endedValue ha h1 h2 h3 =>
      refine ⟨_, _, ha, ?_⟩
      have h1 : rn S 143 q = none := h1
      unfold EndsValue at h2
      rw [next, h1]
      simp only
      rw [ite_eq_right h2, ite_eq_right (fun h => h3 (commentOpen_iff.mp h))]
    | endedComplex ha h1 =>
      refine ⟨_, _, ha, ?_⟩
      rw [next, ite_eq_right (fun h => not_commentOpen_end h1 (commentOpen_iff.mp h)), lead_end h1]
      simp only
      rw [ite_eq_left h1]
    | endedLead ha h1 =>
      refine ⟨_, _, ha, ?_⟩
      rw [next, lead_end h1]
      simp only
      rw [ite_eq_right (by rw [at_end_none h1]; simp), ite_eq_left h1]
    | @endedAfter a p _ m ha h1 h2 h3 h4 h5 =>
      have h6 := not_listEnd_end (a := a) h5
      unfold ListEnd at h6
      exact ⟨_, _, ha, by rw [aft h1 h2 h3, ite_eq_right (fun h => h4 (commentOpen_iff.mp h)),
        ite_eq_right h6, ite_eq_left h5]⟩
    | endedName ha h1 h2 =>
      refine ⟨_, _, ha, ?_⟩
      obtain ⟨i, h4, h5⟩ := h1
      have h5 : rn S 178 i = some q := h5
      rw [next]
      simp only [skip_of (n := 0) h4, h5, h2, ite_true]
    | endedQuoted ha h1 h2 =>
      have h2 : rn S 171 q = none := h2
      exact ⟨_, _, ha, by rw [atv h1, h2]⟩
    | @endedUnquoted p v w ha h1 h2 h3 =>
      have h2 : rn S 171 v = some q := h2
      refine ⟨_, _, ha, ?_⟩
      unfold CutUnquoted at h3
      rw [atv h1, h2]
      simp only
      rw [ite_eq_left h3]
    | endedEscape ha h1 h2 => exact ⟨_, _, ha, by rw [idn h1, ite_eq_left h2]⟩
    | @semicolonAt p j k ha h1 h2 h3 =>
      refine ⟨_, _, ha, ?_⟩
      have h1 : rn S 178 (p + 1) = some j := h1
      have h2 : rn S 142 j = some q := h2
      rw [next, h1]
      simp [h2, h3]
    | semicolonDecl ha h1 h2 h3 => exact ⟨_, _, ha, dv h1 h2 h3⟩
    | bracketEnd ha h1 h2 h3 =>
      exact ⟨_, _, ha, by rw [fl h1 h2 (by rw [at_end_none h3]; simp), ite_eq_left h3]⟩
    | bracket ha h1 h2 h3 h4 => exact ⟨_, _, ha, by rw [fl h1 h2 h4, ite_eq_right (by omega)]⟩

/-- **The code is the code of the reason for which the content stops** (sec-style-sheet-syntax-errors). -/
theorem cssCode_iff (code : String) : cssCode S c = some code ↔ ∃ r q, Stops S c r q ∧ r.code = code := by
  unfold cssCode
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨r, q⟩, h1, h2⟩; exact ⟨r, q, (cssStop_stops r q).mp h1, h2⟩
  · rintro ⟨r, q, h1, h2⟩; exact ⟨(r, q), (cssStop_stops r q).mpr h1, h2⟩

/-- **The content stops at one position and for one reason** (sec-style-sheet-syntax-errors: "the first
    position ... at which the content cannot be continued"). -/
theorem Stops.unique {r r' : Reason} {q q' : Nat} (h : Stops S c r q) (h' : Stops S c r' q') :
    r = r' ∧ q = q' := by
  have h1 := (cssStop_stops r q).mpr h
  rw [(cssStop_stops r' q').mpr h'] at h1
  cases h1; exact ⟨rfl, rfl⟩

/-! ## css.syntax.expected-identifier -/

/-- **css.syntax.expected-identifier**: for every text, the code is `css_expected_identifier` exactly when an
    identifier is required at a position to which the reader comes (`identifier_place_iff` lists them) and no
    `CssIdentifier` matches there. The one exception is a `\` with which the text ends (`backslash_last`),
    which is css.syntax.unexpected-eof. -/
theorem expected_identifier : cssCode S c = some "css_expected_identifier" ↔
    ∃ p, At S c .identifier p ∧ run S (.ref NT.CssIdentifier) p = none ∧ S[p]? ≠ some 92 := by
  rw [cssCode_iff]
  constructor
  · rintro ⟨r, q, h, hr⟩
    cases r <;> simp [Reason.code] at hr
    cases h with
    | identifier h1 h2 h3 => exact ⟨_, h1, h2, h3⟩
  · rintro ⟨p, h1, h2, h3⟩; exact ⟨_, p, .identifier h1 h2 h3, rfl⟩

/-- **The positions at which an identifier is required** (css.syntax.expected-identifier): after the `@` of an
    at-rule; as the name of an attribute selector, after `[` and white space; and where a simple selector is
    read: after `#`, `.`, `:` or `::`, after the `|` of a namespace prefix, and at the start itself of a
    selector that begins neither with `&`, `*`, `#`, `.`, `:` or `[` nor with an An+B expression (in
    arguments) or a percentage. -/
theorem identifier_place_iff (q : Nat) : At S c .identifier q ↔
    (∃ p, At S c .atRule p ∧ q = p + 1) ∨
    (∃ p, At S c .attribute p ∧ run S (.ref NT.OptionalWhiteSpace) (p + 1) = some q) ∨
    ∃ a p, At S c (.simple a) p ∧
      (((S[p]? = some 35 ∨ S[p]? = some 46) ∧ q = p + 1) ∨
       (S[p]? = some 58 ∧ S[p + 1]? = some 58 ∧ q = p + 2) ∨
       (S[p]? = some 58 ∧ S[p + 1]? ≠ some 58 ∧ q = p + 1) ∨
       (S[p]? = some 42 ∧ S[p + 1]? = some 124 ∧ S[p + 2]? ≠ some 42 ∧ q = p + 2) ∨
       (TypeRequired S a p ∧ q = p) ∨
       (TypeRequired S a p ∧ ∃ k, run S (.ref NT.CssIdentifier) p = some k ∧ S[k]? = some 124 ∧
          S[k + 1]? ≠ some 42 ∧ q = k + 1)) := by
  constructor
  · intro h
    cases h with
    | step h1 h2 =>
      cases h2 with
      | atName => exact .inl ⟨_, h1, rfl⟩
      | attrName h => exact .inr (.inl ⟨_, h1, h⟩)
      | idName h => exact .inr (.inr ⟨_, _, h1, .inl ⟨.inl h, rfl⟩⟩)
      | className h => exact .inr (.inr ⟨_, _, h1, .inl ⟨.inr h, rfl⟩⟩)
      | pseudoElementName h h' => exact .inr (.inr ⟨_, _, h1, .inr (.inl ⟨h, h', rfl⟩)⟩)
      | pseudoClassName h h' => exact .inr (.inr ⟨_, _, h1, .inr (.inr (.inl ⟨h, h', rfl⟩))⟩)
      | anyNamespace h h' h'' => exact .inr (.inr ⟨_, _, h1, .inr (.inr (.inr (.inl ⟨h, h', h'', rfl⟩)))⟩)
      | typeName h => exact .inr (.inr ⟨_, _, h1, .inr (.inr (.inr (.inr (.inl ⟨h, rfl⟩))))⟩)
      | namespaced h h' h'' h3 =>
        exact .inr (.inr ⟨_, _, h1, .inr (.inr (.inr (.inr (.inr ⟨h, _, h', h'', h3, rfl⟩))))⟩)
  · rintro (⟨p, h1, rfl⟩ | ⟨p, h1, h⟩ | ⟨a, p, h1, h⟩)
    · exact .step h1 .atName
    · exact .step h1 (.attrName h)
    · refine .step h1 ?_
      rcases h with ⟨h | h, rfl⟩ | ⟨h, h', rfl⟩ | ⟨h, h', rfl⟩ | ⟨h, h', h'', rfl⟩ | ⟨h, rfl⟩ |
        ⟨h, k, h', h'', h3, rfl⟩
      · exact .idName h
      · exact .className h
      · exact .pseudoElementName h h'
      · exact .pseudoClassName h h'
      · exact .anyNamespace h h' h''
      · exact .typeName h
      · exact .namespaced h h' h'' h3

/-- **An identifier does not begin with a digit or with `-` and a digit** (css.syntax.expected-identifier): no
    `CssIdentifier` matches there, so the code is `css_expected_identifier` where one is required. -/
theorem identifier_digit {p d : Nat} (hd : 48 ≤ d ∧ d ≤ 57)
    (h : S[p]? = some d ∨ (S[p]? = some 45 ∧ S[p + 1]? = some d)) (ha : At S c .identifier p) :
    cssCode S c = some "css_expected_identifier" := by
  have hin : inRanges d [(48, 57)] = true := by simp [inRanges, hd]
  refine expected_identifier.mpr ⟨p, ha, ?_, ?_⟩
  · show run S (.ref 178) p = none
    rw [r178]
    rcases h with h | ⟨h, h'⟩
    · have h45 : ch S 45 p = none := ch_ne h (by omega)
      simp [h45, clsStep, h, hin]
    · simp [ch_eq h, clsStep, h', hin]
  · rcases h with h | ⟨h, _⟩ <;> rw [h] <;> simp <;> omega

/-- Where a complex or compound selector is required, the reader comes to a simple selector
    (sec-style-sheet-syntax-selectors). -/
theorem complex_simple {a : Bool} {p d : Nat} (h : At S c (.complex a) p) (hd : S[p]? = some d)
    (hc : d ∈ [44, term a]) : At S c (.simple a) p := by
  have hl : ListEnd S a p := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact .inl hd
    · exact .inr hd
  exact .step h (.compound (fun h' => commentOpen_not_listEnd h' hl) (listEnd_lead hl) (lt_of_getElem? hd))

/-- **A selector list that is empty or ends with `,`** (css.syntax.expected-identifier): where a complex selector
    is required (`At S c (.complex a) p`: at the start of a list or after a `,`) and `,` or the end of the
    list follows, the code is `css_expected_identifier`. -/
theorem empty_selector {a : Bool} {p : Nat} (h : At S c (.complex a) p) (hl : ListEnd S a p) :
    cssCode S c = some "css_expected_identifier" := by
  obtain ⟨d, hd, hc⟩ : ∃ d, S[p]? = some d ∧ d ∈ [44, 41, 123] := by
    rcases hl with h | h
    · exact ⟨_, h, by decide⟩
    · exact ⟨_, h, by cases a <;> decide⟩
  have hs : At S c (.simple a) p :=
    .step h (.compound (fun h' => commentOpen_not_listEnd h' hl) (listEnd_lead hl) (lt_of_getElem? hd))
  have hid : run S (.ref 178) p = none := ident_none hd (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> decide)
  refine expected_identifier.mpr ⟨p, .step hs (.typeName ⟨fun e he => ?_, ?_, fun _ => ?_⟩), hid, ?_⟩
  · rw [hd]; intro h; cases h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc he; omega
  · show run S (.ref 168) p = none
    rw [r168]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> simp [run_cls, clsStep, hd, inRanges]
  · exact nth_none' hd (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc ⊢; omega)
  · rw [hd]; intro h; cases h; simp at hc

/-- **A compound selector never starts at the end of the content** (css.syntax.expected-identifier): the reader
    comes to a simple selector only before the end of the text. So the last cases of `identifier_place_iff`,
    the start of a compound selector, do not give `css_expected_identifier` at the end of the content. -/
theorem compound_inside {a : Bool} {p : Nat} (h : At S c (.simple a) p) : p < S.size := by
  have hs : ∀ {a p r}, run S (simpleE a) p = some r → p < S.size := by
    intro a p r h
    rw [simple_eq] at h
    exact (simpleAt_fwd h).2
  cases h with
  | step _ h =>
    cases h with
    | compound _ _ h => exact h
    | leadingCompound _ _ h => exact h
    | nextSimple h => exact hs h
    | nextCompound _ _ h => exact hs h
    | compoundRequired _ _ _ _ _ h => exact h

/-- **The content ends where an identifier is required** (css.syntax.expected-identifier): the code is
    `css_expected_identifier`, not `unexpected_eof`, and the end follows an `@`, a `[` and white space, a `#`,
    `.`, `:` or `::`, or the `|` of a namespace prefix. -/
theorem identifier_at_end {q : Nat} (h : At S c .identifier q) (hq : S.size ≤ q) :
    cssCode S c = some "css_expected_identifier" ∧
    ((∃ p, At S c .atRule p ∧ q = p + 1) ∨
     (∃ p, At S c .attribute p ∧ run S (.ref NT.OptionalWhiteSpace) (p + 1) = some q) ∨
     (∃ a p, At S c (.simple a) p ∧ p < q ∧
        (S[p]? = some 35 ∨ S[p]? = some 46 ∨ S[p]? = some 58 ∨
          ∃ k, p < k ∧ q = k + 1 ∧ S[k]? = some 124))) := by
  have hn : run S (.ref NT.CssIdentifier) q = none := by
    cases hr : run S (.ref NT.CssIdentifier) q with
    | none => rfl
    | some j => exact absurd (fwd (n := 178) hr (by decide)).2 (by omega)
  refine ⟨expected_identifier.mpr ⟨q, h, hn, by rw [at_end_none hq]; simp⟩, ?_⟩
  rcases (identifier_place_iff q).mp h with h | h | ⟨a, p, hp, h⟩
  · exact .inl h
  · exact .inr (.inl h)
  · refine .inr (.inr ⟨a, p, hp, ?_⟩)
    have hin := compound_inside hp
    refine ⟨by omega, ?_⟩
    rcases h with ⟨h | h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hb, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, k, hk, hb, _, rfl⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr ⟨p + 1, by omega, rfl, hb⟩))
    · omega
    · exact .inr (.inr (.inr ⟨k, (fwd (n := 178) hk (by decide)).1, rfl, hb⟩))

/-! ## css.syntax.trailing-combinator -/

/-- A combinator (`>`, `+`, `~` or `||`) of a complex selector, with the white space after it, ends at `q`
    (css.syntax.trailing-combinator): one with which the selector begins (`lead_place`), or one that follows a
    simple selector, after optional white space. -/
def CombinatorBefore (S : Array Nat) (c : Nat) (a : Bool) (q : Nat) : Prop :=
  At S c (.lead a) q ∨ ∃ p w s, At S c (.after a) p ∧ run S (simpleE a) p = none ∧
    run S (.ref NT.OptionalWhiteSpace) p = some w ∧ run S (.ref NT.CssCombinatorSymbol) w = some s ∧
    run S (.ref (comb a)) p = some q

/-- **The place after a leading combinator** (css.syntax.trailing-combinator): the reader comes to `lead` only
    from a combinator symbol and the white space after it. -/
theorem lead_place {a : Bool} {q : Nat} (h : At S c (.lead a) q) :
    ∃ p s, (At S c (.complex a) p ∨ At S c (.lead a) p) ∧ run S (.ref NT.CssCombinatorSymbol) p = some s ∧
      run S (.ref NT.OptionalWhiteSpace) s = some q := by
  have key : ∀ p, run S (leadE a) p = some q → ∃ s, run S (.ref 157) p = some s ∧ run S (.ref 0) s = some q := by
    intro p h
    rw [lead_eq] at h
    unfold leadAt at h
    obtain ⟨s, h1, h2⟩ := Option.map_eq_some_iff.mp (Option.ite_none_left_eq_some.mp h).2
    exact ⟨s, h1, by rw [ws_skip, h2]⟩
  cases h with
  | step h1 h2 =>
    cases h2 with
    | leading _ h => obtain ⟨s, h3, h4⟩ := key _ h; exact ⟨_, s, .inl h1, h3, h4⟩
    | leadingNext h => obtain ⟨s, h3, h4⟩ := key _ h; exact ⟨_, s, .inr h1, h3, h4⟩

/-- The combinator after a simple selector is white space, or a symbol after optional white space
    (`CssCombinator`, `CssPseudoCombinator`, sec-style-sheet-syntax-selectors). -/
theorem comb_cases {a : Bool} {p q : Nat} (h : run S (.ref (comb a)) p = some q) :
    ∃ w, run S (.ref 0) p = some w ∧ ((∃ s, run S (.ref 157) w = some s) ∨ (q = w ∧ p < w)) := by
  refine ⟨_, ws_skip p, ?_⟩
  cases hs : run S (.ref 157) (skip (rn S) 0 p) with
  | some s => exact .inl ⟨s, rfl⟩
  | none =>
    right
    have h1 : run S (.ref 1) p = some q := by
      cases a
      · have h : run S (.ref 156) p = some q := h
        rw [r156, ws_skip] at h; simpa [hs] using h
      · have h : run S (.ref 174) p = some q := h
        rw [r174, ws_skip] at h; simpa [hs] using h
    obtain ⟨h2, h3⟩ := ws1_some.mp h1
    have := h3.unique ((ws_iff _ _).mp (ws_skip p))
    omega

/-- **css.syntax.trailing-combinator**: for every text, the code is `css_selector_invalid` exactly when, where the
    reader comes to, a combinator is followed, after optional white space, by `,` or by the end of the
    selector list: `{`, or `)` in arguments. -/
theorem trailing_combinator : cssCode S c = some "css_selector_invalid" ↔
    ∃ a q, CombinatorBefore S c a q ∧ ListEnd S a q := by
  rw [cssCode_iff]
  constructor
  · rintro ⟨r, q, h, hr⟩
    cases r <;> simp [Reason.code] at hr
    cases h with
    | trailingLead h1 h2 h3 => exact ⟨_, q, .inl h1, h3⟩
    | @trailing a p _ m h1 h2 h3 h4 h5 h6 =>
      obtain ⟨g1, g2, g3⟩ := h2
      have hw : ∀ w, run S (.ref 0) p = some w → ListEnd S a w → ListEnd S a m := by
        intro w hw hl
        have hself : run S (.ref 133) w = some w := by
          rcases hl with h | h
          · exact sep_self h (by decide) (by decide)
          · exact sep_self h (by cases a <;> decide) (by cases a <;> decide)
        have : run S (.ref 133) p = some w := by
          have hws : run S (.ref 0) w = some w := ws_self ((ws_iff _ _).mp hw).2.2
          rw [r133, hw, Option.bind_some]; rw [r133, hws, Option.bind_some] at hself; exact hself
        have h3 : run S (.ref 133) p = some m := h3
        rw [this] at h3; cases h3; exact hl
      rcases g2 with g2 | ⟨g2, rfl⟩
      · obtain ⟨w, h7, h8⟩ := comb_cases g2
        rcases h8 with ⟨s, h8⟩ | ⟨rfl, _⟩
        · exact ⟨a, q, .inr ⟨p, w, s, h1, g1, h7, h8, g2⟩, h6⟩
        · exact absurd (hw q h7 h6) h4
      · refine absurd (hw q (ws_self ?_) h6) h4
        rcases h6 with h | h
        · exact not_ws h (by decide)
        · exact not_ws h (by cases a <;> decide)
  · rintro ⟨a, q, h1 | ⟨p, w, s, h1, h2, h3, h4, h5⟩, hl⟩
    · exact ⟨_, q, .trailingLead h1 (listEnd_lead hl) hl, rfl⟩
    · obtain ⟨d, hd, hd'⟩ := r157_some h4
      have hd1 : wsB d = false ∧ d ≠ 47 ∧ d ≠ 44 ∧ d ≠ term a := by
        rcases hd' with rfl | rfl | rfl | rfl <;> cases a <;> decide
      have hm : run S (.ref 133) p = some w := by
        have hself := sep_self hd hd1.1 hd1.2.1
        rw [r133, ws_self (not_ws hd hd1.1), Option.bind_some] at hself
        have h3 : run S (.ref 0) p = some w := h3
        rw [r133, h3, Option.bind_some]; exact hself
      refine ⟨_, q, .trailing h1 ⟨h2, .inl h5, listEnd_simple hl⟩ hm ?_ ?_ hl, rfl⟩
      · unfold ListEnd; rw [hd]; simp [hd1.2.2.1, hd1.2.2.2]
      · intro h; have := litAt_first h.1; rw [hd] at this; cases this; exact hd1.2.1 rfl

/-! ## css.syntax.empty-declaration -/

/-- **css.syntax.empty-declaration**: for every text, the code is `css_empty_declaration` exactly when the reader
    comes to a declaration whose property does not begin with `--` and whose value, from after the optional
    `:` (`ValueStart`), has nothing but white space and comments (`CssSeparator`, `separator_iff`) before the
    `;`, `{` or `}` at which it ends. -/
theorem empty_declaration : cssCode S c = some "css_empty_declaration" ↔
    ∃ p d m, At S c .declaration p ∧ ¬ Custom S p ∧ ValueStart S p d ∧
      run S (.ref NT.CssSeparator) d = some m ∧ EndsValue S m := by
  rw [cssCode_iff]
  constructor
  · rintro ⟨r, q, h, hr⟩
    cases r <;> simp [Reason.code] at hr
    cases h with
    | emptyDeclaration h1 h2 h3 h4 h5 => exact ⟨_, _, q, h1, h2, h3, h4, h5⟩
  · rintro ⟨p, d, m, h1, h2, h3, h4, h5⟩; exact ⟨_, m, .emptyDeclaration h1 h2 h3 h4 h5, rfl⟩

/-! ## css.syntax.expected-token-eof and css.syntax.expected-token -/

/-- The end of the content is reached inside a comment that begins at `p`
    (css.syntax.expected-token-eof): in a block, in a value outside its strings and URLs, at the start of a
    complex selector of a list, or after one. -/
def InComment (S : Array Nat) (c p : Nat) : Prop :=
  CommentOpen S p ∧ (At S c .rest p ∨ At S c .value p ∨ (∃ a, At S c (.complex a) p) ∨
    ∃ a r q, At S c (.after a) r ∧ Over S a r q ∧ run S (.ref NT.CssSeparator) r = some p)

/-- The end of the content is reached where the `]` of an attribute selector is expected
    (css.syntax.expected-token-eof; `flags_place` gives the positions). -/
def AtBracket (S : Array Nat) (c e : Nat) : Prop :=
  ∃ p, At S c .flags p ∧ clsStep S false [(65, 90), (97, 122)] p = none ∧
    run S (.ref NT.OptionalWhiteSpace) p = some e ∧ S[e]? ≠ some 93

/-- The positions of css.syntax.expected-token-eof: inside a comment, where the `}` of a block is expected,
    and where the `]` of an attribute selector is expected. -/
def TokenEof (S : Array Nat) (c : Nat) : Prop :=
  (∃ p, InComment S c p) ∨ (∃ p, At S c .rest p ∧ S.size ≤ p) ∨ (∃ e, AtBracket S c e ∧ S.size ≤ e)

/-- The positions of css.syntax.expected-token: the prelude of an at-rule is followed by `}`; the `]` of an
    attribute selector is missing before the end of the content; and the value of a declaration is followed by
    `{` (as in `p{a;b c{}}`). -/
def TokenMissing (S : Array Nat) (c : Nat) : Prop :=
  (∃ p j k, At S c .atRule p ∧ run S (.ref NT.CssIdentifier) (p + 1) = some j ∧
    run S (.ref NT.CssValue) j = some k ∧ S[k]? = some 125) ∨
  (∃ e, AtBracket S c e ∧ e < S.size) ∨
  (∃ p v k, At S c .declaration p ∧ DeclValue S p v ∧ run S (.ref NT.CssValue) v = some k ∧
    S[k]? = some 123)

/-- **css.syntax.expected-token-eof**: if the end of the content is reached inside a comment, where the `}` of a
    block is expected, or where the `]` of an attribute selector is expected, the code is
    `expected_token`. -/
theorem expected_token_eof (h : TokenEof S c) : cssCode S c = some "expected_token" := by
  rw [cssCode_iff]
  rcases h with ⟨p, h1, h2 | h2 | ⟨a, h2⟩ | ⟨a, r, q, h2, h3, h4⟩⟩ | ⟨p, h1, h2⟩ | ⟨e, ⟨p, h1, h2, h3, -⟩, h5⟩
  · exact ⟨_, p, .commentRest h2 h1, rfl⟩
  · exact ⟨_, p, .commentValue h2 h1, rfl⟩
  · exact ⟨_, p, .commentComplex h2 h1, rfl⟩
  · exact ⟨_, p, .commentAfter h2 h3 h4 h1, rfl⟩
  · exact ⟨_, p, .brace h1 h2, rfl⟩
  · exact ⟨_, e, .bracketEnd h1 h2 h3 h5, rfl⟩

/-- **css.syntax.expected-token**: if a required token is missing, the code is `expected_token`: the `;` or the
    block of an at-rule, the `]` of an attribute selector, or the `;` of a declaration. -/
theorem expected_token_missing (h : TokenMissing S c) : cssCode S c = some "expected_token" := by
  rw [cssCode_iff]
  rcases h with ⟨p, j, k, h1, h2, h3, h4⟩ | ⟨e, ⟨p, h1, h2, h3, h4⟩, h5⟩ | ⟨p, v, k, h1, h2, h3, h4⟩
  · exact ⟨_, k, .semicolonAt h1 h2 h3 h4, rfl⟩
  · exact ⟨_, e, .bracket h1 h2 h3 h5 h4, rfl⟩
  · exact ⟨_, k, .semicolonDecl h1 h2 h3 h4, rfl⟩

/-- **The code `expected_token`** (css.syntax.expected-token-eof, css.syntax.expected-token): for every text, the
    code is `expected_token` exactly at the positions of these two requirements. -/
theorem expected_token : cssCode S c = some "expected_token" ↔ TokenEof S c ∨ TokenMissing S c := by
  constructor
  · intro h
    obtain ⟨r, q, h, hr⟩ := (cssCode_iff _).mp h
    cases r <;> simp [Reason.code] at hr <;> cases h
    case commentRest h1 h2 => exact .inl (.inl ⟨q, h2, .inl h1⟩)
    case commentValue h1 h2 => exact .inl (.inl ⟨q, h2, .inr (.inl h1)⟩)
    case commentComplex h1 h2 => exact .inl (.inl ⟨q, h2, .inr (.inr (.inl ⟨_, h1⟩))⟩)
    case commentAfter h1 h2 h3 h4 => exact .inl (.inl ⟨q, h4, .inr (.inr (.inr ⟨_, _, _, h1, h2, h3⟩))⟩)
    case brace h1 h2 => exact .inl (.inr (.inl ⟨q, h1, h2⟩))
    case bracketEnd h1 h2 h3 h4 =>
      exact .inl (.inr (.inr ⟨q, ⟨_, h1, h2, h3, by rw [at_end_none h4]; simp⟩, h4⟩))
    case semicolonAt h1 h2 h3 h4 => exact .inr (.inl ⟨_, _, _, h1, h2, h3, h4⟩)
    case semicolonDecl h1 h2 h3 h4 => exact .inr (.inr (.inr ⟨_, _, _, h1, h2, h3, h4⟩))
    case bracket h1 h2 h3 h4 h5 => exact .inr (.inr (.inl ⟨q, ⟨_, h1, h2, h3, h5⟩, h4⟩))
  · rintro (h | h)
    · exact expected_token_eof h
    · exact expected_token_missing h

/-- **Where the `]` of an attribute selector is expected** (css.syntax.expected-token-eof,
    css.syntax.expected-token): after its name, when no matcher follows; after its value, when it is quoted or
    not cut off by the end of the text; and after a flag. -/
theorem flags_place {q : Nat} (h : At S c .flags q) :
    (∃ p j, At S c .attribute p ∧ AttrName S p j ∧ run S (.ref NT.OptionalWhiteSpace) j = some q ∧
      run S (.ref NT.CssAttributeSelectorMatcher) q = none) ∨
    (∃ p v w, At S c .attribute p ∧ AttrValue S p v ∧ run S (.ref NT.CssAttributeSelectorValue) v = some w ∧
      ¬ CutUnquoted S v w ∧ run S (.ref NT.OptionalWhiteSpace) w = some q) ∨
    (∃ p, At S c .flags p ∧ clsStep S false [(65, 90), (97, 122)] p = some q) := by
  cases h with
  | step h1 h2 =>
    cases h2 with
    | attrFlags h3 _ h5 h6 => exact .inl ⟨_, _, h1, h3, h5, h6⟩
    | attrValueFlags h3 h4 h5 h6 => exact .inr (.inl ⟨_, _, _, h1, h3, h4, h5, h6⟩)
    | flag h3 => exact .inr (.inr ⟨_, h1, h3⟩)

/-- A comment without an end reaches the end of the text (sec-style-sheet-syntax-top). -/
theorem commentOpen_forever {p : Nat} : CommentOpen S p ↔
    litAt S false [47, 42] p = true ∧ ∀ k, p + 2 ≤ k → litAt S false [42, 47] k = false := by
  unfold CommentOpen
  refine and_congr_right fun h => ?_
  have hl : litStep S [47, 42] false p = some (p + 2) := by simp [litStep, h]
  have hstar : okE (.star op134) = true := by decide +kernel
  show run S (.ref 134) p = none ↔ _
  rw [r134, hl, Option.bind_some]
  obtain ⟨t, ht⟩ := star_some (S := S) hstar (p + 2)
  obtain ⟨h1, h2⟩ := (star_iff hstar _ _).mp ht
  have step : ∀ i j, run S op134 i = some j → litAt S false [42, 47] i = false ∧ j = i + 1 := by
    intro i j h
    rw [op134_eq] at h
    split at h
    · rename_i h3
      simp only [Option.bind_some] at h
      refine ⟨?_, ?_⟩
      · cases h4 : litAt S false [42, 47] i with
        | false => rfl
        | true => simp [litStep, h4] at h3
      · unfold anyStep at h; split at h <;> cases h; rfl
    · cases h
  have before : ∀ {i j}, Steps (run S op134) i j → ∀ k, i ≤ k → k < j → litAt S false [42, 47] k = false := by
    intro i j h
    induction h with
    | refl => intro k h1 h2; omega
    | step h1 _ ih =>
      intro k h2 h3
      obtain ⟨h4, rfl⟩ := step _ _ h1
      rcases Nat.lt_or_eq_of_le h2 with h5 | rfl
      · exact ih k h5 h3
      · exact h4
  rw [ht, Option.bind_some]
  constructor
  · intro h3 k hk
    have h4 : litAt S false [42, 47] t = false := by
      cases h4 : litAt S false [42, 47] t with
      | false => rfl
      | true => simp [litStep, h4] at h3
    have h5 : S[t]? = none := by
      rw [op134_eq, h3] at h2
      simp only [ite_true, Option.bind_some] at h2
      cases h5 : S[t]? with
      | none => rfl
      | some d => rw [any_eq h5] at h2; cases h2
    rcases Nat.lt_or_ge k t with h6 | h6
    · exact before h1 k hk h6
    · have h7 : S[k]? = none := at_end_none (Nat.le_trans (Array.getElem?_eq_none_iff.mp h5) h6)
      simp [litAt, h7]
  · intro h3
    have := run_le hstar ht
    simp [litStep, h3 t (by omega)]

/-- **The `}` that closes a block and the `*/` that closes a comment are missing only at the end of the content**
    (css.syntax.expected-token): the reader reports a missing `}` only at the end of the text, and a missing `*/`
    only if none follows in the rest of the text. -/
theorem closing_only_at_end {p : Nat} : (cssStop S c = some (.brace, p) → S.size ≤ p) ∧
    (cssStop S c = some (.comment, p) → ∀ k, p + 2 ≤ k → litAt S false [42, 47] k = false) := by
  constructor
  · intro h
    cases (cssStop_stops _ _).mp h with
    | brace _ h => exact h
  · intro h
    have : CommentOpen S p := by cases (cssStop_stops _ _).mp h <;> assumption
    exact (commentOpen_forever.mp this).2

/-! ## css.syntax.unexpected-eof -/

/-- A string or a URL that begins at `p` has no end (sec-style-sheet-syntax-values). -/
def StringOpen (S : Array Nat) (p : Nat) : Prop :=
  (run S (.ref NT.CssValueExcursionStart) p).isSome = true ∧ run S (.ref NT.CssValueExcursion) p = none

/-- `\` is at `p`, and the text ends after it (css.syntax.unexpected-eof). -/
def BackslashEnd (S : Array Nat) (p : Nat) : Prop := S[p]? = some 92 ∧ S.size = p + 1

/-- The end of the content is reached inside a selector or a selector list
    (css.syntax.unexpected-eof), at `q`: where a complex selector is required, after a combinator with which one
    begins, or after a simple selector and the combinator that may follow it, when neither `,` nor the end of
    the list nor a comment that is not closed follows. -/
def InSelector (S : Array Nat) (c q : Nat) : Prop :=
  S.size ≤ q ∧ ∃ a, At S c (.complex a) q ∨ At S c (.lead a) q ∨
    ∃ p m, At S c (.after a) p ∧ Over S a p q ∧ run S (.ref NT.CssSeparator) p = some m ∧
      ¬ ListEnd S a m ∧ ¬ CommentOpen S m

/-- The end of the content is reached inside a value: the prelude of an at-rule, or a declaration or nested rule,
    whose text is read as a value first (css.syntax.unexpected-eof; `value_place` gives the
    positions), also inside a string or URL, or after `\`. -/
def InValue (S : Array Nat) (c q : Nat) : Prop :=
  At S c .value q ∧ (S.size ≤ q ∨ StringOpen S q ∨ BackslashEnd S q)

/-- The end of the content is reached inside the value of an attribute selector
    (css.syntax.unexpected-eof): a quoted value from `v` has no end, or an unquoted one is cut off. -/
def InAttributeValue (S : Array Nat) (c v : Nat) : Prop :=
  ∃ p, At S c .attribute p ∧ AttrValue S p v ∧
    (run S (.ref NT.CssAttributeSelectorValue) v = none ∨
      ∃ w, run S (.ref NT.CssAttributeSelectorValue) v = some w ∧ CutUnquoted S v w)

/-- The content ends immediately after a `\` in a name (css.syntax.unexpected-eof): the `\` is where an
    identifier is required, or directly after the name of an attribute selector. -/
def AfterBackslash (S : Array Nat) (c q : Nat) : Prop :=
  BackslashEnd S q ∧ (At S c .identifier q ∨ ∃ p, At S c .attribute p ∧ AttrName S p q)

/-- An escape fails only at the end of the text (`CssIdentifierEscape`,
    sec-style-sheet-syntax-identifiers). -/
theorem escape_end {p : Nat} (h : S[p]? = some 92) (hn : run S op178 p = none) : S.size = p + 1 := by
  have hlt := lt_of_getElem? h
  rw [op178_eq] at hn
  have h1 : run S (.ref 179) p = none := (Option.or_eq_none_iff.mp hn).1
  rw [r179] at h1
  have h2 := (Option.or_eq_none_iff.mp h1).2
  rw [ch_eq h, Option.bind_some] at h2
  have h3 : S[p + 1]? = none := by
    cases h3 : S[p + 1]? with
    | none => rfl
    | some d => rw [any_eq h3] at h2; cases h2
  have := Array.getElem?_eq_none_iff.mp h3
  omega

/-- **A `\` at which no identifier matches is the last code point of the text**
    (css.syntax.expected-identifier, css.syntax.unexpected-eof): so the exception of `expected_identifier` is the
    case "immediately after a `\`" of css.syntax.unexpected-eof. -/
theorem backslash_last {p : Nat} (h : S[p]? = some 92) :
    run S (.ref NT.CssIdentifier) p = none ↔ S.size = p + 1 := by
  show run S (.ref 178) p = none ↔ _
  have hd : ((ch S 45 p).or (some p)).bind (fun i => clsStep S false [(48, 57)] i) = none := by
    simp [ch_ne h (show (92 : Nat) ≠ 45 by decide), clsStep, h, inRanges]
  rw [r178, hd]
  simp only [ite_true, Option.bind_some]
  constructor
  · intro h1
    refine escape_end h ?_
    cases h2 : run S op178 p with
    | none => rfl
    | some j =>
      obtain ⟨k, hk⟩ := star_some (S := S) (a := op178) (by decide +kernel) j
      rw [h2, Option.bind_some, hk] at h1; cases h1
  · intro h1
    have h3 : S[p + 1]? = none := at_end_none (by omega)
    have : run S op178 p = none := by
      rw [op178_eq, r179, ch_eq h]
      simp [clsStep, h3, h, any_end h3, inRanges]
    rw [this]; rfl

/-- The name of an attribute selector stops at a `\` only at the end of the text
    (sec-style-sheet-syntax-identifiers). -/
theorem name_backslash {i j : Nat} (h : run S (.ref NT.CssIdentifier) i = some j) (hj : S[j]? = some 92) :
    S.size = j + 1 := by
  have h : run S (.ref 178) i = some j := h
  rw [r178] at h
  obtain ⟨_, _, h1⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h2⟩ := Option.bind_eq_some_iff.mp h1
  exact escape_end hj ((star_iff (by decide +kernel) _ _).mp h2).2

/-- An item of a value is missing only at the end of the text, at a string or URL that has no end, or at a
    last `\` (`CssValueItem`, sec-style-sheet-syntax-values), apart from `;`, `{`, `}` and a comment
    that is not closed. -/
theorem valueItem_none {p : Nat} :
    (run S (.ref NT.CssValueItem) p = none ∧ ¬ EndsValue S p ∧ ¬ CommentOpen S p) ↔
      S.size ≤ p ∨ StringOpen S p ∨ BackslashEnd S p := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h1 : run S (.ref 143) p = none := h1
    rw [r143, Option.or_eq_none_iff] at h1
    obtain ⟨h4, h5⟩ := h1
    cases h6 : run S (.ref 145) p with
    | some j => exact .inr (.inl ⟨by show (run S (.ref 145) p).isSome = true; rw [h6]; rfl, h4⟩)
    | none =>
      rw [h6] at h5
      simp only [ite_true, Option.bind_some, Option.or_eq_none_iff] at h5
      obtain ⟨h7, h8, h9⟩ := h5
      have hq : S[p]? ≠ some 34 ∧ S[p]? ≠ some 39 := by
        rw [r145, Option.or_eq_none_iff] at h6
        constructor <;> (intro h; simp [clsStep, h, inRanges] at h6)
      have hl : litStep S [47, 42] false p = none := by
        unfold litStep
        split
        · rename_i hl; exact absurd ⟨hl, h8⟩ h3
        · rfl
      rw [hl] at h9
      simp only [ite_true, Option.bind_some] at h9
      cases h10 : S[p]? with
      | none => exact .inl (Array.getElem?_eq_none_iff.mp h10)
      | some d =>
        have hd : d = 92 := by
          simp only [clsStep, h10] at h9
          split at h9
          · cases h9
          · rename_i h11
            simp only [inRanges, List.any_cons, List.any_nil, Bool.or_false, bne_iff_ne, ne_eq,
              Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Decidable.not_not] at h11
            have e1 : d ≠ 34 := fun h => hq.1 (h ▸ h10)
            have e2 : d ≠ 39 := fun h => hq.2 (h ▸ h10)
            have e3 : d ≠ 59 := fun h => h2 (.inl (h ▸ h10))
            have e4 : d ≠ 123 := fun h => h2 (.inr (.inl (h ▸ h10)))
            have e5 : d ≠ 125 := fun h => h2 (.inr (.inr (h ▸ h10)))
            omega
        subst hd
        refine .inr (.inr ⟨h10, ?_⟩)
        have hlt := lt_of_getElem? h10
        rw [r144, ch_eq h10, Option.bind_some] at h7
        have h11 : S[p + 1]? = none := by
          cases h11 : S[p + 1]? with
          | none => rfl
          | some d => rw [any_eq h11] at h7; cases h7
        have := Array.getElem?_eq_none_iff.mp h11
        omega
  · have hend : EndAt S p → run S (.ref NT.CssValueItem) p = none ∧ ¬ EndsValue S p ∧ ¬ CommentOpen S p := by
      intro h
      refine ⟨(vn_end h).1, ?_, fun h' => ?_⟩
      · unfold EndsValue; rcases h with h | h <;> simp [h]
      · have := litAt_first h'.1; rcases h with h | h <;> simp [h] at this
    rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hend (.inl (at_end_none h))
    · have h2 : run S (.ref 146) p = none := h2
      obtain ⟨j, h1⟩ := Option.isSome_iff_exists.mp h1
      have h1 : run S (.ref 145) p = some j := h1
      have hc : ∃ d, S[p]? = some d ∧ d ∈ [34, 39, 117, 85, 92] := by
        rw [r145] at h1
        rcases Option.or_eq_some_iff.mp h1 with h | ⟨_, h⟩
        · rcases url_start h with h | h | h <;> exact ⟨_, h, by decide⟩
        · obtain ⟨d, h3, h4, _⟩ := cls_some.mp h
          refine ⟨d, h3, ?_⟩
          simp only [inRanges, List.any_cons, List.any_nil, Bool.or_false, bne_iff_ne, ne_eq,
            Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_false] at h4
          simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
      obtain ⟨d, hd, hd'⟩ := hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd'
      refine ⟨?_, ?_, fun h => ?_⟩
      · show run S (.ref 143) p = none
        rw [r143, h2, h1]; simp
      · unfold EndsValue; rw [hd]; simp; omega
      · have := litAt_first h.1; rw [hd] at this; cases this; omega
    · exact hend (.inr ⟨h1, at_end_none (by omega)⟩)

/-- **css.syntax.unexpected-eof**: for every text, the code is `unexpected_eof` exactly when the end of the content
    is reached inside a selector or a selector list (also of arguments), inside a value (an at-rule prelude, a
    property or value of a declaration, a string or a URL), inside the value of an attribute selector, or
    immediately after a `\` in a name. -/
theorem unexpected_eof : cssCode S c = some "unexpected_eof" ↔
    ∃ q, InSelector S c q ∨ InValue S c q ∨ InAttributeValue S c q ∨ AfterBackslash S c q := by
  rw [cssCode_iff]
  constructor
  · rintro ⟨r, q, h, hr⟩
    cases r <;> simp [Reason.code] at hr
    cases h with
    | endedValue h1 h2 h3 h4 => exact ⟨q, .inr (.inl ⟨h1, valueItem_none.mp ⟨h2, h3, h4⟩⟩)⟩
    | endedComplex h1 h2 => exact ⟨q, .inl ⟨h2, _, .inl h1⟩⟩
    | endedLead h1 h2 => exact ⟨q, .inl ⟨h2, _, .inr (.inl h1)⟩⟩
    | endedAfter h1 h2 h3 h4 h5 h6 => exact ⟨q, .inl ⟨h6, _, .inr (.inr ⟨_, _, h1, h2, h3, h4, h5⟩)⟩⟩
    | endedName h1 h2 h3 =>
      obtain ⟨_, _, h4⟩ := id h2
      exact ⟨q, .inr (.inr (.inr ⟨⟨h3, name_backslash h4 h3⟩, .inr ⟨_, h1, h2⟩⟩))⟩
    | endedQuoted h1 h2 h3 => exact ⟨q, .inr (.inr (.inl ⟨_, h1, h2, .inl h3⟩))⟩
    | endedUnquoted h1 h2 h3 h4 => exact ⟨_, .inr (.inr (.inl ⟨_, h1, h2, .inr ⟨_, h3, h4⟩⟩))⟩
    | endedEscape h1 h2 h3 =>
      exact ⟨q, .inr (.inr (.inr ⟨⟨h3, (backslash_last h3).mp h2⟩, .inl h1⟩))⟩
  · rintro ⟨q, ⟨h1, a, h2 | h2 | ⟨p, m, h2, h3, h4, h5, h6⟩⟩ | ⟨h1, h2⟩ | ⟨p, h1, h2, h3 | ⟨w, h3, h4⟩⟩ |
      ⟨⟨h1, h2⟩, h3 | ⟨p, h3, h4⟩⟩⟩
    · exact ⟨_, _, .endedComplex h2 h1, rfl⟩
    · exact ⟨_, _, .endedLead h2 h1, rfl⟩
    · exact ⟨_, _, .endedAfter h2 h3 h4 h5 h6 h1, rfl⟩
    · obtain ⟨h3, h4, h5⟩ := valueItem_none.mpr h2
      exact ⟨_, _, .endedValue h1 h3 h4 h5, rfl⟩
    · exact ⟨_, _, .endedQuoted h1 h2 h3, rfl⟩
    · exact ⟨_, _, .endedUnquoted h1 h2 h3 h4, rfl⟩
    · exact ⟨_, _, .endedEscape h3 ((backslash_last h1).mpr h2) h1, rfl⟩
    · exact ⟨_, _, .endedName h3 h4 h1, rfl⟩

/-- **The content ends where a compound selector is required** (css.syntax.unexpected-eof): at the start of a
    complex selector (also after `,` or `(`), or after a combinator with which one begins, the code is
    `unexpected_eof`, not `css_expected_identifier`. (`unexpected_eof` has the same for the end after a
    simple selector and a combinator.) -/
theorem compound_at_end {a : Bool} {q : Nat} (h : At S c (.complex a) q ∨ At S c (.lead a) q)
    (hq : S.size ≤ q) : cssCode S c = some "unexpected_eof" :=
  unexpected_eof.mpr ⟨q, .inl ⟨hq, a, h.elim .inl fun h => .inr (.inl h)⟩⟩

/-- **Where a value is read** (css.syntax.unexpected-eof): the prelude of an at-rule, after its name; an item of a
    block from its start, which decides whether it is a rule; the value of a declaration; and the rest of a
    value after an item of it. -/
theorem value_place {q : Nat} (h : At S c .value q) :
    (∃ p, At S c .atRule p ∧ run S (.ref NT.CssIdentifier) (p + 1) = some q) ∨
    (At S c .blockItem q ∧ S[q]? ≠ some 64) ∨
    (∃ p, At S c .declaration p ∧ DeclValue S p q) ∨
    (∃ p, At S c .value p ∧ run S (.ref NT.CssValueItem) p = some q) := by
  cases h with
  | step h1 h2 =>
    cases h2 with
    | prelude h => exact .inl ⟨_, h1, h⟩
    | lookahead h => exact .inr (.inl ⟨h1, h⟩)
    | declValue h => exact .inr (.inr (.inl ⟨_, h1, h⟩))
    | valueItem h => exact .inr (.inr (.inr ⟨_, h1, h⟩))

/-- **A string or URL that has no end** (css.syntax.unexpected-eof), in terms of what is inside it (`Inside`,
    `inside_iff`): `StringOpen` holds at a quote if and only if no position ends the string that begins there,
    and `urlOpen_iff_never` says the same for a URL. -/
theorem stringOpen_iff {p : Nat} (hu : run S (.ref NT.CssValueUrlOpen) p = none) {q : Nat}
    (hq : q = 39 ∨ q = 34) (hp : S[p]? = some q) :
    StringOpen S p ↔ ∀ j, ¬ Inside S (.string q) (p + 1) j := by
  have hu : run S (.ref 147) p = none := hu
  have h1 : (run S (.ref 145) p).isSome = true := by
    rw [r145, hu]; rcases hq with rfl | rfl <;> simp [clsStep, hp, inRanges]
  have h2 : run S (.ref 146) p = run S (.ref (Where.string q).nt) (p + 1) := by
    rw [r146, hu]
    rcases hq with rfl | rfl <;> simp [ch, hp, Where.nt]
  have h3 : ∀ j, run S (.ref (Where.string q).nt) (p + 1) = some j ↔ Inside S (.string q) (p + 1) j :=
    fun j => inside_iff (q := .string q) hq (p + 1) j
  unfold StringOpen
  constructor
  · rintro ⟨-, h⟩ j hj
    have h : run S (.ref 146) p = none := h
    rw [h2, (h3 j).mpr hj] at h; cases h
  · intro h
    refine ⟨h1, ?_⟩
    show run S (.ref 146) p = none
    rw [h2]
    cases h4 : run S (.ref (Where.string q).nt) (p + 1) with
    | none => rfl
    | some j => exact absurd ((h3 j).mp h4) (h j)

/-- **A URL that has no end** (css.syntax.unexpected-eof), as `stringOpen_iff`: `i` is the position after `url(`. -/
theorem urlOpen_iff_never {p i : Nat} (hu : run S (.ref NT.CssValueUrlOpen) p = some i) :
    StringOpen S p ↔ ∀ j, ¬ Inside S .url i j := by
  have hu : run S (.ref 147) p = some i := hu
  have hq : S[p]? ≠ some 39 ∧ S[p]? ≠ some 34 := by
    rcases url_start hu with h | h | h <;> simp [h]
  have h2 : run S (.ref 146) p = run S (.ref 149) i := by
    rw [r146, hu, ch_none.mpr hq.1, ch_none.mpr hq.2]; simp
  have h3 : ∀ j, run S (.ref 149) i = some j ↔ Inside S .url i j := fun j => inside_iff (q := .url) trivial i j
  unfold StringOpen
  constructor
  · rintro ⟨-, h⟩ j hj
    have h : run S (.ref 146) p = none := h
    rw [h2, (h3 j).mpr hj] at h; cases h
  · intro h
    refine ⟨by show (run S (.ref 145) p).isSome = true; rw [r145, hu]; rfl, ?_⟩
    show run S (.ref 146) p = none
    rw [h2]
    cases h4 : run S (.ref 149) i with
    | none => rfl
    | some j => exact absurd ((h3 j).mp h4) (h j)

/-! ## Acceptance, and the component -/

/-- **A code exactly for the contents that the grammar does not read** (css.syntax.accept,
    sec-style-sheet-syntax-errors): for every text, there is no code if and only if `Css`, matched from `c`, ends at
    `</style` or at the end of the text. -/
theorem cssCode_none_iff : cssCode S c = none ↔
    ∃ e, run S (.ref NT.Css) c = some e ∧ (S.size ≤ e ∨ EndTag S e) := by
  rw [← cssStop_none_iff]; simp [cssCode]

/-- Every code is one of the five codes of sec-style-sheet-syntax-errors. -/
theorem cssCode_cases {code : String} (h : cssCode S c = some code) :
    code ∈ ["css_expected_identifier", "css_selector_invalid", "css_empty_declaration", "expected_token",
      "unexpected_eof"] := by
  obtain ⟨r, _, _, rfl⟩ := (cssCode_iff _).mp h
  cases r <;> simp [Reason.code]

/-- **A component whose top-level `style` element has a code is rejected** (css.syntax.accept,
    sec-style-sheet-syntax-errors): the start tag of the element is at `i`, after items that `Component` reads
    (`ItemsTo`), and the content begins at `c`; whatever follows and whatever the external nonterminals answer,
    `Component` matches no text that goes beyond the start tag. -/
theorem component_rejected {X : Ext} {i : Nat} {code : String} (hi : ItemsTo S X 0 i)
    (hs : run S styleStart i = some c) (h : cssCode S c = some code) (k : Nat) (hk : i < k) :
    ¬ Match grammar S X (.ref goal) 0 [] (some (k, [])) := by
  rw [component_at_style hi hs k hk]
  rintro ⟨m, j, h1, h2, -⟩
  have : cssCode S c = none := by
    refine cssCode_none_iff.mpr ⟨m, h1, .inr ?_⟩
    unfold styleEnd at h2
    rw [run_seq (by decide +kernel)] at h2
    obtain ⟨p, hp, _⟩ := Option.bind_eq_some_iff.mp h2
    rw [run_lit] at hp
    unfold EndTag
    unfold litStep at hp
    split at hp
    · assumption
    · cases hp
  rw [this] at h; cases h

end

end SvelteSyntax.Pkg17Styling02
