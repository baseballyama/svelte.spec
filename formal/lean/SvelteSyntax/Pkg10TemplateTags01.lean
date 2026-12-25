/-
  Annex D.4 (SvelteSyntax), work package 10-template-tags-01: the acceptance of the snippet block
  and of the template tags (html-tag.syntax, render.syntax, const.syntax, debug.syntax, decl.syntax,
  snippet.syntax).

  The form of a construct is a list of parts (`Part`): a literal, white space, an external
  nonterminal, or a nonterminal whose own clause gives its form. `Form` says that the text from `i`
  to `j` consists of the parts, without reference to Match: a literal is the code points at a
  position (`TextAt`), white space is a longest run of the code points of sec-white-space
  (`Pkg00Front01.WsRun`), and an external nonterminal is the answer of the oracle.

  `production_iff` proves, for a production that is a sequence of parts, that Match of the
  generated grammar matches from `i` to `j` exactly when the text has the form, and gives its
  parse tree. `Reads` states what it means that a construct is accepted where it stands: `Node`
  reads it (no earlier alternative of the ordered choices takes the text), and every content of
  the grammar (`Fragment`, the content of an element that a start tag can close, and the top level
  of the component) continues after it with the results that it has from there, so the construct
  never makes the source text rejected. `Reads.accepted` carries it to `Int.syntaxErrorInt`, the
  function that the commands run.

  See spec/93-annex-d-formal/04-syntax.md.
-/
import SvelteSyntax.Pkg00Front01
import SvelteSyntax.SyntaxIntErrors

namespace SvelteSyntax.Pkg10TemplateTags01

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Pkg00Front01

/-! ## The form of a construct -/

/-- The code points of a literal terminal (sec-grammar-notation-expressions). -/
def cps (s : String) : List Nat := s.toList.map Char.toNat

/-- The text `s` stands at the position `i` of the source text: each of its code points is at its
    place (sec-grammar-notation-semantics). -/
def TextAt (S : Array Nat) (i : Nat) (s : String) : Prop :=
  ∀ k (h : k < (cps s).length), S[i + k]? = some (cps s)[k]

/-- A part of a production of chapter 10: a literal, optional white space `_`, required white
    space `__`, an external nonterminal, or a nonterminal (sec-grammar-notation-expressions). -/
inductive Part where
  | text (s : String)
  | ws
  | ws1
  | ext (x : External)
  | nt (n : Nat)

section
variable (S : Array Nat) (X : Ext) (Γ : Env)

/-- What it means that a part is the text from `i` to `j`, with the parse trees `F` of the part
    (sec-grammar-notation-semantics, sec-white-space, sec-external-nonterminals-conventions). A
    nonterminal is described by its own clause; `Γ` is the environment of the construct around,
    which matters only for the end tag of an element (sec-grammar-notation-captures). -/
def Part.Holds : Part → Nat → Nat → Forest → Prop
  | .text s, i, j, F => TextAt S i s ∧ j = i + (cps s).length ∧ F = []
  | .ws, i, j, F => WsRun S i j ∧ F = []
  | .ws1, i, j, F => (WsRun S i j ∧ i < j) ∧ F = []
  | .ext x, i, j, F => X x i = some j ∧ F = [.ext x i j]
  | .nt n, i, j, F => MatchT grammar S X (.ref n) i Γ (some (j, Γ, F))

/-- The text from `i` to `j` consists of the parts, one after the other, with the parse trees `F`
    (sec-match step 7). -/
def Form : List Part → Nat → Nat → Forest → Prop
  | [], i, j, F => j = i ∧ F = []
  | p :: ps, i, j, F => ∃ m F₁ F₂, p.Holds S X Γ i m F₁ ∧ Form ps m j F₂ ∧ F = F₁ ++ F₂

end

/-- The expression of the grammar notation that a part is written with
    (sec-grammar-notation-expressions). -/
def Part.expr : Part → Expr
  | .text s => .lit (cps s) false
  | .ws => .ref NT.OptionalWhiteSpace
  | .ws1 => .ref NT.RequiredWhiteSpace
  | .ext x => .ext x
  | .nt n => .ref n

/-- The parsing expression of a sequence of parts, right-nested (sec-match step 7). -/
def seqOf : List Part → Expr
  | [] => .lit [] false
  | [p] => p.expr
  | p :: ps => .seq p.expr (seqOf ps)

section
variable {S : Array Nat} {X : Ext} {Γ Γ' : Env}

/-! ## Literals -/

/-- The comparison of Match is the text at the position (sec-match step 1). -/
theorem litAt_iff (cs : List Nat) (i : Nat) :
    litAt S false cs i = true ↔ ∀ k (h : k < cs.length), S[i + k]? = some cs[k] := by
  induction cs generalizing i with
  | nil => simp [litAt]
  | cons c cs ih =>
    unfold litAt
    constructor
    · intro h k hk
      split at h
      · rename_i d hd
        simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨rfl, h⟩ := h
        cases k with
        | zero => simpa using hd
        | succ k =>
          have := (ih (i + 1)).mp h k (by simpa using hk)
          simpa [Nat.add_assoc, Nat.add_comm 1 k] using this
      · cases h
    · intro h
      have h0 := h 0 (by simp)
      simp only [Nat.add_zero, List.getElem_cons_zero] at h0
      rw [h0]
      simp only [Bool.false_eq_true, ite_false, beq_self_eq_true, Bool.true_and]
      refine (ih (i + 1)).mpr fun k hk => ?_
      have := h (k + 1) (by simpa using hk)
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using this

theorem litStep_iff (s : String) (i j : Nat) :
    litStep S (cps s) false i = some j ↔ TextAt S i s ∧ j = i + (cps s).length := by
  unfold litStep TextAt
  rw [← litAt_iff]
  split
  · rename_i h; simp [h, eq_comm]
  · rename_i h; simp [h]

theorem litStep_none {s : String} {i : Nat} (h : ¬ TextAt S i s) :
    litStep S (cps s) false i = none := by
  cases hl : litStep S (cps s) false i with
  | none => rfl
  | some j => exact absurd ((litStep_iff s i j).mp hl).1 h

/-- Two texts at one position agree where both have a code point
    (sec-grammar-notation-semantics). -/
theorem TextAt.agree {i : Nat} {a b : String} (ha : TextAt S i a) (hb : TextAt S i b) (k : Nat)
    (h1 : k < (cps a).length) (h2 : k < (cps b).length) : (cps a)[k] = (cps b)[k] := by
  have := (ha k h1).symm.trans (hb k h2)
  simpa using this

/-- The first code point of a text (sec-grammar-notation-semantics). -/
theorem TextAt.head {i : Nat} {a : String} (ha : TextAt S i a) (h : 0 < (cps a).length) :
    S[i]? = some (cps a)[0] := by simpa using ha 0 h

/-! ## White space with parse trees -/

/-- The repetition of a character class has no parse trees (sec-grammar-notation-goal). -/
theorem star_cls_forest {g : Grammar} {e : Expr} {i : Nat} {r : Option (Nat × Env × Forest)}
    (h : MatchT g S X e i Γ r) :
    ∀ {neg rs}, (e = .cls neg rs ∨ e = .star (.cls neg rs) ∨ e = .plus (.cls neg rs) ∨
      e = .seq (.cls neg rs) (.star (.cls neg rs))) → ∀ p, r = some p → p.2.2 = [] := by
  induction h with
  | cls => intro _ _ _ p hp; simp only [Option.map_eq_some_iff] at hp; obtain ⟨_, _, rfl⟩ := hp; rfl
  | seqFail => intro _ _ _ p hp; cases hp
  | seqOk _ _ ih1 ih2 =>
    intro neg rs he p hp
    rcases he with he | he | he | he <;> cases he
    simp only [Option.map_eq_some_iff] at hp
    obtain ⟨q, rfl, rfl⟩ := hp
    have h1 : _ = [] := ih1 (.inl rfl) _ rfl
    have h2 := ih2 (.inr (.inl rfl)) _ rfl
    simp only at h1 h2 ⊢
    rw [h1, h2]; rfl
  | starDone => intro _ _ _ p hp; cases hp; rfl
  | starStep _ _ ih1 ih2 =>
    intro neg rs he p hp
    rcases he with he | he | he | he <;> cases he
    simp only [Option.map_eq_some_iff] at hp
    obtain ⟨q, rfl, rfl⟩ := hp
    have h1 : _ = [] := ih1 (.inl rfl) _ rfl
    have h2 := ih2 (.inr (.inl rfl)) _ rfl
    simp only at h1 h2 ⊢
    rw [h1, h2]; rfl
  | plus _ ih =>
    intro neg rs he p hp
    rcases he with he | he | he | he <;> cases he
    exact ih (.inr (.inr (.inr rfl))) p hp
  | _ => intro _ _ he; rcases he with he | he | he | he <;> cases he

/-- `_` and `__` have no parse trees (sec-grammar-notation-productions, sec-white-space-syntax). -/
theorem ws_forest {n i : Nat} {p : Nat × Env × Forest}
    (hn : n = NT.OptionalWhiteSpace ∨ n = NT.RequiredWhiteSpace)
    (h : MatchT grammar S X (.ref n) i Γ (some p)) : p.2.2 = [] := by
  have hh : grammar.hidden n = true := by rcases hn with rfl | rfl <;> decide +kernel
  generalize he : Expr.ref n = e at h
  generalize hr : some p = r at h
  cases h with
  | @ref m b _ _ r hb hm =>
    cases he
    cases r with
    | none => cases hr
    | some q =>
      cases hr
      simp only [Grammar.node, hh, ite_true]
      rcases hn with rfl | rfl
      · rw [optional_rule] at hb; cases hb
        exact star_cls_forest hm (.inr (.inl rfl)) _ rfl
      · rw [required_rule] at hb; cases hb
        exact star_cls_forest hm (.inr (.inr (.inl rfl))) _ rfl
  | _ => cases he

/-- A match with a parse forest of a given Match (sec-match). -/
theorem toT {e : Expr} {i j : Nat} (h : Match grammar S X e i Γ (some (j, Γ'))) :
    ∃ F, MatchT grammar S X e i Γ (some (j, Γ', F)) := by
  obtain ⟨r, hr, hs⟩ := h.toMatchT
  match r, hs with
  | some (a, b, F), hs => simp only [strip, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
                          obtain ⟨rfl, rfl⟩ := hs; exact ⟨F, hr⟩

/-- A failure with parse forests is a failure (sec-match). -/
theorem toT_none {e : Expr} {i : Nat} (h : Match grammar S X e i Γ none) :
    MatchT grammar S X e i Γ none := by
  obtain ⟨r, hr, hs⟩ := h.toMatchT
  cases r with
  | none => exact hr
  | some _ => simp [strip] at hs

/-- A successful match of a nonterminal keeps the environment (sec-match step 3). -/
theorem ref_env {n i j : Nat} {F : Forest}
    (h : MatchT grammar S X (.ref n) i Γ (some (j, Γ', F))) : Γ' = Γ := by
  generalize he : Expr.ref n = e at h
  generalize hr : some (j, Γ', F) = r at h
  cases h with
  | @ref m b _ _ r hb hm => cases r <;> cases hr; rfl
  | _ => cases he

/-! ## A production that is a sequence of parts -/

/-- **A part of a production is matched exactly on its form** (sec-match steps 1, 3 and 4,
    sec-white-space-syntax). -/
theorem part_iff (p : Part) (i j : Nat) (F : Forest) :
    MatchT grammar S X p.expr i Γ (some (j, Γ', F)) ↔ Γ' = Γ ∧ p.Holds S X Γ i j F := by
  cases p with
  | text s =>
    constructor
    · intro h
      generalize hr : some (j, Γ', F) = r at h
      cases h with
      | lit =>
        cases hl : litStep S (cps s) false i with
        | none => rw [hl] at hr; cases hr
        | some k =>
          rw [hl] at hr; cases hr
          exact ⟨rfl, ((litStep_iff s i _).mp hl).1, ((litStep_iff s i _).mp hl).2, rfl⟩
    · rintro ⟨rfl, h1, h2, rfl⟩
      have := MatchT.lit (g := grammar) (S := S) (X := X) (cps := cps s) (ci := false) (i := i) (Γ := Γ')
      rwa [(litStep_iff s i j).mpr ⟨h1, h2⟩] at this
  | ext x =>
    constructor
    · intro h
      generalize hr : some (j, Γ', F) = r at h
      cases h with
      | ext =>
        cases hl : X x i with
        | none => rw [hl] at hr; cases hr
        | some k => rw [hl] at hr; cases hr; exact ⟨rfl, hl, rfl⟩
    · rintro ⟨rfl, h1, rfl⟩
      have := MatchT.ext (g := grammar) (S := S) (X := X) (x := x) (i := i) (Γ := Γ')
      rwa [h1] at this
  | nt n =>
    constructor
    · intro h; cases ref_env h; exact ⟨rfl, h⟩
    · rintro ⟨rfl, h⟩; exact h
  | ws =>
    constructor
    · intro h
      obtain ⟨k, hk, hw⟩ := (optional_iff _ _ _).mp h.toMatch
      simp only [strip, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hk
      obtain ⟨rfl, rfl⟩ := hk
      exact ⟨rfl, hw, ws_forest (.inl rfl) h⟩
    · rintro ⟨rfl, hw, rfl⟩
      obtain ⟨F, hF⟩ := toT ((optional_iff (S := S) (X := X) i Γ' _).mpr ⟨j, rfl, hw⟩)
      have : F = [] := ws_forest (.inl rfl) hF
      exact this ▸ hF
  | ws1 =>
    constructor
    · intro h
      rcases (required_iff _ _ _).mp h.toMatch with ⟨k, hk, hlt, hw⟩ | ⟨hk, _⟩
      · simp only [strip, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hk
        obtain ⟨rfl, rfl⟩ := hk
        exact ⟨rfl, ⟨hw, hlt⟩, ws_forest (.inr rfl) h⟩
      · simp [strip] at hk
    · rintro ⟨rfl, ⟨hw, hlt⟩, rfl⟩
      obtain ⟨F, hF⟩ := toT ((required_iff (S := S) (X := X) i Γ' _).mpr (.inl ⟨j, rfl, hlt, hw⟩))
      have : F = [] := ws_forest (.inr rfl) hF
      exact this ▸ hF

/-- A sequence of two expressions (sec-match step 7). -/
theorem seq_iff {a b : Expr} {i j : Nat} {F : Forest} :
    MatchT grammar S X (.seq a b) i Γ (some (j, Γ', F)) ↔
      ∃ m Γ₁ F₁ F₂, MatchT grammar S X a i Γ (some (m, Γ₁, F₁)) ∧
        MatchT grammar S X b m Γ₁ (some (j, Γ', F₂)) ∧ F = F₁ ++ F₂ := by
  constructor
  · intro h
    generalize hr : some (j, Γ', F) = r at h
    cases h with
    | seqFail => cases hr
    | @seqOk _ _ _ _ m Γ₁ F₁ r h1 h2 =>
      cases r with
      | none => cases hr
      | some q => cases hr; exact ⟨m, Γ₁, F₁, _, h1, h2, rfl⟩
  · rintro ⟨m, Γ₁, F₁, F₂, h1, h2, rfl⟩
    exact .seqOk h1 h2

/-- **A sequence of parts is matched exactly on its form** (sec-match step 7), with the parse
    trees of the parts. -/
theorem seqOf_iff (ps : List Part) (i j : Nat) (F : Forest) :
    MatchT grammar S X (seqOf ps) i Γ (some (j, Γ', F)) ↔ Γ' = Γ ∧ Form S X Γ ps i j F := by
  induction ps generalizing i F with
  | nil =>
    constructor
    · intro h
      generalize hr : some (j, Γ', F) = r at h
      cases h with
      | lit => simp [litStep, litAt] at hr; obtain ⟨rfl, rfl, rfl⟩ := hr; exact ⟨rfl, rfl, rfl⟩
    · rintro ⟨rfl, rfl, rfl⟩
      simpa [seqOf, litStep, litAt] using
        MatchT.lit (g := grammar) (S := S) (X := X) (cps := []) (ci := false) (i := j) (Γ := Γ')
  | cons p ps ih =>
    cases ps with
    | nil =>
      rw [seqOf, part_iff]
      simp only [Form]
      constructor
      · rintro ⟨h, h'⟩; exact ⟨h, j, F, [], h', ⟨rfl, rfl⟩, by simp⟩
      · rintro ⟨h, m, F₁, F₂, h', ⟨rfl, rfl⟩, rfl⟩; exact ⟨h, by simpa using h'⟩
    | cons q ps =>
      rw [seqOf, seq_iff]
      · constructor
        · rintro ⟨m, Γ₁, F₁, F₂, h1, h2, rfl⟩
          obtain ⟨rfl, h1⟩ := (part_iff _ _ _ _).mp h1
          obtain ⟨rfl, h2⟩ := (ih _ _).mp h2
          exact ⟨rfl, m, F₁, F₂, h1, h2, rfl⟩
        · rintro ⟨rfl, m, F₁, F₂, h1, h2, rfl⟩
          exact ⟨m, _, F₁, F₂, (part_iff _ _ _ _).mpr ⟨rfl, h1⟩, (ih _ _).mpr ⟨rfl, h2⟩, rfl⟩
      · simp

/-- A nonterminal that is not hidden, by its definition (sec-match step 3,
    sec-grammar-notation-goal). -/
theorem ref_iff {n : Nat} {b : Expr} (hb : grammar.rules[n]? = some b)
    (hv : grammar.hidden n = false) {i j : Nat} {F : Forest} :
    MatchT grammar S X (.ref n) i Γ (some (j, Γ', F)) ↔
      Γ' = Γ ∧ ∃ Γ₁ F₀, MatchT grammar S X b i Γ (some (j, Γ₁, F₀)) ∧ F = [.node n i j F₀] := by
  constructor
  · intro h
    generalize he : Expr.ref n = e at h
    generalize hr : some (j, Γ', F) = r at h
    cases h with
    | @ref m b' _ _ r hb' hm =>
      cases he
      rw [hb] at hb'; cases hb'
      cases r with
      | none => cases hr
      | some q => cases hr; exact ⟨rfl, _, _, hm, by simp [Grammar.node, hv]⟩
    | _ => cases he
  · rintro ⟨rfl, Γ₁, F₀, h, rfl⟩
    simpa [Grammar.node, hv] using MatchT.ref hb h

/-- **A production that is a sequence of parts matches exactly the texts of its form**
    (sec-match, sec-grammar-notation-productions): for every source text, all answers of the
    external nonterminals and every environment, with the parse tree. -/
theorem production_iff {n : Nat} {ps : List Part} (hb : grammar.rules[n]? = some (seqOf ps))
    (hv : grammar.hidden n = false) (i j : Nat) (F : Forest) :
    MatchT grammar S X (.ref n) i Γ (some (j, Γ', F)) ↔
      Γ' = Γ ∧ ∃ F₀, Form S X Γ ps i j F₀ ∧ F = [.node n i j F₀] := by
  rw [ref_iff hb hv]
  constructor
  · rintro ⟨rfl, Γ₁, F₀, h, rfl⟩
    exact ⟨rfl, F₀, ((seqOf_iff _ _ _ _).mp h).2, rfl⟩
  · rintro ⟨rfl, F₀, h, rfl⟩
    exact ⟨rfl, _, F₀, (seqOf_iff _ _ _ _).mpr ⟨rfl, h⟩, rfl⟩

/-! ## Expressions that cannot begin at a code point -/

/-- Whether `e` fails wherever the code point `c` stands, from the terminals that can begin a match
    of it, where `refs` says it for the nonterminals (sec-match). -/
def noStartWith (c : Nat) (refs : Nat → Bool) : Expr → Bool
  | .lit (d :: _) false => d != c
  | .cls neg rs => inRanges c rs == neg
  | .seq a _ => noStartWith c refs a
  | .choice a b => noStartWith c refs a && noStartWith c refs b
  | .capture _ e => noStartWith c refs e
  | .plus e => noStartWith c refs e
  | .and e => noStartWith c refs e
  | .ref k => refs k
  | _ => false

/-- `noStartWith`, following at most `n` nested nonterminals (sec-match). -/
def noStart (c : Nat) : Nat → Expr → Bool
  | 0 => noStartWith c fun _ => false
  | n + 1 => noStartWith c fun k => match grammar.rules[k]? with
    | some b => noStart c n b
    | none => false

theorem noStartWith_sound {c i : Nat} (hi : S[i]? = some c) {refs : Nat → Bool}
    (hr : ∀ k Γ, refs k = true → Match grammar S X (.ref k) i Γ none) (e : Expr) (Γ : Env)
    (h : noStartWith c refs e = true) : Match grammar S X e i Γ none := by
  induction e generalizing Γ with
  | lit ds ci =>
    match ds, ci with
    | d :: ds, false =>
      have hl : litStep S (d :: ds) false i = none := by
        have : (c == d) = false := by
          have h : (d != c) = true := h
          simp only [bne_iff_ne, ne_eq] at h
          simp only [beq_eq_false_iff_ne, ne_eq]
          exact fun e => h e.symm
        unfold litStep litAt
        rw [hi]
        simp only [Bool.false_eq_true, ite_false, this, Bool.false_and]
      simpa [hl] using Match.lit (g := grammar) (S := S) (X := X) (cps := d :: ds) (ci := false) (i := i) (Γ := Γ)
    | [], _ | _ :: _, true => simp [noStartWith] at h
  | cls neg rs =>
    have hl : clsStep S neg rs i = none := by
      simp only [noStartWith, beq_iff_eq] at h
      simp [clsStep, hi, h]
    simpa [hl] using Match.cls (g := grammar) (S := S) (X := X) (neg := neg) (rs := rs) (i := i) (Γ := Γ)
  | seq a b iha _ => exact .seqFail (iha Γ h)
  | choice a b iha ihb =>
    simp only [noStartWith, Bool.and_eq_true] at h
    exact .choiceNext (iha Γ h.1) (ihb Γ h.2)
  | capture x e ih => exact Match.capture (r := none) (ih Γ h)
  | plus e ih => exact .plus (.seqFail (ih Γ h))
  | and e ih => exact Match.and (r := none) (ih Γ h)
  | ref k => exact hr k Γ h
  | _ => simp [noStartWith] at h

/-- **`noStart` is failure of Match** (sec-match): where the code point `c` stands. -/
theorem noStart_sound {c i : Nat} (hi : S[i]? = some c) (n : Nat) (e : Expr) (Γ : Env)
    (h : noStart c n e = true) : Match grammar S X e i Γ none := by
  induction n generalizing e Γ with
  | zero => exact noStartWith_sound hi (fun _ _ h => by cases h) e Γ h
  | succ n ih =>
    refine noStartWith_sound hi (fun k Γ hk => ?_) e Γ h
    split at hk
    · rename_i b hb; exact Match.ref (r := none) hb (ih b Γ hk)
    · cases hk

/-- Whether the production of `n` begins with `{`, white space and the literal `s`
    (sec-blocks-syntax, sec-special-tags-syntax). -/
def opensWith (n : Nat) (s : String) : Bool :=
  match grammar.rules[n]? with
  | some (.seq (.lit b false) (.seq (.ref w) (.seq (.lit c false) _))) =>
    b == [123] && w == NT.OptionalWhiteSpace && c == cps s
  | _ => false

/-- A production that begins with `{`, white space and a literal fails where another text stands
    after the white space (sec-match step 7). -/
theorem tag_fails {n : Nat} {s : String} (ho : opensWith n s = true) {i k : Nat} (hi : S[i]? = some 123) (hk : WsRun S (i + 1) k)
    (hs : ¬ TextAt S k s) : Match grammar S X (.ref n) i Γ none := by
  obtain ⟨e, hb⟩ : ∃ e, grammar.rules[n]? = some (.seq (.lit [123] false)
      (.seq (.ref NT.OptionalWhiteSpace) (.seq (.lit (cps s) false) e))) := by
    unfold opensWith at ho
    split at ho
    · rename_i b w c e hb
      simp only [Bool.and_eq_true, beq_iff_eq] at ho
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ho
      exact ⟨e, hb⟩
    · cases ho
  have h1 : Match grammar S X (.lit [123] false) i Γ (some (i + 1, Γ)) := by
    have : litStep S [123] false i = some (i + 1) := by simp [litStep, litAt, hi]
    simpa [this] using Match.lit (g := grammar) (S := S) (X := X) (cps := [123]) (ci := false) (i := i) (Γ := Γ)
  have h2 : Match grammar S X (.ref NT.OptionalWhiteSpace) (i + 1) Γ (some (k, Γ)) :=
    (optional_iff _ _ _).mpr ⟨k, rfl, hk⟩
  have h3 : Match grammar S X (.lit (cps s) false) k Γ none := by
    simpa [litStep_none hs] using
      Match.lit (g := grammar) (S := S) (X := X) (cps := cps s) (ci := false) (i := k) (Γ := Γ)
  exact Match.ref (r := none) hb (.seqOk h1 (.seqOk h2 (.seqFail h3)))

end

end SvelteSyntax.Pkg10TemplateTags01
