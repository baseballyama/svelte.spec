/-
  Annex D.4 (SvelteSyntax), work package 09-control-flow-03: the texts of the if, each, key and
  await blocks (if.syntax, each.syntax, key.syntax, await.syntax).

  `IfText`, `EachText`, `KeyText` and `AwaitText` say which texts are blocks, as positions of the
  literals, the white space, the expressions, the patterns and the fragments (`Parts`, from the
  `Form` of package 10-template-tags-01). They have no ordered choice, no lookahead and no
  repetition that takes as much as it can: a clause is there or it is not. `if_iff`, `each_iff`,
  `key_iff` and `await_iff` prove that the productions of the generated grammar match exactly
  these texts, so a production that lost a clause, a place for white space or an order of the
  clauses would not satisfy them.
-/
import SvelteSyntax.Pkg10TemplateTags01Tags
import SvelteSyntax.Pkg09ControlFlow03Dead

namespace SvelteSyntax.Pkg09ControlFlow03

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Pkg00Front01
open SvelteSyntax.Pkg09ControlFlow01 (Answers seqTo ref_some seq_some r66 r67 r68 r69 r70 r71 r72 r73 r74 r75
  r76 r77 r78 r79 r80 r81 r82 r83 r84 r85)
open SvelteSyntax.Pkg10TemplateTags01 (Part Form TextAt cps seqOf part_iff toT opensWith tag_fails)

/-! ## The texts -/

section
variable (S : Array Nat) (X : Ext) (Γ : Env)

/-- The text from `i` to `j` consists of the parts, one after the other
    (`Pkg10TemplateTags01.Form`, sec-match step 7). -/
def Parts (ps : List Part) (i j : Nat) : Prop := ∃ F, Form S X Γ ps i j F

/-- A fragment (sec-fragments-syntax). -/
def frag : Part := .nt NT.Fragment

/-- A tag without a value, from `{` to `}`: `{:else}`, `{/if}` (sec-blocks-syntax). -/
def bare (s : String) : List Part := [.text "{", .ws, .text s, .ws, .text "}"]

/-- `{#if` or `{#key` with the expression, and the fragment after the tag. -/
def withExpr (s : String) : List Part :=
  [.text "{", .ws, .text s, .ws1, .ext .expression, .ws, .text "}", frag]

/-- `{:else if expression}` and its fragment (sec-if-block-syntax). -/
def elseIfParts : List Part :=
  [.text "{", .ws, .text ":else", .ws1, .text "if", .ws1, .ext .expression, .ws, .text "}", frag]

/-- What follows the first fragment of an if block (if.syntax): any number of `{:else if}` clauses,
    then at most one `{:else}` clause, then `{/if}`. -/
inductive IfRest : Nat → Nat → Prop
  | close {i j} : Parts S X Γ (bare "/if") i j → IfRest i j
  | elseIf {i m j} : Parts S X Γ elseIfParts i m → IfRest m j → IfRest i j
  | else_ {i m j} : Parts S X Γ (bare ":else" ++ [frag]) i m → Parts S X Γ (bare "/if") m j → IfRest i j

/-- **The text from `i` to `j` is an if block** (if.syntax). -/
def IfText (i j : Nat) : Prop := ∃ m, Parts S X Γ (withExpr "#if") i m ∧ IfRest S X Γ m j

/-- **The text from `i` to `j` is a key block** (key.syntax). -/
def KeyText (i j : Nat) : Prop := ∃ m, Parts S X Γ (withExpr "#key") i m ∧ Parts S X Γ (bare "/key") m j

/-- A part of a construct that may be left out. -/
def Maybe (P : Nat → Nat → Prop) (i j : Nat) : Prop := P i j ∨ j = i

/-- `as` and the context pattern (sec-each-block-syntax). -/
def asParts : List Part := [.text "as", .ws1, .ext .pattern]
/-- `,` and the index (sec-each-block-syntax). -/
def indexParts : List Part := [.ws, .text ",", .ws, .nt NT.Identifier]
/-- `(`, the key expression and `)` (sec-each-block-syntax). -/
def keyParts : List Part := [.ws, .text "(", .ws, .ext .expression, .ws, .text ")"]

/-- **The text from `i` to `j` is an each block** (each.syntax): the collection, then the context,
    the index and the key in this order, each of them optional, the body, an optional `{:else}`
    clause and `{/each}`. -/
def EachText (i j : Nat) : Prop :=
  ∃ a b c d e f, Parts S X Γ [.text "{", .ws, .text "#each", .ws1, .ext .eachBlockExpression, .ws] i a ∧
    Maybe (Parts S X Γ asParts) a b ∧ Maybe (Parts S X Γ indexParts) b c ∧ Maybe (Parts S X Γ keyParts) c d ∧
    Parts S X Γ [.ws, .text "}", frag] d e ∧ Maybe (Parts S X Γ (bare ":else" ++ [frag])) e f ∧
    Parts S X Γ (bare "/each") f j

/-- What follows `then` or `catch` in the opening tag of an await block, up to `}`
    (sec-await-block-syntax): white space only, or white space, a pattern and white space. -/
def InlineValue (i j : Nat) : Prop :=
  ∃ v, WsRun S i v ∧ (S[v]? = some 125 ∧ j = v ∨
    S[v]? ≠ some 125 ∧ i < v ∧ Parts S X Γ [.ext .pattern, .ws] v j)

/-- A clause `{:then value}` or `{:catch error}` of an await block with its fragment, where the
    value may be left out and then no white space stands before `}` (sec-await-block-syntax). -/
def ValueClause (s : String) (i j : Nat) : Prop :=
  Parts S X Γ [.text "{", .ws, .text s, .text "}", frag] i j ∨
    Parts S X Γ [.text "{", .ws, .text s, .ws1, .ext .pattern, .ws, .text "}", frag] i j

/-- The clauses of an await block whose opening tag has none (sec-await-block-syntax): none, or a
    then and a catch clause, in either order, or one of them. -/
def AwaitClauses (i j : Nat) : Prop :=
  j = i ∨ (∃ m, ValueClause S X Γ ":then" i m ∧ Maybe (ValueClause S X Γ ":catch") m j) ∨
    ∃ m, ValueClause S X Γ ":catch" i m ∧ Maybe (ValueClause S X Γ ":then") m j

/-- What follows the expression of an await block (sec-await-block-syntax): `}` and the pending
    fragment with any clauses, or an inline `then` (`catch`) clause, after which only a catch
    (then) clause may follow. -/
inductive AwaitRest (i j : Nat) : Prop
  | pending {a b} : Parts S X Γ [.text "}", frag] i a → AwaitClauses S X Γ a b →
      Parts S X Γ (bare "/await") b j → AwaitRest i j
  | then_ {a b c d} : Parts S X Γ [.text "then"] i a → InlineValue S X Γ a b → Parts S X Γ [.text "}", frag] b c →
      Maybe (ValueClause S X Γ ":catch") c d → Parts S X Γ (bare "/await") d j → AwaitRest i j
  | catch_ {a b c d} : Parts S X Γ [.text "catch"] i a → InlineValue S X Γ a b → Parts S X Γ [.text "}", frag] b c →
      Maybe (ValueClause S X Γ ":then") c d → Parts S X Γ (bare "/await") d j → AwaitRest i j

/-- **The text from `i` to `j` is an await block** (await.syntax). -/
def AwaitText (i j : Nat) : Prop :=
  ∃ a, Parts S X Γ [.text "{", .ws, .text "#await", .ws1, .ext .expression, .ws] i a ∧ AwaitRest S X Γ a j

end

variable {S : Array Nat} {X : Ext} {Γ Γ' : Env} {i j m k : Nat} {a b e : Expr} {ps : List Part}

/-! ## Match, step by step -/

theorem Parts.nil : Parts S X Γ [] i j ↔ j = i := by simp [Parts, Form]

theorem Parts.cons {p : Part} : Parts S X Γ (p :: ps) i j ↔
    ∃ m, (∃ F, p.Holds S X Γ i m F) ∧ Parts S X Γ ps m j := by
  constructor
  · rintro ⟨F, m, F₁, F₂, h1, h2, -⟩; exact ⟨m, ⟨F₁, h1⟩, F₂, h2⟩
  · rintro ⟨m, ⟨F₁, h1⟩, F₂, h2⟩; exact ⟨_, m, F₁, F₂, h1, h2, rfl⟩

theorem Parts.append {qs : List Part} : Parts S X Γ (ps ++ qs) i j ↔ ∃ m, Parts S X Γ ps i m ∧ Parts S X Γ qs m j := by
  induction ps generalizing i with
  | nil => simp [Parts.nil]
  | cons p ps ih =>
    simp only [List.cons_append, Parts.cons, ih]
    constructor
    · rintro ⟨m, h1, n, h2, h3⟩; exact ⟨n, ⟨m, h1, h2⟩, h3⟩
    · rintro ⟨n, ⟨m, h1, h2⟩, h3⟩; exact ⟨m, h1, n, h2, h3⟩

theorem part_match (p : Part) : Match grammar S X p.expr i Γ (some (j, Γ')) ↔
    Γ' = Γ ∧ ∃ F, p.Holds S X Γ i j F := by
  constructor
  · intro h
    obtain ⟨F, h⟩ := toT h
    obtain ⟨h1, h2⟩ := (part_iff _ _ _ _).mp h
    exact ⟨h1, F, h2⟩
  · rintro ⟨h1, F, h2⟩; exact ((part_iff _ _ _ _).mpr ⟨h1, h2⟩).toMatch

/-- Parts, then an expression (sec-match step 7). -/
theorem parts_then : Match grammar S X (seqTo (ps.map Part.expr) e) i Γ (some (j, Γ')) ↔
    ∃ m, Parts S X Γ ps i m ∧ Match grammar S X e m Γ (some (j, Γ')) := by
  induction ps generalizing i with
  | nil => simp [seqTo, Parts.nil]
  | cons p ps ih =>
    simp only [List.map_cons, seqTo, Parts.cons]
    constructor
    · intro h
      obtain ⟨m, Γ₁, h1, h2⟩ := seq_some h
      obtain ⟨rfl, h1⟩ := (part_match p).mp h1
      obtain ⟨n, h3, h4⟩ := ih.mp h2
      exact ⟨n, ⟨m, h1, h3⟩, h4⟩
    · rintro ⟨n, ⟨m, h1, h3⟩, h4⟩
      exact .seqOk ((part_match p).mpr ⟨rfl, h1⟩) (ih.mpr ⟨n, h3, h4⟩)

/-- Parts alone. -/
theorem parts_only (p : Part) : Match grammar S X (seqTo (ps.map Part.expr) p.expr) i Γ (some (j, Γ')) ↔
    Γ' = Γ ∧ Parts S X Γ (ps ++ [p]) i j := by
  rw [parts_then, Parts.append]
  constructor
  · rintro ⟨m, h1, h2⟩
    obtain ⟨rfl, h2⟩ := (part_match p).mp h2
    exact ⟨rfl, m, h1, Parts.cons.mpr ⟨j, h2, Parts.nil.mpr rfl⟩⟩
  · rintro ⟨rfl, m, h1, h2⟩
    obtain ⟨n, h2, h3⟩ := Parts.cons.mp h2
    cases Parts.nil.mp h3
    exact ⟨m, h1, (part_match p).mpr ⟨rfl, h2⟩⟩

/-- A nonterminal, by its definition (sec-match step 3). -/
theorem ref_match {n : Nat} (hb : grammar.rules[n]? = some b) : Match grammar S X (.ref n) i Γ (some (j, Γ')) ↔
    Γ' = Γ ∧ ∃ Γ₁, Match grammar S X b i Γ (some (j, Γ₁)) := by
  constructor
  · exact ref_some hb
  · rintro ⟨rfl, Γ₁, h⟩; exact Match.ref (r := some (j, Γ₁)) hb h

/-- A nonterminal whose production is a sequence of parts. -/
theorem ref_parts {n : Nat} {p : Part} (hb : grammar.rules[n]? = some (seqTo (ps.map Part.expr) p.expr)) :
    Match grammar S X (.ref n) i Γ (some (j, Γ')) ↔ Γ' = Γ ∧ Parts S X Γ (ps ++ [p]) i j := by
  rw [ref_match hb]
  constructor
  · rintro ⟨rfl, Γ₁, h⟩; exact ⟨rfl, ((parts_only p).mp h).2⟩
  · rintro ⟨rfl, h⟩; exact ⟨rfl, _, (parts_only p).mpr ⟨rfl, h⟩⟩

theorem opt_match : Match grammar S X (.opt a) i Γ (some (j, Γ')) ↔
    Match grammar S X a i Γ (some (j, Γ')) ∨ (j = i ∧ Γ' = Γ ∧ Match grammar S X a i Γ none) := by
  constructor
  · intro h
    generalize hr : some (j, Γ') = r at h
    cases h with
    | optOk h => cases hr; exact .inl h
    | optNone h => cases hr; exact .inr ⟨rfl, rfl, h⟩
  · rintro (h | ⟨rfl, rfl, h⟩)
    · exact .optOk h
    · exact .optNone h

theorem choice_match : Match grammar S X (.choice a b) i Γ (some (j, Γ')) ↔
    Match grammar S X a i Γ (some (j, Γ')) ∨ (Match grammar S X a i Γ none ∧ Match grammar S X b i Γ (some (j, Γ'))) := by
  constructor
  · intro h
    cases h with
    | choiceOk h => exact .inl h
    | choiceNext h1 h2 => exact .inr ⟨h1, h2⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact .choiceOk h
    · exact .choiceNext h1 h2

/-- An optional nonterminal, then an expression. -/
theorem opt_then {n : Nat} : Match grammar S X (.seq (.opt (.ref n)) e) i Γ (some (j, Γ')) ↔
    ∃ m, (Match grammar S X (.ref n) i Γ (some (m, Γ)) ∨ (m = i ∧ Match grammar S X (.ref n) i Γ none)) ∧
      Match grammar S X e m Γ (some (j, Γ')) := by
  constructor
  · intro h
    obtain ⟨m, Γ₁, h1, h2⟩ := seq_some h
    rcases opt_match.mp h1 with h1 | ⟨rfl, rfl, h1⟩
    · have : Γ₁ = Γ := by
        generalize hr : some (m, Γ₁) = r at h1
        cases h1 with
        | @ref _ _ _ _ r _ _ => cases r <;> simp at hr; exact hr.2
      subst this
      exact ⟨m, .inl h1, h2⟩
    · exact ⟨_, .inr ⟨rfl, h1⟩, h2⟩
  · rintro ⟨m, h1 | ⟨rfl, h1⟩, h2⟩
    · exact .seqOk (.optOk h1) h2
    · exact .seqOk (.optNone h1) h2

/-! ## Tags that exclude one another -/

/-- Two words differ at a place that both have. -/
def differ (s s' : String) : Bool := ((cps s).zip (cps s')).any fun p => p.1 != p.2

theorem differ_text {s s' : String} (hd : differ s s' = true) (h : TextAt S i s) : ¬ TextAt S i s' := by
  intro h'
  simp only [differ, List.any_eq_true, bne_iff_ne, ne_eq] at hd
  obtain ⟨p, hp, hne⟩ := hd
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hp
  simp only [List.length_zip] at hn
  rw [List.getElem_zip] at hne
  exact hne (h.agree h' n (by omega) (by omega))

theorem Parts.text {s : String} (h : Parts S X Γ (.text s :: ps) i j) :
    TextAt S i s ∧ Parts S X Γ ps (i + (cps s).length) j := by
  obtain ⟨m, ⟨F, h1, rfl, -⟩, h2⟩ := Parts.cons.mp h
  exact ⟨h1, h2⟩

theorem Parts.ws (h : Parts S X Γ (.ws :: ps) i j) : ∃ m, WsRun S i m ∧ Parts S X Γ ps m j := by
  obtain ⟨m, ⟨F, h1, -⟩, h2⟩ := Parts.cons.mp h
  exact ⟨m, h1, h2⟩

theorem Parts.ws1 (h : Parts S X Γ (.ws1 :: ps) i j) : ∃ m, WsRun S i m ∧ i < m ∧ Parts S X Γ ps m j := by
  obtain ⟨m, ⟨F, ⟨h1, h3⟩, -⟩, h2⟩ := Parts.cons.mp h
  exact ⟨m, h1, h3, h2⟩

theorem text1 {s : String} {c : Nat} (hc : (cps s)[0]? = some c) (h : TextAt S i s) : S[i]? = some c := by
  obtain ⟨hl, h0⟩ := List.getElem?_eq_some_iff.mp hc
  rw [h.head hl, h0]

theorem Parts.open {s : String} (h : Parts S X Γ (.text "{" :: .ws :: .text s :: ps) i j) :
    S[i]? = some 123 ∧ ∃ u, WsRun S (i + 1) u ∧ TextAt S u s ∧ Parts S X Γ ps (u + (cps s).length) j := by
  obtain ⟨h1, h2⟩ := h.text
  obtain ⟨u, h3, h4⟩ := h2.ws
  obtain ⟨h5, h6⟩ := h4.text
  exact ⟨text1 (by decide) h1, u, h3, h5, h6⟩

/-- At a tag with one word, a production for a tag with another word fails (sec-blocks-syntax). -/
theorem Parts.excludes {s s' : String} {n : Nat} (h : Parts S X Γ (.text "{" :: .ws :: .text s :: ps) i j)
    (ho : opensWith n s' = true) (hd : differ s s' = true) : Match grammar S X (.ref n) i Γ none := by
  obtain ⟨h1, u, h2, h3, -⟩ := h.open
  exact tag_fails ho h1 h2 (differ_text hd h3)

/-- The parts of a text follow one another. -/
theorem Parts.le (hA : Answers S X) (h : Parts S X Γ ps i j) : i ≤ j := by
  induction ps generalizing i with
  | nil => cases Parts.nil.mp h; exact Nat.le_refl _
  | cons p ps ih =>
    obtain ⟨m, h1, h2⟩ := Parts.cons.mp h
    exact Nat.le_trans (Match.le hA.sound ((part_match (Γ' := Γ) p).mpr ⟨rfl, h1⟩) rfl) (ih h2)

/-- A text that begins with a word is not empty. -/
theorem Parts.lt {s : String} (hA : Answers S X) (h : Parts S X Γ (.text s :: ps) i j) (hs : 0 < (cps s).length) :
    i < j := by
  have := h.text.2.le hA
  omega

/-- A `}` and a white-space code point are different. -/
theorem no_ws {c : Nat} (hc : S[i]? = some c) (hw : isWs c = false) (h : WsRun S i m) : m = i := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨d, hd, hd'⟩ := h.2.1 i (Nat.le_refl _) (by have := h.1; omega)
  rw [hc] at hd; cases hd
  rw [Pkg09ControlFlow01.isWs_iff.mpr hd'] at hw
  cases hw

/-! ## The if block -/

theorem ifElseIf_match : Match grammar S X (.ref NT.IfBlockElseIf) i Γ (some (j, Γ')) ↔
    Γ' = Γ ∧ ∃ m, Parts S X Γ elseIfParts i m ∧ (Match grammar S X (.ref NT.IfBlockAlternate) m Γ (some (j, Γ)) ∨
      (j = m ∧ Match grammar S X (.ref NT.IfBlockAlternate) m Γ none)) := by
  rw [ref_match (b := seqTo (elseIfParts.map Part.expr) (.opt (.ref NT.IfBlockAlternate))) (by decide +kernel)]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨Γ₁, h⟩
    obtain ⟨m, h1, h2⟩ := parts_then.mp h
    refine ⟨m, h1, ?_⟩
    rcases opt_match.mp h2 with h2 | ⟨h2, -, h3⟩
    · exact .inl (by have := (ref_some r67 h2).1; subst this; exact h2)
    · exact .inr ⟨h2, h3⟩
  · rintro ⟨m, h1, h2 | ⟨rfl, h2⟩⟩
    · exact ⟨_, parts_then.mpr ⟨m, h1, .optOk h2⟩⟩
    · exact ⟨_, parts_then.mpr ⟨_, h1, .optNone h2⟩⟩

theorem ifElse_match : Match grammar S X (.ref NT.IfBlockElse) i Γ (some (j, Γ')) ↔
    Γ' = Γ ∧ Parts S X Γ (bare ":else" ++ [frag]) i j :=
  ref_parts (ps := bare ":else") (p := frag) (by decide +kernel)

theorem ifClose_match : Match grammar S X (.ref NT.IfBlockClose) i Γ (some (j, Γ')) ↔
    Γ' = Γ ∧ Parts S X Γ (bare "/if") i j :=
  ref_parts (ps := [.text "{", .ws, .text "/if", .ws]) (p := .text "}") (by decide +kernel)

/-- The optional clauses and the end of an if block (if.syntax). -/
theorem ifRest_iff (hA : Answers S X) : IfRest S X Γ i j ↔
    ∃ m, (Match grammar S X (.ref NT.IfBlockAlternate) i Γ (some (m, Γ)) ∨
      (m = i ∧ Match grammar S X (.ref NT.IfBlockAlternate) i Γ none)) ∧
      Match grammar S X (.ref NT.IfBlockClose) m Γ (some (j, Γ)) := by
  constructor
  · intro h
    induction h with
    | close h =>
      exact ⟨_, .inr ⟨rfl, .ref r67 (.choiceNext (h.excludes (s' := ":else") (by decide +kernel) (by decide))
        (h.excludes (s' := ":else") (by decide +kernel) (by decide)))⟩, ifClose_match.mpr ⟨rfl, h⟩⟩
    | @elseIf i m j h _ ih =>
      obtain ⟨n, h1, h2⟩ := ih
      exact ⟨n, .inl ((ref_match r67).mpr ⟨rfl, _, .choiceOk (ifElseIf_match.mpr ⟨rfl, m, h, h1⟩)⟩), h2⟩
    | @else_ i m j h h' =>
      refine ⟨m, .inl ((ref_match r67).mpr ⟨rfl, _, .choiceNext ?_ (ifElse_match.mpr ⟨rfl, h⟩)⟩), ifClose_match.mpr ⟨rfl, h'⟩⟩
      -- `{:else if` is tried first: after `:else` and white space there is a `}`
      obtain ⟨h1, u, h2, h3, h4⟩ := h.open
      obtain ⟨v, h5, h6⟩ := h4.ws
      obtain ⟨h7, -⟩ := h6.text
      have hu : i < S.size := (Array.getElem?_eq_some_iff.mp h1).1
      obtain ⟨r, hr, -⟩ := Match.total grammar_wellFormed hA.sound (n := NT.IfBlockElseIf) (by decide +kernel)
        (Nat.le_of_lt hu) Γ
      cases r with
      | none => exact hr
      | some p =>
        obtain ⟨p, Γ₁⟩ := p
        obtain ⟨-, n, h8, -⟩ := ifElseIf_match.mp hr
        obtain ⟨-, u', h9, -, h10⟩ := h8.open
        cases h2.unique h9
        obtain ⟨v', h11, -, h12⟩ := h10.ws1
        cases h5.unique h11
        exact absurd h12.text.1 (differ_text (by decide) h7)
  · rintro ⟨m, h1, h2⟩
    have h2 := (ifClose_match.mp h2).2
    generalize hn : S.size - i = n
    induction n using Nat.strongRecOn generalizing i with
    | _ n ih =>
      rcases h1 with h1 | ⟨rfl, -⟩
      · obtain ⟨-, Γ₁, h1⟩ := (ref_match r67).mp h1
        rcases choice_match.mp h1 with h1 | ⟨-, h1⟩
        · obtain ⟨-, l, h3, h4⟩ := ifElseIf_match.mp h1
          have h5 := h3.open.1
          have hi := (Array.getElem?_eq_some_iff.mp h5).1
          have hl := h3.lt hA (by decide)
          exact .elseIf h3 (ih _ (by omega) h4 rfl)
        · exact .else_ (ifElse_match.mp h1).2 h2
      · exact .close h2

/-- **The texts that `IfBlock` matches** (if.syntax). -/
theorem if_iff (hA : Answers S X) (i j : Nat) :
    Match grammar S X (.ref NT.IfBlock) i Γ (some (j, Γ')) ↔ Γ' = Γ ∧ IfText S X Γ i j := by
  rw [ref_match (b := seqTo ((withExpr "#if").map Part.expr) (.seq (.opt (.ref NT.IfBlockAlternate))
    (.ref NT.IfBlockClose))) (by decide +kernel)]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨Γ₁, h⟩
    obtain ⟨m, h1, h2⟩ := parts_then.mp h
    obtain ⟨n, h2, h3⟩ := opt_then.mp h2
    obtain ⟨rfl, h4⟩ := ifClose_match.mp h3
    exact ⟨m, h1, (ifRest_iff hA).mpr ⟨n, h2, h3⟩⟩
  · rintro ⟨m, h1, h2⟩
    exact ⟨Γ, parts_then.mpr ⟨m, h1, opt_then.mpr ((ifRest_iff hA).mp h2)⟩⟩

/-! ## The key block -/

theorem keyClose_match : Match grammar S X (.ref NT.KeyBlockClose) i Γ (some (j, Γ')) ↔
    Γ' = Γ ∧ Parts S X Γ (bare "/key") i j :=
  ref_parts (ps := [.text "{", .ws, .text "/key", .ws]) (p := .text "}") (by decide +kernel)

/-- **The texts that `KeyBlock` matches** (key.syntax). -/
theorem key_iff (i j : Nat) :
    Match grammar S X (.ref NT.KeyBlock) i Γ (some (j, Γ')) ↔ Γ' = Γ ∧ KeyText S X Γ i j := by
  rw [ref_match (b := seqTo ((withExpr "#key").map Part.expr) (.ref NT.KeyBlockClose)) (by decide +kernel)]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨Γ₁, h⟩
    obtain ⟨m, h1, h2⟩ := parts_then.mp h
    exact ⟨m, h1, (keyClose_match.mp h2).2⟩
  · rintro ⟨m, h1, h2⟩
    exact ⟨Γ, parts_then.mpr ⟨m, h1, keyClose_match.mpr ⟨rfl, h2⟩⟩⟩

/-! ## The each block -/

/-- The first code point after white space is one of `cs`. -/
def Next (S : Array Nat) (i : Nat) (cs : List Nat) : Prop := ∃ v c, WsRun S i v ∧ S[v]? = some c ∧ c ∈ cs

theorem next_of {s : String} {c : Nat} {cs : List Nat} (h : Parts S X Γ (.ws :: .text s :: ps) i j)
    (hc : (cps s)[0]? = some c) (hm : c ∈ cs) : Next S i cs := by
  obtain ⟨v, h1, h2⟩ := h.ws
  exact ⟨v, c, h1, text1 hc h2.text.1, hm⟩

theorem Next.maybe {s : String} {c : Nat} {cs : List Nat} (hc : (cps s)[0]? = some c)
    (h : Maybe (Parts S X Γ (.ws :: .text s :: ps)) i j) (hn : Next S j cs) : Next S i (c :: cs) := by
  rcases h with h | rfl
  · exact next_of h hc List.mem_cons_self
  · obtain ⟨v, d, h1, h2, h3⟩ := hn
    exact ⟨v, d, h1, h2, List.mem_cons_of_mem _ h3⟩

theorem eachContext_match : Match grammar S X (.ref NT.EachBlockContext) i Γ (some (j, Γ')) ↔
    Γ' = Γ ∧ Parts S X Γ asParts i j :=
  ref_parts (ps := [.text "as", .ws1]) (p := .ext .pattern) (by decide +kernel)

theorem eachIndex_match : Match grammar S X (.ref NT.EachBlockIndex) i Γ (some (j, Γ')) ↔
    Γ' = Γ ∧ Parts S X Γ indexParts i j :=
  ref_parts (ps := [.ws, .text ",", .ws]) (p := .nt NT.Identifier) (by decide +kernel)

theorem eachKey_match : Match grammar S X (.ref NT.EachBlockKey) i Γ (some (j, Γ')) ↔
    Γ' = Γ ∧ Parts S X Γ keyParts i j :=
  ref_parts (ps := [.ws, .text "(", .ws, .ext .expression, .ws]) (p := .text ")") (by decide +kernel)

theorem eachElse_match : Match grammar S X (.ref NT.EachBlockElse) i Γ (some (j, Γ')) ↔
    Γ' = Γ ∧ Parts S X Γ (bare ":else" ++ [frag]) i j :=
  ref_parts (ps := bare ":else") (p := frag) (by decide +kernel)

theorem eachClose_match : Match grammar S X (.ref NT.EachBlockClose) i Γ (some (j, Γ')) ↔
    Γ' = Γ ∧ Parts S X Γ (bare "/each") i j :=
  ref_parts (ps := [.text "{", .ws, .text "/each", .ws]) (p := .text "}") (by decide +kernel)

/-- A nonterminal that fails or matches, and does not match, fails. -/
theorem none_of (hA : Answers S X) {n : Nat} (hn : n < grammar.rules.size) (hi : i ≤ S.size)
    (h : ∀ j, ¬ Match grammar S X (.ref n) i Γ (some (j, Γ))) : Match grammar S X (.ref n) i Γ none := by
  obtain ⟨r, hr, -⟩ := Match.total grammar_wellFormed hA.sound (n := n) hn hi Γ
  cases r with
  | none => exact hr
  | some p =>
    obtain ⟨p, Γ₁⟩ := p
    have : Γ₁ = Γ := by
      obtain ⟨b, hb⟩ : ∃ b, grammar.rules[n]? = some b := ⟨_, Array.getElem?_eq_getElem hn⟩
      exact ((ref_match hb).mp hr).1
    subst this
    exact absurd hr (h p)

theorem Next.bound {cs : List Nat} (h : Next S i cs) : i ≤ S.size := by
  obtain ⟨v, c, h1, h2, -⟩ := h
  have := (Array.getElem?_eq_some_iff.mp h2).1
  have := h1.1
  omega

/-- An optional part that begins with white space and another code point is not there. -/
theorem maybe_match (hA : Answers S X) {n c : Nat} {s : String} {cs : List Nat} (hn : n < grammar.rules.size)
    (hm : ∀ {j}, Match grammar S X (.ref n) i Γ (some (j, Γ)) ↔ Parts S X Γ (.ws :: .text s :: ps) i j)
    (h : Maybe (Parts S X Γ (.ws :: .text s :: ps)) i j) (hx : Next S j cs) (hs : (cps s)[0]? = some c)
    (hc : c ∉ cs) :
    Match grammar S X (.ref n) i Γ (some (j, Γ)) ∨ (j = i ∧ Match grammar S X (.ref n) i Γ none) := by
  rcases h with h | rfl
  · exact .inl (hm.mpr h)
  · refine .inr ⟨rfl, none_of hA hn hx.bound fun k hk => ?_⟩
    obtain ⟨v, h1, h2⟩ := (hm.mp hk).ws
    obtain ⟨v', d, h3, h4, h5⟩ := hx
    cases h1.unique h3
    rw [text1 hs h2.text.1] at h4
    cases h4
    exact hc h5

/-- **The texts that `EachBlock` matches** (each.syntax). -/
theorem each_iff (hA : Answers S X) (i j : Nat) :
    Match grammar S X (.ref NT.EachBlock) i Γ (some (j, Γ')) ↔ Γ' = Γ ∧ EachText S X Γ i j := by
  rw [ref_match (b := seqTo (List.map Part.expr [.text "{", .ws, .text "#each", .ws1, .ext .eachBlockExpression, .ws])
    (.seq (.opt (.ref NT.EachBlockContext)) (.seq (.opt (.ref NT.EachBlockIndex)) (.seq (.opt (.ref NT.EachBlockKey))
      (seqTo (List.map Part.expr [.ws, .text "}", frag]) (.seq (.opt (.ref NT.EachBlockElse)) (.ref NT.EachBlockClose))))))) (by decide +kernel)]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨Γ₁, h⟩
    obtain ⟨a, h1, h⟩ := parts_then.mp h
    obtain ⟨b, h2, h⟩ := opt_then.mp h
    obtain ⟨c, h3, h⟩ := opt_then.mp h
    obtain ⟨d, h4, h⟩ := opt_then.mp h
    obtain ⟨e, h5, h⟩ := parts_then.mp h
    obtain ⟨f, h6, h⟩ := opt_then.mp h
    exact ⟨a, b, c, d, e, f, h1, h2.imp (fun h => (eachContext_match.mp h).2) (·.1),
      h3.imp (fun h => (eachIndex_match.mp h).2) (·.1), h4.imp (fun h => (eachKey_match.mp h).2) (·.1), h5,
      h6.imp (fun h => (eachElse_match.mp h).2) (·.1), (eachClose_match.mp h).2⟩
  · rintro ⟨a, b, c, d, e, f, h1, h2, h3, h4, h5, h6, h7⟩
    have n3 : Next S d [125] := next_of (c := 125) h5 (by decide) (by simp)
    have n2 : Next S c [40, 125] := n3.maybe (c := 40) (by decide) h4
    have n1 : Next S b [44, 40, 125] := n2.maybe (c := 44) (by decide) h3
    refine ⟨Γ, parts_then.mpr ⟨a, h1, opt_then.mpr ⟨b, ?_, opt_then.mpr ⟨c, ?_, opt_then.mpr ⟨d, ?_,
      parts_then.mpr ⟨e, h5, opt_then.mpr ⟨f, ?_, eachClose_match.mpr ⟨rfl, h7⟩⟩⟩⟩⟩⟩⟩⟩
    · rcases h2 with h2 | rfl
      · exact .inl (eachContext_match.mpr ⟨rfl, h2⟩)
      · refine .inr ⟨rfl, none_of hA (by decide +kernel) n1.bound fun k hk => ?_⟩
        have h97 := text1 (c := 97) (by decide) (eachContext_match.mp hk).2.text.1
        obtain ⟨v, d, x1, x2, x3⟩ := n1
        cases no_ws h97 (by decide) x1
        rw [h97] at x2; cases x2
        exact absurd x3 (by decide)
    · exact maybe_match (c := 44) hA (by decide +kernel) (eachIndex_match.trans (and_iff_right rfl)) h3 n2 (by decide) (by decide)
    · exact maybe_match (c := 40) hA (by decide +kernel) (eachKey_match.trans (and_iff_right rfl)) h4 n3 (by decide) (by decide)
    · rcases h6 with h6 | rfl
      · exact .inl (eachElse_match.mpr ⟨rfl, h6⟩)
      · exact .inr ⟨rfl, h7.excludes (s' := ":else") (by decide +kernel) (by decide)⟩

/-! ## The await block -/

theorem awaitClose_match : Match grammar S X (.ref NT.AwaitBlockClose) i Γ (some (j, Γ')) ↔
    Γ' = Γ ∧ Parts S X Γ (bare "/await") i j :=
  ref_parts (ps := [.text "{", .ws, .text "/await", .ws]) (p := .text "}") (by decide +kernel)

/-- A literal fails where another text stands. -/
theorem lit_none {s : String} (h : ¬ TextAt S i s) : Match grammar S X (.lit (cps s) false) i Γ none := by
  simpa [Pkg10TemplateTags01.litStep_none h] using
    Match.lit (g := grammar) (S := S) (X := X) (cps := cps s) (ci := false) (i := i) (Γ := Γ)

theorem inline_iff : Match grammar S X (.ref NT.AwaitBlockInlineValue) i Γ (some (j, Γ')) ↔
    Γ' = Γ ∧ InlineValue S X Γ i j := by
  rw [ref_match (b := .choice (seqTo (List.map Part.expr [.ws]) (.and (.lit (cps "}") false)))
    (seqTo (List.map Part.expr [.ws1, .ext .pattern]) Part.ws.expr)) (by decide +kernel)]
  refine and_congr_right fun _ => ?_
  have h125 : ∀ v, TextAt S v "}" ↔ S[v]? = some 125 := by
    intro v
    refine ⟨text1 (by decide), fun h k hk => ?_⟩
    have : k = 0 := by have : (cps "}").length = 1 := by decide
                       omega
    subst this; simpa [cps] using h
  have hand : ∀ {v j Γ₁}, Match grammar S X (.and (.lit (cps "}") false)) v Γ (some (j, Γ₁)) ↔
      j = v ∧ Γ₁ = Γ ∧ S[v]? = some 125 := by
    intro v j Γ₁
    constructor
    · intro h
      generalize hr : some (j, Γ₁) = r at h
      cases h with
      | @and _ _ _ r' h =>
        cases r' with
        | none => cases hr
        | some p =>
          cases hr
          exact ⟨rfl, rfl, (h125 _).mp ((part_match (.text "}")).mp h).2.choose_spec.1⟩
    · rintro ⟨rfl, rfl, h⟩
      exact Match.and (r := some (j + 1, Γ₁)) ((part_match (.text "}")).mpr ⟨rfl, [], (h125 _).mpr h, rfl, rfl⟩)
  constructor
  · rintro ⟨Γ₁, h⟩
    rcases choice_match.mp h with h | ⟨h0, h⟩
    · obtain ⟨v, h1, h2⟩ := parts_then.mp h
      obtain ⟨u, h3, h4⟩ := h1.ws
      cases Parts.nil.mp h4
      obtain ⟨rfl, -, h5⟩ := hand.mp h2
      exact ⟨_, h3, .inl ⟨h5, rfl⟩⟩
    · obtain ⟨-, h1⟩ := (parts_only .ws).mp h
      obtain ⟨v, h2, h3, h4⟩ := h1.ws1
      refine ⟨v, h2, .inr ⟨fun hc => ?_, h3, h4⟩⟩
      cases h0.det (parts_then.mpr ⟨v, Parts.cons.mpr ⟨v, ⟨[], h2, rfl⟩, Parts.nil.mpr rfl⟩, hand.mpr ⟨rfl, rfl, hc⟩⟩)
  · rintro ⟨v, h1, ⟨h2, rfl⟩ | ⟨h2, h3, h4⟩⟩
    · exact ⟨Γ, .choiceOk (parts_then.mpr ⟨_, Parts.cons.mpr ⟨_, ⟨[], h1, rfl⟩, Parts.nil.mpr rfl⟩, hand.mpr ⟨rfl, rfl, h2⟩⟩)⟩
    · refine ⟨Γ, .choiceNext (.seqOk ((part_match .ws).mpr ⟨rfl, [], h1, rfl⟩) (Match.and (r := none)
        (lit_none fun h => h2 ((h125 _).mp h)))) ((parts_only .ws).mpr ⟨rfl, Parts.cons.mpr ⟨v, ⟨[], ⟨h1, h3⟩, rfl⟩, h4⟩⟩)⟩

/-- A then or catch clause (sec-await-block-syntax). -/
theorem clause_iff {n : Nat} {s : String} (hb : grammar.rules[n]? = some (seqTo (List.map Part.expr
      [.text "{", .ws, .text s]) (.seq (.ref NT.AwaitBlockClauseValue) (.ref NT.Fragment)))) :
    Match grammar S X (.ref n) i Γ (some (j, Γ')) ↔ Γ' = Γ ∧ ValueClause S X Γ s i j := by
  have hv : ∀ {i j Γ'}, Match grammar S X (.ref NT.AwaitBlockClauseValue) i Γ (some (j, Γ')) ↔
      Γ' = Γ ∧ (Parts S X Γ [.text "}"] i j ∨ Parts S X Γ [.ws1, .ext .pattern, .ws, .text "}"] i j) := by
    intro i j Γ'
    rw [ref_match (b := .choice (Part.text "}").expr (seqTo (List.map Part.expr [.ws1, .ext .pattern, .ws])
      (Part.text "}").expr)) (by decide +kernel)]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨Γ₁, h⟩
      rcases choice_match.mp h with h | ⟨-, h⟩
      · exact .inl ((parts_only (ps := []) _).mp h).2
      · exact .inr ((parts_only _).mp h).2
    · rintro (h | h)
      · exact ⟨Γ, .choiceOk ((parts_only (ps := []) _).mpr ⟨rfl, h⟩)⟩
      · refine ⟨Γ, .choiceNext (lit_none fun hc => ?_) ((parts_only _).mpr ⟨rfl, h⟩)⟩
        obtain ⟨v, h1, h2, -⟩ := h.ws1
        have := no_ws (text1 (c := 125) (by decide) hc) (by decide) h1
        omega
  rw [ref_match hb]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨Γ₁, h⟩
    obtain ⟨m, h1, h2⟩ := parts_then.mp h
    obtain ⟨n, Γ₂, h3, h4⟩ := seq_some h2
    obtain ⟨rfl, h3⟩ := hv.mp h3
    have h4 := (part_match frag).mp h4
    have h5 : Parts S X Γ₂ [frag] n j := Parts.cons.mpr ⟨j, h4.2, Parts.nil.mpr rfl⟩
    exact h3.imp (fun h3 => (Parts.append (ps := [_, _, _])).mpr ⟨m, h1, (Parts.append (ps := [_])).mpr ⟨n, h3, h5⟩⟩)
      fun h3 => (Parts.append (ps := [_, _, _])).mpr ⟨m, h1, (Parts.append (ps := [_, _, _, _])).mpr ⟨n, h3, h5⟩⟩
  · have key : ∀ qs, (∀ {m n}, Parts S X Γ qs m n → Parts S X Γ [.text "}"] m n ∨ Parts S X Γ [.ws1, .ext .pattern, .ws, .text "}"] m n) →
        Parts S X Γ ([.text "{", .ws, .text s] ++ (qs ++ [frag])) i j → ∃ Γ₁, Match grammar S X (seqTo (List.map Part.expr
      [.text "{", .ws, .text s]) (.seq (.ref NT.AwaitBlockClauseValue) (.ref NT.Fragment))) i Γ (some (j, Γ₁)) := by
      intro qs hq h
      obtain ⟨m, h1, h⟩ := Parts.append.mp h
      obtain ⟨n, h2, h⟩ := Parts.append.mp h
      obtain ⟨k, h3, h⟩ := Parts.cons.mp h
      cases Parts.nil.mp h
      exact ⟨Γ, parts_then.mpr ⟨m, h1, .seqOk (hv.mpr ⟨rfl, hq h2⟩) ((part_match frag).mpr ⟨rfl, h3⟩)⟩⟩
    rintro (h | h)
    · exact key [_] .inl h
    · exact key [_, _, _, _] .inr h

theorem then_iff : Match grammar S X (.ref NT.AwaitBlockThen) i Γ (some (j, Γ')) ↔
    Γ' = Γ ∧ ValueClause S X Γ ":then" i j := clause_iff (by decide +kernel)

theorem catch_iff : Match grammar S X (.ref NT.AwaitBlockCatch) i Γ (some (j, Γ')) ↔
    Γ' = Γ ∧ ValueClause S X Γ ":catch" i j := clause_iff (by decide +kernel)

theorem ValueClause.excludes {s s' : String} {n : Nat} (h : ValueClause S X Γ s i j)
    (ho : opensWith n s' = true) (hd : differ s s' = true) : Match grammar S X (.ref n) i Γ none := by
  rcases h with h | h <;> exact Parts.excludes h ho hd

/-- An optional clause before the closing tag of an await block. -/
theorem maybe_clause {n : Nat} {s : String} (hm : Match grammar S X (.ref n) i Γ (some (m, Γ)) ↔ Γ = Γ ∧ ValueClause S X Γ s i m)
    (ho : opensWith n s = true) (hd : differ "/await" s = true) (h : Maybe (ValueClause S X Γ s) i m)
    (hc : Parts S X Γ (bare "/await") m j) :
    Match grammar S X (.ref n) i Γ (some (m, Γ)) ∨ (m = i ∧ Match grammar S X (.ref n) i Γ none) := by
  rcases h with h | rfl
  · exact .inl (hm.mpr ⟨rfl, h⟩)
  · exact .inr ⟨rfl, hc.excludes ho hd⟩

/-- The rest of an await block after an inline then or catch clause (sec-await-block-syntax). -/
theorem inline_rest {n : Nat} {s s' : String} (hn : ∀ {i j Γ'}, Match grammar S X (.ref n) i Γ (some (j, Γ')) ↔
      Γ' = Γ ∧ ValueClause S X Γ s i j) (ho : opensWith n s = true) (hd : differ "/await" s = true) :
    (∃ Γ', Match grammar S X (seqTo (List.map Part.expr [.text s', .nt NT.AwaitBlockInlineValue, .text "}", frag])
      (.seq (.opt (.ref n)) (.ref NT.AwaitBlockClose))) i Γ (some (j, Γ'))) ↔
    ∃ a b c d, Parts S X Γ [.text s'] i a ∧ InlineValue S X Γ a b ∧ Parts S X Γ [.text "}", frag] b c ∧
      Maybe (ValueClause S X Γ s) c d ∧ Parts S X Γ (bare "/await") d j := by
  constructor
  · rintro ⟨Γ', h⟩
    obtain ⟨c, h1, h2⟩ := parts_then.mp h
    obtain ⟨a, h3, h1⟩ := (Parts.append (ps := [_])).mp h1
    obtain ⟨b, h4, h1⟩ := Parts.cons.mp h1
    obtain ⟨d, h5, h6⟩ := opt_then.mp h2
    exact ⟨a, b, c, d, h3, (inline_iff.mp ((part_match (Γ' := Γ) (.nt _)).mpr ⟨rfl, h4⟩)).2, h1,
      h5.imp (fun h => (hn.mp h).2) (·.1), (awaitClose_match.mp h6).2⟩
  · rintro ⟨a, b, c, d, h1, h2, h3, h4, h5⟩
    refine ⟨Γ, parts_then.mpr ⟨c, (Parts.append (ps := [_])).mpr ⟨a, h1, Parts.cons.mpr ⟨b,
      ((part_match (.nt _)).mp (inline_iff.mpr ⟨rfl, h2⟩)).2, h3⟩⟩, opt_then.mpr ⟨d, ?_, awaitClose_match.mpr ⟨rfl, h5⟩⟩⟩⟩
    exact maybe_clause hn ho hd h4 h5

theorem awaitClauses_iff (hc : Parts S X Γ (bare "/await") m j) :
    Match grammar S X (.opt (.choice (.seq (.ref NT.AwaitBlockThen) (.opt (.ref NT.AwaitBlockCatch)))
      (.seq (.ref NT.AwaitBlockCatch) (.opt (.ref NT.AwaitBlockThen))))) i Γ (some (m, Γ)) ↔ AwaitClauses S X Γ i m := by
  have opt : ∀ {n : Nat} {s : String} {k : Nat}, (∀ {i j Γ'}, Match grammar S X (.ref n) i Γ (some (j, Γ')) ↔
      Γ' = Γ ∧ ValueClause S X Γ s i j) → opensWith n s = true → differ "/await" s = true →
      (Match grammar S X (.opt (.ref n)) k Γ (some (m, Γ)) ↔ Maybe (ValueClause S X Γ s) k m) := by
    intro n s k hn ho hd
    rw [opt_match]
    constructor
    · exact fun h => h.imp (fun h => (hn.mp h).2) (·.1)
    · exact fun h => (maybe_clause hn ho hd h hc).imp id fun h => ⟨h.1, rfl, h.2⟩
  have oThen := fun k => opt (k := k) then_iff (by decide +kernel) (by decide)
  have oCatch := fun k => opt (k := k) catch_iff (by decide +kernel) (by decide)
  rw [opt_match]
  constructor
  · rintro (h | ⟨h, -⟩)
    · rcases choice_match.mp h with h | ⟨-, h⟩
      · obtain ⟨k, Γ₁, h1, h2⟩ := seq_some h
        obtain ⟨rfl, h1⟩ := then_iff.mp h1
        exact .inr (.inl ⟨k, h1, (oCatch k).mp h2⟩)
      · obtain ⟨k, Γ₁, h1, h2⟩ := seq_some h
        obtain ⟨rfl, h1⟩ := catch_iff.mp h1
        exact .inr (.inr ⟨k, h1, (oThen k).mp h2⟩)
    · exact .inl h
  · rintro (rfl | ⟨k, h1, h2⟩ | ⟨k, h1, h2⟩)
    · exact .inr ⟨rfl, rfl, .choiceNext (.seqFail (hc.excludes (s' := ":then") (by decide +kernel) (by decide)))
        (.seqFail (hc.excludes (s' := ":catch") (by decide +kernel) (by decide)))⟩
    · exact .inl (.choiceOk (.seqOk (then_iff.mpr ⟨rfl, h1⟩) ((oCatch k).mpr h2)))
    · exact .inl (.choiceNext (.seqFail (h1.excludes (s' := ":then") (by decide +kernel) (by decide)))
        (.seqOk (catch_iff.mpr ⟨rfl, h1⟩) ((oThen k).mpr h2)))

theorem awaitRest_iff : Match grammar S X (.ref NT.AwaitBlockRest) i Γ (some (j, Γ')) ↔
    Γ' = Γ ∧ AwaitRest S X Γ i j := by
  rw [ref_match (b := .choice (seqTo (List.map Part.expr [.text "then", .nt NT.AwaitBlockInlineValue, .text "}", frag])
      (.seq (.opt (.ref NT.AwaitBlockCatch)) (.ref NT.AwaitBlockClose)))
    (.choice (seqTo (List.map Part.expr [.text "catch", .nt NT.AwaitBlockInlineValue, .text "}", frag])
      (.seq (.opt (.ref NT.AwaitBlockThen)) (.ref NT.AwaitBlockClose)))
    (seqTo (List.map Part.expr [.text "}", frag]) (.seq (.opt (.choice (.seq (.ref NT.AwaitBlockThen) (.opt (.ref NT.AwaitBlockCatch)))
      (.seq (.ref NT.AwaitBlockCatch) (.opt (.ref NT.AwaitBlockThen))))) (.ref NT.AwaitBlockClose))))) (by decide +kernel)]
  refine and_congr_right fun _ => ?_
  have t1 := @inline_rest S X Γ i j _ _ "then" catch_iff (by decide +kernel) (by decide)
  have t2 := @inline_rest S X Γ i j _ _ "catch" then_iff (by decide +kernel) (by decide)
  constructor
  · rintro ⟨Γ₁, h⟩
    rcases choice_match.mp h with h | ⟨-, h⟩
    · obtain ⟨a, b, c, d, h1, h2, h3, h4, h5⟩ := t1.mp ⟨_, h⟩
      exact .then_ h1 h2 h3 h4 h5
    · rcases choice_match.mp h with h | ⟨-, h⟩
      · obtain ⟨a, b, c, d, h1, h2, h3, h4, h5⟩ := t2.mp ⟨_, h⟩
        exact .catch_ h1 h2 h3 h4 h5
      · obtain ⟨a, h1, h2⟩ := parts_then.mp h
        obtain ⟨b, Γ₂, h3, h4⟩ := seq_some h2
        have : Γ₂ = Γ := by
          rcases opt_match.mp h3 with h3 | ⟨-, h3, -⟩
          · rcases choice_match.mp h3 with h3 | ⟨-, h3⟩
            · obtain ⟨k, Γ₃, h5, h6⟩ := seq_some h3
              obtain ⟨rfl, -⟩ := then_iff.mp h5
              rcases opt_match.mp h6 with h6 | ⟨-, h6, -⟩
              · exact (catch_iff.mp h6).1
              · exact h6
            · obtain ⟨k, Γ₃, h5, h6⟩ := seq_some h3
              obtain ⟨rfl, -⟩ := catch_iff.mp h5
              rcases opt_match.mp h6 with h6 | ⟨-, h6, -⟩
              · exact (then_iff.mp h6).1
              · exact h6
          · exact h3
        subst this
        have h4 := (awaitClose_match.mp h4).2
        exact .pending h1 ((awaitClauses_iff h4).mp h3) h4
  · have none1 : ∀ {s s' : String} {e : Expr} {ps qs : List Part} {j : Nat}, Parts S X Γ (.text s :: qs) i j → differ s s' = true →
        Match grammar S X (seqTo (List.map Part.expr (.text s' :: ps)) e) i Γ none :=
      fun h hd => .seqFail (lit_none (differ_text hd h.text.1))
    rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩)
    · exact ⟨Γ, .choiceNext (none1 h1 (by decide)) (.choiceNext (none1 h1 (by decide)) (parts_then.mpr ⟨_, h1,
        .seqOk ((awaitClauses_iff h3).mpr h2) (awaitClose_match.mpr ⟨rfl, h3⟩)⟩))⟩
    · obtain ⟨Γ₁, h⟩ := t1.mpr ⟨_, _, _, _, h1, h2, h3, h4, h5⟩
      exact ⟨Γ₁, .choiceOk h⟩
    · obtain ⟨Γ₁, h⟩ := t2.mpr ⟨_, _, _, _, h1, h2, h3, h4, h5⟩
      exact ⟨Γ₁, .choiceNext (none1 h1 (by decide)) (.choiceOk h)⟩

/-- **The texts that `AwaitBlock` matches** (await.syntax). -/
theorem await_iff (i j : Nat) :
    Match grammar S X (.ref NT.AwaitBlock) i Γ (some (j, Γ')) ↔ Γ' = Γ ∧ AwaitText S X Γ i j := by
  rw [ref_match (b := seqTo (List.map Part.expr [.text "{", .ws, .text "#await", .ws1, .ext .expression, .ws])
    (.ref NT.AwaitBlockRest)) (by decide +kernel)]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨Γ₁, h⟩
    obtain ⟨m, h1, h2⟩ := parts_then.mp h
    exact ⟨m, h1, (awaitRest_iff.mp h2).2⟩
  · rintro ⟨m, h1, h2⟩
    exact ⟨Γ, parts_then.mpr ⟨m, h1, awaitRest_iff.mpr ⟨rfl, h2⟩⟩⟩

end SvelteSyntax.Pkg09ControlFlow03
