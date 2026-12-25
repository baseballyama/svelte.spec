/-
  Annex D.4 (SvelteSyntax), work package 00-front-02: identifiers (sec-identifier) and Match of the
  nonterminal `Identifier` of the generated grammar (sec-identifier-syntax).

  The Unicode properties `ID_Start` and `ID_Continue` are a parameter (`Unicode`): two predicates of
  code points of which only the values on ASCII are assumed. `Answers` says that the external
  nonterminals `@UnicodeIDStart` and `@UnicodeIDContinue` answer with them, one code point at a time
  (sec-external-unicode). `IdName` is the ECMAScript IdentifierName without escape sequences and
  `reservedWords` the 48 template reserved words, both written from the prose of sec-identifier and
  not from the grammar. `identifier_iff` characterizes every result of Match on `Identifier`, at
  every position of every source text and in every environment; the requirements
  notation.identifier.* follow from it. `Pkg00Front02Sites.lean` has the productions that use
  `Identifier`, the interpreter and the command.
-/
import SvelteSyntax.Pkg00Front01
import SvelteSyntax.Preprocess
import SvelteSyntax.Errors

namespace SvelteSyntax.Pkg00Front02

open SvelteSyntax SvelteCore Generated

/-! ## The notions of sec-identifier -/

/-- The Unicode properties `ID_Start` and `ID_Continue` (sec-external-unicode), as predicates of
    code points. The version of Unicode is implementation-defined, so the two predicates are a
    parameter; the fields say what every version gives: the values on ASCII (the letters, and for
    `ID_Continue` also the digits and `_`), and that only code points have a property. -/
structure Unicode where
  /-- the property `ID_Start` -/
  idStart : Nat → Bool
  /-- the property `ID_Continue` -/
  idContinue : Nat → Bool
  asciiStart : ∀ c, c < 128 → idStart c = Errors.isAsciiLetter c
  asciiContinue : ∀ c, c < 128 →
    idContinue c = (Errors.isAsciiLetter c || (48 ≤ c && c ≤ 57) || c == 95)
  validStart : ∀ c, idStart c = true → c < 0x110000
  validContinue : ∀ c, idContinue c = true → c < 0x110000

/-- The match of one code point with a property at `i` (sec-external-unicode): it ends at `i + 1`,
    and fails at any other code point and at the end of the input. -/
def onePoint (p : Nat → Bool) (S : Array Nat) (i : Nat) : Option Nat :=
  match S[i]? with
  | some c => if p c then some (i + 1) else none
  | none => none

/-- The external nonterminals `@UnicodeIDStart` and `@UnicodeIDContinue` answer as
    sec-external-unicode defines them, for the properties `U`, at every position of `S`. Nothing is
    said about the other external nonterminals. -/
def Unicode.Answers (U : Unicode) (S : Array Nat) (X : Ext) : Prop :=
  (∀ i, X .unicodeIDStart i = onePoint U.idStart S i) ∧
  (∀ i, X .unicodeIDContinue i = onePoint U.idContinue S i)

/-- A code point that can start an identifier (notation.identifier.start): one with the property
    `ID_Start`, `$` (U+0024) or `_` (U+005F). -/
def Unicode.Start (U : Unicode) (c : Nat) : Prop := U.idStart c = true ∨ c = 0x24 ∨ c = 0x5F

/-- A code point that can continue an identifier (notation.identifier.part): one with the property
    `ID_Continue`, `$` (U+0024), U+200C or U+200D. -/
def Unicode.Part (U : Unicode) (c : Nat) : Prop :=
  U.idContinue c = true ∨ c = 0x24 ∨ c = 0x200C ∨ c = 0x200D

/-- An IdentifierName without escape sequences (sec-identifier-syntax), as a code point
    sequence. -/
def Unicode.IdName (U : Unicode) (w : List Nat) : Prop :=
  ∃ c cs, w = c :: cs ∧ U.Start c ∧ ∀ d ∈ cs, U.Part d

/-- The ECMAScript reserved words (ECMA-262 *ReservedWord*; sec-identifier-syntax). -/
def ecmaReservedWords : List String :=
  ["await", "break", "case", "catch", "class", "const", "continue", "debugger", "default",
    "delete", "do", "else", "enum", "export", "extends", "false", "finally", "for", "function",
    "if", "import", "in", "instanceof", "new", "null", "return", "super", "switch", "this",
    "throw", "true", "try", "typeof", "var", "void", "while", "with", "yield"]

/-- The words that ECMA-262 reserves in strict mode code only (sec-identifier-syntax). -/
def strictReservedWords : List String :=
  ["implements", "interface", "let", "package", "private", "protected", "public", "static"]

/-- The **template reserved words** (sec-identifier-syntax): "the ECMAScript reserved words and
    strict mode reserved words, plus `arguments` and `eval`" (notation.identifier.reserved). -/
def reservedWords : List String :=
  ecmaReservedWords ++ strictReservedWords ++ ["arguments", "eval"]

/-- The code points of a name (sec-source-text-encoding). -/
def codes (s : String) : List Nat := s.toList.map Char.toNat

/-- A name that is a template reserved word (sec-identifier-syntax). -/
def Reserved (w : List Nat) : Prop := ∃ s ∈ reservedWords, codes s = w

instance (w : List Nat) : Decidable (Reserved w) := inferInstanceAs (Decidable (∃ s ∈ _, _))

/-- The code points `w` stand in `S` at `i` (sec-grammar-notation-semantics). -/
def At (S : Array Nat) : Nat → List Nat → Prop
  | _, [] => True
  | i, c :: cs => S[i]? = some c ∧ At S (i + 1) cs

/-- The position `i` holds a code point that can continue an identifier
    (notation.identifier.part). -/
def Unicode.PartAt (U : Unicode) (S : Array Nat) (i : Nat) : Prop := ∃ c, S[i]? = some c ∧ U.Part c

/-- `w` is the whole name at `i` (sec-identifier-syntax, "the test applies to the whole name"):
    an IdentifierName that stands at `i` and that the code point after it does not continue. -/
def Unicode.NameAt (U : Unicode) (S : Array Nat) (i : Nat) (w : List Nat) : Prop :=
  At S i w ∧ U.IdName w ∧ ¬ U.PartAt S (i + w.length)

/-! ## The generated productions -/

/-- The four nonterminals of sec-identifier-syntax have the names of the specification and are
    defined by the generated productions. -/
theorem identifier_rules :
    (grammar.names[NT.Identifier]? = some "Identifier" ∧
      grammar.rules[NT.Identifier]? = some rule2) ∧
    (grammar.names[NT.IdentifierStart]? = some "IdentifierStart" ∧
      grammar.rules[NT.IdentifierStart]? = some rule3) ∧
    (grammar.names[NT.IdentifierPart]? = some "IdentifierPart" ∧
      grammar.rules[NT.IdentifierPart]? = some rule4) ∧
    (grammar.names[NT.IdentifierReservedWord]? = some "IdentifierReservedWord" ∧
      grammar.rules[NT.IdentifierReservedWord]? = some rule5) := by
  decide +kernel

/-- The alternatives of an ordered choice of case-sensitive literals, in order (sec-match
    step 8). -/
def alternatives : Expr → List (List Nat)
  | .choice (.lit w false) e => w :: alternatives e
  | .lit w false => [w]
  | _ => []

/-- The ordered choice of the literals `w :: ws` (sec-match step 8). -/
def choiceOf (w : List Nat) : List (List Nat) → Expr
  | [] => .lit w false
  | v :: ws => .choice (.lit w false) (choiceOf v ws)

/-- The words of the production `IdentifierReservedWord` of the generated grammar, in its order
    (sec-identifier-syntax). -/
def words : List (List Nat) := alternatives rule5

/-- `IdentifierReservedWord` is the ordered choice of `words` and nothing else
    (sec-identifier-syntax). -/
theorem rule5_eq : rule5 = choiceOf (words.headD []) words.tail := by decide +kernel

/-- **The production lists the 48 template reserved words**, each once
    (notation.identifier.reserved, sec-identifier-syntax). -/
theorem words_eq : words.length = 48 ∧ words.Nodup ∧ ∀ w, w ∈ words ↔ Reserved w := by
  have h : (∀ w ∈ words, Reserved w) ∧ ∀ s ∈ reservedWords, codes s ∈ words := by decide +kernel
  refine ⟨by decide +kernel, by decide +kernel, fun w => ⟨h.1 w, ?_⟩⟩
  rintro ⟨s, hs, rfl⟩
  exact h.2 s hs

/-- **The order of the choice is harmless** (sec-identifier-syntax NOTE: `"in"` is listed after
    `"instanceof"` and `"interface"`): no word is a prefix of a later one. -/
theorem words_order : words.Pairwise fun a b => ¬ a <+: b := by decide +kernel

/-- Every word consists of ASCII lower case letters and is not empty (sec-identifier-syntax). -/
theorem words_lower : ∀ w ∈ words, w ≠ [] ∧ ∀ c ∈ w, 97 ≤ c ∧ c ≤ 122 := by decide +kernel

/-- Every template reserved word consists of ASCII lower case letters and is not empty
    (sec-identifier-syntax). -/
theorem Reserved.lower {w : List Nat} (h : Reserved w) :
    w ≠ [] ∧ ∀ c ∈ w, 97 ≤ c ∧ c ≤ 122 := words_lower w ((words_eq.2.2 w).mpr h)

/-! ## Code points of names -/

section
variable {U : Unicode}

/-- An ASCII letter can start an identifier (sec-external-unicode). -/
theorem Unicode.start_letter {c : Nat} (h : Errors.isAsciiLetter c = true) : U.Start c := by
  have hc : c < 128 := by
    simp only [Errors.isAsciiLetter, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    omega
  exact .inl (by rw [U.asciiStart c hc, h])

/-- An ASCII letter can continue an identifier (sec-external-unicode). -/
theorem Unicode.part_letter {c : Nat} (h : Errors.isAsciiLetter c = true) : U.Part c := by
  have hc : c < 128 := by
    simp only [Errors.isAsciiLetter, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    omega
  exact .inl (by rw [U.asciiContinue c hc, h]; rfl)

/-- A lower case letter is an ASCII letter (sec-external-unicode). -/
theorem letter_of_lower {c : Nat} (h : 97 ≤ c ∧ c ≤ 122) : Errors.isAsciiLetter c = true := by
  simp only [Errors.isAsciiLetter, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  exact .inr h

/-- A nonempty sequence of ASCII letters is a name (sec-identifier-syntax). -/
theorem Unicode.idName_letters {w : List Nat} (hne : w ≠ [])
    (h : ∀ c ∈ w, Errors.isAsciiLetter c = true) : U.IdName w := by
  cases w with
  | nil => exact absurd rfl hne
  | cons c cs =>
    exact ⟨c, cs, rfl, U.start_letter (h c (.head _)),
      fun d hd => U.part_letter (h d (.tail _ hd))⟩

/-- A template reserved word is a name (sec-identifier-syntax): only the list excludes it. -/
theorem Unicode.idName_reserved {w : List Nat} (h : Reserved w) : U.IdName w :=
  U.idName_letters h.lower.1 fun c hc => letter_of_lower (h.lower.2 c hc)

/-- A name is not empty (sec-identifier-syntax). -/
theorem Unicode.IdName.ne_nil {w : List Nat} (h : U.IdName w) : w ≠ [] := by
  obtain ⟨c, cs, rfl, _⟩ := h
  exact List.cons_ne_nil _ _

/-- `\` neither starts nor continues an identifier (notation.identifier.no-escapes). -/
theorem Unicode.backslash : ¬ U.Start 0x5C ∧ ¬ U.Part 0x5C := by
  have h1 := U.asciiStart 0x5C (by decide)
  have h2 := U.asciiContinue 0x5C (by decide)
  constructor
  · rintro (h | h | h)
    · rw [h1] at h; exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  · rintro (h | h | h | h)
    · rw [h2] at h; exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)

end

/-! ## Code points in the source text -/

section
variable {S : Array Nat}

/-- A literal is matched exactly where its code points stand (sec-match step 1). -/
theorem litAt_iff (w : List Nat) (i : Nat) : litAt S false w i = true ↔ At S i w := by
  induction w generalizing i with
  | nil => simp [litAt, At]
  | cons c cs ih =>
    simp only [litAt, At]
    cases S[i]? with
    | none => simp
    | some d => simp [ih]

/-- The code point at an offset of a sequence that stands in the source text
    (sec-grammar-notation-semantics). -/
theorem At.get {w : List Nat} {i : Nat} (h : At S i w) {k : Nat} (hk : k < w.length) :
    S[i + k]? = some w[k] := by
  induction w generalizing i k with
  | nil => exact absurd hk (Nat.not_lt_zero _)
  | cons c cs ih =>
    cases k with
    | zero => exact h.1
    | succ k =>
      have := ih h.2 (k := k) (Nat.lt_of_succ_lt_succ hk)
      rw [Nat.add_assoc, Nat.add_comm 1 k] at this
      exact this

/-- A concatenation stands where its first part stands followed by its second
    (sec-grammar-notation-semantics). -/
theorem at_append (a b : List Nat) (i : Nat) :
    At S i (a ++ b) ↔ At S i a ∧ At S (i + a.length) b := by
  induction a generalizing i with
  | nil => simp [At]
  | cons c cs ih =>
    simp only [List.cons_append, At, ih, List.length_cons, and_assoc]
    rw [Nat.add_assoc, Nat.add_comm 1]

/-- Of two sequences that stand at the same position, the shorter one is a prefix of the other
    (sec-grammar-notation-semantics). -/
theorem At.prefix {v w : List Nat} {i : Nat} (hv : At S i v) (hw : At S i w)
    (hl : v.length ≤ w.length) : v <+: w := by
  induction v generalizing i w with
  | nil => exact List.nil_prefix
  | cons c cs ih =>
    cases w with
    | nil => exact absurd hl (Nat.not_succ_le_zero _)
    | cons d ds =>
      have : some c = some d := hv.1.symm.trans hw.1
      cases this
      exact (List.prefix_cons_inj c).mpr (ih hv.2 hw.2 (Nat.le_of_succ_le_succ hl))

/-- Two sequences of the same length that stand at the same position are equal
    (sec-grammar-notation-semantics). -/
theorem At.eq {v w : List Nat} {i : Nat} (hv : At S i v) (hw : At S i w)
    (hl : v.length = w.length) : v = w :=
  (hv.prefix hw (Nat.le_of_eq hl)).eq_of_length hl

/-- The part of the source text between two others stands after the first
    (sec-grammar-notation-semantics). -/
theorem at_mid (a w b : List Nat) : At (a ++ w ++ b).toArray a.length w := by
  have h : ∀ (w' : List Nat) (a' : List Nat), At (a' ++ w' ++ b).toArray a'.length w' := by
    intro w'
    induction w' with
    | nil => intro _; trivial
    | cons c cs ih =>
      intro a'
      refine ⟨by simp, ?_⟩
      have := ih (a' ++ [c])
      simpa using this
  exact h w a

/-- A sequence stands at `i` exactly when it is `S[i, i + |w|)` and the source text is long enough
    (sec-grammar-notation-semantics). -/
theorem at_iff_slice (w : List Nat) (i : Nat) (hw : w ≠ []) :
    At S i w ↔ slice S i (i + w.length) = w := by
  have key : ∀ (w' : List Nat) (i : Nat), At S i w' → slice S i (i + w'.length) = w' := by
    intro w' i h
    refine List.ext_getElem? fun k => ?_
    simp only [slice, Array.getElem?_toList, Array.getElem?_extract]
    by_cases hk : k < w'.length
    · have hg := h.get hk
      have := (Array.getElem?_eq_some_iff.mp hg).1
      rw [ite_eq_left (by omega), hg, List.getElem?_eq_getElem hk]
    · rw [ite_eq_right (by omega), List.getElem?_eq_none (Nat.not_lt.mp hk)]
  refine ⟨key w i, fun h => ?_⟩
  have hl : (slice S i (i + w.length)).length = w.length := by rw [h]
  have hpos : 0 < w.length := List.length_pos_iff.mpr hw
  simp only [slice, Array.length_toList, Array.size_extract] at hl
  have : ∀ (w' : List Nat) (i : Nat), (∀ k, k < w'.length → S[i + k]? = w'[k]?) → At S i w' := by
    intro w'
    induction w' with
    | nil => intro _ _; trivial
    | cons c cs ih =>
      intro i hk
      refine ⟨by simpa using hk 0 (by simp), ih (i + 1) fun k hk' => ?_⟩
      have := hk (k + 1) (by simp; omega)
      rw [Nat.add_assoc, Nat.add_comm 1 k]
      simpa using this
  refine this w i fun k hk => ?_
  have hg : (slice S i (i + w.length))[k]? = w[k]? := by rw [h]
  simp only [slice, Array.getElem?_toList, Array.getElem?_extract] at hg
  rw [ite_eq_left (by omega)] at hg
  exact hg

end

/-! ## Match of `IdentifierStart`, `IdentifierPart` and `IdentifierReservedWord` -/

section
variable {U : Unicode} {S : Array Nat} {X : Ext}

/-- A literal of one code point (sec-match step 1). -/
theorem match_lit1 (c i : Nat) (Γ : Env) :
    Match grammar S X (.lit [c] false) i Γ
      (if S[i]? = some c then some (i + 1, Γ) else none) := by
  have h := Match.lit (g := grammar) (S := S) (X := X) (cps := [c]) (ci := false) (i := i) (Γ := Γ)
  have hs : ((litStep S [c] false i).map (·, Γ)) =
      if S[i]? = some c then some (i + 1, Γ) else none := by
    have := litAt_iff (S := S) [c] i
    simp only [At, and_true] at this
    unfold litStep
    by_cases hc : S[i]? = some c
    · simp [hc, this.mpr hc]
    · have : litAt S false [c] i = false := by
        cases hl : litAt S false [c] i
        · rfl
        · exact absurd (this.mp hl) hc
      simp [hc, this]
  rwa [hs] at h

/-- **Match of `IdentifierStart`** (sec-identifier-syntax, notation.identifier.start): it matches
    one code point, exactly where a code point that can start an identifier is. -/
theorem match_start (hX : U.Answers S X) (i : Nat) (Γ : Env) :
    ((∃ c, S[i]? = some c ∧ U.Start c) →
      Match grammar S X (.ref NT.IdentifierStart) i Γ (some (i + 1, Γ))) ∧
    ((¬ ∃ c, S[i]? = some c ∧ U.Start c) →
      Match grammar S X (.ref NT.IdentifierStart) i Γ none) := by
  have he := Match.ext (g := grammar) (S := S) (X := X) (x := .unicodeIDStart) (i := i) (Γ := Γ)
  rw [hX.1 i] at he
  have h1 := match_lit1 (S := S) (X := X) 36 i Γ
  have h2 := match_lit1 (S := S) (X := X) 95 i Γ
  have wrap : ∀ r : Option (Nat × Env), Match grammar S X rule3 i Γ (r.map fun p => (p.1, Γ)) →
      Match grammar S X (.ref NT.IdentifierStart) i Γ (r.map fun p : Nat × Env => (p.1, Γ)) := by
    intro r h
    have := Match.ref (g := grammar) (n := NT.IdentifierStart) (b := rule3)
      identifier_rules.2.1.2 h
    simpa [Option.map_map, Function.comp_def] using this
  constructor
  · rintro ⟨c, hc, h⟩
    refine wrap (some (i + 1, Γ)) ?_
    simp only [onePoint, hc] at he h1 h2
    by_cases hp : U.idStart c = true
    · simp only [hp] at he
      exact .choiceOk he
    · simp only [hp] at he
      refine .choiceNext he ?_
      rcases h with h | rfl | rfl
      · exact absurd h hp
      · exact .choiceOk h1
      · exact .choiceNext h1 h2
  · intro h
    refine wrap none ?_
    cases hc : S[i]? with
    | none =>
      simp only [onePoint, hc] at he h1 h2
      exact .choiceNext he (.choiceNext h1 h2)
    | some c =>
      have hn : ¬ U.Start c := fun hs => h ⟨c, hc, hs⟩
      simp only [Unicode.Start, not_or] at hn
      simp only [onePoint, hc, hn.1, Option.some.injEq, hn.2.1, hn.2.2] at he h1 h2
      exact .choiceNext he (.choiceNext h1 h2)

/-- **Match of `IdentifierPart`** (sec-identifier-syntax, notation.identifier.part): it matches one
    code point, exactly where a code point that can continue an identifier is. -/
theorem match_part (hX : U.Answers S X) (i : Nat) (Γ : Env) :
    (U.PartAt S i → Match grammar S X (.ref NT.IdentifierPart) i Γ (some (i + 1, Γ))) ∧
    (¬ U.PartAt S i → Match grammar S X (.ref NT.IdentifierPart) i Γ none) := by
  have he := Match.ext (g := grammar) (S := S) (X := X) (x := .unicodeIDContinue) (i := i) (Γ := Γ)
  rw [hX.2 i] at he
  have h1 := match_lit1 (S := S) (X := X) 36 i Γ
  have h2 := match_lit1 (S := S) (X := X) 8204 i Γ
  have h3 := match_lit1 (S := S) (X := X) 8205 i Γ
  have wrap : ∀ r : Option (Nat × Env), Match grammar S X rule4 i Γ (r.map fun p => (p.1, Γ)) →
      Match grammar S X (.ref NT.IdentifierPart) i Γ (r.map fun p : Nat × Env => (p.1, Γ)) := by
    intro r h
    have := Match.ref (g := grammar) (n := NT.IdentifierPart) (b := rule4)
      identifier_rules.2.2.1.2 h
    simpa [Option.map_map, Function.comp_def] using this
  constructor
  · rintro ⟨c, hc, h⟩
    refine wrap (some (i + 1, Γ)) ?_
    simp only [onePoint, hc] at he h1 h2 h3
    by_cases hp : U.idContinue c = true
    · simp only [hp] at he
      exact .choiceOk he
    · simp only [hp] at he
      refine .choiceNext he ?_
      rcases h with h | rfl | rfl | rfl
      · exact absurd h hp
      · exact .choiceOk h1
      · exact .choiceNext h1 (.choiceOk h2)
      · exact .choiceNext h1 (.choiceNext h2 h3)
  · intro h
    refine wrap none ?_
    cases hc : S[i]? with
    | none =>
      simp only [onePoint, hc] at he h1 h2 h3
      exact .choiceNext he (.choiceNext h1 (.choiceNext h2 h3))
    | some c =>
      have hn : ¬ U.Part c := fun hs => h ⟨c, hc, hs⟩
      simp only [Unicode.Part, not_or] at hn
      simp only [onePoint, hc, hn.1, Option.some.injEq, hn.2.1, hn.2.2.1, hn.2.2.2] at he h1 h2 h3
      exact .choiceNext he (.choiceNext h1 (.choiceNext h2 h3))

/-- The repetition `IdentifierPart*` matches the longest sequence of code points that can continue
    an identifier (sec-match step 10), and there is one from every position. -/
theorem star_part (hX : U.Answers S X) (i : Nat) (Γ : Env) :
    ∃ cs, At S i cs ∧ (∀ d ∈ cs, U.Part d) ∧ ¬ U.PartAt S (i + cs.length) ∧
      Match grammar S X (.star (.ref NT.IdentifierPart)) i Γ (some (i + cs.length, Γ)) := by
  by_cases h : U.PartAt S i
  · have hm := (match_part hX i Γ).1 h
    obtain ⟨c, hc, hp⟩ := h
    have hi : i < S.size := (Array.getElem?_eq_some_iff.mp hc).1
    obtain ⟨cs, h1, h2, h3, h4⟩ := star_part hX (i + 1) Γ
    have hl : i + (c :: cs).length = i + 1 + cs.length := by simp only [List.length_cons]; omega
    refine ⟨c :: cs, ⟨hc, h1⟩, ?_, by rwa [hl], by rw [hl]; exact .starStep hm h4⟩
    intro d hd
    cases hd with
    | head => exact hp
    | tail _ hd => exact h2 d hd
  · exact ⟨[], trivial, fun _ hd => (nomatch hd), h, .starDone ((match_part hX i Γ).2 h)⟩
termination_by S.size - i

/-- An ordered choice of literals matches the first one that stands at the position (sec-match
    step 8). -/
theorem match_choiceOf (w : List Nat) (ws : List (List Nat)) (i : Nat) (Γ : Env) :
    Match grammar S X (choiceOf w ws) i Γ
      (((w :: ws).find? (litAt S false · i)).map fun v => (i + v.length, Γ)) := by
  have hl : ∀ v : List Nat, Match grammar S X (.lit v false) i Γ
      (if litAt S false v i then some (i + v.length, Γ) else none) := by
    intro v
    have h := Match.lit (g := grammar) (S := S) (X := X) (cps := v) (ci := false) (i := i) (Γ := Γ)
    unfold litStep at h
    split at h <;> rename_i hv <;> simpa [hv] using h
  induction ws generalizing w with
  | nil =>
    have := hl w
    cases hw : litAt S false w i <;> simpa [choiceOf, List.find?, hw] using this
  | cons v ws ih =>
    have := hl w
    cases hw : litAt S false w i with
    | true =>
      simp only [hw, ite_true] at this
      simpa [choiceOf, List.find?, hw] using Match.choiceOk this
    | false =>
      simp only [hw] at this
      have h2 := Match.choiceNext this (ih v)
      rw [List.find?_cons_of_neg (by simp [hw])]
      exact h2

/-- **Match of `IdentifierReservedWord`** (sec-identifier-syntax): the first word of the production
    that stands at `i`. -/
theorem match_word (i : Nat) (Γ : Env) :
    Match grammar S X (.ref NT.IdentifierReservedWord) i Γ
      ((words.find? (litAt S false · i)).map fun v => (i + v.length, Γ)) := by
  have h := match_choiceOf (S := S) (X := X) (words.headD []) words.tail i Γ
  rw [← rule5_eq] at h
  have hw : words.headD [] :: words.tail = words := by decide +kernel
  rw [hw] at h
  have := Match.ref (g := grammar) (n := NT.IdentifierReservedWord) (b := rule5)
    identifier_rules.2.2.2.2 h
  simpa [Option.map_map, Function.comp_def] using this

/-- Where the name `w` stands, the first word of the production that stands there is a prefix of
    `w`, and it is `w` itself when `w` is a template reserved word (sec-identifier-syntax NOTE).
    This uses that no word is a prefix of a later one. -/
theorem find_word {i : Nat} {w : List Nat} (hw : U.NameAt S i w) :
    (Reserved w → words.find? (litAt S false · i) = some w) ∧
    (¬ Reserved w → ∀ v, words.find? (litAt S false · i) = some v →
      v ≠ [] ∧ v <+: w ∧ v.length < w.length) := by
  have short : ∀ v, words.find? (litAt S false · i) = some v →
      v ∈ words ∧ v ≠ [] ∧ v <+: w := by
    intro v hv
    have hm := List.mem_of_find?_eq_some hv
    have ha := (litAt_iff v i).mp (List.find?_some (p := (litAt S false · i)) hv)
    refine ⟨hm, (words_lower v hm).1, ha.prefix hw.1 ?_⟩
    rcases Nat.lt_or_ge w.length v.length with hlt | hge
    · exact absurd ⟨_, ha.get hlt, U.part_letter (letter_of_lower
        ((words_lower v hm).2 _ (List.getElem_mem hlt)))⟩ hw.2.2
    · exact hge
  constructor
  · intro hr
    have hm := (words_eq.2.2 w).mpr hr
    cases hf : words.find? (litAt S false · i) with
    | none =>
      exact absurd ((litAt_iff w i).mpr hw.1) (List.find?_eq_none.mp hf w hm)
    | some v =>
      obtain ⟨_, _, hp⟩ := short v hf
      obtain ⟨_, as, bs, hs, has⟩ := List.find?_eq_some_iff_append.mp hf
      rw [hs] at hm
      rcases List.mem_append.mp hm with ha | hb
      · have := has w ha
        rw [(litAt_iff w i).mpr hw.1] at this
        exact absurd this (by decide)
      · cases hb with
        | head => rfl
        | tail _ hb =>
          have ho := words_order
          rw [hs] at ho
          exact absurd hp ((List.pairwise_cons.mp (List.pairwise_append.mp ho).2.1).1 w hb)
  · intro hr v hv
    obtain ⟨hm, hne, hp⟩ := short v hv
    refine ⟨hne, hp, ?_⟩
    rcases Nat.lt_or_eq_of_le hp.length_le with h | h
    · exact h
    · exact absurd ((words_eq.2.2 w).mp (hp.eq_of_length h ▸ hm)) hr

/-! ## Match of `Identifier` -/

/-- A name begins at `i` exactly where a code point that can start an identifier is
    (sec-identifier-syntax). -/
theorem nameAt_exists (hX : U.Answers S X) {i c : Nat} (hc : S[i]? = some c) (hs : U.Start c) :
    ∃ cs, U.NameAt S i (c :: cs) := by
  obtain ⟨cs, h1, h2, h3, _⟩ := star_part hX (i + 1) []
  refine ⟨cs, ⟨hc, h1⟩, ⟨c, cs, rfl, hs, h2⟩, ?_⟩
  have hl : i + (c :: cs).length = i + 1 + cs.length := by simp only [List.length_cons]; omega
  rwa [hl]

/-- A position has at most one whole name (sec-identifier-syntax). -/
theorem Unicode.NameAt.unique {i : Nat} {v w : List Nat} (hv : U.NameAt S i v)
    (hw : U.NameAt S i w) : v = w := by
  have aux : ∀ {a b : List Nat}, U.NameAt S i a → U.NameAt S i b → ¬ a.length < b.length := by
    intro a b ha hb hlt
    obtain ⟨c, cs, rfl, _, hp⟩ := hb.2.1
    have hpos : 0 < a.length := List.length_pos_iff.mpr ha.2.1.ne_nil
    refine ha.2.2 ⟨_, hb.1.get hlt, ?_⟩
    obtain ⟨k, hk⟩ : ∃ k, a.length = k + 1 := ⟨a.length - 1, by omega⟩
    simp only [hk, List.getElem_cons_succ]
    exact hp _ (List.getElem_mem _)
  exact hv.1.eq hw.1 (Nat.le_antisymm (Nat.not_lt.mp (aux hw hv)) (Nat.not_lt.mp (aux hv hw)))

/-- Match of `Identifier` where a name stands (sec-identifier-syntax): it is the whole name, unless
    that is a template reserved word. -/
theorem match_name (hX : U.Answers S X) {i : Nat} {w : List Nat} (hw : U.NameAt S i w) (Γ : Env) :
    Match grammar S X (.ref NT.Identifier) i Γ
      (if Reserved w then none else some (i + w.length, Γ)) := by
  have hword := match_word (S := S) (X := X) i Γ
  have hfind := find_word hw
  have hrule : ∀ r : Option (Nat × Env), Match grammar S X rule2 i Γ (r.map fun p => (p.1, Γ)) →
      Match grammar S X (.ref NT.Identifier) i Γ (r.map fun p : Nat × Env => (p.1, Γ)) := by
    intro r h
    have := Match.ref (g := grammar) (n := NT.Identifier) (b := rule2) identifier_rules.1.2 h
    simpa [Option.map_map, Function.comp_def] using this
  by_cases hr : Reserved w
  · rw [ite_eq_left hr]
    rw [hfind.1 hr] at hword
    refine hrule none (.seqFail ?_)
    have hn : Match grammar S X (.not (.ref NT.IdentifierPart)) (i + w.length) Γ
        (some (i + w.length, Γ)) := .not ((match_part hX _ Γ).2 hw.2.2)
    exact .not (.seqOk hword hn)
  · rw [ite_eq_right hr]
    refine hrule (some (i + w.length, Γ)) ?_
    have hlook : Match grammar S X (.not (.seq (.ref NT.IdentifierReservedWord)
        (.not (.ref NT.IdentifierPart)))) i Γ (some (i, Γ)) := by
      cases hf : words.find? (litAt S false · i) with
      | none =>
        rw [hf] at hword
        exact .not (.seqFail hword)
      | some v =>
        obtain ⟨hne, hp, hlt⟩ := hfind.2 hr v hf
        rw [hf] at hword
        have hpart : U.PartAt S (i + v.length) := by
          obtain ⟨c, cs, rfl, _, hps⟩ := hw.2.1
          refine ⟨_, hw.1.get hlt, ?_⟩
          have hpos : 0 < v.length := List.length_pos_iff.mpr hne
          obtain ⟨k, hk⟩ : ∃ k, v.length = k + 1 := ⟨v.length - 1, by omega⟩
          simp only [hk, List.getElem_cons_succ]
          exact hps _ (List.getElem_mem _)
        have hn : Match grammar S X (.not (.ref NT.IdentifierPart)) (i + v.length) Γ none :=
          .not ((match_part hX _ Γ).1 hpart)
        exact .not (.seqOk hword hn)
    obtain ⟨cs, h1, h2, h3, h4⟩ := star_part hX (i + 1) Γ
    obtain ⟨c, ds, rfl, hs, hd⟩ := hw.2.1
    have hl : i + (c :: cs).length = i + 1 + cs.length := by simp only [List.length_cons]; omega
    have hcs : U.NameAt S i (c :: cs) :=
      ⟨⟨hw.1.1, h1⟩, ⟨c, cs, rfl, hs, h2⟩, by rwa [hl]⟩
    have := hw.unique hcs
    cases this
    rw [Option.map_some, hl]
    exact .seqOk hlook (.seqOk ((match_start hX i Γ).1 ⟨c, hw.1.1, hs⟩) h4)

/-- Match of `Identifier` fails where no code point that can start an identifier is
    (notation.identifier.start). -/
theorem match_no_start (hX : U.Answers S X) {i : Nat} (h : ¬ ∃ c, S[i]? = some c ∧ U.Start c)
    (Γ : Env) : Match grammar S X (.ref NT.Identifier) i Γ none := by
  have hword := match_word (S := S) (X := X) i Γ
  have hf : words.find? (litAt S false · i) = none := by
    refine List.find?_eq_none.mpr fun v hv ha => h ?_
    have ha := (litAt_iff v i).mp ha
    obtain ⟨hne, hl⟩ := words_lower v hv
    cases v with
    | nil => exact absurd rfl hne
    | cons c cs => exact ⟨c, ha.1, U.start_letter (letter_of_lower (hl c (.head _)))⟩
  rw [hf] at hword
  exact Match.ref (g := grammar) (n := NT.Identifier) (b := rule2) identifier_rules.1.2
    (.seqOk (.not (.seqFail hword)) (.seqFail ((match_start hX i Γ).2 h)))

/-- **Match of `Identifier`** (sec-identifier-syntax, notation.identifier.start to
    notation.identifier.case-sensitive): for every source text and position, for all answers of the
    external nonterminals that give the properties `U`, and in every environment, it matches
    exactly the whole name that stands at the position, if there is one and it is not a template
    reserved word; otherwise it fails. -/
theorem identifier_iff (hX : U.Answers S X) (i : Nat) (Γ : Env) (r : Option (Nat × Env)) :
    Match grammar S X (.ref NT.Identifier) i Γ r ↔
      (∃ w, U.NameAt S i w ∧ ¬ Reserved w ∧ r = some (i + w.length, Γ)) ∨
      (r = none ∧ ∀ w, U.NameAt S i w → Reserved w) := by
  by_cases h : ∃ c, S[i]? = some c ∧ U.Start c
  · obtain ⟨c, hc, hs⟩ := h
    obtain ⟨cs, hw⟩ := nameAt_exists hX hc hs
    have hm := match_name hX hw Γ
    by_cases hr : Reserved (c :: cs)
    · rw [ite_eq_left hr] at hm
      constructor
      · exact fun h => .inr ⟨h.det hm, fun w hw' => hw'.unique hw ▸ hr⟩
      · rintro (⟨w, hw', hn, _⟩ | ⟨rfl, _⟩)
        · exact absurd (hw'.unique hw ▸ hr) hn
        · exact hm
    · rw [ite_eq_right hr] at hm
      constructor
      · exact fun h => .inl ⟨_, hw, hr, h.det hm⟩
      · rintro (⟨w, hw', _, rfl⟩ | ⟨_, ha⟩)
        · rw [hw'.unique hw]
          exact hm
        · exact absurd (ha _ hw) hr
  · have hm := match_no_start hX h Γ
    have hno : ∀ w, ¬ U.NameAt S i w := by
      rintro w ⟨ha, ⟨c, cs, rfl, hs, _⟩, _⟩
      exact h ⟨c, ha.1, hs⟩
    constructor
    · exact fun h => .inr ⟨h.det hm, fun w hw => absurd hw (hno w)⟩
    · rintro (⟨w, hw, _⟩ | ⟨rfl, _⟩)
      · exact absurd hw (hno w)
      · exact hm

end

/-! ## Accepted names -/

/-- **The name `w` is accepted as an identifier** (notation.identifier.*): in every source text, for
    all answers of the external nonterminals that give the properties `U`, and in every
    environment, where `w` stands at the position `i` and the code point after it, if any, does not
    continue a name, `Identifier` at `i` matches exactly `w`. -/
def Accepted (U : Unicode) (w : List Nat) : Prop :=
  ∀ (S : Array Nat) (X : Ext) (i : Nat) (Γ : Env), U.Answers S X → At S i w →
    ¬ U.PartAt S (i + w.length) →
    ∀ r, Match grammar S X (.ref NT.Identifier) i Γ r ↔ r = some (i + w.length, Γ)

/-- **`w` is not accepted as an identifier** (notation.identifier.reserved): wherever `w` stands at
    `i` in a source text, no match of `Identifier` at `i` is `w`, and if the code point after `w`
    does not continue a name, `Identifier` at `i` fails. -/
def NotAccepted (U : Unicode) (w : List Nat) : Prop :=
  ∀ (S : Array Nat) (X : Ext) (i : Nat) (Γ : Env), U.Answers S X → At S i w →
    (∀ Γ', ¬ Match grammar S X (.ref NT.Identifier) i Γ (some (i + w.length, Γ'))) ∧
    (¬ U.PartAt S (i + w.length) →
      ∀ r, Match grammar S X (.ref NT.Identifier) i Γ r ↔ r = none)

/-- The answers of the external nonterminals for the properties `U` (sec-external-unicode); the
    other external nonterminals fail. -/
def Unicode.ext (U : Unicode) (S : Array Nat) : Ext
  | .unicodeIDStart, i => onePoint U.idStart S i
  | .unicodeIDContinue, i => onePoint U.idContinue S i
  | _, _ => none

/-- `Unicode.ext` gives the properties, so the hypothesis `Answers` can be satisfied for every
    source text and all properties (sec-external-unicode). -/
theorem Unicode.ext_answers (U : Unicode) (S : Array Nat) : U.Answers S (U.ext S) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- `Unicode.ext` respects the conventions of the external nonterminals
    (sec-external-nonterminals-conventions). -/
theorem Unicode.ext_sound (U : Unicode) (S : Array Nat) :
    ExtSound External.mayBeEmpty S (U.ext S) := by
  have h : ∀ p i j, onePoint p S i = some j → j = i + 1 ∧ i < S.size := by
    intro p i j h
    unfold onePoint at h
    split at h
    · rename_i c hc
      split at h
      · cases h
        exact ⟨rfl, (Array.getElem?_eq_some_iff.mp hc).1⟩
      · cases h
    · cases h
  intro x i j hx
  have : j = i + 1 ∧ i < S.size := by
    cases x <;> first | exact h _ _ _ hx | cases hx
  omega

/-- The properties that are given by value on ASCII and by two lists elsewhere
    (sec-external-unicode): what the command `identifier` takes. The structure `Unicode` is
    therefore inhabited. -/
def Unicode.ofLists (starts continues : List Nat) : Unicode where
  idStart c := if c < 128 then Errors.isAsciiLetter c else decide (c < 0x110000) && starts.contains c
  idContinue c :=
    if c < 128 then Errors.isAsciiLetter c || (48 ≤ c && c ≤ 57) || c == 95
    else decide (c < 0x110000) && continues.contains c
  asciiStart c h := by simp [h]
  asciiContinue c h := by simp [h]
  validStart c h := by
    by_cases hc : c < 128
    · omega
    · simp only [hc, ite_false, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1
  validContinue c h := by
    by_cases hc : c < 128
    · omega
    · simp only [hc, ite_false, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1

section
variable {U : Unicode}

/-- A sequence stands at the start of the source text that consists of it
    (sec-grammar-notation-semantics). -/
theorem at_self (w : List Nat) : At w.toArray 0 w := by
  simpa using at_mid [] w []

/-- Nothing continues a name at the end of the input (sec-identifier-syntax). -/
theorem partAt_end (U : Unicode) (w : List Nat) : ¬ U.PartAt w.toArray (0 + w.length) := by
  rintro ⟨c, hc, _⟩
  simp at hc

/-- **The accepted names** (sec-identifier-syntax): exactly the IdentifierNames without escape
    sequences that are not template reserved words. -/
theorem accepted_iff (w : List Nat) : Accepted U w ↔ U.IdName w ∧ ¬ Reserved w := by
  constructor
  · intro h
    have hm := (h w.toArray _ 0 [] (U.ext_answers _) (at_self w) (partAt_end U w) _).mpr rfl
    rcases (identifier_iff (U.ext_answers _) _ _ _).mp hm with ⟨v, hv, hn, he⟩ | ⟨he, _⟩
    · simp only [Option.some.injEq, Prod.mk.injEq, and_true, Nat.add_left_cancel_iff] at he
      have := hv.1.eq (at_self w) he.symm
      subst this
      exact ⟨hv.2.1, hn⟩
    · cases he
  · rintro ⟨hw, hr⟩ S X i Γ hX ha hp r
    have hm := match_name hX ⟨ha, hw, hp⟩ Γ
    rw [ite_eq_right hr] at hm
    exact ⟨fun h => h.det hm, fun h => h ▸ hm⟩

/-- **A template reserved word is not accepted** (notation.identifier.reserved), in any source text. -/
theorem notAccepted_of {w : List Nat} (hr : Reserved w) : NotAccepted U w := by
  intro S X i Γ hX ha
  constructor
  · intro Γ' hm
    rcases (identifier_iff hX _ _ _).mp hm with ⟨v, hv, hn, he⟩ | ⟨he, _⟩
    · simp only [Option.some.injEq, Prod.mk.injEq, Nat.add_left_cancel_iff] at he
      have := hv.1.eq ha he.1.symm
      subst this
      exact hn hr
    · cases he
  · intro hp r
    have hm := match_name hX ⟨ha, U.idName_reserved hr, hp⟩ Γ
    rw [ite_eq_left hr] at hm
    exact ⟨fun h => h.det hm, fun h => h ▸ hm⟩

/-- No sequence is both accepted and not accepted (sec-identifier-syntax). -/
theorem not_accepted_and_notAccepted (w : List Nat) : ¬ (Accepted U w ∧ NotAccepted U w) := by
  rintro ⟨h, h'⟩
  exact (h' w.toArray _ 0 [] (U.ext_answers _) (at_self w)).1 []
    ((h w.toArray _ 0 [] (U.ext_answers _) (at_self w) (partAt_end U w) _).mpr rfl)

/-! ## The requirements -/

/-- **notation.identifier.start**: among the sequences whose code points after the first can continue
    an identifier and that are not template reserved words, exactly those are accepted whose first
    code point has the property `ID_Start` or is `$` or `_`. -/
theorem identifier_start (c : Nat) (cs : List Nat) (hcs : ∀ d ∈ cs, U.Part d)
    (hr : ¬ Reserved (c :: cs)) :
    Accepted U (c :: cs) ↔ (U.idStart c = true ∨ c = 0x24 ∨ c = 0x5F) := by
  rw [accepted_iff]
  constructor
  · rintro ⟨⟨_, _, h, hs, _⟩, _⟩
    cases h
    exact hs
  · exact fun hs => ⟨⟨c, cs, rfl, hs, hcs⟩, hr⟩

/-- **notation.identifier.start**, for a single code point, without a condition on reserved words:
    it is accepted as an identifier exactly if it has the property `ID_Start` or is `$` or `_`. -/
theorem identifier_start_single (c : Nat) :
    Accepted U [c] ↔ (U.idStart c = true ∨ c = 0x24 ∨ c = 0x5F) := by
  refine identifier_start c [] (fun _ h => nomatch h) fun h => ?_
  have hl : ∀ w ∈ words, w.length ≠ 1 := by decide +kernel
  exact hl _ ((words_eq.2.2 _).mpr h) rfl

/-- **notation.identifier.part**: among the sequences whose first code point can start an identifier
    and that are not template reserved words, exactly those are accepted of which each subsequent
    code point has the property `ID_Continue` or is `$`, U+200C or U+200D. -/
theorem identifier_part (c : Nat) (cs : List Nat) (hc : U.Start c) (hr : ¬ Reserved (c :: cs)) :
    Accepted U (c :: cs) ↔
      ∀ d ∈ cs, U.idContinue d = true ∨ d = 0x24 ∨ d = 0x200C ∨ d = 0x200D := by
  rw [accepted_iff]
  constructor
  · rintro ⟨⟨_, _, h, _, hp⟩, _⟩
    cases h
    exact hp
  · exact fun hp => ⟨⟨c, cs, rfl, hc, hp⟩, hr⟩

/-- **notation.identifier.part**, the longest match: a match of `Identifier` never ends before a code
    point that can continue an identifier, so such a code point after a name belongs to it. -/
theorem identifier_longest {S : Array Nat} {X : Ext} (hX : U.Answers S X) {i j : Nat} {Γ Γ' : Env}
    (h : Match grammar S X (.ref NT.Identifier) i Γ (some (j, Γ'))) : ¬ U.PartAt S j := by
  rcases (identifier_iff hX _ _ _).mp h with ⟨w, hw, _, he⟩ | ⟨he, _⟩
  · cases he
    exact hw.2.2
  · cases he

/-- **notation.identifier.reserved**: none of the 48 template reserved words is accepted as an
    identifier, and every other IdentifierName is. -/
theorem identifier_reserved :
    reservedWords.length = 48 ∧ (∀ s ∈ reservedWords, NotAccepted U (codes s)) ∧
    ∀ w, U.IdName w → (NotAccepted U w ↔ ∃ s ∈ reservedWords, codes s = w) := by
  refine ⟨by decide, fun s hs => notAccepted_of ⟨s, hs, rfl⟩, fun w hw => ⟨fun h => ?_, notAccepted_of⟩⟩
  by_cases hr : Reserved w
  · exact hr
  · exact absurd ⟨(accepted_iff w).mpr ⟨hw, hr⟩, h⟩ (not_accepted_and_notAccepted w)

/-- The template reserved words that have another one as a proper prefix are `instanceof` and
    `interface`, with the prefix `in` (sec-identifier-syntax NOTE). -/
theorem reserved_extension {w cs : List Nat} (hw : Reserved w) (hne : cs ≠ [])
    (h : Reserved (w ++ cs)) :
    w = codes "in" ∧ (w ++ cs = codes "instanceof" ∨ w ++ cs = codes "interface") := by
  have key : ∀ a ∈ words, ∀ b ∈ words, a <+: b → a.length < b.length →
      a = codes "in" ∧ (b = codes "instanceof" ∨ b = codes "interface") := by decide +kernel
  refine key w ((words_eq.2.2 w).mpr hw) _ ((words_eq.2.2 _).mpr h) (List.prefix_append w cs) ?_
  have := List.length_pos_iff.mpr hne
  simp only [List.length_append]
  omega

/-- **notation.identifier.reserved-prefix**: a name of which a template reserved word is a proper
    prefix is accepted. The two exceptions are `instanceof` and `interface`, which have the proper
    prefix `in` and are template reserved words themselves (notation.identifier.reserved). -/
theorem identifier_reserved_prefix {s : String} (hs : s ∈ reservedWords) {cs : List Nat}
    (hne : cs ≠ []) (hcs : ∀ d ∈ cs, U.Part d)
    (h1 : codes s ++ cs ≠ codes "instanceof") (h2 : codes s ++ cs ≠ codes "interface") :
    Accepted U (codes s ++ cs) := by
  have hr : Reserved (codes s) := ⟨s, hs, rfl⟩
  refine (accepted_iff _).mpr ⟨?_, fun h => ?_⟩
  · obtain ⟨c, ds, he, hc, hd⟩ := U.idName_reserved hr
    refine ⟨c, ds ++ cs, by rw [he]; rfl, hc, fun d hm => ?_⟩
    rcases List.mem_append.mp hm with hm | hm
    · exact hd d hm
    · exact hcs d hm
  · rcases (reserved_extension hr hne h).2 with h | h
    · exact h1 h
    · exact h2 h

/-- **notation.identifier.reserved-prefix**, the names it gives: `inx`, `iffy` and `classes` are
    accepted. They satisfy the hypotheses of `identifier_reserved_prefix`. -/
theorem identifier_reserved_prefix_named :
    ∀ s ∈ ["inx", "iffy", "classes"], Accepted U (codes s) := by
  have hl : ∀ {ds : List Nat}, (∀ d ∈ ds, Errors.isAsciiLetter d = true) → ∀ d ∈ ds, U.Part d :=
    fun h d hd => U.part_letter (h d hd)
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact identifier_reserved_prefix (s := "in") (by decide) (cs := codes "x") (by decide)
      (hl (by decide)) (by decide) (by decide)
  · exact identifier_reserved_prefix (s := "if") (by decide) (cs := codes "fy") (by decide)
      (hl (by decide)) (by decide) (by decide)
  · exact identifier_reserved_prefix (s := "class") (by decide) (cs := codes "es") (by decide)
      (hl (by decide)) (by decide) (by decide)

/-- **notation.identifier.contextual**: the names `as`, `async`, `from`, `get`, `of`, `set`,
    `undefined`, `NaN` and `Infinity` are accepted. -/
theorem identifier_contextual :
    ∀ s ∈ ["as", "async", "from", "get", "of", "set", "undefined", "NaN", "Infinity"],
      Accepted U (codes s) := by
  intro s hs
  have h : ∀ s ∈ ["as", "async", "from", "get", "of", "set", "undefined", "NaN", "Infinity"],
      codes s ≠ [] ∧ (∀ c ∈ codes s, Errors.isAsciiLetter c = true) ∧ ¬ Reserved (codes s) := by
    decide +kernel
  obtain ⟨h1, h2, h3⟩ := h s hs
  exact (accepted_iff _).mpr ⟨U.idName_letters h1 h2, h3⟩

/-- **notation.identifier.case-sensitive**: of the names that differ from a template reserved word at
    most in ASCII case, exactly those with an upper case letter are accepted. -/
theorem identifier_case_sensitive {w : List Nat} (h : Reserved (w.map lowerAscii)) :
    Accepted U w ↔ ∃ c ∈ w, 65 ≤ c ∧ c ≤ 90 := by
  obtain ⟨hne, hl⟩ := h.lower
  have hletter : ∀ c ∈ w, Errors.isAsciiLetter c = true := by
    intro c hc
    have := hl _ (List.mem_map_of_mem hc)
    simp only [lowerAscii] at this
    simp only [Errors.isAsciiLetter, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    split at this <;> omega
  have hw : w ≠ [] := fun h => hne (by rw [h]; rfl)
  rw [accepted_iff]
  constructor
  · rintro ⟨_, hr⟩
    refine Classical.byContradiction fun hn => hr ?_
    have : w.map lowerAscii = w := by
      refine (List.map_congr_left fun c hc => ?_).trans (List.map_id w)
      have : ¬ (65 ≤ c ∧ c ≤ 90) := fun hh => hn ⟨c, hc, hh⟩
      simp [lowerAscii, this]
    exact this ▸ h
  · rintro ⟨c, hc, h1, h2⟩
    refine ⟨U.idName_letters hw hletter, fun hr => ?_⟩
    have := hr.lower.2 c hc
    omega

/-- **notation.identifier.case-sensitive**, the names it gives: `If`, `NULL` and `True` are accepted.
    They satisfy the hypothesis of `identifier_case_sensitive`. -/
theorem identifier_case_sensitive_named :
    ∀ s ∈ ["If", "NULL", "True"], Accepted U (codes s) := by
  intro s hs
  have h : ∀ s ∈ ["If", "NULL", "True"], Reserved ((codes s).map lowerAscii) ∧
      ∃ c ∈ codes s, 65 ≤ c ∧ c ≤ 90 := by decide +kernel
  exact (identifier_case_sensitive (h s hs).1).mpr (h s hs).2

/-- **notation.identifier.no-escapes**: `Identifier` fails at a `\`, whatever follows it (so also at
    `\u0061` and `\u{61}`); no match of `Identifier` contains a `\`; and a name before a `\` ends
    there, so that the escape sequence is not part of the identifier. -/
theorem identifier_no_escapes {S : Array Nat} {X : Ext} (hX : U.Answers S X) (i : Nat) (Γ : Env) :
    (S[i]? = some 0x5C → ∀ r, Match grammar S X (.ref NT.Identifier) i Γ r ↔ r = none) ∧
    (∀ j Γ', Match grammar S X (.ref NT.Identifier) i Γ (some (j, Γ')) →
      ∀ k, i ≤ k → k < j → S[k]? ≠ some 0x5C) ∧
    (∀ w, U.IdName w → ¬ Reserved w → At S i (w ++ [0x5C]) →
      ∀ r, Match grammar S X (.ref NT.Identifier) i Γ r ↔ r = some (i + w.length, Γ)) := by
  refine ⟨fun hc r => ?_, fun j Γ' h k h1 h2 hk => ?_, fun w hw hr ha r => ?_⟩
  · have hm := match_no_start hX (i := i) (Γ := Γ) (by
      rintro ⟨c, hc', hs⟩
      rw [hc] at hc'
      cases hc'
      exact U.backslash.1 hs)
    exact ⟨fun h => h.det hm, fun h => h ▸ hm⟩
  · rcases (identifier_iff hX _ _ _).mp h with ⟨w, ⟨ha, ⟨c, cs, rfl, hs, hp⟩, _⟩, _, he⟩ | ⟨he, _⟩
    · cases he
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h1
      have hn : n < (c :: cs).length := by omega
      have := (ha.get hn).symm.trans hk
      simp only [Option.some.injEq] at this
      cases n with
      | zero => exact U.backslash.1 (this ▸ hs)
      | succ n =>
        simp only [List.getElem_cons_succ] at this
        exact U.backslash.2 (this ▸ hp _ (List.getElem_mem _))
    · cases he
  · obtain ⟨h1, h2⟩ := (at_append _ _ _).mp ha
    refine (accepted_iff w).mpr ⟨hw, hr⟩ S X i Γ hX h1 ?_ r
    rintro ⟨c, hc, hp⟩
    rw [h2.1] at hc
    cases hc
    exact U.backslash.2 hp

end

/-! ## Code points outside the Basic Multilingual Plane -/

/-- The UTF-16 code units of a sequence of code points (ECMA-262 *UTF16EncodeCodePoint*;
    sec-source-text-encoding): a code point outside the Basic Multilingual Plane is a surrogate
    pair. -/
def utf16 : List Nat → List Nat
  | [] => []
  | c :: cs =>
    if c < 0x10000 then c :: utf16 cs
    else ((c - 0x10000) / 0x400 + 0xD800) :: ((c - 0x10000) % 0x400 + 0xDC00) :: utf16 cs

/-- A code point that is not a surrogate (sec-source-text-encoding). -/
def IsScalar (c : Nat) : Prop := c < 0xD800 ∨ (0xDFFF < c ∧ c < 0x110000)

/-- **The source text of a string is its code points** (sec-source-text-encoding): decoding the UTF-16
    code units of a sequence of code points gives the sequence back. -/
theorem utf16ToCps_utf16 (cs : List Nat) (h : ∀ c ∈ cs, IsScalar c) : utf16ToCps (utf16 cs) = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have ih := ih fun d hd => h d (.tail _ hd)
    have hc := h c (.head _)
    unfold IsScalar at hc
    unfold utf16
    split
    · rename_i hlt
      have hl : isLeadSurrogate c = false := by
        simp only [isLeadSurrogate, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        omega
      cases hu : utf16 cs with
      | nil => rw [hu] at ih; rw [← ih]; rfl
      | cons d ds => rw [utf16ToCps, ← hu, ih]; simp [hl]
    · rw [utf16ToCps_pair, ih]
      · congr 1
        omega
      · simp only [isLeadSurrogate, Bool.and_eq_true, decide_eq_true_eq]
        omega
      · simp only [isTrailSurrogate, Bool.and_eq_true, decide_eq_true_eq]
        omega

/-- **notation.identifier.supplementary**: in the source text given by the UTF-16 code units of
    `a ++ w ++ b`, a name `w` that contains a code point outside the Basic Multilingual Plane is
    accepted at its position, if its first code point can start an identifier and each other one can
    continue it: a surrogate pair counts as the one code point it encodes. No such name is a
    template reserved word. `b` is what follows the name. -/
theorem identifier_supplementary {U : Unicode} (a b : List Nat) (c : Nat) (cs : List Nat)
    (hsup : ∃ d ∈ c :: cs, 0x10000 ≤ d)
    (hc : U.idStart c = true ∨ c = 0x24 ∨ c = 0x5F)
    (hcs : ∀ d ∈ cs, U.idContinue d = true ∨ d = 0x24 ∨ d = 0x200C ∨ d = 0x200D)
    (hsc : ∀ d ∈ a ++ (c :: cs) ++ b, IsScalar d) (hb : ∀ d, b.head? = some d → ¬ U.Part d)
    {X : Ext} (hX : U.Answers (utf16ToCps (utf16 (a ++ (c :: cs) ++ b))).toArray X) (Γ : Env)
    (r : Option (Nat × Env)) :
    Match grammar (utf16ToCps (utf16 (a ++ (c :: cs) ++ b))).toArray X (.ref NT.Identifier)
      a.length Γ r ↔ r = some (a.length + (c :: cs).length, Γ) := by
  rw [utf16ToCps_utf16 _ hsc] at hX ⊢
  have hr : ¬ Reserved (c :: cs) := by
    intro h
    obtain ⟨d, hd, hge⟩ := hsup
    have := h.lower.2 d hd
    omega
  refine (accepted_iff _).mpr ⟨⟨c, cs, rfl, hc, hcs⟩, hr⟩ _ X _ Γ hX (at_mid _ _ _) ?_ r
  rintro ⟨d, hd, hp⟩
  refine hb d ?_ hp
  rw [List.getElem?_toArray, List.getElem?_append_right (by simp)] at hd
  simpa [List.head?_eq_getElem?] using hd

/-- **notation.identifier.supplementary**, for a single code point outside the Basic Multilingual
    Plane: the identifier consists of one code point exactly if it has the property `ID_Start`. -/
theorem identifier_supplementary_single {U : Unicode} {c : Nat} (hc : 0x10000 ≤ c) :
    Accepted U [c] ↔ U.idStart c = true := by
  rw [identifier_start_single]
  constructor
  · rintro (h | h | h)
    · exact h
    · omega
    · omega
  · exact .inl

/-- The hypotheses of `identifier_supplementary` hold for `{x𝑥y}` with U+1D465 MATHEMATICAL ITALIC
    SMALL X, the example of notation.identifier.supplementary: its UTF-16 code units are the
    surrogate pair D835 DC65. -/
example : utf16 [0x7B, 0x78, 0x1D465, 0x79, 0x7D] = [0x7B, 0x78, 0xD835, 0xDC65, 0x79, 0x7D] ∧
    ∃ U : Unicode, ∀ Γ, Match grammar
      (utf16ToCps (utf16 ([0x7B] ++ ([0x78, 0x1D465, 0x79]) ++ [0x7D]))).toArray
      (U.ext (utf16ToCps (utf16 ([0x7B] ++ ([0x78, 0x1D465, 0x79]) ++ [0x7D]))).toArray)
      (.ref NT.Identifier) 1 Γ (some (4, Γ)) := by
  refine ⟨by decide, .ofLists [0x1D465] [0x1D465], fun Γ => ?_⟩
  refine (identifier_supplementary (U := .ofLists [0x1D465] [0x1D465]) [0x7B] [0x7D] 0x78
    [0x1D465, 0x79] ⟨0x1D465, by decide, by decide⟩ (.inl (by decide)) ?_ ?_ ?_
    (Unicode.ext_answers _ _) Γ _).mpr rfl
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> exact .inl (by decide)
  · intro d hd
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> simp [IsScalar]
  · intro d hd
    simp only [List.head?_cons, Option.some.injEq] at hd
    subst hd
    rintro (h | h | h | h)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)

end SvelteSyntax.Pkg00Front02
