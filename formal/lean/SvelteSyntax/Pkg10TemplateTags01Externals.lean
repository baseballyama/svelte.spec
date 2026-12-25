/-
  Annex D.4 (SvelteSyntax), work package 10-template-tags-01: the external nonterminals
  `@LexicalDeclaration` (sec-externallexicaldeclaration) and `@SnippetParameters`
  (sec-externalsnippetparameters) as algorithms over the ECMAScript parser.

  The other models take the answers of these external nonterminals as a table. The requirements
  decl.syntax.not-declaration and snippet.syntax.type-parameters speak about the steps of the two
  algorithms, so they are defined here, with only the results of the ECMAScript parser as a
  parameter (`Parser`). `tagExt` is the recognizer that the command `template-tags` runs: it
  answers the two external nonterminals with the algorithms and the others from the table.
-/
import SvelteSyntax.Pkg10TemplateTags01Tags
import SvelteSyntax.Parse

namespace SvelteSyntax.Pkg10TemplateTags01

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Pkg00Front01

/-! ## The ECMAScript parser -/

/-- The result of parsing a StatementListItem (sec-externallexicaldeclaration step 3): a lexical or
    variable declaration whose kind is `let` or `const`, with its end; an expression statement;
    another statement; or a failure at a position. -/
inductive Statement where
  | declaration (stop : Nat)
  | expressionStatement
  | other
  | fails (pos : Nat)
deriving Repr, BEq, DecidableEq, Inhabited

/-- The results of the ECMAScript parser (the TypeScript parser if [TS] is true) that the two
    algorithms use, for a fixed source text and [TS]
    (sec-external-nonterminals-ecmascript-parser): a parameter of the model, never an axiom.

    * `statement i`: the StatementListItem at `i`;
    * `typeParameters a b`: whether the text from `a` to `b` is a TypeScript type parameter list;
    * `parameters k`: FormalParameters at `k` as the parameters of an arrow function, followed by
      the token `)`: the end of that token. -/
structure Parser where
  statement : Nat → Statement
  typeParameters : Nat → Nat → Bool
  parameters : Nat → Option Nat

/-- The answer of the declaration oracle of the classifier of syntax errors, from the result of the
    parser (sec-externallexicaldeclaration steps 3 and 4). -/
def Parser.declOracle (P : Parser) : Full.DeclOracle := fun i =>
  match P.statement i with
  | .declaration _ => none
  | .expressionStatement => some .expressionStatement
  | .other => some .otherStatement
  | .fails p => some (.parser p)

/-! ## The algorithms -/

/-- **ExternalLexicalDeclaration(S, i)** (sec-externallexicaldeclaration). `X` answers whether a
    code point outside ASCII is an *IdentifierPart*. -/
def externalLexicalDeclaration (S : Array Nat) (X : Ext) (P : Parser) (i : Nat) : Option Nat :=
  -- step 1
  if Int.declStepOneInt S X i then none
  -- step 2
  else if !Int.declWordInt S X i then none
  else
    -- steps 3 to 5
    match P.statement i with
    | .declaration j => if i < j ∧ j ≤ S.size then some j else none
    | _ => none

/-- Steps 3 and 4 of ExternalSnippetParameters from the position `k` (sec-externalsnippetparameters):
    white space, `(`, and the formal parameters up to the end of `)`. -/
def parameterList (S : Array Nat) (P : Parser) (k : Nat) : Option Nat :=
  let m := skipWsFrom S S.size k
  if S[m]? = some 40 then
    match P.parameters (m + 1) with
    | some e => if m < e ∧ e ≤ S.size then some e else none
    | none => none
  else none

/-- **ExternalSnippetParameters(S, i)** (sec-externalsnippetparameters): steps 1 to 4. Steps 5 and
    6 only choose the code of a failure (`Errors.extCode`). -/
def externalSnippetParameters (S : Array Nat) (ts : Bool) (P : Parser) (i : Nat) : Option Nat :=
  -- step 2: type parameters only when [TS] is true
  if ts = true ∧ S[i]? = some 60 then
    match bracketScan S (S.size + 1) (i + 1) [.angle] with
    | .close c => if P.typeParameters i (c + 1) then parameterList S P (c + 1) else none
    | .fail _ => none
  else parameterList S P i

/-! ## The recognizer -/

/-- The recognizer of the command `template-tags` (sec-external-nonterminals): `@LexicalDeclaration`
    and `@SnippetParameters` by their algorithms from the results `P` of the parser; the Unicode
    properties of an ASCII code point by its value, of another one by the table, always one code
    point long (sec-external-unicode); the others by the table
    `X`, without the answers that sec-external-nonterminals-conventions excludes. -/
def tagExt (S : Array Nat) (ts : Bool) (P : Parser) (X : Ext) : Ext := fun x i =>
  match x with
  | .unicodeIDStart =>
    if cpAt S i < 128 then (if isAsciiLetter (cpAt S i) then some (i + 1) else none)
    else (if guardExt S X .unicodeIDStart i = some (i + 1) then some (i + 1) else none)
  | .unicodeIDContinue =>
    if cpAt S i < 128 then
      (if isAsciiLetter (cpAt S i) || (48 ≤ cpAt S i && cpAt S i ≤ 57) || cpAt S i == 95 then
        some (i + 1) else none)
    else (if guardExt S X .unicodeIDContinue i = some (i + 1) then some (i + 1) else none)
  | .lexicalDeclaration => externalLexicalDeclaration S (guardExt S X) P i
  | .snippetParameters => externalSnippetParameters S ts P i
  | x => guardExt S X x i

/-- The recognizer answers `@LexicalDeclaration` by ExternalLexicalDeclaration
    (sec-externallexicaldeclaration). -/
def DeclarationsBy (S : Array Nat) (X : Ext) (P : Parser) : Prop :=
  ∀ i, X .lexicalDeclaration i = externalLexicalDeclaration S X P i

/-- The recognizer answers `@SnippetParameters` by ExternalSnippetParameters
    (sec-externalsnippetparameters). -/
def ParametersBy (S : Array Nat) (ts : Bool) (X : Ext) (P : Parser) : Prop :=
  ∀ i, X .snippetParameters i = externalSnippetParameters S ts P i

/-- The recognizer answers the Unicode properties for exactly one code point, and those of an ASCII
    code point by its value (sec-external-unicode): `ID_Start` for the letters, and `ID_Continue`
    for the letters, the digits and `_`. -/
def UnicodeBy (S : Array Nat) (X : Ext) : Prop :=
  ∀ i j,
    (X .unicodeIDStart i = some j → j = i + 1 ∧ (cpAt S i < 128 → isAsciiLetter (cpAt S i) = true)) ∧
    (X .unicodeIDContinue i = some j → j = i + 1 ∧ (cpAt S i < 128 → isAsciiLetter (cpAt S i) = true ∨
      (48 ≤ cpAt S i ∧ cpAt S i ≤ 57) ∨ cpAt S i = 95))

theorem cpAt_lt {S : Array Nat} {i : Nat} (h : cpAt S i < 0x110000) : S[i]? = some (cpAt S i) := by
  unfold cpAt at h ⊢
  cases hi : S[i]? with
  | none => rw [hi] at h; simp at h
  | some c => rfl

theorem lt_size {S : Array Nat} {i c : Nat} (h : S[i]? = some c) : i < S.size :=
  (Array.getElem?_eq_some_iff.mp h).1

/-- The words of steps 1 and 2 depend on the recognizer only through *IdentifierPart*
    (sec-externallexicaldeclaration). -/
theorem externalLexicalDeclaration_congr {S : Array Nat} {X Y : Ext} (P : Parser)
    (h : ∀ q, isIdentifierPartAt S X q = isIdentifierPartAt S Y q) (i : Nat) :
    externalLexicalDeclaration S X P i = externalLexicalDeclaration S Y P i := by
  have hw : ∀ i w, Int.wordAtInt S X i w = Int.wordAtInt S Y i w := by
    intro i w; simp [Int.wordAtInt, h]
  have hw : Int.wordAtInt S X i = Int.wordAtInt S Y i := funext (hw i)
  unfold externalLexicalDeclaration Int.declStepOneInt Int.declWordInt
  rw [hw]

/-- Bracket matching does not go back (sec-bracket-matching). -/
theorem bracketScan_le {S : Array Nat} {n k : Nat} {stk : List BracketFrame} {c : Nat}
    (h : bracketScan S n k stk = .close c) : k ≤ c := by
  induction n generalizing k stk with
  | zero => unfold bracketScan at h; cases h
  | succ n ih =>
    cases stk with
    | nil => unfold bracketScan at h; cases h; exact Nat.le_refl _
    | cons top rest =>
      unfold bracketScan at h
      simp only at h
      repeat' split at h
      all_goals first
        | (cases h; done)
        | (cases h; exact Nat.le_refl _)
        | (have := ih h; omega)

/-- **The recognizer of the command satisfies the hypotheses of the theorems** (`DeclarationsBy`,
    `ParametersBy`, `UnicodeBy`, and `ExtSound`), for every source text, table and parser result, so
    the theorems speak about what the command runs. -/
theorem tagExt_spec (S : Array Nat) (ts : Bool) (P : Parser) (X : Ext) :
    ExtSound External.mayBeEmpty S (tagExt S ts P X) ∧ DeclarationsBy S (tagExt S ts P X) P ∧
      ParametersBy S ts (tagExt S ts P X) P ∧ UnicodeBy S (tagExt S ts P X) := by
  have hg := guardExt_sound S X
  have hlist : ∀ {k e}, parameterList S P k = some e → k < e ∧ e ≤ S.size := by
    intro k e h
    have hle : ∀ n k, k ≤ skipWsFrom S n k := by
      intro n
      induction n with
      | zero => intro k; exact Nat.le_refl _
      | succ n ih =>
        intro k; unfold skipWsFrom; split
        · exact Nat.le_trans (Nat.le_succ _) (ih _)
        · exact Nat.le_refl _
    have := hle S.size k
    unfold parameterList at h
    simp only at h
    split at h
    · split at h
      · split at h
        · rename_i hc; cases h; omega
        · cases h
      · cases h
    · cases h
  refine ⟨?_, ?_, fun _ => rfl, ?_⟩
  · intro x i j h
    cases x with
    | lexicalDeclaration =>
      have h : externalLexicalDeclaration S (guardExt S X) P i = some j := h
      unfold externalLexicalDeclaration at h
      split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · split at h
            · rename_i hc; cases h; exact ⟨Nat.le_of_lt hc.1, hc.2, fun e => by omega⟩
            · cases h
          · cases h
    | snippetParameters =>
      have h : externalSnippetParameters S ts P i = some j := h
      have key : i < j ∧ j ≤ S.size := by
        unfold externalSnippetParameters at h
        split at h
        · split at h
          · rename_i c hc
            split at h
            · have hle := hlist h
              have : i ≤ c := by
                have := bracketScan_le hc
                omega
              omega
            · cases h
          · cases h
        · exact hlist h
      exact ⟨Nat.le_of_lt key.1, key.2, fun e => by omega⟩
    | unicodeIDStart =>
      have h : (if cpAt S i < 128 then (if isAsciiLetter (cpAt S i) then some (i + 1) else none)
        else (if guardExt S X .unicodeIDStart i = some (i + 1) then some (i + 1) else none)) = some j := h
      split at h
      · rename_i hc
        have := lt_size (cpAt_lt (Nat.lt_trans hc (by decide)))
        split at h <;> cases h
        exact ⟨by omega, by omega, fun e => by omega⟩
      · split at h
        · rename_i h'; cases h; exact hg _ _ _ h'
        · cases h
    | unicodeIDContinue =>
      have h : (if cpAt S i < 128 then
          (if isAsciiLetter (cpAt S i) || (48 ≤ cpAt S i && cpAt S i ≤ 57) || cpAt S i == 95 then
            some (i + 1) else none)
        else (if guardExt S X .unicodeIDContinue i = some (i + 1) then some (i + 1) else none)) = some j := h
      split at h
      · rename_i hc
        have := lt_size (cpAt_lt (Nat.lt_trans hc (by decide)))
        split at h <;> cases h
        exact ⟨by omega, by omega, fun e => by omega⟩
      · split at h
        · rename_i h'; cases h; exact hg _ _ _ h'
        · cases h
    | _ => exact hg _ _ _ h
  · intro i
    refine externalLexicalDeclaration_congr P (fun q => ?_) i
    unfold isIdentifierPartAt
    simp only
    split
    · rfl
    · rename_i hc; simp only [tagExt, hc, ite_false]
      split
      · simp_all
      · rename_i h; simp [beq_eq_false_iff_ne.mpr h]
  · intro i j
    constructor
    · intro h
      have h : (if cpAt S i < 128 then (if isAsciiLetter (cpAt S i) then some (i + 1) else none)
        else (if guardExt S X .unicodeIDStart i = some (i + 1) then some (i + 1) else none)) = some j := h
      split at h
      · split at h
        · rename_i h'; cases h; exact ⟨rfl, fun _ => h'⟩
        · cases h
      · rename_i hc
        split at h
        · cases h; exact ⟨rfl, fun h => absurd h hc⟩
        · cases h
    · intro h
      have h : (if cpAt S i < 128 then
          (if isAsciiLetter (cpAt S i) || (48 ≤ cpAt S i && cpAt S i ≤ 57) || cpAt S i == 95 then
            some (i + 1) else none)
        else (if guardExt S X .unicodeIDContinue i = some (i + 1) then some (i + 1) else none)) = some j := h
      split at h
      · split at h
        · rename_i h'
          cases h
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h'
          refine ⟨rfl, fun _ => ?_⟩
          rcases h' with (h' | h') | h'
          · exact .inl h'
          · exact .inr (.inl h')
          · exact .inr (.inr h')
        · cases h
      · rename_i hc
        split at h
        · cases h; exact ⟨rfl, fun h => absurd h hc⟩
        · cases h

/-! ## The words -/

/-- `hasAt` is the text at a position (sec-grammar-notation-semantics). -/
theorem hasAt_iff (S : Array Nat) (i : Nat) (s : String) : hasAt S i s = true ↔ TextAt S i s := by
  have hc : ∀ (c : Char), c.toNat < 0x110000 := by
    intro c
    have := c.valid
    simp only [UInt32.isValidChar, Nat.isValidChar] at this
    have h2 : c.toNat = c.val.toNat := rfl
    omega
  unfold hasAt TextAt cps
  rw [List.all_eq_true]
  constructor
  · intro h k hk
    have := h ((s.toList.map Char.toNat)[k], k) (List.mem_zipIdx_iff_getElem?.mpr
      (List.getElem?_eq_getElem hk))
    simp only [beq_iff_eq] at this
    have hlt : (s.toList.map Char.toNat)[k] < 0x110000 := by
      rw [List.getElem_map]; exact hc _
    rw [← this]; exact cpAt_lt (this ▸ hlt)
  · rintro h ⟨c, k⟩ hm
    obtain ⟨hk, he⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hm)
    simp only at hk he
    simp [cpAt, h k hk, he]

/-- **The word `w` stands at `i`** (decl.syntax.not-declaration, sec-externallexicaldeclaration
    steps 1 and 2): its text, followed by a code point that is not an *IdentifierPart*, or by the
    end of the source text. -/
def WordAt (S : Array Nat) (X : Ext) (i : Nat) (w : String) : Prop :=
  TextAt S i w ∧ isIdentifierPartAt S X (i + w.length) = false

/-- Step 2 of ExternalLexicalDeclaration tests the words `let`, `const` and `type`
    (sec-externallexicaldeclaration). -/
theorem declWord_iff (S : Array Nat) (X : Ext) (i : Nat) :
    Int.declWordInt S X i = true ↔ WordAt S X i "let" ∨ WordAt S X i "const" ∨ WordAt S X i "type" := by
  rw [Int.declWordInt_iff]
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, hasAt_iff,
    WordAt]

/-- A word of step 2 is not a word of step 1 (sec-externallexicaldeclaration). -/
theorem declStepOne_false {S : Array Nat} {X : Ext} {i : Nat} (h : Int.declWordInt S X i = true) :
    Int.declStepOneInt S X i = false := by
  cases h1 : Int.declStepOneInt S X i with
  | false => rfl
  | true =>
    obtain ⟨w, hw, h1, _⟩ := (Int.declStepOneInt_iff S X i).mp h1
    obtain ⟨v, hv, h2, _⟩ := (Int.declWordInt_iff S X i).mp h
    rw [hasAt_iff] at h1 h2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw hv
    rcases hw with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      exact absurd (h1.agree h2 0 (by decide) (by decide)) (by decide)

/-- **When `@LexicalDeclaration` matches** (sec-externallexicaldeclaration): the text begins with the
    word `let`, `const` or `type`, and the statement parsed from there is a `let` or `const`
    declaration, up to its end. -/
theorem externalLexicalDeclaration_iff (S : Array Nat) (X : Ext) (P : Parser) (i j : Nat) :
    externalLexicalDeclaration S X P i = some j ↔
      (WordAt S X i "let" ∨ WordAt S X i "const" ∨ WordAt S X i "type") ∧
        P.statement i = .declaration j ∧ i < j ∧ j ≤ S.size := by
  rw [← declWord_iff]
  unfold externalLexicalDeclaration
  cases hw : Int.declWordInt S X i with
  | false => simp
  | true =>
    simp only [declStepOne_false hw, Bool.false_eq_true, ite_false, Bool.not_true, true_and]
    cases P.statement i with
    | declaration k =>
      simp only [Statement.declaration.injEq]
      constructor
      · intro h; split at h
        · rename_i hc; cases h; exact ⟨rfl, hc⟩
        · cases h
      · rintro ⟨rfl, h⟩; simp [h]
    | _ => simp

/-! ## White space and the parameter list -/

/-- `isWs` is the table of sec-white-space (sec-white-space). -/
theorem isWs_iff (c : Nat) : isWs c = true ↔ WhiteSpace c := by
  unfold isWs
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · intro h
    rcases h with ((((((((((h | rfl) | rfl) | rfl) | h) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl)
    · have : c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 12 ∨ c = 13 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl
      · exact .characterTabulation
      · exact .lineFeed
      · exact .lineTabulation
      · exact .formFeed
      · exact .carriageReturn
    · exact .space
    · exact .noBreakSpace
    · exact .oghamSpaceMark
    · exact .enQuadToHairSpace h.1 h.2
    · exact .lineSeparator
    · exact .paragraphSeparator
    · exact .narrowNoBreakSpace
    · exact .mediumMathematicalSpace
    · exact .ideographicSpace
    · exact .zeroWidthNoBreakSpace
  · intro h
    cases h <;> omega

/-- A white space code point at a position, as the classifier reads it (sec-white-space). -/
theorem wsAt_iff (S : Array Nat) (i : Nat) : WsAt S i ↔ isWs (cpAt S i) = true := by
  rw [isWs_iff]
  unfold WsAt cpAt
  cases S[i]? with
  | none =>
    simp only [reduceCtorEq, false_and, exists_false, Option.getD_none, false_iff]
    intro h; exact absurd ((isWs_iff _).mpr h) (by decide)
  | some c => simp

/-- `skipWsFrom` ends at the end of the longest run of white space (sec-white-space). -/
theorem skipWs_run (S : Array Nat) (n i : Nat) (h : S.size - i ≤ n) : WsRun S i (skipWsFrom S n i) := by
  induction n generalizing i with
  | zero =>
    refine ⟨Nat.le_refl _, fun k h1 h2 => absurd h2 (Nat.not_lt.mpr h1), ?_⟩
    rintro ⟨c, hc, _⟩
    have := lt_size hc
    have : skipWsFrom S 0 i = i := rfl
    omega
  | succ n ih =>
    unfold skipWsFrom
    split
    · rename_i hw
      have hw := (wsAt_iff S i).mpr hw
      obtain ⟨h1, h2, h3⟩ := ih (i + 1) (by omega)
      refine ⟨by omega, fun k hk hkj => ?_, h3⟩
      rcases Nat.lt_or_eq_of_le hk with hlt | rfl
      · exact h2 k hlt hkj
      · exact hw
    · rename_i hw
      exact ⟨Nat.le_refl _, fun k h1 h2 => absurd h2 (Nat.not_lt.mpr h1),
        fun h => hw ((wsAt_iff S i).mp h)⟩

/-- The text from `k` to `e` is a parameter list with white space before it: `(`, the formal
    parameters and `)`, as the parser reads them (sec-externalsnippetparameters steps 3 and 4). -/
def ParameterListAt (S : Array Nat) (P : Parser) (k e : Nat) : Prop :=
  ∃ m, WsRun S k m ∧ S[m]? = some 40 ∧ P.parameters (m + 1) = some e ∧ m < e ∧ e ≤ S.size

theorem parameterList_iff (S : Array Nat) (P : Parser) (k e : Nat) :
    parameterList S P k = some e ↔ ParameterListAt S P k e := by
  have hr := skipWs_run S S.size k (Nat.sub_le _ _)
  unfold parameterList
  constructor
  · intro h
    simp only at h
    split at h
    · split at h
      · split at h
        · rename_i h1 _ e' h2 h3; cases h; exact ⟨_, hr, h1, h2, h3⟩
        · cases h
      · cases h
    · cases h
  · rintro ⟨m, hm, h1, h2, h3⟩
    obtain rfl := hm.unique hr
    simp [h1, h2, h3]

/-- **When `@SnippetParameters` matches** (sec-externalsnippetparameters,
    snippet.syntax.type-parameters): a parameter list; or, only when [TS] is true and the text begins
    with `<`, a TypeScript type parameter list up to the `>` that bracket matching finds, and then
    a parameter list. -/
theorem externalSnippetParameters_iff (S : Array Nat) (ts : Bool) (P : Parser) (i e : Nat) :
    externalSnippetParameters S ts P i = some e ↔
      (¬ (ts = true ∧ S[i]? = some 60) ∧ ParameterListAt S P i e) ∨
      ((ts = true ∧ S[i]? = some 60) ∧ ∃ c, bracketScan S (S.size + 1) (i + 1) [.angle] = .close c ∧
        P.typeParameters i (c + 1) = true ∧ ParameterListAt S P (c + 1) e) := by
  unfold externalSnippetParameters
  split
  · rename_i h
    simp only [h, and_self, not_true_eq_false, false_and, true_and, false_or]
    cases bracketScan S (S.size + 1) (i + 1) [.angle] with
    | fail c => simp
    | close c =>
      simp only [BracketResult.close.injEq, exists_eq_left']
      cases P.typeParameters i (c + 1) with
      | false => simp
      | true => simp [parameterList_iff]
  · rename_i h
    simp [h, parameterList_iff]

end SvelteSyntax.Pkg10TemplateTags01
