/-
  Annex D.4 (SvelteSyntax), work package 00-front-06: the recognizer that the command `parts-note` runs. It is the recognizer
  `ecmaExt` of the work package 00-front-05, with the parser of parameter lists, of declarations and of scripts computed from
  `Parts`, so that the theorems of that work package hold for it as well.

  The theorems of this module say what the recognizer answers for `@SnippetParameters`, `@LexicalDeclaration` and `@Program`,
  with the relations `Params`, `Declaration` and `Tokenized` instead of a table.
-/
import SvelteSyntax.Pkg00Front06Script

namespace SvelteSyntax.Pkg00Front06

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
open SvelteSyntax.Pkg00Front01 (WsAt WsRun)
open SvelteSyntax.Pkg09ControlFlow01 (Brackets Answers Unicode run_bound)
open SvelteSyntax.Pkg10TemplateTags01 (Parser WordAt TextAt ParameterListAt externalSnippetParameters_iff externalLexicalDeclaration_iff
  hasAt_iff tagExt_spec DeclarationsBy ParametersBy)
open SvelteSyntax.Pkg00Front05 (Ecma Ecmas Goal ecmaExt inner scriptEnd firstFrom externalProgram lt_of_get)

variable {P : Parts} {S : Array Nat} {i j k q e f r n a b d c v w : Nat} {ts : Bool} {X : Ext}

/-- **The parser that `Parts` gives** (sec-external-nonterminals-ecmascript-parser): statements, parameter lists and modules by
    the algorithms of this work package. -/
def structured (P : Parts) : Ecma where
  assignment := P.assignment
  bindingIdentifier := P.bindingIdentifier
  propertyName := P.propertyName
  parser S :=
    { statement := statement P S
      typeParameters := P.typeParameters S
      parameters := fun k => (params P S (S.size + 1) k).filter fun e => !P.parametersError S k e }
  program S i k := contentOk P (upTo S k) i

/-- The parts of the parser for each goal symbol and each [TS]. -/
abbrev Family := Goal → Bool → Parts

/-- The parsers of a family. -/
def ecmas (F : Family) : Ecmas := fun g ts => structured (F g ts)

/-- **The recognizer of the command `parts-note`** (sec-external-nonterminals). -/
def partsExt (F : Family) (S : Array Nat) (ts : Bool) (X : Ext) : Ext := ecmaExt (ecmas F) S ts X

variable {F : Family}

/-! ## @SnippetParameters -/

/-- White space, `(`, the parameters of an arrow function and `)`, from `k` to `e`, without an early error. -/
def ListAt (P : Parts) (S : Array Nat) (k e : Nat) : Prop :=
  ∃ m, WsRun S k m ∧ S[m]? = some 40 ∧ Params P S (m + 1) e ∧ P.parametersError S (m + 1) e = false

theorem parameters_iff (hk : k ≤ S.size) : ((structured P).parser S).parameters k = some e ↔
    Params P S k e ∧ P.parametersError S k e = false := by
  show Option.filter _ _ = _ ↔ _
  rw [Option.filter_eq_some_iff, params_iff _ _ hk (by omega)]
  simp

theorem listAt_iff : ParameterListAt S ((structured P).parser S) k e ↔ ListAt P S k e := by
  constructor
  · rintro ⟨m, h1, h2, h3, h4, h5⟩
    obtain ⟨h3, h6⟩ := (parameters_iff (lt_of_get h2)).mp h3
    exact ⟨m, h1, h2, h3, h6⟩
  · rintro ⟨m, h1, h2, h3, h4⟩
    have := h3.bounds (lt_of_get h2)
    exact ⟨m, h1, h2, (parameters_iff (lt_of_get h2)).mpr ⟨h3, h4⟩, by omega, this.2⟩

/-- Bracket matching finds a closing `>` exactly when the relation `Brackets` has it. -/
theorem scan_closed : bracketScan S (S.size + 1) k [.angle] = .close c ↔ Brackets S k [.angle] (.closed c) := by
  constructor
  · intro h
    obtain ⟨o, ho⟩ := Brackets.total S _ k [.angle] (Nat.le_refl _) (by simp) (by simp [Pkg09ControlFlow01.isBracket])
    have hs := ho.scan (S.size + 1) (by omega)
    rw [h] at hs
    cases o with
    | closed c' => simp only [Pkg09ControlFlow01.BracketEnd.result] at hs; cases hs; exact ho
    | _ => simp [Pkg09ControlFlow01.BracketEnd.result] at hs
  · intro h; exact h.scan _ (by omega)

/-- **What `@SnippetParameters` matches** (sec-externalsnippetparameters): a parameter list of an arrow function; when [TS] is
    true, with a TypeScript type parameter list before it, from `<` to the `>` that bracket matching finds. -/
theorem snippetParameters_iff : partsExt F S ts X .snippetParameters i = some e ↔
    (¬ (ts = true ∧ S[i]? = some 60) ∧ ListAt (F .module ts) S i e) ∨
      (ts = true ∧ S[i]? = some 60 ∧ ∃ c, Brackets S (i + 1) [.angle] (.closed c) ∧
        (F .module ts).typeParameters S i (c + 1) = true ∧ ListAt (F .module ts) S (c + 1) e) := by
  have h : partsExt F S ts X .snippetParameters i =
      Pkg10TemplateTags01.externalSnippetParameters S ts ((structured (F .module ts)).parser S) i := rfl
  rw [h, externalSnippetParameters_iff]
  simp only [listAt_iff, scan_closed, and_assoc]
  rfl

/-! ## @LexicalDeclaration -/

theorem lexicalDeclaration_eq : partsExt F S ts X .lexicalDeclaration i =
    Pkg10TemplateTags01.externalLexicalDeclaration S (partsExt F S ts X) ((structured (F .module ts)).parser S) i :=
  (tagExt_spec S ts ((ecmas F .module ts).parser S) (inner (ecmas F .module ts) S ts X)).2.1 i

theorem text_get {s : String} (h : TextAt S i s) (hj : j < (Pkg10TemplateTags01.cps s).length) :
    S[i + j]? = some ((Pkg10TemplateTags01.cps s)[j]) := h j hj

theorem word_first {w : String} {x : Nat} {l : List Nat} (h : WordAt S X i w) (hw : Pkg10TemplateTags01.cps w = x :: l) :
    S[i]? = some x := by
  have := h.1 0 (by rw [hw]; simp)
  simpa [hw] using this

theorem hasAt_first {w : String} {x : Nat} {l : List Nat} (h : hasAt S i w = true) (hw : Pkg10TemplateTags01.cps w = x :: l) :
    S[i]? = some x := by
  have := (hasAt_iff _ _ _).mp h 0 (by rw [hw]; simp)
  simpa [hw] using this

/-- The keyword of a declaration is one of the words `let` and `const`. -/
theorem word_of_keyword {b : Bool} (h : keyword S i = some (b, k)) (hp : isIdentifierPartAt S X k = false) :
    (WordAt S X i "let" ∨ WordAt S X i "const" ∨ WordAt S X i "type") := by
  unfold keyword at h
  split at h
  · rename_i h'; cases h; exact .inl ⟨(hasAt_iff _ _ _).mp h', hp⟩
  · split at h
    · rename_i h'; cases h; exact .inr (.inl ⟨(hasAt_iff _ _ _).mp h', hp⟩)
    · cases h

/-- No `let` or `const` begins with the `t` of `type`. -/
theorem keyword_type (h : S[i]? = some 116) : keyword S i = none := by
  unfold keyword
  rw [ite_eq_right, ite_eq_right]
  · intro h'; rw [hasAt_first h' (x := 99) (l := [111, 110, 115, 116]) (by decide)] at h; cases h
  · intro h'; rw [hasAt_first h' (x := 108) (l := [101, 116]) (by decide)] at h; cases h

/-- **What `@LexicalDeclaration` matches** (sec-externallexicaldeclaration): a `let` or `const` declaration (`Declaration`). -/
theorem lexicalDeclaration_iff : partsExt F S ts X .lexicalDeclaration i = some d ↔
    (WordAt S (partsExt F S ts X) i "let" ∨ WordAt S (partsExt F S ts X) i "const") ∧ Declaration (F .module ts) S i d := by
  rw [lexicalDeclaration_eq, externalLexicalDeclaration_iff]
  have hd : ((structured (F .module ts)).parser S).statement i = .declaration d ↔ Declaration (F .module ts) S i d := declaration_iff
  rw [hd]
  constructor
  · rintro ⟨h1, h2, -, -⟩
    refine ⟨?_, h2⟩
    rcases h1 with h1 | h1 | h1
    · exact .inl h1
    · exact .inr h1
    · obtain ⟨⟨b, k, _, _, h3, -⟩, -, -⟩ := h2
      rw [keyword_type (word_first h1 (x := 116) (l := [121, 112, 101]) (by decide))] at h3; cases h3
  · rintro ⟨h1, h2⟩
    exact ⟨h1.imp id .inl, h2, h2.bounds.1, h2.bounds.2⟩

/-! ## @Program -/

/-- **The end tag of a script at `k`** (sec-externalprogram step 1): `</script`, optional white space and `>`. -/
def EndTagAt (S : Array Nat) (k : Nat) : Prop := TextAt S k "</script" ∧ ∃ g, WsRun S (k + 8) g ∧ S[g]? = some 62

theorem scriptEnd_iff : scriptEnd S k = true ↔ EndTagAt S k := by
  unfold scriptEnd EndTagAt
  simp only [Bool.and_eq_true, hasAt_iff, beq_iff_eq]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, _, Pkg10TemplateTags01.skipWs_run _ _ _ (by omega), h2⟩
  · rintro ⟨h1, g, h2, h3⟩; rw [Pkg09ControlFlow01.skipWs_eq h2]; exact ⟨h1, h3⟩

theorem EndTagAt.get (h : EndTagAt S k) : S[k]? = some 60 ∧ S[k + 1]? = some 47 :=
  have hc : Pkg10TemplateTags01.cps "</script" = [60, 47, 115, 99, 114, 105, 112, 116] := by decide
  have h0 := h.1 0 (by rw [hc]; decide)
  have h1 := h.1 1 (by rw [hc]; decide)
  ⟨by simpa [hc] using h0, by simpa [hc] using h1⟩

theorem EndTagAt.lt (h : EndTagAt S k) : k < S.size := lt_of_get h.get.1

/-- `k` is the first end tag at `i` or after it. -/
def FirstEnd (S : Array Nat) (i k : Nat) : Prop := i ≤ k ∧ EndTagAt S k ∧ ∀ j, i ≤ j → j < k → ¬ EndTagAt S j

theorem firstFrom_iff {t : Nat → Bool} : ∀ {n i : Nat}, firstFrom t n i = some k ↔
    i ≤ k ∧ k < i + n ∧ t k = true ∧ ∀ j, i ≤ j → j < k → t j = false := by
  intro n
  induction n with
  | zero => intro i; simp only [firstFrom, reduceCtorEq, false_iff]; omega
  | succ n ih =>
    intro i
    unfold firstFrom
    cases ht : t i with
    | true =>
      simp only [ite_true, Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨Nat.le_refl _, by omega, ht, fun j h1 h2 => by omega⟩
      · rintro ⟨h1, h2, h3, h4⟩
        rcases Nat.lt_or_eq_of_le h1 with h | h
        · rw [h4 i (Nat.le_refl _) h] at ht; cases ht
        · exact h
    | false =>
      simp only [Bool.false_eq_true, ite_false, ih]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        refine ⟨by omega, by omega, h3, fun j h5 h6 => ?_⟩
        rcases Nat.lt_or_eq_of_le h5 with h | rfl
        · exact h4 j h h6
        · exact ht
      · rintro ⟨h1, h2, h3, h4⟩
        have : i ≠ k := by rintro rfl; rw [ht] at h3; cases h3
        exact ⟨by omega, by omega, h3, fun j h5 h6 => h4 j (by omega) h6⟩

theorem firstEnd_iff : firstFrom (scriptEnd S) (S.size - i) i = some k ↔ FirstEnd S i k := by
  rw [firstFrom_iff, scriptEnd_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h3, fun j h5 h6 h7 => by have := h4 j h5 h6; rw [scriptEnd_iff.mpr h7] at this; cases this⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, by have := h2.lt; omega, h2, fun j h5 h6 => ?_⟩
    cases h : scriptEnd S j with
    | false => rfl
    | true => exact absurd (scriptEnd_iff.mp h) (h3 j h5 h6)

theorem FirstEnd.unique (h : FirstEnd S i k) (h' : FirstEnd S i j) : k = j := by
  have h := firstEnd_iff.mpr h; rw [firstEnd_iff.mpr h'] at h; exact (Option.some.inj h).symm

/-- **What `@Program` matches** (sec-externalprogram): the text up to the first end tag at `i` or after it, when that text is a
    *Module*, except for the early error of an exported name that is not declared. -/
theorem program_iff : partsExt F S ts X .program i = some k ↔ FirstEnd S i k ∧ contentOk (F .module ts) (upTo S k) i = true := by
  have h : partsExt F S ts X .program i = guardExt S (inner (ecmas F .module ts) S ts X) .program i := rfl
  have h' : inner (ecmas F .module ts) S ts X .program i = externalProgram (structured (F .module ts)) S i := rfl
  have key : externalProgram (structured (F .module ts)) S i = some k ↔
      FirstEnd S i k ∧ contentOk (F .module ts) (upTo S k) i = true := by
    unfold externalProgram
    cases hf : firstFrom (scriptEnd S) (S.size - i) i with
    | none =>
      simp only [reduceCtorEq, false_iff]
      rintro ⟨h, -⟩; rw [firstEnd_iff.mpr h] at hf; cases hf
    | some k' =>
      have hk' := firstEnd_iff.mp hf
      simp only
      constructor
      · intro h
        split at h
        · rename_i hc; cases h; exact ⟨hk', hc⟩
        · cases h
      · rintro ⟨h1, h2⟩
        cases hk'.unique h1
        rw [ite_eq_left]; exact h2
  rw [h, ← key]
  unfold guardExt
  rw [h']
  cases he : externalProgram (structured (F .module ts)) S i with
  | none => rfl
  | some e =>
    have hb : answerOk S .program i e = true := by
      unfold externalProgram at he
      split at he
      · rename_i k' hf
        have := firstEnd_iff.mp hf
        have h1 := this.1; have h2 := this.2.1.lt
        split at he
        · cases he
          unfold answerOk
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨h1, by omega⟩, by rw [Bool.or_eq_true]; exact .inr rfl⟩
        · cases he
      · cases he
    simp only [hb, ite_true]

end SvelteSyntax.Pkg00Front06
