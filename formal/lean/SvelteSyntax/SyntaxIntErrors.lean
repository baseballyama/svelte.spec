/-
  Annex D.4 (SvelteSyntax): the classifier of syntax errors with the rules of the clauses that the
  complete classifier (`SyntaxFullErrors.lean`) approximates:

  - steps 1 and 2 of ExternalLexicalDeclaration (sec-externallexicaldeclaration) end the word at a
    code point that is not an *IdentifierPart* (or at the end of the source text), not at the
    `\b` of the reference implementation (`declStepOneInt`, `declWordInt`); the *IdentifierPart*
    of a code point outside ASCII is the answer of `@UnicodeIDContinue` (`isIdentifierPartAt`);
  - each.continuation-precedence: a continuation tag whose `:` is immediately followed by `else`,
    after the `EachBlockElse` clause, is `block_duplicate_clause`, whatever follows `else`, and
    any other continuation tag there is `expected_token` (each.continuation-invalid);
  - await.continuation-precedence: a continuation tag whose `:` is immediately followed by `then`
    (or `catch`), in an await block that already has a then (catch) clause, is
    `block_duplicate_clause`, whatever follows that word. Whether the block has that clause is
    decided by Match itself: the text from the start of `AwaitBlockRest` to the tag matches one of
    the prefixes of `AwaitBlockRest` that contain the clause (`awaitThenPrefixes`,
    `awaitCatchPrefixes`), so a clause that has ended, which leaves no frame on the stack of the
    failure, is found. A continuation tag whose `:` is followed by neither word is
    `expected_token` (await.continuation-invalid), also after the last clause, where the grammar
    tries no continuation tag and the farthest failure is otherwise that of `@Expression`.

  The rest is the complete classifier. The theorems: a code exactly for the rejected source texts,
  independently of the fuel (as for `syntaxErrorFull`); the steps of ExternalLexicalDeclaration as
  the clause states them, and their agreement with `\b` for every ASCII code point but `$`; the
  precedence rules, the await rule stated through Match (`contPrecedence_sound`); that the
  classifier is the complete classifier when none of these rules applies (`classifyInt_conservative`,
  and on the failures of the run of a source text `syntaxErrorInt_eq_full`); and the code of a
  rejected source text whose first failure with a precedence rule is a continuation tag
  (`syntaxErrorInt_cont`). Which failures the run records is not stated by a theorem.
  See spec/93-annex-d-formal/04-syntax.md (sec-annex-d-syntax-errors-int).
-/
import SvelteSyntax.SyntaxFullErrors

namespace SvelteSyntax.Int

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full

/-! ## ExternalLexicalDeclaration steps 1 and 2 -/

/-- Whether the text at `i` is the word `w`: `w` followed by a code point that is not an
    *IdentifierPart*, or by the end of the source text (sec-externallexicaldeclaration steps 1
    and 2). -/
def wordAtInt (S : Array Nat) (X : Ext) (i : Nat) (w : String) : Bool :=
  hasAt S i w && !isIdentifierPartAt S X (i + w.length)

/-- Step 1 of ExternalLexicalDeclaration (sec-externallexicaldeclaration, decl.invalid-type). -/
def declStepOneInt (S : Array Nat) (X : Ext) (i : Nat) : Bool :=
  ["var", "interface", "enum"].any (wordAtInt S X i)

/-- Step 2 of ExternalLexicalDeclaration (sec-externallexicaldeclaration). -/
def declWordInt (S : Array Nat) (X : Ext) (i : Nat) : Bool :=
  ["let", "const", "type"].any (wordAtInt S X i)

/-- The code of a failure of `@LexicalDeclaration` at `i` (as `declFailCode`, with the words of
    steps 1 and 2 ended by an *IdentifierPart*; sec-externallexicaldeclaration, decl.invalid-type). -/
def declFailCodeInt (S : Array Nat) (X : Ext) (D : DeclOracle) (i : Nat) : Option String :=
  if declStepOneInt S X i then some "declaration_tag_invalid_type"
  else if !declWordInt S X i then none
  else
    match D i with
    | some .otherStatement => some "declaration_tag_invalid_type"
    | some (.parser q) => some (if q ≥ S.size then "unexpected_eof" else "js_parse_error")
    | _ => none

/-- The code of the first failure of `@LexicalDeclaration` that has one (sec-externallexicaldeclaration). -/
def declCodeInt (S : Array Nat) (X : Ext) (D : DeclOracle) (decls : List Nat) : Option String :=
  decls.findSome? (declFailCodeInt S X D)

/-! ## The precedence of the continuation tags of each and await blocks -/

/-- A sequence of expressions (sec-grammar-notation-semantics). -/
def seqs : List Expr → Expr
  | [] => .lit [] false
  | [e] => e
  | e :: es => .seq e (seqs es)

/-- A literal (sec-grammar-notation-semantics). -/
def kw (s : String) : Expr := .lit (s.toList.map Char.toNat) false

/-- The prefixes of the alternatives of `AwaitBlockRest` (sec-await-block-syntax) that contain a
    then clause, each up to the end of the fragment of its last clause: an inline `then` (with or
    without a catch clause after it), an inline `catch` and a `{:then}` clause, or a `{:then}`
    clause after the pending fragment (before or after a catch clause). -/
def awaitThenPrefixes : List Expr :=
  [seqs [kw "then", .ref NT.AwaitBlockInlineValue, kw "}", .ref NT.Fragment],
   seqs [kw "then", .ref NT.AwaitBlockInlineValue, kw "}", .ref NT.Fragment, .ref NT.AwaitBlockCatch],
   seqs [kw "catch", .ref NT.AwaitBlockInlineValue, kw "}", .ref NT.Fragment, .ref NT.AwaitBlockThen],
   seqs [kw "}", .ref NT.Fragment, .ref NT.AwaitBlockThen],
   seqs [kw "}", .ref NT.Fragment, .ref NT.AwaitBlockThen, .ref NT.AwaitBlockCatch],
   seqs [kw "}", .ref NT.Fragment, .ref NT.AwaitBlockCatch, .ref NT.AwaitBlockThen]]

/-- The prefixes of the alternatives of `AwaitBlockRest` that contain a catch clause
    (sec-await-block-syntax), as `awaitThenPrefixes` with then and catch exchanged. -/
def awaitCatchPrefixes : List Expr :=
  [seqs [kw "catch", .ref NT.AwaitBlockInlineValue, kw "}", .ref NT.Fragment],
   seqs [kw "catch", .ref NT.AwaitBlockInlineValue, kw "}", .ref NT.Fragment, .ref NT.AwaitBlockThen],
   seqs [kw "then", .ref NT.AwaitBlockInlineValue, kw "}", .ref NT.Fragment, .ref NT.AwaitBlockCatch],
   seqs [kw "}", .ref NT.Fragment, .ref NT.AwaitBlockCatch],
   seqs [kw "}", .ref NT.Fragment, .ref NT.AwaitBlockCatch, .ref NT.AwaitBlockThen],
   seqs [kw "}", .ref NT.Fragment, .ref NT.AwaitBlockThen, .ref NT.AwaitBlockCatch]]

/-- Whether one of the prefixes `ps` matches from `s` exactly to `t` (sec-match): the await block
    whose `AwaitBlockRest` starts at `s` has the clause before the tag at `t`. -/
def hasClause (S : Array Nat) (X : Ext) (s t : Nat) (ps : List Expr) : Bool :=
  ps.any fun e =>
    match interp grammar S X (fuel S.size) e s [] with
    | some (some (j, _, _)) => j == t
    | _ => false

/-- The code of a continuation tag `{:...}` whose innermost open construct is an await block
    (await.continuation-invalid, await.clause-duplicate, await.continuation-precedence), with `u`
    the position of `:` and whether the block already has a then and a catch clause: `:` followed
    by neither `then` nor `catch` is `expected_token`; `:` immediately followed by `then` (`catch`)
    when the block has a then (catch) clause is `block_duplicate_clause`, whatever follows the
    word; otherwise no code (the defaults apply). -/
def awaitContinuationCode (S : Array Nat) (u : Nat) (hasThen hasCatch : Bool) : Option String :=
  if hasAt S (u + 1) "then" then (if hasThen then some "block_duplicate_clause" else none)
  else if hasAt S (u + 1) "catch" then (if hasCatch then some "block_duplicate_clause" else none)
  else some "expected_token"

/-- The rules of the continuation tags of each and await blocks after a clause
    (each.continuation-precedence, each.continuation-invalid, await.continuation-precedence,
    await.continuation-invalid) for the failure `x` at `p`, when the tag at `p` is a continuation
    tag: in an each block after its `EachBlockElse` clause, the code of `eachContinuationCode`
    (`block_duplicate_clause` for `:` immediately followed by `else`, `expected_token` otherwise);
    in an await block, the code of `awaitContinuationCode`, with the clauses that the block has
    before the tag decided by Match. After the last clause the grammar tries no continuation tag,
    so without these rules the farthest failure is that of `@Expression` at `:`. -/
def contPrecedence (S : Array Nat) (X : Ext) (p : Nat) (x : Failure) : Option String :=
  match contContext S p x, tagAt S p with
  | some (u, k, fr), some (t, _) =>
    if k == NT.EachBlock then
      if fr.any (·.1 == NT.EachBlockElse) then eachContinuationCode S u true else none
    else if k == NT.AwaitBlock then
      match x.stack.find? (fun (k', s) => k' == NT.AwaitBlockRest && s < t) with
      | some (_, s) =>
        awaitContinuationCode S u (hasClause S X s t awaitThenPrefixes)
          (hasClause S X s t awaitCatchPrefixes)
      | none => none
    else none
  | _, _ => none

/-! ## The classifier -/

/-- The part of `classifyFull` after the codes of `@LexicalDeclaration`
    (sec-grammar-notation-syntax-errors). -/
def classifyRest (S : Array Nat) (X : Ext) (ts : Bool) (fl : FarthestL) : String :=
  let f := fl.toFarthest
  match cssEof S f with
  | some c => c
  | none =>
  match fl.fails.findSome? (fun x =>
      (fixCont S f.pos x.fail (specificCode S X f.pos x.fail)).map (refineAuto S f.pos x)) with
  | some c => c
  | none =>
    match f.fails.findSome? (defaultCode S X ts f.pos true) with
    | some c => c
    | none => (f.fails.findSome? (defaultCode S X ts f.pos false)).getD "expected_token"

/-- The code of a syntax error from the farthest failure with its state
    (sec-grammar-notation-syntax-errors): the code of a failure of `@LexicalDeclaration`
    (`declCodeInt`); then the precedence of the continuation tags of each and await blocks
    (`contPrecedence`); otherwise the complete classifier. -/
def classifyInt (S : Array Nat) (X : Ext) (ts : Bool) (D : DeclOracle) (fl : FarthestL) : String :=
  match declCodeInt S X D fl.decls with
  | some c => c
  | none =>
    match cssEof S fl.toFarthest with
    | some c => c
    | none =>
      match fl.fails.findSome? (fun x => contPrecedence S X fl.pos x.fail) with
      | some c => c
      | none => classifyRest S X ts fl

/-- The syntax error of a source text with the fuel `n` (sec-grammar-notation-syntax-errors), as
    `syntaxErrorFullWith` with `classifyInt`. -/
def syntaxErrorIntWith (n : Nat) (S : Array Nat) (X : Ext) (XTs : Option Ext) (D : DeclOracle) :
    Option SyntaxError :=
  let (r, fl) := runL S X n
  if acceptedL S.size r then none
  else
    let code := tsRetry S X XTs n (classifyInt S X XTs.isNone D fl)
    some { code, pos := fl.pos, expected := fl.fails.map (·.fail.expected.describe),
           stack := (fl.fails.head?.map (·.fail.stack.map (ntName ·.1))).getD [] }

/-- The syntax error of a source text with the fuel `Generated.fuel |S|`
    (sec-grammar-notation-syntax-errors). -/
def syntaxErrorInt (S : Array Nat) (X : Ext) (XTs : Option Ext) (D : DeclOracle) :
    Option SyntaxError :=
  syntaxErrorIntWith (fuel S.size) S X XTs D

/-! ## Theorems -/

/-- `classifyFull` is the codes of `@LexicalDeclaration` followed by `classifyRest`. -/
theorem classifyFull_eq (S : Array Nat) (X : Ext) (ts : Bool) (D : DeclOracle) (fl : FarthestL) :
    classifyFull S X ts D fl =
      match declCode S D fl.decls with
      | some c => c
      | none => classifyRest S X ts fl := rfl

/-- **A code exactly for the rejected source texts** (sec-grammar-notation-syntax-errors,
    notation.grammar.whole-input): for every answer of the external nonterminals that respects
    sec-external-nonterminals-conventions, `syntaxErrorInt` is `none` if and only if the grammar
    matches the whole source text. -/
theorem syntaxErrorInt_none_iff (S : Array Nat) (X : Ext) (XTs : Option Ext) (D : DeclOracle)
    (hX : ExtSound External.mayBeEmpty S X) :
    syntaxErrorInt S X XTs D = none ↔ ∃ Γ, Match grammar S X (.ref goal) 0 [] (some (S.size, Γ)) := by
  rw [← syntaxErrorFull_none_iff S X XTs D hX]
  unfold syntaxErrorInt syntaxErrorIntWith syntaxErrorFull syntaxErrorFullWith
  rcases runL S X (fuel S.size) with ⟨r, fl⟩
  simp only
  split <;> simp

/-- **The code does not depend on the fuel** (sec-grammar-notation-syntax-errors): with any fuel
    of at least `Generated.fuel |S|` the classifier gives the same result. -/
theorem syntaxErrorInt_fuel (S : Array Nat) (X : Ext) (XTs : Option Ext) (D : DeclOracle)
    (hX : ExtSound External.mayBeEmpty S X)
    (hXT : ∀ XT, XTs = some XT → ExtSound External.mayBeEmpty S XT) {m : Nat}
    (hm : fuel S.size ≤ m) :
    syntaxErrorIntWith m S X XTs D = syntaxErrorInt S X XTs D := by
  obtain ⟨r, hr, -⟩ := runL_result S X hX
  have hrun : runL S X m = runL S X (fuel S.size) := traceL_mono hr hm
  have hretry : ∀ c, tsRetry S X XTs m c = tsRetry S X XTs (fuel S.size) c := by
    intro c
    cases XTs with
    | none => rfl
    | some XT =>
      have hI := interp_fuel S XT (hXT XT rfl) Build.goal_lt (Nat.zero_le _) [] (Nat.le_refl _)
      obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp hI
      simp only [tsRetry, interp_mono hs hm, hs]
  unfold syntaxErrorInt syntaxErrorIntWith
  rw [hrun]
  simp only [hretry]

/-- **Step 1 of ExternalLexicalDeclaration as the clause states it**
    (sec-externallexicaldeclaration step 1, decl.invalid-type): the text at `i` is `var`,
    `interface` or `enum` followed by a code point that is not an *IdentifierPart* or by the end
    of the source text. -/
theorem declStepOneInt_iff (S : Array Nat) (X : Ext) (i : Nat) :
    declStepOneInt S X i = true ↔ ∃ w ∈ ["var", "interface", "enum"],
      hasAt S i w = true ∧ isIdentifierPartAt S X (i + w.length) = false := by
  simp [declStepOneInt, wordAtInt]

/-- **Step 2 of ExternalLexicalDeclaration as the clause states it**
    (sec-externallexicaldeclaration step 2). -/
theorem declWordInt_iff (S : Array Nat) (X : Ext) (i : Nat) :
    declWordInt S X i = true ↔ ∃ w ∈ ["let", "const", "type"],
      hasAt S i w = true ∧ isIdentifierPartAt S X (i + w.length) = false := by
  simp [declWordInt, wordAtInt]

/-- The end of the source text is not an *IdentifierPart* (sec-externallexicaldeclaration: "or by
    the end of S"). -/
theorem isIdentifierPartAt_end (S : Array Nat) (X : Ext) (q : Nat) (hq : S.size ≤ q) :
    isIdentifierPartAt S X q = false := by
  have : cpAt S q = 0x110000 := by simp [cpAt, Nat.not_lt.mpr hq]
  simp [isIdentifierPartAt, this]

/-- **`\b` and *IdentifierPart* agree on ASCII except `$`** (sec-externallexicaldeclaration NOTE):
    at a position whose code point is ASCII and not `$`, or at the end of the source text, the
    word boundary of the reference implementation holds exactly when the code point is not an
    *IdentifierPart*. -/
theorem wordBoundary_eq (S : Array Nat) (X : Ext) (q : Nat)
    (hc : cpAt S q < 128 ∨ S.size ≤ q) (hd : cpAt S q ≠ 36) :
    wordBoundaryAt S q = !isIdentifierPartAt S X q := by
  rcases hc with hc | hq
  · simp only [wordBoundaryAt, isIdentifierPartAt, hc, ite_true]
    have h36 : (cpAt S q == 36) = false := by simp [hd]
    cases h1 : isAsciiLetter (cpAt S q) <;> simp [h36]
  · have h1 : cpAt S q = 0x110000 := by simp [cpAt, Nat.not_lt.mpr hq]
    rw [isIdentifierPartAt_end S X q hq]
    simp [wordBoundaryAt, h1, isAsciiLetter]

/-- **The words of steps 1 and 2 agree with those of the complete classifier on ASCII except
    `$`**: when the code point after the word is ASCII and not `$`, or is the end of the source
    text, `wordAtInt` is `wordAt`. So `declCodeInt` differs from `declCode` only for a word
    followed by `$`, U+200C, U+200D or a code point outside ASCII that is an *IdentifierPart*
    (sec-annex-f-decl-keyword). -/
theorem wordAtInt_eq (S : Array Nat) (X : Ext) (i : Nat) (w : String)
    (hc : cpAt S (i + w.length) < 128 ∨ S.size ≤ i + w.length) (hd : cpAt S (i + w.length) ≠ 36) :
    wordAtInt S X i w = wordAt S i w := by
  simp [wordAtInt, wordAt, wordBoundary_eq S X (i + w.length) hc hd]

/-- **`$` ends no word** (sec-externallexicaldeclaration steps 1 and 2): in `var$x`, `$` is an
    *IdentifierPart*, so step 1 does not see the word `var` there, while the `\b` of the
    reference implementation does (sec-annex-f-decl-keyword). -/
theorem var_dollar (X : Ext) :
    wordAtInt #[118, 97, 114, 36, 120] X 0 "var" = false ∧ wordAt #[118, 97, 114, 36, 120] 0 "var" = true :=
  ⟨rfl, rfl⟩

/-- **each.continuation-precedence**: a continuation tag of an each block whose `:` is
    immediately followed by `else`, after the `EachBlockElse` clause, is `block_duplicate_clause`,
    whatever follows `else`. -/
theorem contPrecedence_each (S : Array Nat) (X : Ext) (p : Nat) (x : Failure) (u t t' : Nat)
    (fr : List (Nat × Nat)) (hc : contContext S p x = some (u, NT.EachBlock, fr))
    (ht : tagAt S p = some (t, t')) (he : fr.any (·.1 == NT.EachBlockElse) = true)
    (hw : hasAt S (u + 1) "else" = true) :
    contPrecedence S X p x = some "block_duplicate_clause" := by
  simp [contPrecedence, hc, ht, he, hw, eachContinuationCode]

/-- **each.continuation-invalid after the else clause**: a continuation tag of an each block whose
    `:` is not immediately followed by `else`, after the `EachBlockElse` clause, is
    `expected_token`. -/
theorem contPrecedence_each_invalid (S : Array Nat) (X : Ext) (p : Nat) (x : Failure)
    (u t t' : Nat) (fr : List (Nat × Nat)) (hc : contContext S p x = some (u, NT.EachBlock, fr))
    (ht : tagAt S p = some (t, t')) (he : fr.any (·.1 == NT.EachBlockElse) = true)
    (hw : hasAt S (u + 1) "else" = false) :
    contPrecedence S X p x = some "expected_token" := by
  simp [contPrecedence, hc, ht, he, hw, eachContinuationCode]

/-- **`hasClause` is Match** (sec-match): when `hasClause` holds, one of the prefixes matches the
    text from `s` exactly to `t`. -/
theorem hasClause_sound (S : Array Nat) (X : Ext) (s t : Nat) (ps : List Expr)
    (h : hasClause S X s t ps = true) : ∃ e ∈ ps, ∃ Γ, Match grammar S X e s [] (some (t, Γ)) := by
  simp only [hasClause, List.any_eq_true] at h
  obtain ⟨e, he, hm⟩ := h
  split at hm
  · rename_i j Γ fo hi
    refine ⟨e, he, Γ, ?_⟩
    have := interp_sound_match hi
    simp only [beq_iff_eq] at hm
    subst hm
    simpa [strip] using this
  · simp at hm

/-- **await.continuation-precedence and await.clause-duplicate**: `awaitContinuationCode` gives
    `block_duplicate_clause` exactly when `:` is immediately followed by `then` and the block has
    a then clause, or by `catch` and the block has a catch clause. -/
theorem awaitContinuationCode_duplicate (S : Array Nat) (u : Nat) (ht hc : Bool) :
    awaitContinuationCode S u ht hc = some "block_duplicate_clause" ↔
      (hasAt S (u + 1) "then" = true ∧ ht = true) ∨ (hasAt S (u + 1) "catch" = true ∧ hc = true) := by
  have hne : hasAt S (u + 1) "then" = true → hasAt S (u + 1) "catch" = false := by
    intro h1
    have h2 : cpAt S (u + 1) = 116 := by
      simp [hasAt] at h1
      exact h1.1
    simp [hasAt, h2]
  unfold awaitContinuationCode
  cases h1 : hasAt S (u + 1) "then" <;> cases h2 : hasAt S (u + 1) "catch" <;> cases ht <;>
    cases hc <;> simp_all

/-- **await.continuation-invalid**: `:` followed by neither `then` nor `catch` is
    `expected_token`. -/
theorem awaitContinuationCode_invalid (S : Array Nat) (u : Nat) (ht hc : Bool)
    (h1 : hasAt S (u + 1) "then" = false) (h2 : hasAt S (u + 1) "catch" = false) :
    awaitContinuationCode S u ht hc = some "expected_token" := by
  simp [awaitContinuationCode, h1, h2]

/-- **The rules are sound** (each.continuation-precedence, each.continuation-invalid,
    await.continuation-precedence, await.continuation-invalid): when `contPrecedence` gives a code,
    the tag at `p` is a continuation tag and either the innermost open construct is an each block
    whose `EachBlockElse` clause precedes the tag and the code is that of `eachContinuationCode`,
    or it is an await block whose `AwaitBlockRest` starts at `s` before the `{` of the tag at `t`,
    and the code is that of `awaitContinuationCode`, where a then (catch) clause counts only when
    a prefix of `AwaitBlockRest` that contains it matches (Match, sec-match) from `s` exactly to
    `t`. -/
theorem contPrecedence_sound (S : Array Nat) (X : Ext) (p : Nat) (x : Failure) (c : String)
    (h : contPrecedence S X p x = some c) :
    ∃ u k fr t t', contContext S p x = some (u, k, fr) ∧ tagAt S p = some (t, t') ∧
      ((k = NT.EachBlock ∧ fr.any (·.1 == NT.EachBlockElse) = true ∧
          eachContinuationCode S u true = some c) ∨
       (k = NT.AwaitBlock ∧ ∃ s, (NT.AwaitBlockRest, s) ∈ x.stack ∧ s < t ∧
         ∃ ht hc : Bool, awaitContinuationCode S u ht hc = some c ∧
           (ht = true → ∃ e ∈ awaitThenPrefixes, ∃ Γ, Match grammar S X e s [] (some (t, Γ))) ∧
           (hc = true → ∃ e ∈ awaitCatchPrefixes, ∃ Γ, Match grammar S X e s [] (some (t, Γ))))) := by
  unfold contPrecedence at h
  split at h
  · rename_i u k fr t t' hc ht
    split at h
    · rename_i hk
      split at h
      · rename_i he
        exact ⟨u, k, fr, t, t', hc, ht, Or.inl ⟨beq_iff_eq.mp hk, he, h⟩⟩
      · simp at h
    · rename_i hk
      split at h
      · rename_i hk2
        split at h
        · rename_i s0 s hf
          have hmem := List.mem_of_find?_eq_some hf
          have hfs := List.find?_some hf
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hfs
          obtain ⟨hk3, hst⟩ := hfs
          refine ⟨u, k, fr, t, t', hc, ht, Or.inr ⟨beq_iff_eq.mp hk2, s, ?_, hst, _, _, h,
            hasClause_sound S X s t _, hasClause_sound S X s t _⟩⟩
          rw [← hk3]; exact hmem
        · simp at h
      · simp at h
  · simp at h

/-- **The classifier is the complete classifier where these rules do not apply**
    (sec-grammar-notation-syntax-errors): when the codes of `@LexicalDeclaration` are those of the
    complete classifier and no precedence rule applies to a failure, `classifyInt` is
    `classifyFull`. -/
theorem classifyInt_conservative (S : Array Nat) (X : Ext) (ts : Bool) (D : DeclOracle)
    (fl : FarthestL) (hd : declCodeInt S X D fl.decls = declCode S D fl.decls)
    (hp : ∀ x ∈ fl.fails, contPrecedence S X fl.pos x.fail = none) :
    classifyInt S X ts D fl = classifyFull S X ts D fl := by
  have hn : fl.fails.findSome? (fun x => contPrecedence S X fl.pos x.fail) = none := by
    rw [List.findSome?_eq_none_iff]
    intro x hx
    exact hp x hx
  rw [classifyFull_eq]
  unfold classifyInt
  rw [hd]
  cases declCode S D fl.decls with
  | some c => rfl
  | none =>
    simp only [hn]
    unfold classifyRest
    dsimp only
    cases hc : cssEof S fl.toFarthest with
    | none => rfl
    | some c => simp only []

/-! ## The classifier on the failures of the run of the source text -/

/-- **The classifier of the model is the complete classifier on every source text where the new
    rules do not apply** (sec-grammar-notation-syntax-errors): for the farthest failures that the
    run of the source text (`runL`) records, if the codes of `@LexicalDeclaration` are those of
    the complete classifier and no precedence rule applies to one of them, `syntaxErrorInt` is
    `syntaxErrorFull`, with the retry of notation.syntax-error.ts-retry. -/
theorem syntaxErrorInt_eq_full (S : Array Nat) (X : Ext) (XTs : Option Ext) (D : DeclOracle)
    (hd : declCodeInt S X D (runL S X (fuel S.size)).2.decls =
      declCode S D (runL S X (fuel S.size)).2.decls)
    (hp : ∀ x ∈ (runL S X (fuel S.size)).2.fails,
      contPrecedence S X (runL S X (fuel S.size)).2.pos x.fail = none) :
    syntaxErrorInt S X XTs D = syntaxErrorFull S X XTs D := by
  unfold syntaxErrorInt syntaxErrorIntWith syntaxErrorFull syntaxErrorFullWith
  generalize runL S X (fuel S.size) = rl at hd hp
  obtain ⟨r, fl⟩ := rl
  simp only at hd hp ⊢
  rw [classifyInt_conservative S X XTs.isNone D fl hd hp]

/-- **The code of a rejected source text whose farthest failure is a continuation tag after a
    clause** (each.continuation-precedence, each.continuation-invalid,
    await.continuation-precedence, await.continuation-invalid): for a source text that the
    grammar does not match, with [TS] true (no retry), if no code of `@LexicalDeclaration`
    applies, the farthest failure is not at the end of a style sheet (`cssEof`), and the first
    failure of the run (`runL`) to which a precedence rule applies gives the code `c`, then
    `syntaxErrorInt` reports `c`; and `c` is the code of the rules for the context of that
    failure, as `contPrecedence_sound` states it (an each block after its `EachBlockElse`
    clause, or an await block whose clauses before the tag are decided by Match). -/
theorem syntaxErrorInt_cont (S : Array Nat) (X : Ext) (D : DeclOracle) (c : String)
    (hr : acceptedL S.size (runL S X (fuel S.size)).1 = false)
    (hd : declCodeInt S X D (runL S X (fuel S.size)).2.decls = none)
    (hcss : cssEof S (runL S X (fuel S.size)).2.toFarthest = none)
    (hc : (runL S X (fuel S.size)).2.fails.findSome?
      (fun x => contPrecedence S X (runL S X (fuel S.size)).2.pos x.fail) = some c) :
    (syntaxErrorInt S X none D).map (·.code) = some c ∧
      ∃ x ∈ (runL S X (fuel S.size)).2.fails,
        contPrecedence S X (runL S X (fuel S.size)).2.pos x.fail = some c ∧
        ∃ u k fr t t', contContext S (runL S X (fuel S.size)).2.pos x.fail = some (u, k, fr) ∧
          tagAt S (runL S X (fuel S.size)).2.pos = some (t, t') ∧
          ((k = NT.EachBlock ∧ fr.any (·.1 == NT.EachBlockElse) = true ∧
              eachContinuationCode S u true = some c) ∨
           (k = NT.AwaitBlock ∧ ∃ s, (NT.AwaitBlockRest, s) ∈ x.fail.stack ∧ s < t ∧
             ∃ ht hc : Bool, awaitContinuationCode S u ht hc = some c ∧
               (ht = true → ∃ e ∈ awaitThenPrefixes, ∃ Γ, Match grammar S X e s [] (some (t, Γ))) ∧
               (hc = true → ∃ e ∈ awaitCatchPrefixes, ∃ Γ,
                 Match grammar S X e s [] (some (t, Γ))))) := by
  constructor
  · unfold syntaxErrorInt syntaxErrorIntWith
    generalize hrun : runL S X (fuel S.size) = rl at hr hd hcss hc
    obtain ⟨r, fl⟩ := rl
    simp only at hr hd hcss hc
    simp only [hr, Bool.false_eq_true, ite_false, Option.map_some, tsRetry]
    unfold classifyInt
    rw [hd]
    simp only [hcss, hc]
  · obtain ⟨x, hx, hxc⟩ := List.exists_of_findSome?_eq_some hc
    exact ⟨x, hx, hxc, contPrecedence_sound S X _ x.fail c hxc⟩

end SvelteSyntax.Int
