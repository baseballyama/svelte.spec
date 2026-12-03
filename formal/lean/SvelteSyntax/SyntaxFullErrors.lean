/-
  Annex D.4 (SvelteSyntax), the complete classifier of syntax errors
  (sec-grammar-notation-syntax-errors): `Errors.classify` on the farthest failure of `traceL`
  (`SvelteSyntax/SyntaxFullTrace.lean`), with the additions below, and its theorems.

  - `element_invalid_closing_tag_autoclosed` (html.autoclose.end-tag-error-autoclosed): an end tag
    that closes nothing names the element of lastAutoClosed (HandleEndTag step 3.b,
    sec-closed-by-end-tag), which `traceL` threads along the match.
  - The codes of `@LexicalDeclaration` (sec-externallexicaldeclaration) and the second case of
    decl.invalid-type: they depend on the statement that the ECMAScript parser reads, which the
    model does not have; it receives it as a parameter, the **declaration oracle** `DeclOracle`
    (like the answers of the external nonterminals, never an axiom). Steps 1 and 2, with the word
    boundary `\b`, are read by the model, and the oracle is consulted only where step 2 holds. A failure of
    `@LexicalDeclaration` that has a code determines the error, wherever the farthest failure is:
    the declaration is read before anything after it (sec-externallexicaldeclaration steps 1 and
    3, decl.invalid-type).
  - The theorems: the classifier reports a code exactly when the grammar does not match the source
    text (`syntaxErrorFull_none_iff`); its result does not depend on the fuel beyond the bound
    that `Generated.fuel` proves sufficient (`syntaxErrorFull_fuel`); it changes the code of
    `Errors.classify` only by the rules above (`classifyFull_conservative`); and the codes that
    it chooses are those of the clauses (bracket matching, `@Pattern`, `@SnippetParameters`,
    `@LexicalDeclaration`, decl.invalid-type, html.autoclose.end-tag-error-autoclosed,
    if.continuation-precedence). These restate the rules of the definitions next to the clauses;
    they do not derive the codes from an independent statement of the clauses.
  - `block_duplicate_clause` of `Errors.tagCode` for the word `else` alone in an if or each block
    that has no else clause yet is corrected (`fixCont`, if.else-duplicate, each.else-duplicate).

  See spec/93-annex-d-formal/04-syntax.md (sec-annex-d-syntax-errors).
-/
import SvelteSyntax.SyntaxFullTrace

namespace SvelteSyntax.Full

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors

/-! ## The declaration oracle -/

/-- How `@LexicalDeclaration` failed at a position where the text begins with `let`, `const` or
    `type` (sec-externallexicaldeclaration steps 3 and 4): the ECMAScript parser failed at the
    given position (step 3), or it parsed an expression statement or another statement that is
    not a `let` or `const` declaration (step 4). This is the part of the answer of the ECMAScript
    parser that the codes depend on (sec-external-nonterminals-ecmascript-parser). -/
inductive DeclFailure where
  | parser (pos : Nat)
  | expressionStatement
  | otherStatement
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- The declaration oracle: for a fixed source text and [TS], how `@LexicalDeclaration` failed at
    a position (sec-externallexicaldeclaration). A parameter of the classifier, never an axiom. -/
abbrev DeclOracle := Nat → Option DeclFailure

/-- Whether `\b` of an ECMAScript regular expression (without the `u` and `i` flags) matches at
    `q` after a word character (sec-externallexicaldeclaration steps 1 and 2; ECMA-262
    IsWordChar): the code point at `q` is not one of the *WordCharacters* `A`-`Z`, `a`-`z`, `0`-`9`
    and `_`, or `q` is the end of the source text. So `$`, U+200C and the letters that are not
    ASCII end the word, unlike an *IdentifierPart*. -/
def wordBoundaryAt (S : Array Nat) (q : Nat) : Bool :=
  let c := cpAt S q
  !(isAsciiLetter c || (48 ≤ c && c ≤ 57) || c == 95)

/-- Whether the text at `i` is the word `w`: `w` followed by a position at which `\b` matches
    (sec-externallexicaldeclaration steps 1 and 2). -/
def wordAt (S : Array Nat) (i : Nat) (w : String) : Bool :=
  hasAt S i w && wordBoundaryAt S (i + w.length)

/-- Step 1 of ExternalLexicalDeclaration (sec-externallexicaldeclaration): the text at `i` is
    `var`, `interface` or `enum`, followed by a position at which `\b` matches. -/
def declStepOne (S : Array Nat) (i : Nat) : Bool :=
  ["var", "interface", "enum"].any (wordAt S i)

/-- Step 2 of ExternalLexicalDeclaration (sec-externallexicaldeclaration): the text at `i` is
    `let`, `const` or `type`, followed by a position at which `\b` matches. Only then does step 3
    run the ECMAScript parser, so the answer of the declaration oracle is used only there. -/
def declWord (S : Array Nat) (i : Nat) : Bool :=
  ["let", "const", "type"].any (wordAt S i)

/-- The code of a failure of `@LexicalDeclaration` at `i`, if it has one
    (sec-externallexicaldeclaration, decl.invalid-type): `declaration_tag_invalid_type` for step 1
    and for a statement that is neither an expression statement nor a `let` or `const`
    declaration (step 4, the second case of decl.invalid-type); `unexpected_eof` when the parser
    fails at the end of the source text, and `js_parse_error` when it fails elsewhere (step 3);
    none for the other failures (step 2, and step 4 with an expression statement, after which the
    tag is read as an expression tag, decl.syntax.not-declaration). -/
def declFailCode (S : Array Nat) (D : DeclOracle) (i : Nat) : Option String :=
  if declStepOne S i then some "declaration_tag_invalid_type"
  else if !declWord S i then none
  else
    match D i with
    | some .otherStatement => some "declaration_tag_invalid_type"
    | some (.parser q) => some (if q ≥ S.size then "unexpected_eof" else "js_parse_error")
    | _ => none

/-- The code of the first failure of `@LexicalDeclaration` that has one, in the order in which
    Match tried them (sec-externallexicaldeclaration, decl.invalid-type). -/
def declCode (S : Array Nat) (D : DeclOracle) (decls : List Nat) : Option String :=
  decls.findSome? (declFailCode S D)

/-! ## The continuation tags of an if block (if.continuation-precedence) -/

/-- The remaining cases of if.continuation-invalid, after `else` that ends at `w` (the code point
    at `w` is not an ASCII letter): `else`, optional white space and `}` has no code; `else`,
    white space and `if` has no code when white space follows `if`, and otherwise
    `expected_whitespace`; anything else (another word, `(`, the end of the source text) is
    `expected_token`. -/
def elseRest (S : Array Nat) (w : Nat) : Option String :=
  let v := skipWsFrom S S.size w
  if cpAt S v == 125 then none
  else if v != w && hasAt S v "if" then
    (if isWs (cpAt S (v + 2)) then none else some "expected_whitespace")
  else some "expected_token"

/-- The code of a continuation tag `{:...}` whose innermost open construct is an if block, in the
    order of if.continuation-precedence: `:` not immediately followed by `else` is
    `expected_token` (if.continuation-invalid); `else` immediately followed by `if` is
    `block_invalid_elseif` (if.elseif-spelling); a continuation tag after the `IfBlockElse` clause
    is `block_duplicate_clause` (if.else-duplicate); `else` followed by another ASCII letter
    (`{:elsewhere}`) is `expected_token`, and otherwise the remaining cases of
    if.continuation-invalid apply (`elseRest`). `u` is the position of `:`; `afterElse` says
    whether the tag follows the `IfBlockElse` clause of the if block. -/
def ifContinuationCode (S : Array Nat) (u : Nat) (afterElse : Bool) : Option String :=
  if !hasAt S (u + 1) "else" then some "expected_token"
  else if hasAt S (u + 1) "elseif" then some "block_invalid_elseif"
  else if afterElse then some "block_duplicate_clause"
  else if isAsciiLetter (cpAt S (u + 5)) then some "expected_token"
  else elseRest S (u + 5)

/-- The code of a continuation tag `{:...}` whose innermost open construct is an each block
    (each.continuation-invalid, each.else-duplicate): `:` not immediately followed by `else` is
    `expected_token`; after the `EachBlockElse` clause, `block_duplicate_clause`; otherwise `else`
    must be followed by optional white space and `}` (no code), and anything else is
    `expected_token`. -/
def eachContinuationCode (S : Array Nat) (u : Nat) (afterElse : Bool) : Option String :=
  if !hasAt S (u + 1) "else" then some "expected_token"
  else if afterElse then some "block_duplicate_clause"
  else if isAsciiLetter (cpAt S (u + 5)) then some "expected_token"
  else if cpAt S (skipWsFrom S S.size (u + 5)) == 125 then none
  else some "expected_token"

/-- The continuation tag at the failure `x` at `p`, as `Errors.tagCode` reads it: the position `u`
    of `:`, the innermost open construct `k`, and the frames between the tag and that construct,
    when the tag is outside an attribute value, a textarea and a start tag
    (sec-blocks-syntax-errors). -/
def contContext (S : Array Nat) (p : Nat) (x : Failure) : Option (Nat × Nat × List (Nat × Nat)) :=
  match tagAt S p with
  | none => none
  | some (t, u) =>
    let outer := x.stack.filter (·.2 < t)
    if (x.stack.any fun (k, s) => s ≤ t &&
        (k == NT.AttributeValue || k == NT.RegularElementTextareaContent)) then none
    else if outer.any (fun (k, _) => startTagParts.contains k) then none
    else if cpAt S u != 58 then none
    else
      match (outer.find? fun (k, _) => regularElements.contains k || otherElements.contains k ||
          blocks.contains k).map (·.1) with
      | some k => some (u, k, outer.takeWhile fun (k, _) => !(regularElements.contains k ||
          otherElements.contains k || blocks.contains k))
      | none => none

/-- The correction of `block_duplicate_clause` from `Errors.specificCode` (if.else-duplicate,
    each.else-duplicate). `Errors.tagCode` gives `block_duplicate_clause` for the word `else` alone
    in an if or each block without asking whether the block already has its else clause (as at
    `{#if a}x{:else` at the end of the source text), where those rules do not apply. The else
    clause is the last part of the block, so the tag follows it exactly when an `IfBlockElse` or
    `EachBlockElse` frame lies between the tag and the block; when none does, the code is that of
    `ifContinuationCode` or `eachContinuationCode`. No other code is changed (`fixCont_other`);
    `block_duplicate_clause` comes only from `Errors.tagCode` in `Errors.specificCode`. The same
    shortcut of `Errors.tagCode` for `then` and `catch` in an await block (await.clause-duplicate)
    is not corrected: a then or catch clause that has ended leaves no frame. -/
def fixCont (S : Array Nat) (p : Nat) (x : Failure) (c : Option String) : Option String :=
  match contContext S p x with
  | some (u, k, fr) =>
    if c == some "block_duplicate_clause" then
      if k == NT.IfBlock && !(fr.any (·.1 == NT.IfBlockElse)) then ifContinuationCode S u false
      else if k == NT.EachBlock && !(fr.any (·.1 == NT.EachBlockElse)) then
        eachContinuationCode S u false
      else c
    else c
  | none => c

/-! ## The classifier -/

/-- The start of the end tag read at the failure position `p` (as in `Errors.specificCode`,
    html.autoclose.end-tag-error). -/
def endTagStart (S : Array Nat) (p : Nat) (x : Failure) : Option Nat :=
  if p ≥ 1 && cpAt S (p - 1) == 60 && cpAt S p == 47 then some (p - 1)
  else if p ≥ 2 && cpAt S (p - 2) == 60 && cpAt S (p - 1) == 47 &&
      (x.stack.find? (·.1 == NT.EndTag)).map (·.2) == some (p - 2) then some (p - 2)
  else none

/-- html.autoclose.end-tag-error-autoclosed (HandleEndTag step 3.b): the code
    `element_invalid_closing_tag` of an end tag that closes nothing becomes
    `element_invalid_closing_tag_autoclosed` when lastAutoClosed is not empty and its tag is the
    name of the end tag. -/
def refineAuto (S : Array Nat) (p : Nat) (x : FailureL) (c : String) : String :=
  if c == "element_invalid_closing_tag" then
    match x.last, endTagStart S p x.fail with
    | some a, some t => if a.tag == endTagName S t then "element_invalid_closing_tag_autoclosed" else c
    | _, _ => c
  else c

/-- The code of a syntax error from the farthest failure with its state
    (sec-grammar-notation-syntax-errors): the code of a failure of `@LexicalDeclaration`
    (`declCode`); otherwise `Errors.classify`, with the code of a continuation tag of an if block
    corrected by `fixCont` and the code of an end tag refined by `refineAuto`. -/
def classifyFull (S : Array Nat) (X : Ext) (ts : Bool) (D : DeclOracle) (fl : FarthestL) : String :=
  match declCode S D fl.decls with
  | some c => c
  | none =>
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

/-- The run of `traceL` from `Component` at 0 with the empty state (sec-grammar-notation-goal),
    with fuel `n`. -/
def runL (S : Array Nat) (X : Ext) (n : Nat) : Option ResL × FarthestL :=
  traceL grammar S X n (.ref goal) 0 ([], none) [] false {}

/-- Whether a result of `traceL` matches the whole source text of length `len`
    (notation.grammar.whole-input). -/
def acceptedL (len : Nat) : Option ResL → Bool
  | some (some (j, _)) => j == len
  | _ => false

/-- The retry of notation.syntax-error.ts-retry with the fuel `n`: when [TS] is false (`XTs` the
    answers for [TS] true) and the code is `expected_token` or `js_parse_error`, the code becomes
    `js_parse_error` if the match with [TS] true succeeds and contains TypeScript syntax
    (`Errors.containsTs`). -/
def tsRetry (S : Array Nat) (X : Ext) (XTs : Option Ext) (n : Nat) (code : String) : String :=
  match XTs with
  | some XT =>
    if code == "expected_token" || code == "js_parse_error" then
      match interp grammar S XT n (.ref goal) 0 [] with
      | some (some (j, _, ts)) =>
        if j == S.size && (ts.flatMap extLeaves).any (containsTs S X) then "js_parse_error" else code
      | _ => code
    else code
  | none => code

/-- **The syntax error of a source text, with the fuel `n`** (sec-grammar-notation-syntax-errors):
    `none` when the grammar matches the whole source text, and otherwise the code chosen by
    `classifyFull` and the retry of notation.syntax-error.ts-retry, with the position of the
    farthest failure. [TS] is true exactly when there is no retry (`XTs = none`). -/
def syntaxErrorFullWith (n : Nat) (S : Array Nat) (X : Ext) (XTs : Option Ext) (D : DeclOracle) :
    Option SyntaxError :=
  let (r, fl) := runL S X n
  if acceptedL S.size r then none
  else
    let code := tsRetry S X XTs n (classifyFull S X XTs.isNone D fl)
    some { code, pos := fl.pos, expected := fl.fails.map (·.fail.expected.describe),
           stack := (fl.fails.head?.map (·.fail.stack.map (ntName ·.1))).getD [] }

/-- The syntax error of a source text with the fuel `Generated.fuel |S|`
    (sec-grammar-notation-syntax-errors). -/
def syntaxErrorFull (S : Array Nat) (X : Ext) (XTs : Option Ext) (D : DeclOracle) :
    Option SyntaxError :=
  syntaxErrorFullWith (fuel S.size) S X XTs D

/-! ## A code exactly for the rejected source texts, independently of the fuel -/

/-- The run of `traceL` has a result with the fuel `Generated.fuel |S|`, and that result is the
    result of Match(`Component`, 0, ∅) (sec-match, sec-grammar-notation-goal). -/
theorem runL_result (S : Array Nat) (X : Ext) (hX : ExtSound External.mayBeEmpty S X) :
    ∃ r, (runL S X (fuel S.size)).1 = some r ∧
      Match grammar S X (.ref goal) 0 [] (r.map fun p => (p.1, p.2.1)) := by
  have hI := interp_fuel S X hX Build.goal_lt (Nat.zero_le _) [] (Nat.le_refl _)
  obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp hI
  have hag := traceL_agrees (g := grammar) (S := S) (X := X) (fuel S.size) (.ref goal) 0 ([], none)
    [] false {}
  rw [hs] at hag
  unfold runL
  cases hr : (traceL grammar S X (fuel S.size) (.ref goal) 0 ([], none) [] false {}).1 with
  | none => rw [hr] at hag; simp [projL, projI] at hag
  | some r =>
    rw [hr] at hag
    simp only [projL, projI, Option.map_some, Option.some.injEq] at hag
    refine ⟨r, rfl, ?_⟩
    rw [hag]
    exact interp_sound_match hs

/-- **The classifier reports a syntax error exactly when the source text is rejected**
    (sec-grammar-notation-syntax-errors, notation.grammar.whole-input): for every answer of the
    external nonterminals that respects sec-external-nonterminals-conventions, every answer for
    [TS] true and every declaration oracle, `syntaxErrorFull` is `none` if and only if the
    grammar matches the whole source text. -/
theorem syntaxErrorFull_none_iff (S : Array Nat) (X : Ext) (XTs : Option Ext) (D : DeclOracle)
    (hX : ExtSound External.mayBeEmpty S X) :
    syntaxErrorFull S X XTs D = none ↔ ∃ Γ, Match grammar S X (.ref goal) 0 [] (some (S.size, Γ)) := by
  obtain ⟨r, hr, hm⟩ := runL_result S X hX
  unfold syntaxErrorFull syntaxErrorFullWith
  rcases hrun : runL S X (fuel S.size) with ⟨r', fl⟩
  rw [hrun] at hr
  simp only at hr
  subst hr
  simp only
  constructor
  · intro h
    split at h
    · rename_i ha
      cases r with
      | none => simp [acceptedL] at ha
      | some p =>
        simp only [acceptedL, beq_iff_eq] at ha
        refine ⟨p.2.1, ?_⟩
        have : (some p).map (fun p : Nat × St => (p.1, p.2.1)) = some (S.size, p.2.1) := by
          simp [ha]
        rw [this] at hm
        exact hm
    · simp at h
  · rintro ⟨Γ, hΓ⟩
    have := hm.det hΓ
    cases r with
    | none => simp at this
    | some p =>
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at this
      simp [acceptedL, this.1]

/-- **The code does not depend on the fuel** (sec-grammar-notation-syntax-errors, sec-match):
    with any fuel at least `Generated.fuel |S|`, the classifier gives the same result, provided
    that the answers of the external nonterminals, for [TS] and for [TS] true, respect
    sec-external-nonterminals-conventions. The syntax error of a source text is therefore a
    function of the source text and the answers of the oracles alone. -/
theorem syntaxErrorFull_fuel (S : Array Nat) (X : Ext) (XTs : Option Ext) (D : DeclOracle)
    (hX : ExtSound External.mayBeEmpty S X)
    (hXT : ∀ XT, XTs = some XT → ExtSound External.mayBeEmpty S XT) {m : Nat}
    (hm : fuel S.size ≤ m) :
    syntaxErrorFullWith m S X XTs D = syntaxErrorFull S X XTs D := by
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
  unfold syntaxErrorFull syntaxErrorFullWith
  rw [hrun]
  simp only [hretry]

/-- **The extension is conservative** (sec-grammar-notation-syntax-errors): when no failure of
    `@LexicalDeclaration` has a code and `fixCont` changes the code of no failure, the code of
    `classifyFull` is the code of `Errors.classify` on the same farthest failure, except that
    `element_invalid_closing_tag` may become `element_invalid_closing_tag_autoclosed`
    (html.autoclose.end-tag-error-autoclosed). `fixCont` changes only `block_duplicate_clause`
    (`fixCont_other`). -/
theorem classifyFull_conservative (S : Array Nat) (X : Ext) (ts : Bool) (D : DeclOracle)
    (fl : FarthestL) (hd : declCode S D fl.decls = none)
    (hf : ∀ x ∈ fl.fails, fixCont S fl.pos x.fail (specificCode S X fl.pos x.fail) =
      specificCode S X fl.pos x.fail) :
    classifyFull S X ts D fl = classify S X ts fl.toFarthest ∨
      (classify S X ts fl.toFarthest = "element_invalid_closing_tag" ∧
        classifyFull S X ts D fl = "element_invalid_closing_tag_autoclosed") := by
  have hpos : fl.toFarthest.pos = fl.pos := rfl
  have hfix : fl.fails.findSome? (fun x => (fixCont S fl.toFarthest.pos x.fail
        (specificCode S X fl.toFarthest.pos x.fail)).map (refineAuto S fl.toFarthest.pos x)) =
      fl.fails.findSome? (fun x => (specificCode S X fl.toFarthest.pos x.fail).map
        (refineAuto S fl.toFarthest.pos x)) := by
    rw [hpos]
    generalize fl.fails = xs at hf
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.findSome?_cons]
      rw [hf x List.mem_cons_self, ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))]
  unfold classifyFull classify
  rw [hd]
  simp only
  cases cssEof S fl.toFarthest with
  | some c => left; rfl
  | none =>
    simp only
    rw [hfix]
    have hmap : (fl.toFarthest.fails).findSome? (specificCode S X fl.toFarthest.pos) =
        fl.fails.findSome? (fun x => specificCode S X fl.toFarthest.pos x.fail) := by
      simp only [FarthestL.toFarthest, List.findSome?_map]
      rfl
    rw [hmap]
    -- the refined search finds a code exactly where the plain one does, at the same failure
    have key : ∀ (xs : List FailureL),
        (xs.findSome? (fun x => (specificCode S X fl.toFarthest.pos x.fail).map
            (refineAuto S fl.toFarthest.pos x))) =
          (xs.findSome? (fun x => specificCode S X fl.toFarthest.pos x.fail)).bind
            (fun c => some c) ∨
        (xs.findSome? (fun x => specificCode S X fl.toFarthest.pos x.fail) =
            some "element_invalid_closing_tag" ∧
          xs.findSome? (fun x => (specificCode S X fl.toFarthest.pos x.fail).map
            (refineAuto S fl.toFarthest.pos x)) = some "element_invalid_closing_tag_autoclosed") := by
      intro xs
      induction xs with
      | nil => left; rfl
      | cons x xs ih =>
        simp only [List.findSome?_cons]
        cases hx : specificCode S X fl.toFarthest.pos x.fail with
        | none => simpa using ih
        | some c =>
          simp only [Option.map_some, Option.bind_some]
          unfold refineAuto
          by_cases hc : c = "element_invalid_closing_tag"
          · subst hc
            simp only [beq_self_eq_true, ite_true]
            split
            · split
              · right; simp
              · left; rfl
            · left; rfl
          · have : (c == "element_invalid_closing_tag") = false := by simpa using hc
            simp only [this]
            left; rfl
    rcases key fl.fails with h | ⟨h1, h2⟩
    · left
      rw [h]
      cases fl.fails.findSome? (fun x => specificCode S X fl.toFarthest.pos x.fail) <;> rfl
    · right
      rw [h1, h2]
      exact ⟨rfl, rfl⟩

/-! ## html.autoclose.end-tag-error-autoclosed -/

/-- **HandleStartTag step 2.c** (html.autoclose.start-tag, sec-closed-by-end-tag): when a lookahead
    `&RegularElementClosedBy...` ends the innermost element, which begins at `t`, lastAutoClosed
    becomes the name of that element with the number of entries of the stack after it is
    popped. -/
theorem afterAnd_closedBy (S : Array Nat) (k : Nat) (hk : closedByNTs.contains k = true)
    (stk outer : List (Nat × Nat)) (p : Nat × Nat) (hin : innerElement stk = some (p, outer))
    (L : Option AutoClosed) :
    afterAnd S (.ref k) stk L = some { tag := startTagName S p.2, depth := depthOf outer } := by
  simp only [afterAnd, hk, ite_true, hin]

/-- **HandleEndTag step 5** (sec-closed-by-end-tag): after an end tag closes the innermost element,
    lastAutoClosed is set to empty exactly when the number of entries of the stack is less than
    its depth. -/
theorem afterRef_endTag (stk outer : List (Nat × Nat)) (p : Nat × Nat)
    (hin : innerElement stk = some (p, outer)) (a : AutoClosed) :
    afterRef NT.EndTag stk (some a) = if depthOf outer < a.depth then none else some a := by
  simp [afterRef, hin]

/-- **Other nonterminals leave lastAutoClosed unchanged** (sec-closed-by-end-tag): it is changed
    only by HandleStartTag and HandleEndTag. -/
theorem afterRef_other (k : Nat) (hk : k ≠ NT.EndTag) (stk : List (Nat × Nat)) (L : Option AutoClosed) :
    afterRef k stk L = L := by
  simp [afterRef, hk]

/-- **The code of an end tag that names the element of lastAutoClosed**
    (html.autoclose.end-tag-error-autoclosed, HandleEndTag step 3.b): where the code of the end tag
    starting at `t` would be `element_invalid_closing_tag` (html.autoclose.end-tag-error), it is
    `element_invalid_closing_tag_autoclosed` when lastAutoClosed is not empty and names the end
    tag, and `element_invalid_closing_tag` otherwise (step 3.c). -/
theorem refineAuto_spec (S : Array Nat) (p : Nat) (x : FailureL) (t : Nat)
    (ht : endTagStart S p x.fail = some t) :
    refineAuto S p x "element_invalid_closing_tag" =
      if (x.last.map (·.tag)) = some (endTagName S t) then "element_invalid_closing_tag_autoclosed"
      else "element_invalid_closing_tag" := by
  unfold refineAuto
  rw [ht]
  cases hl : x.last with
  | none => simp
  | some a =>
    simp only [beq_self_eq_true, ite_true, Option.map_some, Option.some.injEq]
    by_cases h : a.tag = endTagName S t <;> simp [h]

/-- **Other codes are not refined** (html.autoclose.end-tag-error-autoclosed applies only to the
    code of an end tag that closes nothing). -/
theorem refineAuto_other (S : Array Nat) (p : Nat) (x : FailureL) (c : String)
    (hc : c ≠ "element_invalid_closing_tag") : refineAuto S p x c = c := by
  have : (c == "element_invalid_closing_tag") = false := by simpa using hc
  simp [refineAuto, this]

/-! ## The codes of `@LexicalDeclaration` and decl.invalid-type -/

/-- **A failure of `@LexicalDeclaration` with a code determines the code**
    (sec-externallexicaldeclaration, decl.invalid-type): the declaration is read before what
    follows it, so the first such failure gives the code, whatever the farthest failure is. -/
theorem classifyFull_decl (S : Array Nat) (X : Ext) (ts : Bool) (D : DeclOracle) (fl : FarthestL)
    (c : String) (h : declCode S D fl.decls = some c) : classifyFull S X ts D fl = c := by
  simp [classifyFull, h]

/-- **decl.invalid-type, first case** (sec-externallexicaldeclaration step 1): the word `var`,
    `interface` or `enum` (followed by a position at which `\b` matches) is
    `declaration_tag_invalid_type`, whatever the oracle answers. -/
theorem declFailCode_stepOne (S : Array Nat) (D : DeclOracle) (i : Nat)
    (h : declStepOne S i = true) : declFailCode S D i = some "declaration_tag_invalid_type" := by
  simp [declFailCode, h]

/-- **Step 2 gives no code** (sec-externallexicaldeclaration step 2): when the text at `i` is
    not one of the words of steps 1 and 2, the failure of `@LexicalDeclaration` has no code,
    whatever the declaration oracle answers (the ECMAScript parser does not run there). -/
theorem declFailCode_notWord (S : Array Nat) (D : DeclOracle) (i : Nat)
    (h1 : declStepOne S i = false) (hw : declWord S i = false) : declFailCode S D i = none := by
  simp [declFailCode, h1, hw]

/-- **The word boundary** (sec-externallexicaldeclaration steps 1 and 2): a word followed by an
    ASCII letter, a digit or `_` is not the word (`{typeA: 1}`, `{letX}`, `{var_}`). -/
theorem wordAt_wordChar (S : Array Nat) (i : Nat) (w : String)
    (h : isAsciiLetter (cpAt S (i + w.length)) = true ∨
      (48 ≤ cpAt S (i + w.length) ∧ cpAt S (i + w.length) ≤ 57) ∨ cpAt S (i + w.length) = 95) :
    wordAt S i w = false := by
  simp only [wordAt, wordBoundaryAt, Bool.and_eq_false_iff]
  right
  rcases h with h | ⟨h1, h2⟩ | h
  · simp [h]
  · simp [h1, h2]
  · simp [h]

/-- **The word boundary, other code points** (sec-externallexicaldeclaration steps 1 and 2: `\b`
    of an ECMAScript regular expression): a word followed by a code point that is not an ASCII
    letter, a digit or `_` (white space, `:`, `$`, a letter that is not ASCII) or by the end of the
    source text is the word. -/
theorem wordAt_boundary (S : Array Nat) (i : Nat) (w : String) (hw : hasAt S i w = true)
    (h : isAsciiLetter (cpAt S (i + w.length)) = false)
    (hd : cpAt S (i + w.length) < 48 ∨ 57 < cpAt S (i + w.length))
    (hu : cpAt S (i + w.length) ≠ 95) : wordAt S i w = true := by
  simp only [wordAt, wordBoundaryAt, hw, h, Bool.true_and, Bool.false_or, Bool.not_eq_true',
    Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_le, beq_eq_false_iff_ne]
  refine ⟨?_, hu⟩
  omega

/-- **decl.invalid-type, second case** (sec-externallexicaldeclaration step 4): after `let`,
    `const` or `type`, a statement that is neither an expression statement nor a `let` or
    `const` declaration (a labeled statement, a type alias, a `const enum`) is
    `declaration_tag_invalid_type`. -/
theorem declFailCode_otherStatement (S : Array Nat) (D : DeclOracle) (i : Nat)
    (hw : declWord S i = true) (hD : D i = some .otherStatement) :
    declFailCode S D i = some "declaration_tag_invalid_type" := by
  unfold declFailCode
  split
  · rfl
  · simp [hw, hD]

/-- **An expression statement is not an error** (decl.syntax.not-declaration,
    decl.invalid-type): after `let`, `const` or `type` (not `var`, `interface` or `enum`), an
    expression statement gives no code: the tag is then read as an expression tag. -/
theorem declFailCode_expressionStatement (S : Array Nat) (D : DeclOracle) (i : Nat)
    (h1 : declStepOne S i = false) (hD : D i = some .expressionStatement) :
    declFailCode S D i = none := by
  simp [declFailCode, h1, hD]

/-- **The parser fails at the end of the source text** (sec-externallexicaldeclaration step 3,
    notation.external.lexical-declaration.eof): `unexpected_eof`. -/
theorem declFailCode_eof (S : Array Nat) (D : DeclOracle) (i : Nat)
    (h1 : declStepOne S i = false) (hw : declWord S i = true) (hD : D i = some (.parser S.size)) :
    declFailCode S D i = some "unexpected_eof" := by
  simp [declFailCode, h1, hw, hD]

/-- **The parser fails before the end of the source text** (sec-externallexicaldeclaration step
    3, notation.external.lexical-declaration.error): `js_parse_error`. -/
theorem declFailCode_parse (S : Array Nat) (D : DeclOracle) (i q : Nat)
    (h1 : declStepOne S i = false) (hw : declWord S i = true) (hD : D i = some (.parser q))
    (hq : q < S.size) : declFailCode S D i = some "js_parse_error" := by
  have : ¬ S.size ≤ q := by omega
  simp [declFailCode, h1, hw, hD, this]

/-- **The codes of `@LexicalDeclaration`** (sec-externallexicaldeclaration): a failure gives no
    code or one of `declaration_tag_invalid_type`, `unexpected_eof` and `js_parse_error`. -/
theorem declFailCode_mem (S : Array Nat) (D : DeclOracle) (i : Nat) (c : String)
    (h : declFailCode S D i = some c) :
    c = "declaration_tag_invalid_type" ∨ c = "unexpected_eof" ∨ c = "js_parse_error" := by
  unfold declFailCode at h
  split at h
  · cases h; left; rfl
  · split at h
    · cases h
    · split at h
      · cases h; left; rfl
      · rename_i q _
        cases h
        by_cases hq : q ≥ S.size <;> simp [hq]
      · cases h

/-! ## Bracket matching (sec-bracket-matching) -/

/-- **The codes of bracket matching** (sec-bracket-matching): bracket matching either ends at a
    closing bracket or fails with `unterminated_string_constant` (step 1), `expected_token`
    (step 3) or `unexpected_eof` (step 4). -/
theorem bracketScan_fail_mem (S : Array Nat) :
    ∀ (fuel k : Nat) (stk : List BracketFrame) (c : String), bracketScan S fuel k stk = .fail c →
      c = "unterminated_string_constant" ∨ c = "expected_token" ∨ c = "unexpected_eof" := by
  intro fuel
  induction fuel with
  | zero => intro k stk c h; simp [bracketScan] at h; subst h; right; right; rfl
  | succ fuel ih =>
    intro k stk c h
    cases stk with
    | nil => simp [bracketScan] at h
    | cons top rest =>
      simp only [bracketScan] at h
      split at h
      · split at h <;> (cases h; simp)
      · rename_i c' _
        cases top with
        | quote q =>
          simp only at h
          split at h
          · exact ih _ _ _ h
          · split at h
            · exact ih _ _ _ h
            · exact ih _ _ _ h
        | template =>
          simp only at h
          split at h
          · exact ih _ _ _ h
          · split at h
            · exact ih _ _ _ h
            · split at h
              · exact ih _ _ _ h
              · exact ih _ _ _ h
        | bracket o =>
          simp only at h
          split at h
          · exact ih _ _ _ h
          · split at h
            · exact ih _ _ _ h
            · split at h
              · exact ih _ _ _ h
              · split at h
                · split at h
                  · split at h
                    · cases h
                    · exact ih _ _ _ h
                  · cases h; right; left; rfl
                · exact ih _ _ _ h
        | angle =>
          simp only at h
          split at h
          · exact ih _ _ _ h
          · split at h
            · exact ih _ _ _ h
            · split at h
              · exact ih _ _ _ h
              · split at h
                · split at h
                  · cases h
                  · exact ih _ _ _ h
                · exact ih _ _ _ h

/-- **A closing bracket that is not the partner of the open one** (sec-bracket-matching step 3,
    notation.external.pattern.error-bracket): `expected_token`. -/
theorem bracketScan_mismatch (S : Array Nat) (fuel k o c : Nat) (rest : List BracketFrame)
    (hc : S[k]? = some c) (hclose : c = 125 ∨ c = 41 ∨ c = 93) (hne : c ≠ closingOf o) :
    bracketScan S (fuel + 1) k (.bracket o :: rest) = .fail "expected_token" := by
  have h34 : c ≠ 34 := by omega
  have h39 : c ≠ 39 := by omega
  have h96 : c ≠ 96 := by omega
  have h123 : c ≠ 123 := by omega
  have h40 : c ≠ 40 := by omega
  have h91 : c ≠ 91 := by omega
  have hcl : (c == 125 || c == 41 || c == 93) = true := by
    rcases hclose with h | h | h <;> simp [h]
  have hne' : (c == closingOf o) = false := by simpa using hne
  simp [bracketScan, hc, h34, h39, h96, h123, h40, h91, hcl, hne']

/-- **A string literal that is not closed** (sec-bracket-matching step 1,
    notation.external.bracket-matching.unterminated-string): inside a string literal delimited
    by `q`, if neither `q` nor `\` occurs from `k` to the end of the text, bracket matching fails
    with `unterminated_string_constant` (with enough fuel: one step per code point). -/
theorem bracketScan_unterminated (S : Array Nat) (q : Nat) (rest : List BracketFrame) :
    ∀ (fuel k : Nat), S.size - k < fuel →
      (∀ m c, k ≤ m → S[m]? = some c → c ≠ q ∧ c ≠ 92) →
      bracketScan S fuel k (.quote q :: rest) = .fail "unterminated_string_constant" := by
  intro fuel
  induction fuel with
  | zero => intro k h; omega
  | succ fuel ih =>
    intro k hf hno
    cases hk : S[k]? with
    | none => simp [bracketScan, hk]
    | some c =>
      have ⟨hq, hb⟩ := hno k c (Nat.le_refl _) hk
      have hlt : k < S.size := by
        rcases Nat.lt_or_ge k S.size with h | h
        · exact h
        · simp [Array.getElem?_eq_none h] at hk
      have hb' : (c == 92) = false := by simpa using hb
      have hq' : (c == q) = false := by simpa using hq
      simp only [bracketScan, hk, hb', hq', Bool.false_eq_true, ite_false]
      exact ih (k + 1) (by omega) (fun m c' hm hc' => hno m c' (by omega) hc')

/-- Every frame is a bracket of the default pairs (sec-bracket-matching). -/
def allBrackets (stk : List BracketFrame) : Bool :=
  stk.all fun | .bracket _ => true | _ => false

/-- **The end of the text outside literals** (sec-bracket-matching step 4,
    notation.external.pattern.error-unterminated): inside brackets of the default pairs, if from
    `k` to the end of the text there is no string or template delimiter and no closing bracket,
    bracket matching fails with `unexpected_eof`. -/
theorem bracketScan_eof (S : Array Nat) :
    ∀ (fuel k : Nat) (stk : List BracketFrame), S.size - k < fuel → stk ≠ [] →
      allBrackets stk = true →
      (∀ m c, k ≤ m → S[m]? = some c → c ≠ 34 ∧ c ≠ 39 ∧ c ≠ 96 ∧ c ≠ 125 ∧ c ≠ 41 ∧ c ≠ 93) →
      bracketScan S fuel k stk = .fail "unexpected_eof" := by
  intro fuel
  induction fuel with
  | zero => intro k stk h; omega
  | succ fuel ih =>
    intro k stk hf hne hall hno
    cases stk with
    | nil => exact absurd rfl hne
    | cons top rest =>
      cases top with
      | quote _ | template | angle => simp [allBrackets] at hall
      | bracket o =>
        have hrest : allBrackets rest = true := by simpa [allBrackets] using hall
        cases hk : S[k]? with
        | none => simp [bracketScan, hk]
        | some c =>
          have hlt : k < S.size := by
            rcases Nat.lt_or_ge k S.size with h | h
            · exact h
            · simp [Array.getElem?_eq_none h] at hk
          obtain ⟨h34, h39, h96, h125, h41, h93⟩ := hno k c (Nat.le_refl _) hk
          have hno' : ∀ m c', k + 1 ≤ m → S[m]? = some c' →
              c' ≠ 34 ∧ c' ≠ 39 ∧ c' ≠ 96 ∧ c' ≠ 125 ∧ c' ≠ 41 ∧ c' ≠ 93 :=
            fun m c' hm hc' => hno m c' (by omega) hc'
          by_cases hopen : c = 123 ∨ c = 40 ∨ c = 91
          · have : (c == 123 || c == 40 || c == 91) = true := by
              rcases hopen with h | h | h <;> simp [h]
            simp only [bracketScan, hk]
            simp [h34, h39, h96, this]
            exact ih (k + 1) _ (by omega) (by simp) (by simpa [allBrackets] using hrest) hno'
          · have : (c == 123 || c == 40 || c == 91) = false := by
              simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; omega
            simp only [bracketScan, hk]
            simp [h34, h39, h96, this, h125, h41, h93]
            exact ih (k + 1) _ (by omega) (by simp) (by simpa [allBrackets] using hrest) hno'

/-! ## The codes of `@Pattern` and `@SnippetParameters` -/

/-- **notation.external.pattern.error-expected** (sec-externalpattern step 2): a pattern that
    does not begin with an identifier, `{` or `[` fails with `expected_pattern`. -/
theorem extCode_pattern_expected (S : Array Nat) (X : Ext) (ts : Bool) (i : Nat)
    (hid : identifierEnd S X i = none) (h1 : cpAt S i ≠ 123) (h2 : cpAt S i ≠ 91) :
    extCode S X ts .pattern i = "expected_pattern" := by
  simp [extCode, hid, h1, h2]

/-- **The codes of bracket matching in a pattern** (sec-externalpattern step 3,
    notation.external.pattern.error-bracket, notation.external.pattern.error-unterminated,
    notation.external.bracket-matching.unterminated-string): a pattern that begins with `{` or
    `[` whose bracket matching fails has the code of bracket matching. -/
theorem extCode_pattern_bracket (S : Array Nat) (X : Ext) (ts : Bool) (i : Nat) (c : String)
    (hid : identifierEnd S X i = none) (hb : cpAt S i = 123 ∨ cpAt S i = 91)
    (hs : bracketScan S (S.size + 1) (i + 1) [.bracket (cpAt S i)] = .fail c) :
    extCode S X ts .pattern i = c := by
  have h : ¬ (cpAt S i ≠ 123 ∧ cpAt S i ≠ 91) := by omega
  unfold extCode
  simp only [hid]
  split
  · rename_i h'; simp at h'; omega
  · simp [hs]

/-- **notation.external.pattern.error-reserved** (sec-externalpattern step 1.b): an identifier
    pattern that is a template reserved word (`IdentifierReservedWord` matches exactly the name)
    fails with `unexpected_reserved_word`. -/
theorem extCode_pattern_reserved (S : Array Nat) (X : Ext) (ts : Bool) (i e : Nat) (Γ : Env)
    (ts' : Forest) (hid : identifierEnd S X i = some e)
    (hr : interp grammar S X (fuel S.size) (.ref NT.IdentifierReservedWord) i [] =
      some (some (e, Γ, ts'))) :
    extCode S X ts .pattern i = "unexpected_reserved_word" := by
  simp [extCode, hid, hr]

/-- **A snippet without a parameter list** (sec-externalsnippetparameters step 3,
    notation.external.snippet-parameters.no-ts-type-parameters): when no type parameters are read
    (they are read only when [TS] is true and the text begins with `<`) and no `(` follows the
    white space, the code is `expected_token`. -/
theorem extCode_snippet_noParen (S : Array Nat) (X : Ext) (ts : Bool) (i : Nat)
    (hnt : ts = false ∨ cpAt S i ≠ 60) (hp : cpAt S (skipWsFrom S S.size i) ≠ 40) :
    extCode S X ts .snippetParameters i = "expected_token" := by
  have : (ts && cpAt S i == 60) = false := by
    rcases hnt with h | h <;> simp [h]
  simp [extCode, this, hp]

/-- **The codes of the external nonterminals** (sec-external-nonterminals,
    notation.syntax-error.js-parse-error): the code of a failed external nonterminal of the
    ECMAScript parser is `js_parse_error` or one of the codes that its clause gives:
    `unexpected_reserved_word`, `expected_pattern`, `expected_token`, `unexpected_eof`,
    `unterminated_string_constant`. -/
theorem extCode_mem (S : Array Nat) (X : Ext) (ts : Bool) (x : External) (i : Nat) :
    extCode S X ts x i ∈ ["js_parse_error", "unexpected_reserved_word", "expected_pattern",
      "expected_token", "unexpected_eof", "unterminated_string_constant"] := by
  have hb : ∀ fuel k stk, (match bracketScan S fuel k stk with
      | .fail code => code | .close _ => "js_parse_error") ∈ ["js_parse_error",
        "unexpected_reserved_word", "expected_pattern", "expected_token", "unexpected_eof",
        "unterminated_string_constant"] := by
    intro fuel k stk
    cases h : bracketScan S fuel k stk with
    | close _ => simp
    | fail c =>
      rcases bracketScan_fail_mem S fuel k stk c h with rfl | rfl | rfl <;> simp
  unfold extCode
  cases x with
  | pattern =>
    simp only
    split
    · split
      · split <;> simp
      · simp
    · split
      · simp
      · exact hb _ _ _
  | snippetParameters =>
    simp only
    split
    · rename_i code h
      have hc : ∃ f k stk, bracketScan S f k stk = .fail code := by
        split at h
        · refine ⟨S.size + 1, i + 1, [.angle], ?_⟩
          revert h
          cases bracketScan S (S.size + 1) (i + 1) [.angle] <;> simp
        · cases h
      obtain ⟨f, k, stk, h'⟩ := hc
      rcases bracketScan_fail_mem S f k stk code h' with rfl | rfl | rfl <;> simp
    · split
      · simp
      · split <;> simp
  | _ => simp

/-! ## The codes of the continuation tags of an if block -/

/-- The word `else` that is not followed by an ASCII letter is the word of the tag
    (sec-blocks-syntax-errors, `Errors.lettersAt`). -/
theorem lettersAt_else (S : Array Nat) (i : Nat) (h : hasAt S i "else" = true)
    (hn : isAsciiLetter (cpAt S (i + 4)) = false) : lettersAt S i = "else" := by
  have hz : ("else".toList.map Char.toNat).zipIdx = [(101, 0), (108, 1), (115, 2), (101, 3)] := by
    decide
  simp only [hasAt, hz, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    beq_iff_eq, Nat.add_zero] at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  have hs : i + 3 < S.size := by
    rcases Nat.lt_or_ge (i + 3) S.size with hc | hc
    · exact hc
    · have : S[i + 3]? = none := Array.getElem?_eq_none hc
      simp [cpAt, this] at h3
  obtain ⟨m, hm⟩ : ∃ m, S.size = m + 4 := ⟨S.size - 4, by omega⟩
  have e1 : i + 1 + 1 = i + 2 := by omega
  have e2 : i + 2 + 1 = i + 3 := by omega
  have e3 : i + 3 + 1 = i + 4 := by omega
  unfold lettersAt
  rw [hm]
  cases m with
  | zero =>
    simp only [lettersFrom, h0, h1, h2, h3, e1, e2, isAsciiLetter]
    decide
  | succ m =>
    have l1 : isAsciiLetter 101 = true := by decide
    have l2 : isAsciiLetter 108 = true := by decide
    have l3 : isAsciiLetter 115 = true := by decide
    simp only [lettersFrom, h0, h1, h2, h3, e1, e2, e3, hn, l1, l2, l3, ite_true,
      Bool.false_eq_true, ite_false]
    decide

/-- A letter is not white space (sec-white-space). -/
theorem isWs_of_letter {c : Nat} (h : isAsciiLetter c = true) : isWs c = false := by
  simp only [isAsciiLetter, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [isWs, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not,
    beq_eq_false_iff_ne]
  omega

/-- **block_invalid_elseif takes precedence over block_duplicate_clause** (if.elseif-spelling,
    if.continuation-precedence): `{:elseif` gives `block_invalid_elseif`, also after the else
    clause of the if block. -/
theorem ifContinuationCode_elseif (S : Array Nat) (u : Nat) (afterElse : Bool)
    (h : hasAt S (u + 1) "elseif" = true) :
    ifContinuationCode S u afterElse = some "block_invalid_elseif" := by
  have he : hasAt S (u + 1) "else" = true := by
    have h1 : ("elseif".toList.map Char.toNat).zipIdx =
        [(101, 0), (108, 1), (115, 2), (101, 3), (105, 4), (102, 5)] := by decide
    have h2 : ("else".toList.map Char.toNat).zipIdx = [(101, 0), (108, 1), (115, 2), (101, 3)] := by
      decide
    simp only [hasAt, h1, h2, List.all_cons, List.all_nil, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, trivial⟩
  simp [ifContinuationCode, he, h]

/-- **if.continuation-precedence, first rule**: `:` not immediately followed by `else` is
    `expected_token`, whatever follows. -/
theorem ifContinuationCode_noElse (S : Array Nat) (u : Nat) (afterElse : Bool)
    (h : hasAt S (u + 1) "else" = false) :
    ifContinuationCode S u afterElse = some "expected_token" := by
  simp [ifContinuationCode, h]

/-- **A continuation tag after the else clause** (if.else-duplicate, if.continuation-precedence):
    `{:else` not followed by `if`, after the else clause, is `block_duplicate_clause`. -/
theorem ifContinuationCode_afterElse (S : Array Nat) (u : Nat)
    (he : hasAt S (u + 1) "else" = true) (hn : hasAt S (u + 1) "elseif" = false) :
    ifContinuationCode S u true = some "block_duplicate_clause" := by
  simp [ifContinuationCode, he, hn]

/-- **if.else-duplicate applies only after the else clause** (if.else-duplicate,
    if.continuation-invalid, if.continuation-precedence): when the tag does not follow the
    `IfBlockElse` clause, the code is never `block_duplicate_clause`; it is `expected_token`,
    `expected_whitespace`, `block_invalid_elseif`, or none. -/
theorem ifContinuationCode_notAfterElse (S : Array Nat) (u : Nat) (c : String)
    (h : ifContinuationCode S u false = some c) :
    c = "expected_token" ∨ c = "expected_whitespace" ∨ c = "block_invalid_elseif" := by
  unfold ifContinuationCode at h
  cases h1 : hasAt S (u + 1) "else" with
  | false => simp only [h1, Bool.not_false, ite_true, Option.some.injEq] at h; simp [← h]
  | true =>
    cases h2 : hasAt S (u + 1) "elseif" with
    | true => simp only [h1, h2, Bool.not_true, Bool.false_eq_true, ite_false, ite_true,
        Option.some.injEq] at h; simp [← h]
    | false =>
      cases h3 : isAsciiLetter (cpAt S (u + 5)) with
      | true => simp only [h1, h2, h3, Bool.not_true, Bool.false_eq_true, ite_false, ite_true,
          Option.some.injEq] at h; simp [← h]
      | false =>
        simp only [h1, h2, h3, Bool.not_true, Bool.false_eq_true, ite_false] at h
        unfold elseRest at h
        generalize skipWsFrom S S.size (u + 5) = v at h
        cases h4 : (cpAt S v == 125) with
        | true => simp only [h4, ite_true, reduceCtorEq] at h
        | false =>
          cases h5 : (v != u + 5 && hasAt S v "if") with
          | false => simp only [h4, h5, Bool.false_eq_true, ite_false, Option.some.injEq] at h
                     simp [← h]
          | true =>
            cases h6 : isWs (cpAt S (v + 2)) with
            | true => simp only [h4, h5, h6, Bool.false_eq_true, ite_false, ite_true,
                reduceCtorEq] at h
            | false => simp only [h4, h5, h6, Bool.false_eq_true, ite_false, ite_true,
                Option.some.injEq] at h; simp [← h]

/-- **The end of the source text after `else`** (if.continuation-invalid): `{:else` or `{:else`
    and white space at the end of the source text, in an if block without an else clause, is
    `expected_token`. -/
theorem ifContinuationCode_eof (S : Array Nat) (u : Nat)
    (he : hasAt S (u + 1) "else" = true) (hn : hasAt S (u + 1) "elseif" = false)
    (hend : skipWsFrom S S.size (u + 5) ≥ S.size) :
    ifContinuationCode S u false = some "expected_token" := by
  have hc : ∀ q, q ≥ S.size → cpAt S q = 0x110000 := fun q hq => by
    simp [cpAt, Array.getElem?_eq_none hq]
  have hif : hasAt S (skipWsFrom S S.size (u + 5)) "if" = false := by
    simp [hasAt, hc _ hend]
  by_cases hl : isAsciiLetter (cpAt S (u + 5)) = true
  · simp [ifContinuationCode, he, hn, hl]
  · simp only [ifContinuationCode, he, hn, hl, Bool.not_true, Bool.false_eq_true, ite_false,
      elseRest, hc _ hend, hif, Bool.and_false]
    decide

/-- **The classifier follows if.continuation-precedence**: the code of `Errors.tagCode` for a
    continuation tag whose innermost open construct is an if block, outside an attribute value and
    a start tag, corrected by `fixCont`, is `ifContinuationCode`. -/
theorem tagCode_if (S : Array Nat) (p : Nat) (x : Failure) (t u : Nat)
    (hat : tagAt S p = some (t, u))
    (hval : (x.stack.any fun (k, s) => s ≤ t &&
      (k == NT.AttributeValue || k == NT.RegularElementTextareaContent)) = false)
    (hst : ((x.stack.filter (·.2 < t)).any (fun (k, _) => startTagParts.contains k)) = false)
    (hcolon : cpAt S u = 58)
    (hif : ((x.stack.filter (·.2 < t)).find? fun (k, _) => regularElements.contains k ||
      otherElements.contains k || blocks.contains k).map (·.1) = some NT.IfBlock) :
    fixCont S p x (tagCode S p x) = ifContinuationCode S u ((((x.stack.filter (·.2 < t)).takeWhile
      fun (k, _) => !(regularElements.contains k || otherElements.contains k ||
        blocks.contains k)).any (·.1 == NT.IfBlockElse))) := by
  have hctx : contContext S p x = some (u, NT.IfBlock, (x.stack.filter (·.2 < t)).takeWhile
      fun (k, _) => !(regularElements.contains k || otherElements.contains k ||
        blocks.contains k)) := by
    unfold contContext
    rw [hat]
    simp only [hval, hst, hcolon, hif, Bool.false_eq_true, ite_false, bne_self_eq_false]
  generalize hae : (((x.stack.filter (·.2 < t)).takeWhile
      fun (k, _) => !(regularElements.contains k || otherElements.contains k ||
        blocks.contains k)).any (·.1 == NT.IfBlockElse)) = ae
  have htag : tagCode S p x = if !hasAt S (u + 1) "else" then some "expected_token"
      else if hasAt S (u + 1) "elseif" then some "block_invalid_elseif"
      else if ae || lettersAt S (u + 1) == "else" then some "block_duplicate_clause"
      else if !(isWs (cpAt S (u + 5)) || cpAt S (u + 5) == 125) then some "expected_token"
      else none := by
    unfold tagCode
    rw [hat]
    simp only [hval, hst, hcolon, hif, hae, Bool.false_eq_true, ite_false]
    simp
  unfold fixCont
  rw [hctx, htag]
  simp only [beq_self_eq_true, Bool.true_and, hae]
  have n1 : (NT.IfBlock == NT.EachBlock) = false := by decide
  cases ae with
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ite_false, n1,
      Bool.false_and, Bool.true_or, ite_true]
    simp only [ifContinuationCode, Bool.not_eq_true', ite_true]
    split <;> simp only [ite_self]
  | false =>
    simp only [Bool.false_or]
    by_cases he : hasAt S (u + 1) "else" = true
    · by_cases hn : hasAt S (u + 1) "elseif" = true
      · simp [ifContinuationCode, he, hn]
      · have hn' : hasAt S (u + 1) "elseif" = false := by simpa using hn
        by_cases hw : lettersAt S (u + 1) = "else"
        · simp [he, hn', hw, ifContinuationCode]
        · -- `else` is followed by an ASCII letter (`lettersAt_else`)
          have hl : isAsciiLetter (cpAt S (u + 5)) = true := by
            cases hc : isAsciiLetter (cpAt S (u + 5)) with
            | true => rfl
            | false =>
              exact absurd (lettersAt_else S (u + 1) he
                (by rw [show u + 1 + 4 = u + 5 by omega]; exact hc)) hw
          have hw' : (lettersAt S (u + 1) == "else") = false := by simpa using hw
          have hnot : isWs (cpAt S (u + 5)) = false := isWs_of_letter hl
          have h125 : (cpAt S (u + 5) == 125) = false := by
            simp only [isAsciiLetter, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hl
            simp only [beq_eq_false_iff_ne]
            omega
          simp [he, hn', hw', hnot, h125, ifContinuationCode, hl]
    · have he' : hasAt S (u + 1) "else" = false := by simpa using he
      simp [he', ifContinuationCode]

/-- **`fixCont` changes only `block_duplicate_clause`** (if.else-duplicate, each.else-duplicate):
    every other code of `Errors.specificCode`, and the absence of a code,
    is kept. -/
theorem fixCont_other (S : Array Nat) (p : Nat) (x : Failure) (c : Option String)
    (hc : c ≠ some "block_duplicate_clause") : fixCont S p x c = c := by
  have : (c == some "block_duplicate_clause") = false := by simpa using hc
  unfold fixCont
  split <;> simp [this]

/-- **`block_duplicate_clause` after the else clause of an if block is kept** (if.else-duplicate). -/
theorem fixCont_ifAfterElse (S : Array Nat) (p : Nat) (x : Failure) (u : Nat) (fr : List (Nat × Nat))
    (h : contContext S p x = some (u, NT.IfBlock, fr)) (he : fr.any (·.1 == NT.IfBlockElse) = true) :
    fixCont S p x (some "block_duplicate_clause") = some "block_duplicate_clause" := by
  have n1 : (NT.IfBlock == NT.EachBlock) = false := by decide
  simp [fixCont, h, he, n1]

/-- **each.else-duplicate applies only after the else clause** (each.else-duplicate,
    each.continuation-invalid): in an each block without an `EachBlockElse` frame between the tag
    and the block, `block_duplicate_clause` becomes the code of `eachContinuationCode`, which is
    never `block_duplicate_clause`. -/
theorem fixCont_each (S : Array Nat) (p : Nat) (x : Failure) (u : Nat) (fr : List (Nat × Nat))
    (h : contContext S p x = some (u, NT.EachBlock, fr)) (he : fr.any (·.1 == NT.EachBlockElse) = false) :
    fixCont S p x (some "block_duplicate_clause") = eachContinuationCode S u false ∧
      eachContinuationCode S u false ≠ some "block_duplicate_clause" := by
  constructor
  · have n1 : (NT.EachBlock == NT.IfBlock) = false := by decide
    simp [fixCont, h, he, n1]
  · unfold eachContinuationCode
    split
    · simp
    · split
      · simp at *
      · split
        · simp
        · split <;> simp

/-- **The end of the source text after `{:else` in an each block without else clause**
    (each.continuation-invalid): `expected_token`. -/
theorem eachContinuationCode_eof (S : Array Nat) (u : Nat) (he : hasAt S (u + 1) "else" = true)
    (hend : skipWsFrom S S.size (u + 5) ≥ S.size) :
    eachContinuationCode S u false = some "expected_token" := by
  have hc : ∀ q, q ≥ S.size → cpAt S q = 0x110000 := fun q hq => by
    simp [cpAt, Array.getElem?_eq_none hq]
  unfold eachContinuationCode
  simp only [he, Bool.not_true, Bool.false_eq_true, ite_false, hc _ hend]
  split <;> simp

end SvelteSyntax.Full
