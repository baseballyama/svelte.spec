/-
  Annex D.4 (SvelteSyntax), work package 00-front-05: the hypotheses of the theorems of this package hold for concrete source
  texts, and the theorems give what the clauses say of these texts.

  The ECMAScript parser of the examples reads a small language: names, numbers, `x as T` and `x = y`. A number with a leading zero is a
  token for the *Script* goal symbol only. Every other hypothesis is computed on the source text.
-/
import SvelteSyntax.Pkg00Front05Command
import SvelteSyntax.Pkg09ControlFlow01Examples
import SvelteSyntax.Pkg00Front04DefaultExamples

namespace SvelteSyntax.Pkg00Front05.Examples

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.RowsFail SvelteSyntax.Pkg00Front01 SvelteSyntax.Pkg09ControlFlow01 SvelteSyntax.Pkg09ControlFlow01.Examples
open SvelteSyntax.Pkg00Front04 (noteCode Code TsNodes PatternPlace ExpressionEnd)
open SvelteSyntax.Pkg10TemplateTags01 (Parser)

local macro "dk" : term => `(by decide +kernel)

/-- The end of the letters and digits from `k`. -/
def wordEnd (T : Array Nat) : Nat → Nat → Nat
  | 0, k => k
  | n + 1, k => match T[k]? with
    | some c => if (97 ≤ c && c ≤ 122) || (48 ≤ c && c ≤ 57) || c == 95 then wordEnd T n (k + 1) else k
    | none => k

/-- A name or a number begins at `q`. -/
def isWord (T : Array Nat) (q : Nat) : Bool := wordEnd T T.size q != q

/-- The expression `x as T as U` or `x as T = y` from its tokens; `=` is the operator of one code point. -/
def asNode : Node → List Tok → Node
  | n, o :: t :: l =>
    asNode (.mk (if o.2 = o.1 + 1 then .assignment t.1 else .asType t.1) n.start t.2 [n, .mk .other t.1 t.2 []]) l
  | n, _ => n

/-- *AssignmentExpression* of the small language. -/
def small (strict : Bool) : Automaton where
  lex T _ q := match T[q]? with
    | none => .invalid q
    | some c =>
      if isWord T q then
        if strict && c == 48 && wordEnd T T.size q != q + 1 then .invalid q else .token (wordEnd T T.size q)
      else if [123, 125, 44, 59, 61, 46, 58, 41, 40, 91, 93].contains c then .token (q + 1) else .invalid q
  continues T toks t := if toks.length % 2 = 0 then isWord T t.1 else (decide (AsAt T t.1) && t.2 == t.1 + 2) || T[t.1]? == some 61
  finish _ toks := match toks with
    | t :: l => if l.length % 2 = 0 then .ok (asNode (.mk .other t.1 t.2 []) l) else .error ((l.getLast?.map (·.2)).getD 0)
    | [] => .error 0

/-- The name at `q`. -/
def nameAt (T : Array Nat) (q : Nat) : Option Nat := if isWord T q then some (wordEnd T T.size q) else none

/-- The parsers of the examples. -/
def exE : Ecmas := fun g _ => {
  assignment := small (g = .module)
  bindingIdentifier := nameAt
  propertyName := nameAt
  parser := fun _ => { statement := fun i => .fails i, typeParameters := fun _ _ => false, parameters := fun _ => none }
  program := fun _ _ _ => false }

/-- The recognizer of the examples. -/
abbrev Y (ts : Bool) (s : String) : Ext := ecmaExt exE (src s) ts (exX (src s))

variable {T : Array Nat} {A : Automaton} {i q f r k t u : Nat} {m : Node} {c : Option Nat} {s : String} {ts : Bool}

theorem root (s : String) (X : Ext) : Open (src s) X exD 0 .root := ⟨.root, [], 0, .root, rfl⟩

theorem valid (h : (src s).all (decide <| · < 0x110000) = true) : ∀ (i c : Nat), (src s)[i]? = some c → c < 0x110000 := by
  intro i c hc
  obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp hc
  simpa using Array.all_eq_true.mp h i hi

theorem trivia (h : skipTrivia T (T.size + 1) k none = .next q c) : Trivia T k q c := trivia_iff.mp h
theorem reads (h : assign A T i = .parsed m f r) : Run A T [] i m f r := assign_iff.mp h
theorem parses (hi : i ≤ T.size) (h : parse A T i = .parsed m f r) : Parsed A T i m f r := (parse_iff hi).mp h

theorem plain (h : (src s)[0]? = some 123 ∧ skipWsFrom (src s) (src s).size 1 = u ∧ (src s)[u]? ≠ some 35 ∧ (src s)[u]? ≠ some 58 ∧
      (src s)[u]? ≠ some 64 ∧ ((src s)[u]? = some 47 → (src s)[u + 1]? = some 47 ∨ (src s)[u + 1]? = some 42) ∧
      Y ts s .lexicalDeclaration u = none ∧ Int.declFailCodeInt (src s) (Y ts s) exD u = none) :
    ExprTagAt (src s) (Y ts s) exD 0 u :=
  ⟨h.1, runOf h.2.1, ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

/-! ## Expressions -/

/-- notation.external.expression.comments: `{/*}*/a/*}*/}` -/
example : Match grammar (src "{/*}*/a/*}*/}") (Y false "{/*}*/a/*}*/}") (.ref NT.ExpressionTag) 0 [] (some (13, [])) :=
  (expression_comments (Es := exE) (ts := false) (t := 0) (u := 1) (q := 6) (k := 7) (r := 12) (toks := [(6, 7)]) dk (runOf dk)
    ⟨dk, dk, dk, dk⟩ (trivia (c := some 6) dk)
    (.step (trivia (T := src "{/*}*/a/*}*/}") (k := 6) (q := 6) (c := none) dk) dk dk dk dk .refl) dk rfl (trivia (c := some 12) dk) dk
    (.token (e := 13) dk dk dk dk)).2.2 []

theorem two : Operands (small true) (src "{a,b}") 1 [.mk .other 1 2 [], .mk .other 3 4 []] 4 4 :=
  .cons (reads rfl) dk (.last (reads rfl) dk)

/-- notation.external.expression.sequence: `{a,b}` -/
example : Match grammar (src "{a,b}") (Y false "{a,b}") (.ref NT.ExpressionTag) 0 [] (some (5, [])) :=
  (expression_sequence (Es := exE) (ts := false) (t := 0) (u := 1) (r := 4) dk (runOf dk) ⟨dk, dk, dk, dk⟩ two dk dk).2.2 []

/-- notation.external.expression.next-token: `{a @}` -/
example : noteCode (src "{a @}") (Y true "{a @}") none (fun _ _ _ => []) exD = some "js_parse_error" :=
  (expression_next_token (Es := exE) (ts := true) (u := 1) (S := src "{a @}") dk
    (.here (toks := [(1, 2)]) (k := 2) (.step (trivia (k := 1) (q := 1) (c := none) dk) dk dk dk dk .refl)
      (.token (q := 3) (p := 3) (c := none) (trivia dk) dk dk))).2.1
    (root _ _) (plain dk) rfl dk

/-- notation.external.expression.next-token, after `,`: `{a,@}` -/
example : noteCode (src "{a,@}") (Y true "{a,@}") none (fun _ _ _ => []) exD = some "js_parse_error" :=
  (expression_next_token (Es := exE) (ts := true) (u := 1) (S := src "{a,@}") dk
    (.operand (m := .mk .other 1 2 []) (f := 2) (r := 2) (reads rfl) dk (.here .refl
      (.token (q := 3) (p := 3) (c := none) (trivia dk) dk dk)))).2.1 (root _ _) (plain dk) rfl dk

/-- notation.external.expression.stops: `{a;}` -/
example : Code (src "{a;}") (Y true "{a;}") none (fun _ _ _ => []) exD "expected_token" :=
  (expression_stops (Es := exE) (ts := true) (u := 1) (r := 2) (k := 2) (toks := [(1, 2)]) (root _ _) (plain dk)
    (.step (trivia (T := src "{a;}") (k := 1) (q := 1) (c := none) dk) dk dk dk dk .refl) dk rfl (trivia (c := none) dk)
    (.token (e := 3) dk dk dk dk) dk dk
    (fun _ => ⟨fun _ _ h => (by rw [show tagAt (src "{a;}") 2 = none by decide +kernel] at h; cases h), dk⟩) rfl).2.2

/-- notation.external.module-goal: `{01}`, which the parser for *Script* accepts -/
example : noteCode (src "{01}") (Y true "{01}") none (fun _ _ _ => []) exD = some "js_parse_error" :=
  (module_goal (Es := exE) (ts := true) (q := 1) (valid dk)
    (strictError_sound (Es := exE) (S := src "{01}") (x := .expression) dk dk)
    (.expressionTag (root _ _) (plain dk) dk) rfl).1

/-- notation.external.module-goal: `StrictError` for a script, whose text only the parser for *Script* accepts -/
example : StrictError (fun g ts => { exE g ts with program := fun _ _ _ => g = .script }) false (src "a</script>") .program 0 :=
  strictError_sound dk dk

/-- The place of the external nonterminal `x` at `q` on a path of Match, decided. -/
theorem reach {S : Array Nat} {X : Ext} {x : External} (ds : String) (h : ((Pkg02Markup01.walk S X (Pkg02Markup01.dirs ds)).any fun P =>
    decide (P.e = .ext x) && P.i == q) = true) : ∃ stk Δ, Pkg02Markup01.Reaches S X stk (.ext x) q Δ := by
  cases hw : Pkg02Markup01.walk S X (Pkg02Markup01.dirs ds) with
  | none => rw [hw] at h; cases h
  | some P =>
    rw [hw] at h
    simp only [Option.any_some, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    have := Pkg02Markup01.walk_sound hw
    rw [h.1, h.2] at this
    exact ⟨_, _, this⟩

/-- The hypotheses of `Embedded.reached`, all decided on the source text. -/
theorem embedded {Es : Ecmas} {S : Array Nat} {X : Ext} {x : External} (ds : String)
    (h : ((Pkg02Markup01.walk S (ecmaExt Es S true X) (Pkg02Markup01.dirs ds)).any fun P => decide (P.e = .ext x) && P.i == q) = true)
    (hq : q ≤ S.size) (hx : x = .program ∨ x = .expression ∨ x = .eachBlockExpression)
    (ho : Pkg00Front04.DefaultExamples.only S (ecmaExt Es S true X) true (extFailPos S q) "js_parse_error" = true) :
    Embedded Es S true X exD x q := by
  obtain ⟨_, _, hr⟩ := reach ds h
  obtain ⟨h1, h2⟩ := Pkg00Front04.DefaultExamples.only_sound ecmaExt_answers.sound ho
  exact .reached hr hq hx h1 h2

set_option maxRecDepth 100000 in
/-- notation.external.module-goal, an attribute: `<p a={01}>` -/
example : noteCode (src "<p a={01}>") (Y true "<p a={01}>") none (fun _ _ _ => []) exD = some "js_parse_error" :=
  (module_goal (Es := exE) (ts := true) (y := .expression) (q := 6) (valid dk) (strictError_sound dk dk)
    (embedded "ddooodooddooodooooodoooddddodoooodoooodoodooodddddood" dk dk (.inr (.inl rfl)) dk) rfl).1

set_option maxRecDepth 100000 in
/-- notation.external.module-goal, a spread attribute: `<p {...01}>` -/
example : noteCode (src "<p {...01}>") (Y true "<p {...01}>") none (fun _ _ _ => []) exD = some "js_parse_error" :=
  (module_goal (Es := exE) (ts := true) (y := .expression) (q := 7) (valid dk) (strictError_sound dk dk)
    (embedded "ddooodooddooodooooodoooddddodooddoood" dk dk (.inr (.inl rfl)) dk) rfl).1

set_option maxRecDepth 100000 in
/-- notation.external.module-goal, a collection: `{#each 01 as a}` -/
example : noteCode (src "{#each 01 as a}") (Y true "{#each 01 as a}") none (fun _ _ _ => []) exD = some "js_parse_error" :=
  (module_goal (Es := exE) (ts := true) (y := .eachBlockExpression) (q := 7) (valid dk) (strictError_sound dk dk)
    (embedded "ddooodoooddoddooood" dk dk (.inr (.inr rfl)) dk) rfl).1

/-- The parsers of the examples, where the text of every script is a *Script* and none is a *Module*. -/
def exP : Ecmas := fun g ts => { exE g ts with program := fun _ _ _ => g = .script }

set_option maxRecDepth 100000 in
/-- notation.external.module-goal, a script: `<script>01</script>` -/
example : noteCode (src "<script>01</script>") (ecmaExt exP (src "<script>01</script>") true (exX (src "<script>01</script>"))) none
    (fun _ _ _ => []) exD = some "js_parse_error" :=
  (module_goal (Es := exP) (ts := true) (y := .program) (q := 8) (valid dk) (strictError_sound dk dk)
    (embedded "ddddoooood" dk dk (.inl rfl) dk) rfl).1

/-! ## Collections -/

/-- notation.external.each-expression.no-as: `{#each a,i}` -/
example : EachOpens (src "{#each a,i}") (Y false "{#each a,i}") 0 11 :=
  (each_no_as (Es := exE) (ts := false) (i := 7) (f := 8) (v := 8) (m := .mk .other 7 8 []) (ms := [.mk .other 9 10 []]) dk (reads rfl) dk
    (runOf dk) (.last (reads rfl) dk) (runOf (j := 10) dk) dk (by simp [Node.shape]) (dropAs_none.mp rfl)).2.2
    (u := 1) (q := 9) (g := 10) (w := 10) (tagOf dk dk dk) dk dk (runOf dk) (runOf dk) (matchName dk) (runOf dk) dk
where
  matchName {s : String} {X : Ext} {e : Expr} {i : Nat} {Γ : Env} {r : Option (Nat × Env)}
      (h : ((interp grammar (src s) X 60 e i Γ).map fun r => r.map fun p => (p.1, p.2.1)) = some r) :
      Match grammar (src s) X e i Γ r := by
    cases hi : interp grammar (src s) X 60 e i Γ with
    | none => rw [hi] at h; cases h
    | some r' =>
      rw [hi] at h
      cases r' with
      | none => cases h; exact interp_sound_match hi
      | some p => obtain ⟨a, b, c⟩ := p; cases h; exact interp_sound_match hi

/-- notation.external.each-expression.ts-as: `{#each a as b as c}`, whose collection is `a as b` -/
example : EachOpens (src "{#each a as b as c}") (Y true "{#each a as b as c}") 0 19 :=
  (each_ts_as (Es := exE) (ts := true) (i := 7) (e := 14) (k := 17) (j' := 18) (n := .mk (.asType 12) 7 13 [.mk .other 7 8 [], .mk .other 12 13 []])
    dk (parses dk rfl) (runOf dk) dk .here dk dk dk (runOf dk)).2.2
    (u := 1) (g := 18) (w := 18) (tagOf dk dk dk) dk dk (runOf dk) dk (runOf dk) dk

/-- notation.external.each-expression.hidden-suffix: `{#each a as {b=c}}` -/
example : EachOpens (src "{#each a as {b=c}}") (Y true "{#each a as {b=c}}") 0 18 :=
  (each_hidden_suffix (Es := exE) (ts := true) (i := 7) (p := 11) (k := 9) (E := .mk .other 7 8 []) (f := 8) dk rfl
    (asBefore_iff.mp dk) dk (parses dk rfl)).2.2
    (u := 1) (q := 12) (g := 17) (w := 17) (tagOf dk dk dk) dk dk (runOf dk) dk (runOf dk) dk (runOf dk) dk

/-! ## Patterns -/

/-- notation.external.pattern.identifier: `b c`, at a name -/
example : Y false "b c" .pattern 0 = some 1 ↔ Match grammar (src "b c") (Y false "b c") (.ref NT.Identifier) 0 [] (some (1, [])) :=
  (pattern_identifier (Es := exE) (ts := false) (valid dk) dk).1 (fun _ _ => .inl rfl) 1

/-- notation.external.pattern.destructuring: `{b:[c,,d=e]}` -/
example : Bind (exE .module false) (src "{b:[c,,d=e]}") .pattern 0 12 :=
  (pattern_destructuring (Es := exE) (ts := false) (X := exX (src "{b:[c,,d=e]}")) (.inl dk) fun _ _ => .inl rfl).mp dk

/-- notation.external.pattern.comments: `{/*}*/b/*}*/}` -/
example : Y false "{/*}*/b/*}*/}" .pattern 0 = some 13 := by
  have h := @(pattern_comments (S := src "{/*}*/b/*}*/}") (X := exX (src "{/*}*/b/*}*/}")) (Es := exE) (ts := false) (E := exE .module false)).2.2
  exact @h 0 6 7 12 _ _ dk (trivia (c := some 6) dk) dk dk dk dk
    (trivia (c := some 12) dk) dk dk (.inl rfl)

theorem context (h : (src s)[0]? = some 123 ∧ skipWsFrom (src s) (src s).size 1 = 1 ∧ (src s)[1]? = some 35 ∧
    litAt (src s) false kEach 1 = true ∧ skipWsFrom (src s) (src s).size 6 = 7 ∧ Y true s .eachBlockExpression 7 = some 9 ∧
    skipWsFrom (src s) (src s).size 9 = 9 ∧ litAt (src s) false [97, 115] 9 = true ∧ skipWsFrom (src s) (src s).size 11 = 12) :
    PatternPlace (src s) (Y true s) exD 0 12 :=
  .context (u := 1) (i := 9) (root _ _) (tagOf h.1 h.2.1 h.2.2.1) h.2.2.2.1
    ⟨7, 9, dk, runOf h.2.2.2.2.1, h.2.2.2.2.2.1, runOf h.2.2.2.2.2.2.1⟩ h.2.2.2.2.2.2.2.1 dk (runOf h.2.2.2.2.2.2.2.2)

/-- The end of bracket matching, computed (sec-bracket-matching). -/
theorem brackets {S : Array Nat} {k : Nat} (h : S[q]? = some 123 ∧ bracketScan S (S.size + 1) (q + 1) [.bracket 123] = (BracketEnd.closed k).result) :
    BracketAt S q (.closed k) := by
  obtain ⟨o', ho⟩ := Brackets.total S _ (q + 1) [.bracket 123] (Nat.le_refl _) (by simp) (by simp [isBracket])
  have h' := ho.scan (S.size + 1) (by omega)
  rw [h.2] at h'
  have : o' = .closed k := by cases o' <;> simp_all [BracketEnd.result]
  exact ⟨123, h.1, .inl rfl, this ▸ ho⟩

theorem no_bind (h : bindingPattern (exE .module true) (src s) 12 = none) : ∀ e, ¬ Bind (exE .module true) (src s) .pattern 12 e :=
  fun e h' => by rw [bindingPattern_iff.mpr h'] at h; cases h

/-- notation.external.pattern.error-invalid: `{#each a as {b c}}` -/
example : noteCode (src "{#each a as {b c}}") (Y true "{#each a as {b c}}") none (fun _ _ _ => []) exD = some "js_parse_error" :=
  pattern_invalid (Es := exE) (ts := true) (k := 16) (valid dk) (context dk) (.inl dk) (no_bind dk) (brackets dk) rfl

/-- notation.external.pattern.binding: `{#each a as {b:c.d}}` -/
example : noteCode (src "{#each a as {b:c.d}}") (Y true "{#each a as {b:c.d}}") none (fun _ _ _ => []) exD = some "js_parse_error" :=
  (pattern_binding (Es := exE) (ts := true) (k := 18) (p := 15) (valid dk) (context dk) (.inl dk)
    (.object dk (.prop (q := 13) dk dk dk (.named (a := 14) (c := 14) dk dk dk (.element (.here dk dk)))))
    (.member (q := 16) (d := 46) (fun e h => by
      obtain rfl : e = 16 := (Option.some.inj ((show leaf (src "{#each a as {b:c.d}}") nameAt 15 = some 16 by decide +kernel).symm.trans h)).symm
      decide +kernel) dk (.inl rfl)) (brackets dk) rfl).2

/-- notation.external.pattern.type-annotation: `{#each a as b:c}`, with and without TypeScript -/
example : Y true "{#each a as b:c}" .pattern 12 = some 15 ∧ Y false "{#each a as b:c}" .pattern 12 = some 13 :=
  ⟨(pattern_type_annotation (Es := exE) (ts := true) (e := 13) (v := 13) dk dk (runOf dk) dk).1 rfl dk 15
      (.type (m := .mk (.asType 14) 9 15 [.mk .other 9 10 [], .mk .other 14 15 []]) (k := 14) (ms := []) (f := 15) (r := 15) (.last (reads rfl) dk) rfl dk dk),
    (pattern_type_annotation (Es := exE) (ts := false) (e := 13) (v := 13) dk dk (runOf dk) dk).2 rfl⟩

/-- notation.external.pattern.type-annotation, before an initializer: `{@const b:c=d}` -/
example : Y true "{@const b:c=d}" .pattern 8 = some 11 :=
  (pattern_type_annotation (Es := exE) (ts := true) (e := 9) (v := 9) dk dk (runOf dk) dk).1 rfl dk 11
    (.initializer (m := .mk (.asType 10) 5 11 [.mk .other 5 6 [], .mk .other 10 11 []]) (ms := []) (b := 12) (b' := 11) (k := 10)
      (f := 11) (r := 11) (parses dk rfl) rfl dk (.last (reads rfl) dk) rfl dk dk)

end SvelteSyntax.Pkg00Front05.Examples
