/-
  Annex D.5 (SvelteStatic), work package 00-front-08: the codes of the syntax errors
  (sec-grammar-notation-syntax-errors, conformance.diag.code-form, conformance.compiler.error-code).

  `syntaxErrorInt` (SvelteSyntax/SyntaxIntErrors.lean) chooses the code of a source text that the
  grammar does not match with functions whose result type is `String`, so nothing in its type says
  which strings it gives. `syntaxErrorInt_mem` proves that the code is always one of
  `syntaxCodes`, for every source text and every answer of the external nonterminals and of the
  ECMAScript parser.
-/
import SvelteSyntax.SyntaxIntErrors

namespace SvelteStatic.Pkg00Front08

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.Int

/-- The codes that a syntax error of a component can have (sec-grammar-notation-syntax-errors and the
    "syntax errors" clauses of the constructs). -/
def syntaxCodes : List String :=
  ["attribute_empty_shorthand", "block_duplicate_clause", "block_invalid_continuation_placement",
   "block_invalid_elseif", "block_invalid_placement", "block_unclosed", "block_unexpected_close",
   "css_empty_declaration", "css_expected_identifier", "css_selector_invalid",
   "declaration_tag_invalid_type", "element_invalid_closing_tag",
   "element_invalid_closing_tag_autoclosed", "element_unclosed", "expected_attribute_value",
   "expected_block_type", "expected_identifier", "expected_pattern", "expected_tag",
   "expected_token", "expected_whitespace", "js_parse_error", "tag_invalid_name",
   "tag_invalid_placement", "unexpected_eof", "unexpected_reserved_word",
   "unterminated_string_constant", "void_element_invalid_content"]

/-- An optional code is one of `syntaxCodes`. -/
def Known (o : Option String) : Prop := ∀ c, o = some c → c ∈ syntaxCodes

theorem Known.none : Known none := by rintro _ ⟨⟩
theorem Known.some {c : String} (h : c ∈ syntaxCodes) : Known (some c) := by rintro _ ⟨⟩; exact h

theorem Known.ite {p : Prop} [Decidable p] {a b : Option String} (ha : Known a) (hb : Known b) :
    Known (if p then a else b) := by split <;> assumption

theorem Known.findSome {α : Type} {f : α → Option String} (h : ∀ a, Known (f a)) (l : List α) :
    Known (l.findSome? f) := by
  intro c hc
  obtain ⟨a, _, ha⟩ := List.exists_of_findSome?_eq_some hc
  exact h a c ha

theorem Known.bind {α : Type} {o : Option α} {f : α → Option String} (h : ∀ a, Known (f a)) :
    Known (o >>= f) := by
  cases o with
  | none => exact Known.none
  | some a => exact h a

/-- Closes a goal `Known e` for an `e` made of conditionals, matches and literals. -/
macro "known" : tactic => `(tactic| (repeat' first
  | exact Known.none
  | exact Known.some (by decide)
  | assumption
  | refine Known.ite ?_ ?_
  | refine Known.bind (fun _ => ?_)
  | split))

/-- The codes of bracket matching (sec-bracket-matching). -/
theorem bracketScan_known (S : Array Nat) : ∀ (n i : Nat) (st : List BracketFrame) (c : String),
    bracketScan S n i st = .fail c → c ∈ syntaxCodes := by
  intro n
  induction n with
  | zero =>
    intro i st c h
    rw [bracketScan] at h
    cases h; decide
  | succ n ih =>
    intro i st c h
    cases st with
    | nil => rw [bracketScan] at h; cases h; simp
    | cons top rest =>
      cases top <;>
        (unfold bracketScan at h
         dsimp only at h
         repeat' first
           | exact ih _ _ _ h
           | (cases h; done)
           | (cases h; decide)
           | split at h)

theorem tagCode_known (S : Array Nat) (p : Nat) (x : Failure) : Known (tagCode S p x) := by
  unfold tagCode; dsimp only; known

theorem specificCode_known (S : Array Nat) (X : Ext) (p : Nat) (x : Failure) :
    Known (specificCode S X p x) := by
  have ht := tagCode_known S p x
  unfold specificCode; dsimp only
  known

theorem cssEof_known (S : Array Nat) (f : Farthest) : Known (cssEof S f) := by
  unfold cssEof; dsimp only; known

theorem elseRest_known (S : Array Nat) (w : Nat) : Known (elseRest S w) := by
  unfold elseRest; dsimp only; known

theorem ifCont_known (S : Array Nat) (u : Nat) (a : Bool) : Known (ifContinuationCode S u a) := by
  have := elseRest_known S (u + 5)
  unfold ifContinuationCode; known

theorem eachCont_known (S : Array Nat) (u : Nat) (a : Bool) : Known (eachContinuationCode S u a) := by
  unfold eachContinuationCode; known

theorem awaitCont_known (S : Array Nat) (u : Nat) (a b : Bool) :
    Known (awaitContinuationCode S u a b) := by
  unfold awaitContinuationCode; known

theorem fixCont_known (S : Array Nat) (p : Nat) (x : Failure) {c : Option String} (h : Known c) :
    Known (fixCont S p x c) := by
  unfold fixCont
  split
  · rename_i u k fr _
    have h1 := ifCont_known S u false
    have h2 := eachCont_known S u false
    known
  · exact h

theorem refineAuto_known (S : Array Nat) (p : Nat) (x : FailureL) {c : Option String} (h : Known c) :
    Known (c.map (refineAuto S p x)) := by
  cases c with
  | none => exact Known.none
  | some c =>
    refine Known.some ?_
    unfold refineAuto
    repeat' first | exact h c rfl | decide | split

theorem contPrecedence_known (S : Array Nat) (X : Ext) (p : Nat) (x : Failure) :
    Known (contPrecedence S X p x) := by
  unfold contPrecedence
  repeat' first
    | exact Known.none
    | exact eachCont_known _ _ _
    | exact awaitCont_known _ _ _ _
    | split

theorem extCode_mem (S : Array Nat) (X : Ext) (ts : Bool) (x : External) (i : Nat) :
    extCode S X ts x i ∈ syntaxCodes := by
  unfold extCode
  dsimp only
  split
  · split
    · repeat' first | decide | split
    · split
      · decide
      · split
        · exact bracketScan_known _ _ _ _ _ ‹_›
        · decide
  · split
    · rename_i code h
      split at h
      · split at h
        · cases h
        · exact bracketScan_known _ _ _ _ _ h
      · cases h
    · repeat' first | decide | split
  · decide

theorem defaultCode_known (S : Array Nat) (X : Ext) (ts : Bool) (p : Nat) (strong : Bool)
    (x : Failure) : Known (defaultCode S X ts p strong x) := by
  unfold defaultCode; dsimp only
  repeat' first
    | exact Known.none
    | exact Known.some (extCode_mem ..)
    | exact Known.some (by decide)
    | refine Known.ite ?_ ?_
    | split

theorem declCodeInt_known (S : Array Nat) (X : Ext) (D : DeclOracle) (l : List Nat) :
    Known (declCodeInt S X D l) := by
  refine Known.findSome (fun i => ?_) l
  unfold declFailCodeInt
  repeat' first
    | exact Known.none
    | exact Known.some (by decide)
    | (refine Known.some ?_)
    | decide
    | split

theorem classifyRest_mem (S : Array Nat) (X : Ext) (ts : Bool) (fl : FarthestL) :
    classifyRest S X ts fl ∈ syntaxCodes := by
  unfold classifyRest; dsimp only
  split
  · exact cssEof_known _ _ _ ‹_›
  · split
    · exact Known.findSome (fun x => refineAuto_known _ _ _
        (fixCont_known _ _ _ (specificCode_known _ _ _ _))) _ _ ‹_›
    · split
      · exact Known.findSome (fun x => defaultCode_known _ _ _ _ _ x) _ _ ‹_›
      · cases h : List.findSome? (defaultCode S X ts fl.toFarthest.pos false) fl.toFarthest.fails with
        | none => decide
        | some c => exact Known.findSome (fun x => defaultCode_known _ _ _ _ _ x) _ _ h

theorem classifyInt_mem (S : Array Nat) (X : Ext) (ts : Bool) (D : DeclOracle) (fl : FarthestL) :
    classifyInt S X ts D fl ∈ syntaxCodes := by
  unfold classifyInt
  split
  · exact declCodeInt_known _ _ _ _ _ ‹_›
  · split
    · exact cssEof_known _ _ _ ‹_›
    · split
      · exact Known.findSome (fun x => contPrecedence_known _ _ _ _) _ _ ‹_›
      · exact classifyRest_mem ..

theorem tsRetry_mem (S : Array Nat) (X : Ext) (XTs : Option Ext) (n : Nat) {c : String}
    (h : c ∈ syntaxCodes) : tsRetry S X XTs n c ∈ syntaxCodes := by
  unfold tsRetry
  repeat' first | exact h | decide | split

theorem syntaxErrorIntWith_mem (n : Nat) (S : Array Nat) (X : Ext) (XTs : Option Ext)
    (D : DeclOracle) (e : SyntaxError) (h : syntaxErrorIntWith n S X XTs D = some e) :
    e.code ∈ syntaxCodes := by
  unfold syntaxErrorIntWith at h
  dsimp only at h
  split at h
  · cases h
  · rw [← Option.some.inj h]
    exact tsRetry_mem _ _ _ _ (classifyInt_mem _ _ _ _ _)

/-- **The code of every syntax error is one of `syntaxCodes`** (sec-grammar-notation-syntax-errors,
    conformance.diag.code-form, conformance.compiler.error-code), for every source text `S` and all
    answers of the external nonterminals (`X`, `XTs`) and of the ECMAScript parser (`D`). -/
theorem syntaxErrorInt_mem (S : Array Nat) (X : Ext) (XTs : Option Ext) (D : DeclOracle)
    (e : SyntaxError) (h : syntaxErrorInt S X XTs D = some e) : e.code ∈ syntaxCodes :=
  syntaxErrorIntWith_mem _ S X XTs D e h

end SvelteStatic.Pkg00Front08
