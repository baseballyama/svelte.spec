/-
  Annex D.4 (SvelteSyntax), work package 00-front-04: the default codes of
  sec-grammar-notation-syntax-errors and of sec-identifier-syntax-errors, at every place of the grammar.

  "The code is determined by the construct being read where the source text stops being matchable":
  `StopsAt S X p` is that position, a statement about the paths of Match (`Pkg02Markup01.Fails`).
  A path that fails there is an error condition, with a code:

  - `ClauseCode`: a clause of a construct specifies the code (the rules that chapters 1 to 11 give);
  - `DefaultCode`: one of the defaults applies: `__` is required and missing, `Identifier` is
    required and missing, an external nonterminal of the ECMAScript parser failed, or a literal that
    was begun is not completed.

  `code_condition`: `firstCode` is always the code of an error condition at `p`, or `expected_token`
  when there is none: a required literal is all that is left. So where the source text has exactly
  one error condition (sec-grammar-notation-syntax-errors: "When a source text contains more than one error
  condition, the code reported is that of one of them"), that is the code (`code_only`). The
  theorems after it say what the conditions are: they follow from a place that Match reaches and the
  text there.
-/
import SvelteSyntax.Pkg00Front04
import SvelteSyntax.Pkg02Markup01Codes
import SvelteSyntax.Pkg09ControlFlow01Attr

namespace SvelteSyntax.Pkg00Front04

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.RowsFail SvelteSyntax.Pkg00Front01
open SvelteSyntax.Pkg09ControlFlow01 (blockCode tagWeak inCommentTag classifyBlk)
open SvelteSyntax.Pkg02Markup01 (Fails StopsAt Reaches FailsIn NoDeclError farthest_eq mem_fails_iff declCode_none)

variable {S : Array Nat} {X : Ext} {ts : Bool} {D : DeclOracle} {c : String} {p q : Nat}

/-! ## The error conditions -/

/-- **The code that the clause of a construct specifies** for a path that fails at `p`
    (sec-grammar-notation-syntax-errors): the rules for block tags, those for the continuation tags, and
    those of the other constructs. -/
inductive ClauseCode (S : Array Nat) (X : Ext) (ts : Bool) (p : Nat) (y : FailureL) : String → Prop
  | tag {c : String} : blockCode S X ts p y.fail = some c → ClauseCode S X ts p y c
  /-- a literal of a block tag, where no rule for block tags gives a code -/
  | tagLiteral {c : String} : blockCode S X ts p y.fail = none → tagWeak S p y.fail = some c → ClauseCode S X ts p y c
  | tagComment : inCommentTag S p y.fail = true → ClauseCode S X ts p y "js_parse_error"
  | continuation {c : String} : Int.contPrecedence S X p y.fail = some c → ClauseCode S X ts p y c
  | other {c : String} : (fixCont S p y.fail (specificCode S X p y.fail)).map (refineAuto S p y) = some c →
      ClauseCode S X ts p y c

/-- The first invocation of the nonterminal `k` around a failure began at `p`. -/
def BegunAt (x : Failure) (k p : Nat) : Prop := (x.stack.find? (·.1 == k)).map (·.2) = some p

/-- **The defaults of sec-grammar-notation-syntax-errors** for a path that fails at `p`. -/
inductive DefaultCode (S : Array Nat) (X : Ext) (ts : Bool) (p : Nat) (x : Failure) : String → Prop
  /-- notation.syntax-error.expected-whitespace: `__` begins at `p`, and no white space is there -/
  | whitespace : x.stack.head? = some (NT.RequiredWhiteSpace, p) → x.expected = .cls →
      DefaultCode S X ts p x "expected_whitespace"
  /-- notation.identifier.error-expected: `Identifier` begins at `p`, and `IdentifierStart` fails there -/
  | identifier : BegunAt x NT.Identifier p → BegunAt x NT.IdentifierStart p ∨
        x.expected = .cls ∧ x.stack.head?.map (·.1) ≠ some NT.RequiredWhiteSpace →
      DefaultCode S X ts p x "expected_identifier"
  /-- notation.syntax-error.js-parse-error, and the codes of sec-external-nonterminals: the ECMAScript
      parser rejects the text from `i` -/
  | external {e i} : x.expected = .ext e i → parserExternal e = true → DefaultCode S X ts p x (extCode S X ts e i)
  /-- notation.syntax-error.expected-token: a literal was begun before `p` and is not completed -/
  | token {cs k} : x.expected = .lit cs k → k ≠ 0 → p < S.size → DefaultCode S X ts p x "expected_token"

/-- The defaults are what `Errors.defaultCode` computes (sec-grammar-notation-syntax-errors). -/
theorem default_sound {x : Failure} (h : defaultCode S X ts p true x = some c) : DefaultCode S X ts p x c := by
  obtain ⟨ex, stk⟩ := x
  unfold defaultCode at h
  simp only at h
  split at h
  · rename_i h1
    cases h
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    exact .identifier h1.2 (.inl h1.1)
  · split at h
    · split at h
      · cases h; exact .external rfl ‹_›
      · cases h
    · rename_i k s hs
      split at h
      · rename_i hk
        split at h
        · rename_i hsp
          cases h
          simp only [beq_iff_eq] at hk hsp
          subst hk hsp
          exact .whitespace hs rfl
        · cases h
      · rename_i hk
        split at h
        · rename_i hi
          cases h
          have hb : BegunAt ⟨.cls, stk⟩ NT.Identifier p := by
            unfold BegunAt
            simp only
            cases hf : stk.find? (·.1 == NT.Identifier) with
            | none => rw [hf] at hi; cases hi
            | some f => rw [hf] at hi; simpa using hi
          refine .identifier hb (.inr ⟨rfl, ?_⟩)
          simp only [hs, Option.map_some, ne_eq, Option.some.injEq]
          simpa using hk
        · cases h
    · cases h
    · rename_i cs k
      split at h
      · cases h
      · rename_i hk
        cases h
        simp only [Bool.true_and, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or] at hk
        exact .token rfl hk.2 (by omega)
    · cases h

/-- Where a default applies, `Errors.defaultCode` gives a code. -/
theorem default_complete {x : Failure} (h : DefaultCode S X ts p x c) : defaultCode S X ts p true x ≠ none := by
  obtain ⟨ex, stk⟩ := x
  unfold defaultCode
  simp only
  split
  · simp
  · rename_i h1
    cases h with
    | whitespace h2 h3 => simp only at h2 h3; subst h3; rw [h2]; simp
    | identifier h2 h3 =>
      unfold BegunAt at h2 h3
      simp only at h2 h3
      simp only [Bool.and_eq_true, beq_iff_eq, not_and] at h1
      rcases h3 with h3 | ⟨rfl, h3⟩
      · exact absurd h2 (h1 h3)
      · cases stk with
        | nil => cases h2
        | cons f fs =>
          simp only [List.head?_cons]
          have hk : (f.1 == NT.RequiredWhiteSpace) = false := by
            simpa using h3
          rw [hk]
          cases hf : (f :: fs).find? (·.1 == NT.Identifier) with
          | none => rw [hf] at h2; cases h2
          | some g => rw [hf] at h2; simp only [Option.map_some, Option.some.injEq] at h2; simp [h2]
    | external h2 h3 =>
      simp only at h2; subst h2
      cases stk <;> simp [h3]
    | token h2 h3 h4 =>
      simp only at h2; subst h2
      cases stk <;> simp [h3] <;> omega

/-- What the defaults give for a literal that is not begun, where nothing else is decided: `expected_token`
    (notation.syntax-error.expected-token). -/
theorem weak_code {x : Failure} (h1 : defaultCode S X ts p true x = none) (h2 : defaultCode S X ts p false x = some c) :
    c = "expected_token" := by
  obtain ⟨ex, stk⟩ := x
  unfold defaultCode at h1 h2
  simp only at h1 h2
  generalize (Option.map (fun x => x.2) (stk.find? fun x => x.1 == NT.IdentifierStart) == some p &&
    Option.map (fun x => x.2) (stk.find? fun x => x.1 == NT.Identifier) == some p) = b at h1 h2
  cases b with
  | true => simp at h1
  | false =>
    simp only [Bool.false_eq_true, ite_false] at h1 h2
    cases ex with
    | ext e i => simp_all
    | lit cs k => simp only at h2; split at h2 <;> cases h2; rfl
    | cls => cases stk <;> simp only [List.head?_cons, List.head?_nil] at h1 h2 <;> first | cases h2 | (rw [h1] at h2; cases h2)
    | _ => cases stk <;> cases h2

/-- **An error condition of the source text at `p`** (sec-grammar-notation-syntax-errors): a path of Match
    fails at `p`, and the clause of the construct or a default gives the code `c`. -/
def Condition (S : Array Nat) (X : Ext) (ts : Bool) (p : Nat) (c : String) : Prop :=
  ∃ y, Fails S X p y ∧ (ClauseCode S X ts p y c ∨ DefaultCode S X ts p y.fail c)

/-- **The source text stops being matchable at `p`** (sec-grammar-notation-syntax-errors), outside a style sheet
    (whose codes sec-css-syntax-errors gives), and no declaration tag before it has an error
    (sec-externallexicaldeclaration). At the end of the source text, that the grammar does not match it
    is part of the statement; before the end it follows. -/
structure ErrorAt (S : Array Nat) (X : Ext) (D : DeclOracle) (p : Nat) : Prop where
  stops : StopsAt S X p
  rejected : p = S.size → ¬ ∃ Γ, Match grammar S X (.ref goal) 0 [] (some (S.size, Γ))
  noDecl : NoDeclError S X D
  noStyle : ∀ y, Fails S X p y → ∀ f ∈ y.fail.stack, f.1 ≠ NT.Css

/-- **An error condition from the reading of a tag** (sec-grammar-notation-syntax-errors,
    markup.error.unexpected-eof): `{` ... `}` is read whose literal is missing (`braceRule`), or a clause of chapter 02 gives
    the code (`Pkg02Markup01.rules`). -/
def TagCondition (S : Array Nat) (X : Ext) (p : Nat) (c : String) : Prop :=
  ∃ y, Fails S X p y ∧ (braceRule y.fail = some c ∨ ∃ r ∈ Pkg02Markup01.rules S X p, r y = some c)

theorem findSome_mem {α : Type} {f : α → Option String} {l : List α} (h : l.findSome? f = some c) : ∃ x ∈ l, f x = some c :=
  List.exists_of_findSome?_eq_some h

/-- **The code of a source text is that of one of its error conditions, or `expected_token`**
    (sec-grammar-notation-syntax-errors): `expected_token` is the code when no clause and no other default
    gives one, so that a required literal is what is absent. `TagCondition` can give the code too. -/
theorem code_condition (hX : ExtSound External.mayBeEmpty S X) (h : ErrorAt S X D p) :
    ∃ c, firstCode S X ts D = some c ∧
      (Condition S X ts p c ∨ TagCondition S X p c ∨ c = "expected_token" ∧ ∀ c', ¬ Condition S X ts p c') := by
  have hrej : ¬ ∃ Γ, Match grammar S X (.ref goal) 0 [] (some (S.size, Γ)) := by
    obtain ⟨⟨y, hy⟩, -⟩ := h.stops
    rcases Nat.lt_or_eq_of_le (hy.le hX) with hlt | he
    · exact Pkg02Markup01.rejected_of_stops h.stops hlt
    · exact h.rejected he
  have hpos := farthest_eq S X hX h.stops
  have hmem := mem_fails_iff S X hX h.stops
  have hdecl := declCode_none hX h.noDecl
  have hsome : firstCode S X ts D ≠ none := by
    exact fun hn => hrej ((firstCode_none_iff hX).mp hn)
  unfold firstCode at hsome ⊢
  generalize runL S X (fuel S.size) = R at hpos hmem hdecl hsome ⊢
  obtain ⟨r, fl⟩ := R
  simp only at hpos hmem hdecl hsome ⊢
  split at hsome
  · exact absurd rfl hsome
  rename_i ha
  simp only [ha, Bool.false_eq_true, ite_false]
  refine ⟨_, rfl, ?_⟩
  have hcss : cssEof S fl.toFarthest = none := by
    have : (fl.toFarthest.fails.any fun x => x.stack.any (·.1 == NT.Css)) = false := by
      rw [List.any_eq_false]
      intro x hx
      obtain ⟨y, hy, rfl⟩ : ∃ y ∈ fl.fails, y.fail = x := by simpa [FarthestL.toFarthest] using hx
      rw [List.any_eq_true]
      rintro ⟨f, hf, hf'⟩
      exact h.noStyle y ((hmem y).mp hy) f hf (by simpa using hf')
    unfold cssEof
    simp only [this, Bool.not_false, Bool.or_true, ite_true]
  have hp2 : fl.toFarthest.pos = p := hpos
  have cl : ∀ {y c}, y ∈ fl.fails → ClauseCode S X ts p y c → Condition S X ts p c :=
    fun hy hc => ⟨_, (hmem _).mp hy, .inl hc⟩
  have hD : classifyNote S X ts D fl = corrected S X fl (classifyBlk S X ts D fl) := by unfold classifyNote; rw [hdecl]
  rw [hD]
  suffices key : Condition S X ts p (classifyBlk S X ts D fl) ∨
      classifyBlk S X ts D fl = "expected_token" ∧ ∀ c', ¬ Condition S X ts p c' by
    unfold corrected
    split
    · exact key.imp_right .inr
    · split
      · rename_i c' hc'
        obtain ⟨y, hy, hc⟩ := findSome_mem hc'
        exact .inr (.inl ⟨y, (hmem y).mp hy, .inl hc⟩)
      · split
        · rename_i hend
          cases hm : Pkg02Markup01.markupCode S X fl.pos fl.fails with
          | none => simp only [Option.getD_none]; exact key.imp_right .inr
          | some c' =>
            unfold Pkg02Markup01.markupCode at hm
            obtain ⟨r, hr, hc'⟩ := findSome_mem hm
            obtain ⟨y, hy, hc⟩ := findSome_mem hc'
            rw [hpos] at hr
            exact .inr (.inl ⟨y, (hmem y).mp hy, .inr ⟨r, hr, hc⟩⟩)
        · exact key.imp_right .inr
  unfold classifyBlk
  simp only [hdecl, hpos]
  cases h1 : fl.fails.findSome? (fun x => blockCode S X ts p x.fail) with
  | some c => obtain ⟨y, hy, hc⟩ := findSome_mem h1; exact .inl (cl hy (.tag hc))
  | none =>
  simp only
  cases h2 : fl.fails.findSome? (fun x => tagWeak S p x.fail) with
  | some c => obtain ⟨y, hy, hc⟩ := findSome_mem h2; exact .inl (cl hy (.tagLiteral (List.findSome?_eq_none_iff.mp h1 y hy) hc))
  | none =>
  simp only
  cases h3 : fl.fails.any (fun x => inCommentTag S p x.fail) with
  | true => obtain ⟨y, hy, hc⟩ := List.any_eq_true.mp h3; exact .inl (cl hy (.tagComment hc))
  | false =>
  simp only [Bool.false_eq_true, ite_false]
  unfold Int.classifyInt
  simp only [hdecl, hcss, hpos]
  cases h4 : fl.fails.findSome? (fun x => Int.contPrecedence S X p x.fail) with
  | some c => obtain ⟨y, hy, hc⟩ := findSome_mem h4; exact .inl (cl hy (.continuation hc))
  | none =>
  simp only
  unfold Int.classifyRest
  simp only [hcss, hp2]
  cases h5 : fl.fails.findSome? (fun x => (fixCont S p x.fail (specificCode S X p x.fail)).map (refineAuto S p x)) with
  | some c => obtain ⟨y, hy, hc⟩ := findSome_mem h5; exact .inl (cl hy (.other hc))
  | none =>
  simp only
  have hfar : ∀ {x}, x ∈ fl.toFarthest.fails ↔ ∃ y ∈ fl.fails, y.fail = x := by
    intro x; simp [FarthestL.toFarthest]
  cases h6 : fl.toFarthest.fails.findSome? (defaultCode S X ts p true) with
  | some c =>
    obtain ⟨x, hx, hc⟩ := findSome_mem h6
    obtain ⟨y, hy, rfl⟩ := hfar.mp hx
    exact .inl ⟨y, (hmem y).mp hy, .inr (default_sound hc)⟩
  | none =>
  simp only
  have none_of : ∀ c', ¬ Condition S X ts p c' := by
    rintro c' ⟨y, hy, hc | hc⟩
    · have hy := (hmem y).mpr hy
      rw [List.findSome?_eq_none_iff] at h1 h2 h4 h5
      rw [List.any_eq_false] at h3
      cases hc with
      | tag hc => rw [h1 y hy] at hc; cases hc
      | tagLiteral _ hc => rw [h2 y hy] at hc; cases hc
      | tagComment hc => exact h3 y hy hc
      | continuation hc => rw [h4 y hy] at hc; cases hc
      | other hc => rw [h5 y hy] at hc; cases hc
    · rw [List.findSome?_eq_none_iff] at h6
      exact default_complete hc (h6 _ (hfar.mpr ⟨y, (hmem y).mpr hy, rfl⟩))
  refine .inr ⟨?_, none_of⟩
  cases h7 : fl.toFarthest.fails.findSome? (defaultCode S X ts p false) with
  | none => rfl
  | some c =>
    obtain ⟨x, hx, hc⟩ := findSome_mem h7
    obtain ⟨y, hy, rfl⟩ := hfar.mp hx
    simp only [Option.getD_some]
    have hn : defaultCode S X ts p true y.fail = none := by
      rw [List.findSome?_eq_none_iff] at h6; exact h6 _ hx
    exact weak_code hn hc

/-- **Where the source text has exactly one error condition, its code is the code**
    (sec-grammar-notation-syntax-errors). -/
theorem code_only (hX : ExtSound External.mayBeEmpty S X) (h : ErrorAt S X D p) (hc : Condition S X ts p c)
    (hu : ∀ c', Condition S X ts p c' ∨ TagCondition S X p c' → c' = c) : firstCode S X ts D = some c := by
  obtain ⟨c', h1, h2 | h2 | ⟨-, h2⟩⟩ := code_condition (ts := ts) hX h
  · rw [h1, hu c' (.inl h2)]
  · rw [h1, hu c' (.inr h2)]
  · exact absurd hc (h2 c)

/-! ## The conditions, from the places that Match reaches -/

/-- **notation.syntax-error.expected-token** (default): where the source text stops being matchable and there
    is no other error condition, so that what is absent is a literal terminal of the grammar, the code is
    `expected_token`, wherever that literal is. -/
theorem expected_token_default (hX : ExtSound External.mayBeEmpty S X) (h : ErrorAt S X D p)
    (hu : ∀ c', Condition S X ts p c' ∨ TagCondition S X p c' → c' = "expected_token") :
    firstCode S X ts D = some "expected_token" := by
  obtain ⟨c', h1, h2 | h2 | ⟨rfl, -⟩⟩ := code_condition (ts := ts) hX h
  · rw [h1, hu c' (.inl h2)]
  · rw [h1, hu c' (.inr h2)]
  · exact h1

/-- A literal that Match reaches at `q`, that begins there and is not completed (sec-match step 1): the error
    condition `expected_token` at the first code point that differs. -/
theorem token_condition {s : List (Nat × Nat)} {Δ : Env} {cs : List Nat} (h : Reaches S X s (.lit cs false) q Δ)
    (hs : inStyle s = false) (hl : litAt S false cs q = false) (h0 : litFailAt S cs false q ≠ 0)
    (hlt : q + litFailAt S cs false q < S.size) :
    Condition S X ts (q + litFailAt S cs false q) "expected_token" := by
  have ht := TermFail.lit (g := grammar) (S := S) (X := X) (stk := s) (Δ := Δ) (cps := cs) (ci := false) (q := q)
    (by simp [litStep, hl])
  have hk : litK S s cs false q = litFailAt S cs false q := by simp [litK, hs]
  rw [hk] at ht
  obtain ⟨L, hL⟩ := h.fails ht
  exact ⟨_, hL, .inr (.token rfl h0 hlt)⟩

/-- **notation.syntax-error.expected-whitespace** (default): `__` that Match reaches at `p`, where the next code
    point is not white space or the source text ends, is an error condition with the code
    `expected_whitespace`. -/
theorem whitespace_condition {s : List (Nat × Nat)} {Δ : Env} (h : Reaches S X s (.ref NT.RequiredWhiteSpace) p Δ)
    (hw : ¬ WsAt S p) : Condition S X ts p "expected_whitespace" := by
  have h1 := h.call Pkg09ControlFlow01.r1
  have h2 : Reaches S X ((1, p) :: s) (.cls false wsRanges) p Δ :=
    (h1.step (.plus .here)).first
  obtain ⟨L, hL⟩ := h2.fails (.cls (Pkg09ControlFlow01.clsStep_nws hw))
  exact ⟨_, hL, .inr (.whitespace rfl rfl)⟩

/-- **notation.identifier.error-expected** and **notation.identifier.error-reserved** (default):
    `Identifier` that Match reaches at `p` and that does not match is an error condition, with the code of
    `IdentCode`: `unexpected_reserved_word` where a template reserved word is, and
    `expected_identifier` where no `IdentifierStart` matches. -/
theorem identifier_condition {s : List (Nat × Nat)} {Δ : Env} (h : Reaches S X s (.ref NT.Identifier) p Δ)
    (hi : Pkg09ControlFlow01.IdentCode S X p Δ c) (hlt : c = "unexpected_reserved_word" → p < S.size) :
    Condition S X ts p c := by
  have h1 := h.call Pkg09ControlFlow01.r2
  cases hi with
  | reserved hr =>
    obtain ⟨⟨j, Γ'⟩, hm⟩ := hr
    obtain ⟨L, hL⟩ := h1.first.fails (.not hm)
    refine ⟨_, hL, .inl (.other ?_)⟩
    have hsp : specificCode S X p ⟨.notMatched, (NT.Identifier, p) :: s⟩ = some "unexpected_reserved_word" := by
      have := hlt rfl
      unfold specificCode
      simp [show ¬ S.size ≤ p by omega, show (Expected.notMatched == Expected.notMatched) = true from rfl]
    simp only [hsp]
    have hfix : fixCont S p ⟨.notMatched, (NT.Identifier, p) :: s⟩ (some "unexpected_reserved_word") =
        some "unexpected_reserved_word" := by
      unfold fixCont; split <;> simp
    rw [hfix]
    simp [refineAuto]
  | start hr hn =>
    have hnot : Match grammar S X (.not (.seq (.ref NT.IdentifierReservedWord) (.not (.ref NT.IdentifierPart)))) p Δ
        (some (p, Δ)) := by simpa using Match.not hr
    have h2 := ((h1.next hnot).first).call Pkg09ControlFlow01.r3
    have hu : X .unicodeIDStart p = none := by
      cases hx : X .unicodeIDStart p with
      | none => rfl
      | some e =>
        have hm : Match grammar S X (.ref NT.IdentifierStart) p Δ (some (e, Δ)) :=
          .ref (r := some (e, Δ)) Pkg09ControlFlow01.r3 (.choiceOk (by
            have := Pkg09ControlFlow01.ext_run (S := S) (X := X) (x := .unicodeIDStart) (i := p) (Γ := Δ)
            rwa [hx] at this))
        cases hn.det hm
    obtain ⟨L, hL⟩ := h2.left.fails (.ext hu)
    have hpos : (if parserExternal .unicodeIDStart = true then extFailPos S p else p) = p := by
      simp [parserExternal]
    rw [hpos] at hL
    exact ⟨_, hL, .inr (.identifier (by simp [BegunAt, NT.Identifier])
      (.inl (by simp [BegunAt])))⟩

/-- **notation.syntax-error.js-parse-error** and the codes of sec-external-nonterminals (default): an external
    nonterminal of the ECMAScript parser that Match reaches at `q` and that does not match is an error
    condition, at the first code point from `q` on that is not white space. -/
theorem external_condition {s : List (Nat × Nat)} {Δ : Env} {e : External} (h : Reaches S X s (.ext e) q Δ)
    (he : parserExternal e = true) (hx : X e q = none) :
    Condition S X ts (extFailPos S q) (extCode S X ts e q) := by
  obtain ⟨L, hL⟩ := h.fails (.ext hx)
  rw [ite_eq_left he] at hL
  exact ⟨_, hL, .inr (.external rfl he)⟩

/-- The external nonterminals with no code of their own: those of a script, an expression, the expression
    of an each block and a declaration (sec-external-nonterminals). -/
theorem js_code {e : External} (h1 : e ≠ .pattern) (h2 : e ≠ .snippetParameters) (q : Nat) :
    extCode S X ts e q = "js_parse_error" := by
  cases e <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2

/-- **notation.syntax-error.js-parse-error** (default), wherever the external nonterminal is: where Match
    reaches `@Program`, `@Expression` or `@EachBlockExpression` at `q` and the ECMAScript parser rejects
    the text there, and that is the only error condition, the code is `js_parse_error`. -/
theorem js_parse_error_default (hX : ExtSound External.mayBeEmpty S X) {s : List (Nat × Nat)} {Δ : Env} {e : External}
    (h : Reaches S X s (.ext e) q Δ) (he : e = .program ∨ e = .expression ∨ e = .eachBlockExpression)
    (hx : X e q = none) (hE : ErrorAt S X D (extFailPos S q))
    (hu : ∀ c', Condition S X ts (extFailPos S q) c' ∨ TagCondition S X (extFailPos S q) c' → c' = "js_parse_error") :
    firstCode S X ts D = some "js_parse_error" := by
  have hc := external_condition (ts := ts) h (by rcases he with rfl | rfl | rfl <;> rfl) hx
  rw [js_code (by rcases he with rfl | rfl | rfl <;> simp) (by rcases he with rfl | rfl | rfl <;> simp)] at hc
  exact code_only hX hE hc hu

/-- The expression is `Node` (sec-fragments). -/
def isNode : Expr → Bool
  | .ref k => k == 16
  | _ => false

/-- No production refers to `Component` outside lookaheads (sec-component-syntax), and only `Component` and the
    contents refer to `Node` (sec-fragments). -/
theorem node_parents : (List.range grammar.rules.size).all (fun k =>
    (grammar.rules[k]?).any (Pkg10TemplateTags02.avoids [6]) &&
    (k == 6 || contents.contains k || (grammar.rules[k]?).any fun b => !(Pkg02Markup01.subs b).any isNode)) = true := by
  decide +kernel

theorem no_component {e a : Expr} {i j : Nat} {Γ Δ : Env} {s : List (Nat × Nat)}
    (h : Chain grammar S X e i Γ s a j Δ) : Pkg10TemplateTags02.avoids [6] e = true → ∀ f ∈ s, f.1 ≠ 6 := by
  induction h with
  | here => exact fun _ => by simp
  | capture _ ih | opt _ ih | starIn _ ih | starNext _ _ ih => exact fun h => ih h
  | seqL _ ih | choiceL _ ih => exact fun h => ih (Bool.and_eq_true_iff.mp h).1
  | seqR _ _ ih | choiceR _ _ ih => exact fun h => ih (Bool.and_eq_true_iff.mp h).2
  | plus _ ih => exact fun h => ih (by simpa [Pkg10TemplateTags02.avoids] using h)
  | @call k b i Γ s t q Δ hk _ ih =>
    intro h
    have hn : k ≠ 6 := by simpa [Pkg10TemplateTags02.avoids] using h
    have hb := (List.all_eq_true.mp node_parents) k (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp hk).1)
    rw [hk] at hb
    simp only [Option.any_some, Bool.and_eq_true] at hb
    intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · exact ih hb.1 f hf
    · rw [List.mem_singleton.mp hf]; exact hn

/-- **What is around a node** (sec-fragments): the content of a construct, or the component root, so that a node is
    not inside a block tag, and no attribute value is around it. -/
theorem node_outside {s : List (Nat × Nat)} {i : Nat} {Δ : Env} (h : Reaches S X s (.ref NT.Node) i Δ) :
    Pkg09ControlFlow01.Outside s ∧ ∀ f ∈ s, f.1 ≠ NT.AttributeValueExpression := by
  obtain ⟨es, hr⟩ := id h
  obtain ⟨s', hs, hc⟩ := hr.toChain
  rw [List.append_nil] at hs
  subst hs
  have hc2 := h.call Pkg09ControlFlow01.r16
  obtain ⟨es2, hr2⟩ := hc2
  obtain ⟨s2, hs2, hc2⟩ := hr2.toChain
  rw [List.append_nil] at hs2
  subst hs2
  have hf := Pkg10TemplateTags02.outer_frames hc2 [] s i rfl
  refine ⟨?_, fun f hf' he => ?_⟩
  · intro f hread
    cases s with
    | nil => cases hread
    | cons g s₂ =>
      obtain ⟨k, j⟩ := g
      obtain ⟨b, hb, ht⟩ := h.shape
      have hk := (List.all_eq_true.mp node_parents) k (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp hb).1)
      rw [hb] at hk
      simp only [Option.any_some, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hk
      rcases hk.2 with (rfl | hk) | hk
      · -- the component root is not inside anything
        have hlast : ∃ l, (6, j) :: s₂ = l ++ [(6, 0)] ∧ ∀ f ∈ l, f.1 ≠ 6 := by
          generalize hg : (6, j) :: s₂ = l0 at hc
          cases hc with
          | @call _ b _ _ s t _ _ hk6 hc =>
            have h6 := (List.all_eq_true.mp node_parents) 6 (by decide +kernel)
            have hk6' : grammar.rules[6]? = some b := hk6
            rw [hk6'] at h6
            simp only [Option.any_some, Bool.and_eq_true] at h6
            exact ⟨s, rfl, no_component hc h6.1⟩
        obtain ⟨l, hl, hl6⟩ := hlast
        cases l with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at hl
          rw [hl.2] at hread
          unfold Pkg09ControlFlow01.readTag at hread
          rw [List.find?_cons_of_neg (by
            have h6 : (Pkg09ControlFlow01.blockTags.contains 6 || contents.contains 6) = false := by decide
            rw [h6]; simp)] at hread
          cases hread
        | cons g l => simp only [List.cons_append, List.cons.injEq] at hl; exact absurd rfl (hl.1 ▸ hl6 g List.mem_cons_self)
      · unfold Pkg09ControlFlow01.readTag at hread
        rw [List.find?_cons_of_pos (by simp only [hk, Bool.or_true])] at hread
        cases hread; exact hk
      · have : (Pkg02Markup01.subs b).any isNode = true := List.any_eq_true.mpr ⟨_, ht, rfl⟩
        rw [hk] at this; cases this
  · have := hf f hf'
    rw [he] at this
    revert this; decide

/-- **notation.syntax-error.expected-token**, the `-->` of a comment: where Match reaches a node that begins with
    `<!--`, a text follows and no `-->` does, the end of the source text is where it stops being
    matchable, and that is an error condition with the code `expected_token`. -/
theorem comment_condition (hX : ExtSound External.mayBeEmpty S X) {s : List (Nat × Nat)} {i : Nat} {Δ : Env}
    (h : Reaches S X s (.ref NT.Node) i Δ) (ho : hasAt S i "<!--" = true)
    (hc : ∀ k, i + 4 ≤ k → hasAt S k "-->" = false) (he : i + 4 < S.size) :
    StopsAt S X S.size ∧ Condition S X ts S.size "expected_token" := by
  have h60 : S[i]? = some 60 := by
    rw [Pkg09ControlFlow01.hasAt_litAt _ (by decide)] at ho
    exact (Pkg09ControlFlow01.litAt_cons.mp ho).1
  obtain ⟨L, hf⟩ := Pkg02Markup01.comment_fails (h.comment hX h60) ho hc
  refine ⟨Pkg02Markup01.stops_end hX hf, _, hf, .inl (.tag ?_)⟩
  obtain ⟨h1, h2⟩ := node_outside h
  have h3 : Pkg09ControlFlow01.Outside ((NT.Comment, i) :: (NT.Node, i) :: s) := (h1.push rfl).push rfl
  unfold blockCode
  rw [Pkg09ControlFlow01.outside_unknown h3]
  have h4 : Pkg09ControlFlow01.invalidPlacement S ⟨.lit [45, 45, 62] 0, (NT.Comment, i) :: (NT.Node, i) :: s⟩ = none := by
    unfold Pkg09ControlFlow01.invalidPlacement
    have : ((NT.Comment, i) :: (NT.Node, i) :: s).find? (fun f => f.1 == NT.AttributeValueExpression) = none := by
      rw [List.find?_eq_none]
      intro f hf
      simp only [List.mem_cons] at hf
      rcases hf with rfl | rfl | hf
      · simp [NT.Comment, NT.AttributeValueExpression]
      · simp [NT.Node, NT.AttributeValueExpression]
      · simpa using h2 f hf
    simp only [this]
  have h5 : Pkg09ControlFlow01.unclosed S S.size ⟨.lit [45, 45, 62] 0, (NT.Comment, i) :: (NT.Node, i) :: s⟩ = some "expected_token" := by
    unfold Pkg09ControlFlow01.unclosed Pkg09ControlFlow01.inComment
    simp [he]
  rw [h4, h5]; rfl

/-- **notation.syntax-error.expected-token**, the `-->` of a comment (`comment_condition`): when that is the only
    error condition, the code is `expected_token`. -/
theorem comment_code (hX : ExtSound External.mayBeEmpty S X) {s : List (Nat × Nat)} {i : Nat} {Δ : Env}
    (h : Reaches S X s (.ref NT.Node) i Δ) (ho : hasAt S i "<!--" = true)
    (hc : ∀ k, i + 4 ≤ k → hasAt S k "-->" = false) (he : i + 4 < S.size) (hE : ErrorAt S X D S.size)
    (hu : ∀ c', Condition S X ts S.size c' ∨ TagCondition S X S.size c' → c' = "expected_token") : firstCode S X ts D = some "expected_token" :=
  code_only hX hE (comment_condition hX h ho hc he).2 hu

end SvelteSyntax.Pkg00Front04
