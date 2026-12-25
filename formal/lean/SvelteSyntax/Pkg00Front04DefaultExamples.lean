/-
  Annex D.4 (SvelteSyntax), work package 00-front-04: the hypotheses of `Pkg00Front04Default.lean` hold for concrete
  source texts, and the theorems give their codes. The error conditions of a source text are computed
  from its run (`codesOf_complete`, `only_sound`), so that "exactly one error condition" (sec-grammar-notation-syntax-errors)
  is decided; `Reaches` is proved by following a path of Match (`Pkg02Markup01.walk_sound`).
-/
import SvelteSyntax.Pkg00Front04Default
import SvelteSyntax.Pkg02Markup01Examples

namespace SvelteSyntax.Pkg00Front04.DefaultExamples

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.RowsFail SvelteSyntax.Pkg00Front01
open SvelteSyntax.Pkg09ControlFlow01 (blockCode tagWeak inCommentTag)
open SvelteSyntax.Pkg02Markup01 (Fails StopsAt check check_sound src answers answers_sound noDecl reached matched runL_step mem_fails_iff)

variable {S : Array Nat} {X : Ext} {ts : Bool} {p : Nat} {c : String}

/-- The codes of the error conditions that a failure at `p` is (`ClauseCode`, `DefaultCode`). -/
def codesOf (S : Array Nat) (X : Ext) (ts : Bool) (p : Nat) (y : FailureL) : List String :=
  let x := y.fail
  let k1 := x.stack.head?
  let cls := x.expected == .cls
  [blockCode S X ts p x, if (blockCode S X ts p x).isNone then tagWeak S p x else none, if inCommentTag S p x then some "js_parse_error" else none,
    Int.contPrecedence S X p x, (fixCont S p x (specificCode S X p x)).map (refineAuto S p y),
    if k1 == some (NT.RequiredWhiteSpace, p) && cls then some "expected_whitespace" else none,
    if (x.stack.find? (·.1 == NT.Identifier)).map (·.2) == some p &&
        ((x.stack.find? (·.1 == NT.IdentifierStart)).map (·.2) == some p ||
          cls && k1.map (·.1) != some NT.RequiredWhiteSpace) then some "expected_identifier" else none,
    match x.expected with
    | .ext e i => if parserExternal e then some (extCode S X ts e i) else none
    | .lit _ k => if k ≠ 0 ∧ p < S.size then some "expected_token" else none
    | _ => none].filterMap id

theorem codesOf_complete {y : FailureL} (h : ClauseCode S X ts p y c ∨ DefaultCode S X ts p y.fail c) :
    c ∈ codesOf S X ts p y := by
  have hc : (Expected.cls == Expected.cls) = true := rfl
  unfold codesOf
  simp only [List.mem_filterMap, id, List.mem_cons, List.not_mem_nil, or_false]
  refine ⟨some c, ?_, rfl⟩
  rcases h with h | h
  · cases h with
    | tag h => exact .inl h.symm
    | tagLiteral h0 h => exact .inr (.inl (by simp [h0, h]))
    | tagComment h => exact .inr (.inr (.inl (by simp [h])))
    | continuation h => exact .inr (.inr (.inr (.inl h.symm)))
    | other h => exact .inr (.inr (.inr (.inr (.inl h.symm))))
  · cases h with
    | whitespace h1 h2 => exact .inr (.inr (.inr (.inr (.inr (.inl (by simp [h1, h2, hc]))))))
    | identifier h1 h2 =>
      refine .inr (.inr (.inr (.inr (.inr (.inr (.inl ?_))))))
      unfold BegunAt at h1 h2
      rw [h1]
      rcases h2 with h2 | ⟨h2, h3⟩
      · simp [h2]
      · have h3' : (y.fail.stack.head?.map (·.1) != some NT.RequiredWhiteSpace) = true := by simpa using h3
        simp only [h2, hc, h3']; simp
    | external h1 h2 => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (by simp [h1, h2])))))))
    | token h1 h2 h3 => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (by simp [h1, h2, h3])))))))

/-- The codes of `TagCondition` for a failure at `p`. -/
def tagCodesOf (S : Array Nat) (X : Ext) (p : Nat) (y : FailureL) : List String :=
  (braceRule y.fail :: (Pkg02Markup01.rules S X p).map (· y)).filterMap id

theorem tagCodesOf_complete {y : FailureL}
    (h : braceRule y.fail = some c ∨ ∃ r ∈ Pkg02Markup01.rules S X p, r y = some c) : c ∈ tagCodesOf S X p y := by
  unfold tagCodesOf
  simp only [List.mem_filterMap, id, List.mem_cons]
  refine ⟨some c, ?_, rfl⟩
  rcases h with h | ⟨r, h2, h3⟩
  · exact .inl h.symm
  · exact .inr (List.mem_map.mpr ⟨r, h2, h3⟩)

/-- Whether the source text stops at `p` and every error condition there has the code `c`. -/
def only (S : Array Nat) (X : Ext) (ts : Bool) (p : Nat) (c : String) : Bool :=
  check S X p 0 && (runL S X (fuel S.size)).2.fails.all fun y =>
    (y.fail.stack.all fun f => f.1 != NT.Css) && (codesOf S X ts p y ++ tagCodesOf S X p y).all (· == c)

/-- The hypotheses `ErrorAt` and "no other error condition", decided from the run. -/
theorem only_sound (hX : ExtSound External.mayBeEmpty S X) (h : only S X ts p c = true) :
    ErrorAt S X noDecl p ∧ ∀ c', Condition S X ts p c' ∨ TagCondition S X p c' → c' = c := by
  unfold only at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := check_sound hX h1
  have hm := mem_fails_iff S X hX h3
  refine ⟨⟨h3, h4.rejected, h4.noDecl, fun y hy f hf => ?_⟩, ?_⟩
  · have := h2 y ((hm y).mpr hy)
    rw [Bool.and_eq_true, List.all_eq_true] at this
    simpa using this.1 f hf
  · rintro c' (⟨y, hy, hc⟩ | ⟨y, hy, hc⟩)
    all_goals
      have := h2 y ((hm y).mpr hy)
      rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at this
    · simpa using this.2 c' (List.mem_append_left _ (codesOf_complete hc))
    · simpa using this.2 c' (List.mem_append_right _ (tagCodesOf_complete hc))

local macro "dk" : term => `(by decide +kernel)
set_option maxRecDepth 100000

/-- notation.syntax-error.expected-token, the `-->` of a comment: `<!--a` -/
example : firstCode (src "<!--a") (answers (src "<!--a") []) false noDecl = some "expected_token" := by
  have hX := answers_sound (src "<!--a") []
  obtain ⟨h1, h2⟩ := only_sound (ts := false) (c := "expected_token") hX (p := 5) dk
  refine comment_code hX (s := [(6, 0)]) (i := 0) (Δ := []) (reached "ddooo" dk) dk (fun k hk => ?_) dk h1 h2
  cases hh : hasAt (src "<!--a") k "-->" with
  | false => rfl
  | true =>
    rw [Pkg02Markup01.hasAt_eq] at hh
    have := Pkg02Markup01.text_bound (c := 45) (cps := [45, 62]) hh
    have : (src "<!--a").size = 5 := dk
    simp only [List.length_cons, List.length_nil] at *
    omega

/-- notation.syntax-error.expected-token, where the only thing absent is a literal: `<p "` -/
example : firstCode (src "<p \"") (answers (src "<p \"") []) false noDecl = some "expected_token" := by
  have hX := answers_sound (src "<p \"") []
  obtain ⟨h1, h2⟩ := only_sound (ts := false) (c := "expected_token") hX (p := 3) dk
  exact expected_token_default hX h1 h2

/-- notation.syntax-error.js-parse-error, an expression tag: `{1}` -/
example : firstCode (src "{1}") (answers (src "{1}") []) false noDecl = some "js_parse_error" := by
  have hX := answers_sound (src "{1}") []
  obtain ⟨h1, h2⟩ := only_sound (ts := false) (c := "js_parse_error") hX (p := 1) dk
  exact js_parse_error_default hX (e := .expression) (q := 1) (Δ := []) (s := [(19, 0), (16, 0), (6, 0)])
    (reached "ddooodooooodoood" dk) (.inr (.inl rfl)) dk h1 h2

/-- notation.syntax-error.js-parse-error, `@Program`: `<script>#</script>` -/
example : firstCode (src "<script>#</script>") (answers (src "<script>#</script>") []) false noDecl = some "js_parse_error" := by
  have hX := answers_sound (src "<script>#</script>") []
  obtain ⟨h1, h2⟩ := only_sound (ts := false) (c := "js_parse_error") hX (p := 8) dk
  exact js_parse_error_default hX (e := .program) (q := 8) (Δ := []) (s := [(9, 0), (6, 0)])
    (reached "ddddoooood" dk) (.inl rfl) dk h1 h2

/-- notation.syntax-error.expected-whitespace and notation.identifier.error-expected, from the places that Match
    reaches: `{#if}` and `{#snippet 1}` -/
example : firstCode (src "{#if}") (answers (src "{#if}") []) false noDecl = some "expected_whitespace" := by
  have hX := answers_sound (src "{#if}") []
  obtain ⟨h1, h2⟩ := only_sound (ts := false) (c := "expected_whitespace") hX (p := 4) dk
  exact code_only hX h1 (whitespace_condition (s := [(66, 0), (65, 0), (16, 0), (6, 0)]) (Δ := [])
    (reached "ddooodoooddddoood" dk) (by rw [Pkg02Markup01.wsAt_iff]; exact dk)) h2

example : firstCode (src "{#snippet 1}") (answers (src "{#snippet 1}") []) false noDecl = some "expected_identifier" := by
  have hX := answers_sound (src "{#snippet 1}") []
  obtain ⟨h1, h2⟩ := only_sound (ts := false) (c := "expected_identifier") hX (p := 10) dk
  exact code_only hX h1 (identifier_condition (s := [(87, 0), (65, 0), (16, 0), (6, 0)]) (Δ := [])
    (reached "ddooodoooddoooodooood" dk) (.start (matched dk) (matched dk)) (by simp)) h2

end SvelteSyntax.Pkg00Front04.DefaultExamples
