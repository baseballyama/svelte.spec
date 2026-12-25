/-
  Annex D.4 (SvelteSyntax), work package 10-template-tags-01: the declaration tag (decl.syntax), the
  tags that are not declaration tags but expression tags (decl.syntax.not-declaration), and the
  type parameters and type annotations of a snippet block with [TS] true
  (snippet.syntax.type-parameters).
-/
import SvelteSyntax.Pkg10TemplateTags01Externals

namespace SvelteSyntax.Pkg10TemplateTags01

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Pkg00Front01

section
variable {S : Array Nat} {X : Ext} {Γ Γ' : Env} {P : Parser}

/-! ## The declaration tag -/

/-- The form of a declaration tag in the grammar (sec-declaration-tag-syntax). -/
def declParts : List Part := [.text "{", .ws, .ext .lexicalDeclaration, .ws, .text "}"]

/-- **The text from `i` to `j` is a declaration tag** (sec-declaration-tag-syntax,
    sec-externallexicaldeclaration): `{`, white space, a statement from `k` to `d` that begins with
    the word `let`, `const` or `type` and that the ECMAScript parser reads as a `let` or `const`
    declaration, white space and `}`. -/
def DeclTagAt (S : Array Nat) (X : Ext) (P : Parser) (i k d j : Nat) : Prop :=
  S[i]? = some 123 ∧ WsRun S (i + 1) k ∧
    (WordAt S X k "let" ∨ WordAt S X k "const" ∨ WordAt S X k "type") ∧
    P.statement k = .declaration d ∧ k < d ∧ d ≤ S.size ∧
    ∃ e, WsRun S d e ∧ S[e]? = some 125 ∧ j = e + 1

theorem text_brace (i : Nat) : TextAt S i "{" ↔ S[i]? = some 123 := by
  constructor
  · intro h; exact h.head (by decide)
  · intro h k hk
    have : k = 0 := by
      have : (cps "{").length = 1 := by decide
      omega
    subst this; exact h

theorem text_close (i : Nat) : TextAt S i "}" ↔ S[i]? = some 125 := by
  constructor
  · intro h; exact h.head (by decide)
  · intro h k hk
    have : k = 0 := by
      have : (cps "}").length = 1 := by decide
      omega
    subst this; exact h

/-- **The texts that `DeclarationTag` matches** (decl.syntax, sec-externallexicaldeclaration): with
    `@LexicalDeclaration` answered by its algorithm from the results of the ECMAScript parser. -/
theorem decl_iff (hD : DeclarationsBy S X P) (i j : Nat) (F : Forest) :
    MatchT grammar S X (.ref NT.DeclarationTag) i Γ (some (j, Γ', F)) ↔
      Γ' = Γ ∧ ∃ k d, DeclTagAt S X P i k d j ∧
        F = [.node NT.DeclarationTag i j [.ext .lexicalDeclaration k d]] := by
  rw [production_iff (ps := declParts) (by decide +kernel) (by decide +kernel)]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨F₀, ⟨a, _, _, ⟨h1, rfl, rfl⟩, ⟨k, _, _, ⟨h2, rfl⟩, ⟨d, _, _, ⟨h3, rfl⟩, ⟨e, _, _, ⟨h4, rfl⟩,
      ⟨m, _, _, ⟨h5, rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    rw [hD, externalLexicalDeclaration_iff] at h3
    exact ⟨k, d, ⟨(text_brace i).mp h1, h2, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2, e, h4,
      (text_close e).mp h5, rfl⟩, rfl⟩
  · rintro ⟨k, d, ⟨h1, h2, h3, h4, h5, h6, e, h7, h8, rfl⟩, rfl⟩
    have hx : X .lexicalDeclaration k = some d := by
      rw [hD, externalLexicalDeclaration_iff]; exact ⟨h3, h4, h5, h6⟩
    exact ⟨_, ⟨i + 1, [], _, ⟨(text_brace i).mpr h1, rfl, rfl⟩, ⟨k, [], _, ⟨h2, rfl⟩,
      ⟨d, _, [], ⟨hx, rfl⟩, ⟨e, [], [], ⟨h7, rfl⟩, ⟨e + 1, [], [], ⟨(text_close e).mpr h8, rfl, rfl⟩,
        ⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩

/-- The first code point of a word (sec-externallexicaldeclaration step 2). -/
theorem word_head {k : Nat}
    (h : WordAt S X k "let" ∨ WordAt S X k "const" ∨ WordAt S X k "type") :
    S[k]? = some 108 ∨ S[k]? = some 99 ∨ S[k]? = some 116 := by
  rcases h with h | h | h
  · exact .inl (h.1.head (by decide))
  · exact .inr (.inl (h.1.head (by decide)))
  · exact .inr (.inr (h.1.head (by decide)))

/-- Where `@` does not stand after `{` and white space, the special tags with a name fail
    (sec-special-tags-syntax). -/
theorem no_named {i k : Nat} (hi : S[i]? = some 123) (hk : WsRun S (i + 1) k)
    (hk64 : S[k]? ≠ some 64) (r : Option (Nat × Env × Forest))
    (h : MatchT grammar S X (.ref NT.DeclarationTag) i Γ r) :
    MatchT grammar S X (.choice (.ref NT.HtmlTag)
      (.choice (.ref NT.RenderTag) (.choice (.ref NT.ConstTag) (.choice (.ref NT.DebugTag)
        (.ref NT.DeclarationTag))))) i Γ r := by
  have hf := named_fails (X := X) (Γ := Γ) hi hk
  have hs : ∀ s, (cps s)[0]? = some 64 → ¬ TextAt S k s := by
    intro s h0 ht
    obtain ⟨hl, h0⟩ := List.getElem?_eq_some_iff.mp h0
    exact hk64 (by rw [ht.head hl, h0])
  exact .choiceNext (toT_none (hf.1 (hs _ (by decide)))) (.choiceNext (toT_none (hf.2.1 (hs _ (by decide))))
    (.choiceNext (toT_none (hf.2.2.1 (hs _ (by decide)))) (.choiceNext (toT_none (hf.2.2.2 (hs _ (by decide)))) h)))

/-- **Every declaration tag is accepted** (decl.syntax): where a text is a declaration tag, the
    component is read through it, as a declaration tag, not as an expression tag. With `decl_iff`,
    these are all the texts that `DeclarationTag` matches. -/
theorem decl_accepted (hD : DeclarationsBy S X P) {i k d j : Nat} (h : DeclTagAt S X P i k d j)
    (Γ : Env) : Reads S X Γ i j [.node NT.SpecialTag i j
      [.node NT.DeclarationTag i j [.ext .lexicalDeclaration k d]]] := by
  have hw := word_head h.2.2.1
  refine special_reads h.1 h.2.1 (by rcases hw with hw | hw | hw <;> rw [hw] <;> decide)
    (special_ref (no_named h.1 h.2.1 (by rcases hw with hw | hw | hw <;> rw [hw] <;> decide) _
      ((decl_iff hD _ _ _).mpr ⟨rfl, k, d, h, rfl⟩)))

/-! ## The expression tag -/

/-- The code points that begin no expression tag (markup.expression-tag.reserved-start,
    sec-expression-tag-syntax): `#`, `:` and `@`, and `/` that begins no comment. A tag with one of
    them is a block tag or a special tag with a name, or is rejected. -/
def Reserved (S : Array Nat) (k : Nat) : Prop :=
  S[k]? = some 35 ∨ S[k]? = some 58 ∨ S[k]? = some 64 ∨
    (S[k]? = some 47 ∧ S[k + 1]? ≠ some 47 ∧ S[k + 1]? ≠ some 42)

/-- **The text from `i` to `j` is an expression tag** whose content begins at `k`
    (sec-expression-tag-syntax). -/
def ExprTagAt (S : Array Nat) (X : Ext) (i k c j : Nat) : Prop :=
  S[i]? = some 123 ∧ WsRun S (i + 1) k ∧ ¬ Reserved S k ∧ X .expression k = some c ∧
    ∃ e, WsRun S c e ∧ S[e]? = some 125 ∧ j = e + 1

theorem lit1 {c i : Nat} (Γ : Env) : Match grammar S X (.lit [c] false) i Γ
    (if S[i]? = some c then some (i + 1, Γ) else none) := by
  have h := Match.lit (g := grammar) (S := S) (X := X) (cps := [c]) (ci := false) (i := i) (Γ := Γ)
  by_cases hc : S[i]? = some c
  · have : litStep S [c] false i = some (i + 1) := by simp [litStep, litAt, hc]
    simpa [this, hc] using h
  · have : litStep S [c] false i = none := by
      unfold litStep litAt
      cases hs : S[i]? with
      | none => simp
      | some d =>
        have : d ≠ c := fun e => hc (by rw [hs, e])
        simp [this]
    simpa [this, hc] using h

/-- `ExpressionTagReservedStart` matches exactly where a reserved start stands
    (markup.expression-tag.reserved-start). -/
theorem reserved_match (k : Nat) (Γ : Env) :
    (Reserved S k → ∃ p, Match grammar S X (.ref NT.ExpressionTagReservedStart) k Γ (some p)) ∧
    (¬ Reserved S k → Match grammar S X (.ref NT.ExpressionTagReservedStart) k Γ none) := by
  have hb : grammar.rules[NT.ExpressionTagReservedStart]? = some (.choice (.lit [35] false)
      (.choice (.lit [58] false) (.choice (.lit [64] false) (.seq (.lit [47] false)
        (.not (.choice (.lit [47] false) (.lit [42] false))))))) := by decide +kernel
  have h35 := lit1 (S := S) (X := X) (c := 35) (i := k) Γ
  have h58 := lit1 (S := S) (X := X) (c := 58) (i := k) Γ
  have h64 := lit1 (S := S) (X := X) (c := 64) (i := k) Γ
  have h47 := lit1 (S := S) (X := X) (c := 47) (i := k) Γ
  have h47' := lit1 (S := S) (X := X) (c := 47) (i := k + 1) Γ
  have h42' := lit1 (S := S) (X := X) (c := 42) (i := k + 1) Γ
  by_cases c1 : S[k]? = some 35
  · simp only [c1, ite_true] at h35
    exact ⟨fun _ => ⟨_, .ref hb (.choiceOk h35)⟩, fun h => absurd (.inl c1) h⟩
  by_cases c2 : S[k]? = some 58
  · simp only [c2, ite_true] at h35 h58
    exact ⟨fun _ => ⟨_, .ref hb (.choiceNext h35 (.choiceOk h58))⟩, fun h => absurd (.inr (.inl c2)) h⟩
  by_cases c3 : S[k]? = some 64
  · simp only [c3, ite_true] at h35 h58 h64
    exact ⟨fun _ => ⟨_, .ref hb (.choiceNext h35 (.choiceNext h58 (.choiceOk h64)))⟩,
      fun h => absurd (.inr (.inr (.inl c3))) h⟩
  simp only [c1, c2, c3, ite_false] at h35 h58 h64
  by_cases c4 : S[k]? = some 47
  · simp only [c4, ite_true] at h47
    by_cases c5 : S[k + 1]? = some 47
    · simp only [c5, ite_true] at h47'
      refine ⟨fun h => ?_, fun _ => Match.ref (r := none) hb (.choiceNext h35 (.choiceNext h58
        (.choiceNext h64 (.seqOk h47 (Match.not (.choiceOk h47'))))))⟩
      rcases h with h | h | h | h
      · exact absurd h c1
      · exact absurd h c2
      · exact absurd h c3
      · exact absurd c5 h.2.1
    by_cases c6 : S[k + 1]? = some 42
    · simp only [c6, ite_true] at h47' h42'
      refine ⟨fun h => ?_, fun _ => Match.ref (r := none) hb (.choiceNext h35 (.choiceNext h58
        (.choiceNext h64 (.seqOk h47 (Match.not (.choiceNext h47' h42'))))))⟩
      rcases h with h | h | h | h
      · exact absurd h c1
      · exact absurd h c2
      · exact absurd h c3
      · exact absurd c6 h.2.2
    simp only [c5, c6, ite_false] at h47' h42'
    exact ⟨fun _ => ⟨_, .ref hb (.choiceNext h35 (.choiceNext h58 (.choiceNext h64
      (.seqOk h47 (Match.not (r := none) (.choiceNext h47' h42'))))))⟩,
      fun h => absurd (.inr (.inr (.inr ⟨c4, c5, c6⟩))) h⟩
  · simp only [c4, ite_false] at h47
    refine ⟨fun h => ?_, fun _ => Match.ref (r := none) hb (.choiceNext h35 (.choiceNext h58
      (.choiceNext h64 (.seqFail h47))))⟩
    rcases h with h | h | h | h
    · exact absurd h c1
    · exact absurd h c2
    · exact absurd h c3
    · exact absurd h.1 c4

/-- **The texts that `ExpressionTag` matches** (sec-expression-tag-syntax,
    decl.syntax.not-declaration). -/
theorem expr_iff (i j : Nat) (F : Forest) :
    MatchT grammar S X (.ref NT.ExpressionTag) i Γ (some (j, Γ', F)) ↔
      Γ' = Γ ∧ ∃ k c, ExprTagAt S X i k c j ∧
        F = [.node NT.ExpressionTag i j [.ext .expression k c]] := by
  have hrule : grammar.rules[NT.ExpressionTag]? = some (.seq (Part.text "{").expr (.seq Part.ws.expr
      (.seq (.not (.ref NT.ExpressionTagReservedStart))
        (seqOf [.ext .expression, .ws, .text "}"])))) := by decide +kernel
  rw [ref_iff hrule (by decide +kernel)]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨Γ₁, F₀, h, rfl⟩
    obtain ⟨a, _, _, _, h1, k1, rfl⟩ := seq_iff.mp h
    obtain ⟨e1, h1', rfl, rfl⟩ := (part_iff _ _ _ _).mp h1
    rw [e1] at k1
    clear h e1
    obtain ⟨k, _, _, _, h2, k2, rfl⟩ := seq_iff.mp k1
    obtain ⟨e2, h2', rfl⟩ := (part_iff _ _ _ _).mp h2
    rw [e2] at k2
    clear k1 e2
    obtain ⟨k', Γ₂, _, _, h3, k3, rfl⟩ := seq_iff.mp k2
    have hres := reserved_match (S := S) (X := X) k Γ
    have h3' := h3.toMatch
    have hnr : ¬ Reserved S k := by
      intro hr
      obtain ⟨p, hp⟩ := hres.1 hr
      have := (Match.not hp).det h3'
      simp [strip] at this
    have heq := (toT_none (hres.2 hnr) |> MatchT.not).det h3
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    obtain ⟨rfl, c, _, _, ⟨h4, rfl⟩, ⟨e, _, _, ⟨h5, rfl⟩, ⟨m, _, _, ⟨h6, rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ :=
      (seqOf_iff _ _ _ _).mp k3
    exact ⟨k, c, ⟨(text_brace i).mp h1', h2', hnr, h4, e, h5, (text_close e).mp h6, rfl⟩, rfl⟩
  · rintro ⟨k, c, ⟨h1, h2, h3, h4, e, h5, h6, rfl⟩, rfl⟩
    refine ⟨Γ, [.ext .expression k c], ?_, rfl⟩
    refine seq_iff.mpr ⟨i + 1, Γ, [], _, (part_iff _ _ _ _).mpr ⟨rfl, (text_brace i).mpr h1, rfl, rfl⟩,
      seq_iff.mpr ⟨k, Γ, [], _, (part_iff _ _ _ _).mpr ⟨rfl, h2, rfl⟩,
        seq_iff.mpr ⟨k, Γ, [], _, MatchT.not (r := none) (toT_none ((reserved_match k Γ).2 h3)),
          (seqOf_iff _ _ _ _).mpr ⟨rfl, c, _, [], ⟨h4, rfl⟩, ⟨e, [], [], ⟨h5, rfl⟩,
            ⟨e + 1, [], [], ⟨(text_close e).mpr h6, rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩

/-! ## A tag that is not a declaration tag -/

/-- **The content at `k` does not make a declaration tag** (decl.syntax.not-declaration): it does
    not begin with the word `let`, `const` or `type`, or the statement that the ECMAScript parser
    reads from there is an expression statement. -/
def NotDeclaration (S : Array Nat) (X : Ext) (P : Parser) (k : Nat) : Prop :=
  ¬ (WordAt S X k "let" ∨ WordAt S X k "const" ∨ WordAt S X k "type") ∨
    P.statement k = .expressionStatement

/-- A nonterminal and its definition have the same results (sec-match step 3). -/
theorem ref_result {n : Nat} {b : Expr} (hb : grammar.rules[n]? = some b)
    (hv : grammar.hidden n = false) {i : Nat} {r : Option (Nat × Env × Forest)} :
    MatchT grammar S X (.ref n) i Γ r ↔ ∃ r₀, MatchT grammar S X b i Γ r₀ ∧
      r = r₀.map fun p => (p.1, Γ, [.node n i p.1 p.2.2]) := by
  constructor
  · intro h
    generalize he : Expr.ref n = e at h
    cases h with
    | ref hb' hm =>
      cases he
      rw [hb] at hb'; cases hb'
      exact ⟨_, hm, by simp [Grammar.node, hv]⟩
    | _ => cases he
  · rintro ⟨r₀, h, rfl⟩
    simpa [Grammar.node, hv] using MatchT.ref hb h

/-- After a failed first alternative, a choice has the results of the second one
    (sec-match step 8). -/
theorem choice_next {a b : Expr} {i : Nat} (h : Match grammar S X a i Γ none)
    {r : Option (Nat × Env × Forest)} :
    MatchT grammar S X (.choice a b) i Γ r ↔ MatchT grammar S X b i Γ r := by
  constructor
  · intro h'
    cases h' with
    | choiceOk h1 => cases (toT_none h).det h1
    | choiceNext _ h2 => exact h2
  · exact .choiceNext (toT_none h)

/-- **A tag whose content is not a declaration is an expression tag** (decl.syntax.not-declaration):
    for every source text with a `{` at `i` whose content, after white space, begins at `k`, where
    the content does not begin with the word `let`, `const` or `type`, or the statement parsed from
    there is an expression statement:

    * `DeclarationTag` fails, so the tag is not a declaration tag;
    * where the content begins with none of the marks of a block tag or special tag (`Reserved`),
      `Node` has exactly the results of `ExpressionTag`, with the same parse tree: the tag is read
      as an expression tag;
    * the failure of `@LexicalDeclaration` gives no code of its own (sec-externallexicaldeclaration
      steps 2 and 4), unless the content begins with one of the words `var`, `interface` and `enum`
      of decl.invalid-type. -/
theorem not_declaration (hD : DeclarationsBy S X P) {i k : Nat} (hi : S[i]? = some 123)
    (hk : WsRun S (i + 1) k) (h : NotDeclaration S X P k) (Γ : Env) :
    Match grammar S X (.ref NT.DeclarationTag) i Γ none ∧
    (¬ Reserved S k → ∀ r, MatchT grammar S X (.ref NT.Node) i Γ r ↔
      ∃ r₀, MatchT grammar S X (.ref NT.ExpressionTag) i Γ r₀ ∧
        r = r₀.map fun p => (p.1, Γ, [.node NT.Node i p.1 p.2.2])) ∧
    (Int.declFailCodeInt S X P.declOracle k = none ∨ WordAt S X k "var" ∨
      WordAt S X k "interface" ∨ WordAt S X k "enum") := by
  have hx : X .lexicalDeclaration k = none := by
    cases hc : X .lexicalDeclaration k with
    | none => rfl
    | some d =>
      rw [hD, externalLexicalDeclaration_iff] at hc
      rcases h with h | h
      · exact absurd hc.1 h
      · rw [hc.2.1] at h; cases h
  have hdecl : Match grammar S X (.ref NT.DeclarationTag) i Γ none := by
    have hb : grammar.rules[NT.DeclarationTag]? = some (.seq (.lit [123] false)
        (.seq (.ref NT.OptionalWhiteSpace) (.seq (.ext .lexicalDeclaration)
          (seqOf [.ws, .text "}"])))) := by decide +kernel
    have h1 := lit1 (S := S) (X := X) (c := 123) (i := i) Γ
    simp only [hi, ite_true] at h1
    have h3 := Match.ext (g := grammar) (S := S) (X := X) (x := .lexicalDeclaration) (i := k) (Γ := Γ)
    rw [hx] at h3
    exact Match.ref (r := none) hb (.seqOk h1 (.seqOk ((optional_iff _ _ _).mpr ⟨k, rfl, hk⟩)
      (.seqFail h3)))
  refine ⟨hdecl, fun hr r => ?_, ?_⟩
  · have h35 : S[k]? ≠ some 35 := fun e => hr (.inl e)
    have h64 : S[k]? ≠ some 64 := fun e => hr (.inr (.inr (.inl e)))
    have hsp : Match grammar S X (.ref NT.SpecialTag) i Γ none := by
      have := (no_named hi hk h64 none (toT_none hdecl)).toMatch
      exact Match.ref (r := none) special_rule this
    rw [ref_result node_rule (by decide +kernel)]
    refine exists_congr fun r₀ => and_congr_left fun _ => ?_
    rw [choice_next (noStart_sound hi 4 _ Γ (by decide +kernel)),
      choice_next (noStart_sound hi 4 _ Γ (by decide +kernel)),
      choice_next (noStart_sound hi 5 _ Γ (by decide +kernel)),
      choice_next (block_fails hi hk h35), choice_next hsp]
  · unfold Int.declFailCodeInt
    cases h1 : Int.declStepOneInt S X k with
    | true =>
      obtain ⟨w, hw, h1, h2⟩ := (Int.declStepOneInt_iff S X k).mp h1
      rw [hasAt_iff] at h1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact .inr (.inl ⟨h1, h2⟩)
      · exact .inr (.inr (.inl ⟨h1, h2⟩))
      · exact .inr (.inr (.inr ⟨h1, h2⟩))
    | false =>
      left
      cases h2 : Int.declWordInt S X k with
      | false => simp
      | true =>
        rcases h with h | h
        · exact absurd ((declWord_iff S X k).mp h2) h
        · simp [Parser.declOracle, h]

/-- **An expression tag whose content is not a declaration is accepted**
    (decl.syntax.not-declaration): the component is read through it, as an expression tag. With
    `{letter}`, `{type}` and `{type = 1}` this is what the examples of the requirement say. -/
theorem not_declaration_accepted (hD : DeclarationsBy S X P) {i k c j : Nat}
    (h : ExprTagAt S X i k c j) (hn : NotDeclaration S X P k) (Γ : Env) :
    Reads S X Γ i j [.node NT.ExpressionTag i j [.ext .expression k c]] :=
  reads_of_node h.1 (((not_declaration hD h.1 h.2.1 hn Γ).2.1 h.2.2.1 _).mpr
    ⟨_, (expr_iff _ _ _).mpr ⟨rfl, k, c, h, rfl⟩, rfl⟩)

/-- **A tag is a declaration tag only for a declaration** (decl.syntax,
    decl.syntax.not-declaration): no text is both, whatever the expression parser answers. -/
theorem decl_not_expression {i k d j : Nat} (h : DeclTagAt S X P i k d j) :
    ¬ NotDeclaration S X P k := by
  rintro (h' | h')
  · exact h' h.2.2.1
  · rw [h.2.2.2.1] at h'; cases h'

/-! ## Type parameters and type annotations with [TS] true -/

/-- The opening tag of a snippet block up to its parameter list (sec-snippet-block-syntax): `{` at
    `i`, `#snippet`, the name from `a` to `b`, and the signature that begins at `k`. -/
structure SnippetOpen (S : Array Nat) (X : Ext) (Γ : Env) (i k : Nat) (N : Forest) : Prop where
  brace : S[i]? = some 123
  opening : ∃ h a b, WsRun S (i + 1) h ∧ TextAt S h "#snippet" ∧
    (WsRun S (h + (cps "#snippet").length) a ∧ h + (cps "#snippet").length < a) ∧
    MatchT grammar S X (.ref NT.Identifier) a Γ (some (b, Γ, N)) ∧ WsRun S b k

/-- The rest of a snippet block after its parameter list (sec-snippet-block-syntax): white space,
    `}`, the body and the closing tag, which ends at `j`. -/
def SnippetRest (S : Array Nat) (X : Ext) (Γ : Env) (e j : Nat) (F : Forest) : Prop :=
  Form S X Γ [.ws, .text "}", .nt NT.Fragment, .nt NT.SnippetBlockClose] e j F

/-- The parts of a snippet block around its signature (snippet.syntax). -/
theorem snippet_form {i j : Nat} {F : Forest} :
    Form S X Γ snippetParts i j F ↔ ∃ k e N G, SnippetOpen S X Γ i k N ∧
      X .snippetParameters k = some e ∧ SnippetRest S X Γ e j G ∧
      F = N ++ .ext .snippetParameters k e :: G := by
  constructor
  · rintro ⟨_, _, _, ⟨h1, rfl, rfl⟩, ⟨h, _, _, ⟨h2, rfl⟩, ⟨_, _, _, ⟨h3, rfl, rfl⟩, ⟨a, _, _, ⟨h4, rfl⟩,
      ⟨b, N, _, h5, ⟨k, _, _, ⟨h6, rfl⟩, ⟨e, _, G, ⟨h7, rfl⟩, h8, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    exact ⟨k, e, N, G, ⟨(text_brace i).mp h1, h, a, b, h2, h3, h4, h5, h6⟩, h7, h8, by simp⟩
  · rintro ⟨k, e, N, G, ⟨h1, h, a, b, h2, h3, h4, h5, h6⟩, h7, h8, rfl⟩
    exact ⟨_, [], _, ⟨(text_brace i).mpr h1, rfl, rfl⟩, ⟨h, [], _, ⟨h2, rfl⟩, ⟨_, [], _, ⟨h3, rfl, rfl⟩,
      ⟨a, [], _, ⟨h4, rfl⟩, ⟨b, N, _, h5, ⟨k, [], _, ⟨h6, rfl⟩, ⟨e, _, G, ⟨h7, rfl⟩, h8, rfl⟩, rfl⟩, rfl⟩,
        rfl⟩, rfl⟩, rfl⟩, rfl⟩

/-- **With [TS] true, type parameters and type annotations are accepted**
    (snippet.syntax.type-parameters): a snippet block whose signature begins at `k` is accepted when
    the signature is a parameter list that the TypeScript parser reads (`ParameterListAt`, so
    with any type annotations that the parser accepts), and also when `<` stands at `k`, bracket
    matching finds the closing `>` at `c`, the text between them is a type parameter list, and the
    parameter list follows. The parameter list that the block has is in both cases the text that
    follows the type parameters. -/
theorem typeScript_accepted (hP : ParametersBy S true X P) {i j k e : Nat} {N G : Forest}
    (ho : SnippetOpen S X Γ i k N) (hr : SnippetRest S X Γ e j G)
    (h : (S[k]? ≠ some 60 ∧ ParameterListAt S P k e) ∨
      (S[k]? = some 60 ∧ ∃ c, bracketScan S (S.size + 1) (k + 1) [.angle] = .close c ∧
        P.typeParameters k (c + 1) = true ∧ ParameterListAt S P (c + 1) e)) :
    Reads S X Γ i j [.node NT.Block i j [.node NT.SnippetBlock i j
      (N ++ .ext .snippetParameters k e :: G)]] := by
  refine snippet_accepted (snippet_form.mpr ⟨k, e, N, G, ho, ?_, hr, rfl⟩)
  rw [hP, externalSnippetParameters_iff]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨fun h => h1 h.2, h2⟩
  · exact .inr ⟨⟨rfl, h1⟩, h2⟩

/-- **With [TS] false, type parameters are not matched** (snippet.syntax.type-parameters): where `<`
    stands after the name and white space, `@SnippetParameters` fails, whatever follows, so
    `SnippetBlock` does (`snippet_ends`). `typeParameters_code` gives the code of the source
    text. -/
theorem typeParameters_fail (hP : ParametersBy S false X P) {i k : Nat} {N : Forest}
    (ho : SnippetOpen S X Γ i k N) (h : S[k]? = some 60) :
    X .snippetParameters k = none := by
  rw [hP]
  cases hc : externalSnippetParameters S false P k with
  | none => rfl
  | some e =>
    have hw : WsRun S k k := by
      refine ⟨Nat.le_refl _, fun m h1 h2 => absurd h2 (Nat.not_lt.mpr h1), ?_⟩
      rw [wsAt_iff]; simp [cpAt, h]; decide
    rcases (externalSnippetParameters_iff S false P k e).mp hc with ⟨_, m, hm, h40, _⟩ | ⟨h', _⟩
    · obtain rfl := hm.unique hw
      rw [h] at h40; cases h40
    · cases h'.1

end

end SvelteSyntax.Pkg10TemplateTags01
