/-
  Annex D.4 (SvelteSyntax), work package 00-front-06: the requirements of sec-external-nonterminals for
  `@SnippetParameters`, `@LexicalDeclaration` and `@Program`, on the recognizer `partsExt` that the command `parts-note` runs,
  for every source text and every family of parsers.

  What is matched is stated with the relations `Params`, `Declarators`, `Parsed`, `Tokenized` and `Inside`; what follows for
  the source text, with Match of the generated grammar, with the reading of the component through a construct
  (`Pkg10TemplateTags01.Reads`) and with the code of the rejection (`Pkg00Front04.noteCode`).
-/
import SvelteSyntax.Pkg00Front06Code

namespace SvelteSyntax.Pkg00Front06

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.RowsFail SvelteSyntax.Pkg00Front01 SvelteSyntax.Pkg09ControlFlow01
open SvelteSyntax.Pkg00Front04 (noteCode TsNodes bad_parameters)
open SvelteSyntax.Pkg10TemplateTags01 (WordAt Balanced Reads SnippetOpen SnippetRest snippet_accepted snippet_form tagExt_spec
  decl_accepted not_declaration_accepted not_declaration DeclTagAt NotDeclaration)
open SvelteSyntax.Pkg10TemplateTags02 (SnippetTag NameRead)
open SvelteSyntax.Pkg00Front05 (Bind Run Parsed parse parse_iff tok tok_iff tokIs tokIs_iff lt_of_get js_note ecmaExt_answers
  Trivia Tok inner)

variable {F : Family} {P : Parts} {S : Array Nat} {ts : Bool} {X : Ext} {D : DeclOracle} {XTs : Option Ext} {T : TsNodes} {κ : Kind}
  {i j k q e f r t u v w n a b c d g : Nat} {G N : Forest} {Γ : Env}

theorem parts_answers : Answers S (partsExt F S ts X) := ecmaExt_answers

theorem parts_declarations : Pkg10TemplateTags01.DeclarationsBy S (partsExt F S ts X) ((structured (F .module ts)).parser S) :=
  fun _ => lexicalDeclaration_eq

theorem parts_parameters : Pkg10TemplateTags01.ParametersBy S ts (partsExt F S ts X) ((structured (F .module ts)).parser S) :=
  fun _ => rfl

/-! ## Parameters -/

/-- The parts of a parameter that `Params` accepts: a target is a name or a destructuring pattern, of any depth
    (`Pkg00Front05.Bind`), and after it stands nothing, or `=` and any *AssignmentExpression*. -/
theorem parameter_forms (h : Bind P.base S .target k a) (hq : tok S (annotated P S a) = some q) :
    (S[q]? ≠ some 61 → Param P S k (annotated P S a)) ∧
      ∀ {m f r}, S[q]? = some 61 → Run P.assignment S [] (q + 1) m f r → Param P S k r :=
  ⟨fun h1 => ⟨h, .noInit hq h1⟩, fun h1 h2 => ⟨h, .init hq h1 h2⟩⟩

/-- **notation.external.snippet-parameters.arrow**. In a snippet block whose signature begins at `k`:

    1. `@SnippetParameters` matches the text from `(` at `k` up to `e` exactly when that text is the parameter list of an
       arrow function (`Params`), without an early error: in it every parameter is a name or a destructuring pattern, of any
       depth, with or without a default value, which is any *AssignmentExpression*, and the last one can be a rest
       parameter (`Params`, `parameter_forms`);
    2. every such list is accepted: the component is read through the block, whose parameter list is that text;
    3. every other text between the `(` and the `)` that closes it is rejected with `js_parse_error`. -/
theorem parameters_arrow :
    (S[k]? = some 40 → (partsExt F S ts X .snippetParameters k = some e ↔
      Params (F .module ts) S (k + 1) e ∧ (F .module ts).parametersError S (k + 1) e = false)) ∧
    (SnippetOpen S (partsExt F S ts X) Γ i k N → S[k]? = some 40 → Params (F .module ts) S (k + 1) e →
      (F .module ts).parametersError S (k + 1) e = false → SnippetRest S (partsExt F S ts X) Γ e j G →
      Reads S (partsExt F S ts X) Γ i j [.node NT.Block i j [.node NT.SnippetBlock i j
        (N ++ .ext .snippetParameters k e :: G)]]) ∧
    (Open S (partsExt F S ts X) D t κ → SnippetTag S t u → NameRead S (partsExt F S ts X) u v → ParenAt S ts v w →
      S[w]? = some 40 → Balanced S (w + 1) g → S[g]? = some 41 →
      (∀ e, Params (F .module ts) S (w + 1) e → (F .module ts).parametersError S (w + 1) e = true) → XTs.isNone = ts →
      noteCode S (partsExt F S ts X) XTs T D = some "js_parse_error") := by
  have h1 : ∀ {k e}, S[k]? = some 40 → (partsExt F S ts X .snippetParameters k = some e ↔
      Params (F .module ts) S (k + 1) e ∧ (F .module ts).parametersError S (k + 1) e = false) := by
    intro k e hk
    rw [snippetParameters_iff]
    constructor
    · rintro (⟨-, m, h1, h2, h3⟩ | ⟨-, h, -⟩)
      · have hw : ¬ WsAt S k := by
          rintro ⟨d, hd, hw⟩
          rw [hk] at hd; cases hd
          exact absurd (Pkg10TemplateTags01.isWs_iff _ |>.mpr hw) (by decide)
        cases h1.unique (Pkg00Front05.run_refl hw)
        exact h3
      · rw [hk] at h; cases h
    · intro h
      refine .inl ⟨?_, k, Pkg00Front05.run_refl ?_, hk, h⟩
      · rintro ⟨-, h'⟩; rw [hk] at h'; cases h'
      · rintro ⟨d, hd, hw⟩
        rw [hk] at hd; cases hd
        exact absurd (Pkg10TemplateTags01.isWs_iff _ |>.mpr hw) (by decide)
  refine ⟨h1, ?_, ?_⟩
  · intro ho hk hp he hr
    exact snippet_accepted (snippet_form.mpr ⟨k, e, N, G, ho, (h1 hk).mpr ⟨hp, he⟩, hr, rfl⟩)
  · intro ho ht hn hw h40 hb hg hbad hts
    refine js_note ?_
    rintro _ rfl
    rw [hts]
    refine bad_parameters parts_answers parts_parameters ho ht hn hw h40 hb hg ?_
    cases h : ((structured (F .module ts)).parser S).parameters (w + 1) with
    | none => rfl
    | some e =>
      obtain ⟨h2, h3⟩ := (parameters_iff (lt_of_get h40)).mp h
      rw [hbad e h2] at h3; cases h3

/-- A `>` directly after `=`, as in `() => void`, is passed over by the bracket matching of `<>`. -/
theorem arrow_skipped {rest : List BracketFrame} {o : BracketEnd} (h : S[k]? = some 62) (hk : 0 < k) (h' : S[k - 1]? = some 61) :
    Brackets S k (.angle :: rest) o ↔ Brackets S (k + 1) (.angle :: rest) o := by
  constructor
  · intro x
    cases x with
    | unclosed h1 => rw [h] at h1; cases h1
    | inLiteral h1 => rw [h] at h1; cases h1
    | escape h1 => cases h1
    | quote _ h1 h2 => rw [h] at h1; cases h1; omega
    | template _ h1 => rw [h] at h1; cases h1
    | openAngle h1 => rw [h] at h1; cases h1
    | lastAngle _ h1 => exact absurd ⟨hk, h'⟩ h1
    | closeAngle _ h1 => exact absurd ⟨hk, h'⟩ h1
    | otherAngle _ _ _ h1 => exact h1
  · intro x
    refine .otherAngle h ?_ (fun _ => ⟨hk, h'⟩) x
    intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; omega

/-- The `>` that closes type parameters is not the one of `=>`. -/
theorem closed_not_arrow {stk : List BracketFrame} {o : BracketEnd} (h : Brackets S k stk o) : ∀ c, o = .closed c →
    stk.getLast? = some .angle → S[c]? = some 62 ∧ ¬ (0 < c ∧ S[c - 1]? = some 61) := by
  induction h with
  | last => rintro c ⟨⟩ h; simp at h
  | lastAngle h h' => rintro c ⟨⟩ _; exact ⟨h, h'⟩
  | unclosed | inLiteral | mismatch => rintro c ⟨⟩
  | @endQuote k q rest o _ _ _ ih =>
    intro c hc hl
    cases rest with
    | nil => simp at hl
    | cons f rest => exact ih c hc (by simpa [List.getLast?_cons_cons] using hl)
  | @endTemplate k rest o _ _ ih =>
    intro c hc hl
    cases rest with
    | nil => simp at hl
    | cons f rest => exact ih c hc (by simpa [List.getLast?_cons_cons] using hl)
  | _ => rename_i ih; intro c hc hl; exact ih c hc (by simpa [List.getLast?_cons_cons] using hl)

/-- **notation.external.snippet-parameters.type-parameters**. When [TS] is true and `<` stands at `k` after the name of a snippet:

    1. `@SnippetParameters` matches from `k` exactly a TypeScript type parameter list, up to the `>` at `c` that bracket matching finds
       (`Brackets`), and the parameters of an arrow function after it (`ListAt`);
    2. such a signature is accepted: the component is read through the block;
    3. the `>` that closes the list is never one that `=` precedes, and the matching goes on after such a `>`;
    4. where the text between the brackets is not a type parameter list, the source text is rejected with `js_parse_error`,
       whatever the parameters in the parentheses are. -/
theorem type_parameters :
    (S[k]? = some 60 → (partsExt F S true X .snippetParameters k = some e ↔ ∃ c, Brackets S (k + 1) [.angle] (.closed c) ∧
      (F .module true).typeParameters S k (c + 1) = true ∧ ListAt (F .module true) S (c + 1) e)) ∧
    (SnippetOpen S (partsExt F S true X) Γ i k N → S[k]? = some 60 → Brackets S (k + 1) [.angle] (.closed c) →
      (F .module true).typeParameters S k (c + 1) = true → ListAt (F .module true) S (c + 1) e →
      SnippetRest S (partsExt F S true X) Γ e j G →
      Reads S (partsExt F S true X) Γ i j [.node NT.Block i j [.node NT.SnippetBlock i j
        (N ++ .ext .snippetParameters k e :: G)]]) ∧
    ((Brackets S (k + 1) [.angle] (.closed c) → S[c]? = some 62 ∧ ¬ (0 < c ∧ S[c - 1]? = some 61)) ∧
      ∀ q rest o, S[q]? = some 62 → 0 < q → S[q - 1]? = some 61 →
        (Brackets S q (.angle :: rest) o ↔ Brackets S (q + 1) (.angle :: rest) o)) ∧
    (Open S (partsExt F S true X) D t κ → SnippetTag S t u → NameRead S (partsExt F S true X) u v → S[v]? = some 60 →
      Brackets S (v + 1) [.angle] (.closed c) → (F .module true).typeParameters S v (c + 1) = false → WsRun S (c + 1) w →
      S[w]? = some 40 → Balanced S (w + 1) g → S[g]? = some 41 →
      noteCode S (partsExt F S true X) none T D = some "js_parse_error") := by
  have h1 : ∀ {k e}, S[k]? = some 60 → (partsExt F S true X .snippetParameters k = some e ↔ ∃ c, Brackets S (k + 1) [.angle] (.closed c) ∧
      (F .module true).typeParameters S k (c + 1) = true ∧ ListAt (F .module true) S (c + 1) e) := by
    intro k e hk
    rw [snippetParameters_iff]
    constructor
    · rintro (⟨h, -⟩ | ⟨-, -, h⟩)
      · exact absurd ⟨rfl, hk⟩ h
      · exact h
    · intro h; exact .inr ⟨rfl, hk, h⟩
  refine ⟨h1, ?_, ⟨fun h => closed_not_arrow h c rfl rfl, fun q rest o h2 h3 h4 => arrow_skipped h2 h3 h4⟩, ?_⟩
  · intro ho hk hb ht hl hr
    exact snippet_accepted (snippet_form.mpr ⟨k, e, N, G, ho, (h1 hk).mpr ⟨c, hb, ht, hl⟩, hr, rfl⟩)
  · intro ho ht hn h60 hb hbad hw h40 hbal hg
    refine js_note ?_
    rintro _ rfl
    have hx : partsExt F S true X .snippetParameters v = none := by
      cases h : partsExt F S true X .snippetParameters v with
      | none => rfl
      | some e =>
        obtain ⟨c', h2, h3, -⟩ := (h1 h60).mp h
        have := scan_closed.mpr hb
        rw [scan_closed.mpr h2] at this; cases this
        rw [hbad] at h3; cases h3
    obtain ⟨i₁, q, h2, h3, h4, h5, h6⟩ := hn
    refine Pkg00Front04.place (pm := v) parts_answers fun XTs hts => ?_
    have hr := snippet_opening (XTs := XTs) (D := D) parts_answers ho ht.tag ht.lit (.params h2 h3 h4 h5 h6 hx)
    have hc : extCode S (partsExt F S true X) (none : Option Ext).isNone .snippetParameters v = "js_parse_error" :=
      Pkg10TemplateTags02.list_code (.typed rfl h60 hb hw) h40 hbal hg
    rwa [hts, hc] at hr

/-! ## Declarations -/

theorem tok_of_run (h : WsRun S e v) (h47 : S[v]? ≠ some 47) : tok S e = some v :=
  tok_iff.mpr ⟨none, .of_run h (by unfold Pkg00Front05.commentAt; rw [ite_eq_right h47])⟩

/-- `n` is the next token after the end `e` of the last declarator. -/
theorem Declarators.next {b : Bool} (h : Declarators P S b k e n) : tok S e = some n := by
  induction h with
  | last h _ =>
    cases h with
    | init _ _ h =>
      obtain ⟨-, ⟨c, h, -⟩, -⟩ := h.range
      exact tok_iff.mpr ⟨c, h⟩
    | plain _ _ _ _ h _ => exact h
  | more _ _ _ ih => exact ih

/-- The end of a declaration in a tag: a `;`, or, without one, white space, which can have a line terminator, and `}`. -/
theorem ended_in_tag {b : Bool} (h : Declarators P S b k e n) (h125 : S[v]? = some 125)
    (hv : (S[n]? = some 59 ∧ WsRun S (n + 1) v) ∨ WsRun S e v) : ∃ d, Ended S e n d ∧ WsRun S d v := by
  rcases hv with ⟨h59, hv⟩ | hv
  · exact ⟨_, .semicolon h59, hv⟩
  · have h1 := h.next
    rw [tok_of_run hv (by rw [h125]; simp)] at h1
    cases h1
    exact ⟨e, .inserted (by rw [h125]; simp) (.inl h125), hv⟩

/-- **notation.external.lexical-declaration.match**. For every tag with `{` at `t`, optional white space, the keyword `let` or
    `const` at `u`, one or more declarators (`Declarators`: names and patterns, with `,` between them, with their initializers),
    and then `;` and optional white space, or only white space, a line terminator for example, before `}` at `v`:

    `@LexicalDeclaration` matches the declaration up to `d`, after the `;` or at the end of the last declarator, and the component is
    read through the tag as a declaration tag. The only conditions are that no other statement is there (`const enum`) and that
    the declaration has no early error. The second part says that nothing else is matched. -/
theorem declaration_match :
    (∀ {b : Bool}, S[t]? = some 123 → WsRun S (t + 1) u → keyword S u = some (b, k) →
      isIdentifierPartAt S (partsExt F S ts X) k = false → Declarators (F .module ts) S b k e n →
      ((S[n]? = some 59 ∧ WsRun S (n + 1) v) ∨ WsRun S e v) → S[v]? = some 125 → (F .module ts).otherStatement S u = false →
      (∀ d, (F .module ts).declarationError S u d = false) →
      ∃ d, Ended S e n d ∧ partsExt F S ts X .lexicalDeclaration u = some d ∧
        Reads S (partsExt F S ts X) Γ t (v + 1) [.node NT.SpecialTag t (v + 1)
          [.node NT.DeclarationTag t (v + 1) [.ext .lexicalDeclaration u d]]]) ∧
    (partsExt F S ts X .lexicalDeclaration u = some d →
      (WordAt S (partsExt F S ts X) u "let" ∨ WordAt S (partsExt F S ts X) u "const") ∧
        ∃ b k e n, keyword S u = some (b, k) ∧ Declarators (F .module ts) S b k e n ∧ Ended S e n d) := by
  constructor
  · intro b h1 h2 h3 h4 h5 h6 h7 h8 h9
    obtain ⟨d, hd, hv⟩ := ended_in_tag h5 h7 h6
    have hD : Declaration (F .module ts) S u d := ⟨⟨b, k, e, n, h3, h5, hd⟩, h8, h9 d⟩
    have hw := word_of_keyword h3 h4
    refine ⟨d, hd, ?_, decl_accepted parts_declarations
      ⟨h1, h2, hw, declaration_iff.mpr hD, hD.bounds.1, hD.bounds.2, v, hv, h7, rfl⟩ Γ⟩
    rw [lexicalDeclaration_iff]
    refine ⟨?_, hD⟩
    rcases hw with h | h | h
    · exact .inl h
    · exact .inr h
    · rw [keyword_type (word_first h (x := 116) (l := [121, 112, 101]) (by decide))] at h3; cases h3
  · intro h
    obtain ⟨h1, h2, -, -⟩ := lexicalDeclaration_iff.mp h
    exact ⟨h1, h2⟩

/-- **notation.external.lexical-declaration.type-expression**, the general part: for every tag with `{` at `t`, optional white space
    and the word `type` at `u`, where an *Expression* `m` begins that ends as a statement (`Ended`: before `;`, `}` or the end of the
    text, or before a line terminator), and no declaration of TypeScript is there: the tag is not a declaration tag. It is no
    match of `DeclarationTag`, `@LexicalDeclaration` does not match, and the declaration gives no code. Nothing is assumed of
    what follows: in `{type = 1;}` the tag is no declaration tag either, and the `;` is what is rejected. -/
theorem type_statement {m : Pkg00Front05.Node} (h1 : S[t]? = some 123) (h2 : WsRun S (t + 1) u)
    (h3 : WordAt S (partsExt F S ts X) u "type") (h4 : (F .module ts).otherStatement S u = false)
    (h5 : Parsed (F .module ts).assignment S u m f r) (h6 : Ended S m.stop r d) :
    NotDeclaration S (partsExt F S ts X) ((structured (F .module ts)).parser S) u ∧
      partsExt F S ts X .lexicalDeclaration u = none ∧
      (Int.declFailCodeInt S (partsExt F S ts X) ((structured (F .module ts)).parser S).declOracle u = none) ∧
      Match grammar S (partsExt F S ts X) (.ref NT.DeclarationTag) t Γ none := by
  have hu : u ≤ S.size := run_bound h2 (lt_of_get h1)
  have h116 := word_first h3 (x := 116) (l := [121, 112, 101]) (by decide)
  have hs : ((structured (F .module ts)).parser S).statement u = .expressionStatement := by
    show statement (F .module ts) S u = _
    unfold statement
    rw [h4]
    simp only [Bool.false_eq_true, ite_false, keyword_type h116, (parse_iff hu).mpr h5]
    rw [ended_iff.mpr h6]; rfl
  have hn : NotDeclaration S (partsExt F S ts X) ((structured (F .module ts)).parser S) u := .inr hs
  obtain ⟨h7, -, h8⟩ := not_declaration parts_declarations h1 h2 hn Γ
  refine ⟨hn, ?_, ?_, h7⟩
  · rw [lexicalDeclaration_eq]
    unfold Pkg10TemplateTags01.externalLexicalDeclaration
    rw [hs]
    split
    · rfl
    · split <;> rfl
  · rcases h8 with h8 | h8 | h8 | h8
    · exact h8
    · rw [word_first h8 (x := 118) (l := [97, 114]) (by decide)] at h116; cases h116
    · rw [word_first h8 (x := 105) (l := [110, 116, 101, 114, 102, 97, 99, 101]) (by decide)] at h116; cases h116
    · rw [word_first h8 (x := 101) (l := [110, 117, 109]) (by decide)] at h116; cases h116

/-- **notation.external.lexical-declaration.type-expression**. For every tag with `{` at `t`, optional white space, and an
    *Expression* `m` at `u` that begins with the word `type` and is followed by `}` at `r`, and no declaration of TypeScript
    is there (as `type T = 1` is):

    `@LexicalDeclaration` does not match, without a code, and the component is read through the tag as an expression tag, whose
    expression is `m`. For `{type = 1}`, `m` is an assignment (`Shape.assignment`), with its range from `type` to `1`. -/
theorem type_expression {m : Pkg00Front05.Node} (h1 : S[t]? = some 123) (h2 : WsRun S (t + 1) u)
    (h3 : WordAt S (partsExt F S ts X) u "type") (h4 : (F .module ts).otherStatement S u = false)
    (h5 : Parsed (F .module ts).assignment S u m f r) (h6 : S[r]? = some 125) :
    partsExt F S ts X .lexicalDeclaration u = none ∧
      (Int.declFailCodeInt S (partsExt F S ts X) ((structured (F .module ts)).parser S).declOracle u = none) ∧
      Match grammar S (partsExt F S ts X) (.ref NT.DeclarationTag) t Γ none ∧
      parse (F .module ts).assignment S u = .parsed m f r ∧
      Reads S (partsExt F S ts X) Γ t (r + 1) [.node NT.ExpressionTag t (r + 1) [.ext .expression u f]] := by
  have hu : u ≤ S.size := run_bound h2 (lt_of_get h1)
  have h116 := word_first h3 (x := 116) (l := [121, 112, 101]) (by decide)
  obtain ⟨hn, h7, h8, h9⟩ := type_statement (Γ := Γ) h1 h2 h3 h4 h5 (.inserted (by rw [h6]; simp) (.inl h6))
  have hx : partsExt F S ts X .expression u = some f := Pkg00Front05.expression_of (Es := ecmas F) hu h5
  have hres : ¬ Pkg10TemplateTags01.Reserved S u := by unfold Pkg10TemplateTags01.Reserved; rw [h116]; simp
  exact ⟨h7, h8, h9, (parse_iff hu).mpr h5, not_declaration_accepted parts_declarations
    ⟨h1, h2, hres, hx, r, (h5.bounds hu).2.2.2.1, h6, rfl⟩ hn Γ⟩

/-! ## Scripts -/

/-- A rejected script at `c`, with the code. -/
theorem script_rejected (h : ScriptAt S (partsExt F S ts X) D t c) (hk : FirstEnd S c k)
    (hx : contentOk (F .module ts) (upTo S k) c = false) (hts : XTs.isNone = ts) :
    partsExt F S ts X .program c = none ∧ noteCode S (partsExt F S ts X) XTs T D = some "js_parse_error" := by
  have hn : partsExt F S ts X .program c = none := by
    cases h' : partsExt F S ts X .program c with
    | none => rfl
    | some k' =>
      obtain ⟨h1, h2⟩ := program_iff.mp h'
      cases h1.unique hk
      rw [hx] at h2; cases h2
  refine ⟨hn, js_note ?_⟩
  rintro _ rfl
  rw [hts]
  exact script_code parts_answers h hn hk.1 ((Pkg10TemplateTags01.hasAt_iff _ _ _).mpr hk.2.1.1) hk.2.1.get.1

/-- **notation.external.program.end-tag**. For a script whose content begins at `c`:

    1. `@Program` matches up to `k` only when `k` is the first end tag from `c` on (`EndTagAt`: `</script`, white space with any
       line terminators, and `>`), whatever is around it, and the text before it is a *Module*;
    2. when that first end tag is inside a string literal, a template literal or a block comment of the content (`Inside`), nothing is
       matched, whatever follows the end tag, and the source text is rejected with `js_parse_error`;
    3. in a single-line comment the end tag also ends the script; the tokens before the comment are then the content. -/
theorem program_end_tag :
    (partsExt F S ts X .program c = some k ↔ (c ≤ k ∧ EndTagAt S k ∧ ∀ j, c ≤ j → j < k → ¬ EndTagAt S j) ∧
      contentOk (F .module ts) (upTo S k) c = true) ∧
    (FirstEnd S c k → Inside (F .module ts) S c k → partsExt F S ts X .program c = none ∧
      (ScriptAt S (partsExt F S ts X) D t c → XTs.isNone = ts →
        noteCode S (partsExt F S ts X) XTs T D = some "js_parse_error")) ∧
    (∀ {st : Scan} {q : Nat} {m : Items}, FirstEnd S c k → Reach (F .module ts) (upTo S k) ⟨[], [], firstToken (upTo S k) c⟩ st →
      st.frames = [] → Gap (upTo S k) st.pos q → S[q]? = some 47 → S[q + 1]? = some 47 → q + 2 ≤ k →
      (∀ l x, q + 2 ≤ l → l < k → S[l]? = some x → Pkg00Front05.isLineEnd x = false) →
      (F .module ts).moduleItems (upTo S k) st.toks = some m → m.error = false → partsExt F S ts X .program c = some k) := by
  refine ⟨program_iff, ?_, ?_⟩
  · intro hk hin
    have hf := inside_fails hin (Nat.le_of_lt hk.2.1.lt)
    refine ⟨?_, fun hs hts => (script_rejected hs hk hf hts).2⟩
    cases h : partsExt F S ts X .program c with
    | none => rfl
    | some k' =>
      obtain ⟨h1, h2⟩ := program_iff.mp h
      cases h1.unique hk
      rw [hf] at h2; cases h2
  · intro st q m hk h1 h2 h3 h4 h5 h6 h7 h8 h9
    rw [program_iff]
    refine ⟨hk, ?_⟩
    rw [line_comment_tokens (Nat.le_of_lt hk.2.1.lt) h1 h2 h3 h4 h5 h6 h7, h8]
    simp [h9]

/-- **notation.external.program.no-hashbang**: where the content of a script begins with `#!`, after the start of the source text, as it
    always is, `@Program` fails, whatever the rest of the content is, and the source text is rejected with `js_parse_error`.
    The third part is the contrast: where the parsed text itself begins, `#!` and the rest of its line are passed over. -/
theorem no_hashbang (hc : 0 < c) (h1 : S[c]? = some 35) (h2 : S[c + 1]? = some 33) :
    partsExt F S ts X .program c = none ∧
      (ScriptAt S (partsExt F S ts X) D t c → FirstEnd S c k → XTs.isNone = ts →
        noteCode S (partsExt F S ts X) XTs T D = some "js_parse_error") ∧
      ∀ {T' : Array Nat}, T'[0]? = some 35 → T'[1]? = some 33 → firstToken T' 0 = Pkg00Front05.lineEnd T' T'.size 2 := by
  have key : ∀ {k}, FirstEnd S c k → contentOk (F .module ts) (upTo S k) c = false := by
    intro k hk
    have hne : c ≠ k := by rintro rfl; rw [hk.2.1.get.1] at h1; cases h1
    have hne' : c + 1 ≠ k := by rintro rfl; rw [hk.2.1.get.1] at h2; cases h2
    have := hk.1
    exact hashbang_fails hc (by rw [upTo_lt (by omega)]; exact h1) (by rw [upTo_lt (by omega)]; exact h2)
  refine ⟨?_, fun hs hk hts => (script_rejected hs hk (key hk) hts).2, fun h h' => by unfold firstToken; rw [ite_eq_left ⟨rfl, h, h'⟩]⟩
  cases h : partsExt F S ts X .program c with
  | none => rfl
  | some k =>
    obtain ⟨h1, h2⟩ := program_iff.mp h
    rw [key h1] at h2; cases h2

/-- **notation.external.program.undeclared-export**: a content whose tokens are a *ModuleItemList* with no early error other than
    undeclared exported names is matched, whatever names its `export { x }` clauses mention, also when some are not declared, although it is then no
    *Module* of ECMA-262 (`isModule`): this is the only difference between the two (last part). -/
theorem undeclared_export {toks : List Tok} {m : Items} (hk : FirstEnd S c k)
    (ht : Tokenized (F .module ts) (upTo S k) ⟨[], [], firstToken (upTo S k) c⟩ toks)
    (hm : (F .module ts).moduleItems (upTo S k) toks = some m) (he : m.error = false) :
    partsExt F S ts X .program c = some k ∧
      (∀ x, x ∈ m.exported → x ∉ m.declared → isModule (F .module ts) (upTo S k) c = false) ∧
      (isModule (F .module ts) (upTo S k) c = true ↔ ∀ x ∈ m.exported, x ∈ m.declared) := by
  have hmod : moduleOf (F .module ts) (upTo S k) c = some m := by unfold moduleOf; rw [scan_iff.mpr ht]; exact hm
  have h3 : isModule (F .module ts) (upTo S k) c = true ↔ ∀ x ∈ m.exported, x ∈ m.declared := by
    unfold isModule
    rw [hmod]
    simp [he, Items.undeclared, List.filter_eq_nil_iff]
  refine ⟨program_iff.mpr ⟨hk, contentOk_iff.mpr ⟨toks, m, ht, hm, he⟩⟩, fun x h1 h2 => ?_, h3⟩
  cases h : isModule (F .module ts) (upTo S k) c with
  | false => rfl
  | true => exact absurd (h3.mp h x h1) h2

end SvelteSyntax.Pkg00Front06
