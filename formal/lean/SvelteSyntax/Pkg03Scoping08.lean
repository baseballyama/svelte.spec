/-
  Annex D.4 (SvelteSyntax), work package 03-scoping-08: the syntax errors of the JavaScript in a component
  (sec-typescript-syntax, sec-template-expressions-static, sec-assignments), from its source text.

  `Side` is what the ECMAScript parser and the TypeScript parser answer for the source text: the external nonterminals
  by the grammar alone, and what the early errors speak about (`Pkg03Scoping08Early`). `codeOf` computes [TS] from
  the source text (`Pkg03Scoping08Detect`), takes the answers of that parser for every external nonterminal, and gives
  the code of the syntax error, if any (`Pkg00Front04.note`). The command `typescript-source` runs it.

  - `ts_lang`, `one_parser`, `lang_decides` (ts.lang, ts.lang-any-script);
  - `not_accepted`, `ts_syntax_code` (ts.no-lang);
  - `early_error`, `accepted_clean` (scope.expr.strict, scope.assign.invalid-target);
  - `tag_start`, `tag_start_close`, `parenthesized` (scope.expr.tag-start).
-/
import SvelteSyntax.Pkg03Scoping08Early
import SvelteSyntax.Pkg03Scoping08Detect
import SvelteSyntax.Pkg02Markup03Place
import SvelteSyntax.Pkg00Front05Req
import SvelteSyntax.Pkg00Front06Code

namespace SvelteSyntax.Pkg03Scoping08

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.RowsFail SvelteSyntax.Pkg00Front01 SvelteSyntax.Pkg09ControlFlow01 SvelteSyntax.Pkg00Front04
open SvelteSyntax.Pkg10TemplateTags01 (WordAt Parser Statement ParametersBy DeclarationsBy Balanced tagExt tagExt_spec)
open SvelteSyntax.Pkg10TemplateTags02 (SnippetTag NameRead sourceOf)
open SvelteSyntax.Pkg02Markup01 (Reaches)

/-! ## The code of a source text -/

/-- What one parser answers for a source text, the ECMAScript parser or the TypeScript parser
    (sec-external-nonterminals-ecmascript-parser): the external nonterminals, and the declarations and parameter lists of
    `Parser`, by the grammar alone; and what it found in the text of each match. -/
structure Side where
  ext : Ext
  parser : Parser
  found : Findings

/-- The parser with the early errors of the code of a component (scope.expr.strict). -/
def Side.early (s : Side) : Parser := parserEarly moduleCode s.found s.parser

/-- The external nonterminals of the grammar, from the answers of one parser with the early errors. -/
def Side.answers (s : Side) (S : Array Nat) (ts : Bool) : Ext := tagExt S ts s.early (applyEarly moduleCode s.found s.ext)

/-- **[TS]** (sec-typescript-parameter): IsTypeScriptSource of the source text without a leading U+FEFF. -/
def isTsSource (source : String) : Bool := Pkg00Front03.isTs (preprocess (stringToCps source)).text

/-- The code of the syntax error of a source text for a given [TS], from the answers `js` of the ECMAScript parser and `tsS` of
    the TypeScript parser, and the TypeScript syntax `T` that the latter read (notation.syntax-error.ts-retry). -/
def codeWith (S : Array Nat) (ts : Bool) (js tsS : Side) (T : TsNodes) : Except String (Option String) :=
  let s := if ts then tsS else js
  note S ts s.early tsS.early (applyEarly moduleCode s.found s.ext) (applyEarly moduleCode tsS.found tsS.ext) T

/-- **The code of the syntax error of a component** (sec-grammar-notation-syntax-errors), or `none` if it has none: [TS] is computed from
    the source text, and one parser reads every script and every template expression. -/
def codeOf (source : String) (js tsS : Side) (T : TsNodes) : Except String (Option String) :=
  codeWith (sourceOf source) (isTsSource source) js tsS T

/-- The code by the rules for block tags (sec-blocks-syntax-errors), as `Pkg09ControlFlow01.syntaxErrorBlk`. -/
def blockCodeOf (source : String) (js tsS : Side) : Option String :=
  let S := sourceOf source
  let ts := isTsSource source
  let s := if ts then tsS else js
  (syntaxErrorBlk S (s.answers S ts) (if ts then none else some (tsS.answers S true)) s.early.declOracle).map (·.code)

variable {source : String} {js js' tsS : Side} {T : TsNodes} {o : Option String} {S : Array Nat} {ts : Bool}

/-! ## The answers -/

theorem leaves_ok {X : Ext} : ∀ (t : PNode), extOk X t = true → ∀ l ∈ extLeaves t, X l.1 l.2.1 = some l.2.2
  | .ext x a b, h, l, hl => by
    unfold extLeaves at hl
    obtain rfl := List.mem_singleton.mp hl
    simpa [extOk] using h
  | .node k a b cs, h, l, hl => by
    unfold extLeaves at hl
    obtain ⟨⟨c, hc⟩, -, hl⟩ := List.mem_flatMap.mp hl
    have : ∀ cs' : Forest, extOkL X cs' = true → c ∈ cs' → extOk X c = true := by
      intro cs' h1 h2
      induction cs' with
      | nil => cases h2
      | cons t ts ih =>
        simp only [extOkL, Bool.and_eq_true] at h1
        rcases List.mem_cons.mp h2 with rfl | h2
        · exact h1.1
        · exact ih h1.2 h2
    exact leaves_ok c (this cs (by simpa [extOk] using h) hc) l hl
termination_by t => t

theorem forest_ok {X : Ext} {F : Forest} (h : extOkL X F = true) : ∀ l ∈ F.flatMap extLeaves, X l.1 l.2.1 = some l.2.2 := by
  intro l hl'
  obtain ⟨t, ht, hl⟩ := List.mem_flatMap.mp hl'
  clear hl'
  induction F with
  | nil => cases ht
  | cons t' ts ih =>
    simp only [extOkL, Bool.and_eq_true] at h
    rcases List.mem_cons.mp ht with rfl | ht
    · exact leaves_ok _ h.1 l hl
    · exact ih h.2 ht

/-- **The source text is a component when the external nonterminals are those of the parser `s`**
    (sec-grammar-notation-goal): the grammar matches it whole, and every external nonterminal of the match, wherever it is, is an
    answer of `s`. -/
def Component (S : Array Nat) (s : Side) (ts : Bool) : Prop :=
  ∃ Γ F, MatchT grammar S (s.answers S ts) (.ref goal) 0 [] (some (S.size, Γ, F)) ∧
    ∀ x a b, (x, a, b) ∈ F.flatMap extLeaves → s.answers S ts x a = some b

theorem component_iff {s : Side} : Component S s ts ↔
    ∃ Γ, Match grammar S (s.answers S ts) (.ref goal) 0 [] (some (S.size, Γ)) := by
  constructor
  · rintro ⟨Γ, F, h, -⟩
    exact ⟨Γ, h.toMatch⟩
  · rintro ⟨Γ, hm⟩
    obtain ⟨r, h, hr⟩ := hm.toMatchT
    clear hm
    cases r with
    | none => cases hr
    | some p =>
      obtain ⟨j, Γ', F⟩ := p
      simp only [strip, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact ⟨_, F, h, fun x a b hl => forest_ok (h.extLeaves rfl) _ hl⟩

/-! ## ts.lang, ts.lang-any-script -/

/-- **One parser reads the whole component** (ts.lang, ts.lang-any-script): the source text is accepted exactly if the grammar
    matches it with the answers of the TypeScript parser, if [TS] is true, and of the ECMAScript parser, if it is
    false, for every external nonterminal: both scripts and everything in the template. -/
theorem one_parser (h : codeOf source js tsS T = .ok o) :
    o = none ↔ Component (sourceOf source) (if isTsSource source then tsS else js) (isTsSource source) := by
  rw [component_iff]
  exact (command_code h).1

/-- **ts.lang**: when [TS] is true, the component is accepted exactly if the grammar matches it with the TypeScript parser for
    every script, expression, pattern, parameter list and declaration; and what the ECMAScript parser answers
    does not matter, so TypeScript syntax is accepted wherever the TypeScript parser reads it. -/
theorem ts_lang (hts : isTsSource source = true) :
    (codeOf source js tsS T = .ok o → (o = none ↔ Component (sourceOf source) tsS true)) ∧
      ∀ js', codeOf source js' tsS T = codeOf source js tsS T := by
  refine ⟨fun h => ?_, fun js' => ?_⟩
  · have := one_parser h; rwa [hts] at this
  · unfold codeOf; rw [hts]; rfl

/-- **ts.lang-any-script**: in a source text that begins with a text without a `lang` attribute in any `script` start tag
    outside HTML comments (`Silent`), followed by a `script` start tag with `lang` and the value `v` (`LangTag`), that tag
    decides for the whole component: every script and every template expression is read by the TypeScript parser if `v`
    is `ts`, and by the ECMAScript parser if it is not. It does not matter which script the tag begins, nor what follows,
    such as another script with another `lang` attribute. Without such a tag, the ECMAScript parser reads everything. -/
theorem lang_decides {p : List Nat} (hp : Silent p) :
    (∀ z v rest, LangTag z v → (preprocess (stringToCps source)).text = p ++ (Pkg00Front03.scriptOpen ++ z ++ 62 :: rest) →
      codeOf source js tsS T = codeWith (sourceOf source) (decide (v = [116, 115])) js tsS T ∧
      (codeOf source js tsS T = .ok o → (o = none ↔ Component (sourceOf source)
        (if v = [116, 115] then tsS else js) (decide (v = [116, 115]))))) ∧
    ((preprocess (stringToCps source)).text = p →
      codeOf source js tsS T = codeWith (sourceOf source) false js tsS T) := by
  constructor
  · intro z v rest hz e
    have h1 : isTsSource source = decide (v = [116, 115]) := by
      unfold isTsSource; rw [e]; exact first_lang_decides hp hz rest
    refine ⟨by unfold codeOf; rw [h1], fun h => ?_⟩
    have := one_parser h
    rw [h1] at this
    simpa using this
  · intro e
    have h1 : isTsSource source = false := by unfold isTsSource; rw [e]; exact no_lang_false hp
    unfold codeOf; rw [h1]

/-! ## The places of the JavaScript -/

/-- `js_parse_error` is the code, whatever notation.syntax-error.ts-retry says. -/
theorem code_js (h : codeOf source js tsS T = .ok o)
    (hf : let s := if isTsSource source then tsS else js
      firstCode (sourceOf source) (s.answers (sourceOf source) (isTsSource source)) (isTsSource source) s.early.declOracle =
        some "js_parse_error") : o = some "js_parse_error" := by
  have hc := (command_code h).2 _ hf
  exact Classical.byCases hc.1 hc.2

/-- **The places of a component that require JavaScript** (sec-template-expressions, sec-script-element), with the external
    nonterminal that reads it and the position `q` where it begins; for `@SnippetParameters`, the position after its `(`.
    In an expression tag, a block tag, a clause, a special tag, a declaration tag and a snippet block, inside every open
    construct (`Open`), and in a script at the top level that has an end tag (`ScriptAt`), there is no condition on the rest
    of the source text. Everywhere else, in an attribute, a spread attribute and an attach tag (`reached`), Match reaches
    `x` at `q`, the source text stops being matchable there, and this is its only error condition: with more than one, the
    code is that of one of them (sec-grammar-notation-syntax-errors). -/
inductive JsPlace (S : Array Nat) (X : Ext) (ts : Bool) (D : DeclOracle) : External → Nat → Prop
  | tag {κ : Kind} {t u : Nat} : Open S X D t κ → Pkg00Front05.ExprTagAt S X D t u → u < S.size → JsPlace S X ts D .expression u
  | script {t c k : Nat} : Pkg00Front06.ScriptAt S X D t c → c ≤ k → Pkg00Front06.EndTagAt S k → JsPlace S X ts D .program c
  | block {κ : Kind} {t u q : Nat} {kw : List Nat} {y : External} : Open S X D t κ → Tag S t u 35 → ExprTag kw y →
      litAt S false kw u = true → u + kw.length < q → WsRun S (u + kw.length) q → JsPlace S X ts D y q
  | elseIf {t u w q : Nat} : OpenAt S X D t .ifMain → Tag S t u 58 → litAt S false kElse u = true → WsRun S (u + 5) w →
      u + 5 < w → litAt S false [105, 102] w = true → w + 2 < q → WsRun S (w + 2) q → JsPlace S X ts D .expression q
  | key {κ : Kind} {t u i e f v q : Nat} : Open S X D t κ → Tag S t u 35 → litAt S false kEach u = true →
      ExprRead S X .eachBlockExpression (u + 5) i → ContextRead S X i e → IndexRead S X e f → WsRun S f v →
      S[v]? = some 40 → WsRun S (v + 1) q → JsPlace S X ts D .expression q
  | special {κ : Kind} {t u k r q : Nat} {w : String} : Open S X D t κ → Tag S t u 64 → hasAt S (u + 1) w = true →
      (X .expression r = none → SpecialParse S X u k w .expression q) → q < S.size → JsPlace S X ts D .expression r
  | pattern {t q k : Nat} : PatternPlace S X D t q → S[q]? = some 123 ∨ S[q]? = some 91 → BracketAt S q (.closed k) →
      JsPlace S X ts D .pattern q
  | parameters {κ : Kind} {t u v w e : Nat} : Open S X D t κ → SnippetTag S t u → NameRead S X u v → ParenAt S ts v w →
      S[w]? = some 40 → Balanced S (w + 1) e → S[e]? = some 41 → JsPlace S X ts D .snippetParameters (w + 1)
  | declaration {κ : Kind} {t u : Nat} : Open S X D t κ → S[t]? = some 123 → WsRun S (t + 1) u →
      WordAt S X u "let" ∨ WordAt S X u "const" ∨ WordAt S X u "type" → JsPlace S X ts D .lexicalDeclaration u
  | reached {s : List (Nat × Nat)} {Δ : Env} {x : External} {q : Nat} : Reaches S X s (.ext x) q Δ →
      x = .program ∨ x = .expression ∨ x = .eachBlockExpression → ErrorAt S X D (extFailPos S q) →
      (∀ c, Condition S X ts (extFailPos S q) c ∨ TagCondition S X (extFailPos S q) c → c = "js_parse_error") →
      JsPlace S X ts D x q

/-- The parser rejects the text that `x` reads at `q`; a declaration fails before the end of the source text
    (sec-externallexicaldeclaration). -/
def Rejects (S : Array Nat) (X : Ext) (P : Parser) (q : Nat) : External → Prop
  | .lexicalDeclaration => ∃ p, p < S.size ∧ P.statement q = .fails p
  | .snippetParameters => P.parameters q = none
  | x => X x q = none

variable {X : Ext} {P : Parser} {x : External} {q e : Nat}

/-- **JavaScript that the parser rejects gives `js_parse_error`**, at every place (notation.syntax-error.js-parse-error). -/
theorem js_place_code (hA : Answers S X) (hU : Unicode S X) (hD : DeclarationsBy S X P) (hP : ParametersBy S ts X P)
    (hR : Pkg00Front04.Reads S X P) (h : JsPlace S X ts P.declOracle x q) (hr : Rejects S X P q x) :
    firstCode S X ts P.declOracle = some "js_parse_error" := by
  cases h with
  | tag ho ht hu =>
    exact Pkg00Front05.expression_tag_bad ht.brace ht.space ht.marker hA ho ht.noDecl ht.noError hr hu
  | script hs hk he =>
    exact Pkg00Front06.script_code hA hs hr hk ((Pkg10TemplateTags01.hasAt_iff _ _ _).mpr he.1) he.get.1
  | block ho ht hk hl hlt hq => exact bad_expression hA (.block ho ht hk hl hlt hq (by cases hk <;> exact hr))
  | elseIf ho ht hl hw hlt hl2 h1 h2 => exact bad_expression hA (.elseIf ho ht hl hw hlt hl2 h1 h2 hr)
  | key ho ht hl he hc hi hv h40 hq => exact bad_expression hA (.key ho ht hl he hc hi hv h40 hq hr)
  | special ho ht hw h hq => exact bad_expression hA (.special ho ht hw (h hr) hq)
  | pattern hp h1 hb =>
    obtain ⟨o, -, h2, -, -, -, h3⟩ := pattern_brackets (ts := ts) hA hU hp hr h1
    exact h3 _ (h2 _ hb).symm
  | parameters ho ht hn hw h40 hb he => exact bad_parameters hA hP ho ht hn hw h40 hb he hr
  | declaration ho hb hw hword =>
    obtain ⟨p, h1, h2⟩ := hr
    exact (declaration_code hA hD hR ho hb hw hword h2).2 h1
  | reached h he hE hu =>
    exact js_parse_error_default hA.sound h he (by rcases he with rfl | rfl | rfl <;> exact hr) hE hu

/-- `js_place_code` on what the command computes. -/
theorem place_code (h : codeOf source js tsS T = .ok o)
    (hp : let s := if isTsSource source then tsS else js
      JsPlace (sourceOf source) (s.answers (sourceOf source) (isTsSource source)) (isTsSource source) s.early.declOracle x q ∧
        Rejects (sourceOf source) (s.answers (sourceOf source) (isTsSource source)) s.early q x) : o = some "js_parse_error" := by
  obtain ⟨h1, h2, h3, h4, h5, -, -⟩ := note_setting source h
  exact code_js h (js_place_code h1 h2 h3 h4 h5 hp.1 hp.2)

/-! ## ts.no-lang -/

/-- **TypeScript syntax is not accepted when [TS] is false** (ts.no-lang): the component is accepted exactly if the grammar matches
    it with the ECMAScript parser for every script and template expression, whatever the TypeScript parser reads. -/
theorem not_accepted (hts : isTsSource source = false) (h : codeOf source js tsS T = .ok o) :
    o = none ↔ Component (sourceOf source) js false := by
  have := one_parser h; rwa [hts] at this

/-- **ts.no-lang**: the code of TypeScript syntax when [TS] is false is `js_parse_error`.
    - Where the ECMAScript parser rejects a script, an expression, a pattern, a parameter list or a declaration
      (`JsPlace`), as `let x: number` in a script or `{(x as T)}`.
    - Where the ECMAScript parser reads a text that ends before the TypeScript syntax, so that a literal of a tag is missing after it
      (`Absent`), as `{#each a as b: T}`, `{x as T}` and `{#snippet f<T>(a: T)}`: the component is matched
      with [TS] true and contains TypeScript syntax (`Typed`).
    - The same for every source text whose code before the second match is one of the two to which
      notation.syntax-error.ts-retry applies. -/
theorem ts_syntax_code (hts : isTsSource source = false) (h : codeOf source js tsS T = .ok o) :
    let S := sourceOf source
    let X := js.answers S false
    let D := js.early.declOracle
    (∀ x q, JsPlace S X false D x q → Rejects S X js.early q x → o = some "js_parse_error") ∧
    (∀ t, Absent S X D false t → Typed S (tsS.answers S true) T → o = some "js_parse_error") ∧
    ∀ c, firstCode S X false D = some c → c = "expected_token" ∨ c = "js_parse_error" → Typed S (tsS.answers S true) T →
      o = some "js_parse_error" := by
  intro S X D
  have third : ∀ c, firstCode S X false D = some c → c = "expected_token" ∨ c = "js_parse_error" →
      Typed S (tsS.answers S true) T → o = some "js_parse_error" := by
    intro c hc h1 h2
    have h' := h
    unfold codeOf at h'
    rw [hts] at h'
    exact ((command_code h').2 c hc).1 ⟨h1, rfl, h2⟩
  refine ⟨fun x q hp hr => ?_, fun t ha ht => ?_, third⟩
  · refine place_code (x := x) (q := q) h ?_
    rw [hts]
    exact ⟨hp, hr⟩
  · have h' := h
    unfold codeOf at h'
    rw [hts] at h'
    exact third _ (absent_literal (note_setting source h').1 ha) (.inl rfl) ht

/-! ## scope.expr.strict, scope.assign.invalid-target -/

/-- The end of the text from `q` that the grammar of ECMA-262 alone gives for `x` (sec-external-nonterminals-ecmascript-parser). -/
def Side.reads (s : Side) (q : Nat) : External → Option Nat
  | .lexicalDeclaration => match s.parser.statement q with
    | .declaration e => some e
    | _ => none
  | .snippetParameters => s.parser.parameters q
  | x => s.ext x q

/-- The external nonterminals of ECMAScript code (sec-external-nonterminals). -/
def isEcma : External → Bool
  | .expression | .eachBlockExpression | .pattern | .snippetParameters | .lexicalDeclaration | .program => true
  | _ => false

/-- A text with an early error is rejected, although the grammar of ECMA-262 matches it. -/
theorem violation_rejected {s : Side} (hx : isEcma x = true) (hr : s.reads q x = some e) (hv : Violation s.found x q e)
    (hin : ∀ f ∈ s.found x q e, f.pos < S.size) : Rejects S (s.answers S ts) s.early q x := by
  have other : ∀ y, s.ext y q = some e → Violation s.found y q e → guardExt S (applyEarly moduleCode s.found s.ext) y q = none := by
    intro y h1 h2
    unfold guardExt
    rw [violation_none h1 h2]
  cases x with
  | lexicalDeclaration =>
    unfold Side.reads at hr
    simp only at hr
    split at hr
    · rename_i d hd
      cases hr
      obtain ⟨f, hf, h⟩ := violation_declaration hd hv
      exact ⟨f.pos, hin f hf, h⟩
    · cases hr
  | snippetParameters => exact violation_parameters hr hv
  | expression | eachBlockExpression | pattern | program => exact other _ hr hv
  | _ => cases hx

/-- **scope.expr.strict** and **scope.assign.invalid-target**: a component in which some JavaScript has an early error of
    strict mode code, of module code or of all code, or an assignment with a target that ECMA-262 does not allow
    (`Violation`), is rejected with `js_parse_error`, at every place of a script or of the template
    (`JsPlace`), with [TS] true or false, although the text matches the grammar of ECMA-262. -/
theorem early_error (h : codeOf source js tsS T = .ok o) (hx : isEcma x = true)
    (hp : let s := if isTsSource source then tsS else js
      JsPlace (sourceOf source) (s.answers (sourceOf source) (isTsSource source)) (isTsSource source) s.early.declOracle x q ∧
        s.reads q x = some e ∧ Violation s.found x q e ∧ ∀ f ∈ s.found x q e, f.pos < (sourceOf source).size) :
    o = some "js_parse_error" :=
  place_code h ⟨hp.1, violation_rejected hx hp.2.1 hp.2.2.1 hp.2.2.2⟩

/-- What was found in a text contains no early error of a component: no construct that a rule forbids, and only assignments
    whose target ECMA-262 allows (scope.expr.strict, scope.assign.invalid-target). -/
def Clean (l : List Found) : Prop :=
  ∀ f ∈ l, (∀ r, f.finding ≠ .rule r) ∧ ∀ op t, f.finding = .assignment op t → Allowed moduleCode op t

/-- `Clean` is the contrary of `Violation`. -/
theorem clean_iff {F : Findings} : Clean (F x q e) ↔ ¬ Violation F x q e := by
  constructor
  · rintro h ⟨f, hf, ⟨r, h1⟩ | ⟨op, t, h1, h2⟩⟩
    · exact (h f hf).1 r h1
    · exact h2 ((h f hf).2 op t h1)
  · exact fun h f hf => ⟨fun r h1 => h ⟨f, hf, .inl ⟨r, h1⟩⟩,
      fun op t h1 => Classical.byContradiction fun h2 => h ⟨f, hf, .inr ⟨op, t, h1, h2⟩⟩⟩

/-- Where the parser begins to read in the match of `x` at `a`: at `a`, and for `@SnippetParameters` after the `(`, which white space
    and, when [TS] is true, type parameters can precede (sec-externalsnippetparameters). -/
inductive ReadFrom (S : Array Nat) (ts : Bool) (a : Nat) : External → Nat → Prop
  | here {x : External} : x ≠ .snippetParameters → ReadFrom S ts a x a
  | list {m : Nat} : WsRun S a m → S[m]? = some 40 → ReadFrom S ts a .snippetParameters (m + 1)
  | typed {c m : Nat} : ts = true → S[a]? = some 60 → bracketScan S (S.size + 1) (a + 1) [.angle] = .close c →
      WsRun S (c + 1) m → S[m]? = some 40 → ReadFrom S ts a .snippetParameters (m + 1)

/-- An answer of the parser with the early errors is one of the grammar alone, and the text has no early error. -/
theorem answer_clean {s : Side} {a b : Nat} (hx : isEcma x = true) (h : s.answers S ts x a = some b) :
    ∃ q, ReadFrom S ts a x q ∧ s.reads q x = some b ∧ Clean (s.found x q b) := by
  have other : ∀ y, guardExt S (applyEarly moduleCode s.found s.ext) y a = some b → s.ext y a = some b ∧ Clean (s.found y a b) := by
    intro y hy
    have : applyEarly moduleCode s.found s.ext y a = some b := by
      unfold guardExt at hy
      split at hy
      · split at hy
        · rename_i j hj _
          cases hy; exact hj
        · cases hy
      · cases hy
    have hs : s.ext y a = some b := (applyEarly_iff.mp this).1
    refine ⟨hs, clean_iff.mpr fun hv => ?_⟩
    exact absurd this (by rw [violation_none hs hv]; simp)
  have params : ∀ {k}, Pkg10TemplateTags01.ParameterListAt S s.early k b → ∃ m, WsRun S k m ∧ S[m]? = some 40 ∧
      s.parser.parameters (m + 1) = some b ∧ Clean (s.found .snippetParameters (m + 1) b) := by
    rintro k ⟨m, h1, h2, h3, -⟩
    have hp : s.parser.parameters (m + 1) = some b := by
      unfold Side.early parserEarly at h3
      simp only at h3
      split at h3
      · rename_i d hd
        split at h3
        · cases h3
        · cases h3; exact hd
      · cases h3
    refine ⟨m, h1, h2, hp, clean_iff.mpr fun hv => ?_⟩
    have := violation_parameters hp hv
    unfold Side.early at h3
    exact absurd h3 (by rw [this]; simp)
  cases x with
  | lexicalDeclaration =>
    have h' : Pkg10TemplateTags01.externalLexicalDeclaration S (guardExt S (applyEarly moduleCode s.found s.ext)) s.early a = some b := h
    obtain ⟨-, h1, -⟩ := (Pkg10TemplateTags01.externalLexicalDeclaration_iff _ _ _ _ _).mp h'
    have hd : s.parser.statement a = .declaration b := by
      unfold Side.early parserEarly at h1
      simp only at h1
      split at h1
      · rename_i d hd
        split at h1
        · cases h1
        · cases h1; exact hd
      · exact h1
    refine ⟨a, .here (by simp), by unfold Side.reads; simp only [hd], clean_iff.mpr fun hv => ?_⟩
    obtain ⟨f, -, hf⟩ := violation_declaration hd hv
    unfold Side.early at h1
    exact absurd h1 (by rw [hf]; simp)
  | snippetParameters =>
    have h' : Pkg10TemplateTags01.externalSnippetParameters S ts s.early a = some b := h
    rcases (Pkg10TemplateTags01.externalSnippetParameters_iff _ _ _ _ _).mp h' with ⟨-, h1⟩ | ⟨⟨h1, h2⟩, c, h3, -, h4⟩
    · obtain ⟨m, h1, h2, h3, h4⟩ := params h1
      exact ⟨m + 1, .list h1 h2, h3, h4⟩
    · obtain ⟨m, h5, h6, h7, h8⟩ := params h4
      exact ⟨m + 1, .typed h1 h2 h3 h5 h6, h7, h8⟩
  | expression | eachBlockExpression | pattern | program => exact ⟨a, .here (by simp), other _ h⟩
  | _ => cases hx

/-- **No component contains an early error** (scope.expr.strict, scope.assign.invalid-target): in an accepted component, the text
    of every script, expression, pattern, parameter list and declaration, wherever it is, matches the grammar of ECMA-262 and has none,
    and every assignment in it has a target that ECMA-262 allows. -/
theorem accepted_clean (h : codeOf source js tsS T = .ok none) :
    let s := if isTsSource source then tsS else js
    let S := sourceOf source
    let ts := isTsSource source
    ∃ Γ F, MatchT grammar S (s.answers S ts) (.ref goal) 0 [] (some (S.size, Γ, F)) ∧
      ∀ x a b, (x, a, b) ∈ F.flatMap extLeaves → isEcma x = true →
        ∃ q, ReadFrom S ts a x q ∧ s.reads q x = some b ∧ Clean (s.found x q b) := by
  obtain ⟨Γ, F, h1, h2⟩ := (one_parser h).mp rfl
  exact ⟨Γ, F, h1, fun x a b hl hx => answer_clean hx (h2 x a b hl)⟩

/-! ## scope.expr.tag-start -/

/-- **scope.expr.tag-start**, what is read: a tag that begins, after `{` and white space, with `#`, `:`, `@`, or `/` not followed by
    `/` or `*`, is no expression tag, whatever expression follows; it is read as a block or a special tag, or
    it is no node. -/
theorem tag_start {i a : Nat} (hX : ExtSound External.mayBeEmpty S X) (hi : S[i]? = some 123) (hw : WsRun S (i + 1) a)
    (h : Pkg02Markup01.ReservedStart S a) (Γ : Env) :
    Match grammar S X (.ref NT.ExpressionTag) i Γ none ∧ ∀ r, Match grammar S X (.ref NT.Node) i Γ (some r) ↔
      Match grammar S X (.ref NT.Block) i Γ (some r) ∨
        (Match grammar S X (.ref NT.Block) i Γ none ∧ Match grammar S X (.ref NT.SpecialTag) i Γ (some r)) :=
  ⟨Pkg02Markup01.reserved_not_expression hi hw h Γ, Pkg02Markup01.reserved_node hX hi hw h Γ⟩

/-- **scope.expr.tag-start**, the code: `{/`, as in `{/a/.test(s)}`, where the innermost open construct is no block, is rejected with
    `block_unexpected_close`, whatever follows, also where the parser reads an expression there. -/
theorem tag_start_close {κ : Kind} {t u : Nat} :
    let s := if isTsSource source then tsS else js
    let S := sourceOf source
    Open S (s.answers S (isTsSource source)) s.early.declOracle t κ → κ = .root ∨ κ = .element ∨ κ = .regular → Tag S t u 47 →
      S[u + 1]? ≠ some 47 → S[u + 1]? ≠ some 42 → blockCodeOf source js tsS = some "block_unexpected_close" := by
  intro s S ho hk ht h1 h2
  unfold blockCodeOf
  exact close_unexpected (Pkg10TemplateTags02.tag_answers _ _ _ _) ho ht h1 h2 hk

/-- **scope.expr.tag-start**, what avoids it: a tag that begins with `(`, or with a comment, is an expression tag wherever a node is
    read, if an expression is read there and `}` follows, as `{(/a/).test(s)}`. -/
theorem parenthesized {i a b z : Nat} (hA : Answers S X) (hi : S[i]? = some 123) (hw : WsRun S (i + 1) a)
    (h : S[a]? = some 40 ∨ S[a]? = some 47 ∧ (S[a + 1]? = some 47 ∨ S[a + 1]? = some 42)) (he : X .expression a = some b)
    (hw' : WsRun S b z) (hz : S[z]? = some 125) (Γ : Env) :
    MatchT grammar S X (.ref NT.Node) i Γ
      (some (z + 1, Γ, [.node NT.Node i (z + 1) [.node NT.ExpressionTag i (z + 1) [.ext .expression a b]]])) := by
  refine Pkg02Markup03.expressionTag_accepted hA.sound hi hw ?_ he hw' hz ?_ Γ
  · rintro (h1 | h1 | h1 | ⟨h1, h2, h3⟩) <;> rcases h with h | ⟨h, h'⟩ <;> rw [h] at h1 <;> cases h1
    exact h'.elim h2 h3
  · intro b' z' hd
    exfalso
    rcases h with h | ⟨h, -⟩ <;>
    · have := (decl_marker (D := fun _ => none) hA h (by decide)).1
      rw [this] at hd; cases hd

end SvelteSyntax.Pkg03Scoping08
