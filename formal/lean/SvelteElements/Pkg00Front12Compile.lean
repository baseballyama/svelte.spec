/-
  Annex D.12 (SvelteElements), package 00-front-12: the outcome of the compiler for a source text
  (sec-compiler-conformance, sec-extensions).

  `compile` is the whole early phase: preprocessing, the grammar, the abstract syntax, the end tags,
  and `earlyVerdict`; `compileModule` is that of a Svelte module. `Required` and `ModRequired` say for
  which codes the clauses require a compile error. The theorems of this file state the
  requirements: conformance.compiler.accept (`compile_accept`, `module_accept`), conformance.compiler.reject
  (`compile_reject`, `module_reject`), conformance.compiler.error-code (`compile_code`, `compile_code_only`,
  `module_code`, `module_code_only`) and conformance.extensions.no-extra-syntax (`no_extra_syntax`,
  `module_no_extra_syntax`).

  The external parts of the specification are parameters: the answers of the external nonterminals and
  the syntax trees of the ECMAScript parser, Unicode, and the HTML tables.
-/
import SvelteElements.Pkg00Front12Verdict
import SvelteElements.Pkg00Front12Module
import SvelteSyntax.Pkg00Front12
import SvelteStatic.UnifiedEarly
import SvelteStatic.Pkg02Markup06Command
import SvelteStatic.Pkg00Front12Closed
import SvelteSyntax.Pkg09ControlFlow01Theorems

namespace SvelteElements.Pkg00Front12

open SvelteCore SvelteStatic SvelteStatic.Unified SvelteStatic.Es
open SvelteSyntax (Ext ExtSound Match NamedRefs)
open SvelteSyntax.Generated (grammar goal)
open SvelteSyntax.Full (DeclOracle)
open SvelteSyntax.Pkg00Front04 (TsNodes Typed retry retry_iff)
open SvelteSyntax.Pkg00Front12 (ErrorCondition syntaxCode firstCode)
open SvelteStatic.Pkg00Front12 (constructFull_closed encoded_source storeCode legacyCode slotCode bindCode)
open SvelteStatic.Pkg02Markup06 (CloseError closing closing_error_iff tags run start Pending
  StopsClosing LastClosed)

/-- What the compiler does with a source text (sec-compiler-conformance): it accepts it, or it
    rejects it with a code. Where several errors apply, the one that is reported is
    implementation-defined; the model reports the first of its list. -/
inductive Outcome where
  | accepted
  | rejected (code : String)
deriving Repr, DecidableEq

/-- The outcome for the codes of the errors that apply. -/
def outcome : List String → Outcome
  | [] => .accepted
  | k :: _ => .rejected k

/-! ## Components -/

/-- The source text of a component, with the answers of the external parts: `ts` is [TS], `X` and `XT`
    are the answers of the external nonterminals for [TS] and for [TS] true, `T` the TypeScript syntax in
    what they match, `D` the answers of the ECMAScript parser for declaration tags, `F` its answers for the `/>` of a self-closing tag
    (markup.error.expression-runs-on), and `facts` the
    syntax trees and the options of `earlyVerdict`. -/
structure Source where
  input : List Nat
  ts : Bool
  refs : NamedRefs
  X : Ext
  XT : Ext
  T : TsNodes
  D : DeclOracle
  F : SvelteSyntax.Pkg02Markup01.SlashOracle
  facts : CompInput

namespace Source

/-- The code points of the source text after preprocessing (sec-preprocesscomponentsource). -/
def S (s : Source) : Array Nat := sourceOf s.input

/-- The answers for the second match (notation.syntax-error.ts-retry): there is one when [TS] is false. -/
def second (s : Source) : Option Ext := if s.ts then none else some s.XT

/-- The abstract syntax of the source text, if the grammar matches it. -/
def component (s : Source) : Option Component :=
  SvelteSyntax.Full.constructFull (buildCtx s.input s.ts s.refs s.facts.u.syntax.toJsSyntax) s.X

/-- **The source text is matched by the goal symbol** (sec-grammar-notation-goal,
    notation.grammar.whole-input). -/
def Matched (s : Source) : Prop :=
  ∃ Γ, Match grammar s.S s.X (.ref goal) 0 [] (some (s.S.size, Γ))

/-- The codes of the errors of the source text. -/
def codes (s : Source) : List String :=
  match s.component with
  | none => [(syntaxCode s.S s.X s.second s.T s.D s.F).getD "expected_token"]
  | some c =>
    (match closing c with
      | .error e => [e.code]
      | .ok _ => []) ++ (earlyVerdict s.facts c).map (·.name)

/-- **The compiler** (sec-compiler-conformance): the outcome of the early phase of a source text. This is
    what the subcommand `compile-verdict` runs. -/
def compile (s : Source) : Outcome := outcome s.codes

/-- The conditions on the external parts: the answers of the external nonterminals respect
    sec-external-nonterminals-conventions, and the syntax trees are those of a parser (`CompInput.Ok`). The abstract
    syntax has strings, so the source text has no lone surrogate (sec-source-text-encoding). -/
structure Ok (s : Source) : Prop where
  chars : ∀ c ∈ s.input, c.isValidChar
  ext : ExtSound SvelteSyntax.External.mayBeEmpty s.S s.X
  extTs : ExtSound SvelteSyntax.External.mayBeEmpty s.S s.XT
  facts : ∀ c, s.component = some c → s.facts.Ok c

end Source

/-- **The syntax errors of a source text that the grammar does not match**
    (sec-grammar-notation-syntax-errors), with their codes. -/
inductive SyntaxErr (s : Source) : String → Prop
  /-- a clause gives the code -/
  | clause {c} : ErrorCondition s.S s.X s.second.isNone s.D s.F c →
      ¬ ((c = "expected_token" ∨ c = "js_parse_error") ∧ s.ts = false ∧ Typed s.S s.XT s.T) → SyntaxErr s c
  /-- notation.syntax-error.expected-token: no clause gives a code -/
  | token : (∀ c, ¬ ErrorCondition s.S s.X s.second.isNone s.D s.F c) →
      ¬ (s.ts = false ∧ Typed s.S s.XT s.T) → SyntaxErr s "expected_token"
  /-- notation.syntax-error.ts-retry: the source text has TypeScript syntax without `lang="ts"` -/
  | typescript : s.ts = false → Typed s.S s.XT s.T →
      (ErrorCondition s.S s.X s.second.isNone s.D s.F "expected_token" ∨
        ErrorCondition s.S s.X s.second.isNone s.D s.F "js_parse_error" ∨
        ∀ c, ¬ ErrorCondition s.S s.X s.second.isNone s.D s.F c) → SyntaxErr s "js_parse_error"

/-- **HandleEndTag throws for the end tag `</N>`** (html.autoclose.end-tag-error,
    html.autoclose.end-tag-error-autoclosed): above the regular elements `P` with other names, the next open
    node is no regular element and does not have the name `N`. -/
inductive EndTagErr (c : Component) : String → Prop
  | invalid {us N vs s0 P stk} : tags [] c.fragment = us ++ .stop N :: vs → run start us = .ok s0 →
      s0.stack = P ++ stk → Pending P N → StopsClosing N stk → (¬ ∃ d, LastClosed start us N d) →
      EndTagErr c "element_invalid_closing_tag"
  | autoclosed {us N vs s0 P stk} : tags [] c.fragment = us ++ .stop N :: vs → run start us = .ok s0 →
      s0.stack = P ++ stk → Pending P N → StopsClosing N stk → (∃ d, LastClosed start us N d) →
      EndTagErr c "element_invalid_closing_tag_autoclosed"

/-- **An early error applies to a component** (sec-component-early-errors). -/
inductive ComponentErr (s : Source) (c : Component) : String → Prop
  | endTag {k} : EndTagErr c k → ComponentErr s c k
  | early {k : UCode} : EarlyErr s.facts c k → ComponentErr s c k.name

/-- **The clauses require a compile error with the code** for the source text: it is not matched and has
    a syntax error with this code, or it is matched and an early error applies to its abstract
    syntax. -/
inductive Required (s : Source) : String → Prop
  | «syntax» {k} : ¬ s.Matched → SyntaxErr s k → Required s k
  | early {c k} : s.component = some c → ComponentErr s c k → Required s k

variable {s : Source}

/-- The abstract syntax exists exactly for the source texts that the grammar matches. -/
theorem component_iff (ho : s.Ok) : (∃ c, s.component = some c) ↔ s.Matched := by
  rw [← Option.isSome_iff_exists]
  exact SvelteSyntax.Full.constructFull_iff _ _ ho.ext

theorem component_none (ho : s.Ok) : s.component = none ↔ ¬ s.Matched := by
  rw [← component_iff ho]
  cases s.component <;> simp

/-- What the grammar guarantees about the abstract syntax: every open element is closed at the end of its
    block, and the nesting selectors of a rule have different spans. No theorem of this file needs it as a hypothesis. -/
theorem component_shape (ho : s.Ok) {c : Component} (h : s.component = some c) :
    closing c ≠ .error .unclosed ∧ ∀ t ∈ c.styles, SvelteStyle.Pkg17Styling03.distinctNesting t.sheet = true :=
  ⟨constructFull_closed (encoded_source ho.chars) h, SvelteStyle.Pkg17Styling03.constructFull_distinct _ _ ho.ext _ h⟩

theorem second_iff {P : Ext → Prop} : (∃ XT, s.second = some XT ∧ P XT) ↔ s.ts = false ∧ P s.XT := by
  unfold Source.second
  cases s.ts <;> simp

/-- The code of a source text that is not matched is the code of a syntax error. -/
theorem syntax_sound (ho : s.Ok) {k : String} (h : syntaxCode s.S s.X s.second s.T s.D s.F = some k) :
    SyntaxErr s k := by
  unfold syntaxCode at h
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
  have hT : ∀ XT, s.second = some XT → ExtSound SvelteSyntax.External.mayBeEmpty s.S XT := by
    intro XT h
    unfold Source.second at h
    split at h
    · cases h
    · cases h; exact ho.extTs
  obtain ⟨r1, r2⟩ := retry_iff (c := c) hT s.T
  rw [second_iff] at r1 r2
  by_cases hr : (c = "expected_token" ∨ c = "js_parse_error") ∧ s.ts = false ∧ Typed s.S s.XT s.T
  · rw [r1 hr]
    refine .typescript hr.2.1 hr.2.2 ?_
    rcases SvelteSyntax.Pkg00Front12.code_condition ho.ext hc with h | ⟨_, h⟩
    · rcases hr.1 with rfl | rfl
      · exact .inl h
      · exact .inr (.inl h)
    · exact .inr (.inr h)
  · rw [r2 hr]
    rcases SvelteSyntax.Pkg00Front12.code_condition ho.ext hc with h | ⟨rfl, h'⟩
    · exact .clause h hr
    · exact .token h' fun ht => hr ⟨.inl rfl, ht⟩

theorem endTag_iff {c : Component} (hc : closing c ≠ .error .unclosed) {k : String} :
    (∃ e, closing c = .error e ∧ e.code = k) ↔ EndTagErr c k := by
  constructor
  · rintro ⟨e, h, rfl⟩
    have he : e ≠ .unclosed := by rintro rfl; exact hc h
    obtain ⟨us, N, vs, s0, P, stk, h1, h2, h3, h4, h5, h6⟩ := (closing_error_iff he).mp h
    cases e with
    | invalid => exact .invalid h1 h2 h3 h4 h5 fun h => by cases h6.mpr h
    | autoclosed => exact .autoclosed h1 h2 h3 h4 h5 (h6.mp rfl)
    | unclosed => exact absurd rfl he
  · intro h
    cases h with
    | invalid h1 h2 h3 h4 h5 h6 =>
      exact ⟨.invalid, (closing_error_iff (by decide)).mpr
        ⟨_, _, _, _, _, _, h1, h2, h3, h4, h5, ⟨fun h => (by cases h), fun h => absurd h h6⟩⟩, rfl⟩
    | autoclosed h1 h2 h3 h4 h5 h6 =>
      exact ⟨.autoclosed, (closing_error_iff (by decide)).mpr
        ⟨_, _, _, _, _, _, h1, h2, h3, h4, h5, ⟨fun _ => h6, fun _ => rfl⟩⟩, rfl⟩

/-- Every code of the list is one that the clauses require. -/
theorem codes_sound (ho : s.Ok) {k : String} (h : k ∈ s.codes) : Required s k := by
  unfold Source.codes at h
  split at h
  · rename_i hn
    have hm := (component_none ho).mp hn
    rw [List.mem_singleton] at h
    cases hc : syntaxCode s.S s.X s.second s.T s.D s.F with
    | none => exact absurd ((SvelteSyntax.Pkg00Front12.syntaxCode_none_iff ho.ext).mp hc) hm
    | some c =>
      rw [hc] at h
      subst h
      exact .syntax hm (syntax_sound ho hc)
  · rename_i c hc
    rcases List.mem_append.mp h with h | h
    · split at h
      · rename_i e he
        rw [List.mem_singleton] at h
        exact .early hc (.endTag ((endTag_iff (component_shape ho hc).1).mp ⟨e, he, h.symm⟩))
      · cases h
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
      exact .early hc (.early (early_sound _ _ (ho.facts c hc) (component_shape ho hc).2 hk))

/-- The list is not empty where the clauses require an error. -/
theorem codes_complete (ho : s.Ok) {k : String} (h : Required s k) : s.codes ≠ [] := by
  unfold Source.codes
  cases h with
  | «syntax» hm _ => rw [(component_none ho).mpr hm]; simp
  | @early c k hc h =>
    rw [hc]
    cases h with
    | endTag h =>
      obtain ⟨e, he, _⟩ := (endTag_iff (component_shape ho hc).1).mpr h
      simp [he]
    | early h =>
      rcases early_complete _ _ (ho.facts c hc) (component_shape ho hc).2 h with h | ⟨_, _, _, _, _, h⟩ <;>
        · intro h0
          have h1 := (List.append_eq_nil_iff.mp h0).2
          rw [List.map_eq_nil_iff] at h1
          rw [h1] at h; cases h

theorem outcome_accepted {l : List String} : outcome l = .accepted ↔ l = [] := by
  cases l <;> simp [outcome]

theorem outcome_rejected {l : List String} {k : String} (h : outcome l = .rejected k) : k ∈ l := by
  cases l with
  | nil => cases h
  | cons a l => cases h; exact List.mem_cons_self ..

/-- Where the grammar does not match a source text, a syntax error applies to it
    (sec-grammar-notation-syntax-errors). -/
theorem unmatched_required (ho : s.Ok) (h : ¬ s.Matched) : ∃ k, Required s k := by
  cases hc : syntaxCode s.S s.X s.second s.T s.D s.F with
  | none => exact absurd ((SvelteSyntax.Pkg00Front12.syntaxCode_none_iff ho.ext).mp hc) h
  | some c => exact ⟨c, .syntax h (syntax_sound ho hc)⟩

/-- **The code of a source text that the grammar does not match** (sec-grammar-notation-syntax-errors): it is what
    `SvelteSyntax.Pkg00Front12.classify` gives for the farthest failures of Match, changed only by
    notation.syntax-error.ts-retry. So the theorems of that file that carry over the clauses of the chapters (`markup_code`,
    `block_code`, `continuation_code`, `style_code`, `default_code` and the others) are about the outcome of the compiler. -/
theorem compile_unmatched (ho : s.Ok) (h : ¬ s.Matched) : s.compile = .rejected (SvelteSyntax.Pkg00Front04.retry s.S s.second s.T
    (SvelteSyntax.Pkg00Front12.classify s.S s.X s.second.isNone s.D s.F
      (SvelteSyntax.Full.runL s.S s.X (SvelteSyntax.Generated.fuel s.S.size)).2)) := by
  have hn : firstCode s.S s.X s.second.isNone s.D s.F ≠ none := fun h0 =>
    h ((SvelteSyntax.Pkg00Front12.firstCode_none_iff ho.ext).mp h0)
  unfold Source.compile Source.codes
  rw [(component_none ho).mpr h]
  unfold syntaxCode
  unfold firstCode at hn ⊢
  generalize SvelteSyntax.Full.runL s.S s.X (SvelteSyntax.Generated.fuel s.S.size) = R at hn ⊢
  obtain ⟨r, fl⟩ := R
  simp only at hn ⊢
  split at hn
  · exact absurd rfl hn
  · rename_i hc
    rw [ite_eq_right hc]
    rfl

/-- **conformance.compiler.accept**: the compiler accepts exactly the source texts that the goal symbol
    matches and to whose abstract syntax no early error applies. Warnings are not mentioned: they
    change nothing (`early_severity`). -/
theorem compile_accept (ho : s.Ok) : s.compile = .accepted ↔
    s.Matched ∧ ∀ c, s.component = some c → ∀ k, ¬ ComponentErr s c k := by
  unfold Source.compile
  rw [outcome_accepted]
  constructor
  · intro h
    have hm : s.Matched := Classical.byContradiction fun hn =>
      let ⟨_, hk⟩ := unmatched_required ho hn
      codes_complete ho hk h
    exact ⟨hm, fun c hc k hk => codes_complete ho (.early hc hk) h⟩
  · rintro ⟨hm, h⟩
    refine List.eq_nil_iff_forall_not_mem.mpr fun k hk => ?_
    cases codes_sound ho hk with
    | «syntax» hn _ => exact hn hm
    | early hc hk => exact h _ hc _ hk

/-- **conformance.compiler.reject**: the compiler rejects exactly the source texts that the goal symbol does
    not match and those to which an early error applies. -/
theorem compile_reject (ho : s.Ok) : (∃ k, s.compile = .rejected k) ↔
    ¬ s.Matched ∨ ∃ c, s.component = some c ∧ ∃ k, ComponentErr s c k := by
  have h : (∃ k, s.compile = .rejected k) ↔ s.compile ≠ .accepted := by
    cases s.compile <;> simp
  rw [h, Ne, compile_accept ho]
  simp only [Classical.not_and_iff_not_or_not, Classical.not_forall, Classical.not_not, exists_prop]

/-- **conformance.compiler.error-code**: the code of a rejection is the code of an error that the clauses
    require for the source text. -/
theorem compile_code (ho : s.Ok) {k : String} (h : s.compile = .rejected k) : Required s k :=
  codes_sound ho (outcome_rejected h)

/-- **conformance.compiler.error-code**: where the clauses require errors with one code only, the compiler
    reports this code. -/
theorem compile_code_only (ho : s.Ok) {k : String} (h : Required s k) (hu : ∀ k', Required s k' → k' = k) :
    s.compile = .rejected k := by
  cases hc : s.compile with
  | accepted => exact absurd (outcome_accepted.mp hc) (codes_complete ho h)
  | rejected k' => rw [hu _ (compile_code ho hc)]

/-- **conformance.extensions.no-extra-syntax**: no source text that the specification rejects is accepted. -/
theorem no_extra_syntax (ho : s.Ok) (h : ¬ s.Matched ∨ ∃ k, Required s k) : s.compile ≠ .accepted := by
  intro ha
  rcases h with h | ⟨k, h⟩
  · exact h ((compile_accept ho).mp ha).1
  · exact codes_complete ho h (outcome_accepted.mp ha)

/-- The example of conformance.extensions.no-extra-syntax, `{#unless x}`: a block tag `{#` with a name that is none
    of the block names is rejected, in every open construct (block.unknown-type), for every source text. -/
theorem unknown_block_rejected (ho : s.Ok) {t u : Nat} {κ : SvelteSyntax.Pkg09ControlFlow01.Kind}
    (hd : ∀ i j, s.X .lexicalDeclaration i = some j → SvelteSyntax.Int.declWordInt s.S s.X i = true)
    (h : SvelteSyntax.Pkg09ControlFlow01.Open s.S s.X s.D t κ)
    (ht : SvelteSyntax.Pkg09ControlFlow01.Tag s.S t u 35)
    (hn : ∀ n ∈ ["if", "each", "await", "key", "snippet"], SvelteSyntax.Errors.hasAt s.S (u + 1) n = false) :
    s.compile ≠ .accepted := by
  refine no_extra_syntax ho (.inl fun hm => ?_)
  have h1 := SvelteSyntax.Pkg09ControlFlow01.unknown_type (XTs := none) ⟨ho.ext, hd⟩ h ht hn
  rw [(SvelteSyntax.Pkg09ControlFlow01.syntaxErrorBlk_none_iff _ _ none s.D ho.ext).mpr hm] at h1
  cases h1

/-- **From the classifier of the chapters to the compiler**: where `classify` gives the code of
    `Pkg09ControlFlow01.classifyBlk` (`block_code` and `defaults_code` say where), a code that is proved for
    `syntaxErrorBlk` is that of the outcome of the compiler. notation.syntax-error.ts-retry changes only the two codes that
    the hypotheses exclude. -/
theorem carried_code (ho : s.Ok) {c : String}
    (hc : let fl := (SvelteSyntax.Full.runL s.S s.X (SvelteSyntax.Generated.fuel s.S.size)).2
      SvelteSyntax.Pkg00Front12.classify s.S s.X s.second.isNone s.D s.F fl =
        SvelteSyntax.Pkg09ControlFlow01.classifyBlk s.S s.X s.second.isNone s.D fl)
    (h : (SvelteSyntax.Pkg09ControlFlow01.syntaxErrorBlk s.S s.X s.second s.D).map (·.code) = some c)
    (h1 : c ≠ "expected_token") (h2 : c ≠ "js_parse_error") : s.compile = .rejected c := by
  have hm : ¬ s.Matched := fun hm => by
    rw [(SvelteSyntax.Pkg09ControlFlow01.syntaxErrorBlk_none_iff _ _ s.second s.D ho.ext).mpr hm] at h
    cases h
  rw [compile_unmatched ho hm]
  dsimp only at hc
  rw [hc]
  unfold SvelteSyntax.Pkg09ControlFlow01.syntaxErrorBlk SvelteSyntax.Pkg09ControlFlow01.syntaxErrorBlkWith at h
  generalize SvelteSyntax.Generated.fuel s.S.size = n at h ⊢
  generalize SvelteSyntax.Full.runL s.S s.X n = R at h ⊢
  obtain ⟨r, fl⟩ := R
  dsimp only at h ⊢
  split at h
  · cases h
  · simp only [Option.map_some, Option.some.injEq] at h
    generalize SvelteSyntax.Pkg09ControlFlow01.classifyBlk s.S s.X s.second.isNone s.D fl = d at h ⊢
    have hd : d = c := by
      unfold SvelteSyntax.Full.tsRetry at h
      split at h
      · split at h
        · split at h
          · split at h
            · exact absurd h.symm h2
            · exact h
          · exact h
        · exact h
      · exact h
    subst hd
    unfold SvelteSyntax.Pkg00Front04.retry
    split
    · rfl
    · simp [h1, h2]

/-- The example of conformance.extensions.no-extra-syntax with its code, `expected_block_type`, for a source text in which no
    clause of another chapter applies to the failing paths. -/
theorem unknown_block_code (ho : s.Ok) {t u : Nat} {κ : SvelteSyntax.Pkg09ControlFlow01.Kind}
    (hd : ∀ i j, s.X .lexicalDeclaration i = some j → SvelteSyntax.Int.declWordInt s.S s.X i = true)
    (h : SvelteSyntax.Pkg09ControlFlow01.Open s.S s.X s.D t κ)
    (ht : SvelteSyntax.Pkg09ControlFlow01.Tag s.S t u 35)
    (hn : ∀ n ∈ ["if", "each", "await", "key", "snippet"], SvelteSyntax.Errors.hasAt s.S (u + 1) n = false)
    (hc : let fl := (SvelteSyntax.Full.runL s.S s.X (SvelteSyntax.Generated.fuel s.S.size)).2
      SvelteSyntax.Pkg00Front12.classify s.S s.X s.second.isNone s.D s.F fl =
        SvelteSyntax.Pkg09ControlFlow01.classifyBlk s.S s.X s.second.isNone s.D fl) :
    s.compile = .rejected "expected_block_type" :=
  carried_code ho hc (SvelteSyntax.Pkg09ControlFlow01.unknown_type ⟨ho.ext, hd⟩ h ht hn) (by decide) (by decide)

/-! ## Svelte modules -/

/-- **The compiler for a Svelte module** (sec-svelte-modules): `m` is the module with the trees of the
    ECMAScript parser, or `none` where that parser does not match the source text. This is what the
    subcommand `compile-verdict` runs. -/
def moduleCodes : Option ModInput → List String
  | none => ["js_parse_error"]
  | some i => (moduleVerdict i).map (·.name)

def compileModule (m : Option ModInput) : Outcome := outcome (moduleCodes m)

/-- **The clauses require a compile error with the code for a Svelte module**
    (sec-svelte-modules-early-errors). -/
inductive ModRequired : Option ModInput → String → Prop
  /-- source.module.javascript, source.module.no-typescript: the source text is not matched by the grammar of ECMAScript -/
  | «syntax» : ModRequired none "js_parse_error"
  | early {i k} : ModErr i k → ModRequired (some i) k.name

variable {m : Option ModInput}

theorem moduleCodes_sound (ho : ∀ i, m = some i → i.Ok) {k : String} (h : k ∈ moduleCodes m) :
    ModRequired m k := by
  cases m with
  | none => rw [List.mem_singleton.mp h]; exact .syntax
  | some i =>
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
    exact .early (module_sound i (ho i rfl) hk)

theorem moduleCodes_complete (ho : ∀ i, m = some i → i.Ok) {k : String} (h : ModRequired m k) :
    moduleCodes m ≠ [] := by
  cases h with
  | «syntax» => simp [moduleCodes]
  | early h =>
    unfold moduleCodes
    rw [Ne, List.map_eq_nil_iff]
    intro h0
    rcases module_complete _ (ho _ rfl) h with h | ⟨_, _, _, _, _, h⟩ <;> rw [h0] at h <;> cases h

/-- **conformance.compiler.accept** for a Svelte module: the compiler accepts exactly the modules that
    ECMAScript matches and to which no early error applies. -/
theorem module_accept (ho : ∀ i, m = some i → i.Ok) :
    compileModule m = .accepted ↔ ∃ i, m = some i ∧ ∀ k, ¬ ModErr i k := by
  unfold compileModule
  rw [outcome_accepted]
  constructor
  · intro h
    cases m with
    | none => cases h
    | some i => exact ⟨i, rfl, fun k hk => moduleCodes_complete ho (.early hk) h⟩
  · rintro ⟨i, rfl, h⟩
    refine List.eq_nil_iff_forall_not_mem.mpr fun k hk => ?_
    have hr := moduleCodes_sound ho hk
    generalize hi : some i = m' at hr
    cases hr with
    | «syntax» => cases hi
    | early hk => cases hi; exact h _ hk

/-- **conformance.compiler.reject** for a Svelte module. -/
theorem module_reject (ho : ∀ i, m = some i → i.Ok) :
    (∃ k, compileModule m = .rejected k) ↔ m = none ∨ ∃ i, m = some i ∧ ∃ k, ModErr i k := by
  have h : (∃ k, compileModule m = .rejected k) ↔ compileModule m ≠ .accepted := by
    cases compileModule m <;> simp
  rw [h, Ne, module_accept ho]
  cases m <;> simp

/-- **conformance.compiler.error-code** for a Svelte module: the code is that of a required error. -/
theorem module_code (ho : ∀ i, m = some i → i.Ok) {k : String} (h : compileModule m = .rejected k) :
    ModRequired m k := moduleCodes_sound ho (outcome_rejected h)

theorem module_code_only (ho : ∀ i, m = some i → i.Ok) {k : String} (h : ModRequired m k)
    (hu : ∀ k', ModRequired m k' → k' = k) : compileModule m = .rejected k := by
  cases hc : compileModule m with
  | accepted => exact absurd (outcome_accepted.mp hc) (moduleCodes_complete ho h)
  | rejected k' => rw [hu _ (module_code ho hc)]

/-- **conformance.extensions.no-extra-syntax** for a Svelte module. -/
theorem module_no_extra_syntax (ho : ∀ i, m = some i → i.Ok) {k : String} (h : ModRequired m k) :
    compileModule m ≠ .accepted := fun ha => moduleCodes_complete ho h (outcome_accepted.mp ha)

/-! ## Warnings do not reject -/

theorem call_severity {env : Pkg06Props01.PEnv} {gs : List PlacedGroup} {k : Code} {s : Span}
    (h : SvelteStatic.Pkg00Front12.CallErr env gs k s) : k.severity = .error := by
  have ha : ∀ {r args}, k ∈ Pkg06Props02.argCodes r args → k.severity = .error := by
    intro r args h
    unfold Pkg06Props02.argCodes at h
    dsimp only at h
    split at h
    · rw [List.mem_singleton.mp h]; rfl
    · simp only [List.mem_append, or_assoc] at h
      rcases h with h | h | h <;> split at h <;>
        first | cases h; done | (rw [List.mem_singleton.mp h]; rfl)
  cases h with
  | call45 _ _ h =>
    rcases h with h | h
    · exact ha h
    · cases h <;> rfl
  | args06 _ _ h => exact ha h
  | place06 _ _ _ h =>
    unfold Pkg06Props01.placeCode at h
    repeat' split at h
    all_goals first | cases h; done | (cases h; rfl)
  | duplicate => rfl

theorem prog_severity {opt runes keys pa pc} {k : UCode}
    (h : SvelteStatic.Pkg00Front12.ProgErr opt runes keys pa pc k) : k.severity = .error := by
  cases h with
  | @assignment _ _ _ _ d c _ _ _ h =>
    generalize Pkg03Scoping03.formOf pa d = B at h
    cases h <;> rfl
  | _ => rfl

theorem fault_severity {sch : Pkg01SourceText11.Schema} {o : OptValue} {k : XCode}
    (h : Pkg01SourceText11.Fault sch o k) : k.severity = .error := by
  cases h with
  | nested _ _ _ h => cases h <;> rfl
  | _ => rfl

/-- **Only compile errors reject a component** (conformance.compiler.accept, "whether or not this document
    requires warnings for it"): the code of every early error has the severity `error`
    (sec-diagnostics-catalogue-compile-errors), and none is a warning of the catalogue. -/
theorem early_severity {i : CompInput} {c : Component} {k : UCode} (h : EarlyErr i c k) :
    k.severity = .error := by
  cases h with
  | @check k hk _ => revert hk; cases k <;> decide
  | @store k _ hk _ => revert hk; cases k <;> decide
  | @legacy k _ hk _ => revert hk; cases k <;> decide
  | @slot k _ hk _ => revert hk; cases k <;> decide
  | @bind k _ hk _ => revert hk; cases k <;> decide
  | runeCall h => exact call_severity h
  | prog h => exact prog_severity h
  | @tag k hk _ => revert hk; cases k with
    | a11y _ => intro h; cases h
    | _ k => cases k <;> decide
  | @attr k hk _ => revert hk; cases k with
    | a11y _ => intro h; cases h
    | _ k => cases k <;> decide
  | @event k hk _ => revert hk; cases k with
    | a11y _ => intro h; cases h
    | _ k => cases k <;> decide
  | @async k hk _ => revert hk; cases k with
    | a11y _ => intro h; cases h
    | _ k => cases k <;> decide
  | target hk _ =>
    have : Pkg11Bindings03.targetCodes.all (fun k => k.severity = .error) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp this _ hk)
  | «structure» h => cases h <;> rfl
  | optionsAttribute hk _ => exact hk
  | @style k hk _ => revert hk; cases k <;> decide
  | options h =>
    cases h with
    | fault h => exact fault_severity h
    | _ => rfl
  | _ => rfl

theorem module_severity {i : ModInput} {k : UCode} (h : ModErr i k) : k.severity = .error := by
  cases h with
  | options h => exact fault_severity h
  | reference h => rcases h with rfl | rfl <;> rfl
  | @runeName _ k hk _ _ _ => revert hk; cases k <;> decide
  | runeCall h => exact call_severity h
  | prog h => exact prog_severity h
  | _ => rfl

/-! ## No code of the catalogue is left out -/

/-- The codes of `CallErr` and `ProgErr`, whose conditions name the codes themselves. -/
def namedBase : List Code :=
  [.bindable_invalid_location, .constant_assignment, .constant_binding, .derived_invalid_export,
   .each_item_invalid_assignment, .effect_invalid_placement, .host_invalid_placement, .inspect_trace_generator,
   .inspect_trace_invalid_placement, .props_duplicate, .props_id_invalid_placement, .props_illegal_name,
   .props_invalid_identifier, .props_invalid_pattern, .props_invalid_placement, .rune_invalid_arguments,
   .rune_invalid_arguments_length, .rune_invalid_spread, .snippet_parameter_assignment, .state_invalid_export,
   .state_invalid_placement]

/-- The codes of the other groups whose conditions name the codes themselves: `StructureErr`, `AttributeErr`,
    `OptionErr`, `PlacementErr`, `RendererErr`, `UsageErr` and `TypeScriptErr`. -/
def namedExt : List XCode :=
  [.options_invalid_value, .options_removed, .options_unrecognised, .svelte_options_invalid_customelement,
   .svelte_options_invalid_customelement_props, .svelte_options_invalid_customelement_shadow,
   .svelte_options_invalid_tagname, .svelte_options_reserved_tagname, .svelte_options_customrenderer_disabled,
   .script_duplicate, .script_invalid_attribute_value, .script_invalid_context, .script_reserved_attribute,
   .style_duplicate, .node_invalid_placement, .incompatible_with_custom_renderer, .rune_invalid_usage,
   .typescript_invalid_feature]

/-- **Every compile error of the catalogue that is no syntax error has a group of clauses**
    (sec-diagnostics-catalogue-compile-errors): each code with the severity `error` of the static
    models belongs to a group of `EarlyErr`. -/
theorem codes_covered (k : Code) (h : k.severity = .error) :
    (checkCode k || storeCode k || legacyCode k || slotCode k || bindCode k || tagCode (.base k) ||
      attrCode (.base k) || eventCode (.base k) || asyncCode (.base k) || namedBase.contains k) = true := by
  revert h; cases k <;> decide

theorem ext_codes_covered (k : XCode) (h : k.severity = .error) :
    (tagCode (.ext k) || attrCode (.ext k) || eventCode (.ext k) || styleCode k ||
      Pkg11Bindings03.targetCodes.contains k || namedExt.contains k) = true := by
  revert h; cases k <;> decide

/-- The codes of the rules over ECMAScript trees and of `NCode`: those that a component has under the same name as a code of
    `Code` are in `namedBase` or in a group of it; the others are the errors of classes, of store subscriptions in a module, of
    the names of elements and of the references to `{@const}`. -/
theorem other_codes_covered : (∀ k : ECode, k.severity = .error → (moduleNameCode k || [ECode.duplicate_class_field,
      .state_field_duplicate, .state_field_invalid_assignment, .state_invalid_export, .derived_invalid_export].contains k) = true) ∧
    ∀ k : NCode, k.severity = .error → [NCode.experimental_async, .inspect_trace_generator, .const_tag_invalid_reference,
      .tag_invalid_name].contains k = true := by
  constructor <;> intro k h <;> revert h <;> cases k <;> decide

end SvelteElements.Pkg00Front12
