/-
  Annex D.4 (SvelteSyntax), package 00-front-12: one code for the syntax error of every source text that
  the grammar does not match (conformance.compiler.error-code, sec-grammar-notation-syntax-errors).

  The rules of the clauses give a code for a path of Match that fails where the source text stops being
  matchable: `clauseRules` lists them, for style sheets (css.syntax.*), markup, block tags,
  continuation tags, reserved words and special tags; after them come the defaults of
  sec-grammar-notation-syntax-errors (`Pkg00Front04.DefaultCode`). `code_condition` proves that the code of a source text is always
  the code of one of its error conditions, or `expected_token` where there is none, and `code_only`
  that it is the code of the only error condition where there is exactly one.

  What each rule says does not rest on this list: the packages of the clauses prove it for the rules of chapters 02, 09
  and 17 (`markup_code`, `block_code`, `continuation_code`, `style_code`), and `reserved_iff`, `unknownTag_iff`,
  `runsOn_iff`, `debug_iff` and `brace_iff` state the conditions of the others. The classifiers of `Errors.lean`
  (`specificCode`, `fixCont`, `contPrecedence`) are not used.
-/
import SvelteSyntax.Pkg00Front04Default
import SvelteSyntax.Pkg17Styling02Codes
import SvelteSyntax.Pkg09ControlFlow02Classify
import SvelteSyntax.Pkg10TemplateTags02Decl
import SvelteSyntax.Pkg01SourceText07Source

namespace SvelteSyntax.Pkg00Front12

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
open SvelteSyntax.Pkg00Front04 (TsNodes retry braceRule braceTags Typed retry_iff DefaultCode default_sound default_complete)
open SvelteSyntax.Pkg09ControlFlow01 (blockCode tagWeak inCommentTag markerOf)
open SvelteSyntax.Pkg09ControlFlow02 (contCode)
open SvelteSyntax.Pkg09ControlFlow01 (cpAt_some)
open SvelteSyntax.Pkg02Markup01 (Fails StopsAt Reaches farthest_eq mem_fails_iff runL_step rules
  SlashOracle inValue)
open SvelteSyntax.Pkg01SourceText07 (structureCode codeAt endOf_of)

/-- sec-style-sheet-syntax-errors: the code of the style sheet in which a path fails. -/
def styleRule (S : Array Nat) (y : FailureL) : Option String :=
  (y.fail.stack.find? (·.1 == NT.Css)).bind fun f => Pkg17Styling02.cssCode S f.2

/-- debug.syntax, notation.syntax-error.js-parse-error: where the expression of a debug tag is not one, also at the end of
    the source text, the code is that of the ECMAScript parser, although the `}` of a tag without an expression is absent too. -/
def debugRule (y : Failure) : Option String :=
  match y.stack, y.expected with
  | (k, _) :: _, .ext .expression _ => if k == NT.DebugTag then some "js_parse_error" else none
  | _, _ => none

/-- markup.error.expression-runs-on: a path fails in an attribute value at a position that the ECMAScript parser
    gives for the `/>` of a self-closing tag (`F`). -/
def runsOnRule (F : SlashOracle) (p : Nat) (y : FailureL) : Option String :=
  if F p && inValue y then some "expected_token" else none

/-- block.close-unexpected (the exception for a comment): an expression that begins with a comment is not read. -/
def commentTagRule (S : Array Nat) (p : Nat) (y : FailureL) : Option String :=
  if inCommentTag S p y.fail then some "js_parse_error" else none

/-- notation.identifier.error-reserved: `Identifier` reads a word, and the word is a reserved word. -/
def reservedRule (y : Failure) : Option String :=
  match y.stack, y.expected with
  | (k, _) :: _, .notMatched => if k == NT.Identifier then some "unexpected_reserved_word" else none
  | _, _ => none

/-- The nonterminals of the special tags (sec-special-tags). -/
def specialNTs : List Nat := [NT.HtmlTag, NT.RenderTag, NT.ConstTag, NT.DebugTag]

/-- The names of the special tags (sec-special-tags). -/
def specialNames : List String := ["html", "render", "const", "debug"]

/-- render.special.unknown-tag, attach.fragment: a special tag is tried at `{`, optional white space and `@`, and no name
    of a special tag follows. -/
def unknownTagRule (S : Array Nat) (y : Failure) : Option String :=
  match y.stack.find? fun f => specialNTs.contains f.1 with
  | some (_, t) =>
    if cpAt S t == 123 && cpAt S (markerOf S t) == 64 && !(specialNames.any (hasAt S (markerOf S t + 1))) then some "expected_tag" else none
  | none => none

/-! ### Title elements and legacy slot elements -/

/-- The ranges that the nodes of the nonterminal `k` match in the parse trees, down to a depth. -/
def rangesOf (k : Nat) : Nat → List PNode → List (Nat × Nat)
  | 0, _ => []
  | d + 1, ts => ts.flatMap fun
    | .node r a b cs => if r == k then [(a, b)] else rangesOf k d cs
    | .ext .. => []

/-- Whether the start tag of the element at `q` has an attribute named `shadowrootmode`
    (markup.classify.slot-shadowroot). -/
def shadowRoot (S : Array Nat) (X : Ext) (q : Nat) : Bool :=
  match ScriptCode.endOf S X (.ref NT.ElementName) (q + 1) with
  | none => false
  | some e =>
    match interp grammar S X (fuel S.size) (.ref NT.StartTag) e [] with
    | some (some (_, _, ts)) =>
      (rangesOf NT.AttributeName 5 ts ++ (rangesOf NT.AttributeShorthand 5 ts).map fun (r : Nat × Nat) => (r.1 + 1, r.2 - 1)).any fun (r : Nat × Nat) =>
        hasAt S r.1 "shadowrootmode" && r.2 == r.1 + 14
    | _ => false

/-- Whether the start tag at `q` has the name `w`. -/
def named (S : Array Nat) (q : Nat) (w : String) : Bool :=
  hasAt S (q + 1) w && !(S[q + 1 + w.length]?).any fun c => !(isWs c) && c != 47 && c != 62

/-- What ClassifyElement (sec-classifyelement) reads of the ancestors, from the invocations around an element, innermost
    first: whether one is a regular element with an attribute named `shadowrootmode` (step 4), and whether the
    nearest one that is a regular element, a component or `svelte:head` is `svelte:head` (step 3). As
    `SvelteStatic.Ctx.enclosing`, on the frames of Match. -/
def enclosing (S : Array Nat) (X : Ext) : List (Nat × Nat) → Bool × Bool
  | [] => (false, false)
  | (k, q) :: rest =>
    let r := enclosing S X rest
    if k == NT.RegularElement then
      if named S q "slot" && !r.1 || named S q "title" && r.2 then r else (shadowRoot S X q || r.1, false)
    else if k == NT.ComponentElement then (r.1, false)
    else if k == NT.SvelteHead then (r.1, true)
    else r

/-- **Whether the innermost open construct of the invocations `s` before `p` is a legacy slot element or a
    title element** (sec-classifyelement): these are no regular elements, although `RegularElement`
    matches them. -/
def irregularOpen (S : Array Nat) (X : Ext) (p : Nat) : List (Nat × Nat) → Bool
  | [] => false
  | (k, q) :: rest =>
    if q < p && regularElements.contains k then
      let r := enclosing S X rest
      named S q "slot" && !r.1 || named S q "title" && r.2
    else if q < p && (otherElements.contains k || blocks.contains k) then false
    else irregularOpen S X p rest

/-- markup.error.element-unclosed, second sentence: the source text ends while the innermost open construct is
    a legacy slot element or a title element, which is no regular element. -/
def irregularRule (S : Array Nat) (X : Ext) (p : Nat) (y : FailureL) : Option String :=
  if (Pkg02Markup01.elementOpenRule S p y).isSome && irregularOpen S X p y.fail.stack then some "block_unclosed" else none

/-- The rules of chapter 02 (`Pkg02Markup01.rules`), with `irregularRule` before the two rules about the end of the
    source text in an open construct, which are the last ones. -/
def markupRules (S : Array Nat) (X : Ext) (p : Nat) : List (FailureL → Option String) :=
  (rules S X p).take 19 ++ irregularRule S X p :: (rules S X p).drop 19

/-- The rules after those of chapter 02: block tags, continuation tags, and the tags and identifiers that no block has. -/
def tagRules (S : Array Nat) (X : Ext) (ts : Bool) (p : Nat) : List (FailureL → Option String) :=
  [fun y => blockCode S X ts p y.fail,
   fun y => tagWeak S p y.fail,
   fun y => contCode S p y.fail,
   commentTagRule S p,
   fun y => debugRule y.fail,
   fun y => braceRule y.fail,
   fun y => reservedRule y.fail,
   fun y => unknownTagRule S y.fail]

/-- **The rules of the clauses for a path that fails at `p`**, in the order in which they apply. `F` is the
    answer of the ECMAScript parser for markup.error.expression-runs-on. -/
def clauseRules (S : Array Nat) (X : Ext) (ts : Bool) (F : SlashOracle) (p : Nat) : List (FailureL → Option String) :=
  styleRule S :: runsOnRule F p :: markupRules S X p ++ tagRules S X ts p

/-- The code of the first of the rules that applies to one of the failures. -/
def ruleCode (S : Array Nat) (X : Ext) (ts : Bool) (F : SlashOracle) (fl : FarthestL) : Option String :=
  (clauseRules S X ts F fl.pos).findSome? fun r => fl.fails.findSome? r

/-- The code of the defaults for the first failure that has one, or `expected_token`
    (sec-grammar-notation-syntax-errors). -/
def restCode (S : Array Nat) (X : Ext) (ts : Bool) (fl : FarthestL) : String :=
  (fl.fails.findSome? fun y => defaultCode S X ts fl.pos true y.fail).getD "expected_token"

/-- The code of the farthest failures: that of the top-level element where the match of `Component`
    stops, or that of a declaration tag, or that of the first rule that applies to one of the
    failures, or that of a default. -/
def classify (S : Array Nat) (X : Ext) (ts : Bool) (D : DeclOracle) (F : SlashOracle) (fl : FarthestL) : String :=
  match structureCode S X with
  | some c => c
  | none =>
    match Int.declCodeInt S X D fl.decls with
    | some c => c
    | none => (ruleCode S X ts F fl).getD (restCode S X ts fl)

/-- The code before the second match, or `none` where the grammar matches the source text. -/
def firstCode (S : Array Nat) (X : Ext) (ts : Bool) (D : DeclOracle) (F : SlashOracle) : Option String :=
  let (r, fl) := runL S X (fuel S.size)
  if acceptedL S.size r then none else some (classify S X ts D F fl)

/-- **The code of the syntax error of a source text** (sec-grammar-notation-syntax-errors), or `none`
    where the grammar matches it. This is what the subcommand `compile-verdict` runs. -/
def syntaxCode (S : Array Nat) (X : Ext) (XTs : Option Ext) (T : TsNodes) (D : DeclOracle) (F : SlashOracle) :
    Option String :=
  (firstCode S X XTs.isNone D F).map (retry S XTs T)

variable {S : Array Nat} {X : Ext} {ts : Bool} {D : DeclOracle} {F : SlashOracle} {c : String}

/-- The match of `Component` stops at a top-level `script`, `style` or `<svelte:options>` element, and the
    clauses of the element give the code (sec-script-element, sec-style-element, sec-svelte-options-syntax). -/
def ElementCondition (S : Array Nat) (X : Ext) (c : String) : Prop :=
  ∃ t Γ, Match grammar S X (.ref goal) 0 [] (some (t, Γ)) ∧ codeAt S X t = some c

/-- A declaration tag that Match reaches is not read, and sec-externallexicaldeclaration or
    decl.invalid-type gives the code. -/
def DeclarationCondition (S : Array Nat) (X : Ext) (D : DeclOracle) (c : String) : Prop :=
  ∃ s q Δ, Reaches S X s (.ext .lexicalDeclaration) q Δ ∧ X .lexicalDeclaration q = none ∧
    Int.declFailCodeInt S X D q = some c

/-- **An error condition of a source text** (sec-grammar-notation-syntax-errors) with its code. A condition counts
    only where none before it in the order of the clauses applies: the end of the source text in `<div>a` is that of
    an unclosed regular element (markup.error.element-unclosed), not also that of an unclosed construct. -/
inductive ErrorCondition (S : Array Nat) (X : Ext) (ts : Bool) (D : DeclOracle) (F : SlashOracle) : String → Prop
  | element {c : String} : ElementCondition S X c → ErrorCondition S X ts D F c
  | declaration {c : String} : (∀ d, ¬ ElementCondition S X d) → DeclarationCondition S X D c → ErrorCondition S X ts D F c
  /-- a path `y` fails where the source text stops being matchable, the clause `r` gives its code, and no clause
      before `r` applies to any path that fails there -/
  | clause {p y l₁ r l₂} {c : String} : (∀ d, ¬ ElementCondition S X d) → (∀ d, ¬ DeclarationCondition S X D d) →
      StopsAt S X p → Fails S X p y → clauseRules S X ts F p = l₁ ++ r :: l₂ →
      (∀ r' ∈ l₁, ∀ z, Fails S X p z → r' z = none) → r y = some c → ErrorCondition S X ts D F c
  /-- a default applies to a path `y` that fails there, and no clause applies to any of them
      (notation.syntax-error.expected-token and its siblings, notation.identifier.error-expected) -/
  | default {p y} {c : String} : (∀ d, ¬ ElementCondition S X d) → (∀ d, ¬ DeclarationCondition S X D d) →
      StopsAt S X p → Fails S X p y → (∀ r ∈ clauseRules S X ts F p, ∀ z, Fails S X p z → r z = none) →
      DefaultCode S X ts p y.fail c → ErrorCondition S X ts D F c

/-- **There is a code exactly where the grammar does not match the source text**
    (notation.grammar.whole-input). -/
theorem firstCode_none_iff (hX : ExtSound External.mayBeEmpty S X) :
    firstCode S X ts D F = none ↔ ∃ Γ, Match grammar S X (.ref goal) 0 [] (some (S.size, Γ)) := by
  rw [← Pkg00Front04.firstCode_none_iff (ts := ts) (D := D) hX]
  unfold firstCode Pkg00Front04.firstCode
  rcases runL S X (fuel S.size) with ⟨r, fl⟩
  simp only
  split <;> simp

theorem syntaxCode_none_iff {XTs : Option Ext} {T : TsNodes} (hX : ExtSound External.mayBeEmpty S X) :
    syntaxCode S X XTs T D F = none ↔ ∃ Γ, Match grammar S X (.ref goal) 0 [] (some (S.size, Γ)) := by
  unfold syntaxCode
  rw [Option.map_eq_none_iff, firstCode_none_iff hX]

/-- The failures of the run are those of the paths of Match where the source text stops being
    matchable. -/
theorem run_stops (hX : ExtSound External.mayBeEmpty S X) {y : FailureL}
    (hy : y ∈ (runL S X (fuel S.size)).2.fails) : StopsAt S X (runL S X (fuel S.size)).2.pos := by
  have hs := runL_step S X hX
  have h1 : Fails S X (runL S X (fuel S.size)).2.pos y := by
    rcases hs.only y hy with ⟨h, _⟩ | h
    · cases h
    · exact h
  refine ⟨⟨y, h1⟩, fun q z hz => ?_⟩
  rcases hs.all q z hz with h | ⟨h, _⟩ <;> omega

/-- A declaration tag that Match reaches and does not read is recorded by the run
    (sec-externallexicaldeclaration). -/
theorem decls_complete (hX : ExtSound External.mayBeEmpty S X) {s q Δ}
    (h : Reaches S X s (.ext .lexicalDeclaration) q Δ) (hx : X .lexicalDeclaration q = none) :
    q ∈ (runL S X (fuel S.size)).2.decls := by
  obtain ⟨es, h⟩ := h
  obtain ⟨s', _, hc⟩ := h.toChain
  obtain ⟨r, hr, -⟩ := runL_result S X hX
  generalize hR : runL S X (fuel S.size) = R at hr ⊢
  obtain ⟨r1, f1⟩ := R
  simp only at hr
  subst hr
  exact (Pkg10TemplateTags02.decls_kept _ _ _ _ _ _ _ _ hR).2 (s' ++ []) _ q
    ⟨s', _, q, Δ, rfl, hc, .ext hx⟩

/-- The code of the element where the match of `Component` stops (sec-component-syntax). -/
theorem structure_iff (hX : ExtSound External.mayBeEmpty S X) :
    structureCode S X = some c ↔ ElementCondition S X c := by
  unfold structureCode ElementCondition
  rw [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨t, h, hc⟩
    obtain ⟨Γ, h⟩ := ScriptCode.endOf_sound h
    exact ⟨t, Γ, h, hc⟩
  · rintro ⟨t, Γ, h, hc⟩
    exact ⟨t, endOf_of hX (by decide +kernel) (Nat.zero_le _) h, hc⟩

/-- **The code of a source text that the grammar does not match is the code of one of its error
    conditions**, or `expected_token` when it has none: a required literal is what is absent
    (sec-grammar-notation-syntax-errors). -/
theorem code_condition (hX : ExtSound External.mayBeEmpty S X) (h : firstCode S X ts D F = some c) :
    ErrorCondition S X ts D F c ∨ c = "expected_token" ∧ ∀ c', ¬ ErrorCondition S X ts D F c' := by
  have hs := runL_step S X hX
  have hmem := fun p hp y => mem_fails_iff S X hX (p := p) hp y
  have hfar := fun p hp => farthest_eq S X hX (p := p) hp
  have hdecl := fun s q Δ => decls_complete (S := S) (X := X) hX (s := s) (q := q) (Δ := Δ)
  have hstop := fun y hy => run_stops (S := S) (X := X) hX (y := y) hy
  unfold firstCode at h
  generalize runL S X (fuel S.size) = R at h hs hmem hfar hstop hdecl
  obtain ⟨r, fl⟩ := R
  simp only at h hs hmem hfar hstop hdecl
  split at h
  · cases h
  cases h
  have hdec : ∀ {c}, DeclarationCondition S X D c → fl.decls.findSome? (Int.declFailCodeInt S X D) ≠ none := by
    rintro c ⟨s, q, Δ, h1, h2, h3⟩ hn
    have := List.findSome?_eq_none_iff.mp hn _ (hdecl _ _ _ h1 h2)
    rw [this] at h3; cases h3
  unfold classify
  split
  · rename_i c hc
    exact .inl (.element ((structure_iff hX).mp hc))
  rename_i hst
  have hel : ∀ d, ¬ ElementCondition S X d := fun d h => by
    rw [(structure_iff hX).mpr h] at hst; cases hst
  split
  · rename_i c hc
    obtain ⟨q, hq, hc⟩ := List.exists_of_findSome?_eq_some hc
    rcases hs.decls q hq with h | ⟨es, s, Δ, h1, h2⟩
    · cases h
    · exact .inl (.declaration hel ⟨_, _, _, ⟨es, h1⟩, h2, hc⟩)
  · rename_i hd
    have hdl : ∀ d, ¬ DeclarationCondition S X D d := fun d h => hdec h hd
    unfold ruleCode
    cases hc : (clauseRules S X ts F fl.pos).findSome? fun r => fl.fails.findSome? r with
    | some c =>
      obtain ⟨l₁, r, l₂, hl, hc, hn⟩ := List.findSome?_eq_some_iff.mp hc
      obtain ⟨y, hy, hc⟩ := List.exists_of_findSome?_eq_some hc
      exact .inl (.clause hel hdl (hstop y hy) ((hmem _ (hstop y hy) y).mp hy) hl
        (fun r' hr' z hz => List.findSome?_eq_none_iff.mp (hn r' hr') z ((hmem _ (hstop y hy) z).mpr hz)) hc)
    | none =>
      have hnone := List.findSome?_eq_none_iff.mp hc
      simp only [Option.getD_none]
      unfold restCode
      cases hd : fl.fails.findSome? fun y => defaultCode S X ts fl.pos true y.fail with
      | some c =>
        obtain ⟨y, hy, hc⟩ := List.exists_of_findSome?_eq_some hd
        exact .inl (.default hel hdl (hstop y hy) ((hmem _ (hstop y hy) y).mp hy)
          (fun r hr z hz => List.findSome?_eq_none_iff.mp (hnone r hr) z ((hmem _ (hstop y hy) z).mpr hz)) (default_sound hc))
      | none =>
        refine .inr ⟨rfl, fun c' h => ?_⟩
        cases h with
        | element h => exact hel _ h
        | declaration _ h => exact hdl _ h
        | clause _ _ h1 h2 h3 _ h4 =>
          cases hfar _ h1
          have := List.findSome?_eq_none_iff.mp (hnone _ (h3 ▸ List.mem_append_right _ (List.mem_cons_self ..))) _ ((hmem _ h1 _).mpr h2)
          rw [this] at h4; cases h4
        | default _ _ h1 h2 _ h4 =>
          cases hfar _ h1
          exact default_complete h4 (List.findSome?_eq_none_iff.mp hd _ ((hmem _ h1 _).mpr h2))

/-- **Where the source text has exactly one error condition, its code is the code**
    (sec-grammar-notation-syntax-errors). -/
theorem code_only (hX : ExtSound External.mayBeEmpty S X)
    (hr : ¬ ∃ Γ, Match grammar S X (.ref goal) 0 [] (some (S.size, Γ))) (hc : ErrorCondition S X ts D F c)
    (hu : ∀ c', ErrorCondition S X ts D F c' → c' = c) : firstCode S X ts D F = some c := by
  cases h : firstCode S X ts D F with
  | none => exact absurd ((firstCode_none_iff hX).mp h) hr
  | some c' =>
    rcases code_condition hX h with h | ⟨_, h⟩
    · rw [hu _ h]
    · exact absurd hc (h _)

/-! ## The clauses of the chapters

  The packages of the chapters prove the clauses on their own classifiers. The theorems of this section say where the
  code of this file is the code of these classifiers, so that the clauses hold for it too. -/

/-- Where a rule gives one code to the failures to which it applies, and no rule before it applies to any of them, that is
    the code (sec-grammar-notation-syntax-errors). -/
theorem rule_code {fl : FarthestL} (hs : structureCode S X = none) (hd : Int.declCodeInt S X D fl.decls = none)
    {l₁ l₂ : List (FailureL → Option String)} {r : FailureL → Option String} (hl : clauseRules S X ts F fl.pos = l₁ ++ r :: l₂)
    (hn : ∀ r' ∈ l₁, ∀ z ∈ fl.fails, r' z = none) {y : FailureL} (hy : y ∈ fl.fails) (h : r y = some c)
    (hu : ∀ z ∈ fl.fails, ∀ d, r z = some d → d = c) : classify S X ts D F fl = c := by
  have h1 : fl.fails.findSome? r = some c := by
    cases h0 : fl.fails.findSome? r with
    | none => rw [List.findSome?_eq_none_iff.mp h0 y hy] at h; cases h
    | some d => obtain ⟨z, hz, h0⟩ := List.exists_of_findSome?_eq_some h0; rw [hu z hz d h0]
  have h2 : l₁.findSome? (fun r => fl.fails.findSome? r) = none :=
    List.findSome?_eq_none_iff.mpr fun r' hr => List.findSome?_eq_none_iff.mpr (hn r' hr)
  unfold classify ruleCode
  simp only [hs, hd]
  rw [hl, List.findSome?_append, h2, Option.none_or, List.findSome?_cons, h1]
  rfl

/-- css.syntax.* (sec-style-sheet-syntax-errors): where a path fails in a style sheet, the code is that of
    `cssCode`, on which `Pkg17Styling02` proves the clauses. -/
theorem style_code {fl : FarthestL} (hs : structureCode S X = none) (hd : Int.declCodeInt S X D fl.decls = none)
    {y : FailureL} (hy : y ∈ fl.fails) (h : styleRule S y = some c) (hu : ∀ z ∈ fl.fails, ∀ d, styleRule S z = some d → d = c) :
    classify S X ts D F fl = c :=
  rule_code (l₁ := []) hs hd rfl (by simp) hy h hu

/-- No path is one of which chapter 02 leaves the code to another clause: none is in a style sheet, none is at the `/>` of
    markup.error.expression-runs-on, and none is in an open title element or legacy slot element. -/
def Plain (S : Array Nat) (X : Ext) (F : SlashOracle) (fl : FarthestL) : Prop :=
  ∀ y ∈ fl.fails, styleRule S y = none ∧ (F fl.pos && inValue y) = false ∧ irregularRule S X fl.pos y = none

theorem markup_findSome {fl : FarthestL} (h : ∀ y ∈ fl.fails, irregularRule S X fl.pos y = none) :
    (markupRules S X fl.pos).findSome? (fun r => fl.fails.findSome? r) = Pkg02Markup01.markupCode S X fl.pos fl.fails := by
  have hn : fl.fails.findSome? (irregularRule S X fl.pos) = none := List.findSome?_eq_none_iff.mpr h
  unfold markupRules Pkg02Markup01.markupCode
  conv => rhs; rw [← List.take_append_drop 19 (rules S X fl.pos)]
  rw [List.findSome?_append, List.findSome?_append, List.findSome?_cons, hn]

theorem clause_findSome {fl : FarthestL} (h : Plain S X F fl) (l : List (FailureL → Option String)) :
    (styleRule S :: runsOnRule F fl.pos :: markupRules S X fl.pos ++ l).findSome?
      (fun r => fl.fails.findSome? r) =
    (Pkg02Markup01.markupCode S X fl.pos fl.fails).or (l.findSome? fun r => fl.fails.findSome? r) := by
  have h1 : fl.fails.findSome? (styleRule S) = none := List.findSome?_eq_none_iff.mpr fun y hy => (h y hy).1
  have h2 : fl.fails.findSome? (runsOnRule F fl.pos) = none :=
    List.findSome?_eq_none_iff.mpr fun y hy => by unfold runsOnRule; rw [(h y hy).2.1]; rfl
  rw [List.cons_append, List.cons_append, List.findSome?_cons, h1]
  simp only [List.findSome?_cons, h2]
  rw [List.findSome?_append, markup_findSome fun y hy => (h y hy).2.2]

/-- **The clauses of chapter 02** (sec-markup-syntax-errors): where one of them applies, the code is that
    of `Pkg02Markup01.classifyMarkup`, on which `Pkg02Markup01` proves them. -/
theorem markup_code {fl : FarthestL} (hs : structureCode S X = none) (h : Plain S X F fl)
    (hm : (Pkg02Markup01.markupCode S X fl.pos fl.fails).isSome) :
    classify S X ts D F fl = Pkg02Markup01.classifyMarkup S X ts D fl := by
  unfold classify Pkg02Markup01.classifyMarkup ruleCode clauseRules
  simp only [hs]
  cases Int.declCodeInt S X D fl.decls with
  | some _ => rfl
  | none =>
    simp only
    rw [clause_findSome h]
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hm
    rw [hc]; rfl

/-- **The clauses of the continuation tags** (sec-if-block-syntax-errors, sec-each-block-syntax-errors,
    sec-await-block-syntax-errors), and those of all block tags (sec-blocks-syntax-errors): where one of them applies and none of
    chapter 02 does, the code is that of `classifyCont`, on which `Pkg09ControlFlow02` proves them. -/
theorem continuation_code {fl : FarthestL} (hs : structureCode S X = none) (h : Plain S X F fl)
    (hm : Pkg02Markup01.markupCode S X fl.pos fl.fails = none)
    (hb : ∃ y ∈ fl.fails, (blockCode S X ts fl.pos y.fail).isSome ∨ (tagWeak S fl.pos y.fail).isSome ∨
      (contCode S fl.pos y.fail).isSome ∨ inCommentTag S fl.pos y.fail = true) :
    classify S X ts D F fl = Pkg09ControlFlow02.classifyCont S X ts D fl := by
  unfold classify Pkg09ControlFlow02.classifyCont ruleCode clauseRules
  simp only [hs]
  cases hd : Int.declCodeInt S X D fl.decls with
  | some _ => rfl
  | none =>
    simp only
    rw [clause_findSome h, hm, Option.none_or]
    unfold tagRules
    simp only [List.findSome?_cons]
    cases h1 : fl.fails.findSome? fun y => blockCode S X ts fl.pos y.fail with
    | some c => rfl
    | none =>
      cases h2 : fl.fails.findSome? fun y => tagWeak S fl.pos y.fail with
      | some c => rfl
      | none =>
        cases h3 : fl.fails.findSome? fun y => contCode S fl.pos y.fail with
        | some c => rfl
        | none =>
          obtain ⟨y, hy, hb⟩ := hb
          rw [List.findSome?_eq_none_iff.mp h1 y hy, List.findSome?_eq_none_iff.mp h2 y hy, List.findSome?_eq_none_iff.mp h3 y hy] at hb
          have hb : inCommentTag S fl.pos y.fail = true := by simpa using hb
          have h4 : fl.fails.any (fun x => inCommentTag S fl.pos x.fail) = true := List.any_eq_true.mpr ⟨y, hy, hb⟩
          have h5 : fl.fails.findSome? (commentTagRule S fl.pos) = some "js_parse_error" := by
            cases h0 : fl.fails.findSome? (commentTagRule S fl.pos) with
            | none => have := List.findSome?_eq_none_iff.mp h0 y hy; simp [commentTagRule, hb] at this
            | some d =>
              obtain ⟨z, _, h0⟩ := List.exists_of_findSome?_eq_some h0
              unfold commentTagRule at h0
              split at h0 <;> simp_all
          unfold Pkg09ControlFlow01.classifyBlk
          simp only [hd, h1, h2]
          rw [h4, h5]; rfl

/-- **The clauses of all block tags** (sec-blocks-syntax-errors): where one of them applies and none of chapter 02
    does, the code is that of `classifyBlk`, on which `Pkg09ControlFlow01` proves them. -/
theorem block_code {fl : FarthestL} (hs : structureCode S X = none) (h : Plain S X F fl)
    (hm : Pkg02Markup01.markupCode S X fl.pos fl.fails = none)
    (hb : (∃ y ∈ fl.fails, (blockCode S X ts fl.pos y.fail).isSome ∨ (tagWeak S fl.pos y.fail).isSome) ∨
      (∃ y ∈ fl.fails, inCommentTag S fl.pos y.fail = true) ∧ ∀ z ∈ fl.fails, contCode S fl.pos z.fail = none) :
    classify S X ts D F fl = Pkg09ControlFlow01.classifyBlk S X ts D fl := by
  rw [← Pkg09ControlFlow02.classifyCont_eq_blk S X ts D fl (.inr (hb.imp_right (·.2)))]
  refine continuation_code hs h hm ?_
  rcases hb with ⟨y, hy, h⟩ | ⟨⟨y, hy, h⟩, _⟩
  · exact ⟨y, hy, h.imp_right .inl⟩
  · exact ⟨y, hy, .inr (.inr (.inr h))⟩

/-! ### The other rules: their conditions -/

/-- markup.error.expression-runs-on. -/
theorem runsOn_iff {p : Nat} {y : FailureL} : runsOnRule F p y = some c ↔ c = "expected_token" ∧ F p = true ∧ inValue y = true := by
  unfold runsOnRule
  generalize inValue y = b
  constructor
  · intro h
    split at h
    · rename_i hc; cases h; exact ⟨rfl, Bool.and_eq_true_iff.mp hc⟩
    · cases h
  · rintro ⟨rfl, h1, h2⟩; rw [h1, h2]; rfl

/-- debug.syntax: the expression of a debug tag is not one. -/
theorem debug_iff {y : Failure} : debugRule y = some c ↔
    c = "js_parse_error" ∧ ∃ s rest i, y.stack = (NT.DebugTag, s) :: rest ∧ y.expected = .ext .expression i := by
  obtain ⟨ex, stk⟩ := y
  unfold debugRule
  simp only
  constructor
  · intro h
    split at h
    · split at h
      · rename_i hc
        rw [beq_iff_eq] at hc; subst hc
        cases h; exact ⟨rfl, _, _, _, rfl, rfl⟩
      · cases h
    · cases h
  · rintro ⟨rfl, s, rest, i, rfl, rfl⟩
    simp

/-- notation.syntax-error.expected-token: the `}` of an expression, special or declaration tag, or the `=` of a const tag, is
    absent. -/
theorem brace_iff {y : Failure} : braceRule y = some c ↔ c = "expected_token" ∧
    ∃ k s rest a n, y.stack = (k, s) :: rest ∧ k ∈ braceTags ∧ y.expected = .lit [a] n ∧ (a = 125 ∨ a = 61) := by
  obtain ⟨ex, stk⟩ := y
  unfold braceRule
  simp only
  constructor
  · intro h
    split at h
    · split at h
      · rename_i hc
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hc
        cases h; exact ⟨rfl, _, _, _, _, _, rfl, hc.1, rfl, hc.2⟩
      · cases h
    · cases h
  · rintro ⟨rfl, k, s, rest, a, n, rfl, hk, rfl, ha⟩
    simp [hk, ha]

/-- **notation.identifier.error-reserved**: the word that `Identifier` reads is a reserved word (its `!IdentifierReservedWord`
    fails). -/
theorem reserved_iff {y : Failure} : reservedRule y = some c ↔
    c = "unexpected_reserved_word" ∧ y.expected = .notMatched ∧ ∃ s rest, y.stack = (NT.Identifier, s) :: rest := by
  obtain ⟨ex, stk⟩ := y
  unfold reservedRule
  simp only
  constructor
  · intro h
    split at h
    · split at h
      · rename_i hc
        rw [beq_iff_eq] at hc; subst hc
        cases h; exact ⟨rfl, rfl, _, _, rfl⟩
      · cases h
    · cases h
  · rintro ⟨rfl, rfl, s, rest, rfl⟩
    rfl

/-- **render.special.unknown-tag, attach.fragment**: the innermost special tag that is tried begins at `t` with `{`, optional white
    space and `@`, and none of the names `html`, `render`, `const` and `debug` follows. -/
theorem unknownTag_iff {y : Failure} : unknownTagRule S y = some c ↔ c = "expected_tag" ∧
    ∃ k t, y.stack.find? (fun f => specialNTs.contains f.1) = some (k, t) ∧ cpAt S t = 123 ∧ cpAt S (markerOf S t) = 64 ∧
      ∀ n ∈ ["html", "render", "const", "debug"], hasAt S (markerOf S t + 1) n = false := by
  unfold unknownTagRule
  constructor
  · intro h
    split at h
    · rename_i t hf
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.any_eq_false, Bool.not_eq_true] at hc
        cases h; exact ⟨rfl, _, _, hf, hc.1.1, hc.1.2, hc.2⟩
      · cases h
    · cases h
  · rintro ⟨rfl, k, t, hf, h1, h2, h3⟩
    have h4 : specialNames.any (hasAt S (markerOf S t + 1)) = false := List.any_eq_false.mpr fun n hn => by rw [h3 n hn]; simp
    rw [hf]; simp only [h1, h2, h4]; rfl

/-- **render.special.unknown-tag** in the setting of `Pkg10TemplateTags02`, whose theorems say which source texts have it: the rule
    applies to every farthest failure. -/
theorem unknownTag_applies {t u pm : Nat} {fl : FarthestL} (h : Pkg10TemplateTags02.Farthest S X D t u pm fl)
    (hn : ["html", "render", "const", "debug"].any (hasAt S (u + 1)) = false) :
    ∀ y ∈ fl.fails, unknownTagRule S y.fail = some "expected_tag" := by
  intro y hy
  obtain ⟨-, -, h3⟩ := h.fails y hy
  refine unknownTag_iff.mpr ⟨rfl, ?_⟩
  have hu : markerOf S t = u := Pkg09ControlFlow01.markerOf_eq h.tag.tag.space
  have hk : ∀ k ∈ [89, 90, 91, 93], specialNTs.contains k = true := by decide
  have hf : ∃ k, y.fail.stack.find? (fun f => specialNTs.contains f.1) = some (k, t) := by
    generalize y.fail.stack = stk at h3
    generalize y.fail.expected = ex at h3
    cases h3 with
    | lit hm => exact ⟨_, List.find?_cons_of_pos (hk _ hm)⟩
    | space hm => exact ⟨_, (List.find?_cons_of_neg (a := (1, pm)) (p := fun f => specialNTs.contains f.1) (show ¬ specialNTs.contains 1 = true by decide)).trans (List.find?_cons_of_pos (hk _ hm))⟩
  obtain ⟨k, hf⟩ := hf
  refine ⟨k, t, hf, cpAt_some h.tag.tag.brace, ?_, fun n hn' => ?_⟩
  · rw [hu]; exact cpAt_some h.tag.tag.marker
  · rw [hu]; simpa using List.any_eq_false.mp hn n hn'

/-- **The defaults** (sec-grammar-notation-syntax-errors, notation.identifier.error-expected): where no clause applies to any farthest
    failure, the code is that of a default (`Pkg00Front04.DefaultCode`), or `expected_token` where no default applies either. -/
theorem default_code {fl : FarthestL} (hs : structureCode S X = none) (hd : Int.declCodeInt S X D fl.decls = none)
    (hn : ∀ r ∈ clauseRules S X ts F fl.pos, ∀ z ∈ fl.fails, r z = none) :
    (∃ y ∈ fl.fails, DefaultCode S X ts fl.pos y.fail (classify S X ts D F fl)) ∨
      classify S X ts D F fl = "expected_token" ∧ ∀ y ∈ fl.fails, ∀ d, ¬ DefaultCode S X ts fl.pos y.fail d := by
  have h1 : ruleCode S X ts F fl = none :=
    List.findSome?_eq_none_iff.mpr fun r hr => List.findSome?_eq_none_iff.mpr (hn r hr)
  unfold classify
  simp only [hs, hd, h1, Option.getD_none]
  unfold restCode
  cases h0 : fl.fails.findSome? fun y => defaultCode S X ts fl.pos true y.fail with
  | some c =>
    obtain ⟨y, hy, h⟩ := List.exists_of_findSome?_eq_some h0
    exact .inl ⟨y, hy, default_sound h⟩
  | none => exact .inr ⟨rfl, fun y hy d h => default_complete h (List.findSome?_eq_none_iff.mp h0 y hy)⟩

/-- A literal at its first code point is the only failure that `defaultCode` reads as weak, and its code is
    `expected_token`. -/
theorem weak_default {p : Nat} {y : Failure} (h : defaultCode S X ts p true y = none) (h' : defaultCode S X ts p false y = some c) :
    c = "expected_token" := by
  unfold defaultCode at h h'
  dsimp only at h h'
  split at h
  · cases h
  · rename_i hn
    rw [ite_eq_right hn] at h'
    split at h'
    · simp_all
    · simp_all
    · cases h'
    · split at h'
      · cases h'
      · cases h'; rfl
    · cases h'

/-- **The clauses that the defaults decide** (sec-external-nonterminals, sec-snippet-blocks, sec-special-tags): the
    packages 00-front-04 to 00-front-06 and 10-template-tags-02 prove them on `Pkg00Front04.classifyNote` and
    `Pkg09ControlFlow01.classifyBlk`. Where no rule of `clauseRules` applies and none of the older rules of these two does,
    the code is the same. -/
theorem defaults_code {fl : FarthestL} (hs : structureCode S X = none) (hn : ∀ r ∈ clauseRules S X ts F fl.pos, ∀ z ∈ fl.fails, r z = none)
    (h1 : cssEof S fl.toFarthest = none) (h2 : ∀ y ∈ fl.fails, Int.contPrecedence S X fl.pos y.fail = none)
    (h3 : ∀ y ∈ fl.fails, fixCont S fl.pos y.fail (specificCode S X fl.pos y.fail) = none) :
    classify S X ts D F fl = Pkg09ControlFlow01.classifyBlk S X ts D fl ∧
      classify S X ts D F fl = Pkg00Front04.classifyNote S X ts D fl := by
  have ht : ∀ r ∈ tagRules S X ts fl.pos, ∀ z ∈ fl.fails, r z = none := fun r hr =>
    hn r (List.mem_append_right _ hr)
  have b1 : fl.fails.findSome? (fun x => blockCode S X ts fl.pos x.fail) = none :=
    List.findSome?_eq_none_iff.mpr (ht _ (by simp [tagRules]))
  have b2 : fl.fails.findSome? (fun x => tagWeak S fl.pos x.fail) = none :=
    List.findSome?_eq_none_iff.mpr (ht _ (by simp [tagRules]))
  have b3 : fl.fails.any (fun x => inCommentTag S fl.pos x.fail) = false := List.any_eq_false.mpr fun y hy => by
    have := ht (commentTagRule S fl.pos) (by simp [tagRules]) y hy
    unfold commentTagRule at this
    split at this
    · cases this
    · assumption
  have b4 : fl.fails.findSome? (fun y => Pkg00Front04.braceRule y.fail) = none :=
    List.findSome?_eq_none_iff.mpr (ht _ (by simp [tagRules]))
  have b5 : Pkg02Markup01.markupCode S X fl.pos fl.fails = none := by
    unfold Pkg02Markup01.markupCode
    refine List.findSome?_eq_none_iff.mpr fun r hr => List.findSome?_eq_none_iff.mpr (hn r ?_)
    refine List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_))
    unfold markupRules
    rw [← List.take_append_drop 19 (rules S X fl.pos)] at hr
    exact (List.mem_append.mp hr).elim (List.mem_append_left _) fun h => List.mem_append_right _ (List.mem_cons_of_mem _ h)
  have b6 : fl.fails.findSome? (fun x => Int.contPrecedence S X fl.pos x.fail) = none := List.findSome?_eq_none_iff.mpr h2
  have b7 : fl.fails.findSome? (fun x => (fixCont S fl.pos x.fail (specificCode S X fl.pos x.fail)).map (refineAuto S fl.pos x)) = none :=
    List.findSome?_eq_none_iff.mpr fun y hy => by rw [h3 y hy]; rfl
  have hr : ruleCode S X ts F fl = none :=
    List.findSome?_eq_none_iff.mpr fun r hr => List.findSome?_eq_none_iff.mpr (hn r hr)
  have hr2 : Int.classifyRest S X ts fl = restCode S X ts fl := by
    unfold Int.classifyRest restCode
    dsimp only
    rw [h1]
    simp only [show fl.toFarthest.pos = fl.pos from rfl, show fl.toFarthest.fails = fl.fails.map (·.fail) from rfl]
    rw [b7]
    simp only [List.findSome?_map, Function.comp_def]
    cases h0 : fl.fails.findSome? fun y => defaultCode S X ts fl.pos true y.fail with
    | some c => rfl
    | none =>
      simp only [Option.getD_none]
      cases h4 : fl.fails.findSome? fun y => defaultCode S X ts fl.pos false y.fail with
      | none => rfl
      | some c =>
        obtain ⟨y, hy, h5⟩ := List.exists_of_findSome?_eq_some h4
        rw [weak_default (List.findSome?_eq_none_iff.mp h0 y hy) h5]; rfl
  have hc : classify S X ts D F fl = Pkg09ControlFlow01.classifyBlk S X ts D fl := by
    unfold classify Pkg09ControlFlow01.classifyBlk
    simp only [hs, hr]
    cases hd : Int.declCodeInt S X D fl.decls with
    | some c => rfl
    | none =>
      simp only [b1, b2, b3, Bool.false_eq_true, ite_false, Option.getD_none]
      unfold Int.classifyInt
      simp only [hd, h1, b6, hr2]
  refine ⟨hc, ?_⟩
  unfold Pkg00Front04.classifyNote
  cases hd : Int.declCodeInt S X D fl.decls with
  | some c => unfold classify; simp only [hs, hd]
  | none =>
    rw [← hc]
    unfold Pkg00Front04.corrected
    simp only [b4, b5, Option.getD_none, ite_self]

/-- **markup.error.element-unclosed**, second sentence, for the title element of `svelte:head` and the legacy slot element, which are
    no regular elements (sec-classifyelement): where the source text ends in one of them and no clause before applies, the
    code is `block_unclosed`. -/
theorem irregular_code {fl : FarthestL} (hs : structureCode S X = none) (hd : Int.declCodeInt S X D fl.decls = none)
    (hb : ∀ y ∈ fl.fails, styleRule S y = none ∧ (F fl.pos && inValue y) = false)
    (hm : ∀ r ∈ (rules S X fl.pos).take 19, ∀ y ∈ fl.fails, r y = none)
    {y : FailureL} (hy : y ∈ fl.fails) (h1 : (Pkg02Markup01.elementOpenRule S fl.pos y).isSome)
    (h2 : irregularOpen S X fl.pos y.fail.stack = true) : classify S X ts D F fl = "block_unclosed" := by
  have e1 : fl.fails.findSome? (styleRule S) = none := List.findSome?_eq_none_iff.mpr fun y hy => (hb y hy).1
  have e2 : fl.fails.findSome? (runsOnRule F fl.pos) = none :=
    List.findSome?_eq_none_iff.mpr fun y hy => by unfold runsOnRule; rw [(hb y hy).2]; rfl
  have e3 : ((rules S X fl.pos).take 19).findSome? (fun r => fl.fails.findSome? r) = none :=
    List.findSome?_eq_none_iff.mpr fun r hr => List.findSome?_eq_none_iff.mpr (hm r hr)
  have e4 : fl.fails.findSome? (irregularRule S X fl.pos) = some "block_unclosed" := by
    cases h0 : fl.fails.findSome? (irregularRule S X fl.pos) with
    | none =>
      have := List.findSome?_eq_none_iff.mp h0 y hy
      simp [irregularRule, h1, h2] at this
    | some d =>
      obtain ⟨z, _, h0⟩ := List.exists_of_findSome?_eq_some h0
      unfold irregularRule at h0
      split at h0 <;> simp_all
  unfold classify ruleCode clauseRules markupRules
  simp only [hs, hd]
  rw [List.cons_append, List.cons_append, List.findSome?_cons, e1]
  simp only [List.findSome?_cons, e2]
  rw [List.append_assoc, List.findSome?_append, e3, Option.none_or, List.cons_append, List.findSome?_cons, e4]
  rfl

end SvelteSyntax.Pkg00Front12
