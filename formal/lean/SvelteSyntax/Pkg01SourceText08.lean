/-
  Annex D.4 (SvelteSyntax), work package 01-source-text-08: the front end of a component from its source text to its
  abstract syntax or the code of its syntax error, with [TS] computed (sec-source-preprocessing, sec-typescript-parameter).

  `front` composes PreprocessComponentSource, IsTypeScriptSource over [[Text]] (`isTs`), the match of the grammar with the
  answers of the parsers for that value of [TS], the construction of the abstract syntax, and the code of a syntax error with
  notation.syntax-error.ts-retry. The command `component-front` runs it. The theorems are the requirements source.ts.* and
  source.bom.leading, for every source text and all answers of the parsers.
-/
import SvelteSyntax.Pkg01SourceText08Search
import SvelteSyntax.Pkg00Front04
import SvelteSyntax.BuildFacts

namespace SvelteSyntax.Pkg01SourceText08

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Full SvelteSyntax.Pkg00Front03
open SvelteSyntax.Pkg00Front01 (WhiteSpace)
open SvelteSyntax.Pkg00Front04 (TsNodes Typed firstCode noteCode noteCode_spec firstCode_none_iff)

/-- **What the parsers of ECMAScript and TypeScript say about one source text** (sec-external-nonterminals): the answers of the external
    nonterminals for each value of [TS], the TypeScript syntax in what they match with [TS] true, the declarations that they
    reject, and the top-level statements of a script. An oracle of the model. -/
structure Parsers where
  ext : Bool → Ext
  nodes : TsNodes
  decl : Bool → DeclOracle
  topLevel : Js → List TopLevelItem

/-- The result of the front end: [TS], [[Source]], the code of the syntax error or `none`, and the abstract syntax
    (sec-source-preprocessing, sec-grammar-notation-goal). -/
structure Outcome where
  ts : Bool
  source : Array Nat
  code : Option String
  component : Option Component

/-- The front end after step 1 of PreprocessComponentSource: [[Text]] decides [TS], and the grammar is matched against [[Source]]
    (sec-preprocesscomponentsource, sec-typescript-parameter). -/
def parseText (A : Array Nat → Parsers) (refs : NamedRefs) (p : Preprocessed) : Outcome :=
  let S := p.source.toArray
  let ts := isTs p.text
  let P := A S
  { ts, source := S
    code := noteCode S (P.ext ts) (if ts then none else some (P.ext true)) P.nodes (P.decl ts)
    component := Build.construct { S, ts, refs, topLevel := P.topLevel } (P.ext ts) }

/-- **The front end of a component** (sec-source-text-processing), from the source text that the compiler gets. -/
def front (A : Array Nat → Parsers) (refs : NamedRefs) (input : List Nat) : Outcome := parseText A refs (preprocess input)

/-- The answers respect the conventions of sec-external-nonterminals-conventions. -/
def Sound (A : Array Nat → Parsers) : Prop := ∀ S ts, ExtSound External.mayBeEmpty S ((A S).ext ts)

/-- **The component is parsed with [TS] = `ts`** (sec-typescript-parameter): the external nonterminals of the scripts and of the
    template all answer for this value.

    * `accepted`: the source text is accepted exactly when the grammar matches it with these answers;
    * `tree`: its abstract syntax is the one constructed with these answers;
    * `rejected`: otherwise, `c` being the code that the rules determine with these answers, the code is `js_parse_error` when [TS] is
      false, `c` is `expected_token` or `js_parse_error`, and the match with [TS] true succeeds and reads TypeScript syntax;
      and else it is `c` (notation.syntax-error.ts-retry). -/
structure ParsedAs (A : Array Nat → Parsers) (refs : NamedRefs) (input : List Nat) (ts : Bool) : Prop where
  value : (front A refs input).ts = ts
  accepted : let S := (front A refs input).source
    (front A refs input).code = none ↔ ∃ Γ, Match grammar S ((A S).ext ts) (.ref goal) 0 [] (some (S.size, Γ))
  tree : let S := (front A refs input).source
    (front A refs input).component = Build.construct { S, ts, refs, topLevel := (A S).topLevel } ((A S).ext ts)
  rejected : let S := (front A refs input).source
    ∀ c, firstCode S ((A S).ext ts) ts ((A S).decl ts) = some c →
      let retried := (c = "expected_token" ∨ c = "js_parse_error") ∧ ts = false ∧ Typed S ((A S).ext true) (A S).nodes
      (retried → (front A refs input).code = some "js_parse_error") ∧ (¬ retried → (front A refs input).code = some c)

variable {A : Array Nat → Parsers} {refs : NamedRefs} {input : List Nat}

set_option maxRecDepth 4000 in
/-- **The front end parses every component with the value of IsTypeScriptSource([[Text]])** (sec-typescript-parameter). -/
theorem parsed_as (hA : Sound A) : ParsedAs A refs input (isTs (preprocess input).text) := by
  let S := (preprocess input).source.toArray
  have hT : ∀ ts : Bool, ∀ XT, (if ts then none else some ((A S).ext true)) = some XT → ExtSound External.mayBeEmpty S XT := by
    intro ts XT h
    cases ts with
    | true => cases h
    | false => cases h; exact hA S true
  have hi : ∀ ts : Bool, (if ts then none else some ((A S).ext true)).isNone = ts := by intro ts; cases ts <;> rfl
  have key := fun ts => noteCode_spec (hA S ts) (hT ts) (A S).nodes ((A S).decl ts)
  refine ⟨rfl, (key _).1, rfl, ?_⟩
  intro S' c hc retried
  have h1 := (key (isTs (preprocess input).text)).2 c (by rw [hi]; exact hc)
  constructor
  · rintro ⟨h2, h3, h4⟩
    exact h1.1 ⟨h2, (A S).ext true, by rw [h3]; rfl, h4⟩
  · intro hn
    refine h1.2 ?_
    rintro ⟨h2, XT, h3, h4⟩
    refine hn ⟨h2, ?_⟩
    cases hb : isTs (preprocess input).text with
    | true => rw [hb] at h3; cases h3
    | false => rw [hb] at h3; cases h3; exact ⟨rfl, h4⟩

theorem parsed_of (hA : Sound A) {ts : Bool} (h : isTs (preprocess input).text = ts) : ParsedAs A refs input ts :=
  h ▸ parsed_as hA

/-- With [TS] true, the answers for [TS] false play no part, and there is no second match: the code of a syntax error is the one that the
    rules determine (source.ts.lang-attribute, notation.syntax-error.ts-retry). -/
theorem ParsedAs.typescript (h : ParsedAs A refs input true) : let S := (front A refs input).source
    ∀ c, firstCode S ((A S).ext true) true ((A S).decl true) = some c → (front A refs input).code = some c :=
  fun c hc => (h.rejected c hc).2 (by rintro ⟨-, h, -⟩; cases h)

/-- With [TS] false, a source text that ECMAScript does not accept is rejected: `js_parse_error` when it is one with TypeScript
    syntax, and the code of the original error when it is not one with [TS] true either (source.ts.other-values). -/
theorem ParsedAs.javascript (hA : Sound A) (h : ParsedAs A refs input false) : let S := (front A refs input).source
    (¬ ∃ Γ, Match grammar S ((A S).ext false) (.ref goal) 0 [] (some (S.size, Γ))) →
    ∃ c, firstCode S ((A S).ext false) false ((A S).decl false) = some c ∧
      ((c = "expected_token" ∨ c = "js_parse_error") → Typed S ((A S).ext true) (A S).nodes → (front A refs input).code = some "js_parse_error") ∧
      ((¬ ∃ Γ, Match grammar S ((A S).ext true) (.ref goal) 0 [] (some (S.size, Γ))) → (front A refs input).code = some c) := by
  intro S hn
  cases hc : firstCode S ((A S).ext false) false ((A S).decl false) with
  | none => exact absurd ((firstCode_none_iff (hA S false)).mp hc) hn
  | some c =>
    refine ⟨c, rfl, fun h1 h2 => (h.rejected c hc).1 ⟨h1, rfl, h2⟩, fun h1 => (h.rejected c hc).2 ?_⟩
    rintro ⟨-, -, Γ, F, h2, -⟩
    refine h1 ⟨Γ, ?_⟩
    simpa [strip] using h2.toMatch

/-! ## The first match -/

theorem tag_fresh {v tag rest : List Nat} (h : LangTag v tag) : Fresh (tag ++ rest) := by
  refine .inr ?_
  cases h <;> simp [scriptOpen]

theorem isTs_captured {s v : List Nat} (h : captured s = some v) : isTs s = (v == tsText) := by
  obtain ⟨r, rfl⟩ := captured_start h
  have := captured_comment h
  rw [show scriptOpen ++ r = 60 :: ([115, 99, 114, 105, 112, 116] ++ r) from rfl] at h this ⊢
  rw [isTs_step, this, h]; rfl

/-- **source.ts.first-match, source.ts.raw-text**, on texts: after a text in which nothing decides, the first start tag that R captures
    decides, whatever the text before it is and whatever follows. -/
theorem first_decides {pre tag rest v : List Nat} (hp : Passes pre) (ht : LangTag v tag) (h0 : v ≠ []) (hv : ∀ c ∈ v, valueChar c = true) :
    isTs (pre ++ (tag ++ rest)) = (v == tsText) := by
  rw [hp.isTs (tag_fresh ht), isTs_captured (ht.captured h0 hv)]

theorem ts_value : tsText ≠ [] ∧ ∀ c ∈ tsText, valueChar c = true := by decide

/-- **The first match of R decides, exactly** (source.ts.lang-attribute, source.ts.first-match, source.ts.other-values): for every source text, let `o` be the
    value that the first match of R outside comments captures, or `none` when there is no such match (`Decides`; there is one `o`,
    `decides_isTs`, `Decides.unique`). The component is parsed with [TS] true when `o` is `ts`, and with [TS] false when it is another value or `none`. -/
theorem decided (hA : Sound A) {o : Option (List Nat)} (h : Decides (preprocess input).text o) : ParsedAs A refs input (o == some tsText) := by
  refine parsed_of hA ?_
  rw [Bool.eq_iff_iff, isTs_iff, beq_iff_eq]
  exact ⟨fun h1 => h.unique h1, fun h1 => h1 ▸ h⟩

/-- **source.ts.lang-attribute**: a component with a start tag `<script ... lang="ts" ...>`, `lang='ts'`, or `lang=ts` followed by U+0020
    or `>`, is parsed with [TS] true, in its scripts and in its template. The start tag is any one whose value of `lang` R
    captures (`LangTag`): of the instance or the module script, first in the component or after markup, comments and scripts without
    `lang` (`Passes`). -/
theorem lang_attribute (hA : Sound A) {pre tag rest : List Nat} (h : (preprocess input).text = pre ++ (tag ++ rest)) (hp : Passes pre)
    (ht : LangTag tsText tag) : ParsedAs A refs input true :=
  parsed_of hA (by rw [h, first_decides hp ht ts_value.1 ts_value.2]; rfl)

/-- **source.ts.first-match**: the first start tag that R captures decides; what follows it in the component does not matter. After
    `lang="js"`, another script with `lang="ts"` leaves [TS] false. -/
theorem first_match (hA : Sound A) {pre tag rest v : List Nat} (h : (preprocess input).text = pre ++ (tag ++ rest)) (hp : Passes pre)
    (ht : LangTag v tag) (h0 : v ≠ []) (hv : ∀ c ∈ v, valueChar c = true) : ParsedAs A refs input (v == tsText) :=
  parsed_of hA (by rw [h, first_decides hp ht h0 hv])

/-- **source.ts.first-match**, exactly: [TS] is true if and only if the search (`Decides`) ends at a start tag with the value `ts`. -/
theorem first_match_iff : (front A refs input).ts = true ↔ Decides (preprocess input).text (some tsText) := isTs_iff

/-- **source.ts.other-values**: another value of `lang` in the first start tag that R captures gives [TS] false, whatever follows. The
    component is parsed as ECMAScript, and `ParsedAs.javascript` gives the code of TypeScript syntax in it. -/
theorem other_value (hA : Sound A) {pre tag rest v : List Nat} (h : (preprocess input).text = pre ++ (tag ++ rest)) (hp : Passes pre)
    (ht : LangTag v tag) (h0 : v ≠ []) (hv : ∀ c ∈ v, valueChar c = true) (hn : v ≠ tsText) : ParsedAs A refs input false :=
  parsed_of hA (by rw [h, first_decides hp ht h0 hv]; simpa using hn)

/-- **What gives [TS] true is always `<script`, white space and later `lang=` with the value `ts`, letter for letter**
    (source.ts.other-values, source.ts.case-sensitive, source.ts.no-space-after-equals). -/
theorem ts_text {s : List Nat} (h : isTs s = true) :
    ∃ p d x t, WhiteSpace d ∧ s = p ++ scriptOpen ++ d :: x ++ langOpen ++ t ∧ LangValue t tsText := by
  replace h := isTs_iff.mp h
  generalize ho : some tsText = o at h
  induction h with
  | done => cases ho
  | @comment c r o _ _ ih =>
    obtain ⟨p, d, x, t, h1, rfl, h2⟩ := ih ho
    exact ⟨commentOpen ++ c ++ commentEnd ++ p, d, x, t, h1, by simp, h2⟩
  | @tag s v hc =>
    cases ho
    obtain ⟨d, x, t, h1, rfl, h2⟩ := captured_spec hc
    exact ⟨[], d, x, t, h1, by simp, h2⟩
  | @skip c s o _ _ _ ih =>
    obtain ⟨p, d, x, t, h1, rfl, h2⟩ := ih ho
    exact ⟨c :: p, d, x, t, h1, by simp, h2⟩

/-- **source.ts.other-values**, for all scripts of a component together: when no `lang=` of the text has the value `ts`, [TS] is false. The value
    may be empty or contain white space (`lang=""`, `lang="ts "`), which R does not capture. -/
theorem no_ts_value (hA : Sound A) (h : ∀ x t, (preprocess input).text = x ++ langOpen ++ t → ¬ LangValue t tsText) :
    ParsedAs A refs input false := by
  refine parsed_of hA (Bool.eq_false_iff.mpr fun h1 => ?_)
  obtain ⟨p, d, x, t, -, h2, h3⟩ := ts_text h1
  exact h _ t h2 h3

/-- **source.ts.comment**: an HTML comment does not count, whatever it contains: [TS] is that of the text after the comment. -/
theorem comment_ignored (hA : Sound A) {pre c rest : List Nat} (h : (preprocess input).text = pre ++ (commentOpen ++ c ++ commentEnd ++ rest))
    (hp : Passes pre) (hc : NoEnd c) : ParsedAs A refs input (isTs rest) := by
  refine parsed_of hA ?_
  have h1 := comment_of hc (r := rest)
  rw [h, hp.isTs (.inr rfl)]
  rw [show commentOpen ++ c ++ commentEnd ++ rest = 60 :: ([33, 45, 45] ++ c ++ commentEnd ++ rest) from rfl] at h1 ⊢
  rw [isTs_step, h1]

/-- **source.ts.raw-text**: the text `<script`, white space, any text `x` without `>`, `lang=` and the value decides wherever it is: `pre` is any
    text in which nothing decides, such as the beginning of a script up to the middle of a string literal, or of an expression tag or of an
    element, and `x` can end in the first part of a name, such as `data-`. -/
theorem raw_text (hA : Sound A) {pre w x l b rest v : List Nat} (hp : Passes pre) (hw : w ≠ []) (hws : ∀ c ∈ w, WhiteSpace c) (hx : 62 ∉ x)
    (h0 : v ≠ []) (hv : ∀ c ∈ v, valueChar c = true) (hl : Written v l b) (hb : 62 ∉ b) (hn : NoLang (l ++ b))
    (h : (preprocess input).text = pre ++ (scriptOpen ++ w ++ x ++ langOpen ++ l ++ b ++ [62] ++ rest)) :
    ParsedAs A refs input (v == tsText) :=
  first_match hA h hp (.first hw hws hx hl hb hn) h0 hv

/-- **source.ts.no-space-after-equals**: `<script`, attributes, `lang=`, white space, and any text up to the `>`. After U+0020 the start tag is no match
    of R, and [TS] is that of the text after it; after other white space [TS] is false. In both cases the start tag does not make [TS]
    true. The start tag has no other `lang=`, and its attributes may have values whose quotation marks are closed. -/
theorem no_space (hA : Sound A) {pre w a u rest : List Nat} {d : Nat} (hp : Passes pre) (hw : w ≠ []) (hws : ∀ c ∈ w, WhiteSpace c)
    (ha : ∀ c ∈ a, c ≠ 60 ∧ c ≠ 62) (hd : WhiteSpace d) (hu : ∀ c ∈ u, c ≠ 60 ∧ c ≠ 62) (hq : Closed (a ++ langOpen ++ d :: u))
    (hna : NoLang (a ++ [108, 97, 110, 103])) (hn : NoLang u)
    (h : (preprocess input).text = pre ++ (scriptOpen ++ (w ++ a ++ langOpen ++ d :: u) ++ 62 :: rest)) :
    ParsedAs A refs input (d == 32 && isTs rest) := by
  refine parsed_of hA ?_
  rw [h, hp.isTs (.inr rfl)]
  by_cases h32 : d = 32
  · subst h32
    have h1 : captured (scriptOpen ++ (w ++ a ++ langOpen ++ 32 :: u) ++ 62 :: rest) = none := by
      refine captured_space ?_ fun x t e => ⟨u, lang_once (a := w ++ a) (u := 32 :: u) ?_ (hn.cons (by decide)) e⟩
      · have := Closed.ws hws hq
        simpa using this
      · have := NoLang.ws hws hna
        simpa using this
    rw [List.append_assoc] at h1 ⊢
    rw [isTs_script h1]
    have hw60 : 60 ∉ w := fun h => absurd (isWs_iff.mpr (hws _ h)) (by decide)
    have : 60 ∉ w ++ a ++ langOpen ++ 32 :: u ++ [62] := by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨⟨⟨⟨hw60, fun h => (ha _ h).1 rfl⟩, by decide⟩, by decide, fun h => (hu _ h).1 rfl⟩, by decide⟩
    have h2 := isTs_others (s := rest) this
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h2 ⊢
    rw [h2]; rfl
  · have hdv : valueChar d = true := by
      cases hc : valueChar d with
      | true => rfl
      | false =>
        have h1 := isWs_iff.mpr hd
        simp only [valueChar, Bool.not_eq_false', List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl
        · exact absurd h1 (by decide)
        · exact absurd h1 (by decide)
        · exact absurd rfl h32
        · exact absurd h1 (by decide)
    obtain ⟨v, z, h1, h2, h3⟩ := split_run valueChar u
    have h4 : LangValue (d :: u ++ 62 :: rest) (d :: v) := by
      refine .unquoted (z := z ++ 62 :: rest) (by simp) ?_ ?_ (by simp) (by rw [h1]; simp)
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact hdv
        · exact h2 c hc
      · intro c hc
        cases z with
        | nil => cases hc; rfl
        | cons e z => cases hc; exact h3 _ rfl
    have h108 : d ≠ 108 := by rintro rfl; exact absurd (isWs_iff.mpr hd) (by decide)
    have h5 := captured_last (w := w) (x := a) (t := d :: u) (rest := rest) hw (fun c h => isWs_iff.mpr (hws c h))
      (fun h => (ha _ h).2 rfl)
      (by
        intro h
        rcases List.mem_cons.mp h with h | h
        · exact absurd (isWs_iff.mpr (h ▸ hd)) (by decide)
        · exact (hu _ h).2 rfl) h4
      (by
        intro x' t' e hlt v' _
        have e' : a ++ (langOpen ++ d :: u) = x' ++ (langOpen ++ t') := by simpa using e
        rcases List.append_eq_append_iff.mp e' with ⟨k, h6, h7⟩ | ⟨k, h6, h7⟩
        · cases k with
          | nil => rw [h6] at hlt; simp at hlt
          | cons c k =>
            simp only [langOpen, List.cons_append, List.nil_append, List.cons.injEq] at h7
            have h8 : NoLang (97 :: 110 :: 103 :: 61 :: d :: u) :=
              ((((hn.cons h108).cons (by decide)).cons (by decide)).cons (by decide)).cons (by decide)
            exact h8 k t' (by rw [h7.2]; simp [langOpen])
        · rw [h6] at hlt; simp only [List.length_append] at hlt; omega)
    have e : scriptOpen ++ (w ++ a ++ langOpen ++ d :: u) ++ 62 :: rest = scriptOpen ++ w ++ a ++ langOpen ++ d :: u ++ 62 :: rest := by simp
    rw [e, isTs_captured h5]
    have h116 : d ≠ 116 := by rintro rfl; exact absurd (isWs_iff.mpr hd) (by decide)
    have h7 : (d == 116) = false := by simp [h116]
    have h8 : (d == 32) = false := by simp [h32]
    rw [h8, Bool.false_and, show ((d :: v) == tsText) = (d == 116 && v == [115]) from rfl, h7, Bool.false_and]

/-- An ASCII letter in lower case (source.ts.case-sensitive). -/
def lower (c : Nat) : Nat := if 65 ≤ c ∧ c ≤ 90 then c + 32 else c

/-- **source.ts.case-sensitive**: a start tag whose name is `script` in another case, such as `<SCRIPT lang="ts">`, does not count: [TS] is that
    of the text after it. (`ts_text` says the same of `lang` and of `ts`.) -/
theorem case_sensitive (hA : Sound A) {pre n b rest : List Nat} (hp : Passes pre) (hn : n.map lower = [115, 99, 114, 105, 112, 116])
    (hne : n ≠ [115, 99, 114, 105, 112, 116]) (hb : 60 ∉ b) (h : (preprocess input).text = pre ++ (60 :: n ++ b ++ 62 :: rest)) :
    ParsedAs A refs input (isTs rest) := by
  refine parsed_of hA ?_
  rw [h, hp.isTs (.inr rfl)]
  have hlen : n.length = 6 := by simpa using congrArg List.length hn
  have h60 : 60 ∉ n := by
    intro h
    have : lower 60 ∈ n.map lower := List.mem_map_of_mem h
    rw [hn] at this; exact absurd this (by decide)
  have h1 : captured (60 :: n ++ b ++ 62 :: rest) = none := by
    cases h1 : captured (60 :: n ++ b ++ 62 :: rest) with
    | none => rfl
    | some v =>
      obtain ⟨r, e⟩ := captured_start h1
      have e : n ++ (b ++ 62 :: rest) = [115, 99, 114, 105, 112, 116] ++ r := by simpa [scriptOpen] using e
      exact absurd (List.append_inj e hlen).1 hne
  have h2 : comment (60 :: n ++ b ++ 62 :: rest) = none := by
    rw [comment_none]
    intro c r _ e
    have : n.head? = some 33 := by
      cases n with
      | nil => cases hlen
      | cons d n => simp only [commentOpen, List.cons_append, List.cons.injEq] at e; rw [e.2.1]; rfl
    cases n with
    | nil => cases hlen
    | cons d n =>
      cases this
      simp only [List.map_cons, List.cons.injEq] at hn
      exact absurd hn.1 (by decide)
  simp only [List.cons_append] at h1 h2 ⊢
  rw [isTs_skip h2 h1]
  have : 60 ∉ n ++ b ++ [62] := by simp [h60, hb]
  have := isTs_others (s := rest) this
  simpa using this

/-! ## A leading byte order mark -/

/-- **source.bom.leading**: a component whose source text begins with U+FEFF is the component of the text after it: [TS], [[Source]], the code
    of the syntax error and the abstract syntax, with all its text nodes and all its positions, are those of the source text without the
    U+FEFF. (`hs`: when a second U+FEFF follows, the text after the first one would lose it as well, `bom_once`.) -/
theorem bom_leading {s : List Nat} (hs : s.head? ≠ some 0xFEFF) : front A refs (0xFEFF :: s) = front A refs s := by
  unfold front
  have h := preprocess_text s
  rw [ite_eq_right hs] at h
  have : preprocess (0xFEFF :: s) = preprocess s := by
    have h1 : preprocess (0xFEFF :: s) = ⟨s, trimEndWs s⟩ := rfl
    have h2 : (preprocess s).source = trimEndWs (preprocess s).text := rfl
    rw [h1]
    cases hq : preprocess s with
    | mk t u => rw [hq] at h h2; simp only at h h2; rw [h2, h]
  rw [this]

/-- **source.bom.leading**, for every text after the U+FEFF: exactly that text is parsed. So only a single U+FEFF is ignored. -/
theorem bom_once (s : List Nat) : front A refs (0xFEFF :: s) = parseText A refs ⟨s, trimEndWs s⟩ := rfl

end SvelteSyntax.Pkg01SourceText08
