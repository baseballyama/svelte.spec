/-
  Annex D.4 (SvelteSyntax), work package 00-front-04: the literals, expressions and patterns that expression
  tags, special tags and declaration tags require (notation.syntax-error.expected-token,
  notation.syntax-error.js-parse-error, sec-externalpattern), and a declaration tag whose declaration the ECMAScript parser does
  not read (notation.external.lexical-declaration.eof, notation.external.lexical-declaration.error), for
  every source text, inside every open construct (`Open`, sec-blocks-syntax-errors).
-/
import SvelteSyntax.Pkg00Front04
import SvelteSyntax.Pkg02Markup01Ends

namespace SvelteSyntax.Pkg00Front04

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.RowsFail SvelteSyntax.Pkg00Front01 SvelteSyntax.Pkg09ControlFlow01
open SvelteSyntax.Pkg10TemplateTags01 (WordAt Parser DeclarationsBy hasAt_iff declWord_iff)
open SvelteSyntax.Pkg10TemplateTags02 (DeclAt root_of_node word_letter decls_kept Clean cleanNTs clean_frames
  clean_start nodeNTs outer_frames findSome_const
  node_special)

variable {S : Array Nat} {X : Ext} {D : DeclOracle} {i j k n pm t u v e : Nat} {c : String} {Γ : Env}
  {fs s : Stk} {ex : Expected} {ts : Bool} {κ : Kind} {P : Parser}

/-! ## The farthest failures inside a tag

An expression tag, a special tag or a declaration tag that is read up to `pm`, where a literal or an external nonterminal
fails (sec-expression-tag-syntax, sec-special-tags, sec-declaration-tag-syntax). -/

/-- The nonterminals on the stack of a failure in such a tag. -/
def tagNTs : List Nat := [0, 19, 92] ++ cleanNTs

/-- The external nonterminals that these tags require. -/
def tagExternals : List External := [.expression, .pattern]

/-- What fails at `pm`: the white space before what is required, a literal at its first code point, or an external nonterminal,
    with the code `c`, which only `some c` allows. -/
inductive What (S : Array Nat) (X : Ext) (ts : Bool) (o : Option String) (pm : Nat) : Nat × Nat → Expected → Prop
  | space {j : Nat} : What S X ts o pm (0, j) .cls
  | required {j : Nat} : j < pm → What S X ts o pm (1, j) .cls
  | lit {k j d : Nat} : k ∈ braceTags → What S X ts o pm (k, j) (.lit [d] 0)
  | ext {k j i : Nat} {e : External} {c : String} : k ∈ braceTags → e ∈ tagExternals → o = some c → extCode S X ts e i = c →
      What S X ts o pm (k, j) (.ext e i)

/-- A failure at `pm` in the tag at `t`. -/
def InTag (S : Array Nat) (X : Ext) (ts : Bool) (o : Option String) (t pm : Nat) : FailProp := fun fs _ ex =>
  Around pm fs ∧ (∃ s₁ s₂, fs = s₁ ++ (16, t) :: s₂ ∧ ∀ f ∈ s₁, f.1 ∈ tagNTs) ∧ ∃ f r, fs = f :: r ∧ What S X ts o pm f ex

/-- The failures that are allowed: before `pm`, or at `pm` in the tag. -/
def Allow (S : Array Nat) (X : Ext) (D : DeclOracle) (ts : Bool) (o : Option String) (t pm : Nat) : FailProp := fun fs p ex =>
  (p < pm ∨ p = pm ∧ InTag S X ts o t pm fs p ex) ∧ DeclOk S X D ex

/-- The failure that decides the code: that of the external nonterminal, or that of the missing literal. -/
def Main (o : Option String) (pm : Nat) : FailProp := fun fs p ex => p = pm ∧
  match o with
  | some _ => ∃ e i, ex = .ext e i ∧ e ∈ tagExternals
  | none => braceRule ⟨ex, fs⟩ = some "expected_token"

theorem allow_low {o : Option String} : Low S X D pm (Allow S X D ts o t pm) := ⟨fun _ _ _ h hd => ⟨.inl h, hd⟩⟩

/-- **The text before `pm` is not taken for a tag that decides the code** (sec-blocks-syntax-errors): `Errors.tagAt` looks
    backwards for a marker, and `Errors.specificCode` for a `<`. Where a literal is missing (`o` is `none`), the marker
    `/` does not matter. -/
structure EndText (S : Array Nat) (o : Option String) (pm : Nat) : Prop where
  code : o = none ∨ ∀ x : Failure, (∀ f ∈ x.stack, f.1 ∈ tagNTs) → tagCode S pm x = none
  cont : ∀ x, contContext S pm x = none
  angle : cpAt S (pm - 1) ≠ 60

theorem EndText.of {o : Option String} (h1 : tagAt S pm = none) (h2 : cpAt S (pm - 1) ≠ 60) : EndText S o pm :=
  ⟨.inr fun x _ => by unfold tagCode; rw [h1], fun x => by unfold contContext; rw [h1], h2⟩

/-- No frame of `tagNTs` is one that the rules for start tags, attribute values, end tags and style sheets look for
    (sec-start-tags, sec-styling). -/
theorem tag_find {fs : Stk} (h : ∀ f ∈ fs, f.1 ∈ tagNTs) {k : Nat} (hk : tagNTs.contains k = false) :
    fs.find? (·.1 == k) = none := by
  rw [List.find?_eq_none]
  intro f hf hc
  rw [beq_iff_eq] at hc
  have := List.contains_iff_mem.mpr (h f hf)
  rw [hc, hk] at this; cases this

/-- The rules for block tags give no code in these tags (sec-blocks-syntax-errors). -/
theorem no_block {o : Option String} (h : InTag S X ts o t pm fs pm ex) :
    blockCode S X ts pm ⟨ex, fs⟩ = none ∧ tagWeak S pm ⟨ex, fs⟩ = none ∧ inCommentTag S pm ⟨ex, fs⟩ = false := by
  obtain ⟨hA, -, f, r, -, hw⟩ := h
  refine ⟨hA.code (.inl (by cases hw <;> simp)), ?_, ?_⟩
  · unfold tagWeak eofInClause
    rw [hA.outside.inTag]
    simp only
    cases hr : readTag fs with
    | none => simp
    | some f =>
      have h : ∀ k ∈ contents, [NT.IfBlockElseIf, NT.IfBlockElse, NT.EachBlockElse, NT.AwaitBlockThen,
        NT.AwaitBlockCatch].contains k = false := by decide
      simp only [h _ (List.contains_iff_mem.mp (hA.outside _ hr))]
      simp
  · unfold inCommentTag
    simp only
    cases hr : readTag fs with
    | none => rfl
    | some f => simp only [(content_not_tag (hA.outside _ hr)).2.1, Bool.false_and]

/-- Before the end of the source text no clause gives a code, except for the marker before `pm`
    (sec-grammar-notation-syntax-errors). -/
theorem specific_tag {o : Option String} (h : InTag S X ts o t pm fs pm ex) (hf : ∀ f ∈ fs, f.1 ∈ tagNTs)
    (hE : EndText S o pm) (hlt : pm < S.size) :
    specificCode S X pm ⟨ex, fs⟩ = none ∨ specificCode S X pm ⟨ex, fs⟩ = tagCode S pm ⟨ex, fs⟩ := by
  obtain ⟨-, -, f, r, rfl, hw⟩ := h
  have hex : ex = .cls ∨ (∃ cs, ex = .lit cs 0) ∨ ∃ i, ex = .ext .expression i ∨ ex = .ext .pattern i := by
    cases hw with
    | space | required => exact .inl rfl
    | lit => exact .inr (.inl ⟨_, rfl⟩)
    | @ext k j i e c _ he =>
      simp only [tagExternals, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact .inr (.inr ⟨i, .inl rfl⟩)
      · exact .inr (.inr ⟨i, .inr rfl⟩)
  have hfind : ∀ k ∈ [NT.CssNth, NT.CssPseudoArguments, NT.CssComplexSelector,
      NT.CssPseudoComplexSelector, NT.CssPercentage, NT.CssSelectorList, NT.CssValueItem, NT.CssIdentifier,
      NT.EndTag, NT.StartTagItem, NT.Attribute, NT.ComponentStaticAttribute, NT.Css], (f :: r).find? (·.1 == k) = none := by
    intro k hk
    exact tag_find hf (by revert k; decide)
  have h60 : (cpAt S (pm - 1) == 60) = false := by simpa using hE.angle
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hfind
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13⟩ := hfind
  have hnm : (ex == Expected.notMatched) = false := by rcases hex with rfl | ⟨cs, rfl⟩ | ⟨i, rfl | rfl⟩ <;> rfl
  have he : ¬ pm ≥ S.size := by omega
  unfold specificCode
  simp only [he, ite_false, hnm, Bool.false_and, f1, f2, f3, f4, f5,
    f6, f7, f8, f9, f10, f11, f12, f13, h60, Bool.and_false, Option.map_none, Option.any_none, Option.isSome_none,
    Bool.or_self]
  cases hc : tagCode S pm ⟨ex, f :: r⟩ with
  | some d => rcases hex with rfl | ⟨cs, rfl⟩ | ⟨i, rfl | rfl⟩ <;> simp
  | none => rcases hex with rfl | ⟨cs, rfl⟩ | ⟨i, rfl | rfl⟩ <;> simp

theorem no_specific (h : InTag S X ts (some c) t pm fs pm ex) (hf : ∀ f ∈ fs, f.1 ∈ tagNTs)
    (hE : EndText S (some c) pm) (hlt : pm < S.size) : specificCode S X pm ⟨ex, fs⟩ = none := by
  rcases specific_tag h hf hE hlt with h1 | h1
  · exact h1
  · rw [h1]; exact hE.code.resolve_left (by simp) _ hf

/-- The defaults (sec-grammar-notation-syntax-errors): the code of the external nonterminal, and otherwise only the last
    default. -/
theorem defaults {o : Option String} (h : InTag S X ts o t pm fs pm ex) (hf : ∀ f ∈ fs, f.1 ∈ tagNTs) :
    (∀ d, defaultCode S X ts pm true ⟨ex, fs⟩ = some d → o = some d) ∧
      (∀ d, defaultCode S X ts pm false ⟨ex, fs⟩ = some d → o = some d ∨ d = "expected_token") ∧
      ∀ e i, ex = .ext e i → e ∈ tagExternals → defaultCode S X ts pm true ⟨ex, fs⟩ ≠ none := by
  obtain ⟨-, -, f, r, rfl, hw⟩ := h
  have h1 : (f :: r).find? (·.1 == NT.IdentifierStart) = none := tag_find hf (by decide)
  have h2 : (f :: r).find? (·.1 == NT.Identifier) = none := tag_find hf (by decide)
  have hp : ∀ e ∈ tagExternals, parserExternal e = true := by simp [tagExternals, parserExternal]
  unfold defaultCode
  simp only [h1, h2, List.head?_cons, Option.map_none]
  cases hw with
  | space => simp [NT.RequiredWhiteSpace]
  | required h => simp [NT.RequiredWhiteSpace, Nat.ne_of_lt h]
  | lit hk =>
    refine ⟨by simp, ?_, by simp⟩
    intro d
    simp only [Bool.false_and, Bool.or_false]
    split
    · rename_i h; simp at h
    · split <;> simp <;> intro h <;> exact .inr h.symm
  | ext hk he ho hc =>
    subst ho hc
    refine ⟨?_, ?_, ?_⟩ <;> simp [hp _ he]

/-! ## The end of the source text -/

/-- A code that a clause gives at the end of the source text: `expected_token`, or a code that `keep` does not have. -/
def endCode (c : String) : Bool :=
  (c == "expected_token" || !keep.contains c) && c != "element_invalid_closing_tag"

/-- Every code of `a` is an `endCode`. -/
def Ends (a : Option String) : Prop := ∀ c, a = some c → endCode c = true

theorem Ends.none : Ends none := by rintro _ ⟨⟩
theorem Ends.some (h : endCode c = true) : Ends (some c) := by rintro _ ⟨⟩; exact h
theorem Ends.ite {p : Prop} [Decidable p] {a b : Option String} (ha : Ends a) (hb : Ends b) : Ends (if p then a else b) := by
  split <;> assumption

theorem endCode_iff (h : endCode c = true) : (c = "expected_token" ∨ keep.contains c = false) ∧ c ≠ "element_invalid_closing_tag" := by
  simpa [endCode] using h

/-- The codes of `Errors.tagCode` say what is wrong with a marker, or `expected_token`. -/
theorem tagCode_end (x : Failure) : Ends (tagCode S pm x) := by
  unfold tagCode
  split
  · exact .none
  · dsimp only
    repeat' first
      | exact Ends.none
      | exact Ends.some rfl
      | apply Ends.ite
      | split

theorem tagCode_not_eof (x : Failure) : tagCode S pm x ≠ some "unexpected_eof" := by
  have key : ∀ {a : Option String}, (∀ c, a = some c → c ≠ "unexpected_eof") → a ≠ some "unexpected_eof" :=
    fun h h' => h _ h' rfl
  apply key
  have h0 : ∀ c, (none : Option String) = some c → c ≠ "unexpected_eof" := by rintro _ ⟨⟩
  have h1 : ∀ {d}, (d == "unexpected_eof") = false → ∀ c, some d = some c → c ≠ "unexpected_eof" := by
    rintro d h _ ⟨⟩; simpa using h
  have h2 : ∀ {p : Prop} [Decidable p] {a b : Option String}, (∀ c, a = some c → c ≠ "unexpected_eof") →
      (∀ c, b = some c → c ≠ "unexpected_eof") → ∀ c, (if p then a else b) = some c → c ≠ "unexpected_eof" := by
    intro p _ a b ha hb; split <;> assumption
  unfold tagCode
  split
  · exact h0
  · dsimp only
    repeat' first
      | exact h0
      | exact h1 rfl
      | apply h2
      | split

theorem specific_end (x : Failure) (hp : S.size ≤ pm) : Ends (specificCode S X pm x) := by
  unfold specificCode
  simp only [ge_iff_le, hp, ite_true]
  repeat' first
    | exact Ends.none
    | exact Ends.some rfl
    | exact tagCode_end _
    | apply Ends.ite
    | split

/-- At the end of the source text, `Errors.tagAt` finds a marker with only letters after it. -/
theorem tagAt_letters {t u : Nat} (h : tagAt S S.size = some (t, u)) : u < S.size ∧
    ∀ m, u < m → m < S.size → isAsciiLetter (cpAt S m) = true := by
  have hrun : ∀ n i m, backWhile S isAsciiLetter n i ≤ m → m < i → isAsciiLetter (cpAt S m) = true := by
    intro n
    induction n with
    | zero => intro i m h1 h2; unfold backWhile at h1; omega
    | succ n ih =>
      intro i m h1 h2
      unfold backWhile at h1
      split at h1
      · rename_i h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        rcases Nat.lt_or_eq_of_le (show m ≤ i - 1 by omega) with h3 | h3
        · exact ih _ _ h1 h3
        · rw [h3]; exact h.2
      · omega
  have hle := (Pkg10TemplateTags01.backWhile_run S isAsciiLetter S.size S.size (Nat.le_refl _)).1
  have hend : cpAt S S.size = 0x110000 := cpAt_end (Nat.le_refl _)
  unfold tagAt at h
  simp only [hend] at h
  rw [ite_eq_right (by simp)] at h
  split at h
  · rename_i hk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
    simp only [Option.bind_some] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨by omega, fun m h1 h2 => hrun S.size S.size m (by omega) h2⟩
    · cases h
  · cases h

/-- The code of a continuation tag that ends the source text (if.continuation-precedence) is never
    `expected_whitespace`. -/
theorem continuation_end {x : Failure} {k : Nat} {fr : Stk} (h : contContext S S.size x = some (u, k, fr))
    (hc : ifContinuationCode S u false = some c) : endCode c = true := by
  have ht : ∃ t, tagAt S S.size = some (t, u) := by
    unfold contContext at h
    dsimp only at h
    split at h
    · cases h
    · rename_i t u' ht
      repeat' (first | split at h | (dsimp only at h; split at h) | (cases h; done))
      all_goals (cases h; exact ⟨t, ht⟩)
  obtain ⟨t, ht⟩ := ht
  obtain ⟨-, hl⟩ := tagAt_letters ht
  unfold ifContinuationCode at hc
  split at hc
  · cases hc; rfl
  · split at hc
    · cases hc; rfl
    · simp only [Bool.false_eq_true, ite_false] at hc
      split at hc
      · cases hc; rfl
      · rename_i hn
        have h5 : S.size ≤ u + 5 := by
          apply Classical.byContradiction
          intro h
          exact hn (hl _ (by omega) (by omega))
        have hv : skipWsFrom S S.size (u + 5) = u + 5 :=
          skipWs_eq ⟨Nat.le_refl _, fun _ _ _ => by omega, fun ⟨d, hd, _⟩ => by
            have := (Array.getElem?_eq_some_iff.mp hd).1; omega⟩
        unfold elseRest at hc
        simp only [hv, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ite_false] at hc
        split at hc
        · cases hc
        · cases hc; rfl

set_option maxRecDepth 4000 in
theorem cont_end (x : Failure) : Ends (Int.contPrecedence S X pm x) := by
  unfold Int.contPrecedence Int.awaitContinuationCode eachContinuationCode
  repeat' first
    | exact Ends.none
    | exact Ends.some rfl
    | apply Ends.ite
    | split

theorem fix_end (x : FailureL) :
    Ends ((fixCont S S.size x.fail (specificCode S X S.size x.fail)).map (refineAuto S S.size x)) := by
  have key : Ends (fixCont S S.size x.fail (specificCode S X S.size x.fail)) := by
    have hs := specific_end (X := X) x.fail (Nat.le_refl S.size)
    unfold fixCont
    split
    · rename_i hct
      refine .ite (.ite (fun d hd => continuation_end hct hd) (.ite ?_ hs)) hs
      unfold eachContinuationCode
      repeat' first
        | exact Ends.none
        | exact Ends.some rfl
        | apply Ends.ite
    · exact hs
  intro c h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨d, hd, rfl⟩ := h
  have hd := key d hd
  have : refineAuto S S.size x d = d := by unfold refineAuto; simp [(endCode_iff hd).2]
  rwa [this]

/-- Before the end of the source text, where a literal is missing: the code of the marker `/`, if any. -/
theorem fix_mid {x : FailureL} (h : InTag S X ts none t pm x.fail.stack pm x.fail.expected) (hf : ∀ f ∈ x.fail.stack, f.1 ∈ tagNTs)
    (hE : EndText S none pm) (hlt : pm < S.size) :
    Ends ((fixCont S pm x.fail (specificCode S X pm x.fail)).map (refineAuto S pm x)) ∧
      (fixCont S pm x.fail (specificCode S X pm x.fail)).map (refineAuto S pm x) ≠ some "unexpected_eof" := by
  have hs' : specificCode S X pm x.fail ≠ some "unexpected_eof" := by
    rcases specific_tag h hf hE hlt with h1 | h1
    · rw [show x.fail = ⟨x.fail.expected, x.fail.stack⟩ from rfl, h1]; simp
    · rw [show x.fail = ⟨x.fail.expected, x.fail.stack⟩ from rfl, h1]; exact tagCode_not_eof _
  have hs : Ends (specificCode S X pm x.fail) := by
    rcases specific_tag h hf hE hlt with h1 | h1
    · rw [show x.fail = ⟨x.fail.expected, x.fail.stack⟩ from rfl, h1]; exact .none
    · rw [show x.fail = ⟨x.fail.expected, x.fail.stack⟩ from rfl, h1]; exact tagCode_end _
  have key : fixCont S pm x.fail (specificCode S X pm x.fail) = specificCode S X pm x.fail := by
    unfold fixCont; rw [hE.cont]
  rw [key]
  have hr : (specificCode S X pm x.fail).map (refineAuto S pm x) = specificCode S X pm x.fail := by
    cases hd : specificCode S X pm x.fail with
    | none => rfl
    | some d =>
      have : refineAuto S pm x d = d := by unfold refineAuto; simp [(endCode_iff (hs d hd)).2]
      rw [Option.map_some, this]
  rw [hr]
  exact ⟨hs, hs'⟩

/-! ## From the failures to the code -/

/-- **The code of a source text whose farthest failures are in such a tag** (sec-grammar-notation-syntax-errors): that of the
    external nonterminal that fails, or `expected_token` where only literals and white space are missing. The
    condition `EndText` is needed only before the end of the source text. -/
theorem code_of_tag {o : Option String} (hA : Answers S X) (ht : t < pm) (hE : pm < S.size → EndText S o pm)
    (ho : ∀ c, o = some c → pm < S.size ∧ (keep.contains c = true ∨ c = "unexpected_eof")) (hpm : pm ≤ S.size)
    (x : RootDead S X (Allow S X D ts o t pm) (Main o pm)) : firstCode S X ts D = some (o.getD "expected_token") := by
  obtain ⟨e₀, he, x⟩ := x
  obtain ⟨r', fl, h1, h2, h3, h4, ⟨y, hy, hmain⟩, h6⟩ := run_of_J hA.sound x
  have hrec := runL_recorded S X (fuel S.size)
  rw [h1] at hrec
  have hr : acceptedL S.size (some r') = false := by
    cases r' with
    | none => rfl
    | some p =>
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h2
      simp only [acceptedL, beq_eq_false_iff_ne]
      rw [h2.1]; exact he
  have hdc : Int.declCodeInt S X D fl.decls = none := by
    unfold Int.declCodeInt
    rw [List.findSome?_eq_none_iff]
    intro d hd
    obtain ⟨fs, p, h⟩ := h6 d hd
    exact h d rfl
  have hfr : ∀ z ∈ fl.fails, ∀ f ∈ z.fail.stack, f.1 ∈ tagNTs := by
    intro z hz
    obtain ⟨-, ⟨s₁, s₂, g1, g2⟩, -⟩ := h4 z hz
    obtain ⟨s', a, q, Δ, hs, hch, -⟩ := hrec z hz
    rw [List.append_nil] at hs
    have g5 := outer_frames hch s₁ s₂ t (by rw [← hs, g1])
    intro f hf
    rw [g1] at hf
    rcases List.mem_append.mp hf with hf | hf
    · exact g2 f hf
    · rcases List.mem_cons.mp hf with rfl | hf
      · exact List.mem_append_right _ (List.mem_append_left _ (by simp [nodeNTs]))
      · exact List.mem_append_right _ (List.mem_append_left _ (g5 f hf))
  have hcss : cssEof S fl.toFarthest = none := by
    have : (fl.toFarthest.fails.any fun x => x.stack.any (·.1 == NT.Css)) = false := by
      rw [List.any_eq_false]
      intro x hx
      obtain ⟨y, hy, rfl⟩ : ∃ y ∈ fl.fails, y.fail = x := by simpa [FarthestL.toFarthest] using hx
      rw [List.any_eq_true]
      rintro ⟨f, hf, hf'⟩
      have := tag_find (hfr y hy) (k := NT.Css) (by decide)
      rw [List.find?_eq_none] at this
      exact this f hf hf'
    unfold cssEof
    simp only [this, Bool.not_false, Bool.or_true, ite_true]
  subst h3
  have mem : ∀ x ∈ fl.toFarthest.fails, ∃ y ∈ fl.fails, y.fail = x := by
    intro x hx; simpa [FarthestL.toFarthest] using hx
  have hb := classifyBlk_eq_int S X ts D fl fun y hy => no_block (h4 y hy)
  have hcl : classifyNote S X ts D fl = o.getD "expected_token" := by
    cases o with
    | some c =>
      obtain ⟨hlt, hkeep⟩ := ho c rfl
      have hE := hE hlt
      refine classifyNote_eq (hb.trans ?_) (hkeep.imp_right fun h => ⟨hlt, h⟩)
      have k2 : fl.fails.findSome? (fun x => Int.contPrecedence S X fl.pos x.fail) = none := by
        rw [List.findSome?_eq_none_iff]
        intro y _
        unfold Int.contPrecedence
        rw [hE.cont]
      have k3 : fl.fails.findSome? (fun x => (fixCont S fl.toFarthest.pos x.fail (specificCode S X fl.toFarthest.pos x.fail)).map
          (refineAuto S fl.toFarthest.pos x)) = none := by
        rw [List.findSome?_eq_none_iff]
        intro y hy
        rw [show fl.toFarthest.pos = fl.pos from rfl, no_specific (h4 y hy) (hfr y hy) hE hlt]
        unfold fixCont
        rw [hE.cont]; rfl
      unfold Int.classifyInt
      rw [hdc, hcss, k2]
      simp only
      unfold Int.classifyRest
      simp only [hcss, k3]
      cases h7 : fl.toFarthest.fails.findSome? (defaultCode S X ts fl.toFarthest.pos true) with
      | some d =>
        obtain ⟨x, hx, hxd⟩ := List.exists_of_findSome?_eq_some h7
        obtain ⟨z, hz, rfl⟩ := mem x hx
        rw [(defaults (h4 z hz) (hfr z hz)).1 d hxd]; rfl
      | none =>
        rw [List.findSome?_eq_none_iff] at h7
        obtain ⟨e, i, h8, h9⟩ := hmain
        exact absurd (h7 _ (by simp only [FarthestL.toFarthest]; exact List.mem_map_of_mem hy))
          ((defaults (h4 y hy) (hfr y hy)).2.2 e i h8 h9)
    | none =>
        simp only [Option.getD_none]
        have k0 : ∀ x ∈ fl.fails, Ends ((fixCont S fl.pos x.fail (specificCode S X fl.pos x.fail)).map
            (refineAuto S fl.pos x)) := by
          intro x hx
          rcases Nat.lt_or_eq_of_le hpm with hlt | hend
          · exact (fix_mid (h4 x hx) (hfr x hx) (hE hlt) hlt).1
          · rw [hend]; exact fix_end x
        have hc : (classifyBlk S X ts D fl = "expected_token" ∨ keep.contains (classifyBlk S X ts D fl) = false) ∧
            (fl.pos < S.size → classifyBlk S X ts D fl ≠ "unexpected_eof") := by
          rw [hb]
          unfold Int.classifyInt
          rw [hdc, hcss]
          simp only
          cases k2 : fl.fails.findSome? (fun x => Int.contPrecedence S X fl.pos x.fail) with
          | some d =>
            obtain ⟨x, -, hxd⟩ := List.exists_of_findSome?_eq_some k2
            refine ⟨(endCode_iff (cont_end _ _ hxd)).1, fun hlt => ?_⟩
            unfold Int.contPrecedence at hxd
            rw [(hE hlt).cont] at hxd; cases hxd
          | none =>
            simp only
            unfold Int.classifyRest
            simp only [hcss, show fl.toFarthest.pos = fl.pos from rfl]
            cases k3 : fl.fails.findSome? (fun x => (fixCont S fl.pos x.fail (specificCode S X fl.pos x.fail)).map
                (refineAuto S fl.pos x)) with
            | some d =>
              obtain ⟨x, hx, hxd⟩ := List.exists_of_findSome?_eq_some k3
              refine ⟨(endCode_iff (k0 x hx _ hxd)).1, fun hlt h => ?_⟩
              simp only at h
              rw [h] at hxd
              exact (fix_mid (h4 x hx) (hfr x hx) (hE hlt) hlt).2 hxd
            | none =>
              simp only
              cases h7 : fl.toFarthest.fails.findSome? (defaultCode S X ts fl.pos true) with
              | some d =>
                obtain ⟨x, hx, hxd⟩ := List.exists_of_findSome?_eq_some h7
                obtain ⟨z, hz, rfl⟩ := mem x hx
                cases (defaults (h4 z hz) (hfr z hz)).1 d hxd
              | none =>
                cases h8 : fl.toFarthest.fails.findSome? (defaultCode S X ts fl.pos false) with
                | none => exact ⟨.inl rfl, by simp⟩
                | some d =>
                  obtain ⟨x, hx, hxd⟩ := List.exists_of_findSome?_eq_some h8
                  obtain ⟨z, hz, rfl⟩ := mem x hx
                  have hd := ((defaults (h4 z hz) (hfr z hz)).2.1 d hxd).resolve_left (by simp)
                  exact ⟨.inl hd, by simp [hd]⟩
        unfold classifyNote corrected
        rw [hdc]
        by_cases hk : keep.contains (classifyBlk S X ts D fl) = true
        · simp only [hk, true_or, ite_true]
          rcases hc.1 with hc | hc
          · exact hc
          · rw [hk] at hc; cases hc
        · have hn : ¬ (fl.pos < S.size ∧ classifyBlk S X ts D fl = "unexpected_eof") := by
            rintro ⟨h, h'⟩
            exact hc.2 h h'
          simp only [hk, hn]
          cases h9 : fl.fails.findSome? (fun y => braceRule y.fail) with
          | none => rw [List.findSome?_eq_none_iff] at h9; exact absurd hmain (by rw [h9 y hy]; simp)
          | some d =>
            obtain ⟨z, -, hz⟩ := List.exists_of_findSome?_eq_some h9
            simp only
            unfold braceRule at hz
            split at hz
            · split at hz <;> simp at hz; exact hz.symm
            · cases hz
  unfold firstCode
  rw [h1]
  simp only [hr, hcl, Bool.false_eq_true, ite_false]

/-! ## What is missing in such a tag -/

theorem allow_in {k : Nat} {s₁ s₂ : Stk} (ht : t < pm) (h : Around pm s₂)
    (h1 : k = 19 ∧ s₁ = [] ∨ k ∈ [89, 90, 91, 92, 93] ∧ s₁ = [(86, t)]) :
    Around pm ((k, t) :: s₁ ++ (16, t) :: s₂) ∧ ∀ f ∈ (k, t) :: s₁, f.1 ∈ tagNTs := by
  have h2 := h.push (f := (16, t)) (okFrame_lt rfl ht) rfl
  rcases h1 with ⟨rfl, rfl⟩ | ⟨hk, rfl⟩
  · exact ⟨h2.push (okFrame_lt rfl ht) rfl, by simp [tagNTs]⟩
  · have h3 := h2.push (f := (86, t)) (okFrame_other rfl) rfl
    have key : ∀ k ∈ [89, 90, 91, 92, 93], (k != 64 && k != 13 && (k != 3 && k != 18) && !isConstruct k && k != 16) = true ∧
        (blockTags.contains k && !contents.contains k) = false := by decide
    refine ⟨h3.push (okFrame_other (key k hk).1) (key k hk).2, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> simp [tagNTs, cleanNTs]

/-- The place in the tag of the nonterminal `k` that begins at `t`, inside the invocations `s`: every failure of what follows
    is there (sec-match). -/
structure In (S : Array Nat) (X : Ext) (D : DeclOracle) (ts : Bool) (o : Option String) (t pm k : Nat) (fs : Stk) : Prop where
  lt : t < pm
  mem : k ∈ braceTags
  head : ∃ r, fs = (k, t) :: r
  around : Around pm fs
  frames : ∃ s₁ s₂, fs = s₁ ++ (16, t) :: s₂ ∧ ∀ f ∈ s₁, f.1 ∈ tagNTs

section
variable {o : Option String}

theorem In.tag (ht : t < pm) (h : Around pm s) : In S X D ts o t pm 19 ((19, t) :: (16, t) :: s) :=
  have h1 := allow_in (k := 19) (s₁ := []) ht h (.inl ⟨rfl, rfl⟩)
  ⟨ht, by decide, ⟨_, rfl⟩, h1.1, [(19, t)], s, rfl, h1.2⟩

theorem In.special {k : Nat} (ht : t < pm) (h : Around pm s) (hk : k ∈ [89, 90, 91, 92, 93]) :
    In S X D ts o t pm k ((k, t) :: (86, t) :: (16, t) :: s) :=
  have h1 := allow_in (k := k) (s₁ := [(86, t)]) ht h (.inr ⟨hk, rfl⟩)
  ⟨ht, List.mem_cons_of_mem _ hk, ⟨_, rfl⟩, h1.1, [(k, t), (86, t)], s, rfl, h1.2⟩

variable {b : Expr} {v : Nat}

/-- Optional white space up to `v`. -/
theorem In.jws (x : In S X D ts o t pm k fs) (hw : WsRun S i v) (hv : v ≤ pm) :
    J S X (Allow S X D ts o t pm) (Main o pm) fs (.ref 0) i Γ (some (v, Γ)) false := by
  refine Pkg09ControlFlow01.jws hw ⟨?_, declOk_of fun _ h => by cases h⟩ (by simp)
  rcases Nat.lt_or_eq_of_le hv with h | h
  · exact .inl h
  · obtain ⟨s₁, s₂, g1, g2⟩ := x.frames
    refine .inr ⟨h, x.around.push (okFrame_other rfl) rfl, ⟨(0, i) :: s₁, s₂, by rw [g1]; rfl, ?_⟩, _, _, rfl, .space⟩
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · simp [tagNTs]
    · exact g2 f hf

/-- White space from `i` to `v`. -/
theorem In.jreq (x : In S X D ts o t pm k fs) (hw : WsRun S i v) (hlt : i < v) (hv : v ≤ pm) :
    J S X (Allow S X D ts o t pm) (Main o pm) fs (.ref 1) i Γ (some (v, Γ)) false := by
  refine Pkg09ControlFlow01.jreq hw hlt ⟨?_, declOk_of fun _ h => by cases h⟩ (by simp)
  rcases Nat.lt_or_eq_of_le hv with h | h
  · exact .inl h
  · obtain ⟨s₁, s₂, g1, g2⟩ := x.frames
    refine .inr ⟨h, x.around.push (okFrame_other rfl) rfl, ⟨(1, i) :: s₁, s₂, by rw [g1]; rfl, ?_⟩, _, _, rfl, .required (by omega)⟩
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · simp [tagNTs, cleanNTs]
    · exact g2 f hf

/-- A literal of one code point that is missing at `v`. -/
theorem In.jlitNo {d : Nat} (x : In S X D ts o t pm k fs) (h : S[v]? ≠ some d) (hv : v ≤ pm)
    (hh : v = pm → o = none → d = 125 ∨ d = 61) :
    J S X (Allow S X D ts o t pm) (Main o pm) fs (.lit [d] false) v Γ none (decide (v = pm ∧ o = none)) := by
  obtain ⟨r, g⟩ := x.head
  refine .litNo (litStep_none (litAt_head h)) ?_ ?_ <;> rw [litK_zero h]
  · refine ⟨?_, declOk_of fun _ h => by cases h⟩
    rcases Nat.lt_or_eq_of_le hv with h' | h'
    · exact .inl h'
    · exact .inr ⟨h', x.around, x.frames, _, _, g, .lit x.mem⟩
  · intro h1
    simp only [decide_eq_true_eq] at h1
    obtain ⟨h1, rfl⟩ := h1
    refine ⟨h1, ?_⟩
    rw [g]
    have hm : braceTags.contains k = true := List.contains_iff_mem.mpr x.mem
    rcases hh h1 rfl with rfl | rfl <;> simp [braceRule, x.mem]

/-- Where a failure of the ECMAScript parser is recorded: after the white space at `i` (sec-white-space). -/
theorem failPos_run : ∀ {n i v : Nat}, v - i = n → WsRun S i v → extFailPos S i = v := by
  intro n
  induction n with
  | zero =>
    intro i v h hw
    obtain rfl : i = v := by have := hw.1; omega
    exact Pkg02Markup01.extFailPos_eq hw.2.2
  | succ n ih =>
    intro i v h hw
    obtain ⟨c, hc, hws⟩ := hw.2.1 i (Nat.le_refl _) (by omega)
    have hlt := (Array.getElem?_eq_some_iff.mp hc).1
    have hd : (S.extract i S.size).toList = c :: (S.extract (i + 1) S.size).toList := by
      rw [Array.toList_extract, Array.toList_extract, List.extract_eq_take_drop,
        List.extract_eq_take_drop, List.drop_eq_getElem_cons (by simpa using hlt),
        show S.size - i = S.size - (i + 1) + 1 by omega, List.take_succ_cons]
      have := (Array.getElem?_eq_some_iff.mp hc).2
      simp [this]
    have := ih (i := i + 1) (v := v) (by omega) ⟨by omega, fun k h1 h2 => hw.2.1 k (by omega) h2, hw.2.2⟩
    unfold extFailPos at this ⊢
    rw [hd, List.takeWhile_cons, ite_eq_left (Pkg09ControlFlow01.isWs_iff.mpr hws), List.length_cons]
    omega

/-- The external nonterminal that does not match at `i`, after white space from `i`. -/
theorem In.jextNo {e : External} {c : String} (x : In S X D ts (some c) t pm k fs) (he : e ∈ tagExternals) (hx : X e i = none)
    (hc : extCode S X ts e i = c) (hw : WsRun S i pm) :
    J S X (Allow S X D ts (some c) t pm) (Main (some c) pm) fs (.ext e) i Γ none true := by
  obtain ⟨r, g⟩ := x.head
  have hp : parserExternal e = true := by
    simp only [tagExternals, List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> rfl
  have hd : ∀ d, Expected.ext e i ≠ .ext .lexicalDeclaration d := by
    intro d h; cases h; simp [tagExternals] at he
  have hpos : extFailPos S i = pm := failPos_run rfl hw
  refine .extNo hx ?_ ?_ <;> rw [ite_eq_left hp, hpos]
  · exact ⟨.inr ⟨rfl, x.around, x.frames, _, _, g, .ext x.mem he rfl hc⟩, declOk_of hd⟩
  · exact fun _ => ⟨rfl, _, _, rfl, he⟩

end

/-- The text before `v` does not end in `:` that is directly after a `{` (with letters after it), nor
    in `<` (sec-blocks-syntax-errors): no ECMAScript expression, pattern or declaration ends so before the end of the source
    text, because a comment that ends so goes on to the end of its line. -/
structure ExpressionEnd (S : Array Nat) (v : Nat) : Prop where
  marker : ∀ t u, tagAt S v = some (t, u) → cpAt S u ≠ 58
  angle : cpAt S (v - 1) ≠ 60

theorem ExpressionEnd.text (h : ExpressionEnd S pm) : EndText S none pm := by
  refine ⟨.inl rfl, fun x => ?_, h.angle⟩
  unfold contContext
  cases ht : tagAt S pm with
  | none => rfl
  | some q =>
    have : (cpAt S q.2 != 58) = true := by simpa using h.marker q.1 q.2 ht
    simp [this]

/-- The codes of the external nonterminals of these tags (sec-externalpattern, sec-bracket-matching). -/
theorem extCode_keep {y : External} (hy : y ∈ tagExternals) (i : Nat) :
    keep.contains (extCode S X ts y i) = true ∨ extCode S X ts y i = "unexpected_eof" := by
  simp only [tagExternals, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  · exact .inl rfl
  · unfold extCode
    simp only
    split
    · split
      · split <;> exact .inl rfl
      · exact .inl rfl
    · split
      · exact .inl rfl
      · rename_i hc
        have hc' : isBracket (.bracket (cpAt S i)) = true := by
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, not_and, Decidable.not_not] at hc
          by_cases h : cpAt S i = 123
          · rw [h]; rfl
          · rw [hc h]; rfl
        obtain ⟨o, ho⟩ := Brackets.total S _ (i + 1) [.bracket (cpAt S i)] (Nat.le_refl _) (by simp) (by simpa using hc')
        rw [ho.scan (S.size + 1) (by omega)]
        cases o <;> first | exact .inl rfl | exact .inr rfl

/-- A run of white space that begins after `e` does not end before a run that begins at `e` or before it. -/
theorem run_mono {a a' e : Nat} (h1 : WsRun S i a) (h2 : WsRun S e a') (hi : i ≤ e) : a ≤ a' := by
  apply Classical.byContradiction
  intro hn
  exact h2.2.2 (h1.2.1 a' (by have := h2.1; omega) (by omega))

/-- **notation.syntax-error.expected-token**, the `}` that ends an expression tag: in every open construct, where
    `{`, optional white space and an expression are read and, after optional white space, something other
    than `}` follows or the source text ends, the code is `expected_token`. The expression does not
    begin with a marker of another tag, and no declaration tag is there. Before the end of the source text the
    expression ends as `ExpressionEnd` says; the command checks it. -/
theorem expression_tag_end (hA : Answers S X) (ho : Open S X D t κ) (hb : S[t]? = some 123) (hw : WsRun S (t + 1) u)
    (hm : ∀ m, m = 35 ∨ m = 58 ∨ m = 64 ∨ m = 47 → S[u]? ≠ some m)
    (hx : X .lexicalDeclaration u = none) (hd : Int.declFailCodeInt S X D u = none)
    (hexp : X .expression u = some e) (hv : WsRun S e v) (h125 : S[v]? ≠ some 125) (hE : v < S.size → ExpressionEnd S v) :
    firstCode S X ts D = some "expected_token" := by
  obtain ⟨L, Γ, j₀, hat, -⟩ := ho
  have htu := hw.1
  have hs := hA.sound .expression _ _ hexp
  have hue : u < e := by have := hs.1; have := hs.2.2; simp [External.mayBeEmpty] at this; omega
  have hev := hv.1
  have hvs : v ≤ S.size := by rcases run_le hv with h | h <;> have := hs.2.1 <;> omega
  have hL : Low S X D v (Allow S X D ts none t v) := allow_low
  refine code_of_tag (o := none) hA (show t < v by omega) (fun h => (hE h).text) (by simp) hvs
    (root_of_node hA ⟨hL, by omega, fun h => by omega⟩ hat hb hw (hm 58 (by simp)) (hm 47 (by simp)) (by omega)
      fun s hs' => ?_)
  have tg : ∀ {k c' : Nat} {cs : List Nat} {e : Expr} {s' : Stk}, c' = 35 ∨ c' = 58 ∨ c' = 64 ∨ c' = 47 →
      grammar.rules[k]? = some (.seq (.lit [123] false) (.seq (.ref 0) (.seq (.lit (c' :: cs) false) e))) →
      J S X (Allow S X D ts none t v) (Main none v) s' (.ref k) t Γ none false :=
    fun h hk => .refN hk (tag_marker hL hb hw (hm _ h) (by omega))
  obtain ⟨d, hd'⟩ : ∃ d, S[u]? = some d := ⟨S[u]'(by have := hs.2.1; omega), by simp [show u < S.size by have := hs.2.1; omega]⟩
  have hfp : extFailPos S u = u := Pkg02Markup01.extFailPos_eq hw.2.2
  have x5 : J S X (Allow S X D ts none t v) (Main none v) ((86, t) :: (16, t) :: s) (.ref 92) t Γ none false := by
    refine .refN r92 ((J.seq (h₂ := false) (jlit1 hb) (.seq (h₁ := false) (h₂ := false)
      (jws hw (hL.cls (by omega)) (by simp)) (.seqNo (.extNo hx ?_ (by simp))))).flag (by simp))
    simp only [parserExternal, ite_true, hfp]
    exact hL.low _ _ _ (by omega) (fun q h => by cases h; exact hd)
  have h20 : Match grammar S X (.ref 20) u Γ none := by
    refine .ref r20 (.choiceNext (lit_norun (litAt_head (hm _ (by simp)))) (.choiceNext
      (lit_norun (litAt_head (hm _ (by simp)))) (.choiceNext (lit_norun (litAt_head (hm _ (by simp))))
      (.seqFail (lit_norun (litAt_head (hm _ (by simp))))))))
  have y : In S X D ts none t v 19 ((19, t) :: (16, t) :: s) := .tag (by omega) hs'
  have x6 : J S X (Allow S X D ts none t v) (Main none v) ((16, t) :: s) (.ref 19) t Γ none true :=
    .refN r19 ((J.seq (h₂ := true) (jlit1 hb) (.seq (h₁ := false) (h₂ := true)
      (jws hw (hL.cls (by omega)) (by simp)) (.seq (h₁ := false) (h₂ := true) (.notOk h20)
      (.seq (h₁ := false) (h₂ := true) (.ext hexp) (.seq (h₁ := false) (h₂ := true)
        (y.jws hv (Nat.le_refl _)) ((y.jlitNo h125 (Nat.le_refl _) (by simp)).flag (by simp))))))).flag (by simp))
  exact (node_of_block (h₁ := false) (h₂ := true) hL (by omega) hb
    (.choiceR (h₁ := false) (h₂ := false) (tg (by simp) r66) (.choiceR (h₁ := false) (h₂ := false) (tg (by simp) r71)
      (.choiceR (h₁ := false) (h₂ := false) (tg (by simp) r79) (.choiceR (h₁ := false) (h₂ := false)
        (tg (by simp) r77) (tg (by simp) r87)))))
    ((J.choiceR (h₁ := false) (h₂ := true) (.refN r86 ((J.choiceR (h₁ := false) (h₂ := false) (tg (by simp) r90)
      (.choiceR (h₁ := false) (h₂ := false) (tg (by simp) r89) (.choiceR (h₁ := false) (h₂ := false) (tg (by simp) r91)
      (.choiceR (h₁ := false) (h₂ := false) (tg (by simp) r93) x5)))).flag (by simp))) x6).flag (by simp))).flag (by simp)

/-- **notation.syntax-error.expected-token**, the `}` that ends a declaration tag: in every open construct, where a declaration
    is read that begins at `u` and, after optional white space, something other than `}` follows or the source text
    ends, as in `{let x = 1` (sec-externallexicaldeclaration, NOTE). An expression that also begins at `u` ends before that
    (`type` can begin an expression). -/
theorem declaration_tag_end (hA : Answers S X) (ho : Open S X D t κ) (hb : S[t]? = some 123) (hw : WsRun S (t + 1) u)
    (hx : X .lexicalDeclaration u = some e) (hv : WsRun S e v) (h125 : S[v]? ≠ some 125)
    (hexp : ∀ e' v', X .expression u = some e' → WsRun S e' v' → v' < v ∧ S[v']? ≠ some 125)
    (hE : v < S.size → ExpressionEnd S v) : firstCode S X ts D = some "expected_token" := by
  obtain ⟨L, Γ, j₀, hat, -⟩ := ho
  have htu := hw.1
  have hs := hA.sound .lexicalDeclaration _ _ hx
  have hue : u < e := by have := hs.1; have := hs.2.2; simp [External.mayBeEmpty] at this; omega
  have hev := hv.1
  have hvs : v ≤ S.size := by rcases run_le hv with h | h <;> have := hs.2.1 <;> omega
  have hne : ∀ m, m < 97 → S[u]? ≠ some m := fun m h h' => by
    have := (decl_marker (D := D) hA h' h).1; rw [hx] at this; cases this
  have hL : Low S X D v (Allow S X D ts none t v) := allow_low
  refine code_of_tag (o := none) hA (show t < v by omega) (fun h => (hE h).text) (by simp) hvs
    (root_of_node hA ⟨hL, by omega, fun h => by omega⟩ hat hb hw (hne 58 (by simp)) (hne 47 (by simp)) (by omega)
      fun s hs' => ?_)
  have tg : ∀ {k c' : Nat} {cs : List Nat} {e : Expr} {s' : Stk}, c' < 97 →
      grammar.rules[k]? = some (.seq (.lit [123] false) (.seq (.ref 0) (.seq (.lit (c' :: cs) false) e))) →
      J S X (Allow S X D ts none t v) (Main none v) s' (.ref k) t Γ none false :=
    fun h hk => .refN hk (tag_marker hL hb hw (hne _ h) (by omega))
  have y : In S X D ts none t v 92 ((92, t) :: (86, t) :: (16, t) :: s) := .special (by omega) hs' (by simp)
  have x5 : J S X (Allow S X D ts none t v) (Main none v) ((86, t) :: (16, t) :: s) (.ref 92) t Γ none true :=
    .refN r92 ((J.seq (h₂ := true) (jlit1 hb) (.seq (h₁ := false) (h₂ := true)
      (jws hw (hL.cls (by omega)) (by simp)) (.seq (h₁ := false) (h₂ := true) (.ext hx) (.seq (h₁ := false) (h₂ := true)
        (y.jws hv (Nat.le_refl _)) ((y.jlitNo h125 (Nat.le_refl _) (by simp)).flag (by simp)))))).flag (by simp))
  have h20 : Match grammar S X (.ref 20) u Γ none := by
    refine .ref r20 (.choiceNext (lit_norun (litAt_head (hne _ (by omega)))) (.choiceNext
      (lit_norun (litAt_head (hne _ (by omega)))) (.choiceNext (lit_norun (litAt_head (hne _ (by omega))))
      (.seqFail (lit_norun (litAt_head (hne _ (by omega))))))))
  have x6 : J S X (Allow S X D ts none t v) (Main none v) ((16, t) :: s) (.ref 19) t Γ none false := by
    refine .refN r19 ((J.seq (h₂ := false) (jlit1 hb) (.seq (h₁ := false) (h₂ := false)
      (jws hw (hL.cls (by omega)) (by simp)) (.seq (h₁ := false) (h₂ := false) (.notOk h20) ?_))).flag (by simp))
    cases he : X .expression u with
    | none =>
      refine .seqNo (.extNo he ?_ (by simp))
      simp only [parserExternal, ite_true, Pkg02Markup01.extFailPos_eq hw.2.2]
      exact hL.low _ _ _ (by omega) (fun q h => by cases h)
    | some e' =>
      obtain ⟨v', hv'⟩ := exists_run (S := S) e'
      obtain ⟨h1, h2⟩ := hexp e' v' he hv'
      exact (J.seq (h₁ := false) (h₂ := false) (.ext he) (.seq (h₁ := false) (h₂ := false)
        (jws hv' (hL.cls h1) (by simp)) (jlitHead hL h2 h1))).flag (by simp)
  exact (node_of_block (h₁ := false) (h₂ := true) hL (by omega) hb
    (.choiceR (h₁ := false) (h₂ := false) (tg (by omega) r66) (.choiceR (h₁ := false) (h₂ := false) (tg (by omega) r71)
      (.choiceR (h₁ := false) (h₂ := false) (tg (by omega) r79) (.choiceR (h₁ := false) (h₂ := false)
        (tg (by omega) r77) (tg (by omega) r87)))))
    ((J.choiceR (h₁ := true) (h₂ := false) (.refN r86 ((J.choiceR (h₁ := false) (h₂ := true) (tg (by omega) r90)
      (.choiceR (h₁ := false) (h₂ := true) (tg (by omega) r89) (.choiceR (h₁ := false) (h₂ := true) (tg (by omega) r91)
      (.choiceR (h₁ := false) (h₂ := true) (tg (by omega) r93) x5)))).flag (by simp))) x6).flag (by simp))).flag (by simp)

/-! ## Special tags -/

/-- The names of the special tags (sec-special-tags), each with the nonterminal of the tag. -/
inductive SpecialName : Nat → String → Prop
  | html : SpecialName 90 "html"
  | render : SpecialName 89 "render"
  | const : SpecialName 91 "const"
  | debug : SpecialName 93 "debug"

theorem SpecialName.of {k : Nat} {w : String} (h : (k = 90 ∧ w = "html") ∨ (k = 89 ∧ w = "render")) : SpecialName k w := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .html
  · exact .render

/-- What follows the name in the production of the tag (sec-special-tags). -/
def afterName : Nat → Expr
  | 91 => .seq (.ref 1) (.seq (.ext .pattern) (.seq (.ref 0) (.seq (.lit [61] false) (.seq (.ref 0)
      (.seq (.ext .expression) (.seq (.ref 0) (.lit [125] false)))))))
  | 93 => .choice (.seq (.ref 0) (.lit [125] false)) (.seq (.ext .expression) (.seq (.ref 0) (.lit [125] false)))
  | _ => .seq (.ref 1) (.seq (.ext .expression) (.seq (.ref 0) (.lit [125] false)))

/-- **A special tag that is not read after its name** (sec-special-tags): in every open construct, when what follows the name does not
    match and its farthest failures are at `pm`, the code is that of the missing part. -/
theorem special_tag {o : Option String} {k : Nat} {w : String} (hA : Answers S X) (ho : Open S X D t κ) (ht : Tag S t u 64)
    (hk : SpecialName k w) (hw : hasAt S (u + 1) w = true) (hlt : u + 1 + w.length ≤ pm) (hpm : pm ≤ S.size)
    (hE : pm < S.size → EndText S o pm)
    (hos : ∀ c, o = some c → pm < S.size ∧ (keep.contains c = true ∨ c = "unexpected_eof"))
    (rest : ∀ fs Γ, In S X D ts o t pm k fs →
      J S X (Allow S X D ts o t pm) (Main o pm) fs (afterName k) (u + 1 + w.length) Γ none true) :
    firstCode S X ts D = some (o.getD "expected_token") := by
  obtain ⟨L, Γ, j₀, hx, -⟩ := ho
  have hb := ht.brace
  have hsp := ht.space
  have htu := hsp.1
  have hu := ht.marker
  have hkw : ∃ c1 cs, 64 :: w.toList.map Char.toNat = 64 :: c1 :: cs ∧ w.length = cs.length + 1 ∧
      (w.toList.map Char.toNat).all (· < 0x110000) = true ∧
      ((k = 90 ∧ c1 = 104) ∨ (k = 89 ∧ c1 = 114) ∨ (k = 91 ∧ c1 = 99) ∨ (k = 93 ∧ c1 = 100)) ∧
      grammar.rules[k]? = some (.seq (.lit [123] false) (.seq (.ref 0) (.seq (.lit (64 :: c1 :: cs) false) (afterName k)))) := by
    cases hk with
    | html => exact ⟨104, [116, 109, 108], rfl, rfl, by decide, by simp, r90⟩
    | render => exact ⟨114, [101, 110, 100, 101, 114], rfl, rfl, by decide, by simp, r89⟩
    | const => exact ⟨99, [111, 110, 115, 116], rfl, rfl, by decide, by simp, r91⟩
    | debug => exact ⟨100, [101, 98, 117, 103], rfl, rfl, by decide, by simp, r93⟩
  obtain ⟨c1, cs, h1, h2, h4, hkc, hrk⟩ := hkw
  have hl : litAt S false (64 :: c1 :: cs) u = true := by
    rw [← h1, litAt_cons, ← hasAt_litAt _ h4]; exact ⟨hu, hw⟩
  have hu1 := (litAt_cons.mp (litAt_cons.mp hl).2).1
  have hL : Low S X D pm (Allow S X D ts o t pm) := allow_low
  have hk4 : k ∈ [89, 90, 91, 92, 93] := by rcases hkc with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
  have main : ∀ s, Around pm s → J S X (Allow S X D ts o t pm) (Main o pm) ((86, t) :: (16, t) :: s)
      (.ref k) t Γ none true := by
    intro s hs'
    refine .refN hrk ((J.seq (h₂ := true) (jlit1 hb) (.seq (h₁ := false) (h₂ := true)
      (jws hsp (hL.cls (by omega)) (by simp)) (.seq (h₁ := false) (h₂ := true) (jlit hl) ?_))).flag (by simp))
    rw [show u + (64 :: c1 :: cs).length = u + 1 + w.length by simp only [List.length_cons]; omega]
    exact rest _ _ (.special (by omega) hs' hk4)
  have no : ∀ {k' c' : Nat} {cs' : List Nat} {e' : Expr} {s : Stk},
      grammar.rules[k']? = some (.seq (.lit [123] false) (.seq (.ref 0)
        (.seq (.lit (64 :: c' :: cs') false) e'))) → c' ≠ c1 →
      J S X (Allow S X D ts o t pm) (Main o pm) s (.ref k') t Γ none false := by
    intro k' c' cs' e' s hk hn
    exact keyword_no hL hk hb hsp (by rw [hu1]; simpa using fun h => hn h.symm) (by omega)
  refine code_of_tag hA (show t < pm by omega) hE hos hpm (root_of_node hA ⟨hL, by omega, fun h => by omega⟩ hx hb hsp
      (by rw [hu]; simp) (by rw [hu]; simp) (by omega) fun s hs' => ?_)
  have hm := main s hs'
  have hup : u < pm := by omega
  rcases hkc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (node_special hA hL ht hup hm (no r89 (by omega)) (no r91 (by omega)) (no r93 (by omega))).flag (by simp)
  · exact (node_special hA hL ht hup (no r90 (by omega)) hm (no r91 (by omega)) (no r93 (by omega))).flag (by simp)
  · exact (node_special hA hL ht hup (no r90 (by omega)) (no r89 (by omega)) hm (no r93 (by omega))).flag (by simp)
  · exact (node_special hA hL ht hup (no r90 (by omega)) (no r89 (by omega)) (no r91 (by omega)) hm).flag (by simp)

/-- **What is read in a special tag up to `v`** (sec-special-tags), where the literal `d` is required: the `}` after the expression
    of `{@html`, `{@render` and `{@debug`, and the `=` and the `}` of `{@const`. -/
inductive SpecialRead (S : Array Nat) (X : Ext) (u : Nat) : Nat → String → Nat → Nat → Prop
  | expression {k : Nat} {w : String} {a e v : Nat} : (k = 90 ∧ w = "html") ∨ (k = 89 ∧ w = "render") → u + 1 + w.length < a →
      WsRun S (u + 1 + w.length) a → X .expression a = some e → WsRun S e v → SpecialRead S X u k w v 125
  | debug {a e v : Nat} : WsRun S (u + 6) a → S[a]? ≠ some 125 → X .expression (u + 6) = some e → WsRun S e v →
      SpecialRead S X u 93 "debug" v 125
  | equals {a e v : Nat} : u + 6 < a → WsRun S (u + 6) a → X .pattern a = some e → WsRun S e v →
      SpecialRead S X u 91 "const" v 61
  | init {a e m b f v : Nat} : u + 6 < a → WsRun S (u + 6) a → X .pattern a = some e → WsRun S e m → S[m]? = some 61 →
      WsRun S (m + 1) b → X .expression b = some f → WsRun S f v → SpecialRead S X u 91 "const" v 125

/-- **notation.syntax-error.expected-token** in a special tag: in every open construct, where the `}` (or the `=` of `{@const`) is
    required and something else follows or the source text ends, the code is `expected_token`. -/
theorem special_token {k d : Nat} {w : String} (hA : Answers S X) (ho : Open S X D t κ) (ht : Tag S t u 64)
    (hw : hasAt S (u + 1) w = true) (hr : SpecialRead S X u k w v d) (hd : S[v]? ≠ some d)
    (hE : v < S.size → ExpressionEnd S v) : firstCode S X ts D = some "expected_token" := by
  have hx : ∀ {y : External} {i j : Nat}, y = .expression ∨ y = .pattern → X y i = some j → i < j ∧ j ≤ S.size := by
    intro y i j hy h
    have := hA.sound y i j h
    refine ⟨?_, this.2.1⟩
    have h1 := this.1
    have h2 := this.2.2
    rcases hy with rfl | rfl <;> (simp [External.mayBeEmpty] at h2; omega)
  have hsz : ∀ {e v : Nat}, e ≤ S.size → WsRun S e v → v ≤ S.size := by
    intro e v h1 h2; rcases run_le h2 with h | h <;> omega
  cases hr with
  | @expression k w a e v hkw hlt hwa he hv =>
    have h1 := hx (.inl rfl) he
    have h2 := hv.1
    refine special_tag (o := none) hA ho ht (SpecialName.of hkw) hw (by omega) (hsz h1.2 hv)
      (fun h => (hE h).text) (by simp) fun fs Γ y => ?_
    have he' : afterName k = .seq (.ref 1) (.seq (.ext .expression) (.seq (.ref 0) (.lit [125] false))) := by
      rcases hkw with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
    rw [he']
    exact (J.seq (h₁ := false) (h₂ := true) (y.jreq hwa hlt (by omega)) (.seq (h₁ := false) (h₂ := true) (.ext he)
      (.seq (h₁ := false) (h₂ := true) (y.jws hv (Nat.le_refl _)) ((y.jlitNo hd (Nat.le_refl _) (by simp)).flag (by simp))))).flag
      (by simp)
  | @debug a e v hwa h125 he hv =>
    have h1 := hx (.inl rfl) he
    have h2 := hv.1
    have h3 : a ≤ v := run_mono hwa hv (by omega)
    refine special_tag (o := none) hA ho ht .debug hw (show u + 6 ≤ v by omega) (hsz h1.2 hv)
      (fun h => (hE h).text) (by simp) fun fs Γ y => ?_
    refine (J.choiceR (h₁ := decide (a = v ∧ (none : Option String) = none)) (h₂ := true)
      ((J.seq (h₁ := false) (y.jws hwa h3) (y.jlitNo h125 h3 (by simp))).flag (by simp)) ?_).flag (by simp)
    exact (J.seq (h₁ := false) (h₂ := true) (.ext he)
      (.seq (h₁ := false) (h₂ := true) (y.jws hv (Nat.le_refl _)) ((y.jlitNo hd (Nat.le_refl _) (by simp)).flag (by simp)))).flag
      (by simp)
  | @equals a e v hlt hwa he hv =>
    have h1 := hx (.inr rfl) he
    have h2 := hv.1
    refine special_tag (o := none) hA ho ht .const hw (show u + 6 ≤ v by omega) (hsz h1.2 hv)
      (fun h => (hE h).text) (by simp) fun fs Γ y => ?_
    exact (J.seq (h₁ := false) (h₂ := true) (y.jreq hwa hlt (by omega)) (.seq (h₁ := false) (h₂ := true) (.ext he)
      (.seq (h₁ := false) (h₂ := true) (y.jws hv (Nat.le_refl _)) (.seqNo ((y.jlitNo hd (Nat.le_refl _) (by simp)).flag (by simp)))))).flag
      (by simp)
  | @init a e m b f v hlt hwa he hm h61 hb hf hv =>
    have h1 := hx (.inr rfl) he
    have h2 := hm.1
    have h3 := hb.1
    have h4 := hx (.inl rfl) hf
    have h5 := hv.1
    refine special_tag (o := none) hA ho ht .const hw (show u + 6 ≤ v by omega) (hsz h4.2 hv)
      (fun h => (hE h).text) (by simp) fun fs Γ y => ?_
    exact (J.seq (h₁ := false) (h₂ := true) (y.jreq hwa hlt (by omega)) (.seq (h₁ := false) (h₂ := true) (.ext he)
      (.seq (h₁ := false) (h₂ := true) (y.jws hm (by omega)) (.seq (h₁ := false) (h₂ := true) (jlit1 h61)
        (.seq (h₁ := false) (h₂ := true) (y.jws hb (by omega)) (.seq (h₁ := false) (h₂ := true) (.ext hf)
          (.seq (h₁ := false) (h₂ := true) (y.jws hv (Nat.le_refl _))
            ((y.jlitNo hd (Nat.le_refl _) (by simp)).flag (by simp))))))))).flag (by simp)

/-- The code points before `pm`: white space from `i` on, and before `i` one that is neither white space, `{` nor
    `<`; where there is no white space, it is neither a letter nor a marker either. So no tag ends there. -/
theorem endText_ws {i : Nat} (hw : WsRun S i pm) (hi : 1 ≤ i) (hpm : pm ≤ S.size) (h1 : isWs (cpAt S (i - 1)) = false)
    (h2 : cpAt S (i - 1) ≠ 123) (_h3 : cpAt S (i - 1) ≠ 60) {o : Option String}
    (h4 : i < pm ∨ cpAt S (i - 1) = 61) : EndText S o pm := by
  have hle := hw.1
  have hb : backWhile S isWs S.size pm = i :=
    Pkg10TemplateTags02.backWhile_eq _ _ hle (by omega) (fun m a b => isWs_cpAt.mpr (hw.2.1 m a b)) (.inr h1)
  have hl : ∀ {c}, isWs c = true → isAsciiLetter c = false ∧ c ≠ 35 ∧ c ≠ 58 ∧ c ≠ 47 ∧ c ≠ 64 ∧ c ≠ 60 := by
    intro c h
    refine ⟨?_, ?_⟩
    · cases h' : isAsciiLetter c with
      | false => rfl
      | true =>
        simp only [isAsciiLetter, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h'
        simp only [isWs, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
        omega
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> cases h
  have hprev : isAsciiLetter (cpAt S (pm - 1)) = false ∧ cpAt S (pm - 1) ≠ 35 ∧ cpAt S (pm - 1) ≠ 58 ∧ cpAt S (pm - 1) ≠ 47 ∧
      cpAt S (pm - 1) ≠ 64 ∧ cpAt S (pm - 1) ≠ 60 := by
    rcases Nat.lt_or_eq_of_le hle with h | rfl
    · exact hl (isWs_cpAt.mpr (hw.2.1 _ (by omega) (by omega)))
    · rw [h4.resolve_left (by omega)]; decide
  have hk : backWhile S isAsciiLetter S.size pm = pm :=
    Pkg10TemplateTags02.backWhile_eq _ _ (Nat.le_refl _) (by omega) (fun _ _ _ => by omega) (.inr hprev.1)
  refine .of ?_ hprev.2.2.2.2.2
  unfold tagAt
  have h123 : (cpAt S (i - 1) == 123) = false := by simpa using h2
  simp only [hb, h123, hk, Bool.and_false, Bool.false_eq_true, ite_false]
  simp [hprev]

/-- **What a special tag requires at `q`** from the ECMAScript parser (sec-special-tags): the expression of `{@html`, `{@render` and
    `{@debug`, the pattern of `{@const` and the expression after its `=`. -/
inductive SpecialParse (S : Array Nat) (X : Ext) (u : Nat) : Nat → String → External → Nat → Prop
  | expression {k : Nat} {w : String} {q : Nat} : (k = 90 ∧ w = "html") ∨ (k = 89 ∧ w = "render") → u + 1 + w.length < q →
      WsRun S (u + 1 + w.length) q → X .expression q = none → SpecialParse S X u k w .expression q
  | debug {q : Nat} : u + 6 < q → WsRun S (u + 6) q → S[q]? ≠ some 125 → X .expression (u + 6) = none →
      SpecialParse S X u 93 "debug" .expression q
  | pattern {q : Nat} : u + 6 < q → WsRun S (u + 6) q → X .pattern q = none → SpecialParse S X u 91 "const" .pattern q
  | init {a e m q : Nat} : u + 6 < a → WsRun S (u + 6) a → X .pattern a = some e → WsRun S e m → S[m]? = some 61 →
      WsRun S (m + 1) q → X .expression q = none → SpecialParse S X u 91 "const" .expression q

/-- **notation.syntax-error.js-parse-error** in a special tag, and the codes of `@Pattern` in `{@const`: in every open construct,
    where the ECMAScript parser rejects the text that the tag requires, the code is that of the external nonterminal,
    whatever the text is. -/
theorem special_parse {k q : Nat} {w : String} {y : External} (hA : Answers S X) (ho : Open S X D t κ) (ht : Tag S t u 64)
    (hw : hasAt S (u + 1) w = true) (hr : SpecialParse S X u k w y q) (hq : q < S.size) :
    firstCode S X ts D = some (extCode S X ts y q) := by
  have hname : ∀ {w : String} {c : Nat}, hasAt S (u + 1) w = true → (w.toList.map Char.toNat).all (· < 0x110000) = true →
      (w.toList.map Char.toNat)[w.length - 1]? = some c → 1 ≤ w.length → cpAt S (u + 1 + w.length - 1) = c := by
    intro w c h1 h2 h3 h4
    rw [hasAt_litAt _ h2] at h1
    obtain ⟨h5, h6⟩ := List.getElem?_eq_some_iff.mp h3
    have := litAt_get h1 (w.length - 1) h5
    rw [h6] at this
    rw [show u + 1 + w.length - 1 = u + 1 + (w.length - 1) by omega]
    exact cpAt_some this
  have key : ∀ {w : String} {c : Nat}, hasAt S (u + 1) w = true → (w.toList.map Char.toNat).all (· < 0x110000) = true →
      (w.toList.map Char.toNat)[w.length - 1]? = some c → 1 ≤ w.length → isAsciiLetter c = true → u + 1 + w.length < q →
      WsRun S (u + 1 + w.length) q → ∀ {o}, EndText S o q := by
    intro w c h1 h2 h3 h4 h5 h6 h7 o
    have h8 := hname h1 h2 h3 h4
    have h9 : isWs c = false ∧ c ≠ 123 ∧ c ≠ 60 := by
      simp only [isAsciiLetter, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h5
      refine ⟨?_, by omega, by omega⟩
      simp only [isWs, Bool.or_eq_false_iff, Bool.and_eq_false_imp, beq_eq_false_iff_ne,
        decide_eq_true_eq, decide_eq_false_iff_not]
      omega
    refine endText_ws h7 (by omega) (by omega) ?_ ?_ ?_ (.inl h6) <;> rw [h8]
    · exact h9.1
    · exact h9.2.1
    · exact h9.2.2
  cases hr with
  | @expression k w q hkw hlt hwa he =>
    have hE : ∀ {o}, EndText S o q := by
      intro o
      rcases hkw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact key hw (by decide) rfl (by decide) (by decide) hlt hwa
    refine special_tag (o := some _) hA ho ht (SpecialName.of hkw) hw (by omega)
      (by omega) (fun _ => hE) (fun _ h => by cases h; exact ⟨hq, extCode_keep (S := S) (X := X) (ts := ts) (y := .expression) (by simp [tagExternals]) q⟩) fun fs Γ y => ?_
    have he' : afterName k = .seq (.ref 1) (.seq (.ext .expression) (.seq (.ref 0) (.lit [125] false))) := by
      rcases hkw with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
    rw [he']
    exact (J.seq (h₁ := false) (h₂ := true) (y.jreq hwa hlt (Nat.le_refl _))
      (.seqNo (y.jextNo (by simp [tagExternals]) he rfl ⟨Nat.le_refl _, fun _ _ _ => by omega, hwa.2.2⟩))).flag (by simp)
  | debug hlt hwa h125 he =>
    refine special_tag (o := some _) hA ho ht .debug hw (Nat.le_of_lt hlt) (by omega)
      (fun _ => key hw (by decide) rfl (by decide) (by decide) hlt hwa) (fun _ h => by cases h; exact ⟨hq, extCode_keep (S := S) (X := X) (ts := ts) (y := .expression) (by simp [tagExternals]) q⟩) fun fs Γ y => ?_
    exact (J.choiceR (h₁ := false) (h₂ := true)
      ((J.seq (h₁ := false) (h₂ := false) (y.jws hwa (Nat.le_refl _)) ((y.jlitNo h125 (Nat.le_refl _) (by simp)).flag (by simp))).flag
        (by simp))
      (.seqNo (y.jextNo (by simp [tagExternals]) he rfl hwa))).flag (by simp)
  | pattern hlt hwa he =>
    refine special_tag (o := some _) hA ho ht .const hw (Nat.le_of_lt hlt) (by omega)
      (fun _ => key hw (by decide) rfl (by decide) (by decide) hlt hwa) (fun _ h => by cases h; exact ⟨hq, extCode_keep (S := S) (X := X) (ts := ts) (y := .pattern) (by simp [tagExternals]) q⟩) fun fs Γ y => ?_
    exact (J.seq (h₁ := false) (h₂ := true) (y.jreq hwa hlt (Nat.le_refl _))
      (.seqNo (y.jextNo (by simp [tagExternals]) he rfl ⟨Nat.le_refl _, fun _ _ _ => by omega, hwa.2.2⟩))).flag (by simp)
  | @init a e m q hlt hwa he hm h61 hb hf =>
    have h1 := (hA.sound .pattern _ _ he).1
    have h2 := hm.1
    have h3 := hb.1
    have hc : cpAt S (m + 1 - 1) = 61 := by rw [Nat.add_sub_cancel]; exact cpAt_some h61
    refine special_tag (o := some _) hA ho ht .const hw (show u + 6 ≤ q by omega) (by omega)
      (fun _ => endText_ws hb (by omega) (by omega) (by rw [hc]; rfl) (by rw [hc]; decide) (by rw [hc]; decide) (.inr hc))
      (fun _ h => by cases h; exact ⟨hq, extCode_keep (S := S) (X := X) (ts := ts) (y := .expression) (by simp [tagExternals]) q⟩) fun fs Γ y => ?_
    exact (J.seq (h₁ := false) (h₂ := true) (y.jreq hwa hlt (by omega)) (.seq (h₁ := false) (h₂ := true) (.ext he)
      (.seq (h₁ := false) (h₂ := true) (y.jws hm (by omega)) (.seq (h₁ := false) (h₂ := true) (jlit1 h61)
        (.seq (h₁ := false) (h₂ := true) (y.jws hb (Nat.le_refl _))
          (.seqNo (y.jextNo (by simp [tagExternals]) hf rfl ⟨Nat.le_refl _, fun _ _ _ => by omega, hb.2.2⟩))))))).flag (by simp)

/-! ## A declaration that the parser does not read -/

/-- A failure that is not one of `@LexicalDeclaration` with a code other than `c`
    (sec-externallexicaldeclaration). -/
def CodeOnly (S : Array Nat) (X : Ext) (D : DeclOracle) (c : String) : FailProp := fun _ _ ex =>
  ∀ d, ex = .ext .lexicalDeclaration d →
    Int.declFailCodeInt S X D d = none ∨ Int.declFailCodeInt S X D d = some c

/-- **The code of a failed declaration is the code of the source text** (sec-externallexicaldeclaration), as
    `Pkg10TemplateTags02.code_of_decl`, for every code. -/
theorem code_of_decl (hA : Answers S X) (hu : Int.declFailCodeInt S X D u = some c)
    (x : RootDead S X (CodeOnly S X D c) (DeclAt u)) : firstCode S X ts D = some c := by
  obtain ⟨e, he, x⟩ := x
  obtain ⟨r', hr', hm⟩ := runL_result S X hA.sound
  unfold firstCode
  rcases hrun : runL S X (fuel S.size) with ⟨o, fl⟩
  rw [hrun] at hr'
  simp only at hr'
  subst hr'
  have h1 := hm.det x.run
  have hr : acceptedL S.size (some r') = false := by
    cases r' with
    | none => rfl
    | some p =>
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
      simp only [acceptedL, beq_eq_false_iff_ne]
      rw [h1.1]; exact he
  have hall : ∀ d ∈ fl.decls, Int.declFailCodeInt S X D d = none ∨ Int.declFailCodeInt S X D d = some c := by
    intro d hd
    rcases (traceL_step (S := S) (X := X) _ _ _ _ _ _ _ _ hrun (fun _ => rfl)).2.2.2 d hd with k | ⟨fs, p, k⟩
    · cases k
    · exact x.all _ _ _ k d rfl
  have hmem : u ∈ fl.decls := by
    obtain ⟨fs, p, ex, hf, rfl⟩ := x.hit rfl
    exact (decls_kept _ _ _ _ _ _ _ _ hrun).2 _ _ _ hf
  have hd : Int.declCodeInt S X D fl.decls = some c := by
    unfold Int.declCodeInt
    rcases findSome_all hall with h | h
    · rw [List.findSome?_eq_none_iff] at h
      rw [h u hmem] at hu; cases hu
    · exact h
  have hc : classifyNote S X ts D fl = c := by unfold classifyNote; rw [hd]
  simp only [hr, hc, Bool.false_eq_true, ite_false]

/-- **A tag where `@LexicalDeclaration` fails with a code** (sec-externallexicaldeclaration): in every open
    construct, that is the code of the source text, as `Pkg10TemplateTags02.invalid_tag`, for every code. -/
theorem failed_declaration (hA : Answers S X) (ho : Open S X D t κ) (hb : S[t]? = some 123) (hw : WsRun S (t + 1) u)
    (hx : X .lexicalDeclaration u = none) (hc : Int.declFailCodeInt S X D u = some c)
    (hE : ∀ e v, X .expression u = some e → WsRun S e v → S[v]? ≠ some 125) : firstCode S X ts D = some c := by
  obtain ⟨L, Γ, j₀, hat, -⟩ := ho
  have htu := hw.1
  obtain ⟨d, hd, hd1, hd2⟩ := word_letter hc
  have hne : ∀ m, m < 97 → S[u]? ≠ some m := fun m h => by rw [hd]; simp; omega
  obtain ⟨pm, hpm, hE'⟩ : ∃ pm, u < pm ∧ ∀ e, X .expression u = some e → ∃ v, WsRun S e v ∧ v < pm ∧ S[v]? ≠ some 125 := by
    cases he : X .expression u with
    | none => exact ⟨u + 1, by omega, by simp⟩
    | some e =>
      obtain ⟨v, hv⟩ := exists_run (S := S) e
      exact ⟨u + v + 1, by omega, by rintro _ ⟨⟩; exact ⟨v, hv, by omega, hE e v he hv⟩⟩
  have hL : Low S X D pm (CodeOnly S X D c) := ⟨fun _ _ _ _ hd d h => .inl (hd d h)⟩
  refine code_of_decl hA hc (root_of_node hA ⟨hL, by omega, fun h => by omega⟩ hat hb hw
    (hne _ (by omega)) (hne _ (by omega)) hpm fun s _ => ?_)
  have tg : ∀ {k c' : Nat} {cs : List Nat} {e : Expr} {s' : Stk}, c' < 97 →
      grammar.rules[k]? = some (.seq (.lit [123] false) (.seq (.ref 0) (.seq (.lit (c' :: cs) false) e))) →
      J S X (CodeOnly S X D c) (DeclAt u) s' (.ref k) t Γ none false :=
    fun h hk => .refN hk (tag_marker hL hb hw (hne _ h) hpm)
  have x5 : J S X (CodeOnly S X D c) (DeclAt u) ((86, t) :: (16, t) :: s) (.ref 92) t Γ none true := by
    refine .refN r92 ((J.seq (h₂ := true) (jlit1 hb) (.seq (h₁ := false) (h₂ := true)
      (jws hw (hL.cls hpm) (by simp)) (.seqNo (.extNo hx ?_ (fun _ => rfl))))).flag (by simp))
    rintro d ⟨⟩
    exact .inr hc
  have h20 : Match grammar S X (.ref 20) u Γ none := by
    refine .ref r20 (.choiceNext (lit_norun (litAt_head (hne _ (by omega)))) (.choiceNext
      (lit_norun (litAt_head (hne _ (by omega)))) (.choiceNext (lit_norun (litAt_head (hne _ (by omega))))
      (.seqFail (lit_norun (litAt_head (hne _ (by omega))))))))
  have x6 : J S X (CodeOnly S X D c) (DeclAt u) ((16, t) :: s) (.ref 19) t Γ none false := by
    refine .refN r19 ((J.seq (h₂ := false) (jlit1 hb) (.seq (h₁ := false) (h₂ := false)
      (jws hw (hL.cls hpm) (by simp)) (.seq (h₁ := false) (h₂ := false) (.notOk h20) ?_))).flag (by simp))
    cases he : X .expression u with
    | none => exact .seqNo (.extNo he (by rintro d h; cases h) (by simp))
    | some e =>
      obtain ⟨v, hv, hv1, hv2⟩ := hE' e he
      exact (J.seq (h₁ := false) (h₂ := false) (.ext he) (.seq (h₁ := false) (h₂ := false)
        (jws hv (hL.cls hv1) (by simp)) (jlitHead hL hv2 hv1))).flag (by simp)
  exact (node_of_block (h₁ := false) (h₂ := true) hL (by omega) hb
    (.choiceR (h₁ := false) (h₂ := false) (tg (by omega) r66) (.choiceR (h₁ := false) (h₂ := false) (tg (by omega) r71)
      (.choiceR (h₁ := false) (h₂ := false) (tg (by omega) r79) (.choiceR (h₁ := false) (h₂ := false)
        (tg (by omega) r77) (tg (by omega) r87)))))
    ((J.choiceR (h₁ := true) (h₂ := false) (.refN r86 ((J.choiceR (h₁ := false) (h₂ := true) (tg (by omega) r90)
      (.choiceR (h₁ := false) (h₂ := true) (tg (by omega) r89) (.choiceR (h₁ := false) (h₂ := true) (tg (by omega) r91)
      (.choiceR (h₁ := false) (h₂ := true) (tg (by omega) r93) x5)))).flag (by simp))) x6).flag (by simp))).flag (by simp)

/-- What the ECMAScript grammar says of an expression at `let`, `const` or `type`, as a property of the answers of the
    parser (sec-external-nonterminals-ecmascript-parser): where an expression that begins there is
    followed by `}`, the StatementListItem there is read too (the `}` ends an ExpressionStatement,
    ECMA-262 12.10.1). -/
def Reads (S : Array Nat) (X : Ext) (P : Parser) : Prop :=
  ∀ i e v, Int.declWordInt S X i = true → X .expression i = some e → WsRun S e v → S[v]? = some 125 →
    ∀ q, P.statement i ≠ .fails q

/-- The code of a declaration that the parser does not read, from where it fails (sec-externallexicaldeclaration
    step 3): `|S|` is the end of the source text. -/
def failCode (S : Array Nat) (q : Nat) : String := if S.size ≤ q then "unexpected_eof" else "js_parse_error"

/-- **notation.external.lexical-declaration.eof** and **notation.external.lexical-declaration.error**: in every open
    construct, a tag whose content, after `{` and optional white space, begins with the word `let`, `const` or
    `type`, and where the ECMAScript parser fails at `q` in the declaration, is rejected with
    `unexpected_eof` when `q` is the end of the source text, and with `js_parse_error` when it is before
    the end, whatever else the source text contains after it. -/
theorem declaration_code (hA : Answers S X) (hD : DeclarationsBy S X P) (hC : Reads S X P)
    (ho : Open S X P.declOracle t κ) (hb : S[t]? = some 123) (hw : WsRun S (t + 1) u)
    (h : WordAt S X u "let" ∨ WordAt S X u "const" ∨ WordAt S X u "type") {q : Nat} (hq : P.statement u = .fails q) :
    (S.size ≤ q → firstCode S X ts P.declOracle = some "unexpected_eof") ∧
      (q < S.size → firstCode S X ts P.declOracle = some "js_parse_error") := by
  have hword := (declWord_iff S X u).mpr h
  have h1 := Pkg10TemplateTags01.declStepOne_false hword
  have hx : X .lexicalDeclaration u = none := by
    rw [hD]
    unfold Pkg10TemplateTags01.externalLexicalDeclaration
    simp [h1, hword, hq]
  have hc : Int.declFailCodeInt S X P.declOracle u = some (failCode S q) := by
    unfold Int.declFailCodeInt Parser.declOracle failCode
    simp [h1, hword, hq]
  have key := failed_declaration (ts := ts) hA ho hb hw hx hc fun e v he hv h125 => hC u e v hword he hv h125 q hq
  constructor
  · intro h; rw [key]; simp [failCode, h]
  · intro h; rw [key]; simp [failCode, Nat.not_le.mpr h]

end SvelteSyntax.Pkg00Front04
