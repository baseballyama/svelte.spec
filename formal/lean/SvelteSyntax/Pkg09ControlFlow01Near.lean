/-
  Annex D.4 (SvelteSyntax), work package 09-control-flow-01: what the productions of a node
  (sec-fragments) do at a position where they do not match, with every failure on the way
  (`Pkg09ControlFlow01Run.lean`): at a code point other than `<` and `{`, at the end of the source
  text, and at `{`, optional white space and a marker. No failure is after the marker, except in
  the block that the text begins.
-/
import SvelteSyntax.Pkg09ControlFlow01Open

namespace SvelteSyntax.Pkg09ControlFlow01

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.RowsFail SvelteSyntax.Pkg00Front01

variable {S : Array Nat} {X : Ext} {D : DeclOracle} {P T : FailProp} {stk : Stk} {i j pm : Nat}
  {Γ Γ₁ : Env} {r : Option (Nat × Env)} {h h₁ h₂ : Bool} {a b : Expr}

/-- `P` holds for every failure at `j` whose frames inside `stk` all begin at `j`: the failure of
    a production that does not begin at `j` (sec-grammar-notation-syntax-errors). -/
def Here (S : Array Nat) (X : Ext) (D : DeclOracle) (P : FailProp) (stk : Stk) (j : Nat) : Prop :=
  ∀ s ex, (∀ f ∈ s, f.2 = j) → DeclOk S X D ex → P (s ++ stk) j ex

theorem Here.push {k : Nat} (x : Here S X D P stk j) : Here S X D P ((k, j) :: stk) j := by
  intro s ex hs hd
  have := x (s ++ [(k, j)]) ex (by
    intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · exact hs f hf
    · simp only [List.mem_singleton] at hf; subst hf; rfl) hd
  simpa using this

theorem Here.get (x : Here S X D P stk j) {ex : Expected} (hd : DeclOk S X D ex) : P stk j ex :=
  x [] ex (by simp) hd

theorem Low.here (x : Low S X D pm P) (hj : j < pm) : Here S X D P stk j :=
  fun _ _ _ hd => x.low _ _ _ hj hd

/-- A literal whose first code point is not at `j` (sec-match step 1). -/
theorem jhead (x : Here S X D P stk j) {c : Nat} {cs : List Nat} (hc : S[j]? ≠ some c) :
    J S X P T stk (.lit (c :: cs) false) j Γ none false := by
  refine .litNo (litStep_none (litAt_head hc)) ?_ (by simp)
  rw [litK_zero hc]
  exact x.get (declOk_of fun _ h => by cases h)

/-- A lookahead of a literal that does not begin at `j` (sec-match steps 1, 7 and 12). -/
theorem jguard {c : Nat} {cs : List Nat} (hc : S[j]? ≠ some c) :
    J S X P T stk (.and (.seq (.lit (c :: cs) false) a)) j Γ none false := by
  refine .andNo (.seqFail ?_)
  have hm : Match grammar S X (.lit (c :: cs) false) j Γ _ := .lit
  rw [litStep_none (litAt_head hc)] at hm
  exact hm

theorem jguardSeq {c : Nat} {cs : List Nat} (hc : S[j]? ≠ some c) :
    J S X P T stk (.seq (.and (.seq (.lit (c :: cs) false) a)) b) j Γ none false :=
  .seqNo (jguard hc)

/-- No text node begins at `<`, at `{` or at the end of the source text (sec-text-syntax). -/
theorem text_no (x : Here S X D P stk j) (hc : ∀ c, S[j]? = some c → c = 60 ∨ c = 123) :
    J S X P T stk (.ref 17) j Γ none false := by
  refine .refN r17 (.plus (.seqNo (.clsNo ?_ (x.push.get (declOk_of fun _ h => by cases h))
    (by simp))))
  unfold clsStep
  cases hs : S[j]? with
  | none => rfl
  | some c => rcases hc c hs with rfl | rfl <;> rfl

/-- No comment begins at a code point other than `<` (sec-comments-syntax). -/
theorem comment_no (x : Here S X D P stk j) (hc : S[j]? ≠ some 60) :
    J S X P T stk (.ref 18) j Γ none false := .refN r18 (.seqNo (jhead x.push hc))

/-- No special element begins at a code point other than `<` (sec-special-elements-syntax-grammar). -/
theorem special_no (hc : S[j]? ≠ some 60) :
    J S X P T stk (.ref 118) j Γ none false := by
  refine .refN r118 ?_
  have h2 : ∀ k b', grammar.rules[k]? = some b' →
      (∃ cs a b, b' = .seq (.and (.seq (.lit (60 :: cs) false) a)) b) →
      J S X P T ((118, j) :: stk) (.ref k) j Γ none false := by
    rintro k b' hk ⟨cs, a, b, rfl⟩
    exact .refN hk (jguardSeq hc)
  exact (J.choiceR (h2 _ _ r119 ⟨_, _, _, rfl⟩) (.choiceR (h2 _ _ r120 ⟨_, _, _, rfl⟩)
    (.choiceR (h2 _ _ r121 ⟨_, _, _, rfl⟩) (.choiceR (h2 _ _ r122 ⟨_, _, _, rfl⟩)
    (.choiceR (h2 _ _ r123 ⟨_, _, _, rfl⟩) (.choiceR (h2 _ _ r124 ⟨_, _, _, rfl⟩)
    (.choiceR (h2 _ _ r127 ⟨_, _, _, rfl⟩) (.choiceR (h2 _ _ r128 ⟨_, _, _, rfl⟩)
    (.choiceR (h2 _ _ r129 ⟨_, _, _, rfl⟩) (h2 _ _ r125 ⟨_, _, _, rfl⟩))))))))))

/-- No regular element begins at a code point other than `<` (sec-elements-syntax). -/
theorem regular_no (x : Here S X D P stk j) (hc : S[j]? ≠ some 60) :
    J S X P T stk (.ref 25) j Γ none false := by
  refine .refN r25 ?_
  unfold rule25
  repeat (first | exact .seqNo (jhead x.push hc) | refine .choiceR (h₁ := false) (h₂ := false) (jguardSeq hc) ?_)

/-- No element with an omitted end tag begins at a code point other than `<`
    (sec-closed-by-start-tag). -/
theorem omitted_no (hc : S[j]? ≠ some 60) : J S X P T stk (.ref 44) j Γ none false := by
  refine .refN r44 ?_
  unfold rule44
  repeat (first | exact jguardSeq hc | refine .choiceR (h₁ := false) (h₂ := false) (jguardSeq hc) ?_)

/-- No element begins at a code point other than `<` (sec-elements-syntax). -/
theorem element_no (x : Here S X D P stk j) (hc : S[j]? ≠ some 60) :
    J S X P T stk (.ref 21) j Γ none false :=
  .refN r21 (.choiceR (h₁ := false) (h₂ := false) (.refN r14 (.seqNo (jhead x.push.push hc)))
    (.choiceR (h₁ := false) (h₂ := false) (special_no hc)
      (.choiceR (h₁ := false) (h₂ := false) (.refN r117 (.seqNo (jhead x.push.push hc)))
        (regular_no x.push hc))))

/-- A production that begins with `{` does not match at another code point (sec-blocks-syntax). -/
theorem brace_no {k : Nat} (hk : grammar.rules[k]? = some (.seq (.lit [123] false) a))
    (x : Here S X D P stk j) (hc : S[j]? ≠ some 123) : J S X P T stk (.ref k) j Γ none false :=
  .refN hk (.seqNo (jhead x.push hc))

/-- No block, special tag or expression tag begins at a code point other than `{`
    (sec-blocks-syntax, sec-special-tags, sec-expression-tag-syntax). -/
theorem braces_no (x : Here S X D P stk j) (hc : S[j]? ≠ some 123) :
    J S X P T stk (.choice (.ref 65) (.choice (.ref 86) (.ref 19))) j Γ none false :=
  .choiceR (h₁ := false) (h₂ := false) (.refN r65
    (.choiceR (h₁ := false) (h₂ := false) (brace_no r66 x.push hc)
    (.choiceR (h₁ := false) (h₂ := false) (brace_no r71 x.push hc)
    (.choiceR (h₁ := false) (h₂ := false) (brace_no r79 x.push hc)
    (.choiceR (h₁ := false) (h₂ := false) (brace_no r77 x.push hc) (brace_no r87 x.push hc))))))
  (.choiceR (h₁ := false) (h₂ := false) (.refN r86
    (.choiceR (h₁ := false) (h₂ := false) (brace_no r90 x.push hc)
    (.choiceR (h₁ := false) (h₂ := false) (brace_no r89 x.push hc)
    (.choiceR (h₁ := false) (h₂ := false) (brace_no r91 x.push hc)
    (.choiceR (h₁ := false) (h₂ := false) (brace_no r93 x.push hc) (brace_no r92 x.push hc))))))
    (brace_no r19 x hc))

/-- `{`, optional white space and a literal that does not follow (sec-blocks-syntax): the tag is
    not read, and its failures are where the white space ends and where the literal differs. -/
theorem tag_no {u : Nat} {cs : List Nat} (hb : S[j]? = some 123) (hw : WsRun S (j + 1) u)
    (hl : litAt S false cs u = false) (h1 : P ((0, j + 1) :: stk) u .cls)
    (h2 : P stk (u + litK S stk cs false u) (.lit cs (litK S stk cs false u)))
    (h3 : h = true → T stk (u + litK S stk cs false u) (.lit cs (litK S stk cs false u))) :
    J S X P T stk (.seq (.lit [123] false) (.seq (.ref 0) (.seq (.lit cs false) a))) j Γ none h :=
  (J.seq (jlit1 hb) (.seq (h₁ := false) (jws hw h1 (by simp))
    (.seqNo (.litNo (litStep_none hl) h2 h3)))).flag (by simp)

/-- `tag_no` when the literal differs at or before a position before `pm`. -/
theorem tag_low (hL : Low S X D pm P) {u : Nat} {cs : List Nat} (hb : S[j]? = some 123)
    (hw : WsRun S (j + 1) u) (hl : litAt S false cs u = false) (hu : u < pm)
    (hk : u + litK S stk cs false u < pm) :
    J S X P T stk (.seq (.lit [123] false) (.seq (.ref 0) (.seq (.lit cs false) a))) j Γ none false :=
  tag_no hb hw hl (hL.cls hu) (hL.lit hk) (by simp)

/-- `tag_no` when the marker differs. -/
theorem tag_marker (hL : Low S X D pm P) {u c : Nat} {cs : List Nat} (hb : S[j]? = some 123)
    (hw : WsRun S (j + 1) u) (hc : S[u]? ≠ some c) (hu : u < pm) :
    J S X P T stk (.seq (.lit [123] false) (.seq (.ref 0) (.seq (.lit (c :: cs) false) a))) j Γ none
      false := tag_low hL hb hw (litAt_head hc) hu (by rw [litK_zero hc]; exact hu)

/-- A code point of a run of white space begins at `u` at a marker (sec-blocks-syntax). -/
theorem extFail_eq {u c : Nat} (hu : S[u]? = some c) (hc : isWs c = false) : extFailPos S u = u := by
  have hlt := (Array.getElem?_eq_some_iff.mp hu).1
  have hd : (S.extract u S.size).toList = c :: (S.extract (u + 1) S.size).toList := by
    rw [Array.toList_extract, Array.toList_extract, List.extract_eq_take_drop,
      List.extract_eq_take_drop, List.drop_eq_getElem_cons (by simpa using hlt),
      show S.size - u = S.size - (u + 1) + 1 by omega, List.take_succ_cons]
    have := (Array.getElem?_eq_some_iff.mp hu).2
    simp [this]
  unfold extFailPos
  rw [hd, List.takeWhile_cons]
  simp [hc]

/-- The answers of the external nonterminals that this file reads from their clauses
    (sec-external-nonterminals): they respect sec-external-nonterminals-conventions, and
    `@LexicalDeclaration` matches only where the text begins with `let`, `const` or `type`
    (sec-externallexicaldeclaration step 2). -/
structure Answers (S : Array Nat) (X : Ext) : Prop where
  sound : ExtSound External.mayBeEmpty S X
  decl : ∀ i j, X .lexicalDeclaration i = some j → Int.declWordInt S X i = true

/-- No declaration begins at a marker (sec-externallexicaldeclaration steps 1 and 2). -/
theorem decl_marker (hA : Answers S X) {u c : Nat} (hu : S[u]? = some c) (hc : c < 97) :
    X .lexicalDeclaration u = none ∧ DeclOk S X D (.ext .lexicalDeclaration u) := by
  have hh : ∀ w : String, (∃ d ds, w.toList.map Char.toNat = d :: ds ∧ 97 ≤ d) →
      hasAt S u w = false := by
    rintro w ⟨d, ds, hw, hd⟩
    unfold hasAt
    rw [hw, List.zipIdx_cons, List.all_cons]
    have : (c == d) = false := by simp; omega
    simp [cpAt_some hu, this]
  have h1 : Int.declStepOneInt S X u = false := by
    simp [Int.declStepOneInt, Int.wordAtInt, hh "var" ⟨118, _, rfl, by omega⟩,
      hh "interface" ⟨105, _, rfl, by omega⟩, hh "enum" ⟨101, _, rfl, by omega⟩]
  have h2 : Int.declWordInt S X u = false := by
    simp [Int.declWordInt, Int.wordAtInt, hh "let" ⟨108, _, rfl, by omega⟩,
      hh "const" ⟨99, _, rfl, by omega⟩, hh "type" ⟨116, _, rfl, by omega⟩]
  refine ⟨?_, ?_⟩
  · cases hx : X .lexicalDeclaration u with
    | none => rfl
    | some k => have := hA.decl _ _ hx; rw [h2] at this; cases this
  · rintro d hd
    cases hd
    simp [Int.declFailCodeInt, h1, h2]

/-- Whether the text at `u` is a marker that no expression tag begins with
    (`ExpressionTagReservedStart`, sec-expression-tag-syntax). -/
def Reserved (S : Array Nat) (u : Nat) : Prop :=
  S[u]? = some 35 ∨ S[u]? = some 58 ∨ (S[u]? = some 47 ∧ S[u + 1]? ≠ some 47 ∧ S[u + 1]? ≠ some 42)

theorem Reserved.not_at {u : Nat} (h : Reserved S u) : ∃ c, S[u]? = some c ∧ c < 97 ∧ c ≠ 64 ∧
    isWs c = false := by
  rcases h with h | h | ⟨h, -⟩ <;> exact ⟨_, h, by omega, by omega, rfl⟩

theorem lit_run {cs : List Nat} (hl : litAt S false cs i = true) :
    Match grammar S X (.lit cs false) i Γ (some (i + cs.length, Γ)) :=
  (jlit (P := fun _ _ _ => True) (T := fun _ _ _ => True) (stk := []) hl).run

theorem lit_norun {cs : List Nat} (hl : litAt S false cs i = false) :
    Match grammar S X (.lit cs false) i Γ none := by
  have hm : Match grammar S X (.lit cs false) i Γ _ := .lit
  rw [litStep_none hl] at hm
  exact hm

theorem lit1_run {c : Nat} (hc : S[i]? = some c) :
    Match grammar S X (.lit [c] false) i Γ (some (i + 1, Γ)) :=
  lit_run (cs := [c]) (litAt_cons.mpr ⟨hc, rfl⟩)

/-- `ExpressionTagReservedStart` matches at a marker (sec-expression-tag-syntax). -/
theorem reserved_run {u : Nat} (h : Reserved S u) :
    ∃ p, Match grammar S X (.ref 20) u Γ (some p) := by
  rcases h with h | h | ⟨h, h1, h2⟩
  · exact ⟨_, .ref r20 (.choiceOk (lit1_run h))⟩
  · exact ⟨_, .ref r20 (.choiceNext (lit_norun (litAt_head (by rw [h]; simp))) (.choiceOk (lit1_run h)))⟩
  · refine ⟨_, .ref r20 (.choiceNext (lit_norun (litAt_head (by rw [h]; simp))) (.choiceNext
      (lit_norun (litAt_head (by rw [h]; simp))) (.choiceNext (lit_norun (litAt_head (by rw [h]; simp)))
      (.seqOk (lit1_run h) (.not (.choiceNext (lit_norun (litAt_head h1)) (lit_norun (litAt_head h2))))))))⟩

/-- **At a marker, no special tag and no expression tag is read** (sec-expression-tag-syntax,
    sec-special-tags): their failures are at the marker, and the expression tag fails there with
    `!ExpressionTagReservedStart`. -/
theorem tags_no (hA : Answers S X) {u : Nat} (hb : S[j]? = some 123) (hw : WsRun S (j + 1) u)
    (hr : Reserved S u) (h0 : ∀ s ex, (∀ f ∈ s, f.1 = 0 ∨ f.1 = 19 ∨ (86 ≤ f.1 ∧ f.1 ≤ 93 ∧ f.1 ≠ 87 ∧ f.1 ≠ 88)) →
      DeclOk S X D ex → (ex = .notMatched → s = [(19, j)]) → P (s ++ stk) u ex)
    (h1 : h = true → T ((19, j) :: stk) u .notMatched) :
    J S X P T stk (.choice (.ref 86) (.ref 19)) j Γ none h := by
  obtain ⟨c, hc, hlt, h64, hws⟩ := hr.not_at
  have hne : S[u]? ≠ some 64 := by rw [hc]; simpa using h64
  have hdk : ∀ {ex : Expected}, (∀ d, ex ≠ .ext .lexicalDeclaration d) → DeclOk S X D ex :=
    fun h => declOk_of h
  have at_ : ∀ k (b : Expr) cs, (86 ≤ k ∧ k ≤ 93 ∧ k ≠ 87 ∧ k ≠ 88) →
      grammar.rules[k]? = some (.seq (.lit [123] false) (.seq (.ref 0) (.seq (.lit (64 :: cs) false) b))) →
      J S X P T ((86, j) :: stk) (.ref k) j Γ none false := by
    intro k b cs hk hrk
    refine .refN hrk (tag_no hb hw (litAt_head hne) ?_ ?_ (by simp))
    · exact h0 [(0, j + 1), (k, j), (86, j)] _ (by simp; omega) (hdk fun _ h => by cases h) (by simp)
    · rw [litK_zero hne]
      exact h0 [(k, j), (86, j)] _ (by simp; omega) (hdk fun _ h => by cases h) (by simp)
  obtain ⟨hd1, hd2⟩ := decl_marker (D := D) hA hc hlt
  refine (J.choiceR (h₁ := false) (h₂ := h) (.refN r86
    (.choiceR (h₁ := false) (h₂ := false) (at_ 90 _ _ (by omega) r90)
    (.choiceR (h₁ := false) (h₂ := false) (at_ 89 _ _ (by omega) r89)
    (.choiceR (h₁ := false) (h₂ := false) (at_ 91 _ _ (by omega) r91)
    (.choiceR (h₁ := false) (h₂ := false) (at_ 93 _ _ (by omega) r93) ?_))))) ?_).flag (by simp)
  · refine .refN r92 ((J.seq (h₂ := false) (jlit1 hb) (.seq (h₁ := false) (h₂ := false)
      (jws hw ?_ (by simp)) (.seqNo (.extNo hd1 ?_ (by simp))))).flag (by simp))
    · exact h0 [(0, j + 1), (92, j), (86, j)] _ (by simp) (hdk fun _ h => by cases h) (by simp)
    · simp only [parserExternal, ite_true, extFail_eq hc hws]
      exact h0 [(92, j), (86, j)] _ (by simp) hd2 (by simp)
  · obtain ⟨p, hp⟩ := reserved_run (X := X) (Γ := Γ) hr
    refine .refN r19 ((J.seq (h₂ := h) (jlit1 hb) (.seq (h₁ := false) (h₂ := h)
      (jws hw ?_ (by simp)) (.seqNo (.notNo hp ?_ h1)))).flag (by simp))
    · exact h0 [(0, j + 1), (19, j)] _ (by simp) (hdk fun _ h => by cases h) (by simp)
    · exact h0 [(19, j)] _ (by simp) (hdk fun _ h => by cases h) (by simp)

end SvelteSyntax.Pkg09ControlFlow01
