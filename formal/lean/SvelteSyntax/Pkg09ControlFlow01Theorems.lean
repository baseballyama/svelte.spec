/-
  Annex D.4 (SvelteSyntax), work package 09-control-flow-01: the requirements of
  sec-blocks-syntax-errors on source texts, for `syntaxErrorBlk` (the command `ast-blocks`).

  Each theorem is about a source text `S`, a position `t` at which a block tag begins, and the
  innermost open construct at `t` (`Open`, `OpenAt`), defined from Match alone. It says that the
  source text is rejected, at which position, and with which code (`Rejected`). `Answers` is what
  the theorems need of the external nonterminals (sec-external-nonterminals). Where the code is
  `expected_token` or `js_parse_error`, `Rejected` includes the retry with TypeScript syntax
  (notation.syntax-error.ts-retry); `Rejected.code`, `Rejected.code_ts` and `Rejected.code_js` give
  the code itself.
-/
import SvelteSyntax.Pkg09ControlFlow01Eof
import SvelteSyntax.Pkg09ControlFlow01Brackets

namespace SvelteSyntax.Pkg09ControlFlow01

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.RowsFail SvelteSyntax.Pkg00Front01

variable {S : Array Nat} {X : Ext} {D : DeclOracle} {t u pm : Nat} {c : String}
  {XTs : Option Ext} {κ : Kind}

/-- A block tag begins at `t` (sec-blocks-syntax): `{`, optional white space, and the marker `m`
    at `u`. -/
structure Tag (S : Array Nat) (t u m : Nat) : Prop where
  brace : S[t]? = some 123
  space : WsRun S (t + 1) u
  marker : S[u]? = some m

/-- At `t` the construct that is being read is `L` (sec-blocks-syntax-errors). -/
def OpenAt (S : Array Nat) (X : Ext) (D : DeclOracle) (t : Nat) (L : Level) : Prop :=
  ∃ Γ j₀, At S X D t L Γ j₀ t t

theorem OpenAt.kind {L : Level} (h : OpenAt S X D t L) : Open S X D t L.kind := by
  obtain ⟨Γ, j₀, h⟩ := h; exact ⟨L, Γ, j₀, h, rfl⟩

/-! ## Block names, misplaced tags -/

/-- **block.unknown-type**: `{`, optional white space and `#` not immediately followed by `if`,
    `each`, `await`, `key` or `snippet`, in any open construct: the code is
    `expected_block_type`. -/
theorem unknown_type (hA : Answers S X) (ho : Open S X D t κ) (ht : Tag S t u 35)
    (hn : ∀ n ∈ ["if", "each", "await", "key", "snippet"], hasAt S (u + 1) n = false) :
    (syntaxErrorBlk S X XTs D).map (·.code) = some "expected_block_type" := by
  obtain ⟨L, Γ, j₀, hx, -⟩ := ho
  have hn' : blockNames.any (hasAt S (u + 1)) = false :=
    List.any_eq_false.mpr fun w hw => by rw [hn w hw]; simp
  obtain ⟨pm, -, h⟩ := unknown_block (XTs := XTs) hA hx ht.brace ht.space ht.marker hn'
  exact h.code (by simp) (by simp)

/-- **block.unknown-type**, white space after `#`, as in `{# if x}`. -/
theorem unknown_type_space (hA : Answers S X) (ho : Open S X D t κ) (ht : Tag S t u 35)
    (hs : WsAt S (u + 1)) : (syntaxErrorBlk S X XTs D).map (·.code) = some "expected_block_type" := by
  refine unknown_type hA ho ht fun n hn => ?_
  obtain ⟨d, hd, hw⟩ := hs
  have key : ∀ {w : String}, (w.toList.map Char.toNat).all (· < 0x110000) = true →
      lower (w.toList.map Char.toNat) = true → hasAt S (u + 1) w = false := by
    intro w h1 h2
    rw [hasAt_litAt _ h1]
    cases hl : litAt S false (w.toList.map Char.toNat) (u + 1) with
    | false => rfl
    | true =>
      cases hcs : w.toList.map Char.toNat with
      | nil => rw [hcs] at h2; cases h2
      | cons e es =>
        rw [hcs] at hl h2
        have := (litAt_cons.mp hl).1
        rw [hd] at this; cases this
        simp only [lower, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h2
        exact absurd h2.2.1 (ws_not_lower (.inl hw))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl <;> exact key (by decide) (by decide)

/-- **block.continuation-placement**: a continuation tag where the innermost open construct is not
    an if, each or await block. -/
theorem continuation_placement (hA : Answers S X) (ho : Open S X D t κ) (ht : Tag S t u 58)
    (hk : κ ≠ .ifBlock ∧ κ ≠ .eachBlock ∧ κ ≠ .awaitBlock) :
    (syntaxErrorBlk S X XTs D).map (·.code) = some "block_invalid_continuation_placement" := by
  obtain ⟨L, Γ, j₀, hx, rfl⟩ := ho
  exact (misplaced_tag hA hx ht.brace ht.space (.cont ht.marker hk.1 hk.2.1 hk.2.2)).code (by simp) (by simp)

/-- **key.no-continuation**: a continuation tag whose innermost open construct is a key block. -/
theorem key_no_continuation (hA : Answers S X) (ho : Open S X D t .keyBlock) (ht : Tag S t u 58) :
    (syntaxErrorBlk S X XTs D).map (·.code) = some "block_invalid_continuation_placement" :=
  continuation_placement hA ho ht (by simp)

/-- **block.close-unexpected**: a closing tag (`/` not followed by `/` or `*`) where the innermost
    open construct is an element or the component root. -/
theorem close_unexpected (hA : Answers S X) (ho : Open S X D t κ) (ht : Tag S t u 47)
    (h1 : S[u + 1]? ≠ some 47) (h2 : S[u + 1]? ≠ some 42) (hk : κ = .root ∨ κ = .element ∨ κ = .regular) :
    (syntaxErrorBlk S X XTs D).map (·.code) = some "block_unexpected_close" := by
  obtain ⟨L, Γ, j₀, hx, rfl⟩ := ho
  have hk' : L.kind.isBlock = false := by rcases hk with h | h | h <;> rw [h] <;> rfl
  exact (misplaced_tag hA hx ht.brace ht.space (.close ht.marker h1 h2 hk')).code (by simp) (by simp)

/-! ## Closing tags -/

/-- What is wrong in a closing tag with its `/` at `u` for the block with the closing name `nm`
    (block.close-mismatch): another text after `/`, or, after the name and optional white space,
    something other than `}`; with the position. -/
inductive CloseBad (S : Array Nat) (u : Nat) (nm : List Nat) : Nat → Prop
  | name : litAt S false nm u = false → CloseBad S u nm (u + litFailAt S nm false u)
  | rest {v : Nat} : litAt S false nm u = true → WsRun S (u + nm.length) v → S[v]? ≠ some 125 →
      CloseBad S u nm v

/-- **block.close-mismatch**: a closing tag where the innermost open construct is a block, and `/` is
    not immediately followed by the name of that block, or the name by something other than
    optional white space and `}`: the code is `expected_token`. -/
theorem close_mismatch (hA : Answers S X) (ho : Open S X D t κ) (hk : κ.isBlock = true) (ht : Tag S t u 47)
    (h1 : S[u + 1]? ≠ some 47) (h2 : S[u + 1]? ≠ some 42) (hb : CloseBad S u (closerOf κ).2 pm) :
    Rejected S X XTs D "expected_token" pm := by
  obtain ⟨L, Γ, j₀, hx, rfl⟩ := ho
  obtain ⟨cs, hcs⟩ : ∃ cs, (closerOf L.kind).2 = 47 :: cs := by
    cases L <;> first | exact ⟨_, rfl⟩ | cases hk
  cases hb with
  | name hl =>
    have h0 : litFailAt S (closerOf L.kind).2 false u ≠ 0 := by
      intro h0
      obtain ⟨-, -, h3⟩ := litFailAt_first (litStep_none hl)
      rw [h0, hcs, Nat.zero_add, List.take_succ_cons, List.take_zero,
        show litAt S false [47] u = true from litAt_cons.mpr ⟨ht.marker, rfl⟩] at h3
      cases h3
    exact in_close_tag hA hx hk ht.brace ht.space ht.marker h1 h2 (by omega) fun s x hc hi =>
      .seqNo (x.jlit hl (Nat.le_refl _) rfl (fun _ => ⟨rfl, hc, hi⟩))
  | rest hl hw hn =>
    have := hw.1
    have h0 : 0 < (closerOf L.kind).2.length := by rw [hcs]; simp
    exact in_close_tag hA hx hk ht.brace ht.space ht.marker h1 h2 (by omega) fun s x hc hi =>
      (J.seq (h₂ := true) (.lit (litStep_some hl)) ((J.seq (h₂ := true) (x.jws hw (Nat.le_refl _))
        (x.jhead hn (Nat.le_refl _) (fun _ => ⟨rfl, hc, hi, rfl⟩))).flag (h₁ := true) (by simp))).flag (by simp)

/-! ## The end of the source text -/

/-- **block.unclosed**, a block: the end of the source text is reached and the innermost open
    construct is a block. -/
theorem unclosed_block (hA : Answers S X) (ho : Open S X D S.size κ) (hk : κ.isBlock = true) :
    (syntaxErrorBlk S X XTs D).map (·.code) = some "block_unclosed" := by
  obtain ⟨L, Γ, j₀, hx, rfl⟩ := ho
  have h := unclosed_end (XTs := XTs) hA hx rfl (.inr hk)
  rw [show unclosedCode L.kind = "block_unclosed" by simp [unclosedCode, hk]] at h
  exact h.code (by simp) (by simp)

/-- **block.unclosed**, a regular element: the end of the source text is reached and the innermost
    open construct is a regular element. -/
theorem unclosed_regular (hA : Answers S X) (ho : Open S X D S.size .regular) :
    (syntaxErrorBlk S X XTs D).map (·.code) = some "element_unclosed" := by
  obtain ⟨L, Γ, j₀, hx, hk⟩ := ho
  have h := unclosed_end (XTs := XTs) hA hx rfl (.inl hk)
  rw [show unclosedCode L.kind = "element_unclosed" by simp [unclosedCode, hk, Kind.isBlock]] at h
  exact h.code (by simp) (by simp)

/-! ## Expressions, patterns and identifiers in opening tags -/

/-- The opening tags whose keyword is followed by an expression (sec-if-block-syntax, sec-each-block-syntax,
    sec-key-block-syntax, sec-await-block-syntax), with the external nonterminal that reads it. -/
inductive ExprTag : List Nat → External → Prop
  | ifTag : ExprTag kIf .expression
  | each : ExprTag kEach .eachBlockExpression
  | key : ExprTag kKey .expression
  | await : ExprTag kAwait .expression

/-- **block.expression**, an expression that cannot be read, with `js_parse_error`; and
    **block.eof-in-tag**, white space that is missing before it, with `expected_whitespace`. -/
theorem expression_unreadable (hA : Answers S X) (ho : Open S X D t κ) (ht : Tag S t u 35) {kw : List Nat}
    {y : External} (hkw : ExprTag kw y) (hl : litAt S false kw u = true)
    (hb : ExprBad S X y (u + kw.length) pm c) : Rejected S X XTs D c pm := by
  obtain ⟨L, Γ, j₀, hx, -⟩ := ho
  cases hkw with
  | ifTag => exact in_open_tag hA hx (.ifKw r66) ht.brace ht.space hl hb.le fun s x hi => x.jexprBad rfl hi (.inl rfl) hb
  | each => exact in_open_tag hA hx (.eachKw r71) ht.brace ht.space hl hb.le fun s x hi => x.jexprBad rfl hi (.inr rfl) hb
  | key => exact in_open_tag hA hx (.keyKw r77) ht.brace ht.space hl hb.le fun s x hi => x.jexprBad rfl hi (.inl rfl) hb
  | await => exact in_open_tag hA hx (.awaitKw r79) ht.brace ht.space hl hb.le fun s x hi => x.jexprBad rfl hi (.inl rfl) hb

/-- An expression that is read in an opening tag: it begins at `i₁` after white space and ends at `i₂`,
    and the white space after it ends at `i`. -/
structure ExprRead (S : Array Nat) (X : Ext) (y : External) (p i : Nat) : Prop where
  read : ∃ i₁ i₂, p < i₁ ∧ WsRun S p i₁ ∧ X y i₁ = some i₂ ∧ WsRun S i₂ i

/-- **block.expression**, `{#if` and `{#key`: something other than `}` after the expression, as in
    `{#if a b}`. -/
theorem expression_extra (hA : Answers S X) (ho : Open S X D t κ) (ht : Tag S t u 35) {kw : List Nat}
    (hkw : kw = kIf ∨ kw = kKey) (hl : litAt S false kw u = true)
    (he : ExprRead S X .expression (u + kw.length) pm) (hn : S[pm]? ≠ some 125) :
    Rejected S X XTs D "expected_token" pm := by
  obtain ⟨L, Γ, j₀, hx, -⟩ := ho
  obtain ⟨i₁, i₂, h1, h2, h3, h4⟩ := he.read
  have h5 := (hA.sound .expression _ _ h3).1
  have h6 := h4.1
  rcases hkw with rfl | rfl
  · exact in_open_tag hA hx (.ifKw r66) ht.brace ht.space hl (by omega) fun s x hi =>
      x.jexpr h2 h1 h3 h4 (by omega) (Nat.le_refl _) (.seqNo (x.jhead hn (Nat.le_refl _) (fun _ => ⟨rfl, rfl, hi, rfl⟩)))
  · exact in_open_tag hA hx (.keyKw r77) ht.brace ht.space hl (by omega) fun s x hi =>
      x.jexpr h2 h1 h3 h4 (by omega) (Nat.le_refl _) (.seqNo (x.jhead hn (Nat.le_refl _) (fun _ => ⟨rfl, rfl, hi, rfl⟩)))

/-- **block.expression**, **await.pattern**, **block.eof-in-tag**, `{#await`: what is wrong after the
    expression (`AwaitBad`). -/
theorem await_opening (hA : Answers S X) (ho : Open S X D t κ) (ht : Tag S t u 35)
    (hl : litAt S false kAwait u = true) {i : Nat} (he : ExprRead S X .expression (u + kAwait.length) i)
    (hb : AwaitBad S X XTs.isNone i pm c) : Rejected S X XTs D c pm := by
  obtain ⟨L, Γ, j₀, hx, -⟩ := ho
  obtain ⟨i₁, i₂, h1, h2, h3, h4⟩ := he.read
  have h5 := (hA.sound .expression _ _ h3).1
  have h6 := h4.1
  have h7 := hb.le
  exact in_open_tag hA hx (.awaitKw r79) ht.brace ht.space hl (by omega) fun s x hi =>
    x.jexpr h2 h1 h3 h4 (by omega) h7 (x.jawait rfl hi hb)

/-- **block.expression**, **each.pattern**, **each.index-identifier**, **block.eof-in-tag**, `{#each`: what
    is wrong after the expression (`EachBad`). -/
theorem each_opening (hA : Answers S X) (ho : Open S X D t κ) (ht : Tag S t u 35)
    (hl : litAt S false kEach u = true) {i : Nat} (he : ExprRead S X .eachBlockExpression (u + kEach.length) i)
    (hb : EachBad S X XTs.isNone i pm c) : Rejected S X XTs D c pm := by
  obtain ⟨L, Γ, j₀, hx, -⟩ := ho
  obtain ⟨i₁, i₂, h1, h2, h3, h4⟩ := he.read
  have h5 := (hA.sound .eachBlockExpression _ _ h3).1
  have h6 := h4.1
  have h7 := hb.le hA
  exact in_open_tag hA hx (.eachKw r71) ht.brace ht.space hl (by omega) fun s x hi =>
    x.jexpr h2 h1 h3 h4 (by omega) h7 (x.jeach hA rfl hi h4.2.2 hb)

/-- **block.expression**, `{:else if` of an if block that has no `{:else}` yet: the expression
    cannot be read, or something other than `}` follows it. -/
theorem elseif_expression (hA : Answers S X) (ho : OpenAt S X D t .ifMain) (ht : Tag S t u 58)
    (hl : litAt S false kElse u = true) {w : Nat} (hw : WsRun S (u + 5) w) (hlt : u + 5 < w)
    (hl2 : litAt S false [105, 102] w = true) (hs : WsAt S (w + 2) ∨ S.size ≤ w + 2)
    (hb : ExprBad S X .expression (w + 2) pm c ∨
      (c = "expected_token" ∧ ExprRead S X .expression (w + 2) pm ∧ S[pm]? ≠ some 125)) :
    Rejected S X XTs D c pm := by
  obtain ⟨Γ, j₀, hx⟩ := ho
  obtain ⟨i₁, hr⟩ := exists_run (S := S) (w + 2)
  refine elseif_tag hA hx ht.brace ht.space hl hw hlt hl2 hr (hs.imp hr.lt_iff.mpr id) ?_
  rcases hb with hb | ⟨h1, h2, h3⟩
  · exact .inl hb
  · obtain ⟨j₁, i₂, h4, h5, h6, h7⟩ := h2.read
    cases h5.unique hr
    exact .inr ⟨h4, h1, i₂, h6, h7, h3⟩

/-- **each.index-identifier**: `,` and optional white space after the expression or the context of an
    each block, and a reserved word or no identifier there. -/
theorem each_index_identifier (hA : Answers S X) (ho : Open S X D t κ) (ht : Tag S t u 35)
    (hl : litAt S false kEach u = true) {i e v q : Nat} (he : ExprRead S X .eachBlockExpression (u + 5) i)
    (hc : ContextRead S X i e) (hv : WsRun S e v) (h44 : S[v]? = some 44) (hq : WsRun S (v + 1) q)
    (hn : Match grammar S X (.ref NT.Identifier) q [] none) :
    (ReservedAt S X q [] ∧ (syntaxErrorBlk S X XTs D).map (·.code) = some "unexpected_reserved_word") ∨
      (¬ ReservedAt S X q [] ∧ (syntaxErrorBlk S X XTs D).map (·.code) = some "expected_identifier") := by
  obtain ⟨c, hi⟩ := identCode_of_none hn
  have h := each_opening (XTs := XTs) (D := D) hA ho ht hl he (.index hc hv h44 hq hi)
  cases hi with
  | reserved hr => exact .inl ⟨hr, h.code (by simp) (by simp)⟩
  | start h1 h2 => exact .inr ⟨fun ⟨p, hp⟩ => (by cases h1.det hp), h.code (by simp) (by simp)⟩

/-- **each.pattern**: `as` and white space after the expression of an each block, and a context that
    `@Pattern` does not read; the code is that of `PatternCode`. -/
theorem each_pattern (hA : Answers S X) (hU : Unicode S X) (ho : Open S X D t κ) (ht : Tag S t u 35)
    (hl : litAt S false kEach u = true) {i q : Nat} (he : ExprRead S X .eachBlockExpression (u + 5) i)
    (has : litAt S false [97, 115] i = true) (hlt : i + 2 < q) (hq : WsRun S (i + 2) q)
    (hp : X .pattern q = none) (hc : PatternCode S X q c) : Rejected S X XTs D c q := by
  have h := each_opening (XTs := XTs) (D := D) hA ho ht hl he (.context has (.pattern hlt hq hp))
  rwa [hc.eq hA hU] at h

/-- **each.pattern**, a template reserved word, or neither an identifier nor `{` nor `[`, after `as` and
    white space: `@Pattern` begins at none of them (`PatternStart`), so the source text is
    rejected. -/
theorem each_pattern_start (hA : Answers S X) (hU : Unicode S X) (hP : PatternStart S X) (ho : Open S X D t κ)
    (ht : Tag S t u 35) (hl : litAt S false kEach u = true) {i q : Nat} (he : ExprRead S X .eachBlockExpression (u + 5) i)
    (has : litAt S false [97, 115] i = true) (hlt : i + 2 < q) (hq : WsRun S (i + 2) q) :
    (Reserved' S X q → (syntaxErrorBlk S X XTs D).map (·.code) = some "unexpected_reserved_word") ∧
      (NoName S X q → S[q]? ≠ some 123 → S[q]? ≠ some 91 →
        (syntaxErrorBlk S X XTs D).map (·.code) = some "expected_pattern") :=
  ⟨fun h => (each_pattern hA hU ho ht hl he has hlt hq (pattern_none hP (.inl h)) (.reserved h)).code (by simp) (by simp),
    fun h h1 h2 => (each_pattern hA hU ho ht hl he has hlt hq (pattern_none hP (.inr ⟨h, h1, h2⟩)) (.expected h h1 h2)).code
      (by simp) (by simp)⟩

/-- The places of the value of a `then` or `catch` (sec-await-block-syntax): after the expression of the
    opening tag, or after `{:then` or `{:catch` where the block allows that clause. `p` is the end of
    the keyword. -/
inductive ValuePlace (S : Array Nat) (X : Ext) (D : DeclOracle) (t : Nat) : Nat → Prop
  | opening {κ : Kind} {u i : Nat} {kw : List Nat} : Open S X D t κ → Tag S t u 35 → litAt S false kAwait u = true →
      ExprRead S X .expression (u + 6) i → kw = kThen' ∨ kw = kCatch' → litAt S false kw i = true →
      ValuePlace S X D t (i + kw.length)
  | thenTag {u : Nat} {L : Level} : OpenAt S X D t L → L = .awaitBoth ∨ L = .awaitThen → Tag S t u 58 →
      litAt S false kThen u = true → ValuePlace S X D t (u + 5)
  | catchTag {u : Nat} {L : Level} : OpenAt S X D t L → L = .awaitBoth ∨ L = .awaitCatch → Tag S t u 58 →
      litAt S false kCatch u = true → ValuePlace S X D t (u + 6)

/-- **await.pattern**: white space after `then` or `catch`, in the opening tag or in a continuation tag, and a
    value that `@Pattern` does not read (after the opening `then` and `catch`, not `}`); the code is that
    of `PatternCode`. -/
theorem await_pattern (hA : Answers S X) (hU : Unicode S X) {p q : Nat} (hv : ValuePlace S X D t p)
    (hlt : p < q) (hq : WsRun S p q) (h125 : ∀ u, Tag S t u 35 → S[q]? ≠ some 125) (hp : X .pattern q = none) (hc : PatternCode S X q c) : Rejected S X XTs D c q := by
  have h : Rejected S X XTs D (extCode S X XTs.isNone .pattern q) q := by
    have hws : S[p]? ≠ some 125 := by
      intro h
      obtain ⟨d, hd, hw⟩ := hq.2.1 p (Nat.le_refl _) hlt
      exact not_ws (S := S) h rfl ⟨_, hd, hw⟩
    cases hv with
    | opening ho ht hl he hkw hl2 =>
      refine await_opening hA ho ht hl he (.value hkw hl2 ?_ (.pattern hlt hq hp))
      intro e he'
      rw [he'.unique hq]
      exact h125 _ ht
    | thenTag ho hL ht hl =>
      obtain ⟨Γ, j₀, hx⟩ := ho
      exact then_tag hA hx hL ht.brace ht.space hl (.value hws (.pattern hlt hq hp))
    | catchTag ho hL ht hl =>
      obtain ⟨Γ, j₀, hx⟩ := ho
      exact catch_tag hA hx hL ht.brace ht.space hl (.value hws (.pattern hlt hq hp))
  rwa [hc.eq hA hU] at h

/-- **await.pattern**, a template reserved word, or neither an identifier nor `{` nor `[` (nor, in the
    opening tag, `}`), after `then` or `catch` and white space. -/
theorem await_pattern_start (hA : Answers S X) (hU : Unicode S X) (hP : PatternStart S X) {p q : Nat}
    (hv : ValuePlace S X D t p) (hlt : p < q) (hq : WsRun S p q) :
    (Reserved' S X q → (∀ u, Tag S t u 35 → S[q]? ≠ some 125) →
        (syntaxErrorBlk S X XTs D).map (·.code) = some "unexpected_reserved_word") ∧
      (NoName S X q → S[q]? ≠ some 123 → S[q]? ≠ some 91 → (∀ u, Tag S t u 35 → S[q]? ≠ some 125) →
        (syntaxErrorBlk S X XTs D).map (·.code) = some "expected_pattern") :=
  ⟨fun h h3 => (await_pattern hA hU hv hlt hq h3 (pattern_none hP (.inl h)) (.reserved h)).code (by simp) (by simp),
    fun h h1 h2 h3 => (await_pattern hA hU hv hlt hq h3 (pattern_none hP (.inr ⟨h, h1, h2⟩)) (.expected h h1 h2)).code
      (by simp) (by simp)⟩

/-! ## The end of the source text inside a block tag (block.eof-in-tag) -/

/-- What is wrong in the opening tag of a snippet block after `#snippet` (sec-snippet-block), with the
    position and the code: the white space, the name, the parameter list, or `}`. -/
inductive SnippetBad (S : Array Nat) (X : Ext) (ts : Bool) (i : Nat) : Nat → String → Prop
  | ws : ¬ WsAt S i → SnippetBad S X ts i i "expected_whitespace"
  | name {i₁ : Nat} {c : String} : i < i₁ → WsRun S i i₁ → IdentCode S X i₁ [] c → SnippetBad S X ts i i₁ c
  | params {i₁ q v : Nat} : i < i₁ → WsRun S i i₁ → Match grammar S X (.ref NT.Identifier) i₁ [] (some (q, [])) →
      i₁ < q → WsRun S q v → X .snippetParameters v = none →
      SnippetBad S X ts i v (extCode S X ts .snippetParameters v)
  | rest {i₁ q v e w : Nat} : i < i₁ → WsRun S i i₁ → Match grammar S X (.ref NT.Identifier) i₁ [] (some (q, [])) →
      i₁ < q → WsRun S q v → X .snippetParameters v = some e → WsRun S e w → S[w]? ≠ some 125 →
      SnippetBad S X ts i w "expected_token"

/-- The opening tag of a snippet block that is not read. -/
theorem snippet_opening (hA : Answers S X) (ho : Open S X D t κ) (ht : Tag S t u 35)
    (hl : litAt S false kSnippet u = true) (hb : SnippetBad S X XTs.isNone (u + kSnippet.length) pm c) :
    Rejected S X XTs D c pm := by
  obtain ⟨L, Γ, j₀, hx, -⟩ := ho
  have hle : u + kSnippet.length ≤ pm := by
    cases hb with
    | ws => exact Nat.le_refl _
    | name h1 _ _ => omega
    | params h1 _ _ h2 h3 _ => have := h3.1; omega
    | rest h1 _ _ h2 h3 h4 h5 _ => have := h3.1; have := h5.1; have := (hA.sound .snippetParameters _ _ h4).1; omega
  refine in_open_tag hA hx (.snippetKw r87) ht.brace ht.space hl hle fun s x hi => ?_
  cases hb with
  | ws h => exact .seqNo (x.jreqNo rfl h hi)
  | name h1 h2 h3 =>
    exact (J.seq (h₂ := true) (x.jreq h2 h1 (Nat.le_refl _)) (.seqNo (x.jident rfl hi (h3.env Γ)))).flag (by simp)
  | params h1 h2 h3 h4 h5 h6 =>
    have h7 := h5.1
    exact (J.seq (h₂ := true) (x.jreq h2 h1 (by omega)) (.seq (h₁ := false) (h₂ := true)
      (x.jidentOk hA (plain_some rfl h3 Γ) (by omega) (by omega)) (.seq (h₁ := false) (h₂ := true)
        (x.jws h5 (Nat.le_refl _)) (.seqNo (x.jext rfl rfl (by simp) h6 h5.2.2 hi))))).flag (by simp)
  | rest h1 h2 h3 h4 h5 h6 h7 h8 =>
    have h9 := h5.1
    have h10 := h7.1
    have h11 := (hA.sound .snippetParameters _ _ h6).1
    exact (J.seq (h₂ := true) (x.jreq h2 h1 (by omega)) (.seq (h₁ := false) (h₂ := true)
      (x.jidentOk hA (plain_some rfl h3 Γ) (by omega) (by omega)) (.seq (h₁ := false) (h₂ := true)
        (x.jws h5 (by omega)) (.seq (h₁ := false) (h₂ := true) (.ext h6)
          (x.jend h7 (Nat.le_refl _) h8 (fun _ => ⟨rfl, rfl, hi, rfl⟩)))))).flag (by simp)

theorem close_none (i : Nat) (h : ∀ m, i ≤ m → S[m]? ≠ some 41) :
    ∀ (n q d : Nat), i ≤ q → extCode.close S n q d = false := by
  intro n
  induction n with
  | zero => intro q d _; rfl
  | succ n ih =>
    intro q d hq
    unfold extCode.close
    have h41 : cpAt S q ≠ 41 := fun hc => h q hq ((cpAt_iff (by omega)).mp hc)
    simp only [ih _ _ (Nat.le_succ_of_le hq)]
    simp [h41]

/-- Where the `(` of the parameter list that begins at `v` is expected (sec-externalsnippetparameters
    steps 1 to 3): at `v`, or, when [TS] is true and a `<` is at `v`, after the `>` that closes the
    type parameters and white space. -/
inductive ParenAt (S : Array Nat) (ts : Bool) (v : Nat) : Nat → Prop
  | plain : S[v]? ≠ some 60 ∨ ts = false → ¬ WsAt S v → ParenAt S ts v v
  | typed {k w : Nat} : ts = true → S[v]? = some 60 → Brackets S (v + 1) [.angle] (.closed k) →
      WsRun S (k + 1) w → ParenAt S ts v w

/-- A parameter list that is missing or not closed at the end of the source text
    (sec-externalsnippetparameters steps 3 and 5): the code is `expected_token`. -/
theorem params_code {v w : Nat} {ts : Bool} (hw : ParenAt S ts v w)
    (h : S[w]? ≠ some 40 ∨ ∀ m, w < m → S[m]? ≠ some 41) :
    extCode S X ts .snippetParameters v = "expected_token" := by
  have key : ∀ k, WsRun S k w → (let k := skipWsFrom S S.size k
      if cpAt S k != 40 then "expected_token"
      else if extCode.close S S.size (k + 1) 1 then "js_parse_error" else "expected_token") = "expected_token" := by
    intro k hk
    simp only [skipWs_eq hk]
    by_cases h40 : S[w]? = some 40
    · have h := h.resolve_left (fun h => h h40)
      simp [cpAt_some h40, close_none (w + 1) h _ _ _ (Nat.le_refl _)]
    · have : cpAt S w ≠ 40 := fun hc => h40 ((cpAt_iff (by omega)).mp hc)
      simp [this]
  cases hw with
  | plain h60 hn =>
    have h1 : (ts && cpAt S v == 60) = false := by
      rcases h60 with h | h
      · have : cpAt S v ≠ 60 := fun hc => h ((cpAt_iff (by omega)).mp hc)
        simp [this]
      · simp [h]
    unfold extCode
    simp only [h1, Bool.false_eq_true, ite_false]
    exact key v ⟨Nat.le_refl _, fun _ h1 h2 => by omega, hn⟩
  | typed hts h60 hb hr =>
    subst hts
    unfold extCode
    simp only [cpAt_some h60, hb.scan (S.size + 1) (by omega), BracketEnd.result]
    exact key _ hr

/-- Type parameters of a snippet that are not closed (sec-externalsnippetparameters step 2): the code is
    that of bracket matching. -/
theorem typeParams_code {v : Nat} {o : BracketEnd} (h60 : S[v]? = some 60) (hb : Brackets S (v + 1) [.angle] o)
    (ho : o = .unclosed ∨ o = .inLiteral) : extCode S X true .snippetParameters v = o.code := by
  unfold extCode
  simp only [cpAt_some h60, hb.scan (S.size + 1) (by omega)]
  rcases ho with rfl | rfl <;> rfl

/-- The places inside a block tag at which the end of the source text is reached, with the code
    (block.eof-in-tag). The flag is false for the places outside a pattern that is not closed, and the missing
    part is that at the end. The flag is true for an unclosed `{` or `[` of the context of an each
    block or of a value of an await block, and for unclosed type parameters of a snippet. -/
inductive EofIn (S : Array Nat) (X : Ext) (D : DeclOracle) (ts : Bool) (t : Nat) : Bool → String → Prop
  /-- after `{#` -/
  | hash {κ : Kind} {u : Nat} : Open S X D t κ → Tag S t u 35 → S.size = u + 1 → EofIn S X D ts t false "expected_block_type"
  /-- after the keyword of an opening tag -/
  | keyword {κ : Kind} {u : Nat} {kw : List Nat} : Open S X D t κ → Tag S t u 35 → kw ∈ [kIf, kEach, kAwait, kKey, kSnippet] →
      litAt S false kw u = true → S.size = u + kw.length → EofIn S X D ts t false "expected_whitespace"
  /-- after the expression of `{#if` or `{#key` -/
  | expression {κ : Kind} {u : Nat} {kw : List Nat} : Open S X D t κ → Tag S t u 35 → kw = kIf ∨ kw = kKey →
      litAt S false kw u = true → ExprRead S X .expression (u + kw.length) S.size → EofIn S X D ts t false "expected_token"
  /-- after the expression of `{#await`, or in or after `then` or `catch` or its value -/
  | await {κ : Kind} {u i : Nat} {c : String} : Open S X D t κ → Tag S t u 35 → litAt S false kAwait u = true →
      ExprRead S X .expression (u + kAwait.length) i → AwaitBad S X ts i S.size c → EofIn S X D ts t false c
  /-- after the expression of `{#each`, or in or after its context, index or key -/
  | each {κ : Kind} {u i : Nat} {c : String} : Open S X D t κ → Tag S t u 35 → litAt S false kEach u = true →
      ExprRead S X .eachBlockExpression (u + kEach.length) i → EachBad S X ts i S.size c → EofIn S X D ts t false c
  /-- after the name of a snippet, in its parameter list or after it -/
  | snippet {κ : Kind} {u i₁ q v : Nat} : Open S X D t κ → Tag S t u 35 → litAt S false kSnippet u = true →
      u + 8 < i₁ → WsRun S (u + 8) i₁ → Match grammar S X (.ref NT.Identifier) i₁ [] (some (q, [])) → i₁ < q →
      WsRun S q v → ((X .snippetParameters v = none ∧ ∃ w, ParenAt S ts v w ∧ (S[w]? ≠ some 40 ∨ ∀ m, w < m → S[m]? ≠ some 41)) ∨
        ∃ e, X .snippetParameters v = some e ∧ WsRun S e S.size) → EofIn S X D ts t false "expected_token"
  /-- in a clause keyword that the block allows, after `{:` -/
  | clause {L : Level} {u : Nat} {kw : List Nat} : OpenAt S X D t L → Tag S t u 58 → kw ∈ clauseKws L →
      litAt S false kw u = false → u + litFailAt S kw false u = S.size → EofIn S X D ts t false "expected_token"
  /-- after `{:else` -/
  | elseEnd {L : Level} {u : Nat} : OpenAt S X D t L → L = .ifMain ∨ L = .eachMain → Tag S t u 58 →
      litAt S false kElse u = true → WsRun S (u + 5) S.size → EofIn S X D ts t false "expected_token"
  /-- after `{:else i` -/
  | elseI {u w : Nat} : OpenAt S X D t .ifMain → Tag S t u 58 → litAt S false kElse u = true → WsRun S (u + 5) w →
      u + 5 < w → S[w]? = some 105 → S.size = w + 1 → EofIn S X D ts t false "expected_token"
  /-- after `{:else if` -/
  | elseIf {u w : Nat} : OpenAt S X D t .ifMain → Tag S t u 58 → litAt S false kElse u = true → WsRun S (u + 5) w →
      u + 5 < w → litAt S false [105, 102] w = true → S.size = w + 2 → EofIn S X D ts t false "expected_whitespace"
  /-- after the expression of `{:else if` -/
  | elseIfExpr {u w : Nat} : OpenAt S X D t .ifMain → Tag S t u 58 → litAt S false kElse u = true →
      WsRun S (u + 5) w → u + 5 < w → litAt S false [105, 102] w = true → ExprRead S X .expression (w + 2) S.size →
      EofIn S X D ts t false "expected_token"
  /-- after `{:then` or its value -/
  | thenTag {L : Level} {u : Nat} {c : String} : OpenAt S X D t L → L = .awaitBoth ∨ L = .awaitThen → Tag S t u 58 →
      litAt S false kThen u = true → ClauseBad S X ts (u + 5) S.size c → EofIn S X D ts t false c
  /-- after `{:catch` or its value -/
  | catchTag {L : Level} {u : Nat} {c : String} : OpenAt S X D t L → L = .awaitBoth ∨ L = .awaitCatch → Tag S t u 58 →
      litAt S false kCatch u = true → ClauseBad S X ts (u + 6) S.size c → EofIn S X D ts t false c
  /-- after `{/`, in the name or after it -/
  | close {κ : Kind} {u : Nat} : Open S X D t κ → κ.isBlock = true → Tag S t u 47 →
      CloseBad S u (closerOf κ).2 S.size → EofIn S X D ts t false "expected_token"
  /-- in an unclosed bracket of the context of an each block -/
  | contextPattern {κ : Kind} {u i q : Nat} {o : BracketEnd} : Open S X D t κ → Tag S t u 35 → litAt S false kEach u = true →
      ExprRead S X .eachBlockExpression (u + 5) i → litAt S false [97, 115] i = true → i + 2 < q → WsRun S (i + 2) q →
      X .pattern q = none → BracketAt S q o → o = .unclosed ∨ o = .inLiteral → EofIn S X D ts t true o.code
  /-- in an unclosed bracket of the value of `then` or `catch` -/
  | valuePattern {p q : Nat} {o : BracketEnd} : ValuePlace S X D t p → p < q → WsRun S p q →
      X .pattern q = none → BracketAt S q o → o = .unclosed ∨ o = .inLiteral → EofIn S X D ts t true o.code

  /-- in the unclosed type parameters of a snippet, when [TS] is true -/
  | typeParams {κ : Kind} {u i₁ q v : Nat} {o : BracketEnd} : Open S X D t κ → Tag S t u 35 → litAt S false kSnippet u = true →
      u + 8 < i₁ → WsRun S (u + 8) i₁ → Match grammar S X (.ref NT.Identifier) i₁ [] (some (q, [])) → i₁ < q →
      WsRun S q v → ts = true → X .snippetParameters v = none → S[v]? = some 60 → Brackets S (v + 1) [.angle] o →
      o = .unclosed ∨ o = .inLiteral → EofIn S X D ts t true o.code

theorem litAt_end (cs : List Nat) (hne : cs ≠ []) : litAt S false cs S.size = false := by
  cases cs with
  | nil => exact absurd rfl hne
  | cons d cs => exact litAt_head (by simp)

theorem not_ws_end : ¬ WsAt S S.size := by
  rintro ⟨d, hd, -⟩; simp at hd

/-- **block.eof-in-tag**: when the end of the source text is reached inside a block tag (`EofIn`), the
    source text is rejected with the code of the missing part. -/
theorem eof_in_tag (hA : Answers S X) (hU : Unicode S X) {b : Bool} (h : EofIn S X D XTs.isNone t b c) :
    ∃ pm, Rejected S X XTs D c pm := by
  have hend : ∀ d, S[S.size]? ≠ some d := fun d h => by simp at h
  cases h with
  | @hash κ u ho ht hs =>
    obtain ⟨L, Γ, j₀, hx, -⟩ := ho
    obtain ⟨pm, -, h⟩ := unknown_block (XTs := XTs) hA hx ht.brace ht.space ht.marker (by
      rw [List.any_eq_false]
      intro w hw
      rw [← hs]
      simp only [blockNames, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl <;>
        (rw [hasAt_litAt _ (by decide), litAt_end _ (by decide)]; simp))
    exact ⟨pm, h⟩
  | keyword ho ht hkw hl hs =>
    have hw := hs ▸ not_ws_end (S := S)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkw
    rcases hkw with rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, expression_unreadable hA ho ht .ifTag hl (.ws hw)⟩
    · exact ⟨_, expression_unreadable hA ho ht .each hl (.ws hw)⟩
    · exact ⟨_, expression_unreadable hA ho ht .await hl (.ws hw)⟩
    · exact ⟨_, expression_unreadable hA ho ht .key hl (.ws hw)⟩
    · exact ⟨_, snippet_opening hA ho ht hl (.ws hw)⟩
  | expression ho ht hkw hl he => exact ⟨_, expression_extra hA ho ht hkw hl he (hend _)⟩
  | await ho ht hl he hb => exact ⟨_, await_opening hA ho ht hl he hb⟩
  | each ho ht hl he hb => exact ⟨_, each_opening hA ho ht hl he hb⟩
  | snippet ho ht hl h1 h2 h3 h4 h5 h6 =>
    rcases h6 with ⟨h6, w, h7, h8⟩ | ⟨e, h6, h7⟩
    · have := snippet_opening (XTs := XTs) hA ho ht hl (.params h1 h2 h3 h4 h5 h6)
      rw [params_code h7 h8] at this
      exact ⟨_, this⟩
    · exact ⟨_, snippet_opening hA ho ht hl (.rest h1 h2 h3 h4 h5 h6 h7 (hend _))⟩
  | clause ho ht hkw hl hp =>
    obtain ⟨Γ, j₀, hx⟩ := ho
    exact ⟨_, eof_clause_kw hA hx hkw ht.brace ht.space ht.marker hl hp⟩
  | elseEnd ho hL ht hl hw =>
    obtain ⟨Γ, j₀, hx⟩ := ho
    exact ⟨_, eof_else hA hx hL ht.brace ht.space hl hw⟩
  | elseI ho ht hl hw hlt hi hs =>
    obtain ⟨Γ, j₀, hx⟩ := ho
    exact ⟨_, eof_else_i hA hx ht.brace ht.space hl hw hlt hi hs⟩
  | elseIf ho ht hl hw hlt hl2 hs =>
    exact ⟨_, elseif_expression hA ho ht hl hw hlt hl2 (.inr (Nat.le_of_eq hs)) (.inl (.ws (hs ▸ not_ws_end)))⟩
  | elseIfExpr ho ht hl hw hlt hl2 he =>
    refine ⟨_, elseif_expression hA ho ht hl hw hlt hl2 (.inl ?_) (.inr ⟨rfl, he, hend _⟩)⟩
    obtain ⟨i₁, i₂, h1, h2, -⟩ := he.read
    exact h2.2.1 _ (Nat.le_refl _) h1
  | thenTag ho hL ht hl hb =>
    obtain ⟨Γ, j₀, hx⟩ := ho
    exact ⟨_, then_tag hA hx hL ht.brace ht.space hl hb⟩
  | catchTag ho hL ht hl hb =>
    obtain ⟨Γ, j₀, hx⟩ := ho
    exact ⟨_, catch_tag hA hx hL ht.brace ht.space hl hb⟩
  | close ho hk ht hb =>
    rename_i κ u
    -- the text ends in the name or after it, so `/` or `*` does not follow
    have h47 : ∀ d, d = 47 ∨ d = 42 → S[u + 1]? ≠ some d := by
      intro d hd h
      have hsz := (Array.getElem?_eq_some_iff.mp h).1
      obtain ⟨c1, cs, hcs, hc1⟩ : ∃ c1 cs, (closerOf κ).2 = 47 :: c1 :: cs ∧ 97 ≤ c1 := by
        cases κ <;> first | exact ⟨_, _, rfl, by omega⟩ | cases hk
      generalize hsize : S.size = q at hb hsz
      cases hb with
      | name hl =>
        have h1 := litK_diff hl (m := 1) (by rw [hcs]; simp) (by
          simp only [hcs, List.getElem_cons_succ, List.getElem_cons_zero]
          rw [h]; simp only [ne_eq, Option.some.injEq]; omega) []
        simp only [litK, inStyle, List.any_nil, Bool.false_eq_true, ite_false] at h1
        omega
      | rest hl _ _ =>
        rw [hcs] at hl
        have := (litAt_cons.mp (litAt_cons.mp hl).2).1
        rw [h] at this; cases this; omega
    exact ⟨_, close_mismatch hA ho hk ht (h47 _ (.inl rfl)) (h47 _ (.inr rfl)) hb⟩
  | contextPattern ho ht hl he has hlt hq hp hb _ =>
    exact ⟨_, each_pattern hA hU ho ht hl he has hlt hq hp hb.pattern⟩
  | valuePattern hv hlt hq hp hb _ =>
    refine ⟨_, await_pattern hA hU hv hlt hq (fun _ _ => ?_) hp hb.pattern⟩
    obtain ⟨d, hd, hd', -⟩ := hb.read
    rw [hd]; rcases hd' with rfl | rfl <;> simp
  | typeParams ho ht hl h1 h2 h3 h4 h5 hts h6 h60 hb hc =>
    have := snippet_opening (XTs := XTs) hA ho ht hl (.params h1 h2 h3 h4 h5 h6)
    rw [hts, typeParams_code h60 hb hc] at this
    exact ⟨_, this⟩

/-- **block.eof-in-tag**: inside an unclosed bracket, the code is `unterminated_string_constant` when the
    source text ends in a string or template literal, and otherwise `unexpected_eof`. -/
theorem EofIn.eof {ts : Bool} (h : EofIn S X D ts t true c) :
    c = "unexpected_eof" ∨ c = "unterminated_string_constant" := by
  cases h with
  | contextPattern _ _ _ _ _ _ _ _ _ h => rcases h with rfl | rfl <;> simp [BracketEnd.code]
  | valuePattern _ _ _ _ _ h => rcases h with rfl | rfl <;> simp [BracketEnd.code]
  | typeParams _ _ _ _ _ _ _ _ _ _ _ _ h => rcases h with rfl | rfl <;> simp [BracketEnd.code]

/-- The code of `@Pattern` at the end of the source text is not one of the bracket codes. -/
theorem extCode_end {ts : Bool} : extCode S X ts .pattern S.size ≠ "unexpected_eof" ∧
    extCode S X ts .pattern S.size ≠ "unterminated_string_constant" := by
  have hc : cpAt S S.size = 0x110000 := by simp [cpAt]
  unfold extCode
  simp only [hc]
  split
  · split
    · split <;> simp
    · simp
  · simp

/-- **block.eof-in-tag**: outside an unclosed `{` or `[` of a pattern and unclosed type parameters, the code at the end of the source
    text inside a block tag is neither `unexpected_eof` nor `unterminated_string_constant`. -/
theorem EofIn.not_eof {ts : Bool} (h : EofIn S X D ts t false c) :
    c ≠ "unexpected_eof" ∧ c ≠ "unterminated_string_constant" := by
  have hv : ∀ {i c}, ValueBad S X ts i S.size c → c ≠ "unexpected_eof" ∧ c ≠ "unterminated_string_constant" := by
    intro i c h
    generalize hs : S.size = q at h
    cases h with
    | ws => simp
    | pattern => subst hs; exact extCode_end
  have hcl : ∀ {i c}, ClauseBad S X ts i S.size c → c ≠ "unexpected_eof" ∧ c ≠ "unterminated_string_constant" := by
    intro i c h
    cases h with
    | value _ h => exact hv h
    | extra => simp
  cases h with
  | await _ _ _ _ h =>
    generalize hs : S.size = q at h
    cases h with
    | extra => simp
    | value _ _ _ h => subst hs; exact hv h
    | rest => simp
  | each _ _ _ _ h =>
    generalize hs : S.size = q at h
    cases h with
    | context _ h => subst hs; exact hv h
    | index _ _ _ _ h => cases h <;> simp
    | _ => simp
  | thenTag _ _ _ _ h => exact hcl h
  | catchTag _ _ _ _ h => exact hcl h
  | _ => simp

end SvelteSyntax.Pkg09ControlFlow01
