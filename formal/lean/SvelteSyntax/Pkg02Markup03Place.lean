/-
  Annex D.4 (SvelteSyntax), work package 02-markup-03: texts (sec-text-syntax), comments
  (sec-comments-syntax) and expression tags (sec-expression-tag-syntax): what the nodes of the abstract
  syntax of a component are in the source text, and which source text is read as such a node.
-/
import SvelteSyntax.Pkg02Markup03Close

namespace SvelteSyntax.Pkg02Markup03

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Build
open SvelteSyntax.Pkg02Markup02 (inv_ref inv_seq inv_choice inv_seq_some inv_not lit_some lit1_some ref_some Tree Occurs
  fragmentsOf Mode modeIn TextPlace tableOk Legacy digitsOf)
open SvelteSyntax.Pkg02Markup01 (ReservedStart hasAt_eq)
open SvelteSyntax.Errors (hasAt)
open SvelteSyntax.Pkg00Front01 (WsRun WsAt)
open SvelteSyntax.Pkg09ControlFlow01 (r0 r14 r16 r17 r18 r19 r21 r25 r65 r86 r117 r118 r126)

variable {S : Array Nat} {X : Ext} {C : Ctx} {root : PNode} {c : Component}

/-! ## Where a node begins -/

/-- A node that is not directly in a raw text element or a `textarea` is constructed from a match of its
    production. -/
theorem fragment_case {cs : Forest} (H : Source C X c root cs) {md : Mode} {n : Node} (h : Occurs c md n) :
    md = .fragment → ∃ i j, NodeCase C X root i j n := by
  have top : ∀ {n}, n ∈ (cs.filter fun t => t.label == .nt NT.Node).map (nodeD C) → ∃ i j, NodeCase C X root i j n := by
    intro n hn
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hn
    obtain ⟨h1, h2⟩ := List.mem_filter.mp ht
    exact ⟨_, _, item_case H h1 (by simpa using h2)⟩
  cases h with
  | template h => intro _; rw [H.fragment] at h; exact top (List.mem_filter.mp h).1
  | options h => intro _; exact top (H.options _ h)
  | @inside _ p l _ hp hl hn =>
    intro hm
    rcases occurs_sourced H hp with ⟨i, j, hc⟩ | ⟨h, -⟩
    · cases hc with
      | text => cases hl
      | comment => cases hl
      | expressionTag => cases hl
      | tag _ h => rw [h] at hl; cases hl
      | block _ _ _ _ _ _ h =>
        obtain ⟨a, b, h, -⟩ := h l hl
        exact listed_case H.good H.ok h hn
      | other _ _ _ h =>
        cases List.mem_singleton.mp hl
        rcases h with h | ⟨a, t, w, g, h, -⟩
        · rw [h] at hn; cases hn
        · exact listed_case H.good H.ok h hn
      | @regular e w m h1 _ h3 h =>
        cases List.mem_singleton.mp hl
        cases h with
        | self _ _ _ h => rw [h] at hn; cases hn
        | void _ _ _ h => rw [h] at hn; cases hn
        | raw a =>
          exfalso
          rw [← isRaw_name, ← h3.name] at a
          have : Pkg02Markup02.isRawText e = true := by
            simp only [Pkg02Markup02.isRawText, h1, a]; rfl
          simp only [modeIn, this, ite_true] at hm; cases hm
        | area a =>
          exfalso
          have hname : e.name = "textarea" := by rw [h3.name, a]; decide +kernel
          have h4 : Pkg02Markup02.isRawText e = false := by simp [Pkg02Markup02.isRawText, hname]
          have h5 : Pkg02Markup02.isTextarea e = true := by simp only [Pkg02Markup02.isTextarea, h1, hname]; rfl
          simp only [modeIn, h4, h5, ite_true, Bool.false_eq_true, ite_false] at hm
          split at hm <;> cases hm
        | content _ _ h => exact listed_case H.good H.ok h hn
    · rw [h] at hl; cases hl

/-- **text.syntax.delimiters** (`<` and `{`): among the nodes of the fragments of a component, one that
    begins with `<` is a comment or an element, and one that begins with `{` is a block, a special tag
    or an expression tag; no text begins with or contains `<` or `{`, and a text extends up to the next
    of them, so that `>` and `}` are part of it. -/
theorem delimiters (h : construct C X = some c) {n : Node} (ho : Occurs c .fragment n) :
    (C.S[(nodeSpan n).start]? = some 60 → (∃ d, n = .comment d) ∨ ∃ e, n = .element e) ∧
    (C.S[(nodeSpan n).start]? = some 123 → (∀ t, n ≠ .text t) ∧ (∀ d, n ≠ .comment d) ∧ ∀ e, n ≠ .element e) ∧
    ∀ t, n = .text t → TextPlace C.S t.span.start t.span.stop ∧ t.raw = C.str t.span.start t.span.stop := by
  obtain ⟨root, cs, H⟩ := construct_source h
  obtain ⟨i, j, hc⟩ := fragment_case H ho rfl
  have hs := case_span hc
  rw [hs]
  simp only
  refine ⟨fun h1 => ?_, fun h1 => ?_, ?_⟩
  · cases hc with
    | text h => exact absurd h1 (text_start h).1
    | comment => exact .inl ⟨_, rfl⟩
    | expressionTag h => rw [expression_start h] at h1; cases h1
    | regular => exact .inr ⟨_, rfl⟩
    | other => exact .inr ⟨_, rfl⟩
    | tag _ _ h => rw [h] at h1; cases h1
    | block _ h => rw [h] at h1; cases h1
  · cases hc with
    | text h => exact absurd h1 (text_start h).2
    | comment h => rw [(Pkg09ControlFlow01.litAt_cons.mp (comment_start h)).1] at h1; cases h1
    | expressionTag h => exact ⟨by simp, by simp, by simp⟩
    | regular _ _ h => rw [h.tag.lt] at h1; cases h1
    | other _ _ h => rw [h.lt] at h1; cases h1
    | tag _ _ _ h2 h3 h4 _ => exact ⟨h2, h3, h4⟩
    | block _ _ h2 h3 h4 _ => exact ⟨h2, h3, h4⟩
  · rintro t rfl
    have := ((Pkg02Markup02.construct_good h).1 _ _ ho).1 t rfl
    exact ⟨this.2.2 rfl, this.1⟩

/-- **text.syntax.delimiters** (`&#60;`, `&#123;`): a `<` or `{` that is written as a decimal character
    reference in a text is in its value. -/
theorem delimiter_reference (h : construct C X = some c) {t : Text} (ho : Occurs c .fragment (.text t)) {pre post : List Nat}
    {n : Nat} (hn : n = 60 ∨ n = 123) (hp : 38 ∉ pre)
    (ht : C.cps t.span.start t.span.stop = pre ++ 38 :: 35 :: (digitsOf 10 n ++ 59 :: post)) :
    t.data = cpsToString (pre ++ n :: decodeCharRefs C.refs false post) := by
  rw [(Pkg02Markup02.text_decoded h ho).2, ht, Pkg02Markup02.decode_append _ _ _ _ hp,
    (Pkg02Markup02.decode_number C.refs false post (n := n) (by omega) (by omega) (by omega) (.inr (by omega))).1]

/-- **text.syntax.delimiters** (`&lt;`): the same for a named character reference that ends with `;`. -/
theorem delimiter_named (h : construct C X = some c) (htab : tableOk C.refs = true) {name : List Nat}
    (hr : (name, [60]) ∈ C.refs) (hs : ¬ Legacy name) {t : Text} (ho : Occurs c .fragment (.text t)) {pre post : List Nat}
    (hp : 38 ∉ pre) (ht : C.cps t.span.start t.span.stop = pre ++ 38 :: (name ++ post)) :
    t.data = cpsToString (pre ++ 60 :: decodeCharRefs C.refs false post) := by
  rw [(Pkg02Markup02.text_decoded h ho).2, ht, Pkg02Markup02.decode_append _ _ _ _ hp,
    Pkg02Markup02.decode_named htab hr hs]
  rfl

/-! ## Comments -/

/-- **markup.comment.syntax**: every comment of a component begins with `<!--` and ends with the first
    `-->` at or after the code point that follows it, at `k`; its data is the text between them, whatever it contains. -/
theorem comment_node (h : construct C X = some c) {md : Mode} {d : Comment} (ho : Occurs c md (.comment d)) :
    ∃ k, hasAt C.S d.span.start "<!--" = true ∧ d.span.start + 4 ≤ k ∧ hasAt C.S k "-->" = true ∧
      (∀ m, d.span.start + 4 ≤ m → m < k → hasAt C.S m "-->" = false) ∧
      d.span.stop = k + 3 ∧ d.data = C.str (d.span.start + 4) k := by
  obtain ⟨root, cs, H⟩ := construct_source h
  rcases occurs_sourced H ho with ⟨i, j, hc⟩ | ⟨-, -, hc⟩
  · cases hc with
    | comment hm =>
      obtain ⟨e, Γ, Γ', hb, hx⟩ := hm
      obtain ⟨h1, k, h2, h3, h4, h5⟩ := (Pkg02Markup01.comment_iff i Γ _).mp (MatchT.ref hb hx).toMatch
      cases h5
      exact ⟨k, h1, h2, h3, h4, rfl, rfl⟩
    | tag _ _ _ _ h => exact absurd rfl (h d)
    | block _ _ _ h => exact absurd rfl (h d)
  · exact absurd rfl (hc d)

/-- `Text` does not match at `<` or `{`. -/
theorem no_text {i : Nat} (h : S[i]? = some 60 ∨ S[i]? = some 123) (Γ : Env) : Match grammar S X (.ref 17) i Γ none := by
  refine .ref (r := none) r17 (.plus (.seqFail ?_))
  have hm : Match grammar S X (.cls true [(60, 60), (123, 123)]) i Γ _ := .cls
  have : clsStep S true [(60, 60), (123, 123)] i = none := by
    rcases h with h | h <;> simp [clsStep, h, inRanges]
  rw [this] at hm; exact hm

/-- **markup.comment.syntax** (acceptance): wherever a node is read, `<!--` followed by any text up to
    the first `-->` is a comment; in particular `<!---->` is one, with empty data. -/
theorem comment_accepted {i k : Nat} (h1 : hasAt S i "<!--" = true) (h2 : i + 4 ≤ k) (h3 : hasAt S k "-->" = true)
    (h4 : ∀ m, i + 4 ≤ m → m < k → hasAt S m "-->" = false) (Γ : Env) :
    Match grammar S X (.ref NT.Node) i Γ (some (k + 3, Γ)) := by
  have hl : S[i]? = some 60 := by
    rw [hasAt_eq] at h1
    exact (Pkg09ControlFlow01.litAt_cons.mp h1).1
  exact .ref (r := some (k + 3, Γ)) r16 (.choiceNext (no_text (.inl hl) Γ)
    (.choiceOk ((Pkg02Markup01.comment_iff i Γ _).mpr ⟨h1, k, h2, h3, h4, rfl⟩)))

/-- **text.syntax.delimiters** (acceptance): wherever a node is read, a longest run of code points other
    than `<` and `{` is a text, also with `>` and `}`. -/
theorem text_accepted {i j : Nat} (h : TextPlace S i j) (Γ : Env) :
    Match grammar S X (.ref NT.Node) i Γ (some (j, Γ)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have step : ∀ k, i ≤ k → k < j → Match grammar S X (.cls true [(60, 60), (123, 123)]) k Γ (some (k + 1, Γ)) := by
    intro k h4 h5
    obtain ⟨d, hd, h6, h7⟩ := h2 k h4 h5
    have hm : Match grammar S X (.cls true [(60, 60), (123, 123)]) k Γ _ := .cls
    have : clsStep S true [(60, 60), (123, 123)] k = some (k + 1) := by
      simp [clsStep, hd, inRanges]; omega
    rw [this] at hm; exact hm
  have star : ∀ n k, i ≤ k → k + n = j → Match grammar S X (.star (.cls true [(60, 60), (123, 123)])) k Γ (some (j, Γ)) := by
    intro n
    induction n with
    | zero =>
      intro k _ hk
      obtain rfl : k = j := hk
      refine .starDone ?_
      have hm : Match grammar S X (.cls true [(60, 60), (123, 123)]) k Γ _ := .cls
      have : clsStep S true [(60, 60), (123, 123)] k = none := by
        cases hc : S[k]? with
        | none => simp [clsStep, hc]
        | some d => rcases h3 d hc with rfl | rfl <;> simp [clsStep, hc, inRanges]
      rw [this] at hm; exact hm
    | succ n ih =>
      intro k h4 h5
      exact .starStep (step k h4 (by omega)) (ih (k + 1) (by omega) (by omega))
  exact .ref (r := some (j, Γ)) r16 (.choiceOk (.ref (r := some (j, Γ)) r17
    (.plus (.seqOk (step i (Nat.le_refl _) h1) (star (j - (i + 1)) (i + 1) (by omega) (by omega))))))

/-! ## Expression tags -/

theorem ws_unique {i a b : Nat} (h1 : WsRun S i a) (h2 : WsRun S i b) : a = b := by
  have key : ∀ {a b}, WsRun S i a → WsRun S i b → ¬ a < b := fun h1 h2 hl => h1.2.2 (h2.2.1 _ h1.1 hl)
  have := key h1 h2
  have := key h2 h1
  omega

/-- A production that begins with `{`, white space and the code point `d`. -/
def second (d : Nat) : Expr → Bool
  | .seq (.lit [123] false) (.seq (.ref 0) (.seq (.lit (c :: _) false) _)) => c == d
  | _ => false

theorem second_check : (([66, 71, 79, 77, 87].all fun n => second 35 (grammar.rules[n]?.getD .any)) &&
    ([90, 89, 91, 93].all fun n => second 64 (grammar.rules[n]?.getD .any))) = true := by decide +kernel

theorem second_sound {d : Nat} {e : Expr} (he : second d e = true) {i a : Nat} (hw : WsRun S (i + 1) a) {Γ j Γ' ts}
    (h : MatchT grammar S X e i Γ (some (j, Γ', ts))) : S[a]? = some d := by
  unfold second at he
  split at he
  · obtain ⟨_, _, _, _, h1, h2, -⟩ := inv_seq_some h
    obtain ⟨-, rfl, -⟩ := lit1_some h1
    obtain ⟨_, _, _, _, h3, h4, -⟩ := inv_seq_some h2
    obtain ⟨_, _, _, _, h5, -, -⟩ := inv_seq_some h4
    cases ws_unique hw (Pkg09ControlFlow01.ws_some h3.toMatch).1
    rw [← beq_iff_eq.mp he]
    exact (Pkg09ControlFlow01.litAt_cons.mp (lit_some h5).1).1
  · cases he

/-- **markup.expression-tag.syntax** (acceptance): wherever a node is read, `{`, white space, any
    ECMAScript expression, white space and `}` is an expression tag with that expression. The expression
    is any answer of `@Expression` at `a`, with the comments and the sequence expressions that the
    ECMAScript grammar allows there; it does not begin like a block or a special tag
    (`ReservedStart`, markup.expression-tag.reserved-start), and the text is not a declaration tag. -/
theorem expressionTag_accepted (hX : ExtSound External.mayBeEmpty S X) {i a b z : Nat} (hi : S[i]? = some 123)
    (hw : WsRun S (i + 1) a) (hr : ¬ ReservedStart S a) (he : X .expression a = some b) (hw' : WsRun S b z)
    (hz : S[z]? = some 125) (hd : ∀ b' z', X .lexicalDeclaration a = some b' → WsRun S b' z' → S[z']? ≠ some 125) (Γ : Env) :
    MatchT grammar S X (.ref NT.Node) i Γ
      (some (z + 1, Γ, [.node NT.Node i (z + 1) [.node NT.ExpressionTag i (z + 1) [.ext .expression a b]]])) := by
  have hlt : i ≤ S.size := by have := (Array.getElem?_eq_some_iff.mp hi).1; omega
  have toT : ∀ {e i Γ}, Match grammar S X e i Γ none → MatchT grammar S X e i Γ none := by
    intro e i Γ h
    obtain ⟨r', h, hr⟩ := h.toMatchT
    cases r' with
    | none => exact h
    | some _ => cases hr
  have h1 : Match grammar S X (.ref 17) i Γ none := no_text (.inr hi) Γ
  have h2 : Match grammar S X (.ref 18) i Γ none :=
    Pkg02Markup01.fails_of_text hX (Pkg02Markup01.text_one hi) 40 (by decide +kernel) Γ
  have h3 : Match grammar S X (.ref 21) i Γ none :=
    Pkg02Markup01.fails_of_text hX (Pkg02Markup01.text_one hi) 40 (by decide +kernel) Γ
  -- no block and no special tag
  have fails : ∀ {n : Nat} {e : Expr} {ks : List Nat}, grammar.rules[n]? = some e → refsOf e = some ks →
      (∀ k ∈ ks, ∀ j us, ¬ Matched S X k i j us) → MatchT grammar S X (.ref n) i Γ none := by
    intro n e ks hb hk hno
    obtain ⟨r, h, -⟩ := Match.total grammar_wellFormed hX (n := n) (Array.getElem?_eq_some_iff.mp hb).1 hlt Γ
    obtain ⟨r', h, -⟩ := h.toMatchT
    cases r' with
    | none => exact h
    | some p =>
      exfalso
      obtain ⟨p1, p2, p3⟩ := p
      obtain ⟨b, r', hb', hm, hr'⟩ := inv_ref h
      rw [hb] at hb'; cases hb'
      cases r' with
      | none => cases hr'
      | some q =>
        obtain ⟨q1, q2, q3⟩ := q
        obtain ⟨k, us, hk', rfl⟩ := refs_some (C := ⟨S, false, [], fun _ => []⟩) hk hm
        have := matched_tree hm _ (List.mem_singleton.mpr rfl)
        cases this with | node hm _ => exact hno k hk' _ _ hm
  have hc := second_check
  simp only [Bool.and_eq_true] at hc
  have h4 : MatchT grammar S X (.ref 65) i Γ none := fails r65 node_refs.2.2.1 fun k hk j us hm => by
    obtain ⟨e, Δ, Δ', hb, hx⟩ := hm
    have := List.all_eq_true.mp hc.1 k hk
    rw [hb, Option.getD_some] at this
    exact hr (.inl (second_sound this hw hx))
  have h5 : MatchT grammar S X (.ref 86) i Γ none := fails r86 node_refs.2.2.2 fun k hk j us hm => by
    obtain ⟨e, Δ, Δ', hb, hx⟩ := hm
    by_cases h92 : k = 92
    · rw [h92] at hb
      have hb := Option.some.inj (Pkg09ControlFlow01.r92.symm.trans hb)
      subst hb
      obtain ⟨_, _, _, _, g1, g2, -⟩ := inv_seq_some hx
      obtain ⟨-, rfl, -⟩ := lit1_some g1
      obtain ⟨_, _, _, _, g3, g4, -⟩ := inv_seq_some g2
      cases ws_unique hw (Pkg09ControlFlow01.ws_some g3.toMatch).1
      obtain ⟨_, _, _, _, g5, g6, -⟩ := inv_seq_some g4
      obtain ⟨_, _, _, _, g7, g8, -⟩ := inv_seq_some g6
      exact hd _ _ (ext_answer g5) (Pkg09ControlFlow01.ws_some g7.toMatch).1 (lit1_some g8).1
    · have hk' : k ∈ [90, 89, 91, 93] := by simp at hk ⊢; omega
      have := List.all_eq_true.mp hc.2 k hk'
      rw [hb, Option.getD_some] at this
      exact hr (.inr (.inr (.inl (second_sound this hw hx))))
  have h6 : MatchT grammar S X (.ref 20) a Γ none := by
    have hla : a ≤ S.size := by
      rcases Nat.lt_or_ge (i + 1) a with h | h
      · obtain ⟨d, hd, -⟩ := hw.2.1 (a - 1) (by omega) (by omega)
        have := (Array.getElem?_eq_some_iff.mp hd).1; omega
      · have := hw.1; have := (Array.getElem?_eq_some_iff.mp hi).1; omega
    obtain ⟨r, h, -⟩ := Match.total grammar_wellFormed hX (n := 20)
      (Array.getElem?_eq_some_iff.mp Pkg09ControlFlow01.r20).1 hla Γ
    obtain ⟨r', h, -⟩ := h.toMatchT
    cases r' with
    | none => exact h
    | some p =>
      exfalso
      obtain ⟨b, r', hb, hm, hr'⟩ := inv_ref h
      rw [Pkg09ControlFlow01.r20] at hb; cases hb
      cases r' with
      | none => cases hr'
      | some q =>
        apply hr
        rcases inv_choice hm with ⟨q, g, -⟩ | ⟨-, hm⟩
        · exact .inl (lit1_some g).1
        rcases inv_choice hm with ⟨q, g, -⟩ | ⟨-, hm⟩
        · exact .inr (.inl (lit1_some g).1)
        rcases inv_choice hm with ⟨q, g, -⟩ | ⟨-, hm⟩
        · exact .inr (.inr (.inl (lit1_some g).1))
        obtain ⟨_, _, _, _, g1, g2, -⟩ := inv_seq_some hm
        obtain ⟨g1', rfl, -⟩ := lit1_some g1
        obtain ⟨r₁, g3, g4⟩ := inv_not g2
        cases r₁ with
        | some _ => cases g4
        | none =>
          rcases inv_choice g3 with ⟨_, _, g⟩ | ⟨g5, g6⟩
          · cases g
          · refine .inr (.inr (.inr ⟨g1', fun g => ?_, fun g => ?_⟩))
            · cases g5.det (lit1_ok g _)
            · cases g6.det (lit1_ok g _)
  have ws : ∀ {i j : Nat} (Γ : Env), WsRun S i j → MatchT grammar S X (.ref 0) i Γ (some (j, Γ, [])) := by
    intro i j Γ h
    obtain ⟨r', h1, h2⟩ := (Pkg02Markup01.match_ws (X := X) h Γ).toMatchT
    cases r' with
    | none => cases h2
    | some p =>
      obtain ⟨p1, p2, p3⟩ := p
      cases h2
      rw [(Pkg02Markup02.ws_some h1).1] at h1; exact h1
  have hext : MatchT grammar S X (.ext .expression) a Γ (some (b, Γ, [.ext .expression a b])) := by
    have hm : MatchT grammar S X (.ext .expression) a Γ _ := .ext
    rw [he] at hm; exact hm
  have hbody : MatchT grammar S X rule19 i Γ (some (z + 1, Γ, [.ext .expression a b])) :=
    .seqOk (lit1_ok hi Γ) (.seqOk (ws Γ hw) (.seqOk (.not h6) (.seqOk hext (.seqOk (ws Γ hw') (lit1_ok hz Γ)))))
  have htag := MatchT.ref (g := grammar) (n := 19) r19 hbody
  have hnode := MatchT.ref (g := grammar) (n := 16) r16
    (.choiceNext (toT h1) (.choiceNext (toT h2) (.choiceNext (toT h3) (.choiceNext h4 (.choiceNext h5 htag)))))
  have v16 : ∀ i j ts, grammar.node 16 i j ts = [.node 16 i j ts] := fun i j ts => by
    simp [Grammar.node, show grammar.hidden 16 = false by decide +kernel]
  have v19 : ∀ i j ts, grammar.node 19 i j ts = [.node 19 i j ts] := fun i j ts => by
    simp [Grammar.node, show grammar.hidden 19 = false by decide +kernel]
  simp only [Option.map_some, v16, v19] at hnode
  exact hnode

theorem ext_forest {x : External} {i Γ j Γ' ts} (h : MatchT grammar S X (.ext x) i Γ (some (j, Γ', ts))) :
    ts = [.ext x i j] ∧ X x i = some j := by
  generalize hr : some (j, Γ', ts) = r at h
  cases h with
  | ext =>
    cases hx : X x i with
    | none => rw [hx] at hr; cases hr
    | some q => rw [hx] at hr; cases hr; exact ⟨rfl, rfl⟩

/-- **markup.expression-tag.syntax**: an expression tag of a fragment is `{`, white space, an
    ECMAScript expression, white space and `}`; its expression is the text that `@Expression` matches,
    without white space at its ends (`jsOf`). -/
theorem expressionTag_node (h : construct C X = some c) {t : ExpressionTag} (ho : Occurs c .fragment (.expressionTag t)) :
    ∃ a b z, C.S[t.span.start]? = some 123 ∧ WsRun C.S (t.span.start + 1) a ∧ ¬ ReservedStart C.S a ∧
      X .expression a = some b ∧ WsRun C.S b z ∧ C.S[z]? = some 125 ∧ t.span.stop = z + 1 ∧
      t.expr = C.jsOf .expression (.ext .expression a b) := by
  obtain ⟨root, cs, H⟩ := construct_source h
  obtain ⟨i, j, hc⟩ := fragment_case H ho rfl
  generalize hn : Node.expressionTag t = n at hc
  cases hc with
  | @expressionTag a b hm =>
    cases hn
    obtain ⟨e, Γ, Γ', hb, hx⟩ := hm
    rw [show grammar.rules[NT.ExpressionTag]? = some rule19 from r19] at hb; cases hb
    obtain ⟨_, _, _, _, h1, h2, e1⟩ := inv_seq_some hx
    obtain ⟨h1', rfl, rfl⟩ := lit1_some h1
    obtain ⟨_, _, _, _, h3, h4, e2⟩ := inv_seq_some h2
    obtain ⟨rfl, -⟩ := Pkg02Markup02.ws_some h3
    obtain ⟨_, _, _, _, h5, h6, e3⟩ := inv_seq_some h4
    have h5' := h5
    obtain ⟨rfl, rfl⟩ := Pkg02Markup02.not_some h5
    obtain ⟨_, _, _, _, h7, h8, e4⟩ := inv_seq_some h6
    obtain ⟨_, _, _, _, h9, h10, e5⟩ := inv_seq_some h8
    obtain ⟨rfl, -⟩ := Pkg02Markup02.ws_some h9
    obtain ⟨h10', rfl, rfl⟩ := lit1_some h10
    obtain ⟨rfl, hx⟩ := ext_forest h7
    subst e5
    subst e4
    subst e3
    subst e2
    cases e1
    refine ⟨a, b, _, h1', (Pkg09ControlFlow01.ws_some h3.toMatch).1, ?_, hx, (Pkg09ControlFlow01.ws_some h9.toMatch).1, h10', rfl, rfl⟩
    intro hres
    obtain ⟨r₁, g1, g2⟩ := inv_not h5'
    cases r₁ with
    | some _ => cases g2
    | none => cases (Pkg02Markup01.reservedStart_match (X := X) hres _).det g1.toMatch
  | text => cases hn
  | comment => cases hn
  | regular => cases hn
  | other => cases hn
  | tag _ _ _ _ _ _ h => exact absurd hn.symm (h t)
  | block _ _ _ _ _ h => exact absurd hn.symm (h t)

end SvelteSyntax.Pkg02Markup03
