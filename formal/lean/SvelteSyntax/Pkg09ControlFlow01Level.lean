/-
  Annex D.4 (SvelteSyntax), work package 09-control-flow-01: a block tag at `t` that does not
  match, inside every open construct: from the failures of the tag to the code of the source text
  (sec-blocks-syntax-errors), for opening tags (`in_open_tag`), for closing tags (`in_close_tag`)
  and for continuation tags.
-/
import SvelteSyntax.Pkg09ControlFlow01Tag

namespace SvelteSyntax.Pkg09ControlFlow01

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.RowsFail SvelteSyntax.Pkg00Front01

variable {S : Array Nat} {X : Ext} {D : DeclOracle} {P T : FailProp} {stk fs : Stk}
  {i j j₀ k pm t u : Nat} {c : String} {Γ : Env} {XTs : Option Ext} {ts : Bool} {ex : Expected}
  {h : Bool} {a b : Expr} {r : Option (Nat × Env)} {L : Level}

/-! ## The content of an open construct at `{` -/

theorem closedBy_rule (n : Fin 10) : ∃ e, grammar.rules[34 + n.val]? = some (.seq (.lit [60] false) e) := by
  match n with
  | 0 => exact ⟨_, r34⟩
  | 1 => exact ⟨_, r35⟩
  | 2 => exact ⟨_, r36⟩
  | 3 => exact ⟨_, r37⟩
  | 4 => exact ⟨_, r38⟩
  | 5 => exact ⟨_, r39⟩
  | 6 => exact ⟨_, r40⟩
  | 7 => exact ⟨_, r41⟩
  | 8 => exact ⟨_, r42⟩
  | 9 => exact ⟨_, r43⟩

theorem closedBy_no (hc : S[t]? ≠ some 60) (n : Fin 10) :
    Match grammar S X (.ref (34 + n.val)) t Γ none := by
  obtain ⟨e, he⟩ := closedBy_rule n
  exact .ref he (.seqFail (lit_norun (litAt_head hc)))

/-- Where no start tag begins, an item of the content of every construct may begin
    (sec-closed-by-start-tag, sec-component-syntax). -/
theorem enter_other (hc : S[t]? ≠ some 60) (L : Level) : Enter S X L Γ t := by
  cases L with
  | root => exact .ref r7 (.seqFail (lit_norun (litAt_head hc)))
  | fam n => exact closedBy_no hc n
  | _ => trivial

/-- Where no node is read and no start tag begins, the content of the open construct ends. -/
theorem content_ends (hc : S[t]? ≠ some 60) (hh : ∀ s, Around pm s → kindOf s = L.kind → Here S X D P s t)
    (hN : ∀ s, Around pm s → kindOf s = L.kind → J S X P T s (.ref 16) t Γ none h) {s₁ : Stk} (hs : Ctx pm L.kind s₁) :
    J S X P T ((L.content, j₀) :: s₁) (.star L.iter) t Γ (some (t, Γ)) h := by
  have hkd : kindOf ((L.content, j₀) :: s₁) = L.kind := by
    have := L.content_ok
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at this
    exact (kindOf_push this.1.2).trans hs.kind
  have h1 := hN _ (hs.around j₀) hkd
  have he : Enter S X L Γ t := enter_other hc L
  have hp := hh _ (hs.around j₀) hkd
  refine .starEnd ?_
  cases L with
  | root =>
    exact (J.choiceR (h₁ := false) (h₂ := h) (.refN r9 (.seqNo (jhead hp.push hc)))
      (.choiceR (h₁ := false) (h₂ := h) (.refN r13 (.seqNo (jhead hp.push hc)))
      (.seq (h₁ := false) (h₂ := h) (.notOk he) h1))).flag (by simp)
  | fam n =>
    exact (J.seq (h₂ := h) (.notOk he) (.seq (h₁ := false) (h₂ := h) (.starEnd (omitted_no hc)) h1)).flag
      (by simp)
  | _ => exact h1

/-- At a position with no `<` and no `{`, nor at a marker of a tag of the block, nothing that ends an
    element is read (`Level.close`), and the component does not end before the end of the text. -/
theorem element_end (hk : L.kind.isBlock = false) (hc : S[t]? ≠ some 60) (hne : L = .root → t ≠ S.size)
    (hh : ∀ s, Ctx pm L.kind s → Here S X D P s t) {s₂ s₃ : Stk} (hs : Ctx pm L.kind s₃) :
    EndDead S X P T L s₂ s₃ t Γ false := by
  have hp := hh _ hs
  have h24 : J S X P T s₃ (.ref 24) t Γ none false := .refN r24 (.seqNo (jhead hp.push hc))
  have h31 : J S X P T s₃ (.ref 31) t Γ none false := mismatched_no (litAt_head hc)
  have w : ∀ {c : Expr}, L.clauses = none → L.close = some c →
      J S X P T s₃ c t Γ none false → EndDead S X P T L s₂ s₃ t Γ false := by
    intro c h1 h2 h3
    exact ⟨t, false, false, by rw [h1]; exact ⟨rfl, rfl⟩, by rw [h2]; exact h3, rfl⟩
  cases L with
  | root => exact ⟨t, false, false, ⟨rfl, rfl⟩, ⟨hne rfl, rfl⟩, rfl⟩
  | options => exact w rfl rfl (.seqNo (jhead hp hc))
  | tagged => exact w rfl rfl h24
  | plain => exact w rfl rfl (.choiceR (h₁ := false) (h₂ := false) h24 h31)
  | fam n => exact w rfl rfl (.choiceR (h₁ := false) (h₂ := false) h24
      (.choiceR (h₁ := false) (h₂ := false) (.andNo (closedBy_no hc n)) h31))
  | _ => cases hk

/-! ## Opening tags -/

/-- The production of a block after its keyword (sec-blocks-syntax). -/
inductive OpenKw : Nat → List Nat → Expr → Prop
  | ifKw {e} : grammar.rules[66]? = some (.seq (.lit [123] false) (.seq (.ref 0) (.seq (.lit kIf false) e))) →
      OpenKw 66 kIf e
  | eachKw {e} : grammar.rules[71]? = some (.seq (.lit [123] false) (.seq (.ref 0) (.seq (.lit kEach false) e))) →
      OpenKw 71 kEach e
  | awaitKw {e} : grammar.rules[79]? = some (.seq (.lit [123] false) (.seq (.ref 0) (.seq (.lit kAwait false) e))) →
      OpenKw 79 kAwait e
  | keyKw {e} : grammar.rules[77]? = some (.seq (.lit [123] false) (.seq (.ref 0) (.seq (.lit kKey false) e))) →
      OpenKw 77 kKey e
  | snippetKw {e} : grammar.rules[87]? = some (.seq (.lit [123] false) (.seq (.ref 0) (.seq (.lit kSnippet false) e))) →
      OpenKw 87 kSnippet e

theorem marker_block (hw : WsRun S (t + 1) u) (hk : blocks.contains k = true) (hp : u < pm) :
    Inside S pm k t := by
  intro ex
  unfold inTag
  have h1 : readTag [(k, t)] = some (k, t) := by
    unfold readTag
    rw [List.find?_cons_of_pos]
    simp only [blockTags, List.contains_eq_mem, List.mem_append, decide_eq_true_eq] at hk ⊢
    simp [hk]
  simp only [h1, hk, Bool.true_or, ite_true, markerOf_eq hw]
  have hc : closers.contains k = false :=
    (by decide : ∀ k ∈ blocks, closers.contains k = false) k (List.contains_iff_mem.mp hk)
  simp only [hc, Bool.false_and, Bool.not_false, Bool.and_true]
  simpa using hp

/-- The names of the blocks are the keywords without `#` (block.unknown-type). -/
theorem known_of_kw {e : Expr} {kw : List Nat} (ho : OpenKw k kw e) (hw : WsRun S (t + 1) u)
    (hl : litAt S false kw u = true) : blockNames.any (hasAt S (markerOf S t + 1)) = true := by
  rw [markerOf_eq hw, List.any_eq_true]
  cases ho with
  | ifKw => exact ⟨"if", by decide, by rw [hasAt_litAt _ (by decide)]; exact (litAt_cons.mp hl).2⟩
  | eachKw => exact ⟨"each", by decide, by rw [hasAt_litAt _ (by decide)]; exact (litAt_cons.mp hl).2⟩
  | awaitKw => exact ⟨"await", by decide, by rw [hasAt_litAt _ (by decide)]; exact (litAt_cons.mp hl).2⟩
  | keyKw => exact ⟨"key", by decide, by rw [hasAt_litAt _ (by decide)]; exact (litAt_cons.mp hl).2⟩
  | snippetKw => exact ⟨"snippet", by decide, by rw [hasAt_litAt _ (by decide)]; exact (litAt_cons.mp hl).2⟩

/-- **An opening tag that is not read** (sec-blocks-syntax-errors): at `t`, inside every open
    construct, `{`, optional white space and the keyword of a block, and what follows the keyword
    does not match. The farthest failures of the source text are those inside the tag. -/
theorem in_open_tag (hA : Answers S X) (hx : At S X D t L Γ j₀ t t) {kw : List Nat} {e : Expr}
    (ho : OpenKw k kw e) (hb : S[t]? = some 123) (hw : WsRun S (t + 1) u) (hl : litAt S false kw u = true)
    (hp : u + kw.length ≤ pm)
    (hJ : ∀ s, TagCtx S pm k t ((k, t) :: s) → Inside S pm k t → J S X (Allowed S X D XTs.isNone pm c)
      (Gives S X XTs.isNone pm c) ((k, t) :: s) e (u + kw.length) Γ none true) :
    Rejected S X XTs D c pm := by
  have htu := hw.1
  have hL : Low S X D pm (Allowed S X D XTs.isNone pm c) := allowed_low
  -- the keyword begins with `#` and the second code point tells the block
  have hx1 : ∃ c1 cs, kw = 35 :: c1 :: cs ∧ blocks.contains k = true ∧
      ((k = 66 ∧ c1 = 105) ∨ (k = 71 ∧ c1 = 101) ∨ (k = 79 ∧ c1 = 97) ∨ (k = 77 ∧ c1 = 107) ∨
        (k = 87 ∧ c1 = 115)) ∧
      grammar.rules[k]? = some (.seq (.lit [123] false) (.seq (.ref 0) (.seq (.lit kw false) e))) := by
    cases ho with
    | ifKw h => exact ⟨_, _, rfl, rfl, by simp, h⟩
    | eachKw h => exact ⟨_, _, rfl, rfl, by simp, h⟩
    | awaitKw h => exact ⟨_, _, rfl, rfl, by simp, h⟩
    | keyKw h => exact ⟨_, _, rfl, rfl, by simp, h⟩
    | snippetKw h => exact ⟨_, _, rfl, rfl, by simp, h⟩
  obtain ⟨c1, cs, rfl, hbk, hkc, hrk⟩ := hx1
  have hu := (litAt_cons.mp hl).1
  have hu1 := (litAt_cons.mp (litAt_cons.mp hl).2).1
  simp only [List.length_cons] at hp
  have hin : Inside S pm k t := marker_block hw hbk (by omega)
  -- the block itself
  have main : ∀ s, Around pm s → J S X (Allowed S X D XTs.isNone pm c) (Gives S X XTs.isNone pm c)
      s (.ref k) t Γ none true := by
    intro s hs
    have hk13 : (k != 64 && k != 13 && (k != 3 && k != 18)) = true := by
      rcases hkc with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
    have htag : TagCtx S pm k t ((k, t) :: s) := by
      refine ⟨hs.base.push (okFrame_lt hk13 (by omega)), ?_, .inr (.inl (known_of_kw ho hw hl))⟩
      unfold readTag
      rw [List.find?_cons_of_pos]
      rcases hkc with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
    exact .refN hrk ((J.seq (h₂ := true) (jlit1 hb) (.seq (h₁ := false) (h₂ := true)
      (htag.jws hw (by omega)) (.seq (h₁ := false) (h₂ := true) (jlit hl) (hJ s htag hin)))).flag (by simp))
  have no : ∀ {k' c1' : Nat} {cs' : List Nat} {e' : Expr} {s : Stk},
      grammar.rules[k']? = some (.seq (.lit [123] false) (.seq (.ref 0)
        (.seq (.lit (35 :: c1' :: cs') false) e'))) → c1' ≠ c1 →
      J S X (Allowed S X D XTs.isNone pm c) (Gives S X XTs.isNone pm c) s (.ref k') t Γ none false := by
    intro k' c1' cs' e' s hk hn
    exact keyword_no hL hk hb hw (by rw [hu1]; simpa using fun h => hn h.symm) (by omega)
  have node : ∀ s, Around pm s → J S X (Allowed S X D XTs.isNone pm c) (Gives S X XTs.isNone pm c)
      s (.ref 16) t Γ none true := by
    intro s hs
    have hs' : Around pm ((65, t) :: (16, t) :: s) :=
      (hs.push (okFrame_lt rfl (by omega)) rfl).push (okFrame_other rfl) rfl
    have hm := main _ hs'
    refine (node_of_block (h₁ := true) (h₂ := false) hL (by omega) hb ?_ (tags_no (D := D) hA hb hw (.inl hu)
      (fun _ _ _ hd _ => hL.low _ _ _ (by omega) hd) (by simp))).flag (by simp)
    rcases hkc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .choiceR (h₁ := true) (h₂ := false) hm (.choiceR (h₁ := false) (h₂ := false) (no r71 (by omega))
        (.choiceR (h₁ := false) (h₂ := false) (no r79 (by omega))
        (.choiceR (h₁ := false) (h₂ := false) (no r77 (by omega)) (no r87 (by omega)))))
    · exact .choiceR (h₁ := false) (h₂ := true) (no r66 (by omega)) (.choiceR (h₁ := true) (h₂ := false) hm
        (.choiceR (h₁ := false) (h₂ := false) (no r79 (by omega))
        (.choiceR (h₁ := false) (h₂ := false) (no r77 (by omega)) (no r87 (by omega)))))
    · exact .choiceR (h₁ := false) (h₂ := true) (no r66 (by omega)) (.choiceR (h₁ := false) (h₂ := true)
        (no r71 (by omega)) (.choiceR (h₁ := true) (h₂ := false) hm
        (.choiceR (h₁ := false) (h₂ := false) (no r77 (by omega)) (no r87 (by omega)))))
    · exact .choiceR (h₁ := false) (h₂ := true) (no r66 (by omega)) (.choiceR (h₁ := false) (h₂ := true)
        (no r71 (by omega)) (.choiceR (h₁ := false) (h₂ := true) (no r79 (by omega))
        (.choiceR (h₁ := true) (h₂ := false) hm (no r87 (by omega)))))
    · exact .choiceR (h₁ := false) (h₂ := true) (no r66 (by omega)) (.choiceR (h₁ := false) (h₂ := true)
        (no r71 (by omega)) (.choiceR (h₁ := false) (h₂ := true) (no r79 (by omega))
        (.choiceR (h₁ := false) (h₂ := true) (no r77 (by omega)) hm)))
  have hne : S[t]? ≠ some 60 := by rw [hb]; simp
  refine code_of_level hA hx (by omega) ?_
  intro s₁ s₂ s₃ h1 h2 h3
  exact ⟨t, true, false, content_ends hne (fun _ _ _ => hL.here (by omega)) (fun s hs _ => node s hs) h1,
    opener_end hL (.inl ⟨hb, u, hw, by omega, hu⟩) (enter_other hne L) s₂ s₃, rfl⟩

/-! ## Closing tags -/

/-- The production of the closing tag of a block and its name (sec-blocks-syntax). -/
def closerOf : Kind → Nat × List Nat
  | .ifBlock => (70, [47, 105, 102])
  | .eachBlock => (76, [47, 101, 97, 99, 104])
  | .awaitBlock => (85, [47, 97, 119, 97, 105, 116])
  | .keyBlock => (78, [47, 107, 101, 121])
  | .snippetBlock => (88, [47, 115, 110, 105, 112, 112, 101, 116])
  | _ => (0, [])

theorem closer_rule {κ : Kind} (hk : κ.isBlock = true) : grammar.rules[(closerOf κ).1]? =
    some (.seq (.lit [123] false) (.seq (.ref 0) (.seq (.lit (closerOf κ).2 false)
      (.seq (.ref 0) (.lit [125] false))))) := by
  cases κ with
  | ifBlock => exact r70
  | eachBlock => exact r76
  | awaitBlock => exact r85
  | keyBlock => exact r78
  | snippetBlock => exact r88
  | _ => cases hk

theorem close_eq (hk : L.kind.isBlock = true) : L.close = some (.ref (closerOf L.kind).1) := by
  cases L <;> first | rfl | cases hk

/-- The stack inside the closing tag of the block that is open. -/
theorem closer_ctx (hk : L.kind.isBlock = true) (hs : Base pm fs) :
    TagCtx S pm (closerOf L.kind).1 t (((closerOf L.kind).1, t) :: fs) ∧
      blockTags.contains (closerOf L.kind).1 = true ∧ closers.contains (closerOf L.kind).1 = true := by
  cases L <;> first
    | exact ⟨⟨hs.push (okFrame_other rfl), rfl, .inl rfl⟩, rfl, rfl⟩
    | cases hk

theorem marker_closer (hw : WsRun S (t + 1) u) (hk : closers.contains k = true) (hp : u < pm)
    (hm : commentAt S u = false) :
    Inside S pm k t := by
  intro ex
  unfold inTag
  have h1 : readTag [(k, t)] = some (k, t) := by
    unfold readTag
    rw [List.find?_cons_of_pos]
    simp only [blockTags, List.contains_eq_mem, List.mem_append, decide_eq_true_eq] at hk ⊢
    simp [hk]
  simp only [h1, hk, Bool.or_true, ite_true, markerOf_eq hw, hm, Bool.and_false, Bool.not_false, Bool.and_true]
  simpa using hp

/-- No comment begins at a `/` that neither `/` nor `*` follows. -/
theorem commentAt_no (h1 : S[u + 1]? ≠ some 47) (h2 : S[u + 1]? ≠ some 42) : commentAt S u = false := by
  unfold commentAt
  rw [Bool.or_eq_false_iff]
  exact ⟨by simpa using fun h => h1 ((cpAt_iff (by omega)).mp h), by simpa using fun h => h2 ((cpAt_iff (by omega)).mp h)⟩

/-- At a marker other than `:`, no clause of the block is read (sec-blocks-syntax). -/
theorem clauses_no (hL : Low S X D pm P) (hb : S[t]? = some 123) (hw : WsRun S (t + 1) u)
    (hu : u < pm) (hc : S[u]? ≠ some 58) (s : Stk) :
    match L.clauses with
      | some c => J S X P T s c t Γ (some (t, Γ)) false
      | none => t = t ∧ false = false := by
  have no : ∀ {k : Nat} {cs : List Nat} {e' : Expr} {s : Stk}, grammar.rules[k]? = some (.seq (.lit [123] false)
      (.seq (.ref 0) (.seq (.lit (58 :: cs) false) e'))) → J S X P T s (.ref k) t Γ none false :=
    fun hk => .refN hk (tag_marker hL hb hw hc hu)
  cases L with
  | ifMain => exact .optNo (.refN r67 (.choiceR (h₁ := false) (h₂ := false) (no r68) (no r69)))
  | eachMain => exact .optNo (no r75)
  | awaitBoth => exact .optNo (.choiceR (h₁ := false) (h₂ := false) (.seqNo (no r82)) (.seqNo (no r83)))
  | awaitThen => exact .optNo (no r82)
  | awaitCatch => exact .optNo (no r83)
  | _ => exact ⟨rfl, rfl⟩

/-- **A closing tag of the open block that is not read** (sec-blocks-syntax-errors): at `t`, `{`,
    optional white space and `/`, and what is there does not match the closing tag. -/
theorem in_close_tag (hA : Answers S X) (hx : At S X D t L Γ j₀ t t) (hk : L.kind.isBlock = true)
    (hb : S[t]? = some 123) (hw : WsRun S (t + 1) u) (hu : S[u]? = some 47)
    (h1 : S[u + 1]? ≠ some 47) (h2 : S[u + 1]? ≠ some 42) (hp : u < pm)
    (hJ : ∀ s, TagCtx S pm (closerOf L.kind).1 t (((closerOf L.kind).1, t) :: s) →
      blockTags.contains (closerOf L.kind).1 = true → Inside S pm (closerOf L.kind).1 t →
      J S X (Allowed S X D XTs.isNone pm c) (Gives S X XTs.isNone pm c)
        (((closerOf L.kind).1, t) :: s) (.seq (.lit (closerOf L.kind).2 false)
          (.seq (.ref 0) (.lit [125] false))) u Γ none true) :
    Rejected S X XTs D c pm := by
  have hL : Low S X D pm (Allowed S X D XTs.isNone pm c) := allowed_low
  have htu := hw.1
  have hne : S[t]? ≠ some 60 := by rw [hb]; simp
  refine code_of_level hA hx (by omega) ?_
  intro s₁ s₂ s₃ hs1 hs2 hs3
  refine ⟨t, false, true, content_ends hne (fun _ _ _ => hL.here (by omega)) (fun s _ _ => node_marker hA hL hb hw
    (.inr (.inr ⟨hu, h1, h2⟩)) (by rw [hu]; simp) hp) hs1, ⟨t, false, true,
    clauses_no hL hb hw hp (by rw [hu]; simp) s₂, ?_, rfl⟩, rfl⟩
  rw [close_eq hk]
  obtain ⟨hc, hc1, hc2⟩ := closer_ctx (S := S) (t := t) hk hs3.base
  exact .refN (closer_rule hk) ((J.seq (h₂ := true) (jlit1 hb) (.seq (h₁ := false) (h₂ := true)
    (hc.jws hw (by omega)) (hJ s₃ hc hc1 (marker_closer hw hc2 hp (commentAt_no h1 h2))))).flag (by simp))

end SvelteSyntax.Pkg09ControlFlow01
