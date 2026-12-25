/-
  Annex D.4 (SvelteSyntax), work package 09-control-flow-01: a block tag in a place where the
  innermost open construct does not read it (`misplaced_tag`), an unknown block name
  (`unknown_block`), and the end of the source text inside an open construct (`unclosed_end`).
-/
import SvelteSyntax.Pkg09ControlFlow01Level

namespace SvelteSyntax.Pkg09ControlFlow01

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.RowsFail SvelteSyntax.Pkg00Front01

variable {S : Array Nat} {X : Ext} {D : DeclOracle} {P T : FailProp} {stk fs : Stk}
  {i j j₀ k pm t u : Nat} {c : String} {Γ : Env} {XTs : Option Ext} {ts : Bool} {ex : Expected}
  {h : Bool} {a b : Expr} {r : Option (Nat × Env)} {L : Level}

/-! ## Failures outside every block tag -/

theorem content_not_tag (hk : contents.contains k = true) :
    blocks.contains k = false ∧ closers.contains k = false ∧ (k == NT.AwaitBlockThen) = false ∧
      (k == NT.AwaitBlockCatch) = false ∧ (k == NT.IfBlockElseIf) = false := by
  have : ∀ k ∈ contents, blocks.contains k = false ∧ closers.contains k = false ∧
      (k == NT.AwaitBlockThen) = false ∧ (k == NT.AwaitBlockCatch) = false ∧
      (k == NT.IfBlockElseIf) = false := by decide
  exact this k (List.contains_iff_mem.mp hk)

theorem Outside.inTag (x : Outside fs) : Pkg09ControlFlow01.inTag S pm ⟨ex, fs⟩ = false := by
  unfold Pkg09ControlFlow01.inTag
  simp only
  cases hr : readTag fs with
  | none => rfl
  | some f =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := content_not_tag (x _ hr)
    simp only [h1, h2, h3, h4, h5, Bool.or_self, Bool.false_eq_true, ite_false]

theorem Outside.unknown (x : Outside fs) : unknownType S ⟨ex, fs⟩ = none := by
  unfold unknownType
  simp only
  cases hr : readTag fs with
  | none => rfl
  | some f => obtain ⟨h1, -⟩ := content_not_tag (x _ hr); simp only [h1, Bool.false_and, Bool.false_eq_true, ite_false]

/-- Outside every block tag, a failure other than `!ExpressionTagReservedStart` gives no code. -/
theorem Around.code (x : Around pm fs) (h : ex ≠ .notMatched ∨ fs.head?.map (·.1) ≠ some NT.ExpressionTag) :
    blockCode S X ts pm ⟨ex, fs⟩ = none := by
  have hm : misplaced S pm ⟨ex, fs⟩ = none := by
    rcases h with h | h
    · exact misplaced_ne h
    · unfold misplaced
      have : (fs.head?.map (·.1) == some NT.ExpressionTag) = false := by simpa using h
      simp only [this, Bool.and_false, Bool.false_eq_true, ite_false]
  unfold blockCode
  rw [x.outside.unknown, x.base.no_ave, x.base.no_unclosed, hm]
  unfold tagStrong
  rw [x.outside.inTag]
  rfl

/-- The kind of the innermost construct, from its nonterminal. -/
theorem kindOf_some {f : Nat × Nat} (h : innermost fs = some f) : kindOf fs = kindOfNT f.1 := by
  simp [kindOf, h]

theorem innermost_push {f : Nat × Nat} (hf : isConstruct f.1 = false) : innermost (f :: fs) = innermost fs := by
  unfold innermost
  rw [List.find?_cons_of_neg (by simp [hf])]

/-! ## Tags that the open construct does not read -/

/-- What a misplaced tag is (sec-blocks-syntax-errors): a continuation tag where the innermost open
    construct is not an if, each or await block, or a closing tag where it is not a block; with its
    code. -/
inductive Misplaced (S : Array Nat) (u : Nat) (κ : Kind) : String → Prop
  | cont : S[u]? = some 58 → κ ≠ .ifBlock → κ ≠ .eachBlock → κ ≠ .awaitBlock →
      Misplaced S u κ "block_invalid_continuation_placement"
  | close : S[u]? = some 47 → S[u + 1]? ≠ some 47 → S[u + 1]? ≠ some 42 → κ.isBlock = false →
      Misplaced S u κ "block_unexpected_close"

theorem Misplaced.reserved {κ : Kind} (x : Misplaced S u κ c) :
    Reserved S u ∧ S[u]? ≠ some 35 ∧ cpAt S u ≠ 35 := by
  cases x with
  | cont h => exact ⟨.inr (.inl h), by rw [h]; simp, by rw [cpAt_some h]; simp⟩
  | close h h1 h2 => exact ⟨.inr (.inr ⟨h, h1, h2⟩), by rw [h]; simp, by rw [cpAt_some h]; simp⟩

/-- The code of `!ExpressionTagReservedStart` at a misplaced tag. -/
theorem Misplaced.code {κ : Kind} (x : Misplaced S u κ c) (hs : Around u fs) (hk : kindOf fs = κ) : blockCode S X ts u ⟨.notMatched, (19, j) :: fs⟩ = some c := by
  have hs' : Around u ((19, j) :: fs) := hs.push (okFrame_other rfl) rfl
  have hin : innermost ((19, j) :: fs) = innermost fs := innermost_push rfl
  have hm : misplaced S u ⟨.notMatched, (19, j) :: fs⟩ = some c := by
    unfold misplaced
    simp only [hin]
    cases x with
    | cont h h1 h2 h3 =>
      simp only [cpAt_some h]
      cases hi : innermost fs with
      | none => rfl
      | some f =>
        have hf := hk ▸ kindOf_some hi
        have g1 : f.1 ≠ 66 := fun h => h1 (by rw [hf, h]; rfl)
        have g2 : f.1 ≠ 71 := fun h => h2 (by rw [hf, h]; rfl)
        have g3 : f.1 ≠ 79 := fun h => h3 (by rw [hf, h]; rfl)
        simp only [Option.map_some]
        simp only [show (some f.1 == some NT.IfBlock) = false by simpa using g1,
          show (some f.1 == some NT.EachBlock) = false by simpa using g2,
          show (some f.1 == some NT.AwaitBlock) = false by simpa using g3]
        rfl
    | close h h1 h2 h3 =>
      simp only [cpAt_some h]
      cases hi : innermost fs with
      | none => rfl
      | some f =>
        have hf := hk ▸ kindOf_some hi
        have g : blocks.contains f.1 = false := by
          cases hb : blocks.contains f.1 with
          | false => rfl
          | true =>
            have : ∀ k ∈ blocks, (kindOfNT k).isBlock = true := by decide
            rw [hf, this _ (List.contains_iff_mem.mp hb)] at h3
            cases h3
        simp only [Option.map_some, Option.any_some, g]
        rfl
  unfold blockCode
  rw [hs'.outside.unknown, hs'.base.no_ave, hs'.base.no_unclosed, hm]
  rfl

/-- **A tag that the innermost open construct does not read** (sec-blocks-syntax-errors): the
    farthest failures are at its marker, and the code is that of `Misplaced`. -/
theorem misplaced_tag (hA : Answers S X) (hx : At S X D t L Γ j₀ t t) (hb : S[t]? = some 123)
    (hw : WsRun S (t + 1) u) (hm : Misplaced S u L.kind c) : Rejected S X XTs D c u := by
  have htu := hw.1
  obtain ⟨hr, h35, h35'⟩ := hm.reserved
  have hL : Low S X D u (Allowed S X D XTs.isNone u c) := allowed_low
  have hne : S[t]? ≠ some 60 := by rw [hb]; simp
  -- a tag with another marker
  have tg : ∀ {k d : Nat} {cs : List Nat} {e : Expr} {s : Stk}, TagCtx S u k t ((k, t) :: s) →
      grammar.rules[k]? = some (.seq (.lit [123] false) (.seq (.ref 0) (.seq (.lit (d :: cs) false) e))) →
      S[u]? ≠ some d → J S X (Allowed S X D XTs.isNone u c) (Gives S X XTs.isNone u c) s (.ref k) t Γ none false :=
    fun hc hk hd => .refN hk ((J.seq (h₂ := false) (jlit1 hb) (.seq (h₁ := false) (h₂ := false)
      (hc.jws hw (Nat.le_refl _)) (.seqNo (hc.jhead hd (Nat.le_refl _) (by simp))))).flag (by simp))
  have node : ∀ s, Around u s → kindOf s = L.kind → J S X (Allowed S X D XTs.isNone u c)
      (Gives S X XTs.isNone u c) s (.ref 16) t Γ none true := by
    intro s hs hk
    have hs' : Around u ((65, t) :: (16, t) :: s) :=
      (hs.push (okFrame_lt rfl (by omega)) rfl).push (okFrame_other rfl) rfl
    have hs16 : Around u ((16, t) :: s) := hs.push (okFrame_lt rfl (by omega)) rfl
    have hk16 : kindOf ((16, t) :: s) = L.kind := (kindOf_push rfl).trans hk
    have cx : ∀ {k}, (k != 64 && k != 13 && (k != 3 && k != 18)) = true → blockTags.contains k = true →
        TagCtx S u k t ((k, t) :: (65, t) :: (16, t) :: s) := by
      intro k h1 h2
      refine ⟨hs'.base.push (okFrame_lt h1 (by omega)), ?_, .inr (.inr (by rw [markerOf_eq hw]; exact h35'))⟩
      unfold readTag
      rw [List.find?_cons_of_pos (by simp only [h2, Bool.true_or])]
    refine (node_of_block (h₁ := false) (h₂ := true) hL (by omega) hb ?_ (tags_no (D := D) hA hb hw hr ?_ ?_)).flag (by simp)
    · exact .choiceR (h₁ := false) (h₂ := false) (tg (cx rfl rfl) r66 h35)
        (.choiceR (h₁ := false) (h₂ := false) (tg (cx rfl rfl) r71 h35)
        (.choiceR (h₁ := false) (h₂ := false) (tg (cx rfl rfl) r79 h35)
        (.choiceR (h₁ := false) (h₂ := false) (tg (cx rfl rfl) r77 h35) (tg (cx rfl rfl) r87 h35))))
    · intro s' ex hs1 hd hnm
      by_cases he : ex = .notMatched
      · subst he
        rw [hnm rfl]
        exact allowed_at (.inr (hm.code hs16 hk16)) hd
      · refine allowed_at (.inl (Around.code ?_ (.inl he))) hd
        clear hnm
        induction s' with
        | nil => exact hs16
        | cons f s' ih =>
          have hf := hs1 f List.mem_cons_self
          have : (f.1 != 64 && f.1 != 13 && (f.1 != 3 && f.1 != 18) && !isConstruct f.1 && f.1 != 16) = true ∧
              (blockTags.contains f.1 && !contents.contains f.1) = false := by
            have hc : f.1 = 0 ∨ f.1 = 19 ∨ f.1 = 86 ∨ f.1 = 89 ∨ f.1 = 90 ∨ f.1 = 91 ∨ f.1 = 92 ∨ f.1 = 93 := by omega
            rcases hc with h | h | h | h | h | h | h | h <;> rw [h] <;> exact ⟨rfl, rfl⟩
          exact (ih fun g hg => hs1 g (List.mem_cons_of_mem _ hg)).push (okFrame_other this.1) this.2
    · exact fun _ => ⟨rfl, .inl (hm.code hs16 hk16)⟩
  refine code_of_level hA hx (by omega) ?_
  intro s₁ s₂ s₃ h1 h2 h3
  refine ⟨t, true, false, content_ends hne (fun _ _ _ => hL.here (by omega)) node h1, ?_, rfl⟩
  by_cases hk : L.kind.isBlock = true
  · -- a key or snippet block: its closing tag does not match, and it has no clauses
    have h58 : S[u]? = some 58 ∧ L.clauses = none := by
      cases hm with
      | cont h g1 g2 g3 =>
        refine ⟨h, ?_⟩
        cases L <;> first
          | rfl | exact absurd rfl g1 | exact absurd rfl g2 | exact absurd rfl g3
      | close _ _ _ h4 => rw [hk] at h4; cases h4
    obtain ⟨hc, -, -⟩ := closer_ctx (S := S) (t := t) hk h3.base
    refine ⟨t, false, false, by rw [h58.2]; exact ⟨rfl, rfl⟩, ?_, rfl⟩
    rw [close_eq hk]
    have h47 : S[u]? ≠ some 47 := by rw [h58.1]; simp
    obtain ⟨cs, hcs⟩ : ∃ cs, (closerOf L.kind).2 = 47 :: cs := by
      cases L <;> first | exact ⟨_, rfl⟩ | cases hk
    exact tg hc (hcs ▸ closer_rule hk) h47
  · have hk' : L.kind.isBlock = false := by simpa using hk
    exact element_end hk' hne (fun _ => by have := (Array.getElem?_eq_some_iff.mp hb).1; omega)
      (fun _ _ => hL.here (by omega)) h3

/-! ## Unknown block names -/

/-- The code of the literals of the block names at an unknown name (block.unknown-type). -/
theorem unknown_code (hb : S[t]? = some 123) (hw : WsRun S (t + 1) u) (hu : S[u]? = some 35)
    (hn : blockNames.any (hasAt S (u + 1)) = false) (hk : blocks.contains k = true) :
    blockCode S X ts pm ⟨ex, (k, t) :: fs⟩ = some "expected_block_type" := by
  have h1 : readTag ((k, t) :: fs) = some (k, t) := by
    unfold readTag
    rw [List.find?_cons_of_pos]
    simp only [blockTags, List.contains_eq_mem, List.mem_append, decide_eq_true_eq] at hk ⊢
    simp [hk]
  unfold blockCode unknownType
  simp only [h1, hk, cpAt_some hb, markerOf_eq hw, cpAt_some hu, hn]
  rfl

/-- **An unknown block name** (block.unknown-type): the farthest failures are those of the literals
    of the block names, at or after the code point after `#`. -/
theorem unknown_block (hA : Answers S X) (hx : At S X D t L Γ j₀ t t) (hb : S[t]? = some 123)
    (hw : WsRun S (t + 1) u) (hu : S[u]? = some 35) (hn : blockNames.any (hasAt S (u + 1)) = false) :
    ∃ pm, u < pm ∧ Rejected S X XTs D "expected_block_type" pm := by
  have htu := hw.1
  have hne : S[t]? ≠ some 60 := by rw [hb]; simp
  have nm : ∀ (w : String), w ∈ blockNames → (w.toList.map Char.toNat).all (· < 0x110000) = true →
      litAt S false (35 :: w.toList.map Char.toNat) u = false := by
    intro w h1 h2
    cases hl : litAt S false (35 :: w.toList.map Char.toNat) u with
    | false => rfl
    | true =>
      rw [List.any_eq_false] at hn
      have := hn w h1
      rw [hasAt_litAt _ h2, (litAt_cons.mp hl).2] at this
      exact absurd rfl this
  have l1 : litAt S false kIf u = false := nm "if" (by decide) (by decide)
  have l2 : litAt S false kEach u = false := nm "each" (by decide) (by decide)
  have l3 : litAt S false kAwait u = false := nm "await" (by decide) (by decide)
  have l4 : litAt S false kKey u = false := nm "key" (by decide) (by decide)
  have l5 : litAt S false kSnippet u = false := nm "snippet" (by decide) (by decide)
  have pos : ∀ {cs : List Nat}, litAt S false (35 :: cs) u = false → 1 ≤ litFailAt S (35 :: cs) false u := by
    intro cs hl
    obtain ⟨h1, h2, h3⟩ := litFailAt_first (litStep_none hl)
    apply Classical.byContradiction
    intro h
    have h0 : litFailAt S (35 :: cs) false u = 0 := by omega
    rw [h0] at h3
    rw [Nat.zero_add, List.take_succ_cons, List.take_zero,
      show litAt S false [35] u = true from litAt_cons.mpr ⟨hu, rfl⟩] at h3
    cases h3
  generalize hpm : max (litFailAt S kIf false u) (max (litFailAt S kEach false u)
    (max (litFailAt S kAwait false u) (max (litFailAt S kKey false u) (litFailAt S kSnippet false u)))) = m
  have p1 : 1 ≤ litFailAt S kIf false u := pos l1
  have e1 : litFailAt S kIf false u ≤ m := by omega
  have e2 : litFailAt S kEach false u ≤ m := by omega
  have e3 : litFailAt S kAwait false u ≤ m := by omega
  have e4 : litFailAt S kKey false u ≤ m := by omega
  have e5 : litFailAt S kSnippet false u ≤ m := by omega
  refine ⟨u + m, by omega, ?_⟩
  have hL : Low S X D (u + m) (Allowed S X D XTs.isNone (u + m) "expected_block_type") := allowed_low
  have bl : ∀ {k : Nat} {cs : List Nat} {e : Expr} {s : Stk}, blocks.contains k = true → Base (u + m) s →
      (k != 64 && k != 13 && (k != 3 && k != 18)) = true →
      grammar.rules[k]? = some (.seq (.lit [123] false) (.seq (.ref 0) (.seq (.lit cs false) e))) →
      litAt S false cs u = false → litFailAt S cs false u ≤ m →
      J S X (Allowed S X D XTs.isNone (u + m) "expected_block_type")
        (Gives S X XTs.isNone (u + m) "expected_block_type") s (.ref k) t Γ none
        (decide (litFailAt S cs false u = m)) := by
    intro k cs e s hk hs h1 hr hl hle
    have hst : inStyle ((k, t) :: s) = false := (hs.push (okFrame_lt h1 (by omega))).style
    have hK : litK S ((k, t) :: s) cs false u = litFailAt S cs false u := by simp [litK, hst]
    refine .refN hr (tag_no hb hw hl (hL.cls (by omega)) ?_ ?_) <;> rw [hK]
    · rcases Nat.lt_or_eq_of_le hle with h | h
      · exact hL.lit (by omega)
      · rw [h]
        exact allowed_at (.inr (unknown_code hb hw hu hn hk)) (declOk_of fun _ h => by cases h)
    · intro h
      rw [of_decide_eq_true h]
      exact ⟨rfl, .inl (unknown_code hb hw hu hn hk)⟩
  have node : ∀ s, Around (u + m) s → J S X (Allowed S X D XTs.isNone (u + m) "expected_block_type")
      (Gives S X XTs.isNone (u + m) "expected_block_type") s (.ref 16) t Γ none true := by
    intro s hs
    have hs' : Base (u + m) ((65, t) :: (16, t) :: s) :=
      ((hs.push (okFrame_lt rfl (by omega)) rfl).push (okFrame_other rfl) rfl).base
    refine (node_of_block (h₂ := false) hL (by omega) hb
      (.choiceR (bl rfl hs' rfl r66 l1 e1) (.choiceR (bl rfl hs' rfl r71 l2 e2)
        (.choiceR (bl rfl hs' rfl r79 l3 e3) (.choiceR (bl rfl hs' rfl r77 l4 e4)
          (bl rfl hs' rfl r87 l5 e5))))) (tags_no (D := D) hA hb hw (.inl hu)
      (fun _ _ _ hd _ => hL.low _ _ _ (by omega) hd) (by simp))).flag ?_
    intro _
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.false_eq_true, or_false]
    show litFailAt S kIf false u = m ∨ litFailAt S kEach false u = m ∨ litFailAt S kAwait false u = m ∨
      litFailAt S kKey false u = m ∨ litFailAt S kSnippet false u = m
    omega
  refine code_of_level hA hx (by omega) ?_
  intro s₁ s₂ s₃ h1 h2 h3
  exact ⟨t, true, false, content_ends hne (fun _ _ _ => hL.here (by omega)) (fun s hs _ => node s hs) h1,
    opener_end hL (.inl ⟨hb, u, hw, by omega, hu⟩) (enter_other hne L) s₂ s₃, rfl⟩

/-! ## The end of the source text in an open construct -/

/-- The code at the end of the source text (block.unclosed), by the kind of the innermost open
    construct. -/
def unclosedCode (κ : Kind) : String := if κ.isBlock then "block_unclosed" else "element_unclosed"

theorem cpAt_end (h : S.size ≤ i) : cpAt S i = 0x110000 := by
  simp [cpAt, Array.getElem?_eq_none_iff.mpr h]

theorem markerOf_gt (S : Array Nat) (t : Nat) : t < markerOf S t := by
  obtain ⟨u, hu⟩ := exists_run (S := S) (t + 1)
  rw [markerOf_eq hu]; exact hu.1

/-- The frames of the constructs that are open begin before the end of the source text
    (sec-blocks-syntax-errors): the innermost one is found without the invocations at the end. -/
theorem innermost_open {s : Stk} (hs1 : ∀ f ∈ s, f.2 = S.size) (hs : Base S.size fs) :
    innermost ((s ++ fs).filter (·.2 < S.size)) = innermost fs := by
  rw [List.filter_append, List.filter_eq_nil_iff.mpr (fun f hf => by rw [hs1 f hf]; simp), List.nil_append]
  clear hs1
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    have ih := ih fun g hg => hs g (List.mem_cons_of_mem _ hg)
    have hf := hs f List.mem_cons_self
    by_cases hc : isConstruct f.1 = true
    · have hlt : f.2 < S.size := by simp [okFrame, hc] at hf; exact hf.1.2
      rw [List.filter_cons_of_pos (by simpa using hlt)]
      unfold innermost
      rw [List.find?_cons_of_pos (by simpa using hc), List.find?_cons_of_pos (by simpa using hc)]
    · rw [innermost_push (by simpa using hc), ← ih]
      by_cases hlt : f.2 < S.size
      · rw [List.filter_cons_of_pos (by simpa using hlt), innermost_push (by simpa using hc)]
      · rw [List.filter_cons_of_neg (by simpa using hlt)]

/-- What the rule of block.unclosed gives at the end of the source text. -/
theorem unclosed_eq {s : Stk} (hs1 : ∀ f ∈ s, f.2 = S.size) (hs : Around S.size fs)
    (hk : kindOf fs = .regular ∨ (kindOf fs).isBlock = true) :
    unclosed S S.size ⟨ex, s ++ fs⟩ =
      if (s ++ fs).contains (NT.Node, S.size) then some (unclosedCode (kindOf fs)) else none := by
  have h0 : inComment S.size ⟨ex, s ++ fs⟩ = false := by
    cases s with
    | nil => exact hs.base.no_comment
    | cons f s =>
      have h := hs1 f List.mem_cons_self
      simp [inComment, h]
  unfold unclosed
  simp only [ge_iff_le, Nat.le_refl, decide_true, Bool.true_and, h0, Bool.false_eq_true, ite_false, innermost_open hs1 hs.base]
  split
  · cases hi : innermost fs with
    | none =>
      have : kindOf fs = .root := by simp [kindOf, hi]
      rw [this] at hk; rcases hk with h | h <;> cases h
    | some f =>
      have hkf := kindOf_some hi
      have hc : isConstruct f.1 = true := by
        unfold innermost at hi
        have := List.find?_some hi
        exact this
      obtain ⟨f1, f2⟩ := f
      simp only at hkf hc ⊢
      rw [hkf] at hk ⊢
      simp only [isConstruct, elementNTs, regularElements, otherElements, blocks, List.contains_eq_mem,
        List.cons_append, List.nil_append, Bool.or_eq_true, List.mem_cons, List.not_mem_nil, or_false,
        decide_eq_true_eq] at hc
      rcases hc with (h | h | h | h | h | h) | (h | h | h | h | h) <;> subst h <;> first
        | rfl
        | (rcases hk with h | h <;> cases h)
  · rfl

/-- Every failure of a production tried at the end of the source text, inside a construct whose
    innermost kind is a block or a regular element, gives no code or that of block.unclosed. -/
theorem end_here (hs : Around S.size fs) (hk : kindOf fs = .regular ∨ (kindOf fs).isBlock = true) :
    Here S X D (Allowed S X D ts S.size (unclosedCode (kindOf fs))) fs S.size := by
  intro s ex hs1 hd
  refine allowed_at ?_ hd
  have hrt : ∀ f, readTag (s ++ fs) = some f → f.2 = S.size ∨ contents.contains f.1 = true := by
    intro f hf
    unfold readTag at hf
    rw [List.find?_append] at hf
    cases h1 : s.find? (fun f => blockTags.contains f.1 || contents.contains f.1) with
    | none => rw [h1] at hf; exact .inr (hs.outside _ hf)
    | some g =>
      rw [h1] at hf
      cases hf
      exact .inl (hs1 _ (List.mem_of_find?_eq_some h1))
  have h1 : unknownType S ⟨ex, s ++ fs⟩ = none := by
    unfold unknownType
    simp only
    cases hr : readTag (s ++ fs) with
    | none => rfl
    | some f =>
      rcases hrt f hr with h | h
      · obtain ⟨f1, f2⟩ := f
        simp only at h
        subst h
        simp only [cpAt_end (Nat.le_refl S.size)]
        simp
      · simp only [(content_not_tag h).1, Bool.false_and, Bool.false_eq_true, ite_false]
  have h2 : invalidPlacement S ⟨ex, s ++ fs⟩ = none := by
    unfold invalidPlacement
    simp only
    cases hf : (s ++ fs).find? (fun f => f.1 == NT.AttributeValueExpression) with
    | none => rfl
    | some f =>
      obtain ⟨f1, f2⟩ := f
      have h3 : f2 = S.size := by
        rcases List.mem_append.mp (List.mem_of_find?_eq_some hf) with h | h
        · exact hs1 _ h
        · have h1 := List.find?_some hf
          have h2 := hs.base _ h
          simp only [beq_iff_eq] at h1
          simp [okFrame, h1] at h2
      subst h3
      simp only [cpAt_end (Nat.le_refl S.size)]
      simp
  have h4 : misplaced S S.size ⟨ex, s ++ fs⟩ = none := by
    unfold misplaced
    simp only [cpAt_end (Nat.le_refl S.size)]
    split
    · rfl
    · rfl
  have h5 : tagStrong S X ts S.size ⟨ex, s ++ fs⟩ = none := by
    unfold tagStrong
    have : inTag S S.size ⟨ex, s ++ fs⟩ = false := by
      unfold inTag
      simp only
      cases hr : readTag (s ++ fs) with
      | none => rfl
      | some f =>
        obtain ⟨f1, f2⟩ := f
        rcases hrt _ hr with h | h
        · simp only at h
          subst h
          have hg := markerOf_gt S S.size
          have he : elseIfStart S (markerOf S S.size) = none := by
            unfold elseIfStart
            have : hasAt S (markerOf S S.size) ":else" = false := by
              unfold hasAt
              rw [show (":else".toList.map Char.toNat).zipIdx = (58, 0) :: _ from rfl, List.all_cons]
              simp only [Nat.add_zero, cpAt_end (Nat.le_of_lt hg)]
              rfl
            simp [this]
          simp only [he, Option.any_none]
          split
          · simp; omega
          · split
            · simp; omega
            · split
              · simp; omega
              · split <;> rfl
        · obtain ⟨h1, h2, h3, h4, h5⟩ := content_not_tag h
          simp only [h1, h2, h3, h4, h5, Bool.or_self, Bool.false_eq_true, ite_false]
    rw [this]; rfl
  unfold blockCode
  rw [h1, h2, h4, h5]
  simp only [Option.none_or, Option.or_none]
  exact unclosed_code hs1 hs hk
where
  unclosed_code {s : Stk} {ex : Expected} (hs1 : ∀ f ∈ s, f.2 = S.size) (hs : Around S.size fs)
      (hk : kindOf fs = .regular ∨ (kindOf fs).isBlock = true) :
      unclosed S S.size ⟨ex, s ++ fs⟩ = none ∨
        unclosed S S.size ⟨ex, s ++ fs⟩ = some (unclosedCode (kindOf fs)) := by
    rw [unclosed_eq hs1 hs hk]
    split
    · exact .inr rfl
    · exact .inl rfl

/-- **The end of the source text in the content of a block or of a regular element**
    (block.unclosed): the code is `block_unclosed` or `element_unclosed`. -/
theorem unclosed_end (hA : Answers S X) (hx : At S X D t L Γ j₀ t t) (ht : t = S.size)
    (hk : L.kind = .regular ∨ L.kind.isBlock = true) :
    Rejected S X XTs D (unclosedCode L.kind) S.size := by
  subst ht
  have hL : Low S X D S.size (Allowed S X D XTs.isNone S.size (unclosedCode L.kind)) := allowed_low
  have hG : Good S X D S.size S.size (Allowed S X D XTs.isNone S.size (unclosedCode L.kind)) := by
    refine ⟨hL, Nat.le_refl _, fun _ => ⟨rfl, fun b ex stk hb hd hs => allowed_at (.inl (Around.code ?_ (.inr ?_))) hd⟩⟩
    · exact (hs.push (okFrame_lt rfl hb) rfl).push (okFrame_other rfl) rfl
    · simp only [List.head?_cons, Option.map_some]; decide
  have hc : ∀ c, S[S.size]? ≠ some c := fun c h => by simp at h
  have hh : ∀ s, Around S.size s → kindOf s = L.kind →
      Here S X D (Allowed S X D XTs.isNone S.size (unclosedCode L.kind)) s S.size := by
    intro s hs hks
    have := end_here (X := X) (D := D) (ts := XTs.isNone) hs (hks ▸ hk)
    rwa [hks] at this
  have node : ∀ s, Around S.size s → kindOf s = L.kind → J S X (Allowed S X D XTs.isNone S.size (unclosedCode L.kind))
      (Gives S X XTs.isNone S.size (unclosedCode L.kind)) s (.ref 16) S.size Γ none true := by
    intro s hs hks
    have h := (hh s hs hks).push (k := 16)
    refine .refN r16 ((J.choiceR (h₁ := true) (h₂ := false) ?_ (.choiceR (h₁ := false) (h₂ := false)
      (comment_no h (hc _)) (.choiceR (h₁ := false) (h₂ := false) (element_no h (hc _))
      (braces_no h (hc _))))).flag (by simp))
    refine .refN r17 (.plus (.seqNo (.clsNo ?_ (h.push.get (declOk_of fun _ h => by cases h)) ?_)))
    · unfold clsStep
      cases hs : S[S.size]? with
      | none => rfl
      | some c => exact absurd hs (hc c)
    · intro _
      refine ⟨rfl, .inl ?_⟩
      have h1 : Around S.size s := hs
      have hs1 : ∀ f ∈ [(17, S.size), (16, S.size)], f.2 = S.size := by simp
      have hu := unclosed_eq (S := S) (ex := .cls) (s := [(17, S.size), (16, S.size)]) hs1 hs (hks ▸ hk)
      have hct : ([(17, S.size), (16, S.size)] ++ s).contains (NT.Node, S.size) = true := by simp
      rw [hct, hks] at hu
      have ho : Outside ([(17, S.size), (16, S.size)] ++ s) := (hs.outside.push (f := (16, S.size)) rfl).push rfl
      have hv : invalidPlacement S ⟨.cls, [(17, S.size), (16, S.size)] ++ s⟩ = none := hs.base.no_ave (ex := .cls)
      show blockCode S X XTs.isNone S.size ⟨.cls, [(17, S.size), (16, S.size)] ++ s⟩ = _
      unfold blockCode
      rw [ho.unknown, hv, hu]
      rfl
  refine code_of_root hA ((dead_of_at hA hG hx).2.2.2 (Nat.le_refl _) ?_)
  intro s₁ s₂ s₃ h1 h2 h3
  refine ⟨S.size, true, false, content_ends (hc _) hh node h1, ?_, rfl⟩
  by_cases hkb : L.kind.isBlock = true
  · obtain ⟨hcl, -, -⟩ := closer_ctx (S := S) (t := S.size) hkb h3.base
    have cl : ∀ {k : Nat} {e : Expr} {s : Stk}, Base S.size s →
        (k != 64 && k != 13 && (k != 3 && k != 18) && !isConstruct k && k != 16) = true → blockTags.contains k = true →
        blocks.contains k = false → grammar.rules[k]? = some (.seq (.lit [123] false) e) →
        J S X (Allowed S X D XTs.isNone S.size (unclosedCode L.kind)) (Gives S X XTs.isNone S.size (unclosedCode L.kind))
          s (.ref k) S.size Γ none false := by
      intro k e s hs h1 h2 h3 hr
      have : TagCtx S S.size k S.size ((k, S.size) :: s) := by
        refine ⟨hs.push (okFrame_other h1), ?_, .inl h3⟩
        unfold readTag
        rw [List.find?_cons_of_pos (by simp only [h2, Bool.true_or])]
      exact .refN hr (.seqNo (this.jhead (hc _) (Nat.le_refl _) (by simp)))
    refine ⟨S.size, false, false, ?_, ?_, rfl⟩
    rotate_left
    · rw [close_eq hkb]
      exact .refN (closer_rule hkb) (.seqNo (hcl.jhead (hc _) (Nat.le_refl _) (by simp)))
    have hb := h2.base
    cases L with
    | ifMain =>
      have hb' : Base S.size ((67, S.size) :: s₂) := hb.push (okFrame_other rfl)
      exact .optNo (.refN r67 (.choiceR (h₁ := false) (h₂ := false) (cl hb' rfl rfl rfl r68) (cl hb' rfl rfl rfl r69)))
    | eachMain => exact .optNo (cl hb rfl rfl rfl r75)
    | awaitBoth => exact .optNo (.choiceR (h₁ := false) (h₂ := false) (.seqNo (cl hb rfl rfl rfl r82)) (.seqNo (cl hb rfl rfl rfl r83)))
    | awaitThen => exact .optNo (cl hb rfl rfl rfl r82)
    | awaitCatch => exact .optNo (cl hb rfl rfl rfl r83)
    | _ => exact ⟨rfl, rfl⟩
  · have hk' : L.kind.isBlock = false := by simpa using hkb
    refine element_end (D := D) hk' (hc _) (fun hr => by subst hr; rcases hk with h | h <;> cases h) (fun s hs => ?_) h3
    exact hh s ⟨hs.base, hs.outside hk'⟩ hs.kind

end SvelteSyntax.Pkg09ControlFlow01
