/-
  Annex D.4 (SvelteSyntax), work package 09-control-flow-01: a block whose content cannot be read
  to its end does not match (sec-blocks-syntax), for every opening tag and every continuation tag
  of a block (`BlockTag`, `ClauseTag`), and no other production of a node matches there.
-/
import SvelteSyntax.Pkg09ControlFlow01Lift

namespace SvelteSyntax.Pkg09ControlFlow01

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.RowsFail SvelteSyntax.Pkg00Front01

variable {S : Array Nat} {X : Ext} {D : DeclOracle} {P T : FailProp} {stk : Stk} {i j pm t : Nat}
  {Γ Γ₁ : Env} {r : Option (Nat × Env)} {h h₁ h₂ : Bool} {a b : Expr}

/-- The parts of a sequence that matches (sec-match step 7). -/
theorem J.split {p : Nat × Env} (x : J S X P T stk (.seq a b) i Γ (some p) false) :
    ∃ j Γ₁, J S X P T stk a i Γ (some (j, Γ₁)) false ∧ J S X P T stk b j Γ₁ (some p) false := by
  obtain ⟨j, Γ₁, h1, h2⟩ := seq_some x.run
  exact ⟨j, Γ₁, ⟨h1, fun _ _ _ f => x.all _ _ _ ((fails_seq_ok h1 _ _ _).mpr (.inl f)), by simp⟩,
    ⟨h2, fun _ _ _ f => x.all _ _ _ ((fails_seq_ok h1 _ _ _).mpr (.inr f)), by simp⟩⟩

/-- The failures of a match, all before `j` (`Before`), without the stack around it. -/
def Within (S : Array Nat) (X : Ext) (D : DeclOracle) (j : Nat) (e : Expr) (i : Nat) (Γ : Env)
    (r : Option (Nat × Env)) : Prop :=
  J S X (fun _ p ex => p < j ∧ DeclOk S X D ex) (fun _ _ _ => True) [] e i Γ r false

/-- A piece of a block tag that is read whole has no failure that `P` does not allow, inside
    every stack. -/
theorem Within.lift (x : Within S X D j a i Γ r) (hL : Low S X D pm P) (hj : j ≤ pm)
    (hs : inStyle stk = false) : J S X P T stk a i Γ r false := by
  refine ⟨x.run, fun fs p ex y => ?_, by simp⟩
  obtain ⟨s, rfl, y'⟩ := fails_base hs y
  obtain ⟨h1, h2⟩ := x.all _ _ _ y'
  exact hL.low _ _ _ (by omega) h2

/-- The end of a sequence that matches may be replaced (sec-match step 7). -/
theorem graft {es : List Expr} {e e' : Expr} {p : Nat × Env} (hL : Low S X D pm P) (hj : j ≤ pm)
    (hs : inStyle stk = false)
    (hg : ∀ i₁ Γ₁, Within S X D j e i₁ Γ₁ (some p) → J S X P T stk e' i₁ Γ₁ r h) :
    ∀ {i Γ}, Within S X D j (seqTo es e) i Γ (some p) → J S X P T stk (seqTo es e') i Γ r h := by
  induction es with
  | nil => intro i Γ x; exact hg _ _ x
  | cons a es ih =>
    intro i Γ x
    obtain ⟨j, Γ₁, h1, h2⟩ := J.split x
    exact (J.seq (Within.lift h1 hL hj hs) (ih h2)).flag (by simp)

theorem Before.within (hB : Before S X D a i Γ j) (hm : Match grammar S X a i Γ r) :
    Within S X D j a i Γ r := ⟨hm, hB, by simp⟩

/-! ## Keywords -/

/-- A literal fails at or before a code point that differs (sec-match step 1). -/
theorem litK_diff {cs : List Nat} (hl : litAt S false cs i = false) {m : Nat} (hm : m < cs.length)
    (hc : S[i + m]? ≠ some cs[m]) (stk : Stk) : litK S stk cs false i ≤ m := by
  unfold litK
  split
  · omega
  · obtain ⟨h1, h2, -⟩ := litFailAt_first (litStep_none hl)
    apply Classical.byContradiction
    intro hn
    have := litAt_get h2 m (by simp; omega)
    simp only [List.getElem_take] at this
    exact hc this

/-- A block tag whose keyword differs in its second code point does not match
    (sec-blocks-syntax). -/
theorem keyword_no (hL : Low S X D pm P) {k u c c1 : Nat} {cs : List Nat} {e : Expr}
    (hk : grammar.rules[k]? = some (.seq (.lit [123] false) (.seq (.ref 0)
      (.seq (.lit (c :: c1 :: cs) false) e)))) (hb : S[j]? = some 123) (hw : WsRun S (j + 1) u)
    (hc : S[u + 1]? ≠ some c1) (hu : u + 1 < pm) : J S X P T stk (.ref k) j Γ none false := by
  have hl : litAt S false (c :: c1 :: cs) u = false := by
    cases hl : litAt S false (c :: c1 :: cs) u with
    | false => rfl
    | true => exact absurd (litAt_cons.mp (litAt_cons.mp hl).2).1 hc
  refine .refN hk (tag_low hL hb hw hl (by omega) ?_)
  have := litK_diff hl (m := 1) (by simp) (by simpa using hc) ((k, j) :: stk)
  omega

/-- No element, no comment and no text begins at `{` (sec-fragments), and then a node is a block or
    a tag. -/
theorem node_of_block (hL : Low S X D pm P) (hj : j < pm) (hb : S[j]? = some 123)
    (h1 : J S X P T ((65, j) :: (16, j) :: stk) rule65 j Γ none h₁)
    (h2 : J S X P T ((16, j) :: stk) (.choice (.ref 86) (.ref 19)) j Γ none h₂) :
    J S X P T stk (.ref 16) j Γ none (h₁ || h₂) := by
  have hh : Here S X D P ((16, j) :: stk) j := hL.here hj
  exact .refN r16 ((J.choiceR (h₁ := false) (h₂ := h₁ || h₂) (text_no hh (by rw [hb]; simp))
    (.choiceR (h₁ := false) (h₂ := h₁ || h₂) (comment_no hh (by rw [hb]; simp))
    (.choiceR (h₁ := false) (h₂ := h₁ || h₂) (element_no hh (by rw [hb]; simp))
    (.choiceR (.refN r65 h1) h2)))).flag (by simp))

/-- No node begins with a continuation or closing tag of a block (sec-fragments): the failures are
    where the marker is. -/
theorem node_marker (hA : Answers S X) (hL : Low S X D pm P) {u : Nat} (hb : S[j]? = some 123)
    (hw : WsRun S (j + 1) u) (hr : Reserved S u) (hn : S[u]? ≠ some 35) (hu : u < pm) :
    J S X P T stk (.ref 16) j Γ none false := by
  have hj : j < pm := by have := hw.1; omega
  refine (node_of_block (h₁ := false) (h₂ := false) hL hj hb ?_ (tags_no (D := D) hA hb hw hr
    (fun _ _ _ hd _ => hL.low _ _ _ hu hd) (by simp))).flag (by simp)
  exact .choiceR (h₁ := false) (h₂ := false) (.refN r66 (tag_marker hL hb hw hn hu))
    (.choiceR (h₁ := false) (h₂ := false) (.refN r71 (tag_marker hL hb hw hn hu))
    (.choiceR (h₁ := false) (h₂ := false) (.refN r79 (tag_marker hL hb hw hn hu))
    (.choiceR (h₁ := false) (h₂ := false) (.refN r77 (tag_marker hL hb hw hn hu))
      (.refN r87 (tag_marker hL hb hw hn hu)))))

/-! ## The content of an open construct -/

theorem content_rule (L : Level) : grammar.rules[L.content]? = some (.star L.iter) := by
  cases L with
  | root => exact r6
  | fam n => revert n; decide +kernel
  | _ => exact r15

/-- `LevelDead` for the whole content (sec-fragments). -/
theorem LevelDead.run {L : Level} (x : LevelDead S X P T pm L Γ j j) {s₁ s₂ s₃ : Stk}
    (h1 : Ctx pm L.kind s₁) (h2 : Ctx pm L.kind s₂) (h3 : Ctx pm L.kind s₃) :
    ∃ e h₁ h₂, J S X P T s₁ (.ref L.content) j Γ (some (e, Γ)) h₁ ∧
      EndDead S X P T L s₂ s₃ e Γ h₂ ∧ (h₁ || h₂) = true := by
  obtain ⟨e, h₁, h₂, h4, h5, h6⟩ := x _ _ _ h1 h2 h3
  exact ⟨e, h₁, h₂, .refS (content_rule L) h4, h5, h6⟩

/-- The content of a construct without optional clauses, then its end (sec-blocks-syntax,
    sec-elements-syntax). -/
theorem LevelDead.closed {L : Level} (x : LevelDead S X P T pm L Γ j j) {c : Expr}
    (hc : L.clauses = none) (hd : L.close = some c) (hs : Ctx pm L.kind stk) :
    J S X P T stk (.seq (.ref L.content) c) j Γ none true := by
  obtain ⟨e, h₁, h₂, h4, ⟨e₂, h3, h5, h6, h7, h8⟩, h9⟩ := x.run hs hs hs
  rw [hc] at h6; rw [hd] at h7
  obtain ⟨rfl, rfl⟩ := h6
  exact (J.seq h4 h7).flag (by intro _; rw [← h9, h8]; simp)

/-- The content of a block, then its optional clauses and its closing tag (sec-blocks-syntax). -/
theorem LevelDead.clauses {L : Level} (x : LevelDead S X P T pm L Γ j j) {o c : Expr}
    (hc : L.clauses = some o) (hd : L.close = some c) (hs : Ctx pm L.kind stk) :
    J S X P T stk (.seq (.ref L.content) (.seq o c)) j Γ none true := by
  obtain ⟨e, h₁, h₂, h4, ⟨e₂, h3, h5, h6, h7, h8⟩, h9⟩ := x.run hs hs hs
  rw [hc] at h6; rw [hd] at h7
  exact (J.seq h4 (.seq h6 h7)).flag (by intro _; rw [← h9, h8])

/-! ## Opening tags -/

/-- The frame of a block (sec-blocks-syntax-errors). -/
theorem ctx_block {k : Nat} (hs : Base pm stk) (hj : j < pm) (hk : blocks.contains k = true) :
    Ctx pm (kindOfNT k) ((k, j) :: stk) ∧ (kindOfNT k).isBlock = true := by
  have : k = 66 ∨ k = 71 ∨ k = 79 ∨ k = 77 ∨ k = 87 := by
    simp only [blocks, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false,
      decide_eq_true_eq] at hk
    exact hk
  rcases this with rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨⟨hs.push (okFrame_lt rfl hj), kindOf_construct rfl, fun h => by cases h⟩, rfl⟩

theorem lit1_J {c : Nat} {p : Nat × Env} (x : J S X P T stk (.lit [c] false) i Γ (some p) h) :
    S[i]? = some c ∧ p = (i + 1, Γ) := by
  obtain ⟨h1, h2, h3⟩ := lit1_some (j := p.1) (Γ₁ := p.2) x.run
  exact ⟨h1, by rw [← h2, ← h3]⟩

/-- The second code point of the keyword of a block tells the block (sec-blocks-syntax). -/
def secondOf (e : Expr) : Option Nat :=
  match e with
  | .seq _ (.seq _ (.seq (.lit (_ :: c :: _) _) _)) => some c
  | _ => none

/-- **A block whose content cannot be read to its end does not match** (sec-blocks-syntax), for
    every opening tag: after the tag at `j`, the block production fails, and with it every other
    production of a node. -/
theorem block_dead (hA : Answers S X) (hL : Low S X D pm P) {e : Expr} {L : Level} {j' : Nat}
    (ht : BlockTag e L) (hm : Match grammar S X e j Γ (some (j', Γ))) (hB : Before S X D e j Γ j')
    (hj : j' ≤ pm) (hle : j < j') (hd : LevelDead S X P T pm L Γ j' j') :
    NodeDead S X P T pm Γ j := by
  intro stk hs
  -- the text of the tag
  have hx : ∃ u c, S[j]? = some 123 ∧ WsRun S (j + 1) u ∧ S[u]? = some 35 ∧ S[u + 1]? = some c ∧
      u + 1 < j' ∧ secondOf e = some c := by
    have key : ∀ (c d : Nat) cs es e', Match grammar S X (tagExpr (35 :: c :: d :: cs) es e') j Γ (some (j', Γ)) →
        ∃ u c', S[j]? = some 123 ∧ WsRun S (j + 1) u ∧ S[u]? = some 35 ∧ S[u + 1]? = some c' ∧
          u + 1 < j' ∧ some c = some c' := by
      intro c d cs es e' hm
      obtain ⟨u, h1, h2, h3, h4⟩ := tagExpr_some hm
      have hle := Match.le hA.sound h4 rfl
      simp only [List.length_cons] at hle
      exact ⟨u, c, h1, h2, (litAt_cons.mp h3).1, (litAt_cons.mp (litAt_cons.mp h3).2).1, by omega, rfl⟩
    cases ht <;> exact key _ _ _ _ _ hm
  obtain ⟨u, c, hb, hw, hu, hc, hlt, hsec⟩ := hx
  have hne60 : S[j]? ≠ some 60 := by rw [hb]; simp
  have hjp : j < pm := by omega
  refine ⟨?_, omitted_no hne60⟩
  have hs' : Around pm ((65, j) :: (16, j) :: stk) :=
    (hs.push (okFrame_lt rfl hjp) rfl).push (okFrame_other rfl) rfl
  have hJ := hB.within hm
  have hst : ∀ k, okFrame pm (k, j) = true → inStyle ((k, j) :: (65, j) :: (16, j) :: stk) = false :=
    fun k hk => (hs'.base.push hk).style
  have no : ∀ {k c0 c1 : Nat} {cs : List Nat} {e' : Expr},
      grammar.rules[k]? = some (.seq (.lit [123] false) (.seq (.ref 0)
        (.seq (.lit (c0 :: c1 :: cs) false) e'))) → c1 ≠ c →
      J S X P T ((65, j) :: (16, j) :: stk) (.ref k) j Γ none false := by
    intro k c0 c1 cs e' hk hn
    exact keyword_no hL hk hb hw (by rw [hc]; simpa using fun h => hn h.symm) (by omega)
  -- the block itself
  suffices hbl : J S X P T ((65, j) :: (16, j) :: stk) rule65 j Γ none true by
    exact (node_of_block (h₂ := false) hL hjp hb hbl (tags_no (D := D) hA hb hw (.inl hu)
      (fun _ _ _ hd _ => hL.low _ _ _ (by omega) hd) (by simp))).flag (by simp)
  have ch : ∀ {k : Nat} {κ : Kind}, blocks.contains k = true → kindOfNT k = κ →
      Ctx pm κ ((k, j) :: (65, j) :: (16, j) :: stk) := by
    rintro k κ hk rfl
    exact (ctx_block hs'.base hjp hk).1
  cases ht with
  | ifTag =>
    cases hsec
    refine (J.choiceR (h₁ := true) (h₂ := false) (.refN r66 (graft (es := [_, _, _, _, _, _]) hL hj (hst 66 (okFrame_lt rfl hjp))
        (fun i₁ Γ₁ x => ?_) hJ))
      (.choiceR (h₁ := false) (h₂ := false) (no r71 (by omega))
      (.choiceR (h₁ := false) (h₂ := false) (no r79 (by omega))
      (.choiceR (h₁ := false) (h₂ := false) (no r77 (by omega)) (no r87 (by omega)))))).flag (by simp)
    obtain ⟨-, h2⟩ := lit1_J x
    cases h2
    have hc' := ch (k := 66) rfl rfl
    exact (J.seq (x.lift hL hj hc'.base.style) (hd.clauses rfl rfl (ch rfl rfl))).flag (by simp)
  | each =>
    cases hsec
    refine (J.choiceR (h₁ := false) (h₂ := true) (no r66 (by omega))
      (.choiceR (h₁ := true) (h₂ := false) (.refN r71 (graft (es := [_, _, _, _, _, _, _, _, _, _]) hL hj (hst 71 (okFrame_lt rfl hjp))
        (fun i₁ Γ₁ x => ?_) hJ))
      (.choiceR (h₁ := false) (h₂ := false) (no r79 (by omega))
      (.choiceR (h₁ := false) (h₂ := false) (no r77 (by omega)) (no r87 (by omega)))))).flag (by simp)
    obtain ⟨-, h2⟩ := lit1_J x
    cases h2
    have hc' := ch (k := 71) rfl rfl
    exact (J.seq (x.lift hL hj hc'.base.style) (hd.clauses rfl rfl (ch rfl rfl))).flag (by simp)
  | key =>
    cases hsec
    refine (J.choiceR (h₁ := false) (h₂ := true) (no r66 (by omega))
      (.choiceR (h₁ := false) (h₂ := true) (no r71 (by omega))
      (.choiceR (h₁ := false) (h₂ := true) (no r79 (by omega))
      (.choiceR (h₁ := true) (h₂ := false) (.refN r77 (graft (es := [_, _, _, _, _, _]) hL hj (hst 77 (okFrame_lt rfl hjp))
        (fun i₁ Γ₁ x => ?_) hJ)) (no r87 (by omega)))))).flag (by simp)
    obtain ⟨-, h2⟩ := lit1_J x
    cases h2
    have hc' := ch (k := 77) rfl rfl
    exact (J.seq (x.lift hL hj hc'.base.style) (hd.closed rfl rfl (ch rfl rfl))).flag (by simp)
  | snippet =>
    cases hsec
    refine (J.choiceR (h₁ := false) (h₂ := true) (no r66 (by omega))
      (.choiceR (h₁ := false) (h₂ := true) (no r71 (by omega))
      (.choiceR (h₁ := false) (h₂ := true) (no r79 (by omega))
      (.choiceR (h₁ := false) (h₂ := true) (no r77 (by omega))
        (.refN r87 (graft (es := [_, _, _, _, _, _, _, _]) hL hj (hst 87 (okFrame_lt rfl hjp))
        (fun i₁ Γ₁ x => ?_) hJ)))))).flag (by simp)
    obtain ⟨-, h2⟩ := lit1_J x
    cases h2
    have hc' := ch (k := 87) rfl rfl
    exact (J.seq (x.lift hL hj hc'.base.style) (hd.closed rfl rfl (ch rfl rfl))).flag (by simp)
  | await =>
    cases hsec
    refine (J.choiceR (h₁ := false) (h₂ := true) (no r66 (by omega))
      (.choiceR (h₁ := false) (h₂ := true) (no r71 (by omega))
      (.choiceR (h₁ := true) (h₂ := false) (.refN r79 (graft (es := [_, _, _, _, _, _]) hL hj (hst 79 (okFrame_lt rfl hjp))
        (fun i₁ Γ₁ x => ?_) hJ))
      (.choiceR (h₁ := false) (h₂ := false) (no r77 (by omega)) (no r87 (by omega)))))).flag (by simp)
    obtain ⟨h1, h2⟩ := lit1_J x
    cases h2
    refine .refN r80 ((J.choiceR (h₁ := false) (h₂ := true) (.seqNo (jlitHead hL (by rw [h1]; simp) (by omega)))
      (.choiceR (h₁ := false) (h₂ := true) (.seqNo (jlitHead hL (by rw [h1]; simp) (by omega)))
      (.seq (h₁ := false) (h₂ := true) (jlit1 h1) (hd.clauses rfl rfl
        ((ch (k := 79) rfl rfl).push (okFrame_other rfl) rfl (.inl rfl)))))).flag (by simp))
  | awaitThen =>
    cases hsec
    refine (J.choiceR (h₁ := false) (h₂ := true) (no r66 (by omega))
      (.choiceR (h₁ := false) (h₂ := true) (no r71 (by omega))
      (.choiceR (h₁ := true) (h₂ := false) (.refN r79 (graft (es := [_, _, _, _, _, _]) (e := seqTo [_, _] _) hL hj
        (hst 79 (okFrame_lt rfl hjp)) (fun i₁ Γ₁ x => ?_) hJ))
      (.choiceR (h₁ := false) (h₂ := false) (no r77 (by omega)) (no r87 (by omega)))))).flag (by simp)
    have hs80 : Ctx pm .awaitBlock ((80, i₁) :: (79, j) :: (65, j) :: (16, j) :: stk) :=
      (ch (k := 79) rfl rfl).push (okFrame_other rfl) rfl (.inl rfl)
    refine .refN r80 ((J.choiceR (h₁ := true) (h₂ := false) (graft (es := [_, _]) hL hj hs80.base.style
      (fun i₂ Γ₂ y => ?_) x) (.choiceR (h₁ := false) (h₂ := false) ?_ ?_)).flag (by simp))
    · obtain ⟨-, h2⟩ := lit1_J y
      cases h2
      exact (J.seq (y.lift hL hj hs80.base.style) (hd.clauses rfl rfl hs80)).flag (by simp)
    all_goals
      obtain ⟨i₂, Γ₂, h1, h2⟩ := J.split x
      obtain ⟨h3, h4, -⟩ := lit_some h1.run
      have := Match.le hA.sound h2.run rfl
      have h5 := (litAt_cons.mp h3).1
      simp only [List.length_cons] at h4
      exact .seqNo (jlitHead hL (by rw [h5]; simp) (by omega))
  | awaitCatch =>
    cases hsec
    refine (J.choiceR (h₁ := false) (h₂ := true) (no r66 (by omega))
      (.choiceR (h₁ := false) (h₂ := true) (no r71 (by omega))
      (.choiceR (h₁ := true) (h₂ := false) (.refN r79 (graft (es := [_, _, _, _, _, _])
        (e := seqTo [_, _] _) hL hj (hst 79 (okFrame_lt rfl hjp)) (fun i₁ Γ₁ x => ?_) hJ))
      (.choiceR (h₁ := false) (h₂ := false) (no r77 (by omega)) (no r87 (by omega)))))).flag (by simp)
    have hs80 : Ctx pm .awaitBlock ((80, i₁) :: (79, j) :: (65, j) :: (16, j) :: stk) :=
      (ch (k := 79) rfl rfl).push (okFrame_other rfl) rfl (.inl rfl)
    refine .refN r80 ((J.choiceR (h₁ := false) (h₂ := true) ?_ (.choiceR (h₁ := true) (h₂ := false)
      (graft (es := [_, _]) hL hj hs80.base.style (fun i₂ Γ₂ y => ?_) x) ?_)).flag (by simp))
    rotate_left
    · obtain ⟨-, h2⟩ := lit1_J y
      cases h2
      exact (J.seq (y.lift hL hj hs80.base.style) (hd.clauses rfl rfl hs80)).flag (by simp)
    all_goals
      obtain ⟨i₂, Γ₂, h1, h2⟩ := J.split x
      obtain ⟨h3, h4, -⟩ := lit_some h1.run
      have := Match.le hA.sound h2.run rfl
      have h5 := (litAt_cons.mp h3).1
      simp only [List.length_cons] at h4
      exact .seqNo (jlitHead hL (by rw [h5]; simp) (by omega))

/-! ## Continuation tags -/

/-- **A clause whose content cannot be read to its end** (sec-if-block-syntax,
    sec-each-block-syntax, sec-await-block-syntax): after the continuation tag at `b`, the clause
    is read, and the closing tag of the block does not follow it. -/
theorem clause_dead (hA : Answers S X) (hL : Low S X D pm P) {e : Expr} {L L' : Level} {b j' j₀ : Nat}
    (ht : ClauseTag e L L') (hm : Match grammar S X e b Γ (some (j', Γ))) (hB : Before S X D e b Γ j')
    (hj : j' ≤ pm) (hd : LevelDead S X P T pm L' Γ j' j') : LevelDead S X P T pm L Γ j₀ b := by
  intro s₁ s₂ s₃ h1 h2 h3
  have hx : ∃ u, S[b]? = some 123 ∧ WsRun S (b + 1) u ∧ S[u]? = some 58 ∧ u + 5 ≤ j' := by
    have key : ∀ (c d e₁ f : Nat) cs es e',
        Match grammar S X (tagExpr (58 :: c :: d :: e₁ :: f :: cs) es e') b Γ (some (j', Γ)) →
        ∃ u, S[b]? = some 123 ∧ WsRun S (b + 1) u ∧ S[u]? = some 58 ∧ u + 5 ≤ j' := by
      intro c d e₁ f cs es e' hm
      obtain ⟨u, h1, h2, h3, h4⟩ := tagExpr_some hm
      have hle := Match.le hA.sound h4 rfl
      simp only [List.length_cons] at hle
      exact ⟨u, h1, h2, (litAt_cons.mp h3).1, by omega⟩
    cases ht <;> exact key _ _ _ _ _ _ _ hm
  obtain ⟨u, hb, hw, hu, hlt⟩ := hx
  have hn : ∀ stk, J S X P T stk (.ref 16) b Γ none false := fun stk =>
    node_marker hA hL hb hw (.inr (.inl hu)) (by rw [hu]; simp) (by omega)
  have hJ := hB.within hm
  have ps : ∀ {κ : Kind} {s : Stk} {k p : Nat}, Ctx pm κ s → κ.isBlock = true →
      (k != 64 && k != 13 && (k != 3 && k != 18) && !isConstruct k && k != 16) = true → Ctx pm κ ((k, p) :: s) := by
    intro κ s k p hc hk hf
    refine hc.push (okFrame_other hf) ?_ (.inl hk)
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hf
    exact hf.1.2
  -- a clause keyword that differs
  have no : ∀ {k c1 : Nat} {cs : List Nat} {e' : Expr} {stk : Stk},
      grammar.rules[k]? = some (.seq (.lit [123] false) (.seq (.ref 0)
        (.seq (.lit (58 :: c1 :: cs) false) e'))) → S[u + 1]? ≠ some c1 →
      J S X P T stk (.ref k) b Γ none false := by
    intro k c1 cs e' stk hk hn
    exact keyword_no hL hk hb hw hn (by omega)
  cases ht with
  | elseIf =>
    have hc2 := ps (k := 68) (p := b) (ps (k := 67) (p := b) h2 rfl rfl) rfl rfl
    obtain ⟨e, h₁, h₂, h4, ⟨e₂, h5, h6, h7, h8, h9⟩, h10⟩ := hd.run hc2 hc2 h3
    refine ⟨b, false, h₁ || h₂, .starEnd (hn _), ⟨e₂, h₁ || h5, h6, ?_, h8, by rw [h9]; simp [Bool.or_assoc]⟩,
      by simpa using h10⟩
    refine J.optYes (.refS r67 (.choiceL (.refS (Γ₁ := Γ) r68 (graft (es := [_, _, _, _, _, _, _, _]) hL hj
      hc2.base.style (fun i₁ Γ₁ x => ?_) hJ))))
    obtain ⟨-, h2⟩ := lit1_J x
    cases h2
    exact (J.seq (x.lift hL hj hc2.base.style) (.seq h4 h7)).flag (by simp)
  | ifElse =>
    have hc2 := ps (k := 69) (p := b) (ps (k := 67) (p := b) h2 rfl rfl) rfl rfl
    have hc3 := ps (k := 68) (p := b) (ps (k := 67) (p := b) h2 rfl rfl) rfl rfl
    obtain ⟨e, h₁, h₂, h4, ⟨e₂, h5, h6, ⟨h7, h7'⟩, h8, h9⟩, h10⟩ := hd.run hc2 hc2 h3
    subst h7 h7'
    refine ⟨b, false, h₁ || h₂, .starEnd (hn _), ⟨_, h₁, h6, ?_, h8, by rw [h9]; simp⟩,
      by simpa using h10⟩
    refine J.optYes (.refS r67 ((J.choiceR (h₁ := false) (h₂ := h₁) ?_ (.refS (Γ₁ := Γ) r69
      (graft (es := [_, _, _, _]) hL hj hc2.base.style (fun i₁ Γ₁ x => ?_) hJ))).flag (by simp)))
    · -- `{:else if` is tried first
      refine .refN r68 (graft (es := [_, _, _]) (e := seqTo [_] _) hL hj hc3.base.style (fun i₁ Γ₁ x => ?_) hJ)
      obtain ⟨i₂, Γ₂, x1, x2⟩ := J.split x
      obtain ⟨hr, hΓ⟩ := ws_some x1.run
      obtain ⟨h1, h2⟩ := lit1_J x2
      cases h2
      rcases Nat.lt_or_eq_of_le hr.1 with hlt' | rfl
      · exact (J.seq (h₁ := false) (h₂ := false) (jreq hr hlt' (hL.cls (by omega)) (by simp))
          (.seqNo (jlitHead hL (by rw [h1]; simp) (by omega)))).flag (by simp)
      · exact .seqNo (jreqNo (not_ws h1 rfl) (hL.cls (by omega)) (by simp))
    · obtain ⟨-, h2⟩ := lit1_J x
      cases h2
      exact (J.seq (x.lift hL hj hc2.base.style) h4).flag (by simp)
  | eachElse =>
    have hc2 := ps (k := 75) (p := b) h2 rfl rfl
    obtain ⟨e, h₁, h₂, h4, ⟨e₂, h5, h6, ⟨h7, h7'⟩, h8, h9⟩, h10⟩ := hd.run hc2 hc2 h3
    subst h7 h7'
    refine ⟨b, false, h₁ || h₂, .starEnd (hn _), ⟨_, h₁, h6, ?_, h8, by rw [h9]; simp⟩,
      by simpa using h10⟩
    refine J.optYes (.refS (Γ₁ := Γ) r75 (graft (es := [_, _, _, _]) hL hj
      hc2.base.style (fun i₁ Γ₁ x => ?_) hJ))
    obtain ⟨-, h2⟩ := lit1_J x
    cases h2
    exact (J.seq (x.lift hL hj hc2.base.style) h4).flag (by simp)
  | thenFirst =>
    have hc2 := ps (k := 82) (p := b) h2 rfl rfl
    obtain ⟨e, h₁, h₂, h4, ⟨e₂, h5, h6, h7, h8, h9⟩, h10⟩ := hd.run hc2 h2 h3
    refine ⟨b, false, h₁ || h₂, .starEnd (hn _), ⟨e₂, h₁ || h5, h6, ?_, h8, by rw [h9]; simp [Bool.or_assoc]⟩,
      by simpa using h10⟩
    refine J.optYes (.choiceL (.seq (.refS (Γ₁ := Γ) r82 (graft (es := [_, _, _]) hL hj
      hc2.base.style (fun i₁ Γ₁ x => ?_) hJ)) h7))
    obtain ⟨rfl, -⟩ := ref_some r84 x.run
    exact (J.seq (x.lift hL hj hc2.base.style) h4).flag (by simp)
  | thenSecond =>
    have hc2 := ps (k := 82) (p := b) h2 rfl rfl
    obtain ⟨e, h₁, h₂, h4, ⟨e₂, h5, h6, ⟨h7, h7'⟩, h8, h9⟩, h10⟩ := hd.run hc2 hc2 h3
    subst h7 h7'
    refine ⟨b, false, h₁ || h₂, .starEnd (hn _), ⟨_, h₁, h6, ?_, h8, by rw [h9]; simp⟩,
      by simpa using h10⟩
    refine J.optYes (.refS (Γ₁ := Γ) r82 (graft (es := [_, _, _]) hL hj
      hc2.base.style (fun i₁ Γ₁ x => ?_) hJ))
    obtain ⟨rfl, -⟩ := ref_some r84 x.run
    exact (J.seq (x.lift hL hj hc2.base.style) h4).flag (by simp)
  | catchFirst =>
    have hc2 := ps (k := 83) (p := b) h2 rfl rfl
    obtain ⟨e, h₁, h₂, h4, ⟨e₂, h5, h6, h7, h8, h9⟩, h10⟩ := hd.run hc2 h2 h3
    refine ⟨b, false, h₁ || h₂, .starEnd (hn _), ⟨e₂, h₁ || h5, h6, ?_, h8, by rw [h9]; simp [Bool.or_assoc]⟩,
      by simpa using h10⟩
    have hc1 : S[u + 1]? ≠ some 116 := by
      obtain ⟨u', -, hw', hl, -⟩ := tagExpr_some hm
      cases hw.unique hw'
      rw [(litAt_cons.mp (litAt_cons.mp hl).2).1]; simp
    refine J.optYes ((J.choiceR (h₁ := false) (h₂ := h₁ || h5) (.seqNo (no r82 hc1)) (.seq
      (.refS (Γ₁ := Γ) r83 (graft (es := [_, _, _]) hL hj
      hc2.base.style (fun i₁ Γ₁ x => ?_) hJ)) h7)).flag (by simp))
    obtain ⟨rfl, -⟩ := ref_some r84 x.run
    exact (J.seq (x.lift hL hj hc2.base.style) h4).flag (by simp)
  | catchSecond =>
    have hc2 := ps (k := 83) (p := b) h2 rfl rfl
    obtain ⟨e, h₁, h₂, h4, ⟨e₂, h5, h6, ⟨h7, h7'⟩, h8, h9⟩, h10⟩ := hd.run hc2 hc2 h3
    subst h7 h7'
    refine ⟨b, false, h₁ || h₂, .starEnd (hn _), ⟨_, h₁, h6, ?_, h8, by rw [h9]; simp⟩,
      by simpa using h10⟩
    refine J.optYes (.refS (Γ₁ := Γ) r83 (graft (es := [_, _, _]) hL hj
      hc2.base.style (fun i₁ Γ₁ x => ?_) hJ))
    obtain ⟨rfl, -⟩ := ref_some r84 x.run
    exact (J.seq (x.lift hL hj hc2.base.style) h4).flag (by simp)

end SvelteSyntax.Pkg09ControlFlow01
