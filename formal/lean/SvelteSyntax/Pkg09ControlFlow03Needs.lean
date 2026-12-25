/-
  Annex D.4 (SvelteSyntax), work package 09-control-flow-03: the converse of `complete`
  (`Pkg09ControlFlow03Whole.lean`): an accepted source text has, at every place where a fragment is being
  read, a rest that completes the open constructs. With both, a source text with a block is accepted
  exactly when what stands after the block completes the constructs around it (if.syntax,
  each.syntax, key.syntax, await.syntax), and `RestOf` leaves out no way to go on.
-/
import SvelteSyntax.Pkg09ControlFlow03Whole

namespace SvelteSyntax.Pkg09ControlFlow03

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.Pkg00Front01
open SvelteSyntax.Pkg09ControlFlow01 hiding Opened
open SvelteSyntax.Pkg10TemplateTags01 (noStart_sound star_step)

variable {S : Array Nat} {X : Ext} {Γ Γ' : Env} {i j k b e n a : Nat} {L L' : Level} {stk : Stk}

/-! ## Items leave the environment -/

theorem starΓ {x : Expr} (hx : ∀ {i j Γ Γ'}, Match grammar S X x i Γ (some (j, Γ')) → Γ' = Γ) {y : Expr} {r}
    (h : Match grammar S X y i Γ r) (hy : y = .star x) : ∀ {j Γ'}, r = some (j, Γ') → Γ' = Γ := by
  induction h with
  | starDone _ => intro _ _ hr; cases hr; rfl
  | starStep h1 _ _ ih => intro _ _ hr; cases hy; exact (ih rfl hr).trans (hx h1)
  | _ => cases hy

theorem refΓ {m : Nat} (h : Match grammar S X (.ref m) i Γ (some (j, Γ'))) : Γ' = Γ := by
  generalize hr : some (j, Γ') = r at h
  cases h with
  | @ref _ _ _ _ r _ _ => cases r <;> simp at hr; exact hr.2

theorem notΓ {x : Expr} (h : Match grammar S X (.not x) i Γ (some (j, Γ'))) : Γ' = Γ := by
  generalize hr : some (j, Γ') = r at h
  cases h with
  | @not _ _ _ r _ => cases r <;> simp at hr; exact hr.2

theorem iterΓ (h : Match grammar S X L.iter i Γ (some (j, Γ'))) : Γ' = Γ := by
  cases L with
  | root =>
    cases h with
    | choiceOk h => exact refΓ h
    | choiceNext _ h =>
      cases h with
      | choiceOk h => exact refΓ h
      | choiceNext _ h => obtain ⟨_, _, h1, h2⟩ := seq_some h; exact (refΓ h2).trans (notΓ h1)
  | fam n =>
    obtain ⟨_, _, h1, h⟩ := seq_some h
    obtain ⟨_, _, h2, h3⟩ := seq_some h
    exact (refΓ h3).trans ((starΓ refΓ h2 rfl rfl).trans (notΓ h1))
  | _ => exact refΓ h

/-! ## A content has a failure at its end -/

theorem cls_none {neg : Bool} {rs : List (Nat × Nat)} (h : Match grammar S X (.cls neg rs) i Γ none) : clsStep S neg rs i = none := by
  generalize hr : (none : Option (Nat × Env)) = r at h
  cases h with
  | cls =>
    cases hc : clsStep S neg rs i with
    | none => rfl
    | some _ => rw [hc] at hr; cases hr

/-- Where no node is read, the class of a text fails (sec-fragments-syntax). -/
theorem node_hit (h : Match grammar S X (.ref 16) i Γ none) : J S X anyFail anyFail stk (.ref 16) i Γ none true := by
  have h' := ref_none r16 h
  cases h' with
  | choiceNext h1 h2 =>
    have h3 := ref_none r17 h1
    refine .refN r16 ((J.choiceR (h₁ := true) (h₂ := false) (.refN r17 ?_) (ofRun h2)).flag (by simp))
    cases h3 with
    | plus h3 =>
      cases h3 with
      | seqFail h4 =>
        exact .plus (.seqNo (.clsNo (cls_none h4) trivial fun _ => trivial))
      | seqOk _ h5 => exact absurd rfl (star_some h5)
where
  star_some {x : Expr} {i : Nat} {Γ : Env} {r} (h : Match grammar S X (.star x) i Γ r) : r ≠ none := by
    generalize hx : Expr.star x = y at h
    induction h with
    | starDone _ => simp
    | starStep _ _ _ ih => exact ih hx
    | _ => cases hx

theorem iter_hit (h : Match grammar S X L.iter i Γ none) : J S X anyFail anyFail stk L.iter i Γ none true := by
  have guard : ∀ {c : Nat} {y : Expr}, Match grammar S X (.seq (.not (.ref c)) y) i Γ none →
      (Match grammar S X y i Γ none → J S X anyFail anyFail stk y i Γ none true) →
      J S X anyFail anyFail stk (.seq (.not (.ref c)) y) i Γ none true := by
    intro c y h hy
    cases h with
    | seqFail h =>
      generalize hr : (none : Option (Nat × Env)) = r at h
      cases h with
      | @not _ _ _ r h =>
        cases r with
        | none => simp at hr
        | some p => exact .seqNo (.notNo h trivial fun _ => trivial)
    | seqOk h1 h2 =>
      generalize hr : some (_, _) = r at h1
      cases h1 with
      | @not _ _ _ r h =>
        cases r with
        | some p => simp at hr
        | none =>
          simp only [Option.isSome_none, Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at hr
          obtain ⟨rfl, rfl⟩ := hr
          exact (J.seq (.notOk h) (hy h2)).flag (by simp)
  cases L with
  | root =>
    cases h with
    | choiceNext h1 h =>
      cases h with
      | choiceNext h2 h =>
        exact (J.choiceR (ofRun h1) (.choiceR (ofRun h2) (guard h node_hit))).flag (by simp)
  | fam n =>
    refine guard h fun h => ?_
    cases h with
    | seqFail h => exact absurd rfl (node_hit.star_some h)
    | seqOk h1 h2 => exact (J.seq (ofRun h1) (node_hit h2)).flag (by simp)
  | _ => exact node_hit h

theorem content_hit {x : Expr} {p} (hx : x = .star L.iter) (h : Match grammar S X x i Γ (some p)) :
    J S X anyFail anyFail stk (.star L.iter) i Γ (some p) true := by
  generalize hr : some p = r at h
  induction h with
  | starDone h => cases hx; cases hr; exact .starEnd (iter_hit h)
  | starStep h1 _ _ ih => cases hx; exact (J.starNext (ofRun h1) (ih rfl hr)).flag (by simp)
  | _ => cases hx

/-! ## The end of a construct -/

theorem ref_total (hA : Answers S X) {m : Nat} (hn : m < grammar.rules.size) (hi : i ≤ S.size) :
    Match grammar S X (.ref m) i Γ none ∨ ∃ j, Match grammar S X (.ref m) i Γ (some (j, Γ)) := by
  obtain ⟨r, hr, -⟩ := Match.total grammar_wellFormed hA.sound hn hi Γ
  cases r with
  | none => exact .inl hr
  | some p =>
    obtain ⟨j, Γ₁⟩ := p
    obtain ⟨rfl, -⟩ := ref_some (Array.getElem?_eq_getElem hn) hr
    exact .inr ⟨j, hr⟩

/-- The optional clauses of a block are read, or left out (sec-if-block-syntax, sec-each-block-syntax,
    sec-await-block-syntax). -/
theorem clauses_total (hA : Answers S X) (hi : i ≤ S.size) {o : Expr} (ho : L.clauses = some o) :
    ∃ m, Match grammar S X o i Γ (some (m, Γ)) := by
  have hs : ∀ m ∈ [67, 75, 82, 83], m < grammar.rules.size := by decide +kernel
  have one : ∀ m ∈ [67, 75, 82, 83], ∀ {i}, i ≤ S.size → ∃ k, Match grammar S X (.opt (.ref m)) i Γ (some (k, Γ)) := by
    intro m hm i hi
    rcases ref_total (Γ := Γ) hA (hs m hm) hi with h | ⟨k, h⟩
    · exact ⟨i, .optNone h⟩
    · exact ⟨k, .optOk h⟩
  have two : ∀ m ∈ [67, 75, 82, 83], ∀ m' ∈ [67, 75, 82, 83], Match grammar S X (.seq (.ref m) (.opt (.ref m'))) i Γ none ∨
      ∃ k, Match grammar S X (.seq (.ref m) (.opt (.ref m'))) i Γ (some (k, Γ)) := by
    intro m hm m' hm'
    rcases ref_total (Γ := Γ) hA (hs m hm) hi with h | ⟨k, h⟩
    · exact .inl (.seqFail h)
    · obtain ⟨k', h'⟩ := one m' hm' (Match.bound hA.sound h hi rfl)
      exact .inr ⟨k', .seqOk h h'⟩
  cases L <;> cases ho
  · exact one 67 (by simp) hi
  · exact one 75 (by simp) hi
  · rcases two 82 (by simp) 83 (by simp) with h | ⟨k, h⟩
    · rcases two 83 (by simp) 82 (by simp) with h' | ⟨k, h'⟩
      · exact ⟨i, .optNone (.choiceNext h h')⟩
      · exact ⟨k, .optOk (.choiceNext h h')⟩
    · exact ⟨k, .optOk (.choiceOk h)⟩
  · exact one 82 (by simp) hi
  · exact one 83 (by simp) hi

/-- The end of a construct is read, or fails (sec-blocks-syntax, sec-elements-syntax). -/
theorem close_total (hA : Answers S X) (hi : i ≤ S.size) {c : Expr} (hc : L.close = some c) :
    Match grammar S X c i Γ none ∨ ∃ k, Match grammar S X c i Γ (some (k, Γ)) := by
  have hs : ∀ m ∈ [24, 31, 70, 76, 78, 85, 88], m < grammar.rules.size := by decide +kernel
  have r : ∀ m ∈ [24, 31, 70, 76, 78, 85, 88], _ := fun m hm => ref_total (S := S) (X := X) (i := i) (Γ := Γ) hA (hs m hm) hi
  have ch : ∀ {x y : Expr}, (Match grammar S X x i Γ none ∨ ∃ k, Match grammar S X x i Γ (some (k, Γ))) →
      (Match grammar S X y i Γ none ∨ ∃ k, Match grammar S X y i Γ (some (k, Γ))) →
      (Match grammar S X (.choice x y) i Γ none ∨ ∃ k, Match grammar S X (.choice x y) i Γ (some (k, Γ))) := by
    rintro x y (h | ⟨k, h⟩) h'
    · exact h'.imp (.choiceNext h) fun ⟨k, h'⟩ => ⟨k, .choiceNext h h'⟩
    · exact .inr ⟨k, .choiceOk h⟩
  cases L with
  | root => cases hc
  | options =>
    cases hc
    cases hl : litAt S false [60, 47, 115, 118, 101, 108, 116, 101, 58, 111, 112, 116, 105, 111, 110, 115] i with
    | false => exact .inl (.seqFail (lit_norun hl))
    | true =>
      obtain ⟨u, hu⟩ := exists_run (S := S) (i + 16)
      have h2 : Match grammar S X (.ref 0) (i + 16) Γ (some (u, Γ)) := (optional_iff _ _ _).mpr ⟨u, rfl, hu⟩
      cases hg : litAt S false [62] u with
      | false => exact .inl (.seqOk (lit_run hl) (.seqOk h2 (lit_norun hg)))
      | true => exact .inr ⟨u + 1, .seqOk (lit_run hl) (.seqOk h2 (lit_run hg))⟩
  | tagged => cases hc; exact r 24 (by simp)
  | plain => cases hc; exact ch (r 24 (by simp)) (r 31 (by simp))
  | fam n =>
    cases hc
    refine ch (r 24 (by simp)) (ch ?_ (r 31 (by simp)))
    rcases ref_total (Γ := Γ) hA ((by decide +kernel : ∀ m : Fin 10, 34 + m.val < grammar.rules.size) n) hi with h | ⟨k, h⟩
    · exact .inl (Match.and (r := none) h)
    · exact .inr ⟨i, Match.and (r := some _) h⟩
  | ifMain | ifElse => cases hc; exact r 70 (by simp)
  | eachMain | eachElse => cases hc; exact r 76 (by simp)
  | key => cases hc; exact r 78 (by simp)
  | snippet => cases hc; exact r 88 (by simp)
  | awaitBoth | awaitThen | awaitCatch | awaitDone => cases hc; exact r 85 (by simp)

/-- A construct ends at one place (sec-match). -/
theorem TailAt.unique {k' : Nat} (h : TailAt S X L Γ e k) (h' : TailAt S X L Γ e k') : k = k' := by
  unfold TailAt at h h'
  cases hc : L.close with
  | none => rw [hc] at h h'; exact h.trans h'.symm
  | some c =>
    rw [hc] at h h'
    obtain ⟨m, h1, h2⟩ := h
    obtain ⟨m', h1', h2'⟩ := h'
    have : m = m' := by
      cases ho : L.clauses with
      | none => rw [ho] at h1 h1'; exact h1.trans h1'.symm
      | some o => rw [ho] at h1 h1'; simpa using h1.det h1'
    subst this
    simpa using h2.det h2'

/-- Where a construct is opened, the construct around it does not end (sec-blocks-syntax,
    sec-elements-syntax). -/
theorem no_tail {pm : Nat} (ho : Opener S b pm) (he : Enter S X L Γ b) (h : TailAt S X L Γ b k) : L = .root ∧ b ≠ S.size := by
  obtain ⟨m, _, _, h1, h2, -⟩ := opener_end (P := anyFail) (T := anyFail) (D := noDecl) low ho he [] []
  unfold TailAt at h
  cases hc : L.close with
  | none =>
    have hL : L = .root := by cases L <;> first | rfl | cases hc
    subst hL
    rcases ho with ⟨h, -⟩ | ⟨h, -⟩ <;> exact ⟨rfl, Nat.ne_of_lt (Array.getElem?_eq_some_iff.mp h).1⟩
  | some c =>
    rw [hc] at h h2
    obtain ⟨m', h1', h2'⟩ := h
    have : m' = m := by
      cases ho : L.clauses with
      | none => rw [ho] at h1 h1'; exact h1'.trans h1.1.symm
      | some o => rw [ho] at h1 h1'; simpa using h1'.det h1.run
    subst this
    cases h2.run.det h2'

/-! ## An accepted source text -/

theorem Within.root_end {j₀ : Nat} {E} (x : Within S X L Γ j₀ b j E) (hL : L = .root) {q k} : E q k → k = S.size := by
  induction x with
  | root => exact id
  | item _ _ ih => exact ih hL
  | omitted => cases hL
  | block _ _ h _ => subst hL; cases h
  | clause _ h _ => subst hL; cases h
  | element _ _ _ _ h => subst hL; cases h
  | options => cases hL

theorem tail_of_iter {m : Nat} (he : Enter S X L Γ b) (h : Match grammar S X L.iter b Γ (some (m, Γ')))  :
    Match grammar S X (itemTail L) b Γ (some (m, Γ')) := by
  have gd : ∀ {c : Nat} {y : Expr} {r}, Match grammar S X (.ref c) b Γ none →
      Match grammar S X (.seq (.not (.ref c)) y) b Γ r → Match grammar S X y b Γ r := by
    intro c y r h0 h
    have h1 : Match grammar S X (.not (.ref c)) b Γ (some (b, Γ)) := Match.not (r := none) h0
    cases h with
    | seqFail h => cases h.det h1
    | seqOk h2 h3 => cases h2.det h1; exact h3
  cases L with
  | fam n => exact gd he h
  | root =>
    obtain ⟨h1, h2⟩ := raw_none he
    cases h with
    | choiceOk h => cases h.det h1
    | choiceNext _ h =>
      cases h with
      | choiceOk h => cases h.det h2
      | choiceNext _ h => exact gd he h
  | _ => exact h

/-- **In an accepted source text, the rest completes the open constructs** (sec-fragments-syntax,
    sec-elements-syntax, sec-blocks-syntax, notation.grammar.whole-input), at every place where a fragment
    is being read. -/
theorem needs (hA : Answers S X) {j₀ : Nat} {E} (x : Within S X L Γ j₀ b j E)
    (hacc : ∃ Γ, Match grammar S X (.ref goal) 0 [] (some (S.size, Γ))) :
    RestOf S X L Γ E b ∧ ∀ m, Match grammar S X (itemTail L) b Γ (some (m, Γ)) →
      Match grammar S X (itemTail L) j Γ (some (m, Γ)) := by
  -- the end of a construct whose content is being read
  have inner : ∀ {L' Γ j₀ i E}, Within S X L' Γ j₀ i i E → j₀ = i → i ≤ S.size →
      ∃ e k, Match grammar S X (.ref L'.content) i Γ (some (e, Γ)) ∧ TailAt S X L' Γ e k := by
    intro L' Γ j₀ i E x hj hi
    subst hj
    have hsz : L'.content < grammar.rules.size := (Array.getElem?_eq_some_iff.mp (content_rule L')).1
    rcases ref_total (Γ := Γ) hA hsz hi with h | ⟨e, h⟩
    · exact absurd rfl (node_hit.star_some (ref_none (content_rule L') h))
    · apply Classical.byContradiction
      intro hn
      have hno : ∀ k, ¬ TailAt S X L' Γ e k := fun k hk => hn ⟨e, k, h, hk⟩
      have he := Match.bound hA.sound h hi rfl
      obtain ⟨-, Γ₁, hs⟩ := ref_some (content_rule L') h
      have hroot : L' ≠ .root := by rintro rfl; exact hno e rfl
      obtain ⟨c, hc⟩ : ∃ c, L'.close = some c := by cases L' <;> first | exact absurd rfl hroot | exact ⟨_, rfl⟩
      have hd : LevelDead S X anyFail anyFail (S.size + 2) L' Γ j₀ j₀ := by
        intro s₁ s₂ s₃ _ _ _
        have hΓ : Γ₁ = Γ := by
          exact starΓ iterΓ hs rfl rfl
        subst hΓ
        refine ⟨e, true, false, content_hit rfl hs, ?_, rfl⟩
        unfold TailAt at hno
        cases ho : L'.clauses with
        | none =>
          refine ⟨e, false, false, by simp [ho], ?_, rfl⟩
          rw [hc]
          rcases close_total (Γ := Γ₁) hA he hc with h | ⟨k, h⟩
          · exact ofRun h
          · exact absurd (by rw [hc]; exact ⟨e, by rw [ho], h⟩) (hno k)
        | some o =>
          obtain ⟨m, hm⟩ := clauses_total (Γ := Γ₁) hA he ho
          refine ⟨m, false, false, by simpa [ho] using ofRun hm, ?_, rfl⟩
          rw [hc]
          rcases close_total (Γ := Γ₁) hA (Match.bound hA.sound hm he rfl) hc with h | ⟨k, h⟩
          · exact ofRun h
          · exact absurd (by rw [hc]; exact ⟨m, by rw [ho]; exact hm, h⟩) (hno k)
      obtain ⟨e', he', hr⟩ := (dead_of_inside hA low x.inside).2.2.2 (by omega) hd
      obtain ⟨Γ₂, hacc⟩ := hacc
      have := hacc.det hr.run
      simp only [Option.some.injEq, Prod.mk.injEq] at this
      exact he' this.1.symm
  -- a construct from `j` to `k`, in the content of `L`
  have outer : ∀ {L Γ j₀ b j k E} {q : Prop}, Within S X L Γ j₀ b j E → Enter S X L Γ b → Opener S j (S.size + 2) →
      j ≤ S.size → RestOf S X L Γ E b →
      (∀ m, Match grammar S X (itemTail L) b Γ (some (m, Γ)) → Match grammar S X (itemTail L) j Γ (some (m, Γ))) →
      Match grammar S X (.ref NT.Node) j Γ (some (k, Γ)) →
      (q → Match grammar S X (.ref NT.RegularElementOmittedEnd) j Γ (some (k, Γ))) →
      (¬ q → Match grammar S X (.ref NT.RegularElementOmittedEnd) j Γ none) → After S X L Γ E q k := by
    intro L Γ j₀ b j k E q x he ho hj hr hin hn h1 h2
    have hob : Opener S b (S.size + 2) := by
      rcases (dead_of_inside (pm := S.size + 2) hA low x.inside).2.1 with h | h
      · rw [h]; exact ho
      · exact h.mono (by omega)
    obtain ⟨e, k', h3, h4, h5⟩ := hr
    obtain ⟨-, Γ₁, hs⟩ := ref_some (content_rule L) h3
    obtain ⟨m, hm⟩ : ∃ m, Match grammar S X L.iter b Γ (some (m, Γ)) := by
      generalize hr : some (e, Γ₁) = r at hs
      cases hs with
      | starDone _ =>
        cases hr
        obtain ⟨rfl, hb⟩ := no_tail hob he h4
        cases h4
        exact absurd (x.root_end rfl h5) hb
      | starStep h _ => exact ⟨_, by cases iterΓ h; exact h⟩
    have hrm : RestOf S X L Γ E m :=
      ⟨e, k', (Pkg10TemplateTags01.ref_star_step (content_rule L) hm _).mp h3, h4, h5⟩
    have hi := hin m (tail_of_iter he hm)
    by_cases hq : q ∧ ∃ n, L = .fam n
    · obtain ⟨hq, n, rfl⟩ := hq
      refine .inl ⟨⟨n, rfl⟩, hq, m, ?_, hrm⟩
      obtain ⟨_, _, h6, h7⟩ := seq_some hi
      exact .seqOk ((star_step (h1 hq) _).mp h6) h7
    · refine .inr ⟨fun h n hL => hq ⟨h, n, hL⟩, ?_⟩
      have := (itemTail_node (fun ⟨n, hL⟩ => h2 fun h => hq ⟨h, n, hL⟩) hn).det hi
      simp only [Option.some.injEq, Prod.mk.injEq, and_true] at this
      subst this
      exact hrm
  induction x with
  | root =>
    obtain ⟨Γ₁, h⟩ := hacc
    obtain ⟨rfl, -⟩ := ref_some Pkg10TemplateTags01.component_rule h
    exact ⟨⟨S.size, S.size, h, rfl, rfl⟩, fun _ h => h⟩
  | item _ hm ih =>
    obtain ⟨⟨e, k, h1, h2, h3⟩, -⟩ := ih
    exact ⟨⟨e, k, (Pkg10TemplateTags01.ref_star_step (content_rule _) hm _).mp h1, h2, h3⟩, fun _ h => h⟩
  | omitted _ he hm ih =>
    refine ⟨ih.1, fun m h => ?_⟩
    obtain ⟨_, _, h6, h7⟩ := seq_some (ih.2 m h)
    exact .seqOk ((star_step hm _).mp h6) h7
  | @block L Γ j₀ b j j' _ L' E x he hb hm ih =>
    refine ⟨?_, fun _ h => h⟩
    obtain ⟨u, h1, h2, h3⟩ : ∃ u, S[j]? = some 123 ∧ WsRun S (j + 1) u ∧ S[u]? = some 35 := by
      cases hb <;> (obtain ⟨u, h1, h2, h3, -⟩ := tagExpr_some hm; exact ⟨u, h1, h2, (litAt_cons.mp h3).1⟩)
    have hjs := (Array.getElem?_eq_some_iff.mp h1).1
    have hus := (Array.getElem?_eq_some_iff.mp h3).1
    obtain ⟨e, k, h4, h5⟩ := inner (.block x he hb hm) rfl (Match.bound hA.sound hm (by omega) rfl)
    refine ⟨e, k, h4, h5, ?_⟩
    rw [byStart_no (by rintro n rfl; cases hb)]
    exact outer x he (.inl ⟨h1, u, h2, by omega, h3⟩) (by omega) ih.1 ih.2 (block_node hA hb hm h4 h5) False.elim
      (fun _ => noStart_sound h1 4 _ _ (by decide +kernel))
  | @clause L Γ j₀ b j' _ L' E x hc hm ih =>
    refine ⟨?_, fun _ h => h⟩
    have h1 : S[b]? = some 123 := by cases hc <;> exact (tagExpr_some hm).elim fun _ h => h.1
    have hjs := (Array.getElem?_eq_some_iff.mp h1).1
    obtain ⟨e, k, h4, h5⟩ := inner (.clause x hc hm) rfl (Match.bound hA.sound hm (by omega) rfl)
    obtain ⟨h6, h7, h8, h9⟩ := clause_tail hA hc hm h4 h5
    obtain ⟨⟨e', k', h1', h2', h3'⟩, -⟩ := ih
    have := h1'.det h6
    simp only [Option.some.injEq, Prod.mk.injEq, and_true] at this
    subst this
    cases h2'.unique h7
    refine ⟨e, k, h4, h5, ?_⟩
    rw [byStart_no h9]; rwa [byStart_no h8] at h3'
  | @element L Γ j₀ b j n a L' E x he hlt hcm hk hn hst hgt ih =>
    refine ⟨?_, fun _ h => h⟩
    have hx : Opened S X j n a Γ := ⟨hlt, hn, hst, hgt⟩
    obtain ⟨h1, h2⟩ := hx.lts hA
    have has := (Array.getElem?_eq_some_iff.mp hgt).1
    obtain ⟨-, -, c, hc, h47, -⟩ := jname (P := fun _ _ _ => True) (T := fun _ _ _ => True) hn
    obtain ⟨e, k, h4, h5⟩ := inner (.element x he hlt hcm hk hn hst hgt) rfl (by omega)
    obtain ⟨h6, h7, h8⟩ := element_node hA hk hcm hx h4 h5
    exact ⟨e, k, h4, h5, outer x he (.inr ⟨hlt, ⟨c, hc, h47⟩, a, by omega, by omega, .inl hgt⟩) (by omega) ih.1 ih.2 h6
      (fun h => (h7 h).2) h8⟩
  | @options L Γ j₀ b j a E x he hm hc hst hgt ih =>
    refine ⟨?_, fun _ h => h⟩
    have h2 := Match.le hA.sound hst rfl
    have has := (Array.getElem?_eq_some_iff.mp hgt).1
    obtain ⟨_, _, h1, -⟩ := seq_some hm
    obtain ⟨hl, -, -⟩ := lit_some h1
    obtain ⟨e, k, h4, h5⟩ := inner (.options x he hm hc hst hgt) rfl (by omega)
    obtain ⟨h6, h7⟩ := options_node hm hst hgt h4 h5
    refine ⟨e, k, h4, h5, ?_⟩
    rw [byStart_no (by simp)]
    exact outer x he (.inr ⟨(litAt_cons.mp hl).1, ⟨115, (litAt_cons.mp (litAt_cons.mp hl).2).1, by simp⟩,
      a, by omega, by omega, .inl hgt⟩) (by omega) ih.1 ih.2 h6 False.elim (fun _ => h7)

/-- **The source text is accepted exactly when its rest completes the open constructs**
    (notation.grammar.whole-input), at every place where a fragment is being read. -/
theorem accepted_iff (hA : Answers S X) {j₀ : Nat} {E} (x : Within S X L Γ j₀ b b E) (XTs : Option Ext) (D : DeclOracle) :
    syntaxErrorBlk S X XTs D = none ↔ RestOf S X L Γ E b := by
  rw [syntaxErrorBlk_none_iff S X XTs D hA.sound]
  exact ⟨fun h => (needs hA x h).1, (complete hA x).1⟩

end SvelteSyntax.Pkg09ControlFlow03
