/-
  Annex D.4 (SvelteSyntax), work package 09-control-flow-03: the places where a block may stand,
  and that a source text is not matched when a node cannot be read there (if.syntax, each.syntax,
  key.syntax, await.syntax: "MUST reject every other text").

  `Inside S X L Γ j₀ b j`: the content of the construct `L` is being read, the current item of it
  begins at `b`, and `j` is the position in that item. It is `Pkg09ControlFlow01.At`
  (sec-blocks-syntax-errors) without its conditions on the failures before the position
  (`Inside.of_at`): those conditions decide which code a rejected text gets, and the rejection
  itself does not depend on them.

  `dead_of_inside` carries a failure at such a place to the whole source text, through every kind
  of element and block. Its proof has the steps of `Pkg09ControlFlow01.dead_of_at`, with the
  calculus `J` for "every failure is allowed" (`⊤ₚ`), which leaves the results of Match.
-/
import SvelteSyntax.Pkg09ControlFlow01Level

namespace SvelteSyntax.Pkg09ControlFlow03

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.RowsFail SvelteSyntax.Pkg00Front01 SvelteSyntax.Pkg09ControlFlow01

variable {S : Array Nat} {X : Ext} {stk : Stk} {i j pm : Nat} {Γ Γ₁ : Env}
  {r : Option (Nat × Env)} {h : Bool} {a b : Expr}

section
variable (S : Array Nat) (X : Ext)

/-- **A place where a fragment is being read** (sec-fragments-syntax, sec-blocks-syntax-errors
    "innermost open construct"): the text up to `j` read piece by piece from the component root.
    The pieces are whole items of a content (`item`), an element with an omitted end tag
    (`omitted`), and the opening tag of a block (`block`), of a clause (`clause`) or of an element
    (`element`, `options`), after which the content of that construct is being read. -/
inductive Inside : Level → Env → Nat → Nat → Nat → Prop
  | root : Inside .root [] 0 0 0
  | item {L Γ j₀ b b'} : Inside L Γ j₀ b b → Match grammar S X L.iter b Γ (some (b', Γ)) →
      Inside L Γ j₀ b' b'
  | omitted {n Γ j₀ b j j'} : Inside (.fam n) Γ j₀ b j → Enter S X (.fam n) Γ b →
      Match grammar S X (.ref NT.RegularElementOmittedEnd) j Γ (some (j', Γ)) → Inside (.fam n) Γ j₀ b j'
  | block {L Γ j₀ b j j' e L'} : Inside L Γ j₀ b j → Enter S X L Γ b → BlockTag e L' →
      Match grammar S X e j Γ (some (j', Γ)) → Inside L' Γ j' j' j'
  | clause {L Γ j₀ b j' e L'} : Inside L Γ j₀ b b → ClauseTag e L L' →
      Match grammar S X e b Γ (some (j', Γ)) → Inside L' Γ j' j' j'
  | element {L Γ j₀ b j n a L'} : Inside L Γ j₀ b j → Enter S X L Γ b → S[j]? = some 60 →
      litAt S false [60, 33, 45, 45] j = false →
      ElementKind S X j Γ L' → Match grammar S X (.ref NT.ElementName) (j + 1) Γ (some (n, Γ)) →
      Match grammar S X (.ref NT.StartTag) n ((0, slice S (j + 1) n) :: Γ)
        (some (a, (0, slice S (j + 1) n) :: Γ)) → S[a]? = some 62 →
      Inside L' ((0, slice S (j + 1) n) :: Γ) (a + 1) (a + 1) (a + 1)
  | options {L Γ j₀ b j a} : Inside L Γ j₀ b j → Enter S X L Γ b →
      Match grammar S X (.seq (.lit [60, 115, 118, 101, 108, 116, 101, 58, 111, 112, 116, 105, 111, 110, 115]
        false) (.not (.ref NT.ComponentTagNameChar))) j Γ (some (j + 15, Γ)) →
      Match grammar S X (.ref NT.RegularElementComponentName) (j + 1) Γ none →
      Match grammar S X (.ref NT.StartTag) (j + 15) Γ (some (a, Γ)) → S[a]? = some 62 →
      Inside .options Γ (a + 1) (a + 1) (a + 1)

end

/-- The places of package 09-control-flow-01 are places of this kind (sec-blocks-syntax-errors). -/
theorem Inside.of_at {D : DeclOracle} {t : Nat} {L : Level} {j₀ b j : Nat} (h : At S X D t L Γ j₀ b j) :
    Inside S X L Γ j₀ b j := by
  induction h with
  | root => exact .root
  | item _ h1 _ ih => exact .item ih h1
  | omitted _ h1 h2 _ ih => exact .omitted ih h1 h2
  | block _ h1 h2 h3 _ ih => exact .block ih h1 h2 h3
  | clause _ h1 h2 _ ih => exact .clause ih h1 h2
  | element _ h1 h2 h3 h4 h5 h6 _ h7 ih => exact .element ih h1 h2 h3 h4 h5 h6 h7
  | options _ h1 h2 h3 h4 _ h5 ih => exact .options ih h1 h2 h3 h4 h5

/-- Every failure is allowed: with it, `J` is the result of Match (sec-match). -/
abbrev anyFail : FailProp := fun _ _ _ => True

local notation "⊤ₚ" => anyFail

/-- No declaration is rejected: the codes do not matter here. -/
def noDecl : DeclOracle := fun _ => none

theorem low : Low S X noDecl pm ⊤ₚ := ⟨fun _ _ _ _ _ => trivial⟩

theorem ofRun (hm : Match grammar S X a i Γ r) : J S X ⊤ₚ ⊤ₚ stk a i Γ r false :=
  ⟨hm, fun _ _ _ _ => trivial, by simp⟩

/-- What is known of an element that is open: its name from `j + 1` to `n`, and its start tag up to
    the `>` at `a` (sec-elements-syntax). -/
structure Opened (S : Array Nat) (X : Ext) (j n a : Nat) (Γ : Env) : Prop where
  lt : S[j]? = some 60
  name : Match grammar S X (.ref NT.ElementName) (j + 1) Γ (some (n, Γ))
  tag : Match grammar S X (.ref NT.StartTag) n ((0, slice S (j + 1) n) :: Γ)
    (some (a, (0, slice S (j + 1) n) :: Γ))
  gt : S[a]? = some 62

theorem Opened.lts {n a : Nat} (hA : Answers S X) (x : Opened S X j n a Γ) : j + 1 < n ∧ n ≤ a :=
  ⟨(jname (P := fun _ _ _ => True) (T := fun _ _ _ => True) x.name).1, Match.le hA.sound x.tag rfl⟩

/-- The name and the start tag of an open element are read (sec-elements-syntax). -/
theorem Opened.head {n a : Nat} (hA : Answers S X) (hL : Low S X noDecl pm ⊤ₚ) (ha : a + 1 < pm)
    (x : Opened S X j n a Γ) (_ : Around pm stk)
    (hd : J S X ⊤ₚ ⊤ₚ stk b a ((0, slice S (j + 1) n) :: Γ) none h) :
    J S X ⊤ₚ ⊤ₚ stk (.seq (.capture 0 (.ref 22)) (.seq (.ref 55) b)) (j + 1) Γ none h := by
  obtain ⟨h1, h2⟩ := x.lts hA
  have hn := (jname (T := ⊤ₚ) x.name).2.1 stk (hL.cls (by omega))
  exact (J.seq (h₁ := false) (h₂ := h) hn.capture ((J.seq (ofRun x.tag) hd).flag
    (h₁ := h) (by simp))).flag (by simp)

/-- An open element whose content cannot be read to its end (sec-elements-syntax): the part of its
    production after `<`, with the content `L.content` and the end `L.close`. -/
theorem Opened.body {n a : Nat} {L : Level} {c : Expr} (hA : Answers S X) (hL : Low S X noDecl pm ⊤ₚ) (ha : a + 1 < pm) (x : Opened S X j n a Γ) (hs : Ctx pm L.kind stk)
    (hk : L.kind.isBlock = false) (hc : L.clauses = none) (hl : L.close = some c)
    (hd : LevelDead S X ⊤ₚ ⊤ₚ pm L ((0, slice S (j + 1) n) :: Γ) (a + 1) (a + 1)) :
    J S X ⊤ₚ ⊤ₚ stk (.seq (.capture 0 (.ref 22)) (.seq (.ref 55) (.choice (.lit [47, 62] false)
      (.seq (.lit [62] false) (.seq (.ref L.content) c))))) (j + 1) Γ none true := by
  refine x.head hA hL ha (hs.out hk) ((J.choiceR (h₁ := false) (h₂ := true)
    (jlitHead hL (by rw [x.gt]; simp) (by omega)) ?_).flag (by simp))
  exact (J.seq (jlit1 x.gt) (hd.closed hc hl hs)).flag (by simp)

/-- The end of a sequence that matches may be replaced (sec-match step 7). -/
theorem graft {es : List Expr} {e e' : Expr} {p : Nat × Env}
    (hg : ∀ i₁ Γ₁, J S X ⊤ₚ ⊤ₚ [] e i₁ Γ₁ (some p) false → J S X ⊤ₚ ⊤ₚ stk e' i₁ Γ₁ r h) :
    ∀ {i Γ}, J S X ⊤ₚ ⊤ₚ [] (seqTo es e) i Γ (some p) false → J S X ⊤ₚ ⊤ₚ stk (seqTo es e') i Γ r h := by
  induction es with
  | nil => intro i Γ x; exact hg _ _ x
  | cons a es ih =>
    intro i Γ x
    obtain ⟨j, Γ₁, h1, h2⟩ := J.split x
    exact (J.seq (ofRun h1.run) (ih h2)).flag (by simp)

/-- **A block whose content cannot be read to its end does not match** (sec-blocks-syntax), for
    every opening tag: after the tag at `j`, the block production fails, and with it every other
    production of a node. -/
theorem block_dead (hA : Answers S X) (hL : Low S X noDecl pm ⊤ₚ) {e : Expr} {L : Level} {j' : Nat}
    (ht : BlockTag e L) (hm : Match grammar S X e j Γ (some (j', Γ)))
    (hj : j' ≤ pm) (hle : j < j') (hd : LevelDead S X ⊤ₚ ⊤ₚ pm L Γ j' j') :
    NodeDead S X ⊤ₚ ⊤ₚ pm Γ j := by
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
  have hJ := (ofRun hm : J S X ⊤ₚ ⊤ₚ [] _ _ _ _ false)
  have hst : ∀ k, okFrame pm (k, j) = true → inStyle ((k, j) :: (65, j) :: (16, j) :: stk) = false :=
    fun k hk => (hs'.base.push hk).style
  have no : ∀ {k c0 c1 : Nat} {cs : List Nat} {e' : Expr},
      grammar.rules[k]? = some (.seq (.lit [123] false) (.seq (.ref 0)
        (.seq (.lit (c0 :: c1 :: cs) false) e'))) → c1 ≠ c →
      J S X ⊤ₚ ⊤ₚ ((65, j) :: (16, j) :: stk) (.ref k) j Γ none false := by
    intro k c0 c1 cs e' hk hn
    exact keyword_no hL hk hb hw (by rw [hc]; simpa using fun h => hn h.symm) (by omega)
  -- the block itself
  suffices hbl : J S X ⊤ₚ ⊤ₚ ((65, j) :: (16, j) :: stk) rule65 j Γ none true by
    exact (node_of_block (h₂ := false) hL hjp hb hbl (tags_no (D := noDecl) hA hb hw (.inl hu)
      (fun _ _ _ hd _ => hL.low _ _ _ (by omega) hd) (by simp))).flag (by simp)
  have ch : ∀ {k : Nat} {κ : Kind}, blocks.contains k = true → kindOfNT k = κ →
      Ctx pm κ ((k, j) :: (65, j) :: (16, j) :: stk) := by
    rintro k κ hk rfl
    exact (ctx_block hs'.base hjp hk).1
  cases ht with
  | ifTag =>
    cases hsec
    refine (J.choiceR (h₁ := true) (h₂ := false) (.refN r66 (graft (es := [_, _, _, _, _, _])
        (fun i₁ Γ₁ x => ?_) hJ))
      (.choiceR (h₁ := false) (h₂ := false) (no r71 (by omega))
      (.choiceR (h₁ := false) (h₂ := false) (no r79 (by omega))
      (.choiceR (h₁ := false) (h₂ := false) (no r77 (by omega)) (no r87 (by omega)))))).flag (by simp)
    obtain ⟨-, h2⟩ := lit1_J x
    cases h2
    have hc' := ch (k := 66) rfl rfl
    exact (J.seq (ofRun x.run) (hd.clauses rfl rfl (ch rfl rfl))).flag (by simp)
  | each =>
    cases hsec
    refine (J.choiceR (h₁ := false) (h₂ := true) (no r66 (by omega))
      (.choiceR (h₁ := true) (h₂ := false) (.refN r71 (graft (es := [_, _, _, _, _, _, _, _, _, _])
        (fun i₁ Γ₁ x => ?_) hJ))
      (.choiceR (h₁ := false) (h₂ := false) (no r79 (by omega))
      (.choiceR (h₁ := false) (h₂ := false) (no r77 (by omega)) (no r87 (by omega)))))).flag (by simp)
    obtain ⟨-, h2⟩ := lit1_J x
    cases h2
    have hc' := ch (k := 71) rfl rfl
    exact (J.seq (ofRun x.run) (hd.clauses rfl rfl (ch rfl rfl))).flag (by simp)
  | key =>
    cases hsec
    refine (J.choiceR (h₁ := false) (h₂ := true) (no r66 (by omega))
      (.choiceR (h₁ := false) (h₂ := true) (no r71 (by omega))
      (.choiceR (h₁ := false) (h₂ := true) (no r79 (by omega))
      (.choiceR (h₁ := true) (h₂ := false) (.refN r77 (graft (es := [_, _, _, _, _, _])
        (fun i₁ Γ₁ x => ?_) hJ)) (no r87 (by omega)))))).flag (by simp)
    obtain ⟨-, h2⟩ := lit1_J x
    cases h2
    have hc' := ch (k := 77) rfl rfl
    exact (J.seq (ofRun x.run) (hd.closed rfl rfl (ch rfl rfl))).flag (by simp)
  | snippet =>
    cases hsec
    refine (J.choiceR (h₁ := false) (h₂ := true) (no r66 (by omega))
      (.choiceR (h₁ := false) (h₂ := true) (no r71 (by omega))
      (.choiceR (h₁ := false) (h₂ := true) (no r79 (by omega))
      (.choiceR (h₁ := false) (h₂ := true) (no r77 (by omega))
        (.refN r87 (graft (es := [_, _, _, _, _, _, _, _])
        (fun i₁ Γ₁ x => ?_) hJ)))))).flag (by simp)
    obtain ⟨-, h2⟩ := lit1_J x
    cases h2
    have hc' := ch (k := 87) rfl rfl
    exact (J.seq (ofRun x.run) (hd.closed rfl rfl (ch rfl rfl))).flag (by simp)
  | await =>
    cases hsec
    refine (J.choiceR (h₁ := false) (h₂ := true) (no r66 (by omega))
      (.choiceR (h₁ := false) (h₂ := true) (no r71 (by omega))
      (.choiceR (h₁ := true) (h₂ := false) (.refN r79 (graft (es := [_, _, _, _, _, _])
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
      (.choiceR (h₁ := true) (h₂ := false) (.refN r79 (graft (es := [_, _, _, _, _, _]) (e := seqTo [_, _] _) (fun i₁ Γ₁ x => ?_) hJ))
      (.choiceR (h₁ := false) (h₂ := false) (no r77 (by omega)) (no r87 (by omega)))))).flag (by simp)
    have hs80 : Ctx pm .awaitBlock ((80, i₁) :: (79, j) :: (65, j) :: (16, j) :: stk) :=
      (ch (k := 79) rfl rfl).push (okFrame_other rfl) rfl (.inl rfl)
    refine .refN r80 ((J.choiceR (h₁ := true) (h₂ := false) (graft (es := [_, _])
      (fun i₂ Γ₂ y => ?_) x) (.choiceR (h₁ := false) (h₂ := false) ?_ ?_)).flag (by simp))
    · obtain ⟨-, h2⟩ := lit1_J y
      cases h2
      exact (J.seq (ofRun y.run) (hd.clauses rfl rfl hs80)).flag (by simp)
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
        (e := seqTo [_, _] _) (fun i₁ Γ₁ x => ?_) hJ))
      (.choiceR (h₁ := false) (h₂ := false) (no r77 (by omega)) (no r87 (by omega)))))).flag (by simp)
    have hs80 : Ctx pm .awaitBlock ((80, i₁) :: (79, j) :: (65, j) :: (16, j) :: stk) :=
      (ch (k := 79) rfl rfl).push (okFrame_other rfl) rfl (.inl rfl)
    refine .refN r80 ((J.choiceR (h₁ := false) (h₂ := true) ?_ (.choiceR (h₁ := true) (h₂ := false)
      (graft (es := [_, _]) (fun i₂ Γ₂ y => ?_) x) ?_)).flag (by simp))
    rotate_left
    · obtain ⟨-, h2⟩ := lit1_J y
      cases h2
      exact (J.seq (ofRun y.run) (hd.clauses rfl rfl hs80)).flag (by simp)
    all_goals
      obtain ⟨i₂, Γ₂, h1, h2⟩ := J.split x
      obtain ⟨h3, h4, -⟩ := lit_some h1.run
      have := Match.le hA.sound h2.run rfl
      have h5 := (litAt_cons.mp h3).1
      simp only [List.length_cons] at h4
      exact .seqNo (jlitHead hL (by rw [h5]; simp) (by omega))

/-- **A clause whose content cannot be read to its end** (sec-if-block-syntax,
    sec-each-block-syntax, sec-await-block-syntax): after the continuation tag at `b`, the clause
    is read, and the closing tag of the block does not follow it. -/
theorem clause_dead (hA : Answers S X) (hL : Low S X noDecl pm ⊤ₚ) {e : Expr} {L L' : Level} {b j' j₀ : Nat}
    (ht : ClauseTag e L L') (hm : Match grammar S X e b Γ (some (j', Γ)))
    (hj : j' ≤ pm) (hd : LevelDead S X ⊤ₚ ⊤ₚ pm L' Γ j' j') : LevelDead S X ⊤ₚ ⊤ₚ pm L Γ j₀ b := by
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
  have hn : ∀ stk, J S X ⊤ₚ ⊤ₚ stk (.ref 16) b Γ none false := fun stk =>
    node_marker hA hL hb hw (.inr (.inl hu)) (by rw [hu]; simp) (by omega)
  have hJ := (ofRun hm : J S X ⊤ₚ ⊤ₚ [] _ _ _ _ false)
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
      J S X ⊤ₚ ⊤ₚ stk (.ref k) b Γ none false := by
    intro k c1 cs e' stk hk hn
    exact keyword_no hL hk hb hw hn (by omega)
  cases ht with
  | elseIf =>
    have hc2 := ps (k := 68) (p := b) (ps (k := 67) (p := b) h2 rfl rfl) rfl rfl
    obtain ⟨e, h₁, h₂, h4, ⟨e₂, h5, h6, h7, h8, h9⟩, h10⟩ := hd.run hc2 hc2 h3
    refine ⟨b, false, h₁ || h₂, .starEnd (hn _), ⟨e₂, h₁ || h5, h6, ?_, h8, by rw [h9]; simp [Bool.or_assoc]⟩,
      by simpa using h10⟩
    refine J.optYes (.refS r67 (.choiceL (.refS (Γ₁ := Γ) r68 (graft (es := [_, _, _, _, _, _, _, _]) (fun i₁ Γ₁ x => ?_) hJ))))
    obtain ⟨-, h2⟩ := lit1_J x
    cases h2
    exact (J.seq (ofRun x.run) (.seq h4 h7)).flag (by simp)
  | ifElse =>
    have hc2 := ps (k := 69) (p := b) (ps (k := 67) (p := b) h2 rfl rfl) rfl rfl
    have hc3 := ps (k := 68) (p := b) (ps (k := 67) (p := b) h2 rfl rfl) rfl rfl
    obtain ⟨e, h₁, h₂, h4, ⟨e₂, h5, h6, ⟨h7, h7'⟩, h8, h9⟩, h10⟩ := hd.run hc2 hc2 h3
    subst h7 h7'
    refine ⟨b, false, h₁ || h₂, .starEnd (hn _), ⟨_, h₁, h6, ?_, h8, by rw [h9]; simp⟩,
      by simpa using h10⟩
    refine J.optYes (.refS r67 ((J.choiceR (h₁ := false) (h₂ := h₁) ?_ (.refS (Γ₁ := Γ) r69
      (graft (es := [_, _, _, _]) (fun i₁ Γ₁ x => ?_) hJ))).flag (by simp)))
    · -- `{:else if` is tried first
      refine .refN r68 (graft (es := [_, _, _]) (e := seqTo [_] _) (fun i₁ Γ₁ x => ?_) hJ)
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
      exact (J.seq (ofRun x.run) h4).flag (by simp)
  | eachElse =>
    have hc2 := ps (k := 75) (p := b) h2 rfl rfl
    obtain ⟨e, h₁, h₂, h4, ⟨e₂, h5, h6, ⟨h7, h7'⟩, h8, h9⟩, h10⟩ := hd.run hc2 hc2 h3
    subst h7 h7'
    refine ⟨b, false, h₁ || h₂, .starEnd (hn _), ⟨_, h₁, h6, ?_, h8, by rw [h9]; simp⟩,
      by simpa using h10⟩
    refine J.optYes (.refS (Γ₁ := Γ) r75 (graft (es := [_, _, _, _]) (fun i₁ Γ₁ x => ?_) hJ))
    obtain ⟨-, h2⟩ := lit1_J x
    cases h2
    exact (J.seq (ofRun x.run) h4).flag (by simp)
  | thenFirst =>
    have hc2 := ps (k := 82) (p := b) h2 rfl rfl
    obtain ⟨e, h₁, h₂, h4, ⟨e₂, h5, h6, h7, h8, h9⟩, h10⟩ := hd.run hc2 h2 h3
    refine ⟨b, false, h₁ || h₂, .starEnd (hn _), ⟨e₂, h₁ || h5, h6, ?_, h8, by rw [h9]; simp [Bool.or_assoc]⟩,
      by simpa using h10⟩
    refine J.optYes (.choiceL (.seq (.refS (Γ₁ := Γ) r82 (graft (es := [_, _, _]) (fun i₁ Γ₁ x => ?_) hJ)) h7))
    obtain ⟨rfl, -⟩ := ref_some r84 x.run
    exact (J.seq (ofRun x.run) h4).flag (by simp)
  | thenSecond =>
    have hc2 := ps (k := 82) (p := b) h2 rfl rfl
    obtain ⟨e, h₁, h₂, h4, ⟨e₂, h5, h6, ⟨h7, h7'⟩, h8, h9⟩, h10⟩ := hd.run hc2 hc2 h3
    subst h7 h7'
    refine ⟨b, false, h₁ || h₂, .starEnd (hn _), ⟨_, h₁, h6, ?_, h8, by rw [h9]; simp⟩,
      by simpa using h10⟩
    refine J.optYes (.refS (Γ₁ := Γ) r82 (graft (es := [_, _, _]) (fun i₁ Γ₁ x => ?_) hJ))
    obtain ⟨rfl, -⟩ := ref_some r84 x.run
    exact (J.seq (ofRun x.run) h4).flag (by simp)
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
      (.refS (Γ₁ := Γ) r83 (graft (es := [_, _, _]) (fun i₁ Γ₁ x => ?_) hJ)) h7)).flag (by simp))
    obtain ⟨rfl, -⟩ := ref_some r84 x.run
    exact (J.seq (ofRun x.run) h4).flag (by simp)
  | catchSecond =>
    have hc2 := ps (k := 83) (p := b) h2 rfl rfl
    obtain ⟨e, h₁, h₂, h4, ⟨e₂, h5, h6, ⟨h7, h7'⟩, h8, h9⟩, h10⟩ := hd.run hc2 hc2 h3
    subst h7 h7'
    refine ⟨b, false, h₁ || h₂, .starEnd (hn _), ⟨_, h₁, h6, ?_, h8, by rw [h9]; simp⟩,
      by simpa using h10⟩
    refine J.optYes (.refS (Γ₁ := Γ) r83 (graft (es := [_, _, _]) (fun i₁ Γ₁ x => ?_) hJ))
    obtain ⟨rfl, -⟩ := ref_some r84 x.run
    exact (J.seq (ofRun x.run) h4).flag (by simp)

/-- **An element whose content cannot be read to its end does not match** (sec-elements-syntax),
    for every kind of element. -/
theorem element_dead {n a : Nat} {L : Level} (hA : Answers S X) (hL : Low S X noDecl pm ⊤ₚ) (ha : a + 1 < pm) (hk : ElementKind S X j Γ L) (hcm : litAt S false [60, 33, 45, 45] j = false)
    (x : Opened S X j n a Γ)
    (hd : LevelDead S X ⊤ₚ ⊤ₚ pm L ((0, slice S (j + 1) n) :: Γ) (a + 1) (a + 1)) :
    NodeDead S X ⊤ₚ ⊤ₚ pm Γ j := by
  obtain ⟨hn1, hn2⟩ := x.lts hA
  have hlt := x.lt
  have hj : j < pm := by omega
  have hjs : j + 1 ≤ S.size := by have := (Array.getElem?_eq_some_iff.mp hlt).1; omega
  intro stk hs
  have hsn := hs.node hj
  have c25 : Ctx pm .regular ((25, j) :: (21, j) :: (16, j) :: stk) := hsn.element rfl rfl rfl rfl hj
  have c44 : ∀ {stk}, Around pm stk → Ctx pm .regular ((44, j) :: stk) := fun h => h.element rfl rfl rfl rfl hj
  have c117 : Ctx pm .element ((117, j) :: (21, j) :: (16, j) :: stk) := hsn.element rfl rfl rfl rfl hj
  have c118 : Ctx pm .element ((118, j) :: (21, j) :: (16, j) :: stk) := hsn.element rfl rfl rfl rfl hj
  have hne : S[a]? = some 62 := x.gt
  -- the parts of `Element`
  have o14 : ∀ {stk}, (litAt S false ([60, 115, 118, 101, 108, 116, 101, 58] ++
        [111, 112, 116, 105, 111, 110, 115]) j = true →
        ∃ p, Match grammar S X (.ref 8) (j + 15) Γ (some p)) →
      J S X ⊤ₚ ⊤ₚ stk (.ref 14) j Γ none false := by
    intro stk h8
    refine .refN r14 ?_
    cases hl : litAt S false [60, 115, 118, 101, 108, 116, 101, 58, 111, 112, 116, 105, 111, 110, 115] j with
    | false => exact .seqNo (jlitLow hL hl (q := a) (by omega) (by rw [hne]; simp) (by omega))
    | true =>
      obtain ⟨p, hp⟩ := h8 hl
      have : j + 15 ≤ a := by
        apply Classical.byContradiction
        intro hn
        have := litAt_get hl (a - j) (by simp; omega)
        rw [show j + (a - j) = a by omega, hne] at this
        have hm := List.getElem_mem (l := [60, 115, 118, 101, 108, 116, 101, 58, 111, 112, 116, 105, 111, 110, 115])
          (n := a - j) (by simp; omega)
        rw [← Option.some.inj this] at hm
        simp at hm
      exact (J.seq (h₂ := false) (jlit hl) (.seqNo (.notNo hp (hL.not (by simp; omega)) (by simp)))).flag (by simp)
  -- the end of the proof, from what each part does
  have fin : ∀ {h14 h118 h117 : Bool},
      J S X ⊤ₚ ⊤ₚ ((21, j) :: (16, j) :: stk) (.ref 14) j Γ none h14 →
      J S X ⊤ₚ ⊤ₚ ((21, j) :: (16, j) :: stk) (.ref 118) j Γ none h118 →
      J S X ⊤ₚ ⊤ₚ ((21, j) :: (16, j) :: stk) (.ref 117) j Γ none h117 →
      (∃ h, J S X ⊤ₚ ⊤ₚ ((21, j) :: (16, j) :: stk) (.ref 25) j Γ none h ∧
        ((h14 = true ∨ h118 = true ∨ h117 = true) ∨ h = true)) →
      J S X ⊤ₚ ⊤ₚ stk (.ref 16) j Γ none true := by
    rintro h14 h118 h117 x1 x2 x3 ⟨h, x4, hor⟩
    refine node_of_element hL hj hlt hcm (.inl hne) (by omega) (by omega)
      ((J.choiceR x1 (.choiceR x2 (.choiceR x3 x4))).flag ?_)
    intro _
    rcases hor with (h | h | h) | h <;> simp [h]
  have far118 : litAt S false kSvelte (j + 1) = false →
      J S X ⊤ₚ ⊤ₚ ((21, j) :: (16, j) :: stk) (.ref 118) j Γ none false := by
    intro hns
    have w0 : ∀ {w : List Nat}, w.take 8 = 60 :: kSvelte → litAt S false w j = false := by
      intro w hw
      cases hl : litAt S false w j with
      | false => rfl
      | true =>
        rw [← List.take_append_drop 8 w, lit_append, hw] at hl
        rw [(litAt_cons.mp hl.1).2] at hns; cases hns
    have w1 : ∀ {k : Nat} {w a b}, grammar.rules[k]? = some (.seq (.and (.seq (.lit w false) a)) b) →
        w.take 8 = 60 :: kSvelte →
        J S X ⊤ₚ ⊤ₚ ((118, j) :: (21, j) :: (16, j) :: stk) (.ref k) j Γ none false :=
      fun hk hw => .refN hk (.seqNo (.andNo (.seqFail (lit_norun (w0 hw)))))
    exact .refN r118 (.choiceR (h₁ := false) (h₂ := false) (w1 r119 rfl)
      (.choiceR (h₁ := false) (h₂ := false) (w1 r120 rfl) (.choiceR (h₁ := false) (h₂ := false) (w1 r121 rfl)
      (.choiceR (h₁ := false) (h₂ := false) (w1 r122 rfl) (.choiceR (h₁ := false) (h₂ := false) (w1 r123 rfl)
      (.choiceR (h₁ := false) (h₂ := false) (w1 r124 rfl) (.choiceR (h₁ := false) (h₂ := false) (w1 r127 rfl)
      (.choiceR (h₁ := false) (h₂ := false) (w1 r128 rfl) (.choiceR (h₁ := false) (h₂ := false) (w1 r129 rfl)
      (w1 r125 rfl))))))))))
  have far14 : litAt S false kSvelte (j + 1) = false → litAt S false ([60, 115, 118, 101, 108, 116, 101, 58] ++
        [111, 112, 116, 105, 111, 110, 115]) j = true → ∃ p, Match grammar S X (.ref 8) (j + 15) Γ (some p) := by
    intro hns hl
    have h1 := (litAt_cons.mp (lit_append.mp hl).1).2
    rw [show litAt S false [115, 118, 101, 108, 116, 101, 58] (j + 1) = false from hns] at h1
    cases h1
  have no117 : Match grammar S X (.ref 29) (j + 1) Γ none →
      J S X ⊤ₚ ⊤ₚ ((21, j) :: (16, j) :: stk) (.ref 117) j Γ none false := fun h29 =>
    .refN r117 ((J.seq (h₂ := false) (jlit1 hlt) (.seqNo (.andNo h29))).flag (by simp))
  have o44 : ∀ {stk}, Around pm stk → ∀ {n?}, Names S X (j + 1) Γ n? → (∀ m, n? = some m → L = .fam m) →
      ((∃ p, Match grammar S X (.ref 28) (j + 1) Γ (some p)) ∨
        (Match grammar S X (.ref 28) (j + 1) Γ none ∧ n? = none ∧ L = .plain)) →
      Ctx pm .regular ((25, j) :: stk) →
      (∃ h, J S X ⊤ₚ ⊤ₚ stk (.ref 25) j Γ none h ∧ ((n?.isSome = true ∨
        Match grammar S X (.ref 28) (j + 1) Γ none) → h = true)) ∧ J S X ⊤ₚ ⊤ₚ stk (.ref 44) j Γ none false := by
    intro stk hs n? hnm hL' hp h25
    refine regular_dead hL (by omega) hlt hnm h25 (c44 hs) ?_ ?_
    · rintro m hm stk hs
      cases hL' m hm
      refine ⟨x.body (L := .fam m) hA hL ha hs rfl rfl rfl hd, ?_⟩
      obtain ⟨e, h₁, h₂, h4, ⟨e₂, h3, h5, ⟨h6, -⟩, h7, h8⟩, h9⟩ := hd.run hs hs hs
      subst h6
      have h34 : Match grammar S X (.and (.ref (34 + m))) e₂ ((0, slice S (j + 1) n) :: Γ) none := by
        cases h7.run with | choiceNext _ h7 => cases h7 with | choiceNext h7 _ => exact h7
      exact x.head hA hL ha (hs.out rfl) ((J.seq (h₁ := false) (jlit1 x.gt) (.seq h4 (.and h34))).flag (by simp))
    · rcases hp with hp | ⟨hp, hn, rfl⟩
      · exact .inl hp
      · exact .inr ⟨hp, hn, fun stk hs => x.body (L := .plain) hA hL ha hs rfl rfl rfl hd⟩
  cases hk with
  | special hsv hopt =>
    have hsv' : litAt S false [60, 115, 118, 101, 108, 116, 101, 58] j = true := litAt_cons.mpr ⟨hlt, hsv⟩
    have h28 : ∃ p, Match grammar S X (.ref 28) (j + 1) Γ (some p) :=
      ⟨_, .ref r28 (.choiceNext (lit_norun (no_bang (litAt_cons.mp hsv).1 (by decide))) (.choiceOk (lit_run hsv)))⟩
    have b126 : ∀ k, (k != 64 && k != 13 && (k != 3 && k != 18) && !isConstruct k && k != 16) = true →
        (blockTags.contains k && !contents.contains k) = false →
        J S X ⊤ₚ ⊤ₚ ((k, j) :: (118, j) :: (21, j) :: (16, j) :: stk) (.ref 126) j Γ none true := fun k h1 h2 =>
      .refN r126 ((J.seq (jlit1 hlt) (x.body (L := .tagged) hA hL ha
        (((c118.out rfl).push (okFrame_other h1) h2).element rfl rfl rfl rfl hj) rfl rfl rfl hd)).flag (by simp))
    have h118 : J S X ⊤ₚ ⊤ₚ ((21, j) :: (16, j) :: stk) (.ref 118) j Γ none true := by
      have hlast : ∃ h, J S X ⊤ₚ ⊤ₚ ((118, j) :: (21, j) :: (16, j) :: stk) (.ref 125) j Γ none h ∧
          (true = true → h = true) :=
        ⟨true, .refN r125 ((J.seq (.andYes (.seqOk (lit_run hsv') (.not hopt))) (b126 125 rfl rfl)).flag (by simp)),
          fun _ => rfl⟩
      obtain ⟨h, h1, h2⟩ := or_step (wrapper r119 fun _ => b126 _ rfl rfl)
        (or_step (wrapper r120 fun _ => b126 _ rfl rfl) (or_step (wrapper r121 fun _ => b126 _ rfl rfl)
        (or_step (wrapper r122 fun _ => b126 _ rfl rfl) (or_step (wrapper r123 fun _ => b126 _ rfl rfl)
        (or_step (wrapper r124 fun _ => b126 _ rfl rfl) (or_step (wrapper r127 fun _ => b126 _ rfl rfl)
        (or_step (wrapper r128 fun _ => b126 _ rfl rfl) (or_step (wrapper r129 fun _ => b126 _ rfl rfl)
        hlast))))))))
      exact .refN r118 (h1.flag fun _ => h2 rfl)
    have h14 := o14 (stk := (21, j) :: (16, j) :: stk) (fun hl => by
      have h2 := (lit_append.mp hl).2
      rcases nameEnd_cases (S := S) (X := X) (j + 15) Γ with ⟨⟨p, hp⟩, -⟩ | ⟨-, hp⟩
      · cases (Match.seqOk (lit_run h2) hp).det hopt
      · exact hp)
    obtain ⟨h, h25, -⟩ := (o44 hsn (names_svelte hsv) (by simp) (.inl h28) c25).1
    refine ⟨?_, (o44 hs (names_svelte hsv) (by simp) (.inl h28) (hs.element rfl rfl rfl rfl hj)).2⟩
    obtain ⟨r, hr⟩ := comp_total (Γ := Γ) hA hjs
    cases r with
    | none => exact fin h14 h118 (no117 hr) ⟨h, h25, .inl (.inr (.inl rfl))⟩
    | some p =>
      exact fin h14 h118 (.refN r117 ((J.seq (jlit1 hlt) (.seq (.andYes hr) (x.body (L := .tagged) hA hL ha
        c117 rfl rfl rfl hd))).flag (h₁ := true) (by simp))) ⟨h, h25, .inl (.inr (.inl rfl))⟩
  | component hns hc hown =>
    have h28 : ∃ p, Match grammar S X (.ref 28) (j + 1) Γ (some p) :=
      ⟨_, .ref r28 (.choiceNext (lit_norun (bang_of_lt hlt hcm)) (.choiceNext (lit_norun hns) (.choiceOk hc)))⟩
    obtain ⟨h, h25, -⟩ := (o44 hsn (names_own hown) (by simp) (.inl h28) c25).1
    exact ⟨fin (o14 (far14 hns)) (far118 hns) (.refN r117 ((J.seq (jlit1 hlt) (.seq (.andYes hc)
      (x.body (L := .tagged) hA hL ha c117 rfl rfl rfl hd))).flag (h₁ := true) (by simp)))
      ⟨h, h25, .inl (.inr (.inr rfl))⟩,
      (o44 hs (names_own hown) (by simp) (.inl h28) (hs.element rfl rfl rfl rfl hj)).2⟩
  | @fam m _ hc hf =>
    have hnm := names_fam hf
    obtain ⟨w, hw, hn⟩ : ∃ w ∈ famWords m, NameIs S X (j + 1) Γ w := by
      rcases (picks_fam (S := S) (X := X) (i := j + 1) (Γ := Γ) m).name with h | ⟨w, hw, hn, -⟩
      · cases h.det hf
      · exact ⟨w, hw, hn⟩
    have hns : litAt S false kSvelte (j + 1) = false := by
      cases hl : litAt S false kSvelte (j + 1) with
      | false => rfl
      | true =>
        exact absurd (litAt_agree hn.1 hl)
          ((by decide : ∀ m : Fin 10, ∀ w ∈ famWords m, w.take kSvelte.length ≠ kSvelte.take w.length) m w hw)
    have h28 : ∃ p, Match grammar S X (.ref 28) (j + 1) Γ (some p) := by
      obtain ⟨p, hp⟩ := hn.2
      have h3 := choice_picks (e := .lit [116, 104] false) hn (by decide) (by decide) (by decide)
        (by intro v hv; simp [thirdWords] at hv; subst hv; rfl)
        ((by decide : ∀ m : Fin 10, ∀ w ∈ famWords m, w ∈ thirdWords) m w hw)
      exact ⟨_, .ref r28 (.choiceNext (lit_norun (bang_of_lt hlt hcm)) (.choiceNext (lit_norun hns) (.choiceNext hc
        (.choiceNext hnm.void (.choiceNext hnm.raw (.seqOk h3 hp))))))⟩
    obtain ⟨h, h25, h2⟩ := (o44 hsn hnm (by intro m h; cases h; rfl) (.inl h28) c25).1
    exact ⟨fin (o14 (far14 hns)) (far118 hns) (no117 hc) ⟨h, h25, .inr (h2 (.inl rfl))⟩,
      (o44 hs hnm (by intro m h; cases h; rfl) (.inl h28) (hs.element rfl rfl rfl rfl hj)).2⟩
  | plain h28 =>
    have h28' := ref_none r28 h28
    cases h28' with
    | choiceNext _ h28' =>
    cases h28' with
    | choiceNext h1 h2 =>
    cases h2 with
    | choiceNext hc hown =>
    have hns : litAt S false kSvelte (j + 1) = false := by
      cases hl : litAt S false kSvelte (j + 1) with
      | false => rfl
      | true => cases (lit_run (X := X) (Γ := Γ) hl).det h1
    obtain ⟨h, h25, h2⟩ := (o44 hsn (names_own hown) (by simp) (.inr ⟨h28, rfl, rfl⟩) c25).1
    exact ⟨fin (o14 (far14 hns)) (far118 hns) (no117 hc) ⟨h, h25, .inr (h2 (.inr h28))⟩,
      (o44 hs (names_own hown) (by simp) (.inr ⟨h28, rfl, rfl⟩) (hs.element rfl rfl rfl rfl hj)).2⟩

/-- **`<svelte:options>` whose content cannot be read to its end does not match**
    (sec-svelte-options-syntax). -/
theorem options_dead {a : Nat} (hA : Answers S X) (hL : Low S X noDecl pm ⊤ₚ) (ha : a + 1 < pm)
    (hm : Match grammar S X (.seq (.lit [60, 115, 118, 101, 108, 116, 101, 58, 111, 112, 116, 105, 111, 110, 115]
        false) (.not (.ref NT.ComponentTagNameChar))) j Γ (some (j + 15, Γ)))
    (hc : Match grammar S X (.ref NT.RegularElementComponentName) (j + 1) Γ none)
    (hst : Match grammar S X (.ref NT.StartTag) (j + 15) Γ (some (a, Γ))) (hgt : S[a]? = some 62)
    (hd : LevelDead S X ⊤ₚ ⊤ₚ pm .options Γ (a + 1) (a + 1)) : NodeDead S X ⊤ₚ ⊤ₚ pm Γ j := by
  obtain ⟨j1, Γ1, h1, h2⟩ := seq_some hm
  obtain ⟨hl, rfl, rfl⟩ := lit_some h1
  have hja := Match.le hA.sound hst rfl
  have hlt : S[j]? = some 60 := (litAt_cons.mp hl).1
  have h8 : Match grammar S X (.ref 8) (j + 15) Γ1 none := by
    generalize hr : some (j + 15, Γ1) = r at h2
    cases h2 with
    | @not _ _ _ r' hm' =>
      cases r' with
      | none => exact hm'
      | some p => simp at hr
  have h23 : ∃ p, Match grammar S X (.ref 23) (j + 15) Γ1 (some p) := by
    rcases nameEnd_cases (S := S) (X := X) (j + 15) Γ1 with ⟨h, -⟩ | ⟨-, p, hp⟩
    · exact h
    · cases h8.det hp
  obtain ⟨p, hp⟩ := h23
  have hj : j < pm := by omega
  intro stk hs
  have hsn := hs.node hj
  have hsv : litAt S false kSvelte (j + 1) = true := by
    have := (litAt_cons.mp hl).2
    exact (lit_append (u := kSvelte) (v := [111, 112, 116, 105, 111, 110, 115])).mp this |>.1
  have h28 : ∃ p, Match grammar S X (.ref 28) (j + 1) Γ1 (some p) :=
    ⟨_, .ref r28 (.choiceNext (lit_norun (no_bang (litAt_cons.mp hsv).1 (by decide))) (.choiceOk (lit_run hsv)))⟩
  have c14 : Ctx pm .element ((14, j) :: (21, j) :: (16, j) :: stk) := hsn.element rfl rfl rfl rfl hj
  have x14 : J S X ⊤ₚ ⊤ₚ ((21, j) :: (16, j) :: stk) (.ref 14) j Γ1 none true := by
    refine .refN r14 ((J.seq (h₂ := true) (jlit hl) (.seq (.notOk h8) ((J.seq (h₂ := true)
      (ofRun hst) ?_).flag (h₁ := true) (by simp)))).flag (by simp))
    exact (J.choiceR (h₁ := false) (h₂ := true) (jlitHead hL (by rw [hgt]; simp) (by omega))
      ((J.seq (jlit1 hgt) (hd.closed rfl rfl c14)).flag (h₁ := true) (by simp))).flag (by simp)
  have w1 : ∀ {k : Nat} {w a b}, grammar.rules[k]? = some (.seq (.and (.seq (.lit w false) a)) b) →
      w.take 15 ≠ [60, 115, 118, 101, 108, 116, 101, 58, 111, 112, 116, 105, 111, 110, 115].take w.length →
      J S X ⊤ₚ ⊤ₚ ((118, j) :: (21, j) :: (16, j) :: stk) (.ref k) j Γ1 none false := by
    intro k w a b hk hw
    refine .refN hk (.seqNo (.andNo (.seqFail (lit_norun ?_))))
    cases hl' : litAt S false w j with
    | false => rfl
    | true => exact absurd (litAt_agree hl' hl) hw
  have hl8 := (lit_append (u := [60, 115, 118, 101, 108, 116, 101, 58])
    (v := [111, 112, 116, 105, 111, 110, 115])).mp hl
  have x125 : J S X ⊤ₚ ⊤ₚ ((118, j) :: (21, j) :: (16, j) :: stk) (.ref 125) j Γ1 none false :=
    .refN r125 (.seqNo (.andNo (.seqOk (lit_run hl8.1) (.not (.seqOk (lit_run hl8.2) hp)))))
  have x118 : J S X ⊤ₚ ⊤ₚ ((21, j) :: (16, j) :: stk) (.ref 118) j Γ1 none false :=
    .refN r118 (.choiceR (h₁ := false) (h₂ := false) (w1 r119 (by decide))
      (.choiceR (h₁ := false) (h₂ := false) (w1 r120 (by decide)) (.choiceR (h₁ := false) (h₂ := false) (w1 r121 (by decide))
      (.choiceR (h₁ := false) (h₂ := false) (w1 r122 (by decide)) (.choiceR (h₁ := false) (h₂ := false) (w1 r123 (by decide))
      (.choiceR (h₁ := false) (h₂ := false) (w1 r124 (by decide)) (.choiceR (h₁ := false) (h₂ := false) (w1 r127 (by decide))
      (.choiceR (h₁ := false) (h₂ := false) (w1 r128 (by decide)) (.choiceR (h₁ := false) (h₂ := false) (w1 r129 (by decide))
      x125)))))))))
  have x117 : J S X ⊤ₚ ⊤ₚ ((21, j) :: (16, j) :: stk) (.ref 117) j Γ1 none false :=
    .refN r117 ((J.seq (h₂ := false) (jlit1 hlt) (.seqNo (.andNo hc))).flag (by simp))
  have x25 : ∀ {stk}, Around pm stk → (∃ h, J S X ⊤ₚ ⊤ₚ stk (.ref 25) j Γ1 none h ∧ _) ∧
      J S X ⊤ₚ ⊤ₚ stk (.ref 44) j Γ1 none false := fun hs =>
    regular_dead hL (by omega) hlt (names_svelte hsv) (hs.element rfl rfl rfl rfl hj)
      (hs.element rfl rfl rfl rfl hj) (by simp) (.inl h28)
  obtain ⟨h, x25', -⟩ := (x25 hsn).1
  refine ⟨node_of_element hL hj hlt ?_ (.inl hgt) (by omega) (by omega)
    ((J.choiceR x14 (.choiceR x118 (.choiceR x117 x25'))).flag (by simp)), (x25 hs).2⟩
  cases hc : litAt S false [60, 33, 45, 45] j with
  | false => rfl
  | true => exact absurd (litAt_agree hc hl) (by decide)

/-- What the derivation of an open construct gives (sec-blocks-syntax-errors): the current item of
    the content begins a construct, unless nothing of it is read; if the rest of the item does not
    match, the item does not; and if the open construct cannot be read to its end, the source text
    does not match. -/
theorem dead_of_inside (hA : Answers S X) (hL : Low S X noDecl pm ⊤ₚ) {L : Level} {j₀ b j : Nat}
    (x : Inside S X L Γ j₀ b j) : b ≤ j ∧ (b = j ∨ Opener S b j) ∧
      (j < pm → TailDead S X ⊤ₚ ⊤ₚ pm L Γ j → TailDead S X ⊤ₚ ⊤ₚ pm L Γ b) ∧
      (b < pm → LevelDead S X ⊤ₚ ⊤ₚ pm L Γ j₀ b → RootDead S X ⊤ₚ ⊤ₚ) := by
  induction x with
  | root =>
    refine ⟨Nat.le_refl _, .inl rfl, fun _ h => h, fun _ hd => ?_⟩
    have hc : Ctx pm Level.root.kind [] := ⟨by simp [Base], rfl, fun _ f hf => by cases hf⟩
    obtain ⟨e, h₁, h₂, h4, ⟨e₂, h3, h5, ⟨rfl, rfl⟩, ⟨h7, rfl⟩, h8⟩, h9⟩ := hd [] [] [] hc hc hc
    exact ⟨_, h7, .refS r6 (h4.flag fun _ => by simpa [h8] using h9)⟩
  | @item L Γ j₀ b b' _ hm ih =>
    have hbb := Match.le hA.sound hm rfl
    refine ⟨Nat.le_refl _, .inl rfl, fun _ h => h, fun ht hd => ih.2.2.2 (by omega) ?_⟩
    intro s₁ s₂ s₃ h1 h2 h3
    obtain ⟨e, h₁, h₂, h4, h5, h6⟩ := hd s₁ s₂ s₃ h1 h2 h3
    exact ⟨e, h₁, h₂, (J.starNext (ofRun hm) h4).flag (by simp), h5, h6⟩
  | @omitted n Γ j₀ b j j' _ he hm ih =>
    have hbb := Match.le hA.sound hm rfl
    have hop := omitted_opener hA hm
    refine ⟨by omega, ?_, fun ht hd => ih.2.2.1 (by omega) ?_, ih.2.2.2⟩
    · rcases ih.2.1 with rfl | h
      · exact .inr hop
      · exact .inr (h.mono hbb)
    · intro stk hs
      obtain ⟨e, h₁, h₂, h4, h5, h6⟩ := hd stk hs
      exact ⟨e, h₁, h₂, (J.starNext (ofRun hm) h4).flag (by simp), h5, h6⟩
  | @block L Γ j₀ b j j' e L' _ he hb hm ih =>
    refine ⟨Nat.le_refl _, .inl rfl, fun _ h => h, fun ht hd => ?_⟩
    have hx : ∃ u, S[j]? = some 123 ∧ WsRun S (j + 1) u ∧ S[u]? = some 35 ∧ u < j' := by
      have key : ∀ (c : Nat) cs es e', Match grammar S X (tagExpr (35 :: c :: cs) es e') j Γ (some (j', Γ)) →
          ∃ u, S[j]? = some 123 ∧ WsRun S (j + 1) u ∧ S[u]? = some 35 ∧ u < j' := by
        intro c cs es e' hm
        obtain ⟨u, h1, h2, h3, h4⟩ := tagExpr_some hm
        have hle := Match.le hA.sound h4 rfl
        simp only [List.length_cons] at hle
        exact ⟨u, h1, h2, (litAt_cons.mp h3).1, by omega⟩
      cases hb <;> exact key _ _ _ _ hm
    obtain ⟨u, h1, h2, h3, h4⟩ := hx
    have := h2.1
    have hnd := block_dead hA hL hb hm (by omega) (by omega) hd
    have hop : Opener S j pm := .inl ⟨h1, u, h2, by omega, h3⟩
    have hop' : Opener S b pm := by
      rcases ih.2.1 with rfl | h
      · exact hop
      · exact h.mono (by omega)
    exact ih.2.2.2 (by omega) (level_of_tail hL hop' he (ih.2.2.1 (by omega) hnd.tail))
  | @clause L Γ j₀ b j' e L' _ hc hm ih =>
    refine ⟨Nat.le_refl _, .inl rfl, fun _ h => h, fun ht hd => ih.2.2.2 ?_ (clause_dead hA hL hc hm (by omega) hd)⟩
    have := Match.le hA.sound hm rfl
    omega
  | @element L Γ j₀ b j n a L' _ he hlt hcm hk hn hst hgt ih =>
    refine ⟨Nat.le_refl _, .inl rfl, fun _ h => h, fun ht hd => ?_⟩
    have hx : Opened S X j n a Γ := ⟨hlt, hn, hst, hgt⟩
    obtain ⟨h1, h2⟩ := hx.lts hA
    have hnd := element_dead hA hL ht hk hcm hx hd
    obtain ⟨-, -, c, hc, h47, -⟩ := jname (P := fun _ _ _ => True) (T := fun _ _ _ => True) hn
    have hop : Opener S j pm := .inr ⟨hlt, ⟨c, hc, h47⟩, a, by omega, by omega, .inl hgt⟩
    have hop' : Opener S b pm := by
      rcases ih.2.1 with rfl | h
      · exact hop
      · exact h.mono (by omega)
    have := ih.1
    exact ih.2.2.2 (by omega) (level_of_tail hL hop' he (ih.2.2.1 (by omega) hnd.tail))
  | @options L Γ j₀ b j a _ he hm hc hst hgt ih =>
    refine ⟨Nat.le_refl _, .inl rfl, fun _ h => h, fun ht hd => ?_⟩
    have h2 := Match.le hA.sound hst rfl
    have hnd := options_dead hA hL ht hm hc hst hgt hd
    obtain ⟨j1, Γ1, h1, -⟩ := seq_some hm
    obtain ⟨hl, -, -⟩ := lit_some h1
    have hop : Opener S j pm := .inr ⟨(litAt_cons.mp hl).1, ⟨115, (litAt_cons.mp (litAt_cons.mp hl).2).1, by simp⟩,
      a, by omega, by omega, .inl hgt⟩
    have hop' : Opener S b pm := by
      rcases ih.2.1 with rfl | h
      · exact hop
      · exact h.mono (by omega)
    have := ih.1
    exact ih.2.2.2 (by omega) (level_of_tail hL hop' he (ih.2.2.1 (by omega) hnd.tail))

end SvelteSyntax.Pkg09ControlFlow03
