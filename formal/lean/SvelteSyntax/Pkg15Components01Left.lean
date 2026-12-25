/-
  Annex D.4 (SvelteSyntax), work package 15-components-01: what is left open at an end tag
  (component.syntax.no-implicit-close, sec-closed-by-end-tag): the regular elements between an open
  construct and an end tag that does not name them end at the end tag (`star_left`), and at the end
  tag no node is read.
-/
import SvelteSyntax.Pkg15Components01Start

namespace SvelteSyntax.Pkg15Components01

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.RowsFail SvelteSyntax.Pkg00Front01 SvelteSyntax.Pkg09ControlFlow01

variable {S : Array Nat} {X : Ext} {D : DeclOracle} {P T : FailProp} {stk : Stk} {i j j₀ k n m a pm t p b : Nat}
  {Γ Γ₁ : Env} {r : Option (Nat × Env)} {h h₁ h₂ : Bool} {L L' : Level}

/-- What is assumed of the failures at the end tag whose `</` is at `t` (component.syntax.end-tag): the
    properties `P` and `T` of the failures of `EndTag` after `</`, of the name of an element at
    `/`, and of the other literals that begin with `<`; all failures before `pm` are allowed. -/
structure AtEnd (S : Array Nat) (X : Ext) (D : DeclOracle) (pm t : Nat) (P T : FailProp) (h : Bool) : Prop where
  low : Low S X D pm P
  le : t + 1 ≤ pm
  lt : S[t]? = some 60
  slash : S[t + 1]? = some 47
  other : ∀ f s cs k, readNTs.contains f.1 = false → P (f :: s) (t + 1) (.lit cs k)
  name : ∀ s, P ((22, t + 1) :: s) (t + 1) .cls ∧ (h = true → T ((22, t + 1) :: s) (t + 1) .cls)
  endTag : ∀ s q ex, t + 2 ≤ q → (∀ d, ex ≠ .ext .lexicalDeclaration d) →
    P ((24, t) :: s) q ex ∧ T ((24, t) :: s) q ex
  endWs : ∀ s u q, t + 2 ≤ q → P ((0, u) :: (24, t) :: s) q .cls ∧ T ((0, u) :: (24, t) :: s) q .cls

/-! ## Nothing is read at `</` -/

/-- An expression that begins with a literal other than `/...` does not match at `/`. -/
theorem slash_picks (hs : S[i]? = some 47) {ws : List (List Nat)} {e : Expr} (hx : Picks S X i Γ ws e)
    (hw : ws.all (fun w => w.head?.any (· != 47)) = true) : Match grammar S X e i Γ none := by
  rcases hx with h | ⟨w, h1, h2, -⟩
  · exact h
  · exfalso
    have := List.all_eq_true.mp hw w h1
    cases w with
    | nil => cases this
    | cons c w =>
      rw [(litAt_cons.mp h2).1] at hs
      cases hs; cases this

theorem slash_comp (hA : Answers S X) (hU : Letters S X) (hs : S[i]? = some 47) : Match grammar S X (.ref 29) i Γ none := by
  have hi : i ≤ S.size := by have := (Array.getElem?_eq_some_iff.mp hs).1; omega
  obtain ⟨r, hr⟩ := comp_total (Γ := Γ) hA hi
  cases r with
  | none => exact hr
  | some q =>
    obtain ⟨q1, q2⟩ := q
    obtain ⟨n, x⟩ := compName_of hU hr
    obtain ⟨c, hc, ho⟩ := x.run i (Nat.le_refl _) x.lt
    rw [hs] at hc; cases hc; cases ho.1

/-- At `/` no name of an element with a production of its own begins (sec-elements-syntax). -/
theorem slash_own (hs : S[i]? = some 47) : Match grammar S X ownNames i Γ none := by
  obtain ⟨_, h1, h2⟩ := picks_void (S := S) (i := i) (X := X) (Γ := Γ) (by rw [hs]; simp)
  obtain ⟨_, h3, h4⟩ := picks_raw (S := S) (X := X) (i := i) (Γ := Γ)
  have h5 : Match grammar S X rule26 i Γ none := by rw [h1]; exact .seqFail (slash_picks hs h2 (by decide))
  have h6 : Match grammar S X rule27 i Γ none := by rw [h3]; exact .seqFail (slash_picks hs h4 (by decide))
  refine .choiceNext (.ref r26 h5) (.choiceNext (.ref r27 h6) (.seqFail (slash_picks (ws := thirdWords) hs ?_ (by decide))))
  exact Picks.choice _ (Picks.choice _ (Picks.choice _ (Picks.choice _ (Picks.choice _ (Picks.choice _
    (Picks.choice _ (Picks.choice _ (Picks.choice _ (Picks.choice _ (Picks.choice _ (Picks.choice _
    (Picks.choice _ (Picks.choice _ (picks_lit _))))))))))))))

/-- No end tag begins a start tag that closes a regular element (sec-closed-by-start-tag). -/
theorem slash_closedBy (hlt : S[t]? = some 60) (hs : S[t + 1]? = some 47) (m : Fin 10) :
    Match grammar S X (.ref (34 + m.val)) t Γ none := by
  have h1 : ∀ {ws : List (List Nat)} {e : Expr}, Picks S X (t + 1) Γ ws e → ws.all (fun w => w.head?.any (· != 47)) = true →
      Match grammar S X (.seq (.lit [60] false) (.seq e (.ref 23))) t Γ none :=
    fun hx hw => .seqOk (lit1_run hlt) (.seqFail (slash_picks hs hx hw))
  match m with
  | 0 => exact .ref r34 (h1 (picks_lit _) (by decide))
  | 1 => exact .ref r35 (h1 ((picks_lit _).choice _) (by decide))
  | 2 => exact .ref r36 (h1 (Picks.choice _ (Picks.choice _ (Picks.choice _ (Picks.choice _ (Picks.choice _
      (Picks.choice _ (Picks.choice _ (Picks.choice _ (Picks.choice _ (Picks.choice _ (Picks.choice _
      (Picks.choice _ (Picks.choice _ (Picks.choice _ (Picks.choice _ (Picks.choice _ (Picks.choice _
      (Picks.choice _ (Picks.choice _ (Picks.choice _ (Picks.choice _ (Picks.choice _ (Picks.choice _
      (Picks.choice _ (Picks.choice _ (Picks.choice _ (picks_lit _))))))))))))))))))))))))))) (by decide))
  | 3 => exact .ref r37 (h1 ((picks_lit _).choice _) (by decide))
  | 4 => exact .ref r38 (h1 (picks_lit _) (by decide))
  | 5 => exact .ref r39 (h1 ((picks_lit _).choice _) (by decide))
  | 6 => exact .ref r40 (h1 ((picks_lit _).choice _) (by decide))
  | 7 => exact .ref r41 (h1 (picks_lit _) (by decide))
  | 8 => exact .ref r42 (h1 ((picks_lit _).choice _) (by decide))
  | 9 => exact .ref r43 (h1 (Picks.choice _ (Picks.choice _ (picks_lit _))) (by decide))

/-- A literal that begins with `<` and not with `</` fails at `</` at its second code point. -/
theorem AtEnd.lit (x : AtEnd S X D pm t P T h) {f : Nat × Nat} (hf : readNTs.contains f.1 = false) {c : Nat} {cs : List Nat}
    (hc : c ≠ 47) : J S X P T (f :: stk) (.lit (60 :: c :: cs) false) t Γ none false := by
  have hle := x.le
  have hl : litAt S false (60 :: c :: cs) t = false := by
    cases hl : litAt S false (60 :: c :: cs) t with
    | false => rfl
    | true =>
      have := (litAt_cons.mp (litAt_cons.mp hl).2).1
      rw [x.slash] at this; cases this; exact absurd rfl hc
  refine .litNo (litStep_none hl) ?_ (by simp)
  have hk : litK S (f :: stk) (60 :: c :: cs) false t ≤ 1 := by
    unfold litK
    split
    · omega
    · obtain ⟨-, h2, -⟩ := litFailAt_first (litStep_none hl)
      apply Classical.byContradiction
      intro hn
      obtain ⟨m, hm⟩ : ∃ m, litFailAt S (60 :: c :: cs) false t = m + 2 :=
        ⟨litFailAt S (60 :: c :: cs) false t - 2, by omega⟩
      rw [hm, List.take_succ_cons, List.take_succ_cons, litAt_cons, litAt_cons, x.slash] at h2
      exact hc (Option.some.inj h2.2.1).symm
  rcases Nat.lt_or_eq_of_le hk with hk | hk
  · exact x.low.lit (by omega)
  · rw [hk]; exact x.other _ _ _ _ hf

/-- Whether the guards of a regular element fail at `/` (sec-elements-syntax). -/
theorem slash_names (hs : S[i]? = some 47) : Names S X i Γ none := names_own (slash_own hs)

/-- **No node is read at `</`** (sec-fragments): the farthest failure is that of the name of a regular
    element, at the `/`. -/
theorem AtEnd.node (hA : Answers S X) (hU : Letters S X) (x : AtEnd S X D pm t P T h) :
    J S X P T stk (.ref 16) t Γ none h ∧ J S X P T stk (.ref 44) t Γ none false := by
  have hle := x.le
  have hh : ∀ {s}, Here S X D P s t := x.low.here (by omega)
  have hb : S[t]? ≠ some 123 := by rw [x.lt]; simp
  have hns : litAt S false kSvelte (t + 1) = false := litAt_head (by rw [x.slash]; simp)
  have hn := slash_names (S := S) (X := X) (Γ := Γ) x.slash
  have h29 := slash_comp (Γ := Γ) hA hU x.slash
  have h28 : Match grammar S X (.ref 28) (t + 1) Γ none :=
    .ref r28 (.choiceNext (lit_norun (no_bang x.slash (by decide))) (.choiceNext (lit_norun hns)
      (.choiceNext h29 (slash_own x.slash))))
  have g1 : ∀ {g b : Expr} {s : Stk}, Match grammar S X g (t + 1) Γ none →
      J S X P T s (.seq (.and (.seq (.lit [60] false) g)) b) t Γ none false := fun hg => jand (.seqOk (lit1_run x.lt) hg)
  have w1 : ∀ {k : Nat} {w a b} {s : Stk}, grammar.rules[k]? = some (.seq (.and (.seq (.lit w false) a)) b) →
      w.take 8 = 60 :: kSvelte → J S X P T s (.ref k) t Γ none false := by
    intro k w a b s hk hw
    refine .refN hk (.seqNo (.andNo (.seqFail (lit_norun ?_))))
    cases hl : litAt S false w t with
    | false => rfl
    | true =>
      rw [← List.take_append_drop 8 w, lit_append, hw] at hl
      rw [(litAt_cons.mp hl.1).2] at hns; cases hns
  have h118 : ∀ {s}, J S X P T s (.ref 118) t Γ none false := fun {s} =>
    .refN r118 (.choiceR (h₁ := false) (h₂ := false) (w1 r119 rfl)
      (.choiceR (h₁ := false) (h₂ := false) (w1 r120 rfl) (.choiceR (h₁ := false) (h₂ := false) (w1 r121 rfl)
      (.choiceR (h₁ := false) (h₂ := false) (w1 r122 rfl) (.choiceR (h₁ := false) (h₂ := false) (w1 r123 rfl)
      (.choiceR (h₁ := false) (h₂ := false) (w1 r124 rfl) (.choiceR (h₁ := false) (h₂ := false) (w1 r127 rfl)
      (.choiceR (h₁ := false) (h₂ := false) (w1 r128 rfl) (.choiceR (h₁ := false) (h₂ := false) (w1 r129 rfl)
      (w1 r125 rfl))))))))))
  have hf := fun m => hn.fam m (by simp)
  have hcap : ∀ {s : Stk} {e : Expr}, J S X P T s (.seq (.capture 0 (.ref 22)) e) (t + 1) Γ none h := fun {s e} =>
    .seqNo (.capture (r := none) (.refN r22 (.plus (.seqNo (.clsNo (by simp [clsStep, x.slash, inRanges]) (x.name s).1 (x.name s).2)))))
  have hlast : ∀ {s : Stk} {e : Expr}, J S X P T s (.seq (.lit [60] false) (.seq (.not (.ref 28))
      (.seq (.capture 0 (.ref 22)) e))) t Γ none h := fun {s e} =>
    (J.seq (h₁ := false) (h₂ := h) (jlit1 x.lt) (.seq (h₁ := false) (h₂ := h) (.notOk h28) hcap)).flag (by simp)
  have ch : ∀ {s : Stk} {a b : Expr}, J S X P T s a t Γ none false → J S X P T s b t Γ none h →
      J S X P T s (.choice a b) t Γ none h := fun h1 h2 => (J.choiceR h1 h2).flag (by simp)
  have h25 : ∀ {s}, J S X P T s (.ref 25) t Γ none h := fun {s} =>
    .refN r25 (ch (g1 hn.void) (ch (g1 hn.raw) (ch (g1 hn.textarea) (ch (g1 (hf 0)) (ch (g1 (hf 1)) (ch (g1 (hf 2))
      (ch (g1 (hf 3)) (ch (g1 (hf 4)) (ch (g1 (hf 5)) (ch (g1 (hf 6)) (ch (g1 (hf 7)) (ch (g1 (hf 8)) (ch (g1 (hf 9))
      hlast)))))))))))))
  have h117 : ∀ {s}, J S X P T s (.ref 117) t Γ none false := fun {s} =>
    .refN r117 ((J.seq (h₂ := false) (jlit1 x.lt) (.seqNo (.andNo h29))).flag (by simp))
  have c0 : ∀ {s : Stk} {a b : Expr}, J S X P T s a t Γ none false → J S X P T s b t Γ none false →
      J S X P T s (.choice a b) t Γ none false := fun h1 h2 => (J.choiceR h1 h2).flag (by simp)
  refine ⟨.refN r16 (ch (text_no hh (by rw [x.lt]; simp)) (ch (.refN r18 (.seqNo (x.lit rfl (by omega))))
    ((J.choiceR (h₁ := h) (h₂ := false) (.refN r21 (ch (.refN r14 (.seqNo (x.lit rfl (by omega)))) (ch h118 (ch h117 h25))))
      (braces_no hh hb)).flag (by simp)))), .refN r44 ?_⟩
  exact c0 (g1 (hf 0)) (c0 (g1 (hf 1)) (c0 (g1 (hf 2)) (c0 (g1 (hf 3)) (c0 (g1 (hf 4)) (c0 (g1 (hf 5)) (c0 (g1 (hf 6))
    (c0 (g1 (hf 7)) (c0 (g1 (hf 8)) (g1 (hf 9))))))))))

/-- No item of a content begins at `</` (sec-fragments, sec-closed-by-start-tag, sec-component-syntax). -/
theorem AtEnd.iter (hA : Answers S X) (hU : Letters S X) (x : AtEnd S X D pm t P T h) :
    J S X P T stk L.iter t Γ none h := by
  have h16 := fun s => (x.node hA hU (stk := s) (Γ := Γ)).1
  have ch : ∀ {s : Stk} {a b : Expr}, J S X P T s a t Γ none false → J S X P T s b t Γ none h →
      J S X P T s (.choice a b) t Γ none h := fun h1 h2 => (J.choiceR h1 h2).flag (by simp)
  cases L with
  | root =>
    have h7 : Match grammar S X (.ref 7) t Γ none :=
      .ref r7 (.seqOk (lit1_run x.lt) (.seqFail (slash_picks x.slash ((picks_lit [115, 116, 121, 108, 101]).choice
        [115, 99, 114, 105, 112, 116]) (by decide))))
    exact ch (.refN r9 (.seqNo (x.lit rfl (by omega)))) (ch (.refN r13 (.seqNo (x.lit rfl (by omega))))
      ((J.seq (.notOk h7) (h16 _)).flag (by simp)))
  | fam m =>
    exact (J.seq (h₁ := false) (h₂ := h) (.notOk (slash_closedBy x.lt x.slash m)) ((J.seq (h₁ := false) (h₂ := h)
      (.starEnd (x.node hA hU).2) (h16 _)).flag (by simp))).flag (by simp)
  | _ => exact h16 _

/-- **An end tag that does not match** (component.syntax.end-tag): its failures are after `</`. -/
theorem AtEnd.noEnd (x : AtEnd S X D pm t P T h) (hm : Match grammar S X (.ref 24) t Γ none) :
    J S X P T stk (.ref 24) t Γ none true := by
  have hl : litAt S false [60, 47] t = true := litAt_cons.mpr ⟨x.lt, litAt_cons.mpr ⟨x.slash, rfl⟩⟩
  refine .refN r24 ((J.seq (h₁ := false) (h₂ := true) (jlit hl) ?_).flag (by simp))
  cases hb : backrefStep S Γ 0 (t + 2) with
  | none =>
    have := x.endTag stk (t + 2) .backref (Nat.le_refl _) (fun _ h => by cases h)
    exact .seqNo (.backrefNo hb this.1 fun _ => this.2)
  | some e =>
    have he : t + 2 ≤ e := by
      unfold backrefStep at hb
      split at hb
      · cases hb
      · exact (litStep_le hb).1
    obtain ⟨g, hg⟩ := exists_run (S := S) e
    have hg1 := hg.1
    have hgt : S[g]? ≠ some 62 := by
      intro hgt
      have hb' : Match grammar S X (.backref 0) (t + 2) Γ (some (e, Γ)) := by
        have h1 : Match grammar S X (.backref 0) (t + 2) Γ _ := .backref
        rw [hb] at h1; exact h1
      cases (Match.ref r24 (.seqOk (lit_run hl) (.seqOk hb' (.seqOk ((optional_iff _ _ _).mpr ⟨g, rfl, hg⟩) (lit1_run hgt))))).det hm
    have h1 := x.endWs stk e g (by omega)
    have h2 := x.endTag stk g (.lit [62] 0) (by omega) (fun _ h => by cases h)
    refine (J.seq (h₁ := false) (h₂ := true) (.backref hb) ((J.seq (h₁ := false) (h₂ := true) (jws hg h1.1 (by simp))
      (.litNo (litStep_none (litAt_head hgt)) ?_ ?_)).flag (by simp))).flag (by simp)
    · rw [litK_zero hgt]; exact h2.1
    · rw [litK_zero hgt]; exact fun _ => h2.2

/-! ## A regular element that an end tag leaves open -/

/-- A regular element at `p` that is open at `t` (sec-elements-syntax): its name up to `n` and its start
    tag up to the `>` at `a`; `Q` is what is assumed of the pieces before `t`. -/
structure OpenRegular (S : Array Nat) (X : Ext) (Q : Expr → Nat → Env → Prop) (t p n a : Nat) (Γ : Env)
    (L : Level) : Prop where
  lt : S[p]? = some 60
  comment : litAt S false [60, 33, 45, 45] p = false
  kind : ElementKind S X p Γ L
  regular : L.kind = .regular
  name : Match grammar S X (.ref NT.ElementName) (p + 1) Γ (some (n, Γ))
  tag : Match grammar S X (.ref NT.StartTag) n ((0, slice S (p + 1) n) :: Γ)
    (some (a, (0, slice S (p + 1) n) :: Γ))
  quiet : Q (.ref NT.StartTag) n ((0, slice S (p + 1) n) :: Γ)
  gt : S[a]? = some 62

/-- The pieces of which `Q` holds have only failures that `P` allows. -/
def Covers (S : Array Nat) (X : Ext) (pm : Nat) (P T : FailProp) (Q : Expr → Nat → Env → Prop) : Prop :=
  ∀ e i Γ r stk, Q e i Γ → Around pm stk → Match grammar S X e i Γ r → J S X P T stk e i Γ r false

variable {Q : Expr → Nat → Env → Prop}

/-- A choice whose first alternative matches or not as `A` says. -/
theorem pick {A : Prop} {q : Nat × Env} {a b : Expr} (hA : A ∨ ¬ A) (x : A → J S X P T stk a i Γ (some q) false)
    (y : ¬ A → J S X P T stk a i Γ none false ∧ J S X P T stk b i Γ (some q) false) :
    J S X P T stk (.choice a b) i Γ (some q) false := by
  rcases hA with h | h
  · exact .choiceL (x h)
  · exact (J.choiceR (y h).1 (y h).2).flag (by simp)

/-- **A regular element ends at an end tag that does not name it** (sec-closed-by-end-tag,
    component.syntax.no-implicit-close "Conversely"): if the content of the regular element reaches the
    end tag at `t`, `EndTag` does not match there and the name is another one, then the element is
    the text up to `t`, and it is a node. -/
theorem AtEnd.regular (hA : Answers S X) (x : AtEnd S X D pm t P T h)
    (hc : Covers S X pm P T Q) (o : OpenRegular S X Q t p n a Γ L') (ha : a + 1 ≤ t)
    (hcont : ∀ stk, Around pm stk → J S X P T stk (.star L'.iter) (a + 1) ((0, slice S (p + 1) n) :: Γ)
      (some (t, (0, slice S (p + 1) n) :: Γ)) false)
    (hE : Match grammar S X (.ref NT.EndTag) t ((0, slice S (p + 1) n) :: Γ) none)
    (hM : Match grammar S X (.seq (.backref 0) (.ref NT.ElementNameEnd)) (t + 2) ((0, slice S (p + 1) n) :: Γ) none)
    (hs : Around pm stk) :
    J S X P T stk (.ref 16) p Γ (some (t, Γ)) false ∧ J S X P T stk (.ref 44) p Γ none false := by
  have hL := x.low
  have hle := x.le
  obtain ⟨hn1, -, -⟩ := jname (P := fun _ _ _ => True) (T := fun _ _ _ => True) o.name
  have hn2 := Match.le hA.sound o.tag rfl
  have hj : p < pm := by omega
  have hsn := hs.node hj
  have hlt := o.lt
  have hgt := o.gt
  let Δ : Env := (0, slice S (p + 1) n) :: Γ
  -- the parts of the element
  have h31 : ∀ s, J S X P T s (.ref 31) t Δ (some (t, Δ)) false := fun s =>
    .refS r31 (.andYes (p := (t + 2, Δ)) (.seqOk (lit_run (cs := [60, 47]) (litAt_cons.mpr ⟨x.lt, litAt_cons.mpr ⟨x.slash, rfl⟩⟩))
      (.not (r := none) hM)))
  have h34 : ∀ s (m : Fin 10), J S X P T s (.and (.ref (34 + m.val))) t Δ none false := fun s (m : Fin 10) =>
    .andNo (slash_closedBy x.lt x.slash m)
  have hhead : ∀ {s : Stk} {b : Expr} {r}, Around pm s → J S X P T s b a Δ r false →
      J S X P T s (.seq (.capture 0 (.ref 22)) (.seq (.ref 55) b)) (p + 1) Γ r false := by
    intro s b r hs hb
    have hn := (jname (P := P) (T := T) o.name).2.1 s (hL.cls (by omega))
    exact (J.seq (h₁ := false) (h₂ := false) hn.capture ((J.seq (hc _ _ _ _ _ o.quiet hs o.tag) hb).flag
      (h₁ := false) (by simp))).flag (by simp)
  have hcon : ∀ {s : Stk}, Ctx pm .regular s → J S X P T s (.ref L'.content) (a + 1) Δ (some (t, Δ)) false := by
    intro s hs
    have hs' : Ctx pm L'.kind s := o.regular ▸ hs
    refine .refS (b := .star L'.iter) ?_ (hcont _ (hs'.around (a + 1)))
    have hr := o.regular
    cases L' with
    | plain => exact r15
    | fam m =>
      match m with
      | 0 => decide +kernel
      | 1 => decide +kernel
      | 2 => decide +kernel
      | 3 => decide +kernel
      | 4 => decide +kernel
      | 5 => decide +kernel
      | 6 => decide +kernel
      | 7 => decide +kernel
      | 8 => decide +kernel
      | 9 => decide +kernel
    | _ => cases hr
  have hbody : ∀ {s : Stk} {c : Expr}, Ctx pm .regular s → J S X P T s c t Δ (some (t, Δ)) false →
      J S X P T s (.seq (.capture 0 (.ref 22)) (.seq (.ref 55) (.choice (.lit [47, 62] false)
        (.seq (.lit [62] false) (.seq (.ref L'.content) c))))) (p + 1) Γ (some (t, Δ)) false := by
    intro s c hs hcl
    refine hhead (hs.out rfl) ((J.choiceR (h₁ := false) (h₂ := false)
      (jlitHead hL (by rw [hgt]; simp) (by omega)) ?_).flag (by simp))
    exact (J.seq (h₁ := false) (h₂ := false) (jlit1 hgt) (.seq (h₁ := false) (h₂ := false) (hcon hs) hcl)).flag (by simp)
  have noflag : ∀ {s : Stk} {e : Expr} {i Γ r h}, J S X P T s e i Γ r h → J S X P T s e i Γ r false :=
    fun j => ⟨j.run, j.all, by simp⟩
  have h24 : ∀ s, J S X P T s (.ref 24) t Δ none false := fun s => noflag (x.noEnd hE)
  have ch : ∀ {s : Stk} {a b : Expr} {i Γ r}, J S X P T s a i Γ none false → J S X P T s b i Γ r false →
      J S X P T s (.choice a b) i Γ r false := fun h1 h2 => (J.choiceR h1 h2).flag (by simp)
  have g1 : ∀ {g b : Expr} {s : Stk}, Match grammar S X g (p + 1) Γ none →
      J S X P T s (.seq (.and (.seq (.lit [60] false) g)) b) p Γ none false := fun hg => jand (.seqOk (lit1_run hlt) hg)
  have g2 : ∀ {g b : Expr} {s : Stk} {r}, (∃ q, Match grammar S X g (p + 1) Γ (some q)) → J S X P T s b (p + 1) Γ r false →
      J S X P T s (.seq (.and (.seq (.lit [60] false) g)) (.seq (.lit [60] false) b)) p Γ r false := by
    rintro g b s r ⟨q, hq⟩ hb
    exact (J.seq (h₁ := false) (h₂ := false) (.andYes (.seqOk (lit1_run hlt) hq))
      (.seq (h₁ := false) (h₂ := false) (jlit1 hlt) hb)).flag (by simp)
  have c25 : Ctx pm .regular ((25, p) :: (21, p) :: (16, p) :: stk) := hsn.element rfl rfl rfl rfl hj
  have c44 : Ctx pm .regular ((44, p) :: stk) := hs.element rfl rfl rfl rfl hj
  -- what the kind of the element says of its name
  have key : litAt S false kSvelte (p + 1) = false ∧ Match grammar S X (.ref 29) (p + 1) Γ none ∧
      J S X P T ((21, p) :: (16, p) :: stk) (.ref 25) p Γ (some (t, Γ)) false ∧
      J S X P T stk (.ref 44) p Γ none false := by
    have hk := o.kind
    cases hk with
    | special => have := o.regular; cases this
    | component => have := o.regular; cases this
    | @fam m _ hcmp hf =>
      have hnm := names_fam hf
      obtain ⟨w, hw, hn⟩ : ∃ w ∈ famWords m, NameIs S X (p + 1) Γ w := by
        rcases (picks_fam (S := S) (X := X) (i := p + 1) (Γ := Γ) m).name with h | ⟨w, hw, hn, -⟩
        · cases h.det hf
        · exact ⟨w, hw, hn⟩
      have hns : litAt S false kSvelte (p + 1) = false := by
        cases hl : litAt S false kSvelte (p + 1) with
        | false => rfl
        | true =>
          exact absurd (litAt_agree hn.1 hl)
            ((by decide : ∀ m : Fin 10, ∀ w ∈ famWords m, w.take kSvelte.length ≠ kSvelte.take w.length) m w hw)
      refine ⟨hns, hcmp, ?_, ?_⟩
      · have step : ∀ (m' : Fin 10) {b : Expr}, (m' ≠ m → J S X P T ((25, p) :: (21, p) :: (16, p) :: stk) b p Γ (some (t, Δ)) false) →
            J S X P T ((25, p) :: (21, p) :: (16, p) :: stk) (.choice (.seq (.and (.seq (.lit [60] false)
              (.seq (famName m') (.ref 23)))) (.seq (.lit [60] false) (.seq (.capture 0 (.ref 22)) (.seq (.ref 55)
              (.choice (.lit [47, 62] false) (.seq (.lit [62] false) (.seq (.ref (Level.fam m').content)
              (.choice (.ref 24) (.choice (.and (.ref (34 + m'))) (.ref 31)))))))))) b) p Γ (some (t, Δ)) false := by
          intro m' b hb
          refine pick (Decidable.em (m' = m)) ?_ fun hne => ⟨g1 (hnm.fam m' (by simpa using fun h => hne h.symm)), hb hne⟩
          rintro rfl
          exact g2 ⟨_, hf⟩ (hbody c25 (ch (h24 _) (ch (h34 _ _) (h31 _))))
        refine .refS (Γ₁ := Δ) r25 (ch (g1 hnm.void) (ch (g1 hnm.raw) (ch (g1 hnm.textarea) (step 0 fun h0 => step 1 fun h1 =>
          step 2 fun h2 => step 3 fun h3 => step 4 fun h4 => step 5 fun h5 => step 6 fun h6 => step 7 fun h7 =>
          step 8 fun h8 => step 9 fun h9 => ?_))))
        exact absurd ((by decide : ∀ m : Fin 10, m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨
          m = 8 ∨ m = 9) m) (by simp [h0.symm, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm, h7.symm, h8.symm, h9.symm])
      · have g3 : ∀ m' : Fin 10, J S X P T ((44, p) :: stk) (.seq (.and (.seq (.lit [60] false)
            (.seq (famName m') (.ref 23)))) (.seq (.lit [60] false) (.seq (.capture 0 (.ref 22)) (.seq (.ref 55)
            (.seq (.lit [62] false) (.seq (.ref (Level.fam m').content) (.and (.ref (34 + m'))))))))) p Γ none false := by
          intro m'
          rcases Decidable.em (m' = m) with rfl | hne
          · exact g2 ⟨_, hf⟩ (hhead (c44.out rfl) ((J.seq (h₁ := false) (h₂ := false) (jlit1 hgt)
              (.seq (h₁ := false) (h₂ := false) (hcon c44) (h34 _ _))).flag (by simp)))
          · exact g1 (hnm.fam m' (by simpa using fun h => hne h.symm))
        exact .refN r44 (ch (g3 0) (ch (g3 1) (ch (g3 2) (ch (g3 3) (ch (g3 4) (ch (g3 5) (ch (g3 6) (ch (g3 7)
          (ch (g3 8) (g3 9))))))))))
    | plain h28 =>
      have h28' := ref_none r28 h28
      cases h28' with
      | choiceNext _ h28' =>
      cases h28' with
      | choiceNext h1 h2 =>
      cases h2 with
      | choiceNext hcmp hown =>
      have hns : litAt S false kSvelte (p + 1) = false := by
        cases hl : litAt S false kSvelte (p + 1) with
        | false => rfl
        | true => cases (lit_run (X := X) (Γ := Γ) hl).det h1
      have hnm := names_own hown
      have hf := fun m => hnm.fam m (by simp)
      refine ⟨hns, hcmp, ?_, ?_⟩
      · refine .refS (Γ₁ := Δ) r25 (ch (g1 hnm.void) (ch (g1 hnm.raw) (ch (g1 hnm.textarea) (ch (g1 (hf 0)) (ch (g1 (hf 1)) (ch (g1 (hf 2))
          (ch (g1 (hf 3)) (ch (g1 (hf 4)) (ch (g1 (hf 5)) (ch (g1 (hf 6)) (ch (g1 (hf 7)) (ch (g1 (hf 8)) (ch (g1 (hf 9))
          ?_)))))))))))))
        exact (J.seq (h₁ := false) (h₂ := false) (jlit1 hlt) (.seq (h₁ := false) (h₂ := false) (.notOk h28)
          (hbody c25 (ch (h24 _) (h31 _))))).flag (by simp)
      · exact .refN r44 (ch (g1 (hf 0)) (ch (g1 (hf 1)) (ch (g1 (hf 2)) (ch (g1 (hf 3)) (ch (g1 (hf 4)) (ch (g1 (hf 5))
          (ch (g1 (hf 6)) (ch (g1 (hf 7)) (ch (g1 (hf 8)) (g1 (hf 9)))))))))))
  obtain ⟨hns, h29, h25, h44⟩ := key
  refine ⟨?_, h44⟩
  have w0 : ∀ {w : List Nat}, w.take 8 = 60 :: kSvelte → litAt S false w p = false := by
    intro w hw
    cases hl : litAt S false w p with
    | false => rfl
    | true =>
      rw [← List.take_append_drop 8 w, lit_append, hw] at hl
      rw [(litAt_cons.mp hl.1).2] at hns; cases hns
  have w1 : ∀ {k : Nat} {w a b} {s : Stk}, grammar.rules[k]? = some (.seq (.and (.seq (.lit w false) a)) b) →
      w.take 8 = 60 :: kSvelte → J S X P T s (.ref k) p Γ none false :=
    fun hk hw => .refN hk (.seqNo (.andNo (.seqFail (lit_norun (w0 hw)))))
  have h118 : ∀ {s}, J S X P T s (.ref 118) p Γ none false := fun {s} =>
    .refN r118 (ch (w1 r119 rfl) (ch (w1 r120 rfl) (ch (w1 r121 rfl) (ch (w1 r122 rfl) (ch (w1 r123 rfl)
      (ch (w1 r124 rfl) (ch (w1 r127 rfl) (ch (w1 r128 rfl) (ch (w1 r129 rfl) (w1 r125 rfl))))))))))
  have h117 : ∀ {s}, J S X P T s (.ref 117) p Γ none false := fun {s} =>
    .refN r117 ((J.seq (h₂ := false) (jlit1 hlt) (.seqNo (.andNo h29))).flag (by simp))
  have h14 : ∀ {s}, J S X P T s (.ref 14) p Γ none false := fun {s} =>
    .refN r14 (.seqNo (jlitLow hL (w0 rfl) (q := a) (by omega) (by rw [hgt]; simp) (by omega)))
  exact .refS r16 (ch (text_no (hL.here hj) (by rw [hlt]; simp))
    (ch (.refN r18 (.seqNo (jlitLow hL o.comment (q := a) (by omega) (by rw [hgt]; simp) (by omega))))
      (.choiceL (.refS r21 (ch h14 (ch h118 (ch h117 h25)))))))

/-- The elements with an omitted end tag at the beginning of an item of the content of a regular
    element whose end tag may be omitted (sec-closed-by-start-tag): from `p` to `p'`. -/
inductive Omitted (S : Array Nat) (X : Ext) (Q : Expr → Nat → Env → Prop) (L : Level) (Γ : Env) : Nat → Nat → Prop
  | refl {p : Nat} : Omitted S X Q L Γ p p
  | step {m : Fin 10} {p p' p'' : Nat} : L = .fam m → Match grammar S X (.ref NT.RegularElementOmittedEnd) p Γ (some (p', Γ)) →
      Q (.ref NT.RegularElementOmittedEnd) p Γ → Omitted S X Q L Γ p' p'' → Omitted S X Q L Γ p p''

/-- **The text between an open construct and the end tag at `t`** (component.syntax.no-implicit-close):
    whole items of the content (`item`), then possibly a regular element (`regular`), with elements
    with an omitted end tag before it, whose name is not that of the end tag, and the same in its
    content: the regular elements that the end tag at `t` leaves open. -/
inductive Left (S : Array Nat) (X : Ext) (Q : Expr → Nat → Env → Prop) (t : Nat) : Level → Env → Nat → Prop
  | here {L : Level} {Γ : Env} : Left S X Q t L Γ t
  | item {L : Level} {Γ : Env} {p p' : Nat} : Match grammar S X L.iter p Γ (some (p', Γ)) → Q L.iter p Γ → Left S X Q t L Γ p' →
      Left S X Q t L Γ p
  | regular {L L' : Level} {Γ : Env} {p p₁ n a : Nat} : Enter S X L Γ p → Omitted S X Q L Γ p p₁ → OpenRegular S X Q t p₁ n a Γ L' →
      Match grammar S X (.ref NT.EndTag) t ((0, slice S (p₁ + 1) n) :: Γ) none →
      Match grammar S X (.seq (.backref 0) (.ref NT.ElementNameEnd)) (t + 2) ((0, slice S (p₁ + 1) n) :: Γ) none →
      Left S X Q t L' ((0, slice S (p₁ + 1) n) :: Γ) (a + 1) → Left S X Q t L Γ p

theorem Omitted.le {p₁ : Nat} (hA : Answers S X) (x : Omitted S X Q L Γ p p₁) : p ≤ p₁ := by
  induction x with
  | refl => exact Nat.le_refl _
  | step _ h _ _ ih => have := Match.le hA.sound h rfl; omega

theorem Left.le (hA : Answers S X) (x : Left S X Q t L Γ p) : p ≤ t := by
  induction x with
  | here => exact Nat.le_refl _
  | item h _ _ ih => have := Match.le hA.sound h rfl; omega
  | @regular L L' Γ p p₁ n a _ ho o _ _ _ ih =>
    have h1 := ho.le hA
    have h2 := (jname (P := fun _ _ _ => True) (T := fun _ _ _ => True) o.name).1
    have h3 := Match.le hA.sound o.tag rfl
    omega

/-- **The content of an open construct ends at the end tag** (component.syntax.no-implicit-close): with
    what `Left` says of the text up to `t`, the repetition of the items of the content ends at `t`,
    and the regular elements between are closed there. -/
theorem AtEnd.star_left (hA : Answers S X) (hU : Letters S X) (x : AtEnd S X D pm t P T h) (hc : Covers S X pm P T Q)
    (y : Left S X Q t L Γ p) : ∀ stk, Around pm stk → J S X P T stk (.star L.iter) p Γ (some (t, Γ)) h := by
  have hle := x.le
  induction y with
  | here => exact fun stk _ => .starEnd (x.iter hA hU)
  | item h1 h2 _ ih => exact fun stk hs => (J.starNext (hc _ _ _ _ _ h2 hs h1) (ih stk hs)).flag (by simp)
  | @regular L L' Γ p p₁ n a he ho o hE hM y ih =>
    intro stk hs
    have hat := y.le hA
    have hnode := x.regular hA hc o hat (fun s h => ⟨(ih s h).run, (ih s h).all, by simp⟩) hE hM hs
    have hn1 := (jname (P := fun _ _ _ => True) (T := fun _ _ _ => True) o.name).1
    have hn2 := Match.le hA.sound o.tag rfl
    refine (J.starNext (h₁ := false) (h₂ := h) (j := t) (Γ₁ := Γ) ?_ (.starEnd (x.iter hA hU))).flag (by simp)
    have hso : J S X P T stk (.star (.ref 44)) p Γ (some (p₁, Γ)) false := by
      have h44 := hnode.2
      clear ih he hnode o hE hM y hat hn1 hn2
      induction ho with
      | refl => exact .starEnd h44
      | step _ h1 h2 _ ih => exact (J.starNext (hc _ _ _ _ _ h2 hs h1) (ih h44)).flag (by simp)
    cases ho with
    | refl =>
      have hop : Opener S p pm := by
        obtain ⟨-, -, c, hc', h47, -⟩ := jname (P := fun _ _ _ => True) (T := fun _ _ _ => True) o.name
        exact .inr ⟨o.lt, ⟨c, hc', h47⟩, a, by omega, by omega, .inl o.gt⟩
      cases L with
      | root =>
        obtain ⟨h9, h13⟩ := raw_no (T := T) (stk := stk) x.low hop he
        exact (J.choiceR (h₁ := false) (h₂ := false) h9 (.choiceR (h₁ := false) (h₂ := false) h13
          (.seq (h₁ := false) (h₂ := false) (.notOk he) hnode.1))).flag (by simp)
      | fam m => exact (J.seq (.notOk he) (.seq hso hnode.1)).flag (by simp)
      | _ => exact hnode.1
    | step hL _ _ _ => subst hL; exact (J.seq (.notOk he) (.seq hso hnode.1)).flag (by simp)

end SvelteSyntax.Pkg15Components01
