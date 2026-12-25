/-
  Annex D.4 (SvelteSyntax), work package 15-components-01: at `<` and the name of a component, only
  `ComponentElement` can read a node (component.syntax), and the forms that it reads
  (`component_iff`).
-/
import SvelteSyntax.Pkg15Components01Reach

namespace SvelteSyntax.Pkg15Components01

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.RowsFail SvelteSyntax.Pkg00Front01 SvelteSyntax.Pkg09ControlFlow01

variable {S : Array Nat} {X : Ext} {D : DeclOracle} {P T : FailProp} {stk : Stk} {i j k n m pm t : Nat}
  {Γ Γ₁ : Env} {a b : Expr} {r : Option (Nat × Env)} {h h₁ h₂ : Bool}

/-! ## The other productions of a node -/

/-- The beginning of a component element (sec-component-elements-syntax): `<` at `j` and a name of a
    component, which ends at `n`. -/
structure Begin (S : Array Nat) (X : Ext) (j n : Nat) (Γ : Env) : Prop where
  lt : S[j]? = some 60
  comp : ∃ k, Match grammar S X (.ref NT.RegularElementComponentName) (j + 1) Γ (some (k, Γ))
  name : CompName S X (j + 1) n

theorem begin_of (hU : Letters S X) (h1 : S[j]? = some 60)
    (h2 : Match grammar S X (.ref NT.RegularElementComponentName) (j + 1) Γ (some (k, Γ₁)))
    (h3 : Match grammar S X (.ref NT.ElementName) (j + 1) Γ (some (n, Γ))) : Begin S X j n Γ := by
  obtain ⟨rfl, -⟩ := ref_some r29 h2
  obtain ⟨m, x⟩ := compName_of hU h2
  cases x.unique h3
  exact ⟨h1, ⟨k, h2⟩, x⟩

/-- The second code point is neither `/` nor `!`. -/
theorem Begin.second (x : Begin S X j n Γ) : ∃ c, S[j + 1]? = some c ∧ c ≠ 47 ∧ c ≠ 33 := by
  obtain ⟨c, hc, h1, h2, h3⟩ := x.name.run (j + 1) (Nat.le_refl _) x.name.lt
  exact ⟨c, hc, (by rintro rfl; cases h1), h3⟩

/-- The code points of the literals with which the other elements begin (sec-elements-syntax). -/
def nearc (c : Nat) : Bool := (97 ≤ c && c ≤ 122) || [33, 45, 47, 58, 60].contains c

/-- A literal of code points of the names of other elements that does not match at `j` fails before
    the end of the name of the component. -/
theorem Begin.lit_low (hL : Low S X D pm P) (x : Begin S X j n Γ) (hn : n ≤ pm) {cs : List Nat}
    (hc : cs.all nearc = true) (hl : litAt S false cs j = false) : J S X P T stk (.lit cs false) j Γ₁ none false := by
  obtain ⟨q, c, h1, h2, h3, h4⟩ := x.name.far
  refine jlitLow hL hl (q := q) (by omega) (fun d hd => ?_) (by omega)
  have := List.all_eq_true.mp hc d hd
  rw [h3]
  intro he
  cases he
  unfold nearc at this
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.contains_cons, List.contains_nil, beq_iff_eq,
    Bool.or_false] at this
  unfold Farc at h4; omega

/-- Such a literal that matches ends before the end of the name of the component. -/
theorem Begin.lit_in (x : Begin S X j n Γ) {cs : List Nat} (hc : cs.all nearc = true) (hl : litAt S false cs j = true) :
    j + cs.length < n := by
  obtain ⟨q, c, h1, h2, h3, h4⟩ := x.name.far
  apply Classical.byContradiction
  intro hn
  have h5 := litAt_get hl (q - j) (by omega)
  rw [show j + (q - j) = q by omega, h3] at h5
  have := List.all_eq_true.mp hc _ (List.getElem_mem (l := cs) (n := q - j) (by omega))
  rw [← Option.some.inj h5] at this
  unfold nearc at this
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.contains_cons, List.contains_nil, beq_iff_eq,
    Bool.or_false] at this
  unfold Farc at h4; omega

theorem Begin.no_comment (x : Begin S X j n Γ) : litAt S false [60, 33, 45, 45] j = false := by
  cases hl : litAt S false [60, 33, 45, 45] j with
  | false => rfl
  | true =>
    obtain ⟨c, hc, -, h⟩ := x.second
    have := (litAt_cons.mp (litAt_cons.mp hl).2).1
    rw [hc] at this; cases this; exact absurd rfl h

/-- No literal that begins with `<svelte:` matches at a component. -/
theorem Begin.no_svelte (x : Begin S X j n Γ) {w : List Nat} (hw : w.take 8 = 60 :: kSvelte) : litAt S false w j = false := by
  cases hl : litAt S false w j with
  | false => rfl
  | true =>
    rw [← List.take_append_drop 8 w, lit_append, hw] at hl
    have := (litAt_cons.mp hl.1).2
    rw [x.name.not_svelte] at this; cases this

theorem Begin.excluded (x : Begin S X j n Γ) : ∃ p, Match grammar S X (.ref 28) (j + 1) Γ (some p) := by
  obtain ⟨k, hk⟩ := x.comp
  obtain ⟨c, hc, -, h33⟩ := x.second
  have hb := no_bang hc h33
  exact ⟨_, .ref r28 (.choiceNext (lit_norun hb) (.choiceNext (lit_norun x.name.not_svelte) (.choiceOk hk)))⟩

/-- **No other production of an element reads a component** (component.syntax): neither
    `SvelteOptionsElement`, `SpecialElement`, `RegularElement` nor `RegularElementOmittedEnd`
    matches at `<` and the name of a component, and their failures are before `pm`. -/
theorem Begin.others (hL : Low S X D pm P) (x : Begin S X j n Γ) (hn : n ≤ pm) (hs : Around pm stk) :
    J S X P T stk (.ref 14) j Γ none false ∧ J S X P T stk (.ref 118) j Γ none false ∧
      J S X P T stk (.ref 25) j Γ none false ∧ J S X P T stk (.ref 44) j Γ none false := by
  have hlt := x.name.lt
  have hj : j < pm := by omega
  have w1 : ∀ {k : Nat} {w a b}, grammar.rules[k]? = some (.seq (.and (.seq (.lit w false) a)) b) →
      w.take 8 = 60 :: kSvelte → J S X P T ((118, j) :: stk) (.ref k) j Γ none false :=
    fun hk hw => .refN hk (.seqNo (.andNo (.seqFail (lit_norun (x.no_svelte hw)))))
  obtain ⟨⟨h, h25, -⟩, h44⟩ := regular_dead (P := P) (T := T) (stk := stk) hL (by omega) x.lt (names_own (x.name.not_own Γ))
    (hs.element rfl rfl rfl rfl hj) (hs.element rfl rfl rfl rfl hj) (by simp) (.inl x.excluded)
  refine ⟨.refN r14 (.seqNo (x.lit_low hL hn (by decide) (x.no_svelte rfl))), .refN r118 ?_, ⟨h25.run, h25.all, by simp⟩, h44⟩
  exact .choiceR (h₁ := false) (h₂ := false) (w1 r119 rfl)
    (.choiceR (h₁ := false) (h₂ := false) (w1 r120 rfl) (.choiceR (h₁ := false) (h₂ := false) (w1 r121 rfl)
    (.choiceR (h₁ := false) (h₂ := false) (w1 r122 rfl) (.choiceR (h₁ := false) (h₂ := false) (w1 r123 rfl)
    (.choiceR (h₁ := false) (h₂ := false) (w1 r124 rfl) (.choiceR (h₁ := false) (h₂ := false) (w1 r127 rfl)
    (.choiceR (h₁ := false) (h₂ := false) (w1 r128 rfl) (.choiceR (h₁ := false) (h₂ := false) (w1 r129 rfl)
    (w1 r125 rfl)))))))))

/-- **A node at a component is a component element** (component.syntax): `Node` does at `<` and the
    name of a component what `ComponentElement` does. -/
theorem Begin.node (hL : Low S X D pm P) (x : Begin S X j n Γ) (hn : n ≤ pm) (hs : Around pm stk)
    (h1 : J S X P T ((21, j) :: (16, j) :: stk) (.ref 117) j Γ r h) : J S X P T stk (.ref 16) j Γ r h := by
  have hlt := x.name.lt
  have hj : j < pm := by omega
  have hh : Here S X D P ((16, j) :: stk) j := hL.here hj
  obtain ⟨h14, h118, h25, -⟩ := x.others (T := T) hL hn (hs.node hj)
  have ht : J S X P T ((16, j) :: stk) (.ref 17) j Γ none false := text_no hh (by rw [x.lt]; simp)
  have hc : J S X P T ((16, j) :: stk) (.ref 18) j Γ none false :=
    .refN r18 (.seqNo (x.lit_low hL hn (by decide) x.no_comment))
  cases r with
  | none =>
    exact .refN r16 ((J.choiceR (h₁ := false) (h₂ := h) ht (.choiceR (h₁ := false) (h₂ := h) hc
      ((J.choiceR (h₁ := h) (h₂ := false) (.refN r21 ((J.choiceR (h₁ := false) (h₂ := h) h14
        (.choiceR (h₁ := false) (h₂ := h) h118 ((J.choiceR (h₁ := h) (h₂ := false) h1 h25).flag (h₁ := h) (by simp)))).flag (by simp)))
        (braces_no hh (by rw [x.lt]; simp))).flag (h₁ := h) (by simp)))).flag (by simp))
  | some p =>
    obtain ⟨e, Γ'⟩ := p
    have hE : Γ' = Γ := by
      have := h1.run
      exact (ref_some r117 this).1
    subst hE
    exact .refS r16 ((J.choiceR (h₁ := false) (h₂ := h) ht (.choiceR (h₁ := false) (h₂ := h) hc
      (.choiceL (.refS r21 ((J.choiceR (h₁ := false) (h₂ := h) h14
        (.choiceR (h₁ := false) (h₂ := h) h118 (.choiceL h1))).flag (by simp)))))).flag (by simp))

/-! ## The forms of a component element -/

theorem ref24_iff {w : List Nat} {e : Nat} (hw : ∀ c ∈ w, isNameEnd c = false) :
    Match grammar S X (.ref NT.EndTag) t ((0, w) :: Γ) (some (e, Γ₁)) ↔
      Γ₁ = (0, w) :: Γ ∧ ∃ g, EndTagAt S t w g ∧ e = g + 1 := by
  constructor
  · intro h
    obtain ⟨rfl, Γ', h⟩ := ref_some r24 h
    obtain ⟨j1, Γ1, h1, x1⟩ := seq_some h
    obtain ⟨hl, rfl, rfl⟩ := lit_some h1
    obtain ⟨j2, Γ2, h2, x2⟩ := seq_some x1
    obtain ⟨j3, Γ3, h3, x3⟩ := seq_some x2
    have hb : litAt S false w (t + 2) = true ∧ j2 = t + 2 + w.length ∧ Γ2 = (0, w) :: Γ := by
      generalize hr : some (j2, Γ2) = r at h2
      cases h2 with
      | backref =>
        simp only [backrefStep, List.lookup, beq_self_eq_true, List.length_cons, List.length_nil] at hr
        cases hl : litStep S w false (t + (0 + 1 + 1)) with
        | none => rw [hl] at hr; simp at hr
        | some q =>
          rw [hl] at hr
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
          obtain ⟨h1, h2⟩ := litStep_iff.mp hl
          exact ⟨h1, hr.1.trans h2, hr.2⟩
    obtain ⟨h4, rfl, rfl⟩ := hb
    obtain ⟨h5, rfl⟩ := ws_some h3
    obtain ⟨h6, rfl, -⟩ := lit1_some x3
    obtain ⟨h7, h8⟩ := litAt_cons.mp hl
    exact ⟨rfl, j3, ⟨h7, (litAt_cons.mp h8).1, h4, hw, h5, h6⟩, rfl⟩
  · rintro ⟨rfl, g, x, rfl⟩
    have hb : Match grammar S X (.backref 0) (t + 2) ((0, w) :: Γ) (some (t + 2 + w.length, (0, w) :: Γ)) := by
      have hm : Match grammar S X (.backref 0) (t + 2) ((0, w) :: Γ) _ := .backref
      simp only [backrefStep, List.lookup, beq_self_eq_true, litStep_some x.name] at hm
      exact hm
    exact .ref r24 (.seqOk (lit_run (cs := [60, 47]) (litAt_cons.mpr ⟨x.lt, litAt_cons.mpr ⟨x.slash, rfl⟩⟩))
      (.seqOk hb (.seqOk ((optional_iff _ _ _).mpr ⟨g, rfl, x.space⟩) (lit1_run x.gt))))

theorem slice_get {i j k : Nat} (h1 : i + k < j) (h2 : j ≤ S.size) : (slice S i j)[k]? = S[i + k]? := by
  unfold slice
  rw [Array.getElem?_toList, Array.getElem?_extract]
  split <;> rename_i h
  · rfl
  · omega

theorem slice_length {i j : Nat} (h2 : j ≤ S.size) : (slice S i j).length = j - i := by
  unfold slice
  rw [Array.length_toList, Array.size_extract]
  omega

/-- The code points of a name are those of its run. -/
theorem slice_chars {f : Nat → Prop} (h : Run S f i n) (hn : n ≤ S.size) : ∀ c ∈ slice S i n, f c := by
  intro c hc
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
  rw [slice_length hn] at hk
  have h1 := slice_get (S := S) (i := i) (j := n) (k := k) (by omega) hn
  obtain ⟨d, hd, hf⟩ := h (i + k) (by omega) (by omega)
  rw [hd, List.getElem?_eq_getElem (by rw [slice_length hn]; exact hk)] at h1
  rw [Option.some.inj h1]; exact hf

theorem Begin.le_size (x : Begin S X j n Γ) : n ≤ S.size := by
  have := x.name.lt
  obtain ⟨c, hc, -⟩ := x.name.run (n - 1) (by omega) (by omega)
  have := (Array.getElem?_eq_some_iff.mp hc).1
  omega

theorem Begin.chars (x : Begin S X j n Γ) : ∀ c ∈ slice S (j + 1) n, isNameEnd c = false :=
  slice_chars (x.name.run.mono fun _ h => h.1) x.le_size

theorem cap_some {e : Nat} (h : Match grammar S X (.capture 0 (.ref 22)) j Γ (some (e, Γ₁))) :
    Match grammar S X (.ref 22) j Γ (some (e, Γ)) ∧ Γ₁ = (0, slice S j e) :: Γ := by
  generalize hr : some (e, Γ₁) = r at h
  cases h with
  | @capture _ _ _ _ r' h =>
    cases r' with
    | none => cases hr
    | some p =>
      obtain ⟨p, Γ'⟩ := p
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      obtain ⟨rfl, -⟩ := ref_some r22 h
      exact ⟨h, rfl⟩

/-- **The component elements** (component.syntax, component.syntax.end-tag, for all source texts):
    `ComponentElement` matches the text from `j` to `e` exactly when it is `<`, a name of a component
    up to `n`, a start tag up to `m` and either

    - `/>` immediately at `m`, or
    - `>`, a fragment up to `t` and an end tag at `t` whose name is, code point by code point, the
      name of the start tag. -/
theorem component_iff {e : Nat} (hU : Letters S X) :
    Match grammar S X (.ref NT.ComponentElement) j Γ (some (e, Γ₁)) ↔ Γ₁ = Γ ∧ ∃ n m,
      Begin S X j n Γ ∧
      Match grammar S X (.ref NT.StartTag) n ((0, slice S (j + 1) n) :: Γ) (some (m, (0, slice S (j + 1) n) :: Γ)) ∧
      ((S[m]? = some 47 ∧ S[m + 1]? = some 62 ∧ e = m + 2) ∨
        (S[m]? = some 62 ∧ ∃ t g, Match grammar S X (.ref NT.Fragment) (m + 1) ((0, slice S (j + 1) n) :: Γ)
          (some (t, (0, slice S (j + 1) n) :: Γ)) ∧ EndTagAt S t (slice S (j + 1) n) g ∧ e = g + 1)) := by
  constructor
  · intro h
    obtain ⟨rfl, Γ', h⟩ := ref_some r117 h
    refine ⟨rfl, ?_⟩
    obtain ⟨j1, Γ1, h1, x1⟩ := seq_some h
    obtain ⟨hlt, rfl, rfl⟩ := lit1_some h1
    obtain ⟨j2, Γ2, h2, x2⟩ := seq_some x1
    have hc : j2 = j + 1 ∧ Γ2 = Γ1 ∧ ∃ p, Match grammar S X (.ref 29) (j + 1) Γ1 (some p) := by
      generalize hr : some (j2, Γ2) = r at h2
      cases h2 with
      | @and _ _ _ r' h =>
        cases r' with
        | none => cases hr
        | some p =>
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
          exact ⟨hr.1, hr.2, p, h⟩
    obtain ⟨rfl, rfl, ⟨k, Γk⟩, hc⟩ := hc
    obtain ⟨n, Γ3, h3, x3⟩ := seq_some x2
    obtain ⟨h3', rfl⟩ := cap_some h3
    obtain ⟨m, Γ4, h4, x4⟩ := seq_some x3
    obtain ⟨rfl, -⟩ := ref_some r55 h4
    have hb := begin_of hU hlt hc h3'
    refine ⟨n, m, hb, h4, ?_⟩
    cases x4 with
    | choiceOk h =>
      obtain ⟨h5, rfl, -⟩ := lit_some h
      obtain ⟨h6, h7⟩ := litAt_cons.mp h5
      exact .inl ⟨h6, (litAt_cons.mp h7).1, rfl⟩
    | choiceNext _ h =>
      obtain ⟨m1, Γ5, h5, x5⟩ := seq_some h
      obtain ⟨h5', rfl, rfl⟩ := lit1_some h5
      obtain ⟨t, Γ6, h6, x6⟩ := seq_some x5
      obtain ⟨rfl, -⟩ := ref_some r15 h6
      obtain ⟨-, g, h7, rfl⟩ := (ref24_iff (Γ₁ := Γ') hb.chars).mp x6
      exact .inr ⟨h5', t, g, h6, h7, rfl⟩
  · rintro ⟨rfl, n, m, hb, h4, h5⟩
    obtain ⟨k, hk⟩ := hb.comp
    have hcap : Match grammar S X (.capture 0 (.ref 22)) (j + 1) Γ₁ (some (n, (0, slice S (j + 1) n) :: Γ₁)) :=
      .capture (hb.name.name Γ₁)
    have hx : Match grammar S X rule117 j Γ₁ (some (e, (0, slice S (j + 1) n) :: Γ₁)) := by
      refine .seqOk (lit1_run hb.lt) (.seqOk (.and hk) (.seqOk hcap (.seqOk h4 ?_)))
      rcases h5 with ⟨h5, h6, rfl⟩ | ⟨h5, t, g, h6, h7, rfl⟩
      · exact .choiceOk (lit_run (cs := [47, 62]) (litAt_cons.mpr ⟨h5, litAt_cons.mpr ⟨h6, rfl⟩⟩))
      · exact .choiceNext (lit_norun (litAt_head (by rw [h5]; simp))) (.seqOk (lit1_run h5)
          (.seqOk h6 ((ref24_iff hb.chars).mpr ⟨rfl, g, h7, rfl⟩)))
    exact .ref r117 hx

/-- **A component element is accepted, and nothing else is, where a node begins with a component name**
    (component.syntax): `Node` matches at `<` and the name of a component exactly as
    `ComponentElement` does. -/
theorem node_iff (hA : Answers S X) (x : Begin S X j n Γ) :
    Match grammar S X (.ref NT.Node) j Γ r ↔ Match grammar S X (.ref NT.ComponentElement) j Γ r := by
  have key : ∀ r, Match grammar S X (.ref 117) j Γ r → Match grammar S X (.ref 16) j Γ r := by
    intro r h
    have hs : Around n [] := ⟨by simp [Base], fun f hf => by cases hf⟩
    have hL : Low S X (fun _ => none) n (fun _ _ _ => True) := ⟨fun _ _ _ _ _ => trivial⟩
    exact (x.node (T := fun _ _ _ => True) (h := false) hL (Nat.le_refl _) hs ⟨h, fun _ _ _ _ => trivial, by simp⟩).run
  refine ⟨fun h => ?_, key r⟩
  have hj : j ≤ S.size := by have := (Array.getElem?_eq_some_iff.mp x.lt).1; omega
  obtain ⟨r', hr, -⟩ := Match.total grammar_wellFormed hA.sound (n := 117)
    (Array.getElem?_eq_some_iff.mp r117).1 hj Γ
  rw [h.det (key r' hr)]; exact hr

end SvelteSyntax.Pkg15Components01
